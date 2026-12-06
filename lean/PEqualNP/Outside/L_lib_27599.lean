import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27599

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

end PEqualNP.Outside.L_lib_27599

open PEqualNP.Outside.L_lib_27599 in
theorem PEqualNP.Outside.L_lib_27599 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 24), (0, 36), (0, 39), (1, 6), (1, 16), (1, 31), (1, 41), (2, 8), (2, 15), (2, 38), (2, 40), (3, 22), (3, 33), (3, 39), (4, 22), (4, 23), (4, 33), (4, 41), (5, 32), (5, 38), (5, 40), (5, 48), (6, 11), (6, 12), (6, 46), (7, 23), (7, 26), (7, 34), (7, 47), (8, 13), (8, 26), (8, 43), (9, 10), (9, 17), (9, 26), (9, 43), (10, 18), (10, 44), (11, 19), (11, 29), (11, 30), (12, 23), (12, 30), (12, 41), (13, 15), (13, 21), (13, 33), (14, 34), (14, 39), (14, 46), (15, 18), (16, 20), (16, 25), (16, 47), (17, 18), (17, 45), (18, 21), (18, 27), (18, 32), (18, 38), (19, 36), (19, 39), (20, 22), (20, 24), (20, 41), (21, 28), (22, 42), (23, 37), (24, 25), (24, 42), (25, 36), (25, 37), (26, 45), (27, 28), (27, 44), (28, 33), (28, 49), (29, 39), (29, 46), (30, 36), (30, 37), (31, 34), (31, 46), (31, 47), (32, 45), (33, 35), (33, 48), (34, 35), (35, 39), (37, 47), (39, 42), (40, 43), (40, 49), (43, 44), (44, 49), (45, 48), (48, 49)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 0) (col0 39) (col0 n)
  have h : ∀ e ∈ [(0, 24), (0, 36), (0, 39), (1, 6), (1, 16), (1, 31), (1, 41), (2, 8), (2, 15), (2, 38), (2, 40), (3, 22), (3, 33), (3, 39), (4, 22), (4, 23), (4, 33), (4, 41), (5, 32), (5, 38), (5, 40), (5, 48), (6, 11), (6, 12), (6, 46), (7, 23), (7, 26), (7, 34), (7, 47), (8, 13), (8, 26), (8, 43), (9, 10), (9, 17), (9, 26), (9, 43), (10, 18), (10, 44), (11, 19), (11, 29), (11, 30), (12, 23), (12, 30), (12, 41), (13, 15), (13, 21), (13, 33), (14, 34), (14, 39), (14, 46), (15, 18), (16, 20), (16, 25), (16, 47), (17, 18), (17, 45), (18, 21), (18, 27), (18, 32), (18, 38), (19, 36), (19, 39), (20, 22), (20, 24), (20, 41), (21, 28), (22, 42), (23, 37), (24, 25), (24, 42), (25, 36), (25, 37), (26, 45), (27, 28), (27, 44), (28, 33), (28, 49), (29, 39), (29, 46), (30, 36), (30, 37), (31, 34), (31, 46), (31, 47), (32, 45), (33, 35), (33, 48), (34, 35), (35, 39), (37, 47), (39, 42), (40, 43), (40, 49), (43, 44), (44, 49), (45, 48), (48, 49)], c e.1 ≠ c e.2 :=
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
  have e96 := (peel h).1
  have k0 : c 0 ≠ 0 → False := fun h => h cu0
  have k1 : c 39 ≠ 1 → False := fun h => h cv0
  have k2 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k3 : c 1 = 0 → c 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k6 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 6 = 0 → c 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 7 = 1 → c 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k16 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k17 : c 8 = 0 → c 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 8 = 0 → c 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k20 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k21 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k22 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k23 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k24 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k25 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k26 : c 13 = 0 → c 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k27 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k28 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k29 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k30 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k31 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k32 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k33 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k35 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k36 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k37 : c 20 = 1 → c 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k38 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k39 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k40 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k41 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k42 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k43 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k44 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k45 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k46 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k47 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k49 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k50 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k51 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k52 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k54 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k55 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k56 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k57 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k58 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k59 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k60 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k61 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k62 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k63 : c 34 = 0 → c 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k64 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k65 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k66 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k67 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k68 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k69 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k70 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k71 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k72 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k73 : c 43 = 0 → c 43 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k74 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k75 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k76 : c 44 = 1 → c 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k77 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k78 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k79 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k80 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k81 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k82 : c 48 = 0 → c 48 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k83 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k84 : c 0 = 0 → c 24 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k85 : c 0 = 0 → c 36 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k86 : c 1 = 0 → c 6 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k87 : c 1 = 1 → c 6 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k88 : c 1 = 2 → c 6 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k89 : c 1 = 0 → c 16 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k90 : c 1 = 1 → c 16 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k91 : c 1 = 2 → c 16 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k92 : c 1 = 0 → c 31 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k93 : c 1 = 1 → c 31 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k94 : c 1 = 2 → c 31 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k95 : c 1 = 0 → c 41 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k96 : c 1 = 1 → c 41 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k97 : c 1 = 2 → c 41 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k98 : c 2 = 0 → c 8 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k99 : c 2 = 1 → c 8 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k100 : c 2 = 2 → c 8 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k101 : c 2 = 0 → c 15 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k102 : c 2 = 1 → c 15 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k103 : c 2 = 2 → c 15 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k104 : c 2 = 0 → c 38 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k105 : c 2 = 1 → c 38 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k106 : c 2 = 2 → c 38 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k107 : c 2 = 0 → c 40 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k108 : c 2 = 1 → c 40 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k109 : c 2 = 2 → c 40 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k110 : c 3 = 0 → c 22 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k111 : c 3 = 2 → c 22 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k112 : c 3 = 0 → c 33 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k113 : c 3 = 2 → c 33 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k114 : c 3 = 1 → c 39 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k115 : c 4 = 1 → c 22 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k116 : c 4 = 2 → c 22 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k117 : c 4 = 0 → c 23 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k118 : c 4 = 1 → c 23 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k119 : c 4 = 2 → c 23 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k120 : c 4 = 0 → c 33 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k121 : c 4 = 1 → c 33 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k122 : c 4 = 2 → c 33 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k123 : c 4 = 0 → c 41 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k124 : c 4 = 1 → c 41 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k125 : c 4 = 2 → c 41 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k126 : c 5 = 0 → c 32 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k127 : c 5 = 1 → c 32 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k128 : c 5 = 2 → c 32 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k129 : c 5 = 0 → c 38 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k130 : c 5 = 1 → c 38 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k131 : c 5 = 2 → c 38 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k132 : c 5 = 0 → c 40 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k133 : c 5 = 1 → c 40 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k134 : c 5 = 2 → c 40 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k135 : c 5 = 0 → c 48 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k136 : c 5 = 1 → c 48 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k137 : c 5 = 2 → c 48 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k138 : c 6 = 1 → c 11 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k139 : c 6 = 2 → c 11 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k140 : c 6 = 0 → c 12 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k141 : c 6 = 1 → c 12 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k142 : c 6 = 2 → c 12 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k143 : c 6 = 0 → c 46 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k144 : c 6 = 1 → c 46 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k145 : c 6 = 2 → c 46 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k146 : c 7 = 0 → c 23 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k147 : c 7 = 1 → c 23 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k148 : c 7 = 2 → c 23 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k149 : c 7 = 0 → c 26 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k150 : c 7 = 1 → c 26 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k151 : c 7 = 2 → c 26 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k152 : c 7 = 0 → c 34 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k153 : c 7 = 1 → c 34 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k154 : c 7 = 2 → c 34 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k155 : c 7 = 0 → c 47 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k156 : c 7 = 1 → c 47 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k157 : c 7 = 2 → c 47 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k158 : c 8 = 0 → c 13 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k159 : c 8 = 1 → c 13 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k160 : c 8 = 2 → c 13 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k161 : c 8 = 0 → c 26 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k162 : c 8 = 1 → c 26 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k163 : c 8 = 2 → c 26 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k164 : c 8 = 0 → c 43 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k165 : c 8 = 1 → c 43 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k166 : c 8 = 2 → c 43 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k167 : c 9 = 0 → c 10 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k168 : c 9 = 1 → c 10 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k169 : c 9 = 2 → c 10 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k170 : c 9 = 0 → c 17 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k171 : c 9 = 1 → c 17 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k172 : c 9 = 2 → c 17 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k173 : c 9 = 0 → c 26 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k174 : c 9 = 1 → c 26 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k175 : c 9 = 2 → c 26 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k176 : c 9 = 0 → c 43 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k177 : c 9 = 1 → c 43 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k178 : c 9 = 2 → c 43 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k179 : c 10 = 0 → c 18 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k180 : c 10 = 1 → c 18 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k181 : c 10 = 2 → c 18 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k182 : c 10 = 0 → c 44 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k183 : c 10 = 1 → c 44 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k184 : c 10 = 2 → c 44 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k185 : c 11 = 0 → c 19 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k186 : c 11 = 0 → c 29 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k187 : c 11 = 2 → c 29 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k188 : c 11 = 0 → c 30 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k189 : c 11 = 1 → c 30 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k190 : c 11 = 2 → c 30 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k191 : c 12 = 0 → c 23 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k192 : c 12 = 1 → c 23 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k193 : c 12 = 2 → c 23 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k194 : c 12 = 0 → c 30 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k195 : c 12 = 1 → c 30 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k196 : c 12 = 2 → c 30 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k197 : c 12 = 0 → c 41 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k198 : c 12 = 1 → c 41 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k199 : c 12 = 2 → c 41 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k200 : c 13 = 0 → c 15 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k201 : c 13 = 1 → c 15 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k202 : c 13 = 2 → c 15 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k203 : c 13 = 0 → c 21 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k204 : c 13 = 1 → c 21 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k205 : c 13 = 2 → c 21 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k206 : c 13 = 0 → c 33 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k207 : c 13 = 1 → c 33 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k208 : c 13 = 2 → c 33 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k209 : c 14 = 0 → c 34 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k210 : c 14 = 2 → c 34 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k211 : c 14 = 1 → c 39 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k212 : c 14 = 0 → c 46 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k213 : c 14 = 2 → c 46 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k214 : c 15 = 0 → c 18 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k215 : c 15 = 1 → c 18 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k216 : c 15 = 2 → c 18 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k217 : c 16 = 0 → c 20 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k218 : c 16 = 1 → c 20 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k219 : c 16 = 2 → c 20 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k220 : c 16 = 0 → c 25 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k221 : c 16 = 1 → c 25 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k222 : c 16 = 2 → c 25 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k223 : c 16 = 0 → c 47 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k224 : c 16 = 1 → c 47 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k225 : c 16 = 2 → c 47 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k226 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k227 : c 17 = 1 → c 18 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k228 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k229 : c 17 = 0 → c 45 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k230 : c 17 = 1 → c 45 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k231 : c 17 = 2 → c 45 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k232 : c 18 = 0 → c 21 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k233 : c 18 = 1 → c 21 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k234 : c 18 = 2 → c 21 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k235 : c 18 = 0 → c 27 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k236 : c 18 = 1 → c 27 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k237 : c 18 = 2 → c 27 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k238 : c 18 = 0 → c 32 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k239 : c 18 = 1 → c 32 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k240 : c 18 = 2 → c 32 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k241 : c 18 = 0 → c 38 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k242 : c 18 = 1 → c 38 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k243 : c 18 = 2 → c 38 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k244 : c 19 = 2 → c 36 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k245 : c 19 = 1 → c 39 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k246 : c 20 = 0 → c 22 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k247 : c 20 = 1 → c 22 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k248 : c 20 = 2 → c 22 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k249 : c 20 = 1 → c 24 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k250 : c 20 = 2 → c 24 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k251 : c 20 = 0 → c 41 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k252 : c 20 = 1 → c 41 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k253 : c 20 = 2 → c 41 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k254 : c 21 = 0 → c 28 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k255 : c 21 = 1 → c 28 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k256 : c 21 = 2 → c 28 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k257 : c 22 = 0 → c 42 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k258 : c 23 = 0 → c 37 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k259 : c 23 = 1 → c 37 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k260 : c 23 = 2 → c 37 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k261 : c 24 = 1 → c 25 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k262 : c 24 = 2 → c 25 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k263 : c 24 = 2 → c 42 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k264 : c 25 = 1 → c 36 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k265 : c 25 = 2 → c 36 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k266 : c 25 = 0 → c 37 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k267 : c 25 = 1 → c 37 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k268 : c 25 = 2 → c 37 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k269 : c 26 = 0 → c 45 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k270 : c 26 = 1 → c 45 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k271 : c 26 = 2 → c 45 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k272 : c 27 = 0 → c 28 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k273 : c 27 = 1 → c 28 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k274 : c 27 = 2 → c 28 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k275 : c 27 = 0 → c 44 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k276 : c 27 = 1 → c 44 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k277 : c 27 = 2 → c 44 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k278 : c 28 = 0 → c 33 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k279 : c 28 = 1 → c 33 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k280 : c 28 = 2 → c 33 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k281 : c 28 = 0 → c 49 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k282 : c 28 = 1 → c 49 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k283 : c 28 = 2 → c 49 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k284 : c 29 = 1 → c 39 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k285 : c 29 = 0 → c 46 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k286 : c 29 = 2 → c 46 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k287 : c 30 = 1 → c 36 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k288 : c 30 = 2 → c 36 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k289 : c 30 = 0 → c 37 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k290 : c 30 = 1 → c 37 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k291 : c 30 = 2 → c 37 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k292 : c 31 = 0 → c 34 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k293 : c 31 = 1 → c 34 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k294 : c 31 = 2 → c 34 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k295 : c 31 = 0 → c 46 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k296 : c 31 = 1 → c 46 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k297 : c 31 = 2 → c 46 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k298 : c 31 = 0 → c 47 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k299 : c 31 = 1 → c 47 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k300 : c 31 = 2 → c 47 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k301 : c 32 = 0 → c 45 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k302 : c 32 = 1 → c 45 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k303 : c 32 = 2 → c 45 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k304 : c 33 = 0 → c 35 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k305 : c 33 = 2 → c 35 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k306 : c 33 = 0 → c 48 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k307 : c 33 = 1 → c 48 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k308 : c 33 = 2 → c 48 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k309 : c 34 = 0 → c 35 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k310 : c 34 = 2 → c 35 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k311 : c 35 = 1 → c 39 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k312 : c 37 = 0 → c 47 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k313 : c 37 = 1 → c 47 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k314 : c 37 = 2 → c 47 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k315 : c 39 = 1 → c 42 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k316 : c 40 = 0 → c 43 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k317 : c 40 = 1 → c 43 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k318 : c 40 = 2 → c 43 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k319 : c 40 = 0 → c 49 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k320 : c 40 = 1 → c 49 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k321 : c 40 = 2 → c 49 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k322 : c 43 = 0 → c 44 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k323 : c 43 = 1 → c 44 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k324 : c 43 = 2 → c 44 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k325 : c 44 = 0 → c 49 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k326 : c 44 = 1 → c 49 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k327 : c 44 = 2 → c 49 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k328 : c 45 = 0 → c 48 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k329 : c 45 = 1 → c 48 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k330 : c 45 = 2 → c 48 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k331 : c 48 = 0 → c 49 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k332 : c 48 = 1 → c 49 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k333 : c 48 = 2 → c 49 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k334 : c 24 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k84 p0 a0
  have k335 : c 36 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k85 p0 a0
  have k336 : c 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k114 a0 p0
  have k337 : c 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k211 a0 p0
  have k338 : c 19 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k245 a0 p0
  have k339 : c 29 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k284 a0 p0
  have k340 : c 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k311 a0 p0
  have k341 : c 42 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k315 p0 a0
  have k342 : c 30 = 1 → c 25 ≠ 1 → c 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k290 a0 hu
    let p1 := of_not_ne (fun hu => k66 hu p0 a2)
    let p2 := fun hu => k266 hu p1
    let p3 := fun hu => k335 hu
    let p4 := fun hu => k287 a0 hu
    let p5 := of_not_ne (fun hu => k65 p3 p4 hu)
    let p6 := fun hu => k265 hu p5
    k44 p2 a1 p6
  have k343 : c 41 = 2 → c 1 ≠ 0 → c 20 ≠ 1 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k253 hu a0
    let p1 := of_not_ne (fun hu => k36 hu a2 p0)
    let p2 := fun hu => k217 hu p1
    let p3 := fun hu => k97 hu a0
    let p4 := of_not_ne (fun hu => k2 a1 hu p3)
    let p5 := fun hu => k90 p4 hu
    k29 p2 p5 a3
  have k344 : c 33 = 0 → c 43 = 2 → c 10 ≠ 1 → c 45 = 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 5 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k304 a0 hu
    let p1 := fun hu => k340 hu
    let p2 := of_not_ne (fun hu => k64 p0 p1 hu)
    let p3 := fun hu => k310 hu p2
    let p4 := of_not_ne (fun hu => k62 a4 hu p3)
    let p5 := fun hu => k153 hu p4
    let p6 := of_not_ne (fun hu => k13 hu p5 a5)
    let p7 := fun hu => k149 p6 hu
    let p8 := fun hu => k271 hu a3
    let p9 := of_not_ne (fun hu => k46 p7 hu p8)
    let p10 := fun hu => k162 hu p9
    let p11 := fun hu => k166 hu a1
    let p12 := of_not_ne (fun hu => k16 hu p10 p11)
    let p13 := fun hu => k98 hu p12
    let p14 := fun hu => k174 hu p9
    let p15 := fun hu => k178 hu a1
    let p16 := of_not_ne (fun hu => k20 hu p14 p15)
    let p17 := fun hu => k170 p16 hu
    let p18 := fun hu => k231 hu a3
    let p19 := of_not_ne (fun hu => k31 p17 hu p18)
    let p20 := fun hu => k227 p19 hu
    let p21 := fun hu => k167 p16 hu
    let p22 := of_not_ne (fun hu => k22 p21 a2 hu)
    let p23 := fun hu => k181 p22 hu
    let p24 := of_not_ne (fun hu => k32 hu p20 p23)
    let p25 := fun hu => k214 hu p24
    let p26 := fun hu => k206 hu a0
    let p27 := fun hu => k232 p24 hu
    let p28 := fun hu => k278 hu a0
    let p29 := fun hu => k283 hu a7
    let p30 := of_not_ne (fun hu => k51 p28 hu p29)
    let p31 := fun hu => k255 hu p30
    let p32 := of_not_ne (fun hu => k38 p27 p31 hu)
    let p33 := fun hu => k205 hu p32
    let p34 := of_not_ne (fun hu => k25 p26 hu p33)
    let p35 := fun hu => k201 p34 hu
    let p36 := of_not_ne (fun hu => k28 p25 p35 hu)
    let p37 := fun hu => k103 hu p36
    let p38 := of_not_ne (fun hu => k4 p13 hu p37)
    let p39 := fun hu => k108 p38 hu
    let p40 := fun hu => k318 hu a1
    let p41 := of_not_ne (fun hu => k69 hu p39 p40)
    let p42 := fun hu => k132 hu p41
    let p43 := fun hu => k241 p24 hu
    let p44 := fun hu => k105 p38 hu
    let p45 := of_not_ne (fun hu => k68 p43 p44 hu)
    let p46 := fun hu => k131 hu p45
    k9 p42 a6 p46
  have k345 : c 9 = 0 → c 18 ≠ 0 → c 10 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k170 a0 hu
    let p1 := of_not_ne (fun hu => k31 p0 hu a3)
    let p2 := fun hu => k227 p1 hu
    let p3 := fun hu => k167 a0 hu
    let p4 := of_not_ne (fun hu => k22 p3 a2 hu)
    let p5 := fun hu => k181 p4 hu
    k32 a1 p2 p5
  have k346 : c 18 ≠ 0 → c 2 ≠ 0 → c 13 ≠ 2 → c 9 ≠ 2 → c 8 ≠ 2 → c 44 = 1 → c 45 = 2 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k276 hu a5
    let p1 := fun hu => k183 hu a5
    let p2 := fun hu => k231 hu a6
    let p3 := fun hu => k345 hu a0 p1 p2
    let p4 := of_not_ne (fun hu => k20 p3 hu a3)
    let p5 := fun hu => k174 p4 hu
    let p6 := fun hu => k271 hu a6
    let p7 := of_not_ne (fun hu => k46 hu p5 p6)
    let p8 := fun hu => k161 hu p7
    let p9 := of_not_ne (fun hu => k16 p8 hu a4)
    let p10 := fun hu => k159 p9 hu
    let p11 := of_not_ne (fun hu => k25 hu p10 a2)
    let p12 := fun hu => k200 p11 hu
    let p13 := fun hu => k99 hu p9
    let p14 := of_not_ne (fun hu => k4 a1 p13 hu)
    let p15 := fun hu => k103 p14 hu
    let p16 := of_not_ne (fun hu => k28 p12 hu p15)
    let p17 := fun hu => k215 p16 hu
    let p18 := of_not_ne (fun hu => k32 a0 p17 hu)
    let p19 := fun hu => k237 p18 hu
    let p20 := of_not_ne (fun hu => k49 hu p0 p19)
    let p21 := fun hu => k272 p20 hu
    let p22 := fun hu => k203 p11 hu
    let p23 := fun hu => k234 p18 hu
    let p24 := of_not_ne (fun hu => k38 p22 hu p23)
    let p25 := fun hu => k255 p24 hu
    k51 p21 p25 a7
  have k347 : c 40 = 0 → c 13 ≠ 2 → c 9 ≠ 2 → c 8 ≠ 2 → c 44 = 1 → c 45 = 2 → c 5 ≠ 1 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k107 hu a0
    let p1 := of_not_ne (fun hu => k346 hu p0 a1 a2 a3 a4 a5 a7)
    let p2 := fun hu => k226 hu p1
    let p3 := fun hu => k231 hu a5
    let p4 := of_not_ne (fun hu => k31 p2 hu p3)
    let p5 := fun hu => k171 hu p4
    let p6 := of_not_ne (fun hu => k20 hu p5 a2)
    let p7 := fun hu => k173 p6 hu
    let p8 := fun hu => k271 hu a5
    let p9 := of_not_ne (fun hu => k46 p7 hu p8)
    let p10 := fun hu => k162 hu p9
    let p11 := of_not_ne (fun hu => k16 hu p10 a3)
    let p12 := fun hu => k214 hu p1
    let p13 := fun hu => k241 p1 hu
    let p14 := fun hu => k132 hu a0
    let p15 := of_not_ne (fun hu => k9 p14 a6 hu)
    let p16 := fun hu => k131 p15 hu
    let p17 := of_not_ne (fun hu => k68 p13 hu p16)
    let p18 := fun hu => k105 hu p17
    let p19 := of_not_ne (fun hu => k4 p0 p18 hu)
    let p20 := fun hu => k103 p19 hu
    let p21 := of_not_ne (fun hu => k28 p12 hu p20)
    let p22 := fun hu => k201 hu p21
    let p23 := of_not_ne (fun hu => k25 hu p22 a1)
    k158 p11 p23
  have k348 : c 18 = 0 → c 2 ≠ 1 → c 13 ≠ 2 → c 9 ≠ 2 → c 8 ≠ 2 → c 45 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k214 hu a0
    let p1 := fun hu => k226 hu a0
    let p2 := fun hu => k231 hu a5
    let p3 := of_not_ne (fun hu => k31 p1 hu p2)
    let p4 := fun hu => k171 hu p3
    let p5 := of_not_ne (fun hu => k20 hu p4 a3)
    let p6 := fun hu => k173 p5 hu
    let p7 := fun hu => k271 hu a5
    let p8 := of_not_ne (fun hu => k46 p6 hu p7)
    let p9 := fun hu => k162 hu p8
    let p10 := of_not_ne (fun hu => k16 hu p9 a4)
    let p11 := fun hu => k158 p10 hu
    let p12 := of_not_ne (fun hu => k25 p11 hu a2)
    let p13 := fun hu => k201 p12 hu
    let p14 := fun hu => k98 hu p10
    let p15 := of_not_ne (fun hu => k4 p14 a1 hu)
    let p16 := fun hu => k103 p15 hu
    k28 p0 p13 p16
  have k349 : c 18 = 2 → c 21 ≠ 0 → c 27 ≠ 1 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k237 a0 hu
    let p1 := of_not_ne (fun hu => k49 hu a2 p0)
    let p2 := fun hu => k272 p1 hu
    let p3 := fun hu => k234 a0 hu
    let p4 := of_not_ne (fun hu => k38 a1 hu p3)
    let p5 := fun hu => k255 p4 hu
    k51 p2 p5 a3
  have k350 : c 43 = 2 → c 44 = 1 → c 45 = 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k183 hu a1
    let p1 := fun hu => k136 hu a5
    let p2 := fun hu => k344 hu a0 p0 a2 a3 a4 p1 a6
    let p3 := fun hu => k307 hu a5
    let p4 := of_not_ne (fun hu => k60 p2 p3 hu)
    let p5 := fun hu => k208 hu p4
    let p6 := fun hu => k178 hu a0
    let p7 := fun hu => k166 hu a0
    let p8 := fun hu => k283 hu a6
    let p9 := fun hu => k347 hu p5 p6 p7 a1 a2 p1 p8
    let p10 := fun hu => k318 hu a0
    let p11 := of_not_ne (fun hu => k69 p9 hu p10)
    let p12 := fun hu => k108 hu p11
    let p13 := fun hu => k348 hu p12 p5 p6 p7 a2
    let p14 := of_not_ne (fun hu => k346 p13 hu p5 p6 p7 a1 a2 p8)
    let p15 := fun hu => k98 p14 hu
    let p16 := of_not_ne (fun hu => k16 p15 hu p7)
    let p17 := fun hu => k159 p16 hu
    let p18 := of_not_ne (fun hu => k25 hu p17 p5)
    let p19 := fun hu => k203 p18 hu
    let p20 := fun hu => k276 hu a1
    let p21 := fun hu => k349 hu p19 p20 p8
    let p22 := of_not_ne (fun hu => k32 p13 hu p21)
    let p23 := fun hu => k239 p22 hu
    let p24 := fun hu => k303 hu a2
    let p25 := of_not_ne (fun hu => k58 hu p23 p24)
    let p26 := fun hu => k126 hu p25
    let p27 := fun hu => k104 p14 hu
    let p28 := fun hu => k242 p22 hu
    let p29 := of_not_ne (fun hu => k68 p27 p28 hu)
    let p30 := fun hu => k131 hu p29
    k9 p26 p1 p30
  have k351 : c 13 = 0 → c 18 ≠ 0 → c 2 ≠ 1 → c 27 ≠ 1 → c 32 ≠ 2 → c 5 ≠ 1 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k200 a0 hu
    let p1 := fun hu => k203 a0 hu
    let p2 := fun hu => k349 hu p1 a3 a6
    let p3 := of_not_ne (fun hu => k32 a1 hu p2)
    let p4 := fun hu => k215 hu p3
    let p5 := of_not_ne (fun hu => k28 p0 p4 hu)
    let p6 := fun hu => k103 hu p5
    let p7 := of_not_ne (fun hu => k4 hu a2 p6)
    let p8 := fun hu => k104 p7 hu
    let p9 := fun hu => k242 p3 hu
    let p10 := fun hu => k239 p3 hu
    let p11 := of_not_ne (fun hu => k58 hu p10 a4)
    let p12 := fun hu => k126 hu p11
    let p13 := of_not_ne (fun hu => k9 p12 a5 hu)
    let p14 := fun hu => k131 p13 hu
    k68 p8 p9 p14
  have k352 : c 8 = 1 → c 13 ≠ 0 → c 26 ≠ 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k162 a0 hu
    let p1 := of_not_ne (fun hu => k46 hu p0 a2)
    let p2 := fun hu => k149 hu p1
    let p3 := of_not_ne (fun hu => k13 p2 hu a4)
    let p4 := fun hu => k153 p3 hu
    let p5 := of_not_ne (fun hu => k62 a3 p4 hu)
    let p6 := fun hu => k159 a0 hu
    let p7 := of_not_ne (fun hu => k25 a1 p6 hu)
    let p8 := fun hu => k208 p7 hu
    let p9 := of_not_ne (fun hu => k60 hu a5 p8)
    let p10 := fun hu => k304 p9 hu
    let p11 := fun hu => k340 hu
    let p12 := of_not_ne (fun hu => k64 p10 p11 hu)
    k310 p5 p12
  have k353 : c 18 ≠ 0 → c 2 ≠ 1 → c 8 ≠ 0 → c 27 ≠ 1 → c 45 = 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 48 = 1 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k303 hu a4
    let p1 := fun hu => k136 hu a7
    let p2 := fun hu => k351 hu a0 a1 a3 p0 p1 a8
    let p3 := fun hu => k271 hu a4
    let p4 := fun hu => k307 hu a7
    let p5 := fun hu => k352 hu p2 p3 a5 a6 p4
    let p6 := of_not_ne (fun hu => k16 a2 p5 hu)
    let p7 := fun hu => k100 hu p6
    let p8 := of_not_ne (fun hu => k4 hu a1 p7)
    let p9 := fun hu => k101 p8 hu
    let p10 := fun hu => k160 p6 hu
    let p11 := of_not_ne (fun hu => k25 p2 hu p10)
    let p12 := fun hu => k201 p11 hu
    let p13 := of_not_ne (fun hu => k28 p9 p12 hu)
    let p14 := fun hu => k216 p13 hu
    let p15 := of_not_ne (fun hu => k32 a0 hu p14)
    let p16 := fun hu => k239 p15 hu
    let p17 := of_not_ne (fun hu => k58 hu p16 p0)
    let p18 := fun hu => k126 hu p17
    let p19 := fun hu => k104 p8 hu
    let p20 := fun hu => k242 p15 hu
    let p21 := of_not_ne (fun hu => k68 p19 p20 hu)
    let p22 := fun hu => k131 hu p21
    k9 p18 p1 p22
  have k354 : c 44 = 1 → c 45 = 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k323 hu a0
    let p1 := fun hu => k350 hu a0 a1 a2 a3 a4 a5
    let p2 := of_not_ne (fun hu => k72 hu p0 p1)
    let p3 := fun hu => k176 hu p2
    let p4 := fun hu => k316 hu p2
    let p5 := fun hu => k321 hu a5
    let p6 := of_not_ne (fun hu => k69 p4 hu p5)
    let p7 := fun hu => k108 hu p6
    let p8 := fun hu => k164 hu p2
    let p9 := fun hu => k276 hu a0
    let p10 := fun hu => k283 hu a5
    let p11 := of_not_ne (fun hu => k353 hu p7 p8 p9 a1 a2 a3 a4 p10)
    let p12 := fun hu => k226 hu p11
    let p13 := fun hu => k231 hu a1
    let p14 := of_not_ne (fun hu => k31 p12 hu p13)
    let p15 := fun hu => k171 hu p14
    let p16 := fun hu => k179 hu p11
    let p17 := fun hu => k183 hu a0
    let p18 := of_not_ne (fun hu => k22 p16 p17 hu)
    let p19 := fun hu => k169 hu p18
    k20 p3 p15 p19
  have k355 : c 43 = 2 → c 8 ≠ 0 → c 2 ≠ 1 → c 18 = 0 → c 45 = 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k166 hu a0
    let p1 := of_not_ne (fun hu => k16 a1 hu p0)
    let p2 := fun hu => k178 hu a0
    let p3 := of_not_ne (fun hu => k348 a3 a2 hu p2 p0 a4)
    let p4 := fun hu => k26 hu p3
    let p5 := fun hu => k271 hu a4
    k352 p1 p4 p5 a5 a6 a7
  have k356 : c 8 ≠ 0 → c 2 ≠ 1 → c 18 = 0 → c 43 ≠ 0 → c 45 = 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 33 ≠ 1 → c 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k355 hu a0 a1 a2 a4 a5 a6 a7
    let p1 := of_not_ne (fun hu => k72 a3 hu p0)
    let p2 := fun hu => k317 hu p1
    let p3 := of_not_ne (fun hu => k69 hu p2 a8)
    let p4 := fun hu => k107 hu p3
    let p5 := fun hu => k165 hu p1
    let p6 := of_not_ne (fun hu => k16 a0 p5 hu)
    let p7 := fun hu => k100 hu p6
    k4 p4 a1 p7
  have k357 : c 13 = 2 → c 21 ≠ 0 → c 33 ≠ 1 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k208 a0 hu
    let p1 := of_not_ne (fun hu => k60 hu a2 p0)
    let p2 := fun hu => k278 hu p1
    let p3 := fun hu => k205 a0 hu
    let p4 := of_not_ne (fun hu => k38 a1 hu p3)
    let p5 := fun hu => k255 p4 hu
    k51 p2 p5 a3
  have k358 : c 2 ≠ 1 → c 2 ≠ 2 → c 18 = 0 → c 43 ≠ 0 → c 45 = 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 33 ≠ 1 → c 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k4 hu a0 a1)
    let p1 := fun hu => k98 p0 hu
    k356 p1 a0 a2 a3 a4 a5 a6 a7 a8
  have k359 : c 2 = 1 → c 38 ≠ 0 → c 5 ≠ 1 → c 40 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k108 a0 hu
    let p1 := of_not_ne (fun hu => k69 hu p0 a3)
    let p2 := fun hu => k132 hu p1
    let p3 := fun hu => k105 a0 hu
    let p4 := of_not_ne (fun hu => k68 a1 p3 hu)
    let p5 := fun hu => k131 hu p4
    k9 p2 a2 p5
  have k360 : c 18 = 0 → c 45 = 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k241 a0 hu
    let p1 := fun hu => k136 hu a4
    let p2 := fun hu => k321 hu a5
    let p3 := fun hu => k359 hu p0 p1 p2
    let p4 := fun hu => k354 hu a1 a2 a3 a4 a5
    let p5 := fun hu => k327 hu a5
    let p6 := of_not_ne (fun hu => k74 hu p4 p5)
    let p7 := fun hu => k322 hu p6
    let p8 := fun hu => k307 hu a4
    let p9 := of_not_ne (fun hu => k356 hu p3 a0 p7 a1 a2 a3 p8 p2)
    let p10 := fun hu => k158 p9 hu
    let p11 := fun hu => k232 a0 hu
    let p12 := fun hu => k283 hu a5
    let p13 := fun hu => k357 hu p11 p8 p12
    let p14 := of_not_ne (fun hu => k25 p10 hu p13)
    let p15 := fun hu => k214 hu a0
    let p16 := of_not_ne (fun hu => k358 p3 hu a0 p7 a1 a2 a3 p8 p2)
    let p17 := fun hu => k103 p16 hu
    let p18 := of_not_ne (fun hu => k28 p15 hu p17)
    k201 p14 p18
  have k361 : c 18 = 2 → c 8 ≠ 2 → c 43 ≠ 0 → c 27 ≠ 0 → c 10 ≠ 0 → c 26 ≠ 2 → c 33 ≠ 1 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k237 a0 hu
    let p1 := of_not_ne (fun hu => k49 a3 hu p0)
    let p2 := fun hu => k273 p1 hu
    let p3 := of_not_ne (fun hu => k51 hu p2 a7)
    let p4 := fun hu => k254 hu p3
    let p5 := fun hu => k234 a0 hu
    let p6 := of_not_ne (fun hu => k38 p4 hu p5)
    let p7 := fun hu => k204 hu p6
    let p8 := fun hu => k357 hu p4 a6 a7
    let p9 := of_not_ne (fun hu => k25 hu p7 p8)
    let p10 := fun hu => k158 hu p9
    let p11 := of_not_ne (fun hu => k16 p10 hu a1)
    let p12 := fun hu => k162 p11 hu
    let p13 := of_not_ne (fun hu => k46 hu p12 a5)
    let p14 := fun hu => k173 hu p13
    let p15 := fun hu => k181 hu a0
    let p16 := of_not_ne (fun hu => k22 a4 hu p15)
    let p17 := fun hu => k168 hu p16
    let p18 := fun hu => k165 p11 hu
    let p19 := of_not_ne (fun hu => k72 a2 p18 hu)
    let p20 := fun hu => k178 hu p19
    k20 p14 p17 p20
  have k362 : c 18 = 1 → c 2 ≠ 1 → c 18 ≠ 0 → c 10 ≠ 0 → c 45 = 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 48 = 1 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k180 hu a0
    let p1 := fun hu => k231 hu a4
    let p2 := fun hu => k345 hu a2 p0 p1
    let p3 := of_not_ne (fun hu => k22 a3 p0 hu)
    let p4 := fun hu => k169 hu p3
    let p5 := of_not_ne (fun hu => k20 p2 hu p4)
    let p6 := fun hu => k236 a0 hu
    let p7 := of_not_ne (fun hu => k353 a2 a1 hu p6 a4 a5 a6 a7 a8)
    let p8 := fun hu => k161 p7 hu
    let p9 := fun hu => k271 hu a4
    let p10 := of_not_ne (fun hu => k46 p8 hu p9)
    k174 p5 p10
  have k363 : c 2 ≠ 1 → c 45 = 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k360 hu a1 a2 a3 a4 a5
    let p1 := fun hu => k354 hu a1 a2 a3 a4 a5
    let p2 := fun hu => k327 hu a5
    let p3 := of_not_ne (fun hu => k74 hu p1 p2)
    let p4 := fun hu => k182 hu p3
    let p5 := fun hu => k283 hu a5
    let p6 := fun hu => k362 hu a0 p0 p4 a1 a2 a3 a4 p5
    let p7 := of_not_ne (fun hu => k32 p0 p6 hu)
    let p8 := fun hu => k322 hu p3
    let p9 := fun hu => k275 hu p3
    let p10 := fun hu => k271 hu a1
    let p11 := fun hu => k307 hu a4
    let p12 := of_not_ne (fun hu => k361 p7 hu p8 p9 p4 p10 p11 p5)
    let p13 := fun hu => k100 hu p12
    let p14 := of_not_ne (fun hu => k4 hu a0 p13)
    let p15 := fun hu => k107 p14 hu
    let p16 := fun hu => k166 p12 hu
    let p17 := of_not_ne (fun hu => k72 p8 hu p16)
    let p18 := fun hu => k317 hu p17
    let p19 := fun hu => k321 hu a5
    k69 p15 p18 p19
  have k364 : c 18 = 2 → c 15 ≠ 1 → c 43 ≠ 0 → c 27 ≠ 0 → c 10 ≠ 0 → c 26 ≠ 2 → c 33 ≠ 1 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k237 a0 hu
    let p1 := of_not_ne (fun hu => k49 a3 hu p0)
    let p2 := fun hu => k273 p1 hu
    let p3 := of_not_ne (fun hu => k51 hu p2 a7)
    let p4 := fun hu => k254 hu p3
    let p5 := fun hu => k216 hu a0
    let p6 := of_not_ne (fun hu => k28 hu a1 p5)
    let p7 := fun hu => k200 hu p6
    let p8 := of_not_ne (fun hu => k361 a0 hu a2 a3 a4 a5 a6 a7)
    let p9 := fun hu => k160 p8 hu
    let p10 := of_not_ne (fun hu => k25 p7 hu p9)
    let p11 := fun hu => k204 p10 hu
    let p12 := fun hu => k234 a0 hu
    k38 p4 p11 p12
  have k365 : c 45 = 2 → c 34 ≠ 0 → c 7 ≠ 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k360 hu a0 a1 a2 a3 a4
    let p1 := of_not_ne (fun hu => k363 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => k102 p1 hu
    let p3 := fun hu => k354 hu a0 a1 a2 a3 a4
    let p4 := fun hu => k327 hu a4
    let p5 := of_not_ne (fun hu => k74 hu p3 p4)
    let p6 := fun hu => k322 hu p5
    let p7 := fun hu => k275 hu p5
    let p8 := fun hu => k182 hu p5
    let p9 := fun hu => k271 hu a0
    let p10 := fun hu => k307 hu a3
    let p11 := fun hu => k283 hu a4
    let p12 := fun hu => k364 hu p2 p6 p7 p8 p9 p10 p11
    let p13 := of_not_ne (fun hu => k32 p0 hu p12)
    let p14 := fun hu => k180 hu p13
    let p15 := fun hu => k231 hu a0
    let p16 := fun hu => k345 hu p0 p14 p15
    let p17 := of_not_ne (fun hu => k22 p8 p14 hu)
    let p18 := fun hu => k169 hu p17
    let p19 := of_not_ne (fun hu => k20 p16 hu p18)
    let p20 := fun hu => k174 p19 hu
    let p21 := of_not_ne (fun hu => k46 hu p20 p9)
    let p22 := fun hu => k161 hu p21
    let p23 := fun hu => k99 p1 hu
    let p24 := fun hu => k177 p19 hu
    let p25 := of_not_ne (fun hu => k72 p6 p24 hu)
    let p26 := fun hu => k166 hu p25
    k16 p22 p23 p26
  have k366 : c 38 = 0 → c 18 ≠ 2 → c 32 ≠ 0 → c 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k241 hu a0
    let p1 := of_not_ne (fun hu => k32 p0 hu a1)
    let p2 := fun hu => k239 p1 hu
    let p3 := fun hu => k129 hu a0
    let p4 := of_not_ne (fun hu => k9 p3 a3 hu)
    let p5 := fun hu => k128 p4 hu
    k58 a2 p2 p5
  have k367 : c 18 = 1 → c 38 ≠ 0 → c 10 ≠ 0 → c 26 = 1 → c 32 ≠ 0 → c 5 ≠ 1 → c 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k174 hu a3
    let p1 := fun hu => k180 hu a0
    let p2 := of_not_ne (fun hu => k22 a2 p1 hu)
    let p3 := fun hu => k169 hu p2
    let p4 := of_not_ne (fun hu => k20 hu p0 p3)
    let p5 := fun hu => k176 p4 hu
    let p6 := fun hu => k359 hu a1 a5 a6
    let p7 := fun hu => k242 a0 hu
    let p8 := of_not_ne (fun hu => k68 a1 p7 hu)
    let p9 := fun hu => k106 hu p8
    let p10 := of_not_ne (fun hu => k4 hu p6 p9)
    let p11 := fun hu => k107 p10 hu
    let p12 := of_not_ne (fun hu => k69 p11 hu a6)
    let p13 := fun hu => k317 p12 hu
    let p14 := fun hu => k98 p10 hu
    let p15 := fun hu => k162 hu a3
    let p16 := of_not_ne (fun hu => k16 p14 p15 hu)
    let p17 := fun hu => k166 p16 hu
    k72 p5 p13 p17
  have k368 : c 8 = 0 → c 13 ≠ 2 → c 15 ≠ 0 → c 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k158 a0 hu
    let p1 := of_not_ne (fun hu => k25 p0 hu a1)
    let p2 := fun hu => k201 p1 hu
    let p3 := fun hu => k98 hu a0
    let p4 := of_not_ne (fun hu => k4 p3 a3 hu)
    let p5 := fun hu => k103 p4 hu
    k28 a2 p2 p5
  have k369 : c 43 = 0 → c 10 ≠ 0 → c 9 ≠ 1 → c 44 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k322 a0 hu
    let p1 := of_not_ne (fun hu => k74 p0 hu a3)
    let p2 := fun hu => k183 hu p1
    let p3 := fun hu => k176 hu a0
    let p4 := of_not_ne (fun hu => k20 p3 a2 hu)
    let p5 := fun hu => k169 p4 hu
    k22 a1 p2 p5
  have k370 : c 18 ≠ 2 → c 10 ≠ 0 → c 26 = 1 → c 32 ≠ 0 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k136 hu a4
    let p1 := fun hu => k366 hu a0 a3 p0
    let p2 := fun hu => k321 hu a5
    let p3 := fun hu => k359 hu p1 p0 p2
    let p4 := fun hu => k367 hu p1 a1 a2 a3 p0 p2
    let p5 := of_not_ne (fun hu => k32 hu p4 a0)
    let p6 := fun hu => k232 p5 hu
    let p7 := fun hu => k307 hu a4
    let p8 := fun hu => k283 hu a5
    let p9 := fun hu => k357 hu p6 p7 p8
    let p10 := fun hu => k214 hu p5
    let p11 := fun hu => k368 hu p9 p10 p3
    let p12 := fun hu => k162 hu a2
    let p13 := of_not_ne (fun hu => k16 p11 p12 hu)
    let p14 := fun hu => k100 hu p13
    let p15 := of_not_ne (fun hu => k4 hu p3 p14)
    let p16 := fun hu => k107 p15 hu
    let p17 := fun hu => k174 hu a2
    let p18 := fun hu => k327 hu a5
    let p19 := fun hu => k369 hu a1 p17 p18
    let p20 := fun hu => k166 p13 hu
    let p21 := of_not_ne (fun hu => k72 p19 hu p20)
    let p22 := fun hu => k317 hu p21
    k69 p16 p22 p2
  have k371 : c 10 ≠ 0 → c 26 = 1 → c 26 ≠ 2 → c 32 ≠ 0 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k370 hu a0 a1 a3 a4 a5)
    let p1 := fun hu => k174 hu a1
    let p2 := fun hu => k327 hu a5
    let p3 := fun hu => k369 hu a0 p1 p2
    let p4 := fun hu => k181 hu p0
    let p5 := of_not_ne (fun hu => k22 a0 hu p4)
    let p6 := fun hu => k183 p5 hu
    let p7 := of_not_ne (fun hu => k74 hu p6 p2)
    let p8 := fun hu => k275 hu p7
    let p9 := fun hu => k307 hu a4
    let p10 := fun hu => k283 hu a5
    let p11 := of_not_ne (fun hu => k364 p0 hu p3 p8 a0 a2 p9 p10)
    let p12 := fun hu => k102 hu p11
    let p13 := of_not_ne (fun hu => k361 p0 hu p3 p8 a0 a2 p9 p10)
    let p14 := fun hu => k100 hu p13
    let p15 := of_not_ne (fun hu => k4 hu p12 p14)
    let p16 := fun hu => k107 p15 hu
    let p17 := fun hu => k166 p13 hu
    let p18 := of_not_ne (fun hu => k72 p3 hu p17)
    let p19 := fun hu => k317 hu p18
    let p20 := fun hu => k321 hu a5
    k69 p16 p19 p20
  have k372 : c 26 ≠ 2 → c 45 = 0 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k269 hu a1
    let p1 := of_not_ne (fun hu => k46 p0 hu a0)
    let p2 := fun hu => k301 hu a1
    let p3 := of_not_ne (fun hu => k371 hu p1 a0 p2 a2 a3)
    let p4 := fun hu => k182 p3 hu
    let p5 := fun hu => k327 hu a3
    let p6 := of_not_ne (fun hu => k74 p4 hu p5)
    let p7 := fun hu => k323 hu p6
    let p8 := fun hu => k167 hu p3
    let p9 := fun hu => k174 hu p1
    let p10 := of_not_ne (fun hu => k20 p8 p9 hu)
    let p11 := fun hu => k178 p10 hu
    let p12 := of_not_ne (fun hu => k72 hu p7 p11)
    let p13 := fun hu => k316 hu p12
    let p14 := fun hu => k321 hu a3
    let p15 := of_not_ne (fun hu => k69 p13 hu p14)
    let p16 := fun hu => k108 hu p15
    let p17 := fun hu => k164 hu p12
    let p18 := fun hu => k162 hu p1
    let p19 := of_not_ne (fun hu => k16 p17 p18 hu)
    let p20 := fun hu => k100 hu p19
    let p21 := of_not_ne (fun hu => k4 hu p16 p20)
    let p22 := fun hu => k101 p21 hu
    let p23 := fun hu => k179 p3 hu
    let p24 := fun hu => k276 hu p6
    let p25 := fun hu => k229 hu a1
    let p26 := fun hu => k172 p10 hu
    let p27 := of_not_ne (fun hu => k31 p25 hu p26)
    let p28 := fun hu => k227 p27 hu
    let p29 := of_not_ne (fun hu => k32 p23 p28 hu)
    let p30 := fun hu => k240 p29 hu
    let p31 := fun hu => k136 hu a2
    let p32 := fun hu => k283 hu a3
    let p33 := fun hu => k351 hu p23 p16 p24 p30 p31 p32
    let p34 := fun hu => k160 p19 hu
    let p35 := of_not_ne (fun hu => k25 p33 hu p34)
    let p36 := fun hu => k201 p35 hu
    let p37 := fun hu => k216 hu p29
    k28 p22 p36 p37
  have k373 : c 12 = 2 → c 30 ≠ 1 → c 23 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k196 a0 hu
    let p1 := of_not_ne (fun hu => k55 hu a1 p0)
    let p2 := fun hu => k289 p1 hu
    let p3 := fun hu => k193 a0 hu
    let p4 := of_not_ne (fun hu => k41 a2 hu p3)
    let p5 := fun hu => k259 p4 hu
    k66 p2 p5 a3
  have k374 : c 12 = 0 → c 30 ≠ 1 → c 46 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k286 hu a2
    let p2 := of_not_ne (fun hu => k54 hu p0 p1)
    let p3 := fun hu => k186 hu p2
    let p4 := fun hu => k140 hu a0
    let p5 := fun hu => k145 hu a2
    let p6 := of_not_ne (fun hu => k11 p4 hu p5)
    let p7 := fun hu => k138 p6 hu
    let p8 := fun hu => k194 a0 hu
    let p9 := of_not_ne (fun hu => k55 p8 a1 hu)
    let p10 := fun hu => k190 hu p9
    k23 p3 p7 p10
  have k375 : c 20 ≠ 1 → c 41 ≠ 1 → c 20 ≠ 2 → c 1 ≠ 0 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k36 hu a0 a2)
    let p1 := fun hu => k251 p0 hu
    let p2 := fun hu => k343 hu a3 a0 a4
    k70 p1 a1 p2
  have k376 : c 30 ≠ 1 → c 25 ≠ 2 → c 20 ≠ 2 → c 1 ≠ 0 → c 23 ≠ 0 → c 46 = 2 → c 47 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k374 hu a0 a5
    let p1 := fun hu => k314 hu a6
    let p2 := fun hu => k373 hu a0 a4 p1
    let p3 := of_not_ne (fun hu => k24 p0 hu p2)
    let p4 := fun hu => k198 p3 hu
    let p5 := fun hu => k225 hu a6
    let p6 := of_not_ne (fun hu => k375 hu p4 a2 a3 p5)
    let p7 := fun hu => k218 hu p6
    let p8 := of_not_ne (fun hu => k29 hu p7 p5)
    let p9 := fun hu => k220 p8 hu
    let p10 := of_not_ne (fun hu => k44 p9 hu a1)
    let p11 := fun hu => k267 p10 hu
    let p12 := of_not_ne (fun hu => k66 hu p11 p1)
    let p13 := fun hu => k289 hu p12
    let p14 := fun hu => k335 hu
    let p15 := fun hu => k264 p10 hu
    let p16 := of_not_ne (fun hu => k65 p14 p15 hu)
    let p17 := fun hu => k288 hu p16
    k55 p13 a0 p17
  have k377 : c 12 = 0 → c 41 ≠ 1 → c 1 ≠ 0 → c 6 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k140 hu a0
    let p1 := of_not_ne (fun hu => k11 p0 hu a3)
    let p2 := fun hu => k87 hu p1
    let p3 := fun hu => k197 a0 hu
    let p4 := of_not_ne (fun hu => k70 p3 a1 hu)
    let p5 := fun hu => k97 hu p4
    k2 a2 p2 p5
  have k378 : c 20 = 1 → c 12 ≠ 1 → c 4 ≠ 2 → c 6 ≠ 2 → c 47 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k252 a0 hu
    let p1 := fun hu => k218 hu a0
    let p2 := fun hu => k225 hu a4
    let p3 := of_not_ne (fun hu => k29 hu p1 p2)
    let p4 := fun hu => k89 hu p3
    let p5 := fun hu => k377 hu p0 p4 a3
    let p6 := of_not_ne (fun hu => k24 p5 a1 hu)
    let p7 := fun hu => k199 p6 hu
    let p8 := of_not_ne (fun hu => k70 hu p0 p7)
    let p9 := fun hu => k123 hu p8
    let p10 := of_not_ne (fun hu => k8 p9 hu a2)
    let p11 := fun hu => k220 p3 hu
    let p12 := fun hu => k334 hu
    let p13 := fun hu => k249 a0 hu
    let p14 := of_not_ne (fun hu => k43 p12 p13 hu)
    let p15 := fun hu => k262 p14 hu
    let p16 := of_not_ne (fun hu => k44 p11 hu p15)
    let p17 := fun hu => k267 p16 hu
    let p18 := fun hu => k314 hu a4
    let p19 := of_not_ne (fun hu => k66 hu p17 p18)
    let p20 := fun hu => k258 hu p19
    let p21 := fun hu => k193 p6 hu
    let p22 := of_not_ne (fun hu => k41 p20 hu p21)
    k118 p10 p22
  have k379 : c 41 ≠ 1 → c 1 ≠ 0 → c 20 ≠ 1 → c 33 = 2 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k343 hu a1 a2 a4
    let p1 := of_not_ne (fun hu => k70 hu a0 p0)
    let p2 := fun hu => k123 hu p1
    let p3 := fun hu => k122 hu a3
    let p4 := of_not_ne (fun hu => k8 p2 hu p3)
    let p5 := fun hu => k336 hu
    let p6 := fun hu => k113 hu a3
    let p7 := of_not_ne (fun hu => k7 hu p5 p6)
    let p8 := fun hu => k110 p7 hu
    let p9 := of_not_ne (fun hu => k375 a2 a0 hu a1 a4)
    let p10 := fun hu => k248 p9 hu
    let p11 := of_not_ne (fun hu => k40 p8 hu p10)
    k115 p4 p11
  have k380 : c 30 ≠ 1 → c 23 ≠ 0 → c 12 ≠ 1 → c 46 = 2 → c 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k374 hu a0 a3
    let p1 := fun hu => k373 hu a0 a1 a4
    k24 p0 a2 p1
  have k381 : c 25 = 1 → c 20 ≠ 1 → c 16 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k221 hu a0
    let p1 := of_not_ne (fun hu => k29 hu p0 a2)
    let p2 := fun hu => k217 p1 hu
    let p3 := fun hu => k334 hu
    let p4 := fun hu => k261 hu a0
    let p5 := of_not_ne (fun hu => k43 p3 p4 hu)
    let p6 := fun hu => k250 hu p5
    k36 p2 a1 p6
  have k382 : c 12 ≠ 1 → c 33 = 2 → c 46 = 2 → c 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k122 hu a1
    let p1 := fun hu => k145 hu a2
    let p2 := fun hu => k378 hu a0 p0 p1 a3
    let p3 := fun hu => k225 hu a3
    let p4 := fun hu => k381 hu p2 p3
    let p5 := fun hu => k314 hu a3
    let p6 := fun hu => k342 hu p4 p5
    let p7 := of_not_ne (fun hu => k380 p6 hu a0 a2 p5)
    let p8 := fun hu => k117 hu p7
    let p9 := of_not_ne (fun hu => k8 p8 hu p0)
    let p10 := fun hu => k124 p9 hu
    let p11 := of_not_ne (fun hu => k379 p10 hu p2 a1 p3)
    let p12 := fun hu => k374 hu p6 a2
    let p13 := of_not_ne (fun hu => k24 p12 a0 hu)
    let p14 := fun hu => k199 p13 hu
    let p15 := of_not_ne (fun hu => k70 hu p10 p14)
    k95 p11 p15
  have k383 : c 33 = 2 → c 46 = 2 → c 47 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k382 hu a0 a1 a2)
    let p1 := fun hu => k195 p0 hu
    let p2 := fun hu => k334 hu
    let p3 := fun hu => k198 p0 hu
    let p4 := fun hu => k141 hu p0
    let p5 := fun hu => k145 hu a1
    let p6 := of_not_ne (fun hu => k11 hu p4 p5)
    let p7 := fun hu => k86 hu p6
    let p8 := fun hu => k225 hu a2
    let p9 := of_not_ne (fun hu => k379 p3 p7 hu a0 p8)
    let p10 := fun hu => k249 p9 hu
    let p11 := of_not_ne (fun hu => k43 p2 p10 hu)
    let p12 := fun hu => k262 p11 hu
    let p13 := fun hu => k37 p9 hu
    let p14 := of_not_ne (fun hu => k376 p1 p12 p13 p7 hu a1 a2)
    let p15 := fun hu => k258 p14 hu
    let p16 := fun hu => k218 hu p9
    let p17 := of_not_ne (fun hu => k29 hu p16 p8)
    let p18 := fun hu => k220 p17 hu
    let p19 := of_not_ne (fun hu => k44 p18 hu p12)
    let p20 := fun hu => k267 p19 hu
    let p21 := fun hu => k314 hu a2
    k66 p15 p20 p21
  have k384 : c 10 = 0 → c 13 ≠ 0 → c 9 ≠ 2 → c 8 ≠ 2 → c 32 ≠ 0 → c 17 ≠ 0 → c 5 ≠ 1 → c 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k167 hu a0
    let p1 := of_not_ne (fun hu => k20 p0 hu a2)
    let p2 := fun hu => k171 p1 hu
    let p3 := of_not_ne (fun hu => k31 a5 p2 hu)
    let p4 := fun hu => k228 p3 hu
    let p5 := fun hu => k366 hu p4 a4 a6
    let p6 := fun hu => k359 hu p5 a6 a7
    let p7 := fun hu => k179 a0 hu
    let p8 := of_not_ne (fun hu => k32 p7 hu p4)
    let p9 := fun hu => k242 p8 hu
    let p10 := of_not_ne (fun hu => k68 p5 p9 hu)
    let p11 := fun hu => k106 hu p10
    let p12 := of_not_ne (fun hu => k4 hu p6 p11)
    let p13 := fun hu => k98 p12 hu
    let p14 := of_not_ne (fun hu => k16 p13 hu a3)
    let p15 := fun hu => k159 p14 hu
    let p16 := fun hu => k101 p12 hu
    let p17 := fun hu => k215 hu p8
    let p18 := of_not_ne (fun hu => k28 p16 p17 hu)
    let p19 := fun hu => k202 hu p18
    k25 a1 p15 p19
  have k385 : c 18 = 2 → c 10 ≠ 0 → c 27 ≠ 1 → c 44 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k237 a0 hu
    let p1 := of_not_ne (fun hu => k49 hu a2 p0)
    let p2 := fun hu => k275 p1 hu
    let p3 := fun hu => k181 hu a0
    let p4 := of_not_ne (fun hu => k22 a1 hu p3)
    let p5 := fun hu => k183 p4 hu
    k74 p2 p5 a3
  have k386 : c 18 = 1 → c 2 ≠ 1 → c 38 ≠ 0 → c 13 ≠ 0 → c 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k242 a0 hu
    let p1 := of_not_ne (fun hu => k68 a2 p0 hu)
    let p2 := fun hu => k106 hu p1
    let p3 := of_not_ne (fun hu => k4 hu a1 p2)
    let p4 := fun hu => k98 p3 hu
    let p5 := of_not_ne (fun hu => k16 p4 hu a4)
    let p6 := fun hu => k159 p5 hu
    let p7 := fun hu => k101 p3 hu
    let p8 := fun hu => k215 hu a0
    let p9 := of_not_ne (fun hu => k28 p7 p8 hu)
    let p10 := fun hu => k202 hu p9
    k25 a3 p6 p10
  have k387 : c 46 = 2 → c 47 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k307 hu a2
    let p1 := fun hu => k383 hu a0 a1
    let p2 := of_not_ne (fun hu => k60 hu p0 p1)
    let p3 := fun hu => k206 hu p2
    let p4 := fun hu => k329 hu a2
    let p5 := fun hu => k337 hu
    let p6 := fun hu => k213 hu a0
    let p7 := of_not_ne (fun hu => k27 hu p5 p6)
    let p8 := fun hu => k209 p7 hu
    let p9 := fun hu => k157 hu a1
    let p10 := fun hu => k365 hu p8 p9 a2 a3
    let p11 := of_not_ne (fun hu => k77 hu p4 p10)
    let p12 := of_not_ne (fun hu => k372 hu p11 a2 a3)
    let p13 := fun hu => k175 hu p12
    let p14 := fun hu => k163 hu p12
    let p15 := fun hu => k301 hu p11
    let p16 := fun hu => k229 hu p11
    let p17 := fun hu => k136 hu a2
    let p18 := fun hu => k321 hu a3
    let p19 := fun hu => k384 hu p3 p13 p14 p15 p16 p17 p18
    let p20 := fun hu => k278 hu p2
    let p21 := fun hu => k283 hu a3
    let p22 := of_not_ne (fun hu => k51 p20 hu p21)
    let p23 := fun hu => k273 hu p22
    let p24 := fun hu => k327 hu a3
    let p25 := fun hu => k385 hu p19 p23 p24
    let p26 := fun hu => k366 hu p25 p15 p17
    let p27 := fun hu => k359 hu p26 p17 p18
    let p28 := fun hu => k386 hu p27 p26 p3 p14
    let p29 := of_not_ne (fun hu => k32 hu p28 p25)
    let p30 := fun hu => k232 p29 hu
    let p31 := fun hu => k357 hu p30 p0 p21
    let p32 := fun hu => k214 hu p29
    let p33 := fun hu => k368 hu p31 p32 p27
    let p34 := of_not_ne (fun hu => k16 p33 hu p14)
    let p35 := of_not_ne (fun hu => k25 p3 hu p31)
    k159 p34 p35
  have k388 : c 12 = 1 → c 1 ≠ 0 → c 33 = 2 → c 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k198 a0 hu
    let p1 := fun hu => k225 hu a3
    let p2 := of_not_ne (fun hu => k379 p0 a1 hu a2 p1)
    let p3 := fun hu => k218 hu p2
    let p4 := of_not_ne (fun hu => k29 hu p3 p1)
    let p5 := fun hu => k220 p4 hu
    let p6 := fun hu => k334 hu
    let p7 := fun hu => k249 p2 hu
    let p8 := of_not_ne (fun hu => k43 p6 p7 hu)
    let p9 := fun hu => k262 p8 hu
    let p10 := of_not_ne (fun hu => k44 p5 hu p9)
    let p11 := fun hu => k267 p10 hu
    let p12 := fun hu => k314 hu a3
    let p13 := of_not_ne (fun hu => k66 hu p11 p12)
    let p14 := fun hu => k289 hu p13
    let p15 := fun hu => k195 a0 hu
    let p16 := fun hu => k335 hu
    let p17 := fun hu => k264 p10 hu
    let p18 := of_not_ne (fun hu => k65 p16 p17 hu)
    let p19 := fun hu => k288 hu p18
    k55 p14 p15 p19
  have k389 : c 25 = 1 → c 12 ≠ 1 → c 4 ≠ 2 → c 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k338 hu
    let p1 := fun hu => k335 hu
    let p2 := fun hu => k264 a0 hu
    let p3 := of_not_ne (fun hu => k65 p1 p2 hu)
    let p4 := fun hu => k244 hu p3
    let p5 := of_not_ne (fun hu => k35 hu p0 p4)
    let p6 := fun hu => k185 hu p5
    let p7 := fun hu => k267 a0 hu
    let p8 := fun hu => k314 hu a3
    let p9 := of_not_ne (fun hu => k66 hu p7 p8)
    let p10 := fun hu => k289 hu p9
    let p11 := fun hu => k288 hu p3
    let p12 := of_not_ne (fun hu => k55 p10 hu p11)
    let p13 := fun hu => k189 hu p12
    let p14 := fun hu => k225 hu a3
    let p15 := of_not_ne (fun hu => k381 a0 hu p14)
    let p16 := of_not_ne (fun hu => k378 p15 a1 a2 hu a3)
    let p17 := fun hu => k139 p16 hu
    k23 p6 p13 p17
  have k390 : c 20 = 1 → c 25 ≠ 1 → c 16 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k218 hu a0
    let p1 := of_not_ne (fun hu => k29 hu p0 a2)
    let p2 := fun hu => k220 p1 hu
    let p3 := fun hu => k334 hu
    let p4 := fun hu => k249 a0 hu
    let p5 := of_not_ne (fun hu => k43 p3 p4 hu)
    let p6 := fun hu => k262 p5 hu
    k44 p2 a1 p6
  have k391 : c 46 = 1 → c 33 = 2 → c 47 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k144 hu a0
    let p1 := fun hu => k296 hu a0
    let p2 := fun hu => k300 hu a2
    let p3 := of_not_ne (fun hu => k57 hu p1 p2)
    let p4 := fun hu => k92 hu p3
    let p5 := fun hu => k388 hu p4 a1 a2
    let p6 := fun hu => k122 hu a1
    let p7 := fun hu => k389 hu p5 p6 a2
    let p8 := fun hu => k225 hu a2
    let p9 := fun hu => k390 hu p7 p8
    let p10 := of_not_ne (fun hu => k379 hu p4 p9 a1 p8)
    let p11 := fun hu => k96 hu p10
    let p12 := of_not_ne (fun hu => k2 p4 p11 hu)
    let p13 := fun hu => k88 p12 hu
    let p14 := of_not_ne (fun hu => k11 hu p0 p13)
    let p15 := fun hu => k314 hu a2
    let p16 := fun hu => k342 hu p7 p15
    let p17 := fun hu => k124 hu p10
    let p18 := of_not_ne (fun hu => k8 hu p17 p6)
    let p19 := fun hu => k117 p18 hu
    let p20 := fun hu => k373 hu p16 p19 p15
    let p21 := of_not_ne (fun hu => k24 hu p5 p20)
    k140 p14 p21
  have k392 : c 33 = 2 → c 46 ≠ 2 → c 47 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k340 hu
    let p1 := fun hu => k305 a0 hu
    let p2 := of_not_ne (fun hu => k64 hu p0 p1)
    let p3 := fun hu => k309 hu p2
    let p4 := fun hu => k391 hu a0 a2
    let p5 := of_not_ne (fun hu => k79 hu p4 a1)
    let p6 := fun hu => k295 hu p5
    let p7 := fun hu => k300 hu a2
    let p8 := of_not_ne (fun hu => k57 p6 hu p7)
    let p9 := fun hu => k293 p8 hu
    let p10 := fun hu => k212 hu p5
    let p11 := fun hu => k337 hu
    let p12 := of_not_ne (fun hu => k27 p10 p11 hu)
    let p13 := fun hu => k210 p12 hu
    k62 p3 p9 p13
  have k393 : c 38 ≠ 0 → c 18 ≠ 2 → c 8 ≠ 2 → c 13 ≠ 0 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k136 hu a4
    let p1 := fun hu => k321 hu a5
    let p2 := fun hu => k359 hu a0 p0 p1
    let p3 := fun hu => k386 hu p2 a0 a3 a2
    let p4 := of_not_ne (fun hu => k32 hu p3 a1)
    let p5 := fun hu => k232 p4 hu
    let p6 := fun hu => k307 hu a4
    let p7 := fun hu => k283 hu a5
    let p8 := fun hu => k357 hu p5 p6 p7
    let p9 := fun hu => k214 hu p4
    let p10 := fun hu => k368 hu p8 p9 p2
    let p11 := of_not_ne (fun hu => k16 p10 hu a2)
    let p12 := of_not_ne (fun hu => k25 a3 hu p8)
    k159 p11 p12
  have k394 : c 41 = 0 → c 30 ≠ 1 → c 12 ≠ 1 → c 11 ≠ 2 → c 6 ≠ 0 → c 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k197 hu a0
    let p1 := of_not_ne (fun hu => k24 p0 a2 hu)
    let p2 := fun hu => k196 p1 hu
    let p3 := of_not_ne (fun hu => k55 hu a1 p2)
    let p4 := fun hu => k188 hu p3
    let p5 := fun hu => k95 hu a0
    let p6 := of_not_ne (fun hu => k2 p5 a5 hu)
    let p7 := fun hu => k88 p6 hu
    let p8 := of_not_ne (fun hu => k11 a4 hu p7)
    let p9 := fun hu => k138 p8 hu
    k23 p4 p9 a3
  have k395 : c 4 = 1 → c 41 ≠ 0 → c 20 ≠ 1 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k115 a0 hu
    let p1 := of_not_ne (fun hu => k40 hu p0 a3)
    let p2 := fun hu => k246 hu p1
    let p3 := fun hu => k124 a0 hu
    let p4 := of_not_ne (fun hu => k70 a1 p3 hu)
    let p5 := fun hu => k253 hu p4
    k36 p2 a2 p5
  have k396 : c 25 ≠ 1 → c 12 ≠ 1 → c 11 ≠ 2 → c 6 ≠ 0 → c 1 ≠ 1 → c 23 ≠ 1 → c 22 ≠ 2 → c 4 ≠ 0 → c 37 ≠ 2 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k342 hu a0 a8
    let p1 := fun hu => k394 hu p0 a1 a2 a3 a4
    let p2 := fun hu => k390 hu a0 a9
    let p3 := fun hu => k395 hu p1 p2 a6
    let p4 := of_not_ne (fun hu => k8 a7 p3 hu)
    let p5 := fun hu => k119 p4 hu
    let p6 := of_not_ne (fun hu => k41 hu a5 p5)
    let p7 := fun hu => k191 hu p6
    let p8 := of_not_ne (fun hu => k24 p7 a1 hu)
    let p9 := fun hu => k196 p8 hu
    let p10 := of_not_ne (fun hu => k55 hu p0 p9)
    let p11 := fun hu => k188 hu p10
    let p12 := fun hu => k142 hu p8
    let p13 := of_not_ne (fun hu => k11 a3 hu p12)
    let p14 := fun hu => k138 p13 hu
    k23 p11 p14 a2
  have k397 : c 12 ≠ 1 → c 11 ≠ 2 → c 6 ≠ 0 → c 1 ≠ 1 → c 23 ≠ 1 → c 22 ≠ 2 → c 4 ≠ 0 → c 47 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k314 hu a7
    let p1 := fun hu => k225 hu a7
    let p2 := of_not_ne (fun hu => k396 hu a0 a1 a2 a3 a4 a5 a6 p0 p1)
    let p3 := fun hu => k267 p2 hu
    let p4 := of_not_ne (fun hu => k66 hu p3 p0)
    let p5 := fun hu => k258 hu p4
    let p6 := of_not_ne (fun hu => k389 p2 a0 hu a7)
    let p7 := fun hu => k119 p6 hu
    k41 p5 a4 p7
  have k398 : c 34 = 0 → c 22 ≠ 2 → c 4 ≠ 0 → c 46 ≠ 2 → c 47 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k292 hu a0
    let p1 := fun hu => k300 hu a4
    let p2 := of_not_ne (fun hu => k57 p0 hu p1)
    let p3 := fun hu => k93 hu p2
    let p4 := fun hu => k296 p2 hu
    let p5 := of_not_ne (fun hu => k79 hu p4 a3)
    let p6 := fun hu => k143 hu p5
    let p7 := fun hu => k285 hu p5
    let p8 := fun hu => k339 hu
    let p9 := of_not_ne (fun hu => k54 p7 p8 hu)
    let p10 := fun hu => k187 hu p9
    let p11 := fun hu => k152 hu a0
    let p12 := fun hu => k157 hu a4
    let p13 := of_not_ne (fun hu => k13 p11 hu p12)
    let p14 := fun hu => k147 p13 hu
    let p15 := of_not_ne (fun hu => k397 hu p10 p6 p3 p14 a1 a2 a4)
    let p16 := fun hu => k141 hu p15
    let p17 := of_not_ne (fun hu => k11 p6 p16 hu)
    let p18 := fun hu => k88 hu p17
    let p19 := of_not_ne (fun hu => k2 hu p3 p18)
    let p20 := fun hu => k95 p19 hu
    let p21 := fun hu => k89 p19 hu
    let p22 := fun hu => k225 hu a4
    let p23 := of_not_ne (fun hu => k29 p21 hu p22)
    let p24 := fun hu => k218 p23 hu
    let p25 := fun hu => k395 hu p20 p24 a1
    let p26 := fun hu => k198 p15 hu
    let p27 := of_not_ne (fun hu => k70 p20 p26 hu)
    let p28 := fun hu => k125 hu p27
    k8 a2 p25 p28
  have k399 : c 8 ≠ 2 → c 47 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k307 hu a2
    let p1 := fun hu => k387 hu a1 a2 a3
    let p2 := fun hu => k392 hu p1 a1
    let p3 := of_not_ne (fun hu => k60 hu p0 p2)
    let p4 := fun hu => k206 hu p3
    let p5 := fun hu => k329 hu a2
    let p6 := fun hu => k112 hu p3
    let p7 := fun hu => k336 hu
    let p8 := of_not_ne (fun hu => k7 p6 p7 hu)
    let p9 := fun hu => k111 p8 hu
    let p10 := fun hu => k120 hu p3
    let p11 := fun hu => k398 hu p9 p10 p1 a1
    let p12 := fun hu => k157 hu a1
    let p13 := fun hu => k365 hu p11 p12 a2 a3
    let p14 := of_not_ne (fun hu => k77 hu p5 p13)
    let p15 := of_not_ne (fun hu => k372 hu p14 a2 a3)
    let p16 := fun hu => k175 hu p15
    let p17 := fun hu => k301 hu p14
    let p18 := fun hu => k229 hu p14
    let p19 := fun hu => k136 hu a2
    let p20 := fun hu => k321 hu a3
    let p21 := fun hu => k384 hu p4 p16 a0 p17 p18 p19 p20
    let p22 := fun hu => k278 hu p3
    let p23 := fun hu => k283 hu a3
    let p24 := of_not_ne (fun hu => k51 p22 hu p23)
    let p25 := fun hu => k273 hu p24
    let p26 := fun hu => k327 hu a3
    let p27 := fun hu => k385 hu p21 p25 p26
    let p28 := of_not_ne (fun hu => k393 hu p27 a0 p4 a2 a3)
    k366 p28 p27 p17 p19
  have k400 : c 47 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k399 hu a0 a1 a2)
    let p1 := fun hu => k163 p0 hu
    let p2 := fun hu => k372 p1 hu a1 a2
    let p3 := fun hu => k329 hu a1
    let p4 := of_not_ne (fun hu => k77 p2 p3 hu)
    let p5 := fun hu => k157 hu a0
    let p6 := of_not_ne (fun hu => k365 p4 hu p5 a1 a2)
    let p7 := fun hu => k307 hu a1
    let p8 := fun hu => k387 hu a0 a1 a2
    let p9 := fun hu => k392 hu p8 a0
    let p10 := of_not_ne (fun hu => k60 hu p7 p9)
    let p11 := fun hu => k112 hu p10
    let p12 := fun hu => k336 hu
    let p13 := of_not_ne (fun hu => k7 p11 p12 hu)
    let p14 := fun hu => k111 p13 hu
    let p15 := fun hu => k120 hu p10
    k398 p6 p14 p15 p8 a0
  have k401 : c 32 ≠ 0 → c 18 ≠ 2 → c 32 ≠ 2 → c 17 ≠ 2 → c 43 ≠ 2 → c 2 ≠ 2 → c 5 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k366 hu a1 a0 a6
    let p1 := fun hu => k321 hu a7
    let p2 := fun hu => k359 hu p0 a6 p1
    let p3 := of_not_ne (fun hu => k4 hu p2 a5)
    let p4 := fun hu => k107 p3 hu
    let p5 := of_not_ne (fun hu => k69 p4 hu p1)
    let p6 := of_not_ne (fun hu => k58 a0 hu a2)
    let p7 := fun hu => k239 hu p6
    let p8 := of_not_ne (fun hu => k32 hu p7 a1)
    let p9 := fun hu => k179 hu p8
    let p10 := fun hu => k226 hu p8
    let p11 := of_not_ne (fun hu => k31 p10 hu a3)
    let p12 := fun hu => k171 hu p11
    let p13 := fun hu => k327 hu a7
    let p14 := fun hu => k369 hu p9 p12 p13
    let p15 := of_not_ne (fun hu => k72 p14 hu a4)
    k317 p5 p15
  have k402 : c 18 ≠ 2 → c 32 ≠ 2 → c 17 ≠ 2 → c 43 ≠ 2 → c 2 ≠ 2 → c 5 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k401 hu a0 a1 a2 a3 a4 a5 a6)
    let p1 := fun hu => k238 hu p0
    let p2 := of_not_ne (fun hu => k32 p1 hu a0)
    let p3 := fun hu => k242 p2 hu
    let p4 := fun hu => k126 hu p0
    let p5 := of_not_ne (fun hu => k9 p4 a5 hu)
    let p6 := fun hu => k131 p5 hu
    let p7 := of_not_ne (fun hu => k68 hu p3 p6)
    let p8 := fun hu => k104 hu p7
    let p9 := of_not_ne (fun hu => k4 p8 hu a4)
    let p10 := fun hu => k108 p9 hu
    let p11 := fun hu => k321 hu a6
    let p12 := of_not_ne (fun hu => k69 hu p10 p11)
    let p13 := fun hu => k316 p12 hu
    let p14 := of_not_ne (fun hu => k72 p13 hu a3)
    let p15 := fun hu => k323 p14 hu
    let p16 := fun hu => k327 hu a6
    let p17 := of_not_ne (fun hu => k74 hu p15 p16)
    let p18 := fun hu => k182 hu p17
    let p19 := fun hu => k180 hu p2
    let p20 := fun hu => k345 hu p1 p19 a2
    let p21 := fun hu => k177 hu p14
    let p22 := of_not_ne (fun hu => k20 p20 p21 hu)
    let p23 := fun hu => k169 p22 hu
    k22 p18 p19 p23
  have k403 : c 44 = 1 → c 18 = 2 → c 43 ≠ 2 → c 13 ≠ 2 → c 2 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k323 hu a0
    let p1 := of_not_ne (fun hu => k72 hu p0 a2)
    let p2 := fun hu => k316 hu p1
    let p3 := fun hu => k321 hu a5
    let p4 := of_not_ne (fun hu => k69 p2 hu p3)
    let p5 := fun hu => k108 hu p4
    let p6 := of_not_ne (fun hu => k4 hu p5 a4)
    let p7 := fun hu => k276 hu a0
    let p8 := fun hu => k283 hu a5
    let p9 := of_not_ne (fun hu => k349 a1 hu p7 p8)
    let p10 := fun hu => k203 hu p9
    let p11 := of_not_ne (fun hu => k25 p10 hu a3)
    let p12 := fun hu => k201 p11 hu
    let p13 := fun hu => k216 hu a1
    let p14 := of_not_ne (fun hu => k28 hu p12 p13)
    k101 p6 p14
  have k404 : c 8 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k163 a0 hu
    let p1 := fun hu => k372 p0 hu a1 a2
    let p2 := fun hu => k329 hu a1
    let p3 := of_not_ne (fun hu => k77 p1 p2 hu)
    let p4 := fun hu => k303 hu p3
    let p5 := fun hu => k231 hu p3
    let p6 := fun hu => k166 a0 hu
    let p7 := fun hu => k100 hu a0
    let p8 := fun hu => k136 hu a1
    let p9 := of_not_ne (fun hu => k402 hu p4 p5 p6 p7 p8 a2)
    let p10 := fun hu => k160 a0 hu
    let p11 := fun hu => k403 hu p9 p6 p10 p7 a2
    let p12 := fun hu => k327 hu a2
    let p13 := of_not_ne (fun hu => k74 hu p11 p12)
    let p14 := fun hu => k322 hu p13
    let p15 := fun hu => k275 hu p13
    let p16 := fun hu => k182 hu p13
    let p17 := fun hu => k307 hu a1
    let p18 := fun hu => k283 hu a2
    let p19 := of_not_ne (fun hu => k364 p9 hu p14 p15 p16 p0 p17 p18)
    let p20 := fun hu => k102 hu p19
    let p21 := of_not_ne (fun hu => k4 hu p20 p7)
    let p22 := of_not_ne (fun hu => k72 p14 hu p6)
    let p23 := fun hu => k317 hu p22
    let p24 := fun hu => k321 hu a2
    let p25 := of_not_ne (fun hu => k69 hu p23 p24)
    k107 p21 p25
  have k405 : c 34 = 2 → c 31 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k337 hu
    let p1 := fun hu => k210 hu a0
    let p2 := of_not_ne (fun hu => k27 hu p0 p1)
    let p3 := fun hu => k212 p2 hu
    let p4 := fun hu => k294 hu a0
    let p5 := of_not_ne (fun hu => k57 a1 hu p4)
    let p6 := fun hu => k296 p5 hu
    k79 p3 p6 a2
  have k406 : c 1 = 0 → c 30 ≠ 1 → c 46 ≠ 2 → c 23 ≠ 1 → c 34 ≠ 0 → c 7 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k335 hu
    let p1 := fun hu => k92 a0 hu
    let p2 := fun hu => k405 hu p1 a2
    let p3 := of_not_ne (fun hu => k62 a4 hu p2)
    let p4 := fun hu => k153 hu p3
    let p5 := of_not_ne (fun hu => k13 hu p4 a5)
    let p6 := fun hu => k155 p5 hu
    let p7 := of_not_ne (fun hu => k80 p6 hu a6)
    let p8 := fun hu => k313 hu p7
    let p9 := fun hu => k146 p5 hu
    let p10 := of_not_ne (fun hu => k41 p9 a3 hu)
    let p11 := fun hu => k260 p10 hu
    let p12 := of_not_ne (fun hu => k66 hu p8 p11)
    let p13 := fun hu => k266 hu p12
    let p14 := fun hu => k89 a0 hu
    let p15 := fun hu => k224 hu p7
    let p16 := of_not_ne (fun hu => k29 p14 p15 hu)
    let p17 := fun hu => k222 p16 hu
    let p18 := of_not_ne (fun hu => k44 p13 hu p17)
    let p19 := fun hu => k264 p18 hu
    let p20 := fun hu => k289 hu p12
    let p21 := of_not_ne (fun hu => k55 p20 a1 hu)
    let p22 := fun hu => k288 p21 hu
    k65 p0 p19 p22
  have k407 : c 37 = 0 → c 1 ≠ 0 → c 30 ≠ 1 → c 41 ≠ 1 → c 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k266 hu a0
    let p1 := fun hu => k335 hu
    let p2 := fun hu => k289 hu a0
    let p3 := of_not_ne (fun hu => k55 p2 a2 hu)
    let p4 := fun hu => k288 p3 hu
    let p5 := of_not_ne (fun hu => k65 p1 hu p4)
    let p6 := fun hu => k264 hu p5
    let p7 := of_not_ne (fun hu => k44 p0 p6 hu)
    let p8 := fun hu => k222 hu p7
    let p9 := of_not_ne (fun hu => k379 a3 a1 hu a4 p8)
    k390 p9 p6 p8
  have k408 : c 7 = 1 → c 46 ≠ 2 → c 34 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k153 a0 hu
    let p1 := of_not_ne (fun hu => k62 a2 p0 hu)
    let p2 := fun hu => k156 a0 hu
    let p3 := of_not_ne (fun hu => k80 hu p2 a3)
    let p4 := fun hu => k298 hu p3
    k405 p1 p4 a1
  have k409 : c 1 ≠ 0 → c 12 ≠ 2 → c 37 = 0 → c 41 ≠ 1 → c 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k338 hu
    let p1 := fun hu => k335 hu
    let p2 := of_not_ne (fun hu => k407 a2 a0 hu a3 a4)
    let p3 := fun hu => k287 p2 hu
    let p4 := of_not_ne (fun hu => k65 p1 p3 hu)
    let p5 := fun hu => k244 hu p4
    let p6 := of_not_ne (fun hu => k35 hu p0 p5)
    let p7 := fun hu => k185 hu p6
    let p8 := fun hu => k189 hu p2
    let p9 := fun hu => k195 hu p2
    let p10 := of_not_ne (fun hu => k24 hu p9 a1)
    let p11 := of_not_ne (fun hu => k377 p10 a3 a0 hu)
    let p12 := fun hu => k139 p11 hu
    k23 p7 p8 p12
  have k410 : c 46 ≠ 2 → c 4 = 1 → c 33 = 2 → c 7 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k338 hu
    let p2 := fun hu => k335 hu
    let p3 := fun hu => k340 hu
    let p4 := fun hu => k305 a2 hu
    let p5 := of_not_ne (fun hu => k64 hu p3 p4)
    let p6 := fun hu => k309 hu p5
    let p7 := fun hu => k408 hu a0 p6 a4
    let p8 := of_not_ne (fun hu => k13 hu p7 a3)
    let p9 := fun hu => k146 p8 hu
    let p10 := fun hu => k118 a1 hu
    let p11 := of_not_ne (fun hu => k41 p9 p10 hu)
    let p12 := fun hu => k193 hu p11
    let p13 := fun hu => k155 p8 hu
    let p14 := of_not_ne (fun hu => k80 p13 hu a4)
    let p15 := fun hu => k313 hu p14
    let p16 := fun hu => k260 p11 hu
    let p17 := of_not_ne (fun hu => k66 hu p15 p16)
    let p18 := fun hu => k124 a1 hu
    let p19 := of_not_ne (fun hu => k409 hu p12 p17 p18 a2)
    let p20 := of_not_ne (fun hu => k406 p19 hu a0 p10 p6 a3 a4)
    let p21 := fun hu => k287 p20 hu
    let p22 := of_not_ne (fun hu => k65 p2 p21 hu)
    let p23 := fun hu => k244 hu p22
    let p24 := of_not_ne (fun hu => k35 hu p1 p23)
    let p25 := fun hu => k185 hu p24
    let p26 := fun hu => k189 hu p20
    let p27 := of_not_ne (fun hu => k23 p25 p26 hu)
    let p28 := fun hu => k187 p27 hu
    let p29 := of_not_ne (fun hu => k54 hu p0 p28)
    let p30 := fun hu => k285 p29 hu
    let p31 := fun hu => k86 p19 hu
    let p32 := fun hu => k139 hu p27
    let p33 := of_not_ne (fun hu => k11 p31 hu p32)
    let p34 := fun hu => k144 p33 hu
    k79 p30 p34 a0
  have k411 : c 1 = 0 → c 46 = 2 → c 41 ≠ 1 → c 23 ≠ 1 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k92 a0 hu
    let p1 := fun hu => k297 hu a1
    let p2 := of_not_ne (fun hu => k57 p0 hu p1)
    let p3 := fun hu => k299 p2 hu
    let p4 := of_not_ne (fun hu => k80 hu p3 a4)
    let p5 := fun hu => k312 hu p4
    let p6 := fun hu => k86 a0 hu
    let p7 := fun hu => k145 hu a1
    let p8 := of_not_ne (fun hu => k11 p6 hu p7)
    let p9 := fun hu => k141 p8 hu
    let p10 := fun hu => k95 a0 hu
    let p11 := of_not_ne (fun hu => k70 p10 a2 hu)
    let p12 := fun hu => k199 hu p11
    let p13 := of_not_ne (fun hu => k24 hu p9 p12)
    let p14 := of_not_ne (fun hu => k374 p13 hu a1)
    let p15 := fun hu => k290 p14 hu
    let p16 := fun hu => k191 p13 hu
    let p17 := of_not_ne (fun hu => k41 p16 a3 hu)
    let p18 := fun hu => k260 p17 hu
    k66 p5 p15 p18
  have k412 : c 47 = 0 → c 1 ≠ 0 → c 31 ≠ 2 → c 41 ≠ 1 → c 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k223 hu a0
    let p1 := fun hu => k298 hu a0
    let p2 := of_not_ne (fun hu => k57 p1 hu a2)
    let p3 := fun hu => k93 hu p2
    let p4 := of_not_ne (fun hu => k2 a1 p3 hu)
    let p5 := fun hu => k91 p4 hu
    let p6 := of_not_ne (fun hu => k29 p0 hu p5)
    let p7 := of_not_ne (fun hu => k379 a3 a1 hu a4 p5)
    k218 p6 p7
  have k413 : c 4 = 1 → c 33 = 2 → c 7 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k410 hu a0 a1 a2 a3)
    let p1 := fun hu => k124 a0 hu
    let p2 := fun hu => k118 a0 hu
    let p3 := fun hu => k411 hu p0 p1 p2 a3
    let p4 := fun hu => k297 hu p0
    let p5 := fun hu => k412 hu p3 p4 p1 a1
    let p6 := of_not_ne (fun hu => k80 p5 hu a3)
    let p7 := fun hu => k156 hu p6
    let p8 := of_not_ne (fun hu => k13 hu p7 a2)
    let p9 := fun hu => k146 p8 hu
    let p10 := of_not_ne (fun hu => k41 p9 p2 hu)
    let p11 := fun hu => k193 hu p10
    let p12 := fun hu => k409 p3 p11 hu p1 a1
    let p13 := fun hu => k313 hu p6
    let p14 := fun hu => k260 p10 hu
    k66 p12 p13 p14
  have k414 : c 46 = 2 → c 12 ≠ 2 → c 41 ≠ 1 → c 1 ≠ 0 → c 23 ≠ 0 → c 33 = 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k145 hu a0
    let p1 := fun hu => k377 hu a2 a3 p0
    let p2 := of_not_ne (fun hu => k24 p1 hu a1)
    let p3 := fun hu => k192 p2 hu
    let p4 := of_not_ne (fun hu => k41 a4 p3 hu)
    let p5 := fun hu => k409 a3 a1 hu a2 a5
    let p6 := fun hu => k297 hu a0
    let p7 := fun hu => k412 hu a3 p6 a2 a5
    let p8 := of_not_ne (fun hu => k80 p7 hu a6)
    let p9 := fun hu => k313 hu p8
    let p10 := of_not_ne (fun hu => k66 p5 p9 hu)
    k260 p4 p10
  have k415 : c 41 ≠ 1 → c 1 ≠ 0 → c 33 = 2 → c 7 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k413 hu a2 a3 a4
    let p1 := fun hu => k122 hu a2
    let p2 := of_not_ne (fun hu => k8 hu p0 p1)
    let p3 := fun hu => k117 p2 hu
    let p4 := fun hu => k123 p2 hu
    let p5 := of_not_ne (fun hu => k70 p4 a0 hu)
    let p6 := fun hu => k199 hu p5
    let p7 := fun hu => k409 a1 p6 hu a0 a2
    let p8 := fun hu => k414 hu p6 a0 a1 p3 a2 a4
    let p9 := fun hu => k340 hu
    let p10 := fun hu => k305 a2 hu
    let p11 := of_not_ne (fun hu => k64 hu p9 p10)
    let p12 := fun hu => k309 hu p11
    let p13 := fun hu => k408 hu p8 p12 a4
    let p14 := of_not_ne (fun hu => k13 hu p13 a3)
    let p15 := fun hu => k155 p14 hu
    let p16 := of_not_ne (fun hu => k80 p15 hu a4)
    let p17 := fun hu => k313 hu p16
    let p18 := of_not_ne (fun hu => k66 p7 p17 hu)
    let p19 := fun hu => k260 hu p18
    let p20 := of_not_ne (fun hu => k41 p3 hu p19)
    let p21 := fun hu => k192 hu p20
    let p22 := of_not_ne (fun hu => k24 hu p21 p6)
    let p23 := fun hu => k194 p22 hu
    let p24 := fun hu => k291 hu p18
    let p25 := of_not_ne (fun hu => k55 p23 hu p24)
    let p26 := fun hu => k189 hu p25
    let p27 := of_not_ne (fun hu => k377 p22 a0 a1 hu)
    let p28 := fun hu => k139 p27 hu
    let p29 := of_not_ne (fun hu => k23 hu p26 p28)
    let p30 := fun hu => k185 p29 hu
    let p31 := fun hu => k338 hu
    let p32 := fun hu => k335 hu
    let p33 := fun hu => k287 p25 hu
    let p34 := of_not_ne (fun hu => k65 p32 p33 hu)
    let p35 := fun hu => k244 hu p34
    k35 p30 p31 p35
  have k416 : c 46 ≠ 2 → c 25 ≠ 1 → c 31 ≠ 2 → c 16 ≠ 2 → c 6 ≠ 2 → c 12 ≠ 1 → c 23 ≠ 0 → c 34 ≠ 0 → c 7 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k408 hu a0 a7 a9
    let p1 := of_not_ne (fun hu => k13 hu p0 a8)
    let p2 := fun hu => k155 p1 hu
    let p3 := of_not_ne (fun hu => k80 p2 hu a9)
    let p4 := fun hu => k299 hu p3
    let p5 := of_not_ne (fun hu => k57 hu p4 a2)
    let p6 := fun hu => k295 p5 hu
    let p7 := of_not_ne (fun hu => k79 p6 hu a0)
    let p8 := fun hu => k144 hu p7
    let p9 := of_not_ne (fun hu => k11 hu p8 a4)
    let p10 := fun hu => k224 hu p3
    let p11 := of_not_ne (fun hu => k29 hu p10 a3)
    let p12 := fun hu => k220 p11 hu
    let p13 := of_not_ne (fun hu => k44 p12 a1 hu)
    let p14 := fun hu => k268 p13 hu
    let p15 := fun hu => k342 hu a1 p14
    let p16 := fun hu => k373 hu p15 a6 p14
    let p17 := of_not_ne (fun hu => k24 hu a5 p16)
    k140 p9 p17
  have k417 : c 37 ≠ 2 → c 46 = 2 → c 25 ≠ 1 → c 12 ≠ 1 → c 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k342 hu a2 a0
    k380 p0 a4 a3 a1 a0
  have k418 : c 25 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → c 16 ≠ 2 → c 6 ≠ 2 → c 12 ≠ 1 → c 23 ≠ 0 → c 34 ≠ 0 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k416 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
    let p1 := of_not_ne (fun hu => k417 hu p0 a0 a5 a6)
    let p2 := fun hu => k260 hu p1
    let p3 := of_not_ne (fun hu => k41 a6 hu p2)
    let p4 := fun hu => k147 hu p3
    let p5 := of_not_ne (fun hu => k13 hu p4 a8)
    let p6 := fun hu => k155 p5 hu
    let p7 := fun hu => k268 hu p1
    let p8 := of_not_ne (fun hu => k44 hu a0 p7)
    let p9 := fun hu => k220 hu p8
    let p10 := of_not_ne (fun hu => k29 p9 hu a3)
    let p11 := fun hu => k224 p10 hu
    k80 p6 p11 a2
  have k419 : c 1 ≠ 0 → c 33 = 2 → c 7 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k415 hu a0 a1 a2 a3)
    let p1 := fun hu => k252 hu p0
    let p2 := fun hu => k96 hu p0
    let p3 := of_not_ne (fun hu => k2 a0 p2 hu)
    let p4 := fun hu => k91 p3 hu
    let p5 := fun hu => k381 hu p1 p4
    let p6 := fun hu => k94 p3 hu
    let p7 := fun hu => k88 p3 hu
    let p8 := fun hu => k198 hu p0
    let p9 := fun hu => k413 hu a1 a2 a3
    let p10 := fun hu => k122 hu a1
    let p11 := of_not_ne (fun hu => k8 hu p9 p10)
    let p12 := fun hu => k117 p11 hu
    let p13 := fun hu => k340 hu
    let p14 := fun hu => k305 a1 hu
    let p15 := of_not_ne (fun hu => k64 hu p13 p14)
    let p16 := fun hu => k309 hu p15
    k418 p5 p6 a3 p4 p7 p8 p12 p16 a2
  have k420 : c 31 = 1 → c 12 ≠ 1 → c 31 ≠ 0 → c 23 ≠ 0 → c 34 ≠ 0 → c 7 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k299 a0 hu
    let p1 := of_not_ne (fun hu => k80 hu p0 a6)
    let p2 := fun hu => k155 hu p1
    let p3 := of_not_ne (fun hu => k13 p2 hu a5)
    let p4 := fun hu => k147 p3 hu
    let p5 := of_not_ne (fun hu => k41 a3 p4 hu)
    let p6 := fun hu => k260 p5 hu
    let p7 := fun hu => k293 a0 hu
    let p8 := of_not_ne (fun hu => k62 a4 p7 hu)
    let p9 := of_not_ne (fun hu => k405 p8 a2 hu)
    let p10 := of_not_ne (fun hu => k417 p6 p9 hu a1 a3)
    let p11 := fun hu => k312 hu p1
    let p12 := of_not_ne (fun hu => k66 p11 hu p6)
    k267 p10 p12
  have k421 : c 6 = 1 → c 31 ≠ 0 → c 16 ≠ 0 → c 23 ≠ 0 → c 34 ≠ 0 → c 7 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k335 hu
    let p1 := fun hu => k138 a0 hu
    let p2 := fun hu => k144 a0 hu
    let p3 := fun hu => k141 a0 hu
    let p4 := fun hu => k420 hu p3 a1 a3 a4 a5 a6
    let p5 := of_not_ne (fun hu => k57 a1 p4 hu)
    let p6 := fun hu => k297 p5 hu
    let p7 := of_not_ne (fun hu => k79 hu p2 p6)
    let p8 := fun hu => k285 hu p7
    let p9 := fun hu => k339 hu
    let p10 := of_not_ne (fun hu => k54 p8 p9 hu)
    let p11 := fun hu => k187 hu p10
    let p12 := of_not_ne (fun hu => k23 hu p1 p11)
    let p13 := fun hu => k185 p12 hu
    let p14 := fun hu => k338 hu
    let p15 := of_not_ne (fun hu => k35 p13 p14 hu)
    let p16 := fun hu => k244 p15 hu
    let p17 := of_not_ne (fun hu => k65 p0 hu p16)
    let p18 := fun hu => k264 hu p17
    let p19 := fun hu => k408 hu p6 a4 a6
    let p20 := of_not_ne (fun hu => k13 hu p19 a5)
    let p21 := fun hu => k155 p20 hu
    let p22 := of_not_ne (fun hu => k80 p21 hu a6)
    let p23 := fun hu => k224 hu p22
    let p24 := of_not_ne (fun hu => k29 a2 p23 hu)
    let p25 := fun hu => k222 p24 hu
    let p26 := of_not_ne (fun hu => k44 hu p18 p25)
    let p27 := fun hu => k266 p26 hu
    let p28 := fun hu => k313 hu p22
    let p29 := fun hu => k188 p12 hu
    let p30 := fun hu => k287 hu p17
    let p31 := of_not_ne (fun hu => k55 p29 p30 hu)
    let p32 := fun hu => k291 p31 hu
    k66 p27 p28 p32
  have k422 : c 36 = 2 → c 30 ≠ 0 → c 11 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k338 hu
    let p1 := fun hu => k244 hu a0
    let p2 := of_not_ne (fun hu => k35 hu p0 p1)
    let p3 := fun hu => k185 hu p2
    let p4 := fun hu => k288 hu a0
    let p5 := of_not_ne (fun hu => k55 a1 hu p4)
    let p6 := fun hu => k189 hu p5
    k23 p3 p6 a2
  have k423 : c 30 ≠ 0 → c 25 ≠ 2 → c 37 ≠ 1 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k335 hu
    let p1 := fun hu => k422 hu a0 a3
    let p2 := of_not_ne (fun hu => k65 p0 hu p1)
    let p3 := fun hu => k264 hu p2
    let p4 := of_not_ne (fun hu => k44 hu p3 a1)
    let p5 := fun hu => k266 p4 hu
    let p6 := fun hu => k287 hu p2
    let p7 := of_not_ne (fun hu => k55 a0 p6 hu)
    let p8 := fun hu => k291 p7 hu
    k66 p5 a2 p8
  have k424 : c 44 = 0 → c 43 ≠ 0 → c 18 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k182 hu a0
    let p1 := fun hu => k75 a0 hu
    let p2 := of_not_ne (fun hu => k385 a2 p0 hu p1)
    let p3 := fun hu => k273 p2 hu
    let p4 := fun hu => k283 hu a4
    let p5 := of_not_ne (fun hu => k51 hu p3 p4)
    let p6 := fun hu => k278 p5 hu
    let p7 := fun hu => k307 hu a3
    let p8 := of_not_ne (fun hu => k60 p6 p7 hu)
    let p9 := fun hu => k404 hu a3 a4
    let p10 := fun hu => k275 hu a0
    let p11 := of_not_ne (fun hu => k361 a2 p9 a1 p10 p0 hu p7 p4)
    let p12 := fun hu => k151 hu p11
    let p13 := fun hu => k400 hu a3 a4
    let p14 := of_not_ne (fun hu => k419 hu p8 p12 p13)
    let p15 := fun hu => k89 p14 hu
    let p16 := fun hu => k86 p14 hu
    let p17 := fun hu => k92 p14 hu
    let p18 := fun hu => k413 hu p8 p12 p13
    let p19 := fun hu => k122 hu p8
    let p20 := of_not_ne (fun hu => k8 hu p18 p19)
    let p21 := fun hu => k117 p20 hu
    let p22 := fun hu => k340 hu
    let p23 := fun hu => k305 p8 hu
    let p24 := of_not_ne (fun hu => k64 hu p22 p23)
    let p25 := fun hu => k309 hu p24
    let p26 := fun hu => k421 hu p17 p15 p21 p25 p12 p13
    let p27 := of_not_ne (fun hu => k11 p16 p26 hu)
    let p28 := fun hu => k145 p27 hu
    let p29 := fun hu => k408 hu p28 p25 p13
    let p30 := of_not_ne (fun hu => k13 hu p29 p12)
    let p31 := fun hu => k155 p30 hu
    let p32 := of_not_ne (fun hu => k80 p31 hu p13)
    let p33 := fun hu => k224 hu p32
    let p34 := of_not_ne (fun hu => k29 p15 p33 hu)
    let p35 := fun hu => k222 p34 hu
    let p36 := fun hu => k313 hu p32
    let p37 := fun hu => k139 p27 hu
    let p38 := of_not_ne (fun hu => k423 hu p35 p36 p37)
    let p39 := fun hu => k194 hu p38
    let p40 := fun hu => k142 p27 hu
    let p41 := of_not_ne (fun hu => k24 p39 hu p40)
    let p42 := fun hu => k56 p38 hu
    let p43 := of_not_ne (fun hu => k406 p14 p42 p28 hu p25 p12 p13)
    k192 p41 p43
  have k425 : c 41 ≠ 0 → c 41 ≠ 1 → c 33 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k334 hu
    let p1 := fun hu => k120 hu a2
    let p2 := of_not_ne (fun hu => k70 a0 a1 hu)
    let p3 := fun hu => k125 hu p2
    let p4 := of_not_ne (fun hu => k8 p1 hu p3)
    let p5 := fun hu => k112 hu a2
    let p6 := fun hu => k336 hu
    let p7 := of_not_ne (fun hu => k7 p5 p6 hu)
    let p8 := fun hu => k111 p7 hu
    let p9 := of_not_ne (fun hu => k395 p4 a0 hu p8)
    let p10 := fun hu => k249 p9 hu
    let p11 := of_not_ne (fun hu => k43 p0 p10 hu)
    let p12 := fun hu => k115 p4 hu
    let p13 := of_not_ne (fun hu => k40 hu p12 p8)
    let p14 := fun hu => k257 p13 hu
    let p15 := fun hu => k341 hu
    let p16 := of_not_ne (fun hu => k71 p14 p15 hu)
    k263 p11 p16
  have k426 : c 20 = 1 → c 22 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k247 a0 hu
    let p1 := of_not_ne (fun hu => k40 hu p0 a1)
    let p2 := fun hu => k257 p1 hu
    let p3 := fun hu => k341 hu
    let p4 := fun hu => k334 hu
    let p5 := fun hu => k249 a0 hu
    let p6 := of_not_ne (fun hu => k43 p4 p5 hu)
    let p7 := fun hu => k263 p6 hu
    k71 p2 p3 p7
  have k427 : c 47 = 1 → c 25 ≠ 1 → c 16 ≠ 2 → c 37 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k224 hu a0
    let p1 := of_not_ne (fun hu => k29 hu p0 a2)
    let p2 := fun hu => k220 p1 hu
    let p3 := fun hu => k313 hu a0
    let p4 := of_not_ne (fun hu => k66 a3 p3 hu)
    let p5 := fun hu => k268 hu p4
    k44 p2 a1 p5
  have k428 : c 30 = 0 → c 6 = 2 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k194 hu a0
    let p1 := fun hu => k142 a1 hu
    let p2 := of_not_ne (fun hu => k24 p0 hu p1)
    let p3 := fun hu => k198 p2 hu
    let p4 := of_not_ne (fun hu => k425 hu p3 a2)
    let p5 := fun hu => k95 hu p4
    let p6 := fun hu => k88 hu a1
    let p7 := of_not_ne (fun hu => k2 p5 hu p6)
    let p8 := fun hu => k90 p7 hu
    let p9 := fun hu => k251 hu p4
    let p10 := fun hu => k112 hu a2
    let p11 := fun hu => k336 hu
    let p12 := of_not_ne (fun hu => k7 p10 p11 hu)
    let p13 := fun hu => k111 p12 hu
    let p14 := fun hu => k426 hu p13
    let p15 := of_not_ne (fun hu => k36 p9 p14 hu)
    let p16 := fun hu => k219 hu p15
    let p17 := of_not_ne (fun hu => k29 hu p8 p16)
    let p18 := fun hu => k381 hu p14 p16
    let p19 := fun hu => k289 a0 hu
    let p20 := fun hu => k427 hu p18 p16 p19
    let p21 := of_not_ne (fun hu => k80 hu p20 a3)
    k223 p17 p21
  have k429 : c 47 = 0 → c 20 = 2 → c 25 ≠ 1 → c 37 ≠ 2 → c 11 ≠ 2 → c 1 ≠ 2 → c 6 ≠ 0 → c 33 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k223 hu a0
    let p1 := fun hu => k219 hu a1
    let p2 := of_not_ne (fun hu => k29 p0 hu p1)
    let p3 := fun hu => k90 hu p2
    let p4 := of_not_ne (fun hu => k2 hu p3 a5)
    let p5 := fun hu => k95 p4 hu
    let p6 := fun hu => k312 hu a0
    let p7 := of_not_ne (fun hu => k66 p6 hu a3)
    let p8 := fun hu => k259 hu p7
    let p9 := fun hu => k248 a1 hu
    let p10 := fun hu => k120 hu a7
    let p11 := of_not_ne (fun hu => k396 a2 hu a4 a6 p3 p8 p9 p10 a3 p1)
    let p12 := fun hu => k198 p11 hu
    k425 p5 p12 a7
  have k430 : c 20 = 2 → c 25 ≠ 1 → c 37 ≠ 2 → c 12 ≠ 2 → c 11 ≠ 2 → c 1 ≠ 2 → c 6 ≠ 0 → c 7 ≠ 0 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k429 hu a0 a1 a2 a4 a5 a6 a8
    let p1 := of_not_ne (fun hu => k80 p0 hu a9)
    let p2 := fun hu => k219 hu a0
    let p3 := of_not_ne (fun hu => k427 p1 a1 p2 hu)
    let p4 := fun hu => k258 hu p3
    let p5 := fun hu => k156 hu p1
    let p6 := of_not_ne (fun hu => k13 a7 p5 hu)
    let p7 := fun hu => k148 p6 hu
    let p8 := of_not_ne (fun hu => k41 p4 hu p7)
    let p9 := fun hu => k192 hu p8
    let p10 := of_not_ne (fun hu => k24 hu p9 a3)
    let p11 := fun hu => k224 hu p1
    let p12 := of_not_ne (fun hu => k29 hu p11 p2)
    let p13 := fun hu => k89 hu p12
    let p14 := of_not_ne (fun hu => k2 p13 hu a5)
    let p15 := fun hu => k96 p14 hu
    let p16 := of_not_ne (fun hu => k425 hu p15 a8)
    k197 p10 p16
  have k431 : c 6 = 2 → c 30 ≠ 1 → c 7 ≠ 0 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k112 hu a3
    let p1 := fun hu => k336 hu
    let p2 := of_not_ne (fun hu => k7 p0 p1 hu)
    let p3 := fun hu => k111 p2 hu
    let p4 := fun hu => k426 hu p3
    let p5 := fun hu => k335 hu
    let p6 := fun hu => k428 hu a0 a3 a4
    let p7 := of_not_ne (fun hu => k55 p6 a1 hu)
    let p8 := fun hu => k288 p7 hu
    let p9 := of_not_ne (fun hu => k65 p5 hu p8)
    let p10 := fun hu => k264 hu p9
    let p11 := fun hu => k291 p7 hu
    let p12 := fun hu => k142 a0 hu
    let p13 := fun hu => k139 a0 hu
    let p14 := fun hu => k88 hu a0
    let p15 := fun hu => k12 hu a0
    let p16 := fun hu => k430 hu p10 p11 p12 p13 p14 p15 a2 a3 a4
    let p17 := of_not_ne (fun hu => k36 hu p4 p16)
    let p18 := fun hu => k217 hu p17
    let p19 := fun hu => k251 p17 hu
    let p20 := of_not_ne (fun hu => k425 p19 hu a3)
    let p21 := fun hu => k198 hu p20
    let p22 := of_not_ne (fun hu => k24 hu p21 p12)
    let p23 := fun hu => k191 p22 hu
    let p24 := fun hu => k120 hu a3
    let p25 := fun hu => k395 hu p19 p4 p3
    let p26 := of_not_ne (fun hu => k8 p24 p25 hu)
    let p27 := fun hu => k119 p26 hu
    let p28 := of_not_ne (fun hu => k41 p23 hu p27)
    let p29 := fun hu => k259 p28 hu
    let p30 := of_not_ne (fun hu => k423 p6 hu p29 p13)
    let p31 := fun hu => k222 hu p30
    let p32 := of_not_ne (fun hu => k29 p18 hu p31)
    let p33 := of_not_ne (fun hu => k66 hu p29 p11)
    let p34 := fun hu => k312 p33 hu
    let p35 := of_not_ne (fun hu => k80 p34 hu a4)
    k224 p32 p35
  have k432 : c 47 = 1 → c 1 ≠ 1 → c 16 ≠ 0 → c 6 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k224 hu a0
    let p1 := of_not_ne (fun hu => k29 a2 p0 hu)
    let p2 := fun hu => k91 hu p1
    let p3 := of_not_ne (fun hu => k2 hu a1 p2)
    let p4 := fun hu => k86 p3 hu
    let p5 := of_not_ne (fun hu => k11 p4 hu a3)
    let p6 := fun hu => k138 p5 hu
    let p7 := fun hu => k144 p5 hu
    let p8 := fun hu => k92 p3 hu
    let p9 := fun hu => k299 hu a0
    let p10 := of_not_ne (fun hu => k57 p8 p9 hu)
    let p11 := fun hu => k297 p10 hu
    let p12 := of_not_ne (fun hu => k79 hu p7 p11)
    let p13 := fun hu => k285 hu p12
    let p14 := fun hu => k339 hu
    let p15 := of_not_ne (fun hu => k54 p13 p14 hu)
    let p16 := fun hu => k187 hu p15
    let p17 := of_not_ne (fun hu => k23 hu p6 p16)
    let p18 := fun hu => k222 p1 hu
    let p19 := fun hu => k313 hu a0
    let p20 := of_not_ne (fun hu => k423 hu p18 p19 p16)
    k188 p17 p20
  have k433 : c 11 ≠ 2 → c 11 ≠ 1 → c 25 ≠ 2 → c 23 ≠ 2 → c 12 ≠ 1 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k23 hu a1 a0)
    let p1 := fun hu => k188 p0 hu
    let p2 := of_not_ne (fun hu => k55 p1 a5 hu)
    let p3 := fun hu => k196 hu p2
    let p4 := of_not_ne (fun hu => k24 hu a4 p3)
    let p5 := of_not_ne (fun hu => k423 p1 a2 hu a0)
    let p6 := fun hu => k259 hu p5
    let p7 := of_not_ne (fun hu => k41 hu p6 a3)
    k191 p4 p7
  have k434 : c 46 = 2 → c 31 ≠ 0 → c 34 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k337 hu
    let p1 := fun hu => k213 hu a0
    let p2 := of_not_ne (fun hu => k27 hu p0 p1)
    let p3 := fun hu => k209 p2 hu
    let p4 := fun hu => k297 hu a0
    let p5 := of_not_ne (fun hu => k57 a1 hu p4)
    let p6 := fun hu => k293 p5 hu
    k62 p3 p6 a2
  have k435 : c 46 = 0 → c 37 ≠ 0 → c 23 ≠ 2 → c 12 ≠ 1 → c 1 ≠ 1 → c 6 ≠ 2 → c 30 ≠ 1 → c 33 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k285 hu a0
    let p1 := fun hu => k339 hu
    let p2 := of_not_ne (fun hu => k54 p0 p1 hu)
    let p3 := fun hu => k187 hu p2
    let p4 := fun hu => k143 hu a0
    let p5 := of_not_ne (fun hu => k11 p4 hu a5)
    let p6 := fun hu => k138 p5 hu
    let p7 := of_not_ne (fun hu => k433 p3 p6 hu a2 a3 a6)
    let p8 := fun hu => k45 hu p7
    let p9 := fun hu => k112 hu a7
    let p10 := fun hu => k336 hu
    let p11 := of_not_ne (fun hu => k7 p9 p10 hu)
    let p12 := fun hu => k111 p11 hu
    let p13 := fun hu => k120 hu a7
    let p14 := fun hu => k268 p7 hu
    let p15 := fun hu => k222 hu p7
    let p16 := of_not_ne (fun hu => k396 p8 a3 p3 p4 a4 hu p12 p13 p14 p15)
    let p17 := of_not_ne (fun hu => k66 a1 hu p14)
    k259 p16 p17
  have k436 : c 20 = 0 → c 6 ≠ 2 → c 30 ≠ 1 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k251 a0 hu
    let p1 := of_not_ne (fun hu => k425 p0 hu a3)
    let p2 := fun hu => k96 hu p1
    let p3 := fun hu => k217 hu a0
    let p4 := fun hu => k432 hu p2 p3 a1
    let p5 := of_not_ne (fun hu => k80 hu p4 a4)
    let p6 := fun hu => k312 hu p5
    let p7 := fun hu => k120 hu a3
    let p8 := fun hu => k124 hu p1
    let p9 := of_not_ne (fun hu => k8 p7 p8 hu)
    let p10 := fun hu => k119 p9 hu
    let p11 := fun hu => k198 hu p1
    let p12 := fun hu => k435 hu p6 p10 p11 p2 a1 a2 a3
    let p13 := fun hu => k298 hu p5
    let p14 := fun hu => k304 a3 hu
    let p15 := fun hu => k340 hu
    let p16 := of_not_ne (fun hu => k64 p14 p15 hu)
    let p17 := fun hu => k310 hu p16
    let p18 := fun hu => k434 hu p13 p17
    let p19 := of_not_ne (fun hu => k79 p12 hu p18)
    let p20 := fun hu => k144 hu p19
    let p21 := of_not_ne (fun hu => k11 hu p20 a1)
    let p22 := fun hu => k86 hu p21
    let p23 := fun hu => k296 hu p19
    let p24 := of_not_ne (fun hu => k57 p13 p23 hu)
    let p25 := fun hu => k94 hu p24
    k2 p22 p2 p25
  have k437 : c 47 = 0 → c 1 ≠ 0 → c 31 ≠ 1 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k223 hu a0
    let p1 := of_not_ne (fun hu => k29 p0 hu a3)
    let p2 := fun hu => k90 hu p1
    let p3 := fun hu => k298 hu a0
    let p4 := of_not_ne (fun hu => k57 p3 a2 hu)
    let p5 := fun hu => k94 hu p4
    k2 a1 p2 p5
  have k438 : c 46 = 1 → c 25 ≠ 1 → c 16 ≠ 2 → c 6 ≠ 2 → c 30 ≠ 1 → c 7 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k144 hu a0
    let p1 := of_not_ne (fun hu => k11 hu p0 a3)
    let p2 := fun hu => k140 p1 hu
    let p3 := fun hu => k86 hu p1
    let p4 := fun hu => k296 hu a0
    let p5 := fun hu => k437 hu p3 p4 a2
    let p6 := of_not_ne (fun hu => k80 p5 hu a6)
    let p7 := of_not_ne (fun hu => k427 p6 a1 a2 hu)
    let p8 := fun hu => k258 hu p7
    let p9 := fun hu => k67 p7 hu
    let p10 := fun hu => k373 hu a4 p8 p9
    let p11 := of_not_ne (fun hu => k24 p2 hu p10)
    let p12 := fun hu => k156 hu p6
    let p13 := of_not_ne (fun hu => k13 a5 p12 hu)
    let p14 := fun hu => k148 p13 hu
    let p15 := of_not_ne (fun hu => k41 p8 hu p14)
    k192 p11 p15
  have k439 : c 46 = 0 → c 30 ≠ 1 → c 7 ≠ 0 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k295 hu a0
    let p1 := fun hu => k431 hu a1 a2 a3 a4
    let p2 := fun hu => k436 hu p1 a1 a3 a4
    let p3 := fun hu => k112 hu a3
    let p4 := fun hu => k336 hu
    let p5 := of_not_ne (fun hu => k7 p3 p4 hu)
    let p6 := fun hu => k111 p5 hu
    let p7 := fun hu => k426 hu p6
    let p8 := of_not_ne (fun hu => k36 p2 p7 hu)
    let p9 := fun hu => k219 hu p8
    let p10 := fun hu => k381 hu p7 p9
    let p11 := fun hu => k143 hu a0
    let p12 := of_not_ne (fun hu => k11 p11 hu p1)
    let p13 := fun hu => k138 p12 hu
    let p14 := fun hu => k285 hu a0
    let p15 := fun hu => k339 hu
    let p16 := of_not_ne (fun hu => k54 p14 p15 hu)
    let p17 := fun hu => k187 hu p16
    let p18 := of_not_ne (fun hu => k23 hu p13 p17)
    let p19 := fun hu => k188 p18 hu
    let p20 := of_not_ne (fun hu => k55 p19 a1 hu)
    let p21 := fun hu => k291 p20 hu
    let p22 := fun hu => k196 hu p20
    let p23 := of_not_ne (fun hu => k430 p8 p10 p21 p22 p17 hu p11 a2 a3 a4)
    let p24 := fun hu => k94 p23 hu
    let p25 := of_not_ne (fun hu => k57 p0 hu p24)
    let p26 := fun hu => k120 hu a3
    let p27 := fun hu => k141 p12 hu
    let p28 := fun hu => k87 hu p12
    let p29 := fun hu => k394 hu a1 p27 p17 p11 p28
    let p30 := of_not_ne (fun hu => k425 p29 hu a3)
    let p31 := fun hu => k124 hu p30
    let p32 := of_not_ne (fun hu => k8 p26 p31 hu)
    let p33 := fun hu => k119 p32 hu
    let p34 := of_not_ne (fun hu => k435 a0 hu p33 p27 p28 p1 a1 a3)
    let p35 := fun hu => k312 p34 hu
    let p36 := of_not_ne (fun hu => k80 p35 hu a4)
    k299 p25 p36
  have k440 : c 30 ≠ 1 → c 7 ≠ 0 → c 45 = 2 → c 33 = 0 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k400 hu a4 a5
    let p1 := fun hu => k439 hu a0 a1 a3 p0
    let p2 := fun hu => k112 hu a3
    let p3 := fun hu => k336 hu
    let p4 := of_not_ne (fun hu => k7 p2 p3 hu)
    let p5 := fun hu => k111 p4 hu
    let p6 := fun hu => k426 hu p5
    let p7 := fun hu => k431 hu a0 a1 a3 p0
    let p8 := fun hu => k436 hu p7 a0 a3 p0
    let p9 := of_not_ne (fun hu => k36 p8 p6 hu)
    let p10 := fun hu => k219 hu p9
    let p11 := fun hu => k381 hu p6 p10
    let p12 := fun hu => k438 hu p11 p10 p7 a0 a1 p0
    let p13 := of_not_ne (fun hu => k79 p1 p12 hu)
    let p14 := fun hu => k304 a3 hu
    let p15 := fun hu => k340 hu
    let p16 := of_not_ne (fun hu => k64 p14 p15 hu)
    let p17 := fun hu => k310 hu p16
    let p18 := of_not_ne (fun hu => k434 p13 hu p17)
    let p19 := fun hu => k298 p18 hu
    let p20 := of_not_ne (fun hu => k80 p19 hu p0)
    let p21 := of_not_ne (fun hu => k427 p20 p11 p10 hu)
    let p22 := fun hu => k258 hu p21
    let p23 := fun hu => k67 p21 hu
    let p24 := of_not_ne (fun hu => k380 a0 p22 hu p13 p23)
    let p25 := fun hu => k337 hu
    let p26 := fun hu => k213 hu p13
    let p27 := of_not_ne (fun hu => k27 hu p25 p26)
    let p28 := fun hu => k209 p27 hu
    let p29 := of_not_ne (fun hu => k365 a2 p28 hu a4 a5)
    let p30 := fun hu => k148 p29 hu
    let p31 := of_not_ne (fun hu => k41 p22 hu p30)
    k192 p24 p31
  have k441 : c 16 ≠ 2 → c 47 = 1 → c 25 ≠ 2 → c 20 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k224 hu a1
    let p1 := of_not_ne (fun hu => k29 hu p0 a0)
    let p2 := fun hu => k381 hu a3 a0
    let p3 := of_not_ne (fun hu => k44 hu p2 a2)
    k220 p1 p3
  have k442 : c 47 = 1 → c 6 ≠ 2 → c 25 ≠ 2 → c 33 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k112 hu a3
    let p1 := fun hu => k336 hu
    let p2 := of_not_ne (fun hu => k7 p0 p1 hu)
    let p3 := fun hu => k111 p2 hu
    let p4 := fun hu => k426 hu p3
    let p5 := of_not_ne (fun hu => k441 hu a0 a2 p4)
    let p6 := fun hu => k219 p5 hu
    let p7 := of_not_ne (fun hu => k36 hu p4 p6)
    let p8 := fun hu => k251 p7 hu
    let p9 := fun hu => k30 hu p5
    let p10 := of_not_ne (fun hu => k432 a0 hu p9 a1)
    let p11 := fun hu => k96 p10 hu
    k425 p8 p11 a3
  have k443 : c 43 ≠ 0 → c 8 = 1 → c 2 ≠ 1 → c 18 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k307 hu a4
    let p1 := fun hu => k34 hu a3
    let p2 := fun hu => k424 hu a0 a3 a4 a5
    let p3 := fun hu => k327 hu a5
    let p4 := of_not_ne (fun hu => k74 p2 hu p3)
    let p5 := fun hu => k276 hu p4
    let p6 := fun hu => k240 a3 hu
    let p7 := fun hu => k136 hu a4
    let p8 := fun hu => k283 hu a5
    let p9 := fun hu => k351 hu p1 a2 p5 p6 p7 p8
    let p10 := fun hu => k159 a1 hu
    let p11 := of_not_ne (fun hu => k25 p9 p10 hu)
    let p12 := fun hu => k208 p11 hu
    let p13 := of_not_ne (fun hu => k60 hu p0 p12)
    let p14 := fun hu => k112 hu p13
    let p15 := fun hu => k336 hu
    let p16 := of_not_ne (fun hu => k7 p14 p15 hu)
    let p17 := fun hu => k111 p16 hu
    let p18 := fun hu => k426 hu p17
    let p19 := fun hu => k335 hu
    let p20 := fun hu => k162 a1 hu
    let p21 := fun hu => k183 hu p4
    let p22 := fun hu => k228 hu a3
    let p23 := fun hu => k345 hu p1 p21 p22
    let p24 := fun hu => k165 a1 hu
    let p25 := of_not_ne (fun hu => k72 a0 p24 hu)
    let p26 := fun hu => k178 hu p25
    let p27 := of_not_ne (fun hu => k20 p23 hu p26)
    let p28 := fun hu => k171 p27 hu
    let p29 := of_not_ne (fun hu => k31 hu p28 p22)
    let p30 := fun hu => k229 p29 hu
    let p31 := fun hu => k329 hu a4
    let p32 := of_not_ne (fun hu => k77 p30 p31 hu)
    let p33 := fun hu => k271 hu p32
    let p34 := of_not_ne (fun hu => k46 hu p20 p33)
    let p35 := fun hu => k149 hu p34
    let p36 := of_not_ne (fun hu => k440 hu p35 p32 p13 a4 a5)
    let p37 := fun hu => k287 p36 hu
    let p38 := of_not_ne (fun hu => k65 p19 p37 hu)
    let p39 := fun hu => k56 hu p36
    let p40 := of_not_ne (fun hu => k422 p38 p39 hu)
    let p41 := fun hu => k139 hu p40
    let p42 := fun hu => k265 hu p38
    let p43 := fun hu => k442 hu p41 p42 p13
    let p44 := fun hu => k400 hu a4 a5
    let p45 := of_not_ne (fun hu => k80 hu p43 p44)
    let p46 := fun hu => k339 hu
    let p47 := fun hu => k187 p40 hu
    let p48 := of_not_ne (fun hu => k54 hu p46 p47)
    let p49 := fun hu => k285 p48 hu
    let p50 := fun hu => k298 hu p45
    let p51 := fun hu => k304 p13 hu
    let p52 := fun hu => k340 hu
    let p53 := of_not_ne (fun hu => k64 p51 p52 hu)
    let p54 := fun hu => k310 hu p53
    let p55 := fun hu => k434 hu p50 p54
    let p56 := of_not_ne (fun hu => k79 p49 hu p55)
    let p57 := fun hu => k144 hu p56
    let p58 := of_not_ne (fun hu => k11 hu p57 p41)
    let p59 := fun hu => k86 hu p58
    let p60 := fun hu => k296 hu p56
    let p61 := of_not_ne (fun hu => k437 p45 p59 p60 hu)
    let p62 := fun hu => k219 p61 hu
    let p63 := of_not_ne (fun hu => k36 hu p18 p62)
    let p64 := of_not_ne (fun hu => k57 p50 p60 hu)
    let p65 := fun hu => k94 hu p64
    let p66 := of_not_ne (fun hu => k2 p59 hu p65)
    let p67 := fun hu => k96 p66 hu
    let p68 := of_not_ne (fun hu => k425 hu p67 p13)
    k251 p63 p68
  have k444 : c 6 ≠ 2 → c 16 = 2 → c 20 = 0 → c 46 ≠ 2 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k339 hu
    let p1 := of_not_ne (fun hu => k436 a2 a0 hu a4 a5)
    let p2 := fun hu => k56 hu p1
    let p3 := fun hu => k222 a1 hu
    let p4 := fun hu => k290 p1 hu
    let p5 := of_not_ne (fun hu => k423 p2 p3 p4 hu)
    let p6 := fun hu => k187 p5 hu
    let p7 := of_not_ne (fun hu => k54 hu p0 p6)
    let p8 := fun hu => k285 p7 hu
    let p9 := fun hu => k251 a2 hu
    let p10 := of_not_ne (fun hu => k425 p9 hu a4)
    let p11 := fun hu => k96 hu p10
    let p12 := fun hu => k91 hu a1
    let p13 := of_not_ne (fun hu => k2 hu p11 p12)
    let p14 := fun hu => k86 p13 hu
    let p15 := of_not_ne (fun hu => k11 p14 hu a0)
    let p16 := fun hu => k144 p15 hu
    k79 p8 p16 a3
  have k445 : c 16 = 2 → c 20 = 0 → c 47 = 0 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k298 hu a2
    let p1 := fun hu => k304 a3 hu
    let p2 := fun hu => k340 hu
    let p3 := of_not_ne (fun hu => k64 p1 p2 hu)
    let p4 := fun hu => k310 hu p3
    let p5 := fun hu => k434 hu p0 p4
    let p6 := of_not_ne (fun hu => k444 hu a0 a1 p5 a3 a4)
    let p7 := fun hu => k428 hu p6 a3 a4
    let p8 := fun hu => k222 a0 hu
    let p9 := fun hu => k155 hu a2
    let p10 := of_not_ne (fun hu => k431 p6 hu p9 a3 a4)
    let p11 := fun hu => k290 p10 hu
    let p12 := fun hu => k139 p6 hu
    k423 p7 p8 p11 p12
  have k446 : c 6 = 2 → c 25 ≠ 2 → c 7 ≠ 0 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k428 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => k431 a0 hu a2 a3 a4)
    let p2 := fun hu => k290 p1 hu
    let p3 := fun hu => k139 a0 hu
    k423 p0 a1 p2 p3
  have k447 : c 25 ≠ 2 → c 20 = 0 → c 47 = 0 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k155 hu a2
    let p2 := fun hu => k446 hu a0 p1 a3 a4
    let p3 := of_not_ne (fun hu => k436 a1 p2 hu a3 a4)
    let p4 := fun hu => k56 hu p3
    let p5 := fun hu => k290 p3 hu
    let p6 := of_not_ne (fun hu => k423 p4 a0 p5 hu)
    let p7 := fun hu => k187 p6 hu
    let p8 := of_not_ne (fun hu => k54 hu p0 p7)
    let p9 := fun hu => k285 p8 hu
    let p10 := fun hu => k298 hu a2
    let p11 := fun hu => k304 a3 hu
    let p12 := fun hu => k340 hu
    let p13 := of_not_ne (fun hu => k64 p11 p12 hu)
    let p14 := fun hu => k310 hu p13
    let p15 := fun hu => k434 hu p10 p14
    let p16 := of_not_ne (fun hu => k79 p9 hu p15)
    let p17 := fun hu => k296 hu p16
    let p18 := fun hu => k445 hu a1 a2 a3 a4
    let p19 := of_not_ne (fun hu => k437 a2 hu p17 p18)
    let p20 := fun hu => k144 hu p16
    let p21 := of_not_ne (fun hu => k11 hu p20 p2)
    k86 p19 p21
  have k448 : c 20 = 0 → c 47 = 0 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k447 hu a0 a1 a2 a3)
    let p1 := fun hu => k45 hu p0
    let p2 := fun hu => k268 p0 hu
    let p3 := fun hu => k342 hu p1 p2
    let p4 := fun hu => k155 hu a1
    let p5 := fun hu => k431 hu p3 p4 a2 a3
    k436 a0 p5 p3 a2 a3
  have k449 : c 30 ≠ 1 → c 47 = 0 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k155 hu a1
    let p1 := fun hu => k439 hu a0 p0 a2 a3
    let p2 := fun hu => k298 hu a1
    let p3 := fun hu => k304 a2 hu
    let p4 := fun hu => k340 hu
    let p5 := of_not_ne (fun hu => k64 p3 p4 hu)
    let p6 := fun hu => k310 hu p5
    let p7 := fun hu => k434 hu p2 p6
    let p8 := of_not_ne (fun hu => k79 p1 hu p7)
    let p9 := fun hu => k112 hu a2
    let p10 := fun hu => k336 hu
    let p11 := of_not_ne (fun hu => k7 p9 p10 hu)
    let p12 := fun hu => k111 p11 hu
    let p13 := fun hu => k426 hu p12
    let p14 := fun hu => k431 hu a0 p0 a2 a3
    let p15 := fun hu => k436 hu p14 a0 a2 a3
    let p16 := of_not_ne (fun hu => k36 p15 p13 hu)
    let p17 := fun hu => k219 hu p16
    let p18 := fun hu => k381 hu p13 p17
    k438 p8 p18 p17 p14 a0 p0 a3
  have k450 : c 47 = 0 → c 33 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k335 hu
    let p2 := of_not_ne (fun hu => k449 hu a0 a1 a2)
    let p3 := fun hu => k287 p2 hu
    let p4 := of_not_ne (fun hu => k65 p1 p3 hu)
    let p5 := fun hu => k56 hu p2
    let p6 := of_not_ne (fun hu => k422 p4 p5 hu)
    let p7 := fun hu => k187 p6 hu
    let p8 := of_not_ne (fun hu => k54 hu p0 p7)
    let p9 := fun hu => k285 p8 hu
    let p10 := fun hu => k298 hu a0
    let p11 := fun hu => k304 a1 hu
    let p12 := fun hu => k340 hu
    let p13 := of_not_ne (fun hu => k64 p11 p12 hu)
    let p14 := fun hu => k310 hu p13
    let p15 := fun hu => k434 hu p10 p14
    let p16 := of_not_ne (fun hu => k79 p9 hu p15)
    let p17 := fun hu => k296 hu p16
    let p18 := fun hu => k448 hu a0 a1 a2
    let p19 := fun hu => k112 hu a1
    let p20 := fun hu => k336 hu
    let p21 := of_not_ne (fun hu => k7 p19 p20 hu)
    let p22 := fun hu => k111 p21 hu
    let p23 := fun hu => k426 hu p22
    let p24 := of_not_ne (fun hu => k36 p18 p23 hu)
    let p25 := fun hu => k219 hu p24
    let p26 := of_not_ne (fun hu => k437 a0 hu p17 p25)
    let p27 := fun hu => k144 hu p16
    let p28 := fun hu => k265 hu p4
    let p29 := fun hu => k155 hu a0
    let p30 := fun hu => k446 hu p28 p29 a1 a2
    let p31 := of_not_ne (fun hu => k11 hu p27 p30)
    k86 p26 p31
  have k451 : c 7 ≠ 0 → c 30 ≠ 1 → c 33 = 0 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k400 hu a3 a4
    let p1 := fun hu => k450 hu a2 p0
    let p2 := of_not_ne (fun hu => k80 p1 hu p0)
    let p3 := fun hu => k156 hu p2
    let p4 := of_not_ne (fun hu => k13 a0 p3 hu)
    let p5 := fun hu => k329 hu a3
    let p6 := fun hu => k440 a1 a0 hu a2 a3 a4
    let p7 := of_not_ne (fun hu => k77 hu p5 p6)
    let p8 := of_not_ne (fun hu => k372 hu p7 a3 a4)
    k151 p4 p8
  have k452 : c 7 = 0 → c 9 ≠ 0 → c 26 ≠ 1 → c 17 ≠ 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k149 a0 hu
    let p1 := of_not_ne (fun hu => k46 p0 a2 hu)
    let p2 := fun hu => k175 hu p1
    let p3 := of_not_ne (fun hu => k20 a1 hu p2)
    let p4 := fun hu => k329 hu a4
    let p5 := fun hu => k152 a0 hu
    let p6 := fun hu => k14 a0 hu
    let p7 := fun hu => k365 hu p5 p6 a4 a5
    let p8 := of_not_ne (fun hu => k77 hu p4 p7)
    let p9 := fun hu => k229 hu p8
    let p10 := of_not_ne (fun hu => k31 p9 hu a3)
    k171 p3 p10
  have k453 : c 2 ≠ 2 → c 2 ≠ 1 → c 18 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k307 hu a3
    let p1 := of_not_ne (fun hu => k4 hu a1 a0)
    let p2 := fun hu => k98 p1 hu
    let p3 := fun hu => k404 hu a3 a4
    let p4 := of_not_ne (fun hu => k16 p2 hu p3)
    let p5 := of_not_ne (fun hu => k443 hu p4 a1 a2 a3 a4)
    let p6 := fun hu => k322 p5 hu
    let p7 := fun hu => k327 hu a4
    let p8 := of_not_ne (fun hu => k74 p6 hu p7)
    let p9 := fun hu => k73 p5 hu
    let p10 := of_not_ne (fun hu => k403 p8 a2 p9 hu a0 a4)
    let p11 := fun hu => k208 p10 hu
    let p12 := of_not_ne (fun hu => k60 hu p0 p11)
    let p13 := fun hu => k400 hu a3 a4
    let p14 := fun hu => k450 hu p12 p13
    let p15 := of_not_ne (fun hu => k80 p14 hu p13)
    let p16 := fun hu => k335 hu
    let p17 := fun hu => k176 hu p5
    let p18 := fun hu => k162 p4 hu
    let p19 := fun hu => k228 hu a2
    let p20 := fun hu => k452 hu p17 p18 p19 a3 a4
    let p21 := of_not_ne (fun hu => k451 p20 hu p12 a3 a4)
    let p22 := fun hu => k287 p21 hu
    let p23 := of_not_ne (fun hu => k65 p16 p22 hu)
    let p24 := fun hu => k265 hu p23
    let p25 := of_not_ne (fun hu => k442 p15 hu p24 p12)
    k446 p25 p24 p20 p12 p13
  have k454 : c 30 = 1 → c 47 = 1 → c 33 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k335 hu
    let p1 := fun hu => k287 a0 hu
    let p2 := of_not_ne (fun hu => k65 p0 p1 hu)
    let p3 := fun hu => k265 hu p2
    let p4 := of_not_ne (fun hu => k442 a1 hu p3 a2)
    let p5 := fun hu => k56 hu a0
    let p6 := of_not_ne (fun hu => k422 p2 p5 hu)
    k139 p4 p6
  have k455 : c 33 = 0 → c 18 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k400 hu a2 a3
    let p1 := fun hu => k450 hu a0 p0
    let p2 := of_not_ne (fun hu => k80 p1 hu p0)
    let p3 := fun hu => k454 hu p2 a0
    let p4 := of_not_ne (fun hu => k451 hu p3 a0 a2 a3)
    let p5 := fun hu => k278 hu a0
    let p6 := fun hu => k283 hu a3
    let p7 := of_not_ne (fun hu => k51 p5 hu p6)
    let p8 := fun hu => k273 hu p7
    let p9 := fun hu => k327 hu a3
    let p10 := of_not_ne (fun hu => k385 a1 hu p8 p9)
    let p11 := fun hu => k167 hu p10
    let p12 := fun hu => k228 hu a1
    let p13 := of_not_ne (fun hu => k452 p4 p11 hu p12 a2 a3)
    let p14 := fun hu => k48 p13 hu
    let p15 := fun hu => k372 p14 hu a2 a3
    let p16 := fun hu => k329 hu a2
    let p17 := fun hu => k152 p4 hu
    let p18 := fun hu => k14 p4 hu
    let p19 := fun hu => k365 hu p17 p18 a2 a3
    k77 p15 p16 p19
  have k456 : c 7 ≠ 2 → c 47 = 1 → c 30 ≠ 1 → c 33 = 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k419 hu a3 a0 a4)
    let p1 := fun hu => k89 p0 hu
    let p2 := fun hu => k224 hu a1
    let p3 := of_not_ne (fun hu => k29 p1 p2 hu)
    let p4 := fun hu => k222 p3 hu
    let p5 := fun hu => k313 hu a1
    let p6 := fun hu => k3 p0 hu
    let p7 := of_not_ne (fun hu => k432 a1 p6 p1 hu)
    let p8 := fun hu => k139 p7 hu
    let p9 := of_not_ne (fun hu => k423 hu p4 p5 p8)
    let p10 := fun hu => k194 hu p9
    let p11 := fun hu => k145 p7 hu
    let p12 := fun hu => k156 hu a1
    let p13 := of_not_ne (fun hu => k13 hu p12 a0)
    let p14 := fun hu => k152 p13 hu
    let p15 := of_not_ne (fun hu => k406 p0 a2 p11 hu p14 a0 a4)
    let p16 := fun hu => k192 hu p15
    let p17 := fun hu => k142 p7 hu
    k24 p10 p16 p17
  have k457 : c 43 ≠ 0 → c 45 = 2 → c 2 ≠ 0 → c 18 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k34 hu a3
    let p1 := fun hu => k455 hu a3 a4 a5
    let p2 := fun hu => k307 hu a4
    let p3 := of_not_ne (fun hu => k60 p1 p2 hu)
    let p4 := fun hu => k208 hu p3
    let p5 := fun hu => k404 hu a4 a5
    let p6 := fun hu => k424 hu a0 a3 a4 a5
    let p7 := fun hu => k327 hu a5
    let p8 := of_not_ne (fun hu => k74 p6 hu p7)
    let p9 := fun hu => k283 hu a5
    let p10 := of_not_ne (fun hu => k346 p0 a2 p4 hu p5 p8 a1 p9)
    let p11 := fun hu => k323 hu p8
    let p12 := of_not_ne (fun hu => k72 a0 p11 hu)
    k178 p10 p12
  have k458 : c 43 = 0 → c 2 ≠ 1 → c 18 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k34 hu a2
    let p1 := fun hu => k322 a0 hu
    let p2 := fun hu => k327 hu a4
    let p3 := of_not_ne (fun hu => k74 p1 hu p2)
    let p4 := fun hu => k276 hu p3
    let p5 := fun hu => k240 a2 hu
    let p6 := fun hu => k136 hu a3
    let p7 := fun hu => k283 hu a4
    let p8 := fun hu => k351 hu p0 a1 p4 p5 p6 p7
    let p9 := fun hu => k164 hu a0
    let p10 := fun hu => k404 hu a3 a4
    let p11 := of_not_ne (fun hu => k16 p9 hu p10)
    let p12 := fun hu => k159 p11 hu
    let p13 := fun hu => k455 hu a2 a3 a4
    let p14 := fun hu => k307 hu a3
    let p15 := of_not_ne (fun hu => k60 p13 p14 hu)
    let p16 := fun hu => k208 hu p15
    k25 p8 p12 p16
  have k459 : c 2 ≠ 1 → c 18 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k458 hu a0 a1 a2 a3
    let p1 := fun hu => k424 hu p0 a1 a2 a3
    let p2 := fun hu => k327 hu a3
    let p3 := of_not_ne (fun hu => k74 p1 hu p2)
    let p4 := fun hu => k276 hu p3
    let p5 := of_not_ne (fun hu => k385 a1 hu p4 p2)
    let p6 := fun hu => k443 p0 hu a0 a1 a2 a3
    let p7 := fun hu => k404 hu a2 a3
    let p8 := of_not_ne (fun hu => k16 hu p6 p7)
    let p9 := fun hu => k158 p8 hu
    let p10 := fun hu => k329 hu a2
    let p11 := of_not_ne (fun hu => k453 hu a0 a1 a2 a3)
    let p12 := fun hu => k6 hu p11
    let p13 := fun hu => k457 p0 hu p12 a1 a2 a3
    let p14 := of_not_ne (fun hu => k77 hu p10 p13)
    let p15 := of_not_ne (fun hu => k372 hu p14 a2 a3)
    let p16 := fun hu => k175 hu p15
    let p17 := fun hu => k301 hu p14
    let p18 := fun hu => k229 hu p14
    let p19 := fun hu => k136 hu a2
    let p20 := fun hu => k321 hu a3
    k384 p5 p9 p16 p7 p17 p18 p19 p20
  have k460 : c 18 = 2 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k459 hu a0 a1 a2)
    let p1 := fun hu => k99 p0 hu
    let p2 := fun hu => k404 hu a1 a2
    let p3 := of_not_ne (fun hu => k16 hu p1 p2)
    let p4 := fun hu => k164 p3 hu
    let p5 := fun hu => k424 hu p4 a0 a1 a2
    let p6 := fun hu => k327 hu a2
    let p7 := of_not_ne (fun hu => k74 p5 hu p6)
    let p8 := fun hu => k276 hu p7
    let p9 := of_not_ne (fun hu => k385 a0 hu p8 p6)
    let p10 := fun hu => k158 p3 hu
    let p11 := fun hu => k329 hu a1
    let p12 := fun hu => k5 hu p0
    let p13 := fun hu => k457 p4 hu p12 a0 a1 a2
    let p14 := of_not_ne (fun hu => k77 hu p11 p13)
    let p15 := of_not_ne (fun hu => k372 hu p14 a1 a2)
    let p16 := fun hu => k175 hu p15
    let p17 := fun hu => k301 hu p14
    let p18 := fun hu => k229 hu p14
    let p19 := fun hu => k136 hu a1
    let p20 := fun hu => k321 hu a2
    k384 p9 p10 p16 p2 p17 p18 p19 p20
  have k461 : c 45 = 0 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k372 hu a0 a1 a2)
    let p1 := fun hu => k151 hu p0
    let p2 := fun hu => k460 hu a1 a2
    let p3 := fun hu => k301 hu a0
    let p4 := fun hu => k136 hu a1
    let p5 := fun hu => k366 hu p2 p3 p4
    let p6 := fun hu => k404 hu a1 a2
    let p7 := of_not_ne (fun hu => k393 p5 p2 p6 hu a1 a2)
    let p8 := fun hu => k206 p7 hu
    let p9 := fun hu => k307 hu a1
    let p10 := of_not_ne (fun hu => k60 p8 p9 hu)
    let p11 := fun hu => k400 hu a1 a2
    let p12 := of_not_ne (fun hu => k419 hu p10 p1 p11)
    let p13 := fun hu => k86 p12 hu
    let p14 := fun hu => k92 p12 hu
    let p15 := fun hu => k89 p12 hu
    let p16 := fun hu => k413 hu p10 p1 p11
    let p17 := fun hu => k122 hu p10
    let p18 := of_not_ne (fun hu => k8 hu p16 p17)
    let p19 := fun hu => k117 p18 hu
    let p20 := fun hu => k340 hu
    let p21 := fun hu => k305 p10 hu
    let p22 := of_not_ne (fun hu => k64 hu p20 p21)
    let p23 := fun hu => k309 hu p22
    let p24 := fun hu => k421 hu p14 p15 p19 p23 p1 p11
    let p25 := of_not_ne (fun hu => k11 p13 p24 hu)
    let p26 := fun hu => k145 p25 hu
    let p27 := fun hu => k408 hu p26 p23 p11
    let p28 := of_not_ne (fun hu => k13 hu p27 p1)
    let p29 := fun hu => k155 p28 hu
    let p30 := of_not_ne (fun hu => k80 p29 hu p11)
    let p31 := of_not_ne (fun hu => k456 p1 p30 hu p10 p11)
    let p32 := fun hu => k56 hu p31
    let p33 := fun hu => k224 hu p30
    let p34 := of_not_ne (fun hu => k29 p15 p33 hu)
    let p35 := fun hu => k222 p34 hu
    let p36 := fun hu => k313 hu p30
    let p37 := fun hu => k139 p25 hu
    k423 p32 p35 p36 p37
  have k462 : c 18 = 0 → c 13 = 0 → c 45 = 2 → c 8 ≠ 2 → c 44 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k158 hu a1
    let p1 := of_not_ne (fun hu => k16 p0 hu a3)
    let p2 := fun hu => k99 hu p1
    let p3 := fun hu => k26 a1 hu
    let p4 := of_not_ne (fun hu => k348 a0 p2 p3 hu a3 a2)
    let p5 := fun hu => k179 hu a0
    let p6 := fun hu => k226 hu a0
    let p7 := fun hu => k231 hu a2
    let p8 := of_not_ne (fun hu => k31 p6 hu p7)
    let p9 := fun hu => k171 hu p8
    let p10 := fun hu => k369 hu p5 p9 a4
    let p11 := fun hu => k165 p1 hu
    let p12 := of_not_ne (fun hu => k72 p10 p11 hu)
    k178 p4 p12
  have k463 : c 13 = 0 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k461 hu a1 a2
    let p1 := fun hu => k329 hu a1
    let p2 := of_not_ne (fun hu => k77 p0 p1 hu)
    let p3 := fun hu => k404 hu a1 a2
    let p4 := fun hu => k327 hu a2
    let p5 := fun hu => k462 hu a0 p2 p3 p4
    let p6 := fun hu => k158 hu a0
    let p7 := of_not_ne (fun hu => k16 p6 hu p3)
    let p8 := fun hu => k99 hu p7
    let p9 := fun hu => k460 hu a1 a2
    let p10 := of_not_ne (fun hu => k32 p5 hu p9)
    let p11 := fun hu => k236 p10 hu
    let p12 := fun hu => k303 hu p2
    let p13 := fun hu => k136 hu a1
    let p14 := fun hu => k283 hu a2
    k351 a0 p5 p8 p11 p12 p13 p14
  have k464 : c 8 = 1 → c 48 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k307 hu a1
    let p1 := fun hu => k463 hu a1 a2
    let p2 := fun hu => k159 a0 hu
    let p3 := of_not_ne (fun hu => k25 p1 p2 hu)
    let p4 := fun hu => k208 p3 hu
    let p5 := of_not_ne (fun hu => k60 hu p0 p4)
    let p6 := fun hu => k400 hu a1 a2
    let p7 := fun hu => k450 hu p5 p6
    let p8 := fun hu => k162 a0 hu
    let p9 := fun hu => k461 hu a1 a2
    let p10 := fun hu => k329 hu a1
    let p11 := of_not_ne (fun hu => k77 p9 p10 hu)
    let p12 := fun hu => k271 hu p11
    let p13 := of_not_ne (fun hu => k46 hu p8 p12)
    let p14 := fun hu => k149 hu p13
    let p15 := of_not_ne (fun hu => k451 p14 hu p5 a1 a2)
    let p16 := fun hu => k454 p15 hu p5
    k80 p7 p16 p6
  have k465 : c 48 = 1 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k460 hu a0 a1
    let p1 := fun hu => k404 hu a0 a1
    let p2 := fun hu => k463 hu a0 a1
    let p3 := of_not_ne (fun hu => k393 hu p0 p1 p2 a0 a1)
    let p4 := fun hu => k241 hu p3
    let p5 := of_not_ne (fun hu => k32 p4 hu p0)
    let p6 := fun hu => k180 hu p5
    let p7 := fun hu => k461 hu a0 a1
    let p8 := fun hu => k329 hu a0
    let p9 := of_not_ne (fun hu => k77 p7 p8 hu)
    let p10 := fun hu => k231 hu p9
    let p11 := fun hu => k345 hu p4 p6 p10
    let p12 := fun hu => k464 hu a0 a1
    let p13 := of_not_ne (fun hu => k16 hu p12 p1)
    let p14 := fun hu => k161 p13 hu
    let p15 := fun hu => k271 hu p9
    let p16 := of_not_ne (fun hu => k46 p14 hu p15)
    let p17 := fun hu => k174 hu p16
    let p18 := of_not_ne (fun hu => k20 p11 p17 hu)
    let p19 := fun hu => k169 p18 hu
    let p20 := of_not_ne (fun hu => k22 hu p6 p19)
    let p21 := fun hu => k182 p20 hu
    let p22 := fun hu => k164 p13 hu
    let p23 := fun hu => k178 p18 hu
    let p24 := of_not_ne (fun hu => k72 p22 hu p23)
    let p25 := fun hu => k323 p24 hu
    let p26 := fun hu => k327 hu a1
    k74 p21 p25 p26
  have k466 : c 16 = 2 → c 47 = 1 → c 30 = 1 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k30 hu a0
    let p1 := fun hu => k56 hu a2
    let p2 := fun hu => k222 a0 hu
    let p3 := fun hu => k290 a2 hu
    let p4 := of_not_ne (fun hu => k423 p1 p2 p3 hu)
    let p5 := fun hu => k139 hu p4
    let p6 := of_not_ne (fun hu => k432 a1 hu p0 p5)
    let p7 := fun hu => k96 p6 hu
    let p8 := fun hu => k3 hu p6
    let p9 := fun hu => k377 hu p7 p8 p5
    let p10 := fun hu => k195 hu a2
    let p11 := of_not_ne (fun hu => k24 p9 p10 hu)
    let p12 := fun hu => k199 p11 hu
    let p13 := of_not_ne (fun hu => k70 hu p7 p12)
    let p14 := fun hu => k251 hu p13
    let p15 := fun hu => k219 a0 hu
    let p16 := of_not_ne (fun hu => k36 p14 hu p15)
    let p17 := fun hu => k123 hu p13
    let p18 := of_not_ne (fun hu => k8 p17 a3 hu)
    let p19 := fun hu => k116 p18 hu
    k426 p16 p19
  have k467 : c 47 = 1 → c 30 = 1 → c 4 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k466 hu a0 a1 a2
    let p1 := fun hu => k335 hu
    let p2 := fun hu => k287 a1 hu
    let p3 := of_not_ne (fun hu => k65 p1 p2 hu)
    let p4 := fun hu => k265 hu p3
    let p5 := of_not_ne (fun hu => k441 p0 a0 p4 hu)
    let p6 := of_not_ne (fun hu => k426 p5 hu)
    let p7 := fun hu => k116 hu p6
    let p8 := of_not_ne (fun hu => k8 hu a2 p7)
    let p9 := fun hu => k252 p5 hu
    let p10 := fun hu => k224 hu a0
    let p11 := of_not_ne (fun hu => k29 hu p10 p0)
    let p12 := fun hu => k89 hu p11
    let p13 := fun hu => k56 hu a1
    let p14 := of_not_ne (fun hu => k422 p3 p13 hu)
    let p15 := fun hu => k139 hu p14
    let p16 := fun hu => k377 hu p9 p12 p15
    let p17 := fun hu => k195 hu a1
    let p18 := of_not_ne (fun hu => k24 p16 p17 hu)
    let p19 := fun hu => k199 p18 hu
    let p20 := of_not_ne (fun hu => k70 hu p9 p19)
    k123 p8 p20
  have k468 : c 47 = 0 → c 30 = 1 → c 4 ≠ 1 → c 7 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k335 hu
    let p2 := fun hu => k287 a1 hu
    let p3 := of_not_ne (fun hu => k65 p1 p2 hu)
    let p4 := fun hu => k56 hu a1
    let p5 := of_not_ne (fun hu => k422 p3 p4 hu)
    let p6 := fun hu => k187 p5 hu
    let p7 := of_not_ne (fun hu => k54 hu p0 p6)
    let p8 := fun hu => k285 p7 hu
    let p9 := fun hu => k298 hu a0
    let p10 := fun hu => k155 hu a0
    let p11 := of_not_ne (fun hu => k13 p10 a3 hu)
    let p12 := fun hu => k154 p11 hu
    let p13 := fun hu => k434 hu p9 p12
    let p14 := of_not_ne (fun hu => k79 p8 hu p13)
    let p15 := fun hu => k144 hu p14
    let p16 := fun hu => k139 hu p5
    let p17 := of_not_ne (fun hu => k11 hu p15 p16)
    let p18 := fun hu => k86 hu p17
    let p19 := fun hu => k296 hu p14
    let p20 := of_not_ne (fun hu => k57 p9 p19 hu)
    let p21 := fun hu => k94 hu p20
    let p22 := of_not_ne (fun hu => k2 p18 hu p21)
    let p23 := fun hu => k96 p22 hu
    let p24 := fun hu => k140 p17 hu
    let p25 := fun hu => k195 hu a1
    let p26 := of_not_ne (fun hu => k24 p24 p25 hu)
    let p27 := fun hu => k199 p26 hu
    let p28 := of_not_ne (fun hu => k70 hu p23 p27)
    let p29 := fun hu => k251 hu p28
    let p30 := of_not_ne (fun hu => k437 a0 p18 p19 hu)
    let p31 := fun hu => k219 p30 hu
    let p32 := of_not_ne (fun hu => k36 p29 hu p31)
    let p33 := fun hu => k123 hu p28
    let p34 := of_not_ne (fun hu => k8 p33 a2 hu)
    let p35 := fun hu => k116 p34 hu
    k426 p32 p35
  have k469 : c 30 = 1 → c 4 ≠ 1 → c 7 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k468 hu a0 a1 a2
    let p1 := fun hu => k467 hu a0 a1
    let p2 := of_not_ne (fun hu => k80 p0 p1 hu)
    let p3 := fun hu => k314 hu p2
    let p4 := of_not_ne (fun hu => k342 a0 hu p3)
    let p5 := fun hu => k195 hu a0
    let p6 := of_not_ne (fun hu => k389 p4 p5 hu p2)
    let p7 := fun hu => k225 hu p2
    let p8 := of_not_ne (fun hu => k381 p4 hu p7)
    let p9 := of_not_ne (fun hu => k426 p8 hu)
    k116 p6 p9
  have k470 : c 31 ≠ 0 → c 46 ≠ 2 → c 34 ≠ 0 → c 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k57 a0 hu a3)
    let p1 := fun hu => k293 p0 hu
    let p2 := fun hu => k405 hu a0 a1
    k62 a2 p1 p2
  have k471 : c 4 = 2 → c 12 ≠ 2 → c 34 ≠ 0 → c 23 ≠ 0 → c 37 ≠ 2 → c 31 ≠ 2 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k116 a0 hu
    let p1 := fun hu => k426 hu p0
    let p2 := fun hu => k381 hu p1 a6
    let p3 := fun hu => k119 a0 hu
    let p4 := of_not_ne (fun hu => k41 a3 hu p3)
    let p5 := fun hu => k192 hu p4
    let p6 := fun hu => k417 a4 hu p2 p5 a3
    let p7 := of_not_ne (fun hu => k470 hu p6 a2 a5)
    let p8 := fun hu => k92 hu p7
    let p9 := of_not_ne (fun hu => k24 hu p5 a1)
    let p10 := fun hu => k197 p9 hu
    let p11 := fun hu => k125 a0 hu
    let p12 := of_not_ne (fun hu => k70 p10 hu p11)
    let p13 := fun hu => k96 hu p12
    let p14 := of_not_ne (fun hu => k2 p8 p13 hu)
    let p15 := fun hu => k140 hu p9
    let p16 := fun hu => k295 p7 hu
    let p17 := of_not_ne (fun hu => k79 p16 hu p6)
    let p18 := fun hu => k144 hu p17
    let p19 := of_not_ne (fun hu => k11 p15 p18 hu)
    k88 p14 p19
  have k472 : c 12 ≠ 1 → c 41 ≠ 0 → c 34 ≠ 0 → c 23 ≠ 0 → c 47 = 2 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k314 hu a4
    let p1 := fun hu => k380 a5 a3 a0 hu p0
    let p2 := fun hu => k300 hu a4
    let p3 := of_not_ne (fun hu => k470 hu p1 a2 p2)
    let p4 := fun hu => k92 hu p3
    let p5 := fun hu => k373 hu a5 a3 p0
    let p6 := fun hu => k225 hu a4
    let p7 := fun hu => k471 hu p5 a2 a3 p0 p2 p6
    let p8 := fun hu => k389 hu a0 p7 a4
    let p9 := fun hu => k390 hu p8 p6
    let p10 := fun hu => k343 hu p4 p9 p6
    let p11 := of_not_ne (fun hu => k70 a1 hu p10)
    let p12 := fun hu => k96 hu p11
    let p13 := of_not_ne (fun hu => k24 hu a0 p5)
    let p14 := fun hu => k140 hu p13
    let p15 := fun hu => k295 p3 hu
    let p16 := of_not_ne (fun hu => k79 p15 hu p1)
    let p17 := fun hu => k144 hu p16
    let p18 := of_not_ne (fun hu => k11 p14 p17 hu)
    let p19 := fun hu => k88 hu p18
    k2 p4 p12 p19
  have k473 : c 1 = 0 → c 6 ≠ 1 → c 34 ≠ 0 → c 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k86 a0 hu
    let p1 := of_not_ne (fun hu => k11 p0 a1 hu)
    let p2 := fun hu => k92 a0 hu
    let p3 := of_not_ne (fun hu => k470 p2 hu a2 a3)
    k145 p1 p3
  have k474 : c 47 = 2 → c 4 ≠ 1 → c 7 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k469 hu a1 a2
    let p1 := fun hu => k157 hu a0
    let p2 := of_not_ne (fun hu => k13 hu a2 p1)
    let p3 := fun hu => k146 p2 hu
    let p4 := fun hu => k314 hu a0
    let p5 := fun hu => k373 hu p0 p3 p4
    let p6 := fun hu => k152 p2 hu
    let p7 := fun hu => k300 hu a0
    let p8 := fun hu => k225 hu a0
    let p9 := fun hu => k471 hu p5 p6 p3 p4 p7 p8
    let p10 := of_not_ne (fun hu => k8 hu a1 p9)
    let p11 := fun hu => k123 p10 hu
    let p12 := of_not_ne (fun hu => k472 hu p11 p6 p3 a0 p0)
    let p13 := fun hu => k198 p12 hu
    let p14 := of_not_ne (fun hu => k70 p11 p13 hu)
    let p15 := fun hu => k141 hu p12
    let p16 := fun hu => k473 hu p15 p6 p7
    let p17 := of_not_ne (fun hu => k343 p14 p16 hu p8)
    let p18 := of_not_ne (fun hu => k390 p17 hu p8)
    let p19 := fun hu => k267 p18 hu
    let p20 := of_not_ne (fun hu => k66 hu p19 p4)
    let p21 := fun hu => k289 hu p20
    let p22 := fun hu => k335 hu
    let p23 := fun hu => k264 p18 hu
    let p24 := of_not_ne (fun hu => k65 p22 p23 hu)
    let p25 := fun hu => k288 hu p24
    k55 p21 p0 p25
  have k475 : c 7 = 0 → c 12 = 1 → c 47 ≠ 2 → c 30 ≠ 1 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k155 a0 hu
    let p1 := of_not_ne (fun hu => k80 p0 hu a2)
    let p2 := fun hu => k224 hu p1
    let p3 := fun hu => k313 hu p1
    let p4 := fun hu => k146 a0 hu
    let p5 := fun hu => k192 a1 hu
    let p6 := of_not_ne (fun hu => k41 p4 p5 hu)
    let p7 := fun hu => k260 p6 hu
    let p8 := of_not_ne (fun hu => k66 hu p3 p7)
    let p9 := fun hu => k289 hu p8
    let p10 := of_not_ne (fun hu => k55 p9 a3 hu)
    let p11 := fun hu => k190 hu p10
    let p12 := of_not_ne (fun hu => k423 p9 hu p3 p11)
    let p13 := fun hu => k222 hu p12
    let p14 := of_not_ne (fun hu => k29 hu p2 p13)
    let p15 := fun hu => k45 hu p12
    let p16 := fun hu => k390 hu p15 p13
    let p17 := fun hu => k119 hu p6
    let p18 := of_not_ne (fun hu => k8 hu a4 p17)
    let p19 := fun hu => k123 p18 hu
    let p20 := fun hu => k198 a1 hu
    let p21 := of_not_ne (fun hu => k70 p19 p20 hu)
    let p22 := fun hu => k253 hu p21
    let p23 := of_not_ne (fun hu => k36 hu p16 p22)
    k217 p14 p23
  have k476 : c 12 = 1 → c 4 ≠ 1 → c 7 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k192 a0 hu
    let p1 := fun hu => k474 hu a1 a2
    let p2 := fun hu => k195 a0 hu
    let p3 := fun hu => k475 hu a0 p1 p2 a1
    let p4 := of_not_ne (fun hu => k13 p3 a2 hu)
    let p5 := fun hu => k148 p4 hu
    let p6 := of_not_ne (fun hu => k41 hu p0 p5)
    let p7 := fun hu => k117 hu p6
    let p8 := of_not_ne (fun hu => k8 p7 a1 hu)
    let p9 := fun hu => k116 p8 hu
    let p10 := fun hu => k426 hu p9
    let p11 := fun hu => k198 a0 hu
    let p12 := fun hu => k125 p8 hu
    let p13 := of_not_ne (fun hu => k70 hu p11 p12)
    let p14 := fun hu => k251 hu p13
    let p15 := of_not_ne (fun hu => k36 p14 p10 hu)
    let p16 := fun hu => k219 hu p15
    let p17 := fun hu => k381 hu p10 p16
    let p18 := fun hu => k258 p6 hu
    let p19 := fun hu => k427 hu p17 p16 p18
    let p20 := of_not_ne (fun hu => k80 hu p19 p1)
    let p21 := fun hu => k95 hu p13
    let p22 := of_not_ne (fun hu => k437 p20 p21 hu p16)
    let p23 := fun hu => k296 p22 hu
    let p24 := fun hu => k298 hu p20
    let p25 := fun hu => k154 p4 hu
    let p26 := fun hu => k434 hu p24 p25
    let p27 := of_not_ne (fun hu => k79 hu p23 p26)
    let p28 := fun hu => k143 hu p27
    let p29 := fun hu => k141 hu a0
    let p30 := fun hu => k223 hu p20
    let p31 := of_not_ne (fun hu => k29 p30 hu p16)
    let p32 := fun hu => k90 hu p31
    let p33 := of_not_ne (fun hu => k2 p21 p32 hu)
    let p34 := fun hu => k88 p33 hu
    k11 p28 p29 p34
  have k477 : c 23 = 0 → c 25 ≠ 1 → c 16 ≠ 2 → c 34 ≠ 2 → c 7 ≠ 0 → c 12 ≠ 1 → c 47 ≠ 2 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k191 hu a0
    let p1 := of_not_ne (fun hu => k24 p0 a5 hu)
    let p2 := fun hu => k196 p1 hu
    let p3 := of_not_ne (fun hu => k55 hu a7 p2)
    let p4 := fun hu => k188 hu p3
    let p5 := fun hu => k142 hu p1
    let p6 := fun hu => k438 hu a1 a2 p5 a7 a4 a6
    let p7 := fun hu => k258 a0 hu
    let p8 := fun hu => k427 hu a1 a2 p7
    let p9 := of_not_ne (fun hu => k80 hu p8 a6)
    let p10 := fun hu => k298 hu p9
    let p11 := fun hu => k434 hu p10 a3
    let p12 := of_not_ne (fun hu => k79 hu p6 p11)
    let p13 := fun hu => k143 hu p12
    let p14 := of_not_ne (fun hu => k11 p13 hu p5)
    let p15 := fun hu => k138 p14 hu
    let p16 := fun hu => k285 hu p12
    let p17 := fun hu => k339 hu
    let p18 := of_not_ne (fun hu => k54 p16 p17 hu)
    let p19 := fun hu => k187 hu p18
    k23 p4 p15 p19
  have k478 : c 37 ≠ 0 → c 37 ≠ 1 → c 25 ≠ 1 → c 16 ≠ 2 → c 34 ≠ 2 → c 7 ≠ 0 → c 12 ≠ 1 → c 47 ≠ 2 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k66 a0 a1 hu)
    let p1 := fun hu => k291 hu p0
    let p2 := of_not_ne (fun hu => k55 hu a8 p1)
    let p3 := fun hu => k194 hu p2
    let p4 := of_not_ne (fun hu => k24 p3 a6 hu)
    let p5 := fun hu => k142 hu p4
    let p6 := fun hu => k438 hu a2 a3 p5 a8 a5 a7
    let p7 := fun hu => k427 hu a2 a3 a0
    let p8 := of_not_ne (fun hu => k80 hu p7 a7)
    let p9 := fun hu => k298 hu p8
    let p10 := fun hu => k434 hu p9 a4
    let p11 := of_not_ne (fun hu => k79 hu p6 p10)
    let p12 := fun hu => k285 hu p11
    let p13 := fun hu => k339 hu
    let p14 := of_not_ne (fun hu => k54 p12 p13 hu)
    let p15 := fun hu => k187 hu p14
    let p16 := fun hu => k143 hu p11
    let p17 := of_not_ne (fun hu => k11 p16 hu p5)
    let p18 := fun hu => k138 p17 hu
    let p19 := fun hu => k268 hu p0
    let p20 := fun hu => k260 hu p0
    k433 p15 p18 p19 p20 a6 a8
  have k479 : c 1 = 2 → c 31 ≠ 1 → c 46 ≠ 2 → c 25 ≠ 1 → c 16 ≠ 2 → c 7 ≠ 0 → c 47 ≠ 2 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k94 a0 hu
    let p1 := of_not_ne (fun hu => k57 hu a1 p0)
    let p2 := fun hu => k88 a0 hu
    let p3 := fun hu => k438 hu a3 a4 p2 a7 a5 a6
    let p4 := of_not_ne (fun hu => k79 hu p3 a2)
    k295 p1 p4
  have k480 : c 20 ≠ 1 → c 16 ≠ 2 → c 34 ≠ 2 → c 23 ≠ 2 → c 7 ≠ 0 → c 12 ≠ 1 → c 47 ≠ 2 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k381 hu a0 a1
    let p1 := fun hu => k477 hu p0 a1 a2 a4 a5 a6 a7
    let p2 := of_not_ne (fun hu => k41 p1 hu a3)
    let p3 := fun hu => k259 p2 hu
    let p4 := of_not_ne (fun hu => k478 hu p3 p0 a1 a2 a4 a5 a6 a7)
    let p5 := fun hu => k312 p4 hu
    let p6 := of_not_ne (fun hu => k80 p5 hu a6)
    let p7 := fun hu => k224 hu p6
    let p8 := of_not_ne (fun hu => k29 hu p7 a1)
    let p9 := fun hu => k89 hu p8
    let p10 := fun hu => k299 hu p6
    let p11 := fun hu => k67 p4 hu
    let p12 := fun hu => k380 a7 p1 a5 hu p11
    let p13 := fun hu => k479 hu p10 p12 p0 a1 a4 a6 a7
    let p14 := of_not_ne (fun hu => k2 p9 hu p13)
    let p15 := fun hu => k373 hu a7 p1 p11
    let p16 := of_not_ne (fun hu => k24 hu a5 p15)
    let p17 := fun hu => k197 p16 hu
    let p18 := fun hu => k343 hu p9 a0 a1
    let p19 := of_not_ne (fun hu => k70 p17 hu p18)
    k96 p14 p19
  have k481 : c 16 ≠ 2 → c 34 ≠ 2 → c 23 ≠ 2 → c 7 ≠ 0 → c 12 ≠ 1 → c 47 ≠ 2 → c 30 ≠ 1 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k335 hu
    let p1 := of_not_ne (fun hu => k480 hu a0 a1 a2 a3 a4 a5 a6)
    let p2 := of_not_ne (fun hu => k390 p1 hu a0)
    let p3 := fun hu => k264 p2 hu
    let p4 := of_not_ne (fun hu => k65 p0 p3 hu)
    let p5 := fun hu => k288 hu p4
    let p6 := of_not_ne (fun hu => k55 hu a6 p5)
    let p7 := fun hu => k194 hu p6
    let p8 := of_not_ne (fun hu => k426 p1 hu)
    let p9 := fun hu => k116 hu p8
    let p10 := of_not_ne (fun hu => k8 hu a7 p9)
    let p11 := fun hu => k123 p10 hu
    let p12 := fun hu => k252 p1 hu
    let p13 := of_not_ne (fun hu => k70 p11 p12 hu)
    let p14 := fun hu => k199 hu p13
    k24 p7 a4 p14
  have k482 : c 20 = 1 → c 25 ≠ 2 → c 23 ≠ 2 → c 12 ≠ 1 → c 30 ≠ 1 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k426 a0 hu)
    let p1 := fun hu => k116 hu p0
    let p2 := of_not_ne (fun hu => k8 hu a5 p1)
    let p3 := fun hu => k123 p2 hu
    let p4 := fun hu => k252 a0 hu
    let p5 := of_not_ne (fun hu => k70 p3 p4 hu)
    let p6 := fun hu => k199 hu p5
    let p7 := of_not_ne (fun hu => k24 hu a3 p6)
    let p8 := fun hu => k194 p7 hu
    let p9 := fun hu => k117 p2 hu
    let p10 := of_not_ne (fun hu => k41 p9 hu a2)
    let p11 := fun hu => k259 p10 hu
    let p12 := of_not_ne (fun hu => k423 p8 a1 p11 hu)
    let p13 := of_not_ne (fun hu => k55 p8 a4 hu)
    k190 p12 p13
  have k483 : c 12 = 0 → c 25 ≠ 2 → c 23 ≠ 2 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k194 a0 hu
    let p1 := fun hu => k191 a0 hu
    let p2 := of_not_ne (fun hu => k41 p1 hu a2)
    let p3 := fun hu => k259 p2 hu
    let p4 := of_not_ne (fun hu => k55 p0 a3 hu)
    let p5 := fun hu => k190 hu p4
    k423 p0 a1 p3 p5
  have k484 : c 34 ≠ 2 → c 23 ≠ 2 → c 4 ≠ 1 → c 7 ≠ 0 → c 12 ≠ 1 → c 47 ≠ 2 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k481 hu a0 a1 a3 a4 a5 a6 a2)
    let p1 := fun hu => k222 p0 hu
    let p2 := fun hu => k482 hu p1 a1 a4 a6 a2
    let p3 := fun hu => k219 p0 hu
    let p4 := of_not_ne (fun hu => k36 hu p2 p3)
    let p5 := fun hu => k251 p4 hu
    let p6 := fun hu => k483 hu p1 a1 a6
    let p7 := of_not_ne (fun hu => k24 p6 a4 hu)
    let p8 := fun hu => k199 p7 hu
    let p9 := of_not_ne (fun hu => k70 p5 hu p8)
    let p10 := fun hu => k96 hu p9
    let p11 := fun hu => k91 hu p0
    let p12 := of_not_ne (fun hu => k2 hu p10 p11)
    let p13 := fun hu => k86 p12 hu
    let p14 := fun hu => k142 hu p7
    let p15 := of_not_ne (fun hu => k11 p13 hu p14)
    let p16 := fun hu => k144 p15 hu
    let p17 := fun hu => k92 p12 hu
    let p18 := fun hu => k434 hu p17 a0
    let p19 := of_not_ne (fun hu => k79 hu p16 p18)
    let p20 := fun hu => k285 hu p19
    let p21 := fun hu => k339 hu
    let p22 := fun hu => k138 p15 hu
    let p23 := of_not_ne (fun hu => k433 hu p22 p1 a1 a4 a6)
    let p24 := fun hu => k187 p23 hu
    k54 p20 p21 p24
  have k485 : c 7 ≠ 0 → c 4 ≠ 1 → c 7 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k13 a0 a2 hu)
    let p1 := fun hu => k154 p0 hu
    let p2 := fun hu => k148 p0 hu
    let p3 := fun hu => k476 hu a1 a2
    let p4 := fun hu => k157 p0 hu
    let p5 := fun hu => k469 hu a1 a2
    k484 p1 p2 a1 a0 p3 p4 p5
  have k486 : c 16 = 2 → c 23 ≠ 2 → c 47 = 1 → c 12 ≠ 1 → c 30 ≠ 1 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k30 hu a0
    let p1 := fun hu => k222 a0 hu
    let p2 := fun hu => k483 hu p1 a1 a4
    let p3 := of_not_ne (fun hu => k24 p2 a3 hu)
    let p4 := fun hu => k142 hu p3
    let p5 := of_not_ne (fun hu => k432 a2 hu p0 p4)
    let p6 := fun hu => k482 hu p1 a1 a3 a4 a5
    let p7 := fun hu => k219 a0 hu
    let p8 := of_not_ne (fun hu => k36 hu p6 p7)
    let p9 := fun hu => k251 p8 hu
    let p10 := fun hu => k199 p3 hu
    let p11 := of_not_ne (fun hu => k70 p9 hu p10)
    k96 p5 p11
  have k487 : c 25 ≠ 2 → c 23 ≠ 2 → c 47 = 1 → c 12 ≠ 1 → c 30 ≠ 1 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k486 hu a1 a2 a3 a4 a5
    let p1 := fun hu => k482 hu a0 a1 a3 a4 a5
    k441 p0 a2 a0 p1
  have k488 : c 23 ≠ 2 → c 47 = 1 → c 34 ≠ 0 → c 23 ≠ 0 → c 7 ≠ 2 → c 12 ≠ 1 → c 47 ≠ 2 → c 30 ≠ 1 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k487 hu a0 a1 a5 a7 a8)
    let p1 := fun hu => k45 hu p0
    let p2 := fun hu => k224 hu a1
    let p3 := fun hu => k486 hu a0 a1 a5 a7 a8
    let p4 := of_not_ne (fun hu => k29 hu p2 p3)
    let p5 := fun hu => k89 hu p4
    let p6 := fun hu => k268 p0 hu
    let p7 := fun hu => k373 hu a7 a3 p6
    let p8 := of_not_ne (fun hu => k24 hu a5 p7)
    let p9 := fun hu => k197 p8 hu
    let p10 := fun hu => k217 p4 hu
    let p11 := fun hu => k390 hu p1 p3
    let p12 := of_not_ne (fun hu => k36 p10 p11 hu)
    let p13 := fun hu => k253 p12 hu
    let p14 := of_not_ne (fun hu => k70 p9 hu p13)
    let p15 := fun hu => k96 hu p14
    let p16 := of_not_ne (fun hu => k2 p5 p15 hu)
    let p17 := fun hu => k94 p16 hu
    let p18 := fun hu => k88 p16 hu
    k418 p1 p17 a6 p3 p18 a5 a3 a2 a4
  have k489 : c 4 ≠ 1 → c 7 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k476 hu a0 a1
    let p1 := of_not_ne (fun hu => k485 hu a0 a1)
    let p2 := fun hu => k155 p1 hu
    let p3 := fun hu => k474 hu a0 a1
    let p4 := of_not_ne (fun hu => k80 p2 hu p3)
    let p5 := fun hu => k152 p1 hu
    let p6 := fun hu => k146 p1 hu
    let p7 := fun hu => k14 p1 hu
    let p8 := fun hu => k469 hu a0 a1
    let p9 := of_not_ne (fun hu => k488 hu p4 p5 p6 p7 p0 p3 p8 a0)
    let p10 := fun hu => k193 hu p9
    let p11 := of_not_ne (fun hu => k24 hu p0 p10)
    let p12 := fun hu => k194 p11 hu
    let p13 := fun hu => k313 hu p4
    let p14 := of_not_ne (fun hu => k55 p12 p8 hu)
    let p15 := fun hu => k190 hu p14
    let p16 := of_not_ne (fun hu => k423 p12 hu p13 p15)
    let p17 := fun hu => k45 hu p16
    let p18 := fun hu => k260 p9 hu
    let p19 := fun hu => k380 p8 p6 p0 hu p18
    let p20 := fun hu => k42 hu p9
    let p21 := fun hu => k406 hu p8 p19 p20 p5 p7 p3
    let p22 := fun hu => k119 hu p9
    let p23 := of_not_ne (fun hu => k8 hu a0 p22)
    let p24 := fun hu => k123 p23 hu
    let p25 := fun hu => k222 hu p16
    let p26 := fun hu => k390 hu p17 p25
    let p27 := fun hu => k343 hu p21 p26 p25
    let p28 := of_not_ne (fun hu => k70 p24 hu p27)
    let p29 := fun hu => k96 hu p28
    let p30 := of_not_ne (fun hu => k2 p21 p29 hu)
    let p31 := fun hu => k94 p30 hu
    let p32 := fun hu => k88 p30 hu
    k418 p17 p31 p3 p25 p32 p0 p6 p5 p7
  have k490 : c 8 = 0 → c 18 ≠ 2 → c 13 ≠ 2 → c 32 ≠ 2 → c 43 ≠ 2 → c 10 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k164 a0 hu
    let p1 := of_not_ne (fun hu => k72 p0 hu a4)
    let p2 := fun hu => k323 p1 hu
    let p3 := fun hu => k327 hu a6
    let p4 := of_not_ne (fun hu => k74 hu p2 p3)
    let p5 := fun hu => k182 hu p4
    let p6 := of_not_ne (fun hu => k22 p5 hu a5)
    let p7 := fun hu => k180 p6 hu
    let p8 := of_not_ne (fun hu => k32 hu p7 a1)
    let p9 := fun hu => k214 hu p8
    let p10 := of_not_ne (fun hu => k368 a0 a2 p9 hu)
    let p11 := fun hu => k241 p8 hu
    let p12 := fun hu => k238 p8 hu
    let p13 := of_not_ne (fun hu => k58 p12 hu a3)
    let p14 := fun hu => k127 hu p13
    let p15 := fun hu => k321 hu a6
    k359 p10 p11 p14 p15
  have k491 : c 18 ≠ 2 → c 13 ≠ 2 → c 32 ≠ 2 → c 43 ≠ 2 → c 10 ≠ 2 → c 17 ≠ 2 → c 8 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k490 hu a0 a1 a2 a3 a4 a7
    let p1 := of_not_ne (fun hu => k16 p0 a6 hu)
    let p2 := fun hu => k100 hu p1
    let p3 := of_not_ne (fun hu => k402 a0 a2 a5 a3 p2 hu a7)
    let p4 := fun hu => k127 p3 hu
    let p5 := of_not_ne (fun hu => k58 hu p4 a2)
    let p6 := fun hu => k238 hu p5
    let p7 := of_not_ne (fun hu => k32 p6 hu a0)
    let p8 := fun hu => k180 hu p7
    let p9 := of_not_ne (fun hu => k22 hu p8 a4)
    let p10 := fun hu => k133 p3 hu
    let p11 := fun hu => k321 hu a7
    let p12 := of_not_ne (fun hu => k69 hu p10 p11)
    let p13 := fun hu => k316 p12 hu
    let p14 := of_not_ne (fun hu => k72 p13 hu a3)
    let p15 := fun hu => k323 p14 hu
    let p16 := fun hu => k327 hu a7
    let p17 := of_not_ne (fun hu => k74 hu p15 p16)
    k182 p9 p17
  have k492 : c 26 = 1 → c 17 ≠ 2 → c 9 ≠ 0 → c 8 ≠ 1 → c 13 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k465 hu a5
    let p1 := fun hu => k333 hu a5
    let p2 := of_not_ne (fun hu => k81 hu p0 p1)
    let p3 := fun hu => k306 hu p2
    let p4 := fun hu => k150 hu a0
    let p5 := of_not_ne (fun hu => k489 hu p4)
    let p6 := fun hu => k121 p5 hu
    let p7 := of_not_ne (fun hu => k60 p3 p6 hu)
    let p8 := fun hu => k208 hu p7
    let p9 := fun hu => k328 hu p2
    let p10 := fun hu => k270 a0 hu
    let p11 := of_not_ne (fun hu => k77 p9 p10 hu)
    let p12 := fun hu => k303 hu p11
    let p13 := fun hu => k174 hu a0
    let p14 := of_not_ne (fun hu => k20 a2 p13 hu)
    let p15 := fun hu => k178 p14 hu
    let p16 := fun hu => k169 p14 hu
    let p17 := of_not_ne (fun hu => k491 hu p8 p12 p15 p16 a1 a3 a5)
    let p18 := of_not_ne (fun hu => k25 a4 hu p8)
    let p19 := fun hu => k204 p18 hu
    let p20 := fun hu => k234 p17 hu
    let p21 := of_not_ne (fun hu => k38 hu p19 p20)
    let p22 := fun hu => k254 p21 hu
    let p23 := fun hu => k283 hu a5
    let p24 := of_not_ne (fun hu => k51 p22 hu p23)
    let p25 := fun hu => k273 hu p24
    let p26 := fun hu => k327 hu a5
    let p27 := of_not_ne (fun hu => k385 p17 hu p25 p26)
    let p28 := fun hu => k182 p27 hu
    let p29 := of_not_ne (fun hu => k74 p28 hu p26)
    let p30 := fun hu => k323 hu p29
    let p31 := of_not_ne (fun hu => k72 hu p30 p15)
    let p32 := fun hu => k164 hu p31
    let p33 := of_not_ne (fun hu => k403 p29 p17 p15 p8 hu a5)
    let p34 := fun hu => k100 p33 hu
    k16 p32 a3 p34
  have k493 : c 47 = 2 → c 33 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k383 a1 hu a0
    k392 a1 p0 a0
  have k494 : c 7 ≠ 2 → c 33 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k493 hu a1
    let p1 := of_not_ne (fun hu => k419 hu a1 a0 p0)
    let p2 := fun hu => k86 p1 hu
    let p3 := fun hu => k92 p1 hu
    let p4 := fun hu => k89 p1 hu
    let p5 := fun hu => k413 hu a1 a0 p0
    let p6 := fun hu => k122 hu a1
    let p7 := of_not_ne (fun hu => k8 hu p5 p6)
    let p8 := fun hu => k117 p7 hu
    let p9 := fun hu => k340 hu
    let p10 := fun hu => k305 a1 hu
    let p11 := of_not_ne (fun hu => k64 hu p9 p10)
    let p12 := fun hu => k309 hu p11
    let p13 := fun hu => k421 hu p3 p4 p8 p12 a0 p0
    let p14 := of_not_ne (fun hu => k11 p2 p13 hu)
    let p15 := of_not_ne (fun hu => k489 p5 hu)
    let p16 := of_not_ne (fun hu => k408 p15 hu p12 p0)
    k145 p14 p16
  have k495 : c 18 = 2 → c 8 = 2 → c 26 ≠ 2 → c 15 ≠ 1 → c 13 ≠ 2 → c 33 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k166 a1 hu
    let p1 := fun hu => k100 hu a1
    let p2 := fun hu => k403 hu a0 p0 a4 p1 a6
    let p3 := fun hu => k327 hu a6
    let p4 := of_not_ne (fun hu => k74 hu p2 p3)
    let p5 := fun hu => k322 hu p4
    let p6 := fun hu => k275 hu p4
    let p7 := fun hu => k182 hu p4
    let p8 := fun hu => k283 hu a6
    k364 a0 a3 p5 p6 p7 a2 a5 p8
  have k496 : c 44 = 0 → c 18 ≠ 2 → c 43 ≠ 2 → c 13 ≠ 2 → c 17 ≠ 2 → c 9 ≠ 0 → c 8 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k182 hu a0
    let p1 := fun hu => k322 hu a0
    let p2 := of_not_ne (fun hu => k72 p1 hu a2)
    let p3 := fun hu => k177 hu p2
    let p4 := of_not_ne (fun hu => k20 a5 p3 hu)
    let p5 := fun hu => k169 p4 hu
    let p6 := of_not_ne (fun hu => k22 p0 hu p5)
    let p7 := fun hu => k180 p6 hu
    let p8 := of_not_ne (fun hu => k32 hu p7 a1)
    let p9 := fun hu => k226 hu p8
    let p10 := fun hu => k465 hu a7
    let p11 := fun hu => k333 hu a7
    let p12 := of_not_ne (fun hu => k81 hu p10 p11)
    let p13 := fun hu => k328 hu p12
    let p14 := of_not_ne (fun hu => k491 a1 a3 hu a2 p5 a4 a6 a7)
    let p15 := fun hu => k303 p14 hu
    let p16 := of_not_ne (fun hu => k77 p13 hu p15)
    let p17 := fun hu => k230 hu p16
    k31 p9 p17 a4
  have k497 : c 33 = 2 → c 17 ≠ 2 → c 9 ≠ 0 → c 8 ≠ 1 → c 13 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k465 hu a5
    let p1 := fun hu => k308 a0 hu
    let p2 := of_not_ne (fun hu => k81 hu p0 p1)
    let p3 := fun hu => k135 hu p2
    let p4 := fun hu => k492 hu a1 a2 a3 a4 a5
    let p5 := of_not_ne (fun hu => k494 hu a0)
    let p6 := fun hu => k151 p5 hu
    let p7 := of_not_ne (fun hu => k46 hu p4 p6)
    let p8 := fun hu => k161 hu p7
    let p9 := of_not_ne (fun hu => k16 p8 a3 hu)
    let p10 := fun hu => k208 hu a0
    let p11 := of_not_ne (fun hu => k25 a4 hu p10)
    let p12 := fun hu => k201 p11 hu
    let p13 := fun hu => k61 hu a0
    let p14 := fun hu => k495 hu p9 p6 p12 p10 p13 a5
    let p15 := fun hu => k166 p9 hu
    let p16 := fun hu => k496 hu p14 p15 p10 a1 a2 a3 a5
    let p17 := fun hu => k327 hu a5
    let p18 := of_not_ne (fun hu => k74 p16 hu p17)
    let p19 := fun hu => k323 hu p18
    let p20 := of_not_ne (fun hu => k72 hu p19 p15)
    let p21 := fun hu => k316 hu p20
    let p22 := fun hu => k321 hu a5
    let p23 := of_not_ne (fun hu => k69 p21 hu p22)
    let p24 := fun hu => k133 hu p23
    let p25 := of_not_ne (fun hu => k9 p3 p24 hu)
    let p26 := fun hu => k100 hu p9
    let p27 := of_not_ne (fun hu => k402 p14 hu a1 p15 p26 p24 a5)
    k128 p25 p27
  have k498 : c 17 ≠ 2 → c 9 ≠ 0 → c 8 ≠ 1 → c 13 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k465 hu a4
    let p1 := fun hu => k333 hu a4
    let p2 := of_not_ne (fun hu => k81 hu p0 p1)
    let p3 := fun hu => k306 hu p2
    let p4 := fun hu => k497 hu a0 a1 a2 a3 a4
    let p5 := of_not_ne (fun hu => k60 p3 hu p4)
    let p6 := fun hu => k207 hu p5
    let p7 := of_not_ne (fun hu => k25 a3 p6 hu)
    let p8 := fun hu => k160 hu p7
    let p9 := of_not_ne (fun hu => k16 hu a2 p8)
    let p10 := fun hu => k161 p9 hu
    let p11 := fun hu => k492 hu a0 a1 a2 a3 a4
    let p12 := of_not_ne (fun hu => k46 p10 p11 hu)
    let p13 := fun hu => k175 hu p12
    let p14 := of_not_ne (fun hu => k20 a1 hu p13)
    let p15 := fun hu => k168 p14 hu
    let p16 := fun hu => k171 p14 hu
    let p17 := of_not_ne (fun hu => k31 hu p16 a0)
    let p18 := fun hu => k226 p17 hu
    let p19 := fun hu => k279 hu p5
    let p20 := fun hu => k283 hu a4
    let p21 := of_not_ne (fun hu => k51 hu p19 p20)
    let p22 := fun hu => k254 hu p21
    let p23 := fun hu => k205 p7 hu
    let p24 := of_not_ne (fun hu => k38 p22 hu p23)
    let p25 := fun hu => k233 hu p24
    let p26 := of_not_ne (fun hu => k32 p18 p25 hu)
    let p27 := fun hu => k181 hu p26
    let p28 := of_not_ne (fun hu => k22 hu p15 p27)
    let p29 := fun hu => k182 p28 hu
    let p30 := of_not_ne (fun hu => k349 p26 p22 hu p20)
    let p31 := fun hu => k276 p30 hu
    let p32 := fun hu => k327 hu a4
    k74 p29 p31 p32
  have k499 : c 33 = 1 → c 17 = 2 → c 8 ≠ 1 → c 13 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k279 hu a0
    let p1 := fun hu => k283 hu a4
    let p2 := of_not_ne (fun hu => k51 hu p0 p1)
    let p3 := fun hu => k254 hu p2
    let p4 := fun hu => k207 hu a0
    let p5 := of_not_ne (fun hu => k25 a3 p4 hu)
    let p6 := fun hu => k205 p5 hu
    let p7 := of_not_ne (fun hu => k38 p3 hu p6)
    let p8 := fun hu => k233 hu p7
    let p9 := fun hu => k228 a1 hu
    let p10 := of_not_ne (fun hu => k32 hu p8 p9)
    let p11 := fun hu => k241 p10 hu
    let p12 := fun hu => k307 a0 hu
    let p13 := fun hu => k333 hu a4
    let p14 := of_not_ne (fun hu => k81 hu p12 p13)
    let p15 := fun hu => k135 hu p14
    let p16 := fun hu => k238 p10 hu
    let p17 := fun hu => k328 hu p14
    let p18 := fun hu => k231 a1 hu
    let p19 := of_not_ne (fun hu => k77 p17 hu p18)
    let p20 := fun hu => k302 hu p19
    let p21 := of_not_ne (fun hu => k58 p16 p20 hu)
    let p22 := fun hu => k128 hu p21
    let p23 := of_not_ne (fun hu => k9 p15 hu p22)
    let p24 := fun hu => k130 p23 hu
    let p25 := fun hu => k160 hu p5
    let p26 := of_not_ne (fun hu => k16 hu a2 p25)
    let p27 := fun hu => k98 hu p26
    let p28 := fun hu => k214 hu p10
    let p29 := fun hu => k202 p5 hu
    let p30 := of_not_ne (fun hu => k28 p28 hu p29)
    let p31 := fun hu => k102 hu p30
    let p32 := of_not_ne (fun hu => k4 p27 p31 hu)
    let p33 := fun hu => k106 p32 hu
    k68 p11 p24 p33
  have k500 : c 9 ≠ 0 → c 8 ≠ 1 → c 13 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k465 hu a3
    let p1 := fun hu => k333 hu a3
    let p2 := of_not_ne (fun hu => k81 hu p0 p1)
    let p3 := fun hu => k328 hu p2
    let p4 := of_not_ne (fun hu => k498 hu a0 a1 a2 a3)
    let p5 := fun hu => k231 p4 hu
    let p6 := of_not_ne (fun hu => k77 p3 hu p5)
    let p7 := fun hu => k302 hu p6
    let p8 := fun hu => k135 hu p2
    let p9 := fun hu => k172 hu p4
    let p10 := of_not_ne (fun hu => k20 a0 hu p9)
    let p11 := fun hu => k177 p10 hu
    let p12 := fun hu => k174 p10 hu
    let p13 := fun hu => k306 hu p2
    let p14 := fun hu => k499 hu p4 a1 a2 a3
    let p15 := of_not_ne (fun hu => k60 p13 p14 hu)
    let p16 := of_not_ne (fun hu => k494 hu p15)
    let p17 := fun hu => k151 p16 hu
    let p18 := of_not_ne (fun hu => k46 hu p12 p17)
    let p19 := fun hu => k161 hu p18
    let p20 := of_not_ne (fun hu => k16 p19 a1 hu)
    let p21 := fun hu => k166 p20 hu
    let p22 := of_not_ne (fun hu => k72 hu p11 p21)
    let p23 := fun hu => k316 hu p22
    let p24 := fun hu => k321 hu a3
    let p25 := of_not_ne (fun hu => k69 p23 hu p24)
    let p26 := fun hu => k133 hu p25
    let p27 := of_not_ne (fun hu => k9 p8 p26 hu)
    let p28 := fun hu => k128 p27 hu
    let p29 := of_not_ne (fun hu => k58 hu p7 p28)
    let p30 := fun hu => k238 hu p29
    let p31 := fun hu => k108 hu p25
    let p32 := fun hu => k100 hu p20
    let p33 := of_not_ne (fun hu => k4 hu p31 p32)
    let p34 := fun hu => k104 p33 hu
    let p35 := fun hu => k131 p27 hu
    let p36 := of_not_ne (fun hu => k68 p34 hu p35)
    let p37 := fun hu => k242 hu p36
    let p38 := fun hu => k228 p4 hu
    k32 p30 p37 p38
  have k501 : c 18 ≠ 2 → c 18 ≠ 1 → c 45 = 2 → c 15 ≠ 1 → c 13 ≠ 2 → c 9 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k32 hu a1 a0)
    let p1 := fun hu => k241 p0 hu
    let p2 := fun hu => k238 p0 hu
    let p3 := fun hu => k303 hu a2
    let p4 := of_not_ne (fun hu => k58 p2 hu p3)
    let p5 := fun hu => k127 hu p4
    let p6 := fun hu => k321 hu a6
    let p7 := fun hu => k359 hu p1 p5 p6
    let p8 := fun hu => k231 hu a2
    let p9 := fun hu => k214 hu p0
    let p10 := of_not_ne (fun hu => k28 p9 a3 hu)
    let p11 := fun hu => k103 hu p10
    let p12 := of_not_ne (fun hu => k402 a0 p3 p8 hu p11 p5 a6)
    let p13 := fun hu => k166 hu p12
    k348 p0 p7 a4 a5 p13 a2
  have k502 : c 33 = 2 → c 9 = 0 → c 13 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k170 a1 hu
    let p1 := fun hu => k465 hu a3
    let p2 := fun hu => k308 a0 hu
    let p3 := of_not_ne (fun hu => k81 hu p1 p2)
    let p4 := fun hu => k328 hu p3
    let p5 := fun hu => k173 a1 hu
    let p6 := of_not_ne (fun hu => k494 hu a0)
    let p7 := fun hu => k151 p6 hu
    let p8 := of_not_ne (fun hu => k46 p5 hu p7)
    let p9 := fun hu => k270 p8 hu
    let p10 := of_not_ne (fun hu => k77 p4 p9 hu)
    let p11 := fun hu => k231 hu p10
    let p12 := of_not_ne (fun hu => k31 p0 hu p11)
    let p13 := fun hu => k227 p12 hu
    let p14 := fun hu => k208 hu a0
    let p15 := of_not_ne (fun hu => k25 a2 hu p14)
    let p16 := fun hu => k201 p15 hu
    let p17 := fun hu => k21 a1 hu
    let p18 := of_not_ne (fun hu => k501 hu p13 p10 p16 p14 p17 a3)
    let p19 := fun hu => k176 a1 hu
    let p20 := fun hu => k167 a1 hu
    let p21 := fun hu => k61 hu a0
    let p22 := fun hu => k280 hu a0
    let p23 := of_not_ne (fun hu => k364 p18 p16 p19 hu p20 p7 p21 p22)
    let p24 := fun hu => k327 hu a3
    let p25 := of_not_ne (fun hu => k385 p18 p20 hu p24)
    k50 p23 p25
  have k503 : c 8 ≠ 1 → c 13 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k500 hu a0 a1 a2)
    let p1 := fun hu => k173 p0 hu
    let p2 := fun hu => k465 hu a2
    let p3 := fun hu => k333 hu a2
    let p4 := of_not_ne (fun hu => k81 hu p2 p3)
    let p5 := fun hu => k306 hu p4
    let p6 := fun hu => k502 hu p0 a1 a2
    let p7 := of_not_ne (fun hu => k60 p5 hu p6)
    let p8 := fun hu => k121 hu p7
    let p9 := of_not_ne (fun hu => k489 p8 hu)
    let p10 := fun hu => k150 p9 hu
    let p11 := of_not_ne (fun hu => k46 p1 p10 hu)
    let p12 := fun hu => k328 hu p4
    let p13 := fun hu => k170 p0 hu
    let p14 := fun hu => k499 p7 hu a0 a1 a2
    let p15 := of_not_ne (fun hu => k31 p13 hu p14)
    let p16 := fun hu => k230 p15 hu
    let p17 := of_not_ne (fun hu => k77 p12 p16 hu)
    k271 p11 p17
  have k504 : c 9 = 0 → c 17 ≠ 2 → c 26 ≠ 1 → c 45 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k170 a0 hu
    let p1 := of_not_ne (fun hu => k31 p0 hu a1)
    let p2 := fun hu => k230 p1 hu
    let p3 := fun hu => k173 a0 hu
    let p4 := of_not_ne (fun hu => k46 p3 a2 hu)
    let p5 := fun hu => k271 p4 hu
    k77 a3 p2 p5
  have k505 : c 18 = 2 → c 9 ≠ 0 → c 13 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k465 hu a3
    let p1 := fun hu => k333 hu a3
    let p2 := of_not_ne (fun hu => k81 hu p0 p1)
    let p3 := fun hu => k306 hu p2
    let p4 := of_not_ne (fun hu => k503 hu a2 a3)
    let p5 := fun hu => k159 p4 hu
    let p6 := of_not_ne (fun hu => k25 a2 p5 hu)
    let p7 := fun hu => k208 p6 hu
    let p8 := of_not_ne (fun hu => k60 p3 hu p7)
    let p9 := fun hu => k279 hu p8
    let p10 := fun hu => k283 hu a3
    let p11 := of_not_ne (fun hu => k51 hu p9 p10)
    let p12 := fun hu => k254 hu p11
    let p13 := of_not_ne (fun hu => k349 a0 p12 hu p10)
    let p14 := fun hu => k276 p13 hu
    let p15 := fun hu => k327 hu a3
    let p16 := of_not_ne (fun hu => k74 hu p14 p15)
    let p17 := fun hu => k182 hu p16
    let p18 := fun hu => k181 hu a0
    let p19 := of_not_ne (fun hu => k22 p17 hu p18)
    let p20 := fun hu => k168 hu p19
    let p21 := fun hu => k322 hu p16
    let p22 := fun hu => k165 p4 hu
    let p23 := of_not_ne (fun hu => k72 p21 p22 hu)
    let p24 := fun hu => k178 hu p23
    k20 a1 p20 p24
  have k506 : c 17 ≠ 2 → c 13 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k503 hu a1 a2)
    let p1 := fun hu => k162 p0 hu
    let p2 := fun hu => k465 hu a2
    let p3 := fun hu => k333 hu a2
    let p4 := of_not_ne (fun hu => k81 hu p2 p3)
    let p5 := fun hu => k328 hu p4
    let p6 := fun hu => k504 hu a0 p1 p5
    let p7 := fun hu => k306 hu p4
    let p8 := fun hu => k159 p0 hu
    let p9 := of_not_ne (fun hu => k25 a1 p8 hu)
    let p10 := fun hu => k208 p9 hu
    let p11 := of_not_ne (fun hu => k60 p7 hu p10)
    let p12 := fun hu => k279 hu p11
    let p13 := fun hu => k283 hu a2
    let p14 := of_not_ne (fun hu => k51 hu p12 p13)
    let p15 := fun hu => k254 hu p14
    let p16 := fun hu => k205 p9 hu
    let p17 := of_not_ne (fun hu => k38 p15 hu p16)
    let p18 := fun hu => k233 hu p17
    let p19 := fun hu => k505 hu p6 a1 a2
    let p20 := of_not_ne (fun hu => k32 hu p18 p19)
    let p21 := fun hu => k226 hu p20
    let p22 := of_not_ne (fun hu => k31 p21 hu a0)
    let p23 := fun hu => k171 hu p22
    let p24 := of_not_ne (fun hu => k20 p6 p23 hu)
    let p25 := fun hu => k179 hu p20
    let p26 := fun hu => k327 hu a2
    let p27 := fun hu => k369 hu p25 p23 p26
    let p28 := fun hu => k165 p0 hu
    let p29 := of_not_ne (fun hu => k72 p27 p28 hu)
    k178 p24 p29
  have k507 : c 13 ≠ 0 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k465 hu a1
    let p1 := fun hu => k333 hu a1
    let p2 := of_not_ne (fun hu => k81 hu p0 p1)
    let p3 := fun hu => k135 hu p2
    let p4 := fun hu => k306 hu p2
    let p5 := of_not_ne (fun hu => k503 hu a0 a1)
    let p6 := fun hu => k159 p5 hu
    let p7 := of_not_ne (fun hu => k25 a0 p6 hu)
    let p8 := fun hu => k208 p7 hu
    let p9 := of_not_ne (fun hu => k60 p4 hu p8)
    let p10 := fun hu => k279 hu p9
    let p11 := fun hu => k283 hu a1
    let p12 := of_not_ne (fun hu => k51 hu p10 p11)
    let p13 := fun hu => k254 hu p12
    let p14 := fun hu => k205 p7 hu
    let p15 := of_not_ne (fun hu => k38 p13 hu p14)
    let p16 := fun hu => k233 hu p15
    let p17 := of_not_ne (fun hu => k506 hu a0 a1)
    let p18 := fun hu => k228 p17 hu
    let p19 := of_not_ne (fun hu => k32 hu p16 p18)
    let p20 := fun hu => k238 p19 hu
    let p21 := fun hu => k328 hu p2
    let p22 := fun hu => k231 p17 hu
    let p23 := of_not_ne (fun hu => k77 p21 hu p22)
    let p24 := fun hu => k302 hu p23
    let p25 := of_not_ne (fun hu => k58 p20 p24 hu)
    let p26 := fun hu => k128 hu p25
    let p27 := of_not_ne (fun hu => k9 p3 hu p26)
    let p28 := fun hu => k133 p27 hu
    let p29 := fun hu => k321 hu a1
    let p30 := of_not_ne (fun hu => k69 hu p28 p29)
    let p31 := fun hu => k107 hu p30
    let p32 := fun hu => k99 hu p5
    let p33 := fun hu => k241 p19 hu
    let p34 := fun hu => k130 p27 hu
    let p35 := of_not_ne (fun hu => k68 p33 p34 hu)
    let p36 := fun hu => k106 hu p35
    k4 p31 p32 p36
  have k508 : c 18 = 0 → c 17 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k465 hu a2
    let p1 := fun hu => k333 hu a2
    let p2 := of_not_ne (fun hu => k81 hu p0 p1)
    let p3 := fun hu => k328 hu p2
    let p4 := fun hu => k231 a1 hu
    let p5 := of_not_ne (fun hu => k77 p3 hu p4)
    let p6 := fun hu => k270 hu p5
    let p7 := of_not_ne (fun hu => k507 hu a2)
    let p8 := fun hu => k158 hu p7
    let p9 := fun hu => k135 hu p2
    let p10 := fun hu => k238 a0 hu
    let p11 := fun hu => k302 hu p5
    let p12 := of_not_ne (fun hu => k58 p10 p11 hu)
    let p13 := fun hu => k128 hu p12
    let p14 := of_not_ne (fun hu => k9 p9 hu p13)
    let p15 := fun hu => k133 p14 hu
    let p16 := fun hu => k321 hu a2
    let p17 := of_not_ne (fun hu => k69 hu p15 p16)
    let p18 := fun hu => k107 hu p17
    let p19 := fun hu => k241 a0 hu
    let p20 := fun hu => k130 p14 hu
    let p21 := of_not_ne (fun hu => k68 p19 p20 hu)
    let p22 := fun hu => k106 hu p21
    let p23 := of_not_ne (fun hu => k4 p18 hu p22)
    let p24 := fun hu => k99 p23 hu
    let p25 := of_not_ne (fun hu => k16 p8 p24 hu)
    let p26 := fun hu => k163 p25 hu
    let p27 := of_not_ne (fun hu => k46 hu p6 p26)
    let p28 := fun hu => k173 hu p27
    let p29 := fun hu => k316 p17 hu
    let p30 := fun hu => k166 p25 hu
    let p31 := of_not_ne (fun hu => k72 p29 hu p30)
    let p32 := fun hu => k177 hu p31
    let p33 := fun hu => k172 hu a1
    k20 p28 p32 p33
  have k509 : c 40 = 1 → c 17 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k465 hu a2
    let p1 := fun hu => k333 hu a2
    let p2 := of_not_ne (fun hu => k81 hu p0 p1)
    let p3 := fun hu => k135 hu p2
    let p4 := fun hu => k133 hu a0
    let p5 := of_not_ne (fun hu => k9 p3 p4 hu)
    let p6 := of_not_ne (fun hu => k507 hu a2)
    let p7 := fun hu => k508 hu a1 a2
    let p8 := fun hu => k108 hu a0
    let p9 := fun hu => k228 a1 hu
    let p10 := of_not_ne (fun hu => k32 p7 hu p9)
    let p11 := fun hu => k236 p10 hu
    let p12 := fun hu => k283 hu a2
    let p13 := of_not_ne (fun hu => k351 p6 p7 p8 p11 hu p4 p12)
    k128 p5 p13
  have k510 : c 17 = 2 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k465 hu a1
    let p1 := fun hu => k333 hu a1
    let p2 := of_not_ne (fun hu => k81 hu p0 p1)
    let p3 := fun hu => k328 hu p2
    let p4 := fun hu => k231 a0 hu
    let p5 := of_not_ne (fun hu => k77 p3 hu p4)
    let p6 := fun hu => k270 hu p5
    let p7 := of_not_ne (fun hu => k507 hu a1)
    let p8 := fun hu => k158 hu p7
    let p9 := fun hu => k509 hu a0 a1
    let p10 := fun hu => k321 hu a1
    let p11 := of_not_ne (fun hu => k69 hu p9 p10)
    let p12 := fun hu => k107 hu p11
    let p13 := fun hu => k200 p7 hu
    let p14 := fun hu => k508 hu a0 a1
    let p15 := fun hu => k228 a0 hu
    let p16 := of_not_ne (fun hu => k32 p14 hu p15)
    let p17 := fun hu => k215 hu p16
    let p18 := of_not_ne (fun hu => k28 p13 p17 hu)
    let p19 := fun hu => k103 hu p18
    let p20 := of_not_ne (fun hu => k4 p12 hu p19)
    let p21 := fun hu => k99 p20 hu
    let p22 := of_not_ne (fun hu => k16 p8 p21 hu)
    let p23 := fun hu => k163 p22 hu
    let p24 := of_not_ne (fun hu => k46 hu p6 p23)
    let p25 := fun hu => k173 hu p24
    let p26 := fun hu => k316 p11 hu
    let p27 := fun hu => k166 p22 hu
    let p28 := of_not_ne (fun hu => k72 p26 hu p27)
    let p29 := fun hu => k177 hu p28
    let p30 := fun hu => k172 hu a0
    k20 p25 p29 p30
  have k511 : c 2 = 1 → c 18 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k507 hu a2)
    let p1 := fun hu => k200 p0 hu
    let p2 := fun hu => k102 a0 hu
    let p3 := of_not_ne (fun hu => k28 p1 p2 hu)
    let p4 := fun hu => k216 p3 hu
    let p5 := fun hu => k158 hu p0
    let p6 := fun hu => k99 a0 hu
    let p7 := of_not_ne (fun hu => k16 p5 p6 hu)
    let p8 := fun hu => k166 p7 hu
    let p9 := fun hu => k26 p0 hu
    let p10 := fun hu => k510 hu a2
    let p11 := of_not_ne (fun hu => k32 a1 hu p4)
    let p12 := fun hu => k180 hu p11
    let p13 := fun hu => k345 hu a1 p12 p10
    let p14 := fun hu => k496 hu p4 p8 p9 p10 p13 p6 a2
    let p15 := fun hu => k108 a0 hu
    let p16 := fun hu => k321 hu a2
    let p17 := of_not_ne (fun hu => k69 hu p15 p16)
    let p18 := fun hu => k316 p17 hu
    let p19 := of_not_ne (fun hu => k72 p18 hu p8)
    let p20 := fun hu => k323 p19 hu
    let p21 := fun hu => k327 hu a2
    k74 p14 p20 p21
  have k512 : c 40 = 0 → c 18 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k510 hu a2
    let p1 := of_not_ne (fun hu => k507 hu a2)
    let p2 := fun hu => k158 hu p1
    let p3 := fun hu => k107 hu a0
    let p4 := fun hu => k511 hu a1 a2
    let p5 := of_not_ne (fun hu => k4 p3 p4 hu)
    let p6 := fun hu => k100 p5 hu
    let p7 := of_not_ne (fun hu => k16 p2 hu p6)
    let p8 := fun hu => k162 p7 hu
    let p9 := fun hu => k465 hu a2
    let p10 := fun hu => k333 hu a2
    let p11 := of_not_ne (fun hu => k81 hu p9 p10)
    let p12 := fun hu => k328 hu p11
    let p13 := fun hu => k504 hu p0 p8 p12
    let p14 := fun hu => k316 a0 hu
    let p15 := fun hu => k165 p7 hu
    let p16 := of_not_ne (fun hu => k72 p14 p15 hu)
    let p17 := fun hu => k178 hu p16
    let p18 := of_not_ne (fun hu => k20 p13 hu p17)
    let p19 := fun hu => k168 p18 hu
    let p20 := fun hu => k200 p1 hu
    let p21 := fun hu => k103 p5 hu
    let p22 := of_not_ne (fun hu => k28 p20 hu p21)
    let p23 := fun hu => k215 p22 hu
    let p24 := of_not_ne (fun hu => k32 a1 p23 hu)
    let p25 := fun hu => k181 hu p24
    let p26 := of_not_ne (fun hu => k22 hu p19 p25)
    let p27 := fun hu => k203 p1 hu
    let p28 := fun hu => k283 hu a2
    let p29 := of_not_ne (fun hu => k349 p24 p27 hu p28)
    let p30 := fun hu => k276 p29 hu
    let p31 := fun hu => k327 hu a2
    let p32 := of_not_ne (fun hu => k74 hu p30 p31)
    k182 p26 p32
  have k513 : c 18 ≠ 0 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k507 hu a1)
    let p1 := fun hu => k511 hu a0 a1
    let p2 := fun hu => k465 hu a1
    let p3 := fun hu => k333 hu a1
    let p4 := of_not_ne (fun hu => k81 hu p2 p3)
    let p5 := fun hu => k135 hu p4
    let p6 := fun hu => k512 hu a0 a1
    let p7 := fun hu => k321 hu a1
    let p8 := of_not_ne (fun hu => k69 p6 hu p7)
    let p9 := fun hu => k133 hu p8
    let p10 := of_not_ne (fun hu => k9 p5 p9 hu)
    let p11 := fun hu => k128 p10 hu
    let p12 := fun hu => k283 hu a1
    let p13 := of_not_ne (fun hu => k351 p0 a0 p1 hu p11 p9 p12)
    let p14 := fun hu => k276 p13 hu
    let p15 := fun hu => k327 hu a1
    let p16 := of_not_ne (fun hu => k74 hu p14 p15)
    let p17 := fun hu => k182 hu p16
    let p18 := fun hu => k236 hu p13
    let p19 := of_not_ne (fun hu => k32 a0 p18 hu)
    let p20 := fun hu => k181 hu p19
    let p21 := of_not_ne (fun hu => k22 p17 hu p20)
    let p22 := fun hu => k168 hu p21
    let p23 := fun hu => k322 hu p16
    let p24 := fun hu => k317 p8 hu
    let p25 := of_not_ne (fun hu => k72 p23 p24 hu)
    let p26 := fun hu => k178 hu p25
    let p27 := of_not_ne (fun hu => k20 hu p22 p26)
    let p28 := fun hu => k510 hu a1
    let p29 := fun hu => k158 hu p0
    let p30 := fun hu => k166 hu p25
    let p31 := of_not_ne (fun hu => k16 p29 hu p30)
    let p32 := fun hu => k162 p31 hu
    let p33 := fun hu => k328 hu p4
    k504 p27 p28 p32 p33
  have k514 : c 49 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k513 hu a0)
    let p1 := fun hu => k34 p0 hu
    let p2 := fun hu => k465 hu a0
    let p3 := fun hu => k333 hu a0
    let p4 := of_not_ne (fun hu => k81 hu p2 p3)
    let p5 := fun hu => k328 hu p4
    let p6 := fun hu => k226 hu p0
    let p7 := fun hu => k510 hu a0
    let p8 := of_not_ne (fun hu => k31 p6 hu p7)
    let p9 := fun hu => k230 p8 hu
    let p10 := of_not_ne (fun hu => k77 p5 p9 hu)
    let p11 := fun hu => k303 hu p10
    let p12 := of_not_ne (fun hu => k507 hu a0)
    let p13 := fun hu => k327 hu a0
    let p14 := of_not_ne (fun hu => k462 p0 p12 p10 hu p13)
    let p15 := fun hu => k166 p14 hu
    let p16 := fun hu => k100 hu p14
    let p17 := fun hu => k238 p0 hu
    let p18 := of_not_ne (fun hu => k58 p17 hu p11)
    let p19 := fun hu => k127 hu p18
    k402 p1 p11 p7 p15 p16 p19 a0
  have k515 : c 43 = 2 → c 8 ≠ 1 → c 49 = 0 → c 2 ≠ 1 → c 18 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k232 a4 hu
    let p1 := fun hu => k166 hu a0
    let p2 := of_not_ne (fun hu => k16 hu a1 p1)
    let p3 := fun hu => k214 hu a4
    let p4 := of_not_ne (fun hu => k368 p2 hu p3 a3)
    let p5 := fun hu => k205 p4 hu
    let p6 := of_not_ne (fun hu => k38 p0 hu p5)
    let p7 := fun hu => k281 hu a2
    let p8 := fun hu => k235 a4 hu
    let p9 := fun hu => k325 hu a2
    let p10 := fun hu => k324 a0 hu
    let p11 := of_not_ne (fun hu => k74 p9 hu p10)
    let p12 := fun hu => k276 hu p11
    let p13 := of_not_ne (fun hu => k49 p8 p12 hu)
    let p14 := fun hu => k274 p13 hu
    let p15 := of_not_ne (fun hu => k51 p7 hu p14)
    k255 p6 p15
  have k516 : c 8 ≠ 1 → c 40 = 1 → c 2 ≠ 1 → c 45 ≠ 1 → c 9 ≠ 1 → c 18 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k232 a5 hu
    let p1 := fun hu => k320 a1 hu
    let p2 := fun hu => k514 hu
    let p3 := of_not_ne (fun hu => k83 hu p1 p2)
    let p4 := fun hu => k281 hu p3
    let p5 := fun hu => k235 a5 hu
    let p6 := fun hu => k317 a1 hu
    let p7 := fun hu => k515 hu a0 p3 a2 a5
    let p8 := of_not_ne (fun hu => k72 hu p6 p7)
    let p9 := fun hu => k179 hu a5
    let p10 := of_not_ne (fun hu => k369 p8 p9 a4 hu)
    let p11 := fun hu => k277 hu p10
    let p12 := of_not_ne (fun hu => k49 p5 hu p11)
    let p13 := fun hu => k273 p12 hu
    let p14 := of_not_ne (fun hu => k51 p4 p13 hu)
    let p15 := fun hu => k256 hu p14
    let p16 := of_not_ne (fun hu => k38 p0 hu p15)
    let p17 := fun hu => k204 hu p16
    let p18 := fun hu => k164 hu p8
    let p19 := of_not_ne (fun hu => k16 p18 a0 hu)
    let p20 := fun hu => k160 p19 hu
    let p21 := of_not_ne (fun hu => k25 hu p17 p20)
    let p22 := fun hu => k206 p21 hu
    let p23 := fun hu => k280 p14 hu
    let p24 := of_not_ne (fun hu => k60 p22 hu p23)
    let p25 := fun hu => k121 hu p24
    let p26 := of_not_ne (fun hu => k489 p25 hu)
    let p27 := fun hu => k150 p26 hu
    let p28 := fun hu => k163 p19 hu
    let p29 := of_not_ne (fun hu => k46 hu p27 p28)
    let p30 := fun hu => k331 hu p3
    let p31 := fun hu => k307 p24 hu
    let p32 := of_not_ne (fun hu => k81 p30 p31 hu)
    let p33 := fun hu => k330 hu p32
    let p34 := of_not_ne (fun hu => k77 hu a3 p33)
    k269 p29 p34
  have k517 : c 7 = 1 → c 33 = 0 → c 33 ≠ 1 → c 26 ≠ 2 → c 8 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k206 hu a1
    let p1 := fun hu => k15 a0 hu
    let p2 := of_not_ne (fun hu => k352 a4 p0 a3 hu p1 a2)
    let p3 := fun hu => k112 hu a1
    let p4 := fun hu => k336 hu
    let p5 := of_not_ne (fun hu => k7 p3 p4 hu)
    let p6 := fun hu => k111 p5 hu
    let p7 := fun hu => k120 hu a1
    let p8 := fun hu => k292 hu p2
    let p9 := fun hu => k63 p2 hu
    let p10 := fun hu => k434 hu p8 p9
    let p11 := fun hu => k398 p2 p6 p7 p10 hu
    let p12 := fun hu => k450 hu a1 p11
    let p13 := fun hu => k156 a0 hu
    k80 p12 p13 p11
  have k518 : c 43 = 0 → c 8 = 1 → c 48 ≠ 0 → c 28 ≠ 0 → c 45 ≠ 1 → c 9 ≠ 1 → c 27 ≠ 0 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k162 a1 hu
    let p1 := fun hu => k176 hu a0
    let p2 := of_not_ne (fun hu => k20 p1 a5 hu)
    let p3 := fun hu => k175 p2 hu
    let p4 := of_not_ne (fun hu => k46 hu p0 p3)
    let p5 := fun hu => k269 p4 hu
    let p6 := of_not_ne (fun hu => k77 p5 a4 hu)
    let p7 := fun hu => k330 p6 hu
    let p8 := of_not_ne (fun hu => k81 a2 hu p7)
    let p9 := fun hu => k307 hu p8
    let p10 := of_not_ne (fun hu => k369 a0 a7 a5 hu)
    let p11 := fun hu => k277 hu p10
    let p12 := of_not_ne (fun hu => k49 a6 hu p11)
    let p13 := fun hu => k273 p12 hu
    let p14 := of_not_ne (fun hu => k51 a3 p13 hu)
    let p15 := fun hu => k280 p14 hu
    let p16 := of_not_ne (fun hu => k60 hu p9 p15)
    let p17 := fun hu => k149 hu p4
    let p18 := fun hu => k517 hu p16 p9 p3 a1
    let p19 := of_not_ne (fun hu => k13 p17 p18 hu)
    let p20 := fun hu => k157 p19 hu
    let p21 := fun hu => k450 hu p16 p20
    let p22 := of_not_ne (fun hu => k80 p21 hu p20)
    let p23 := fun hu => k454 hu p22 p16
    let p24 := fun hu => k431 hu p23 p17 p16 p20
    let p25 := of_not_ne (fun hu => k442 p22 p24 hu p16)
    let p26 := of_not_ne (fun hu => k485 p17 hu p18)
    let p27 := fun hu => k118 p26 hu
    let p28 := fun hu => k148 p19 hu
    let p29 := of_not_ne (fun hu => k41 hu p27 p28)
    let p30 := fun hu => k258 p29 hu
    let p31 := fun hu => k313 hu p22
    let p32 := of_not_ne (fun hu => k66 p30 p31 hu)
    k268 p25 p32
  have k519 : c 40 = 1 → c 2 ≠ 1 → c 45 ≠ 1 → c 9 ≠ 1 → c 18 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k516 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k159 p0 hu
    let p2 := fun hu => k232 a4 hu
    let p3 := fun hu => k320 a0 hu
    let p4 := fun hu => k514 hu
    let p5 := of_not_ne (fun hu => k83 hu p3 p4)
    let p6 := fun hu => k281 hu p5
    let p7 := fun hu => k235 a4 hu
    let p8 := fun hu => k325 hu p5
    let p9 := fun hu => k331 hu p5
    let p10 := fun hu => k179 hu a4
    let p11 := fun hu => k518 hu p0 p9 p6 a2 a3 p7 p10
    let p12 := fun hu => k317 a0 hu
    let p13 := of_not_ne (fun hu => k72 p11 p12 hu)
    let p14 := fun hu => k324 p13 hu
    let p15 := of_not_ne (fun hu => k74 p8 hu p14)
    let p16 := fun hu => k276 hu p15
    let p17 := of_not_ne (fun hu => k49 p7 p16 hu)
    let p18 := fun hu => k274 p17 hu
    let p19 := of_not_ne (fun hu => k51 p6 hu p18)
    let p20 := fun hu => k279 p19 hu
    let p21 := fun hu => k357 hu p2 p20 p18
    let p22 := of_not_ne (fun hu => k25 hu p1 p21)
    let p23 := fun hu => k178 hu p13
    let p24 := of_not_ne (fun hu => k20 hu a3 p23)
    let p25 := fun hu => k173 p24 hu
    let p26 := fun hu => k162 p0 hu
    let p27 := of_not_ne (fun hu => k46 p25 p26 hu)
    let p28 := fun hu => k151 hu p27
    let p29 := fun hu => k494 p28 hu
    let p30 := of_not_ne (fun hu => k60 hu p20 p29)
    k206 p22 p30
  have k520 : c 8 = 1 → c 45 ≠ 0 → c 43 ≠ 0 → c 9 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k162 a0 hu
    let p1 := fun hu => k504 hu a4 p0 a1
    let p2 := of_not_ne (fun hu => k20 p1 a3 hu)
    let p3 := fun hu => k165 a0 hu
    let p4 := of_not_ne (fun hu => k72 a2 p3 hu)
    k178 p2 p4
  have k521 : c 40 = 0 → c 2 ≠ 1 → c 18 = 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k319 a0 hu
    let p1 := fun hu => k514 hu
    let p2 := of_not_ne (fun hu => k83 p0 hu p1)
    let p3 := fun hu => k332 hu p2
    let p4 := fun hu => k132 hu a0
    let p5 := fun hu => k241 a2 hu
    let p6 := fun hu => k107 hu a0
    let p7 := of_not_ne (fun hu => k4 p6 a1 hu)
    let p8 := fun hu => k106 p7 hu
    let p9 := of_not_ne (fun hu => k68 p5 hu p8)
    let p10 := fun hu => k130 hu p9
    let p11 := of_not_ne (fun hu => k9 p4 p10 hu)
    let p12 := fun hu => k137 p11 hu
    let p13 := of_not_ne (fun hu => k81 hu p3 p12)
    let p14 := fun hu => k328 hu p13
    let p15 := fun hu => k316 a0 hu
    let p16 := fun hu => k226 hu a2
    let p17 := of_not_ne (fun hu => k31 p16 hu a3)
    let p18 := fun hu => k171 hu p17
    let p19 := fun hu => k520 hu p14 p15 p18 a3
    let p20 := fun hu => k100 p7 hu
    let p21 := of_not_ne (fun hu => k16 hu p19 p20)
    let p22 := fun hu => k161 p21 hu
    let p23 := fun hu => k230 p17 hu
    let p24 := of_not_ne (fun hu => k77 p14 p23 hu)
    let p25 := fun hu => k271 hu p24
    let p26 := of_not_ne (fun hu => k46 p22 hu p25)
    let p27 := fun hu => k150 hu p26
    let p28 := of_not_ne (fun hu => k489 hu p27)
    let p29 := fun hu => k306 hu p13
    let p30 := fun hu => k214 hu a2
    let p31 := of_not_ne (fun hu => k368 p21 hu p30 a1)
    let p32 := fun hu => k208 p31 hu
    let p33 := of_not_ne (fun hu => k60 p29 hu p32)
    k121 p28 p33
  have k522 : c 48 = 0 → c 5 ≠ 2 → c 45 ≠ 1 → c 32 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k135 hu a0
    let p1 := of_not_ne (fun hu => k9 p0 hu a1)
    let p2 := fun hu => k127 p1 hu
    let p3 := fun hu => k328 hu a0
    let p4 := of_not_ne (fun hu => k77 p3 a2 hu)
    let p5 := fun hu => k303 hu p4
    k58 a3 p2 p5
  have k523 : c 28 = 2 → c 33 ≠ 1 → c 13 ≠ 2 → c 21 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k280 a0 hu
    let p1 := of_not_ne (fun hu => k60 hu a1 p0)
    let p2 := fun hu => k206 hu p1
    let p3 := fun hu => k256 hu a0
    let p4 := of_not_ne (fun hu => k38 a3 hu p3)
    let p5 := fun hu => k204 hu p4
    k25 p2 p5 a2
  have k524 : c 28 = 1 → c 44 ≠ 1 → c 27 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k282 a0 hu
    let p1 := fun hu => k514 hu
    let p2 := of_not_ne (fun hu => k83 hu p0 p1)
    let p3 := fun hu => k325 hu p2
    let p4 := fun hu => k273 hu a0
    let p5 := of_not_ne (fun hu => k49 a2 p4 hu)
    let p6 := fun hu => k277 p5 hu
    k74 p3 a1 p6
  have k525 : c 33 ≠ 1 → c 28 ≠ 1 → c 13 ≠ 2 → c 48 ≠ 0 → c 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k523 hu a0 a2 a4
    let p1 := of_not_ne (fun hu => k51 hu a1 p0)
    let p2 := fun hu => k281 p1 hu
    let p3 := fun hu => k514 hu
    let p4 := of_not_ne (fun hu => k83 p2 hu p3)
    let p5 := fun hu => k332 hu p4
    let p6 := fun hu => k278 p1 hu
    let p7 := of_not_ne (fun hu => k60 p6 a0 hu)
    let p8 := fun hu => k308 p7 hu
    k81 a3 p5 p8
  have k526 : c 33 = 1 → c 26 ≠ 2 → c 48 ≠ 0 → c 45 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k121 hu a0
    let p1 := of_not_ne (fun hu => k489 p0 hu)
    let p2 := fun hu => k150 p1 hu
    let p3 := of_not_ne (fun hu => k46 hu p2 a1)
    let p4 := fun hu => k307 a0 hu
    let p5 := of_not_ne (fun hu => k81 a2 p4 hu)
    let p6 := fun hu => k330 hu p5
    let p7 := of_not_ne (fun hu => k77 hu a3 p6)
    k269 p3 p7
  have k527 : c 44 = 1 → c 43 ≠ 2 → c 9 ≠ 1 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k76 a0 hu
    let p1 := fun hu => k369 hu a3 a2 p0
    let p2 := fun hu => k323 hu a0
    k72 p1 p2 a1
  have k528 : c 43 = 0 → c 28 ≠ 1 → c 48 ≠ 0 → c 8 ≠ 0 → c 45 ≠ 1 → c 9 ≠ 1 → c 27 ≠ 0 → c 21 ≠ 0 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k176 hu a0
    let p1 := of_not_ne (fun hu => k20 p0 a5 hu)
    let p2 := fun hu => k175 p1 hu
    let p3 := fun hu => k526 hu p2 a2 a4
    let p4 := of_not_ne (fun hu => k525 p3 a1 hu a2 a7)
    let p5 := fun hu => k160 hu p4
    let p6 := of_not_ne (fun hu => k16 a3 hu p5)
    let p7 := of_not_ne (fun hu => k357 p4 a7 p3 hu)
    let p8 := fun hu => k52 hu p7
    k518 a0 p6 a2 p8 a4 a5 a6 a8
  have k529 : c 2 ≠ 1 → c 18 = 0 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k521 hu a0 a1 a2
    let p1 := fun hu => k226 hu a1
    let p2 := of_not_ne (fun hu => k31 p1 hu a2)
    let p3 := fun hu => k230 p2 hu
    let p4 := fun hu => k171 hu p2
    let p5 := fun hu => k519 hu a0 p3 p4 a1
    let p6 := of_not_ne (fun hu => k69 p0 p5 hu)
    let p7 := fun hu => k318 p6 hu
    let p8 := fun hu => k179 hu a1
    let p9 := fun hu => k527 hu p7 p4 p8
    let p10 := fun hu => k235 a1 hu
    let p11 := fun hu => k524 hu p9 p10
    let p12 := fun hu => k109 hu p6
    let p13 := of_not_ne (fun hu => k4 hu a0 p12)
    let p14 := fun hu => k98 p13 hu
    let p15 := fun hu => k134 hu p6
    let p16 := fun hu => k238 a1 hu
    let p17 := fun hu => k522 hu p15 p3 p16
    let p18 := fun hu => k232 a1 hu
    let p19 := fun hu => k528 hu p11 p17 p14 p3 p4 p10 p18 p8
    let p20 := of_not_ne (fun hu => k72 p19 hu p7)
    let p21 := fun hu => k165 hu p20
    let p22 := of_not_ne (fun hu => k16 p14 p21 hu)
    let p23 := fun hu => k160 p22 hu
    let p24 := of_not_ne (fun hu => k525 hu p11 p23 p17 p18)
    let p25 := fun hu => k163 p22 hu
    k526 p24 p25 p17 p3
  have k530 : c 33 = 1 → c 48 ≠ 0 → c 13 ≠ 2 → c 8 ≠ 1 → c 45 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k207 hu a0
    let p1 := of_not_ne (fun hu => k25 hu p0 a2)
    let p2 := fun hu => k158 hu p1
    let p3 := of_not_ne (fun hu => k526 a0 hu a1 a4)
    let p4 := fun hu => k163 hu p3
    k16 p2 a3 p4
  have k531 : c 18 = 0 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k241 a0 hu
    let p1 := of_not_ne (fun hu => k529 hu a0 a1)
    let p2 := fun hu => k105 p1 hu
    let p3 := of_not_ne (fun hu => k68 p0 p2 hu)
    let p4 := fun hu => k131 hu p3
    let p5 := fun hu => k226 hu a0
    let p6 := of_not_ne (fun hu => k31 p5 hu a1)
    let p7 := fun hu => k230 p6 hu
    let p8 := fun hu => k238 a0 hu
    let p9 := fun hu => k522 hu p4 p7 p8
    let p10 := fun hu => k214 hu a0
    let p11 := fun hu => k102 p1 hu
    let p12 := of_not_ne (fun hu => k28 p10 p11 hu)
    let p13 := fun hu => k202 hu p12
    let p14 := fun hu => k99 p1 hu
    let p15 := fun hu => k530 hu p9 p13 p14 p7
    let p16 := fun hu => k232 a0 hu
    let p17 := of_not_ne (fun hu => k525 p15 hu p13 p9 p16)
    let p18 := fun hu => k282 p17 hu
    let p19 := fun hu => k514 hu
    let p20 := of_not_ne (fun hu => k83 hu p18 p19)
    let p21 := fun hu => k319 hu p20
    let p22 := fun hu => k108 p1 hu
    let p23 := fun hu => k235 a0 hu
    let p24 := of_not_ne (fun hu => k524 p17 hu p23)
    let p25 := fun hu => k171 hu p6
    let p26 := fun hu => k179 hu a0
    let p27 := of_not_ne (fun hu => k527 p24 hu p25 p26)
    let p28 := fun hu => k318 hu p27
    k69 p21 p22 p28
  have k532 : c 45 = 2 → c 9 ≠ 0 → c 38 ≠ 1 → c 32 ≠ 1 → c 13 ≠ 2 → c 28 = 1 → c 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k282 a5 hu
    let p1 := fun hu => k513 a6 hu
    let p2 := of_not_ne (fun hu => k83 hu p0 p1)
    let p3 := fun hu => k319 hu p2
    let p4 := fun hu => k303 hu a0
    let p5 := of_not_ne (fun hu => k58 hu a3 p4)
    let p6 := fun hu => k126 hu p5
    let p7 := fun hu => k331 hu p2
    let p8 := fun hu => k330 a0 hu
    let p9 := of_not_ne (fun hu => k81 p7 hu p8)
    let p10 := fun hu => k136 hu p9
    let p11 := of_not_ne (fun hu => k9 p6 p10 hu)
    let p12 := fun hu => k134 p11 hu
    let p13 := of_not_ne (fun hu => k69 p3 hu p12)
    let p14 := fun hu => k108 hu p13
    let p15 := fun hu => k273 hu a5
    let p16 := fun hu => k53 a5 hu
    let p17 := fun hu => k351 hu a6 p14 p15 p4 p10 p16
    let p18 := of_not_ne (fun hu => k25 p17 hu a4)
    let p19 := fun hu => k159 hu p18
    let p20 := fun hu => k131 p11 hu
    let p21 := of_not_ne (fun hu => k68 hu a2 p20)
    let p22 := fun hu => k104 hu p21
    let p23 := of_not_ne (fun hu => k4 p22 p14 hu)
    let p24 := fun hu => k100 p23 hu
    let p25 := of_not_ne (fun hu => k16 hu p19 p24)
    let p26 := fun hu => k161 p25 hu
    let p27 := fun hu => k271 hu a0
    let p28 := of_not_ne (fun hu => k46 p26 hu p27)
    let p29 := fun hu => k174 hu p28
    let p30 := fun hu => k164 p25 hu
    let p31 := fun hu => k317 p13 hu
    let p32 := of_not_ne (fun hu => k72 p30 p31 hu)
    let p33 := fun hu => k178 hu p32
    k20 a1 p29 p33
  have k533 : c 7 = 2 → c 4 = 1 → c 33 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k157 a0 hu
    let p1 := fun hu => k450 hu a2 p0
    let p2 := of_not_ne (fun hu => k80 p1 hu p0)
    let p3 := fun hu => k112 hu a2
    let p4 := fun hu => k336 hu
    let p5 := of_not_ne (fun hu => k7 p3 p4 hu)
    let p6 := fun hu => k111 p5 hu
    let p7 := fun hu => k426 hu p6
    let p8 := fun hu => k124 a1 hu
    let p9 := of_not_ne (fun hu => k425 hu p8 a2)
    let p10 := fun hu => k251 hu p9
    let p11 := of_not_ne (fun hu => k36 p10 p7 hu)
    let p12 := fun hu => k219 hu p11
    let p13 := fun hu => k381 hu p7 p12
    let p14 := fun hu => k118 a1 hu
    let p15 := fun hu => k148 a0 hu
    let p16 := of_not_ne (fun hu => k41 hu p14 p15)
    let p17 := fun hu => k258 p16 hu
    k427 p2 p13 p12 p17
  have k534 : c 7 = 1 → c 33 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k153 a0 hu
    let p1 := fun hu => k304 a1 hu
    let p2 := fun hu => k340 hu
    let p3 := of_not_ne (fun hu => k64 p1 p2 hu)
    let p4 := fun hu => k310 hu p3
    let p5 := of_not_ne (fun hu => k62 hu p0 p4)
    let p6 := fun hu => k112 hu a1
    let p7 := fun hu => k336 hu
    let p8 := of_not_ne (fun hu => k7 p6 p7 hu)
    let p9 := fun hu => k111 p8 hu
    let p10 := fun hu => k120 hu a1
    let p11 := fun hu => k292 hu p5
    let p12 := fun hu => k434 hu p11 p4
    let p13 := fun hu => k398 p5 p9 p10 p12 hu
    let p14 := fun hu => k450 hu a1 p13
    let p15 := fun hu => k156 a0 hu
    k80 p14 p15 p13
  have k535 : c 18 = 1 → c 13 ≠ 2 → c 28 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k282 a2 hu
    let p1 := fun hu => k33 hu a0
    let p2 := fun hu => k513 p1 hu
    let p3 := of_not_ne (fun hu => k83 hu p0 p2)
    let p4 := fun hu => k319 hu p3
    let p5 := fun hu => k279 a2 hu
    let p6 := fun hu => k331 hu p3
    let p7 := fun hu => k227 hu a0
    let p8 := of_not_ne (fun hu => k31 hu p7 a3)
    let p9 := fun hu => k229 p8 hu
    let p10 := fun hu => k180 hu a0
    let p11 := fun hu => k345 hu p1 p10 a3
    let p12 := fun hu => k242 a0 hu
    let p13 := fun hu => k239 a0 hu
    let p14 := fun hu => k532 hu p11 p12 p13 a1 a2 p1
    let p15 := of_not_ne (fun hu => k77 p9 hu p14)
    let p16 := fun hu => k329 p15 hu
    let p17 := of_not_ne (fun hu => k81 p6 p16 hu)
    let p18 := fun hu => k308 hu p17
    let p19 := of_not_ne (fun hu => k60 hu p5 p18)
    let p20 := fun hu => k206 hu p19
    let p21 := of_not_ne (fun hu => k25 p20 hu a1)
    let p22 := fun hu => k159 hu p21
    let p23 := fun hu => k534 hu p19
    let p24 := of_not_ne (fun hu => k489 hu p23)
    let p25 := fun hu => k533 hu p24 p19
    let p26 := of_not_ne (fun hu => k13 hu p23 p25)
    let p27 := fun hu => k149 p26 hu
    let p28 := fun hu => k270 hu p15
    let p29 := of_not_ne (fun hu => k46 p27 p28 hu)
    let p30 := fun hu => k163 hu p29
    let p31 := of_not_ne (fun hu => k16 hu p22 p30)
    let p32 := fun hu => k164 p31 hu
    let p33 := fun hu => k175 hu p29
    let p34 := of_not_ne (fun hu => k20 p11 hu p33)
    let p35 := fun hu => k177 p34 hu
    let p36 := of_not_ne (fun hu => k72 p32 p35 hu)
    let p37 := fun hu => k318 hu p36
    let p38 := of_not_ne (fun hu => k69 p4 hu p37)
    let p39 := fun hu => k133 hu p38
    let p40 := fun hu => k137 hu p17
    let p41 := of_not_ne (fun hu => k9 hu p39 p40)
    let p42 := fun hu => k108 hu p38
    let p43 := of_not_ne (fun hu => k386 a0 p42 hu p20 p30)
    k129 p41 p43
  have k536 : c 45 = 1 → c 26 ≠ 0 → c 8 ≠ 1 → c 32 ≠ 2 → c 49 = 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k319 hu a4
    let p1 := fun hu => k302 hu a0
    let p2 := of_not_ne (fun hu => k58 hu p1 a3)
    let p3 := fun hu => k126 hu p2
    let p4 := fun hu => k331 hu a4
    let p5 := fun hu => k329 a0 hu
    let p6 := of_not_ne (fun hu => k81 p4 p5 hu)
    let p7 := fun hu => k137 hu p6
    let p8 := of_not_ne (fun hu => k9 p3 hu p7)
    let p9 := fun hu => k133 p8 hu
    let p10 := of_not_ne (fun hu => k69 p0 p9 hu)
    let p11 := fun hu => k270 hu a0
    let p12 := of_not_ne (fun hu => k46 a1 p11 hu)
    let p13 := fun hu => k163 hu p12
    let p14 := of_not_ne (fun hu => k16 hu a2 p13)
    let p15 := fun hu => k164 p14 hu
    let p16 := fun hu => k78 hu a0
    let p17 := fun hu => k504 hu a5 p11 p16
    let p18 := fun hu => k175 hu p12
    let p19 := of_not_ne (fun hu => k20 p17 hu p18)
    let p20 := fun hu => k177 p19 hu
    let p21 := of_not_ne (fun hu => k72 p15 p20 hu)
    k318 p10 p21
  have k537 : c 9 = 1 → c 45 ≠ 1 → c 26 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k171 a0 hu
    let p1 := of_not_ne (fun hu => k31 hu p0 a3)
    let p2 := fun hu => k229 p1 hu
    let p3 := fun hu => k174 a0 hu
    let p4 := of_not_ne (fun hu => k46 a2 p3 hu)
    let p5 := fun hu => k271 p4 hu
    k77 p2 a1 p5
  have k538 : c 45 = 0 → c 5 ≠ 2 → c 2 ≠ 0 → c 8 ≠ 1 → c 18 = 2 → c 28 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k273 hu a5
    let p1 := fun hu => k53 a5 hu
    let p2 := of_not_ne (fun hu => k349 a4 hu p0 p1)
    let p3 := fun hu => k203 hu p2
    let p4 := fun hu => k301 hu a0
    let p5 := fun hu => k240 a4 hu
    let p6 := of_not_ne (fun hu => k58 p4 hu p5)
    let p7 := fun hu => k127 hu p6
    let p8 := of_not_ne (fun hu => k9 hu p7 a1)
    let p9 := fun hu => k129 p8 hu
    let p10 := fun hu => k243 a4 hu
    let p11 := of_not_ne (fun hu => k68 p9 hu p10)
    let p12 := fun hu => k105 hu p11
    let p13 := of_not_ne (fun hu => k4 a2 p12 hu)
    let p14 := fun hu => k100 p13 hu
    let p15 := of_not_ne (fun hu => k16 hu a3 p14)
    let p16 := fun hu => k164 p15 hu
    let p17 := fun hu => k282 a5 hu
    let p18 := fun hu => k34 hu a4
    let p19 := fun hu => k513 p18 hu
    let p20 := of_not_ne (fun hu => k83 hu p17 p19)
    let p21 := fun hu => k319 hu p20
    let p22 := fun hu => k109 p13 hu
    let p23 := of_not_ne (fun hu => k69 p21 hu p22)
    let p24 := fun hu => k317 p23 hu
    let p25 := of_not_ne (fun hu => k72 p16 p24 hu)
    let p26 := fun hu => k178 hu p25
    let p27 := fun hu => k229 hu a0
    let p28 := fun hu => k384 hu p3 p26 p14 p4 p27 p7 p22
    let p29 := fun hu => k324 p25 hu
    k385 a4 p28 p0 p29
  have k539 : c 5 ≠ 2 → c 45 ≠ 1 → c 34 ≠ 0 → c 7 ≠ 2 → c 18 = 2 → c 13 ≠ 2 → c 28 = 1 → c 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k273 hu a6
    let p1 := fun hu => k237 a4 hu
    let p2 := of_not_ne (fun hu => k49 hu p0 p1)
    let p3 := fun hu => k275 p2 hu
    let p4 := fun hu => k53 a6 hu
    let p5 := of_not_ne (fun hu => k349 a4 hu p0 p4)
    let p6 := fun hu => k203 hu p5
    let p7 := of_not_ne (fun hu => k25 p6 hu a5)
    let p8 := fun hu => k201 p7 hu
    let p9 := fun hu => k216 hu a4
    let p10 := of_not_ne (fun hu => k28 hu p8 p9)
    let p11 := fun hu => k101 hu p10
    let p12 := fun hu => k279 a6 hu
    let p13 := fun hu => k494 a3 hu
    let p14 := of_not_ne (fun hu => k60 hu p12 p13)
    let p15 := fun hu => k306 p14 hu
    let p16 := fun hu => k159 hu p7
    let p17 := fun hu => k538 hu a0 p11 p16 a4 a6
    let p18 := of_not_ne (fun hu => k77 p17 a1 hu)
    let p19 := fun hu => k330 p18 hu
    let p20 := of_not_ne (fun hu => k81 p15 hu p19)
    let p21 := fun hu => k136 hu p20
    let p22 := of_not_ne (fun hu => k9 hu p21 a0)
    let p23 := fun hu => k129 p22 hu
    let p24 := fun hu => k243 a4 hu
    let p25 := of_not_ne (fun hu => k68 p23 hu p24)
    let p26 := fun hu => k105 hu p25
    let p27 := of_not_ne (fun hu => k353 a7 p26 hu p0 p18 a2 a3 p20 p4)
    let p28 := fun hu => k164 p27 hu
    let p29 := fun hu => k282 a6 hu
    let p30 := fun hu => k513 a7 hu
    let p31 := of_not_ne (fun hu => k83 hu p29 p30)
    let p32 := fun hu => k319 hu p31
    let p33 := of_not_ne (fun hu => k4 p11 p26 hu)
    let p34 := fun hu => k109 p33 hu
    let p35 := of_not_ne (fun hu => k69 p32 hu p34)
    let p36 := fun hu => k317 p35 hu
    let p37 := of_not_ne (fun hu => k72 p28 p36 hu)
    let p38 := fun hu => k178 hu p37
    let p39 := fun hu => k18 p27 hu
    let p40 := fun hu => k346 a7 p11 a5 p38 p39 hu p18 p4
    let p41 := fun hu => k324 p37 hu
    k74 p3 p40 p41
  have k540 : c 7 ≠ 2 → c 7 ≠ 1 → c 13 ≠ 2 → c 28 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k13 hu a1 a0)
    let p1 := fun hu => k149 p0 hu
    let p2 := fun hu => k279 a3 hu
    let p3 := fun hu => k494 a0 hu
    let p4 := of_not_ne (fun hu => k60 hu p2 p3)
    let p5 := fun hu => k206 hu p4
    let p6 := of_not_ne (fun hu => k25 p5 hu a2)
    let p7 := fun hu => k159 hu p6
    let p8 := fun hu => k531 hu a4
    let p9 := fun hu => k535 hu a2 a3 a4
    let p10 := of_not_ne (fun hu => k32 p8 p9 hu)
    let p11 := fun hu => k240 p10 hu
    let p12 := fun hu => k282 a3 hu
    let p13 := fun hu => k514 hu
    let p14 := of_not_ne (fun hu => k83 hu p12 p13)
    let p15 := fun hu => k536 hu p1 p7 p11 p14 a4
    let p16 := fun hu => k537 hu p15 p1 a4
    let p17 := fun hu => k201 p6 hu
    let p18 := fun hu => k216 hu p10
    let p19 := of_not_ne (fun hu => k28 hu p17 p18)
    let p20 := fun hu => k101 hu p19
    let p21 := fun hu => k319 hu p14
    let p22 := fun hu => k152 p0 hu
    let p23 := of_not_ne (fun hu => k539 hu p15 p22 a0 p10 a2 a3 p8)
    let p24 := fun hu => k134 p23 hu
    let p25 := of_not_ne (fun hu => k69 p21 hu p24)
    let p26 := fun hu => k108 hu p25
    let p27 := of_not_ne (fun hu => k4 p20 p26 hu)
    let p28 := fun hu => k100 p27 hu
    let p29 := of_not_ne (fun hu => k16 hu p7 p28)
    let p30 := fun hu => k164 p29 hu
    let p31 := fun hu => k317 p25 hu
    let p32 := of_not_ne (fun hu => k72 p30 p31 hu)
    let p33 := fun hu => k178 hu p32
    let p34 := of_not_ne (fun hu => k20 hu p16 p33)
    let p35 := fun hu => k273 hu a3
    let p36 := fun hu => k324 p32 hu
    let p37 := of_not_ne (fun hu => k385 p10 hu p35 p36)
    k167 p34 p37
  have k541 : c 40 = 1 → c 45 ≠ 1 → c 2 ≠ 0 → c 8 ≠ 1 → c 18 = 2 → c 27 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k108 hu a0
    let p1 := of_not_ne (fun hu => k4 a2 p0 hu)
    let p2 := fun hu => k100 p1 hu
    let p3 := of_not_ne (fun hu => k16 hu a3 p2)
    let p4 := fun hu => k161 p3 hu
    let p5 := fun hu => k537 hu a1 p4 a6
    let p6 := fun hu => k164 p3 hu
    let p7 := fun hu => k317 a0 hu
    let p8 := of_not_ne (fun hu => k72 p6 p7 hu)
    let p9 := fun hu => k178 hu p8
    let p10 := of_not_ne (fun hu => k20 hu p5 p9)
    let p11 := fun hu => k324 p8 hu
    let p12 := of_not_ne (fun hu => k385 a4 hu a5 p11)
    k167 p10 p12
  have k542 : c 48 = 1 → c 13 ≠ 2 → c 28 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k136 hu a0
    let p1 := fun hu => k282 a2 hu
    let p2 := fun hu => k465 a0 hu
    let p3 := of_not_ne (fun hu => k83 hu p1 p2)
    let p4 := fun hu => k319 hu p3
    let p5 := fun hu => k329 hu a0
    let p6 := fun hu => k531 hu a3
    let p7 := fun hu => k535 hu a1 a2 a3
    let p8 := of_not_ne (fun hu => k32 p6 p7 hu)
    let p9 := fun hu => k273 hu a2
    let p10 := fun hu => k53 a2 hu
    let p11 := of_not_ne (fun hu => k349 p8 hu p9 p10)
    let p12 := fun hu => k203 hu p11
    let p13 := of_not_ne (fun hu => k25 p12 hu a1)
    let p14 := fun hu => k201 p13 hu
    let p15 := fun hu => k216 hu p8
    let p16 := of_not_ne (fun hu => k28 hu p14 p15)
    let p17 := fun hu => k101 hu p16
    let p18 := fun hu => k159 hu p13
    let p19 := fun hu => k541 hu p5 p17 p18 p8 p9 a3
    let p20 := of_not_ne (fun hu => k69 p4 p19 hu)
    let p21 := fun hu => k134 hu p20
    let p22 := of_not_ne (fun hu => k9 hu p0 p21)
    let p23 := fun hu => k129 p22 hu
    let p24 := fun hu => k109 hu p20
    let p25 := of_not_ne (fun hu => k4 p17 hu p24)
    let p26 := fun hu => k105 p25 hu
    let p27 := fun hu => k243 p8 hu
    k68 p23 p26 p27
  have k543 : c 13 ≠ 2 → c 28 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k279 a1 hu
    let p1 := fun hu => k282 a1 hu
    let p2 := fun hu => k514 hu
    let p3 := of_not_ne (fun hu => k83 hu p1 p2)
    let p4 := fun hu => k331 hu p3
    let p5 := fun hu => k542 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => k81 p4 p5 hu)
    let p7 := fun hu => k308 hu p6
    let p8 := of_not_ne (fun hu => k60 hu p0 p7)
    let p9 := fun hu => k534 hu p8
    let p10 := of_not_ne (fun hu => k540 hu p9 a0 a1 a2)
    let p11 := fun hu => k14 hu p10
    let p12 := of_not_ne (fun hu => k485 p11 hu p9)
    k533 p10 p12 p8
  have k544 : c 18 = 2 → c 8 ≠ 1 → c 48 = 2 → c 28 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k137 hu a2
    let p1 := of_not_ne (fun hu => k543 hu a3 a4)
    let p2 := fun hu => k160 hu p1
    let p3 := of_not_ne (fun hu => k16 hu a1 p2)
    let p4 := fun hu => k98 hu p3
    let p5 := fun hu => k538 hu p0 p4 a1 a0 a3
    let p6 := fun hu => k161 p3 hu
    let p7 := fun hu => k240 a0 hu
    let p8 := fun hu => k282 a3 hu
    let p9 := fun hu => k333 a2 hu
    let p10 := of_not_ne (fun hu => k83 hu p8 p9)
    let p11 := fun hu => k536 hu p6 a1 p7 p10 a4
    let p12 := fun hu => k330 hu a2
    k77 p5 p11 p12
  have k545 : c 8 ≠ 1 → c 48 = 2 → c 28 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k531 hu a3
    let p1 := fun hu => k544 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => k32 p0 hu p1)
    let p3 := fun hu => k282 a2 hu
    let p4 := fun hu => k333 a1 hu
    let p5 := of_not_ne (fun hu => k83 hu p3 p4)
    let p6 := fun hu => k319 hu p5
    let p7 := of_not_ne (fun hu => k543 hu a2 a3)
    let p8 := fun hu => k160 hu p7
    let p9 := of_not_ne (fun hu => k16 hu a0 p8)
    let p10 := fun hu => k164 p9 hu
    let p11 := fun hu => k180 hu p2
    let p12 := fun hu => k345 hu p0 p11 a3
    let p13 := fun hu => k161 p9 hu
    let p14 := fun hu => k227 hu p2
    let p15 := of_not_ne (fun hu => k31 hu p14 a3)
    let p16 := fun hu => k229 p15 hu
    let p17 := fun hu => k330 hu a1
    let p18 := of_not_ne (fun hu => k77 p16 hu p17)
    let p19 := fun hu => k270 hu p18
    let p20 := of_not_ne (fun hu => k46 p13 p19 hu)
    let p21 := fun hu => k175 hu p20
    let p22 := of_not_ne (fun hu => k20 p12 hu p21)
    let p23 := fun hu => k177 p22 hu
    let p24 := of_not_ne (fun hu => k72 p10 p23 hu)
    let p25 := fun hu => k318 hu p24
    let p26 := of_not_ne (fun hu => k69 p6 hu p25)
    let p27 := fun hu => k108 hu p26
    let p28 := of_not_ne (fun hu => k536 p18 p13 a0 hu p5 a3)
    let p29 := fun hu => k59 hu p28
    let p30 := fun hu => k133 hu p26
    let p31 := fun hu => k366 hu p1 p29 p30
    let p32 := fun hu => k26 hu p7
    k386 p2 p27 p31 p32 p8
  have k546 : c 38 = 0 → c 2 ≠ 1 → c 5 ≠ 2 → c 40 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k129 hu a0
    let p1 := of_not_ne (fun hu => k9 p0 hu a2)
    let p2 := fun hu => k133 p1 hu
    let p3 := fun hu => k104 hu a0
    let p4 := of_not_ne (fun hu => k4 p3 a1 hu)
    let p5 := fun hu => k109 p4 hu
    k69 a3 p2 p5
  have k547 : c 48 = 2 → c 28 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k545 hu a0 a1 a2)
    let p1 := fun hu => k99 hu p0
    let p2 := fun hu => k137 hu a0
    let p3 := fun hu => k282 a1 hu
    let p4 := fun hu => k333 a0 hu
    let p5 := of_not_ne (fun hu => k83 hu p3 p4)
    let p6 := fun hu => k319 hu p5
    let p7 := fun hu => k546 hu p1 p2 p6
    let p8 := fun hu => k531 hu a2
    let p9 := of_not_ne (fun hu => k543 hu a1 a2)
    let p10 := fun hu => k26 hu p9
    let p11 := fun hu => k19 p0 hu
    let p12 := fun hu => k386 hu p1 p7 p10 p11
    let p13 := of_not_ne (fun hu => k32 p8 p12 hu)
    let p14 := fun hu => k243 p13 hu
    let p15 := of_not_ne (fun hu => k68 p7 hu p14)
    let p16 := fun hu => k130 hu p15
    let p17 := of_not_ne (fun hu => k9 hu p16 p2)
    let p18 := fun hu => k126 p17 hu
    let p19 := fun hu => k240 p13 hu
    let p20 := of_not_ne (fun hu => k58 p18 hu p19)
    let p21 := fun hu => k302 p20 hu
    let p22 := fun hu => k279 a1 hu
    let p23 := fun hu => k308 hu a0
    let p24 := of_not_ne (fun hu => k60 hu p22 p23)
    let p25 := fun hu => k534 hu p24
    let p26 := of_not_ne (fun hu => k489 hu p25)
    let p27 := fun hu => k533 hu p26 p24
    let p28 := of_not_ne (fun hu => k13 hu p25 p27)
    let p29 := fun hu => k149 p28 hu
    let p30 := fun hu => k537 hu p21 p29 a2
    let p31 := fun hu => k152 p28 hu
    let p32 := of_not_ne (fun hu => k352 p0 p10 hu p31 p27 p22)
    let p33 := fun hu => k175 hu p32
    let p34 := of_not_ne (fun hu => k20 hu p30 p33)
    let p35 := fun hu => k176 p34 hu
    let p36 := fun hu => k165 p0 hu
    let p37 := of_not_ne (fun hu => k72 p35 p36 hu)
    let p38 := fun hu => k167 p34 hu
    let p39 := fun hu => k273 hu a1
    let p40 := of_not_ne (fun hu => k385 p13 p38 p39 hu)
    k324 p37 p40
  have k548 : c 8 = 1 → c 28 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k531 hu a2
    let p1 := fun hu => k282 a1 hu
    let p2 := fun hu => k514 hu
    let p3 := of_not_ne (fun hu => k83 hu p1 p2)
    let p4 := fun hu => k331 hu p3
    let p5 := fun hu => k547 hu a1 a2
    let p6 := of_not_ne (fun hu => k81 p4 hu p5)
    let p7 := fun hu => k329 hu p6
    let p8 := fun hu => k99 hu a0
    let p9 := fun hu => k17 hu a0
    let p10 := fun hu => k273 hu a1
    let p11 := fun hu => k279 a1 hu
    let p12 := of_not_ne (fun hu => k543 hu a1 a2)
    let p13 := fun hu => k208 p12 hu
    let p14 := of_not_ne (fun hu => k60 hu p11 p13)
    let p15 := fun hu => k534 hu p14
    let p16 := of_not_ne (fun hu => k489 hu p15)
    let p17 := fun hu => k533 hu p16 p14
    let p18 := of_not_ne (fun hu => k13 hu p15 p17)
    let p19 := fun hu => k152 p18 hu
    let p20 := fun hu => k53 a1 hu
    let p21 := fun hu => k353 p0 p8 p9 p10 hu p19 p17 p6 p20
    let p22 := of_not_ne (fun hu => k77 hu p7 p21)
    let p23 := fun hu => k229 hu p22
    let p24 := of_not_ne (fun hu => k31 p23 hu a2)
    let p25 := fun hu => k227 p24 hu
    let p26 := of_not_ne (fun hu => k32 p0 p25 hu)
    let p27 := fun hu => k149 p18 hu
    let p28 := fun hu => k537 hu p7 p27 a2
    let p29 := fun hu => k26 hu p12
    let p30 := of_not_ne (fun hu => k352 a0 p29 hu p19 p17 p11)
    let p31 := fun hu => k175 hu p30
    let p32 := of_not_ne (fun hu => k20 hu p28 p31)
    let p33 := fun hu => k167 p32 hu
    let p34 := fun hu => k176 p32 hu
    let p35 := fun hu => k165 a0 hu
    let p36 := of_not_ne (fun hu => k72 p34 p35 hu)
    let p37 := fun hu => k324 p36 hu
    k385 p26 p33 p10 p37
  have k549 : c 43 = 2 → c 28 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k531 hu a2
    let p1 := fun hu => k282 a1 hu
    let p2 := fun hu => k514 hu
    let p3 := of_not_ne (fun hu => k83 hu p1 p2)
    let p4 := fun hu => k325 hu p3
    let p5 := fun hu => k324 a0 hu
    let p6 := of_not_ne (fun hu => k74 p4 hu p5)
    let p7 := fun hu => k183 hu p6
    let p8 := fun hu => k345 hu p0 p7 a2
    let p9 := fun hu => k331 hu p3
    let p10 := fun hu => k547 hu a1 a2
    let p11 := of_not_ne (fun hu => k81 p9 hu p10)
    let p12 := fun hu => k329 hu p11
    let p13 := fun hu => k548 hu a1 a2
    let p14 := fun hu => k166 hu a0
    let p15 := of_not_ne (fun hu => k16 hu p13 p14)
    let p16 := fun hu => k161 p15 hu
    let p17 := fun hu => k537 hu p12 p16 a2
    let p18 := fun hu => k178 hu a0
    k20 p8 p17 p18
  have k550 : c 28 = 1 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k531 hu a1
    let p1 := fun hu => k282 a0 hu
    let p2 := fun hu => k514 hu
    let p3 := of_not_ne (fun hu => k83 hu p1 p2)
    let p4 := fun hu => k331 hu p3
    let p5 := fun hu => k547 hu a0 a1
    let p6 := of_not_ne (fun hu => k81 p4 hu p5)
    let p7 := fun hu => k136 hu p6
    let p8 := fun hu => k319 hu p3
    let p9 := fun hu => k548 hu a0 a1
    let p10 := of_not_ne (fun hu => k543 hu a0 a1)
    let p11 := fun hu => k160 hu p10
    let p12 := of_not_ne (fun hu => k16 hu p9 p11)
    let p13 := fun hu => k164 p12 hu
    let p14 := fun hu => k549 hu a0 a1
    let p15 := of_not_ne (fun hu => k72 p13 hu p14)
    let p16 := fun hu => k317 hu p15
    let p17 := of_not_ne (fun hu => k69 p8 p16 hu)
    let p18 := fun hu => k134 hu p17
    let p19 := of_not_ne (fun hu => k9 hu p7 p18)
    let p20 := fun hu => k129 p19 hu
    let p21 := fun hu => k98 hu p12
    let p22 := fun hu => k109 hu p17
    let p23 := of_not_ne (fun hu => k4 p21 hu p22)
    let p24 := fun hu => k105 p23 hu
    let p25 := of_not_ne (fun hu => k68 p20 p24 hu)
    let p26 := fun hu => k243 hu p25
    let p27 := of_not_ne (fun hu => k32 p0 hu p26)
    let p28 := fun hu => k227 hu p27
    let p29 := of_not_ne (fun hu => k31 hu p28 a1)
    let p30 := fun hu => k229 p29 hu
    let p31 := fun hu => k329 hu p6
    let p32 := fun hu => k126 p19 hu
    let p33 := fun hu => k239 p27 hu
    let p34 := of_not_ne (fun hu => k58 p32 p33 hu)
    let p35 := fun hu => k303 p34 hu
    k77 p30 p31 p35
  have k551 : c 5 = 0 → c 38 ≠ 1 → c 48 ≠ 2 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k531 hu a3
    let p1 := fun hu => k129 a0 hu
    let p2 := of_not_ne (fun hu => k68 p1 a1 hu)
    let p3 := fun hu => k243 hu p2
    let p4 := of_not_ne (fun hu => k32 p0 hu p3)
    let p5 := fun hu => k227 hu p4
    let p6 := of_not_ne (fun hu => k31 hu p5 a3)
    let p7 := fun hu => k229 p6 hu
    let p8 := fun hu => k135 a0 hu
    let p9 := of_not_ne (fun hu => k81 p8 hu a2)
    let p10 := fun hu => k329 hu p9
    let p11 := fun hu => k126 a0 hu
    let p12 := fun hu => k239 p4 hu
    let p13 := of_not_ne (fun hu => k58 p11 p12 hu)
    let p14 := fun hu => k303 p13 hu
    k77 p7 p10 p14
  have k552 : c 18 = 1 → c 33 ≠ 0 → c 43 = 1 → c 8 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k233 a0 hu
    let p1 := fun hu => k236 a0 hu
    let p2 := fun hu => k180 hu a0
    let p3 := fun hu => k33 hu a0
    let p4 := fun hu => k345 hu p3 p2 a4
    let p5 := fun hu => k177 hu a2
    let p6 := of_not_ne (fun hu => k20 p4 p5 hu)
    let p7 := fun hu => k169 p6 hu
    let p8 := of_not_ne (fun hu => k22 hu p2 p7)
    let p9 := fun hu => k182 p8 hu
    let p10 := fun hu => k323 a2 hu
    let p11 := of_not_ne (fun hu => k74 p9 p10 hu)
    let p12 := fun hu => k277 hu p11
    let p13 := of_not_ne (fun hu => k49 hu p1 p12)
    let p14 := fun hu => k272 p13 hu
    let p15 := fun hu => k550 hu a4
    let p16 := of_not_ne (fun hu => k51 p14 p15 hu)
    let p17 := fun hu => k256 hu p16
    let p18 := of_not_ne (fun hu => k38 hu p0 p17)
    let p19 := fun hu => k203 hu p18
    let p20 := fun hu => k280 p16 hu
    let p21 := of_not_ne (fun hu => k60 a1 hu p20)
    let p22 := fun hu => k207 hu p21
    let p23 := of_not_ne (fun hu => k25 p19 p22 hu)
    let p24 := fun hu => k160 hu p23
    let p25 := of_not_ne (fun hu => k16 hu a3 p24)
    let p26 := fun hu => k121 hu p21
    let p27 := of_not_ne (fun hu => k489 p26 hu)
    let p28 := fun hu => k150 p27 hu
    let p29 := fun hu => k175 p6 hu
    let p30 := of_not_ne (fun hu => k46 hu p28 p29)
    k161 p25 p30
  have k553 : c 26 ≠ 1 → c 26 ≠ 0 → c 45 ≠ 0 → c 9 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k504 hu a4 a0 a2
    let p1 := of_not_ne (fun hu => k46 a1 a0 hu)
    let p2 := fun hu => k175 hu p1
    k20 p0 a3 p2
  have k554 : c 33 = 2 → c 13 ≠ 0 → c 21 ≠ 2 → c 28 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k280 hu a0
    let p1 := of_not_ne (fun hu => k51 hu a3 p0)
    let p2 := fun hu => k254 hu p1
    let p3 := fun hu => k208 hu a0
    let p4 := of_not_ne (fun hu => k25 a1 hu p3)
    let p5 := fun hu => k204 p4 hu
    k38 p2 p5 a2
  have k555 : c 2 = 1 → c 5 ≠ 2 → c 48 ≠ 2 → c 43 = 1 → c 8 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k102 a0 hu
    let p1 := fun hu => k531 hu a5
    let p2 := fun hu => k105 a0 hu
    let p3 := fun hu => k551 hu p2 a2 a5
    let p4 := of_not_ne (fun hu => k9 p3 hu a1)
    let p5 := fun hu => k136 p4 hu
    let p6 := of_not_ne (fun hu => k81 hu p5 a2)
    let p7 := fun hu => k306 hu p6
    let p8 := fun hu => k552 hu p7 a3 a4 a5
    let p9 := of_not_ne (fun hu => k32 p1 p8 hu)
    let p10 := fun hu => k216 hu p9
    let p11 := of_not_ne (fun hu => k28 hu p0 p10)
    let p12 := fun hu => k200 hu p11
    let p13 := fun hu => k234 p9 hu
    let p14 := fun hu => k550 hu a5
    let p15 := fun hu => k554 hu p12 p13 p14
    let p16 := of_not_ne (fun hu => k60 p7 hu p15)
    let p17 := fun hu => k207 hu p16
    let p18 := of_not_ne (fun hu => k25 p12 p17 hu)
    let p19 := fun hu => k160 hu p18
    let p20 := of_not_ne (fun hu => k16 hu a4 p19)
    let p21 := fun hu => k121 hu p16
    let p22 := of_not_ne (fun hu => k489 p21 hu)
    let p23 := fun hu => k150 p22 hu
    let p24 := fun hu => k328 hu p6
    let p25 := fun hu => k177 hu a3
    let p26 := of_not_ne (fun hu => k553 p23 hu p24 p25 a5)
    k161 p20 p26
  have k556 : c 18 = 2 → c 13 ≠ 2 → c 15 ≠ 0 → c 38 ≠ 0 → c 5 ≠ 2 → c 48 ≠ 2 → c 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k243 a0 hu
    let p1 := of_not_ne (fun hu => k68 a3 hu p0)
    let p2 := fun hu => k130 hu p1
    let p3 := of_not_ne (fun hu => k9 hu p2 a4)
    let p4 := fun hu => k135 p3 hu
    let p5 := fun hu => k216 hu a0
    let p6 := of_not_ne (fun hu => k28 a2 hu p5)
    let p7 := fun hu => k201 hu p6
    let p8 := of_not_ne (fun hu => k25 hu p7 a1)
    let p9 := fun hu => k203 p8 hu
    let p10 := of_not_ne (fun hu => k525 hu a6 a1 p4 p9)
    let p11 := of_not_ne (fun hu => k81 p4 hu a5)
    k307 p10 p11
  have k557 : c 40 ≠ 0 → c 48 ≠ 2 → c 43 = 1 → c 8 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k531 hu a4
    let p1 := fun hu => k317 hu a2
    let p2 := of_not_ne (fun hu => k69 a0 p1 hu)
    let p3 := fun hu => k134 hu p2
    let p4 := fun hu => k555 hu p3 a1 a2 a3 a4
    let p5 := fun hu => k109 hu p2
    let p6 := of_not_ne (fun hu => k4 hu p4 p5)
    let p7 := fun hu => k98 p6 hu
    let p8 := of_not_ne (fun hu => k16 p7 a3 hu)
    let p9 := fun hu => k160 p8 hu
    let p10 := fun hu => k101 p6 hu
    let p11 := fun hu => k104 p6 hu
    let p12 := fun hu => k550 hu a4
    let p13 := fun hu => k556 hu p9 p10 p11 p3 a1 p12
    let p14 := of_not_ne (fun hu => k32 p0 hu p13)
    let p15 := of_not_ne (fun hu => k552 p14 hu a2 a3 a4)
    let p16 := fun hu => k306 p15 hu
    let p17 := fun hu => k242 p14 hu
    let p18 := fun hu => k551 hu p17 a1 a4
    let p19 := of_not_ne (fun hu => k9 p18 hu p3)
    let p20 := fun hu => k136 p19 hu
    k81 p16 p20 a1
  have k558 : c 15 ≠ 0 → c 13 ≠ 2 → c 15 ≠ 2 → c 2 ≠ 0 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k28 a0 hu a2)
    let p1 := fun hu => k102 hu p0
    let p2 := of_not_ne (fun hu => k4 a3 p1 hu)
    let p3 := fun hu => k368 hu a1 a0 p1
    let p4 := of_not_ne (fun hu => k16 p3 a4 hu)
    k100 p2 p4
  have k559 : c 13 ≠ 2 → c 21 ≠ 2 → c 15 ≠ 2 → c 33 ≠ 0 → c 2 ≠ 0 → c 8 ≠ 1 → c 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k558 hu a0 a2 a4 a5)
    let p1 := fun hu => k200 hu p0
    let p2 := of_not_ne (fun hu => k25 p1 hu a0)
    let p3 := fun hu => k554 hu p1 a1 a6
    let p4 := of_not_ne (fun hu => k60 a3 hu p3)
    k207 p2 p4
  have k560 : c 48 ≠ 2 → c 43 = 1 → c 8 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k557 hu a0 a1 a2 a3)
    let p1 := fun hu => k319 p0 hu
    let p2 := fun hu => k514 hu
    let p3 := of_not_ne (fun hu => k83 p1 hu p2)
    let p4 := fun hu => k332 hu p3
    let p5 := of_not_ne (fun hu => k81 hu p4 a0)
    let p6 := fun hu => k306 hu p5
    let p7 := fun hu => k531 hu a3
    let p8 := fun hu => k552 hu p6 a1 a2 a3
    let p9 := of_not_ne (fun hu => k32 p7 p8 hu)
    let p10 := fun hu => k234 p9 hu
    let p11 := fun hu => k216 hu p9
    let p12 := fun hu => k107 hu p0
    let p13 := fun hu => k550 hu a3
    let p14 := of_not_ne (fun hu => k559 hu p10 p11 p6 p12 a2 p13)
    let p15 := fun hu => k208 p14 hu
    let p16 := of_not_ne (fun hu => k60 p6 hu p15)
    let p17 := fun hu => k121 hu p16
    let p18 := of_not_ne (fun hu => k489 p17 hu)
    let p19 := fun hu => k160 hu p14
    let p20 := of_not_ne (fun hu => k16 hu a2 p19)
    let p21 := fun hu => k161 p20 hu
    let p22 := fun hu => k328 hu p5
    let p23 := fun hu => k177 hu a1
    let p24 := of_not_ne (fun hu => k553 hu p21 p22 p23 a3)
    k150 p18 p24
  have k561 : c 45 ≠ 0 → c 26 ≠ 0 → c 45 ≠ 2 → c 9 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k77 a0 hu a2)
    let p1 := fun hu => k270 hu p0
    k553 p1 a1 a0 a3 a4
  have k562 : c 8 = 0 → c 18 = 2 → c 45 ≠ 2 → c 5 ≠ 2 → c 40 ≠ 1 → c 9 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k98 hu a0
    let p1 := fun hu => k161 a0 hu
    let p2 := of_not_ne (fun hu => k561 hu p1 a2 a5 a6)
    let p3 := fun hu => k301 hu p2
    let p4 := fun hu => k240 a1 hu
    let p5 := of_not_ne (fun hu => k58 p3 hu p4)
    let p6 := fun hu => k127 hu p5
    let p7 := of_not_ne (fun hu => k9 hu p6 a3)
    let p8 := fun hu => k129 p7 hu
    let p9 := fun hu => k243 a1 hu
    let p10 := of_not_ne (fun hu => k68 p8 hu p9)
    let p11 := fun hu => k105 hu p10
    let p12 := fun hu => k132 p7 hu
    let p13 := of_not_ne (fun hu => k69 p12 a4 hu)
    let p14 := fun hu => k109 hu p13
    k4 p0 p11 p14
  have k563 : c 45 = 0 → c 13 ≠ 2 → c 2 ≠ 2 → c 38 ≠ 2 → c 32 ≠ 2 → c 15 ≠ 2 → c 48 = 2 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k82 hu a6
    let p1 := fun hu => k78 a0 hu
    let p2 := fun hu => k530 hu p0 a1 a7 p1
    let p3 := fun hu => k308 hu a6
    let p4 := of_not_ne (fun hu => k60 hu p2 p3)
    let p5 := fun hu => k206 hu p4
    let p6 := of_not_ne (fun hu => k25 p5 hu a1)
    let p7 := fun hu => k201 p6 hu
    let p8 := of_not_ne (fun hu => k28 hu p7 a5)
    let p9 := fun hu => k101 hu p8
    let p10 := fun hu => k301 hu a0
    let p11 := of_not_ne (fun hu => k58 p10 hu a4)
    let p12 := fun hu => k127 hu p11
    let p13 := fun hu => k137 hu a6
    let p14 := of_not_ne (fun hu => k9 hu p12 p13)
    let p15 := fun hu => k129 p14 hu
    let p16 := of_not_ne (fun hu => k68 p15 hu a3)
    let p17 := fun hu => k105 hu p16
    k4 p9 p17 a2
  have k564 : c 18 = 2 → c 43 = 1 → c 8 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k560 hu a1 a2 a3)
    let p1 := fun hu => k330 hu p0
    let p2 := fun hu => k137 hu p0
    let p3 := fun hu => k317 hu a1
    let p4 := fun hu => k177 hu a1
    let p5 := fun hu => k562 hu a0 p1 p2 p3 p4 a3
    let p6 := of_not_ne (fun hu => k16 p5 a2 hu)
    let p7 := fun hu => k160 p6 hu
    let p8 := fun hu => k100 hu p6
    let p9 := fun hu => k243 a0 hu
    let p10 := fun hu => k240 a0 hu
    let p11 := fun hu => k216 hu a0
    let p12 := fun hu => k563 hu p7 p8 p9 p10 p11 p0 a2
    let p13 := of_not_ne (fun hu => k77 p12 hu p1)
    let p14 := fun hu => k270 hu p13
    let p15 := of_not_ne (fun hu => k553 p14 hu p12 p4 a3)
    let p16 := fun hu => k149 hu p15
    let p17 := fun hu => k234 a0 hu
    let p18 := fun hu => k302 hu p13
    let p19 := of_not_ne (fun hu => k58 hu p18 p10)
    let p20 := fun hu => k126 hu p19
    let p21 := of_not_ne (fun hu => k9 p20 hu p2)
    let p22 := fun hu => k130 p21 hu
    let p23 := of_not_ne (fun hu => k68 hu p22 p9)
    let p24 := fun hu => k104 hu p23
    let p25 := fun hu => k550 hu a3
    let p26 := of_not_ne (fun hu => k559 p7 p17 p11 hu p24 a2 p25)
    let p27 := fun hu => k534 hu p26
    let p28 := of_not_ne (fun hu => k13 p16 p27 hu)
    let p29 := of_not_ne (fun hu => k485 p16 hu p27)
    k533 p28 p29 p26
  have k565 : c 43 = 1 → c 8 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k531 hu a2
    let p1 := fun hu => k564 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => k32 p0 hu p1)
    let p3 := fun hu => k227 hu p2
    let p4 := of_not_ne (fun hu => k31 hu p3 a2)
    let p5 := fun hu => k229 p4 hu
    let p6 := of_not_ne (fun hu => k560 hu a0 a1 a2)
    let p7 := fun hu => k330 hu p6
    let p8 := fun hu => k177 hu a0
    let p9 := of_not_ne (fun hu => k561 p5 hu p7 p8 a2)
    let p10 := fun hu => k149 hu p9
    let p11 := of_not_ne (fun hu => k552 p2 hu a0 a1 a2)
    let p12 := fun hu => k534 hu p11
    let p13 := of_not_ne (fun hu => k485 p10 hu p12)
    let p14 := fun hu => k533 hu p13 p11
    k13 p10 p12 p14
  have k566 : c 33 = 0 → c 7 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k534 hu a0
    let p1 := of_not_ne (fun hu => k13 a1 p0 hu)
    let p2 := of_not_ne (fun hu => k485 a1 hu p0)
    k533 p1 p2 a0
  have k567 : c 18 = 1 → c 21 ≠ 0 → c 44 ≠ 0 → c 28 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k233 a0 hu
    let p1 := of_not_ne (fun hu => k38 a1 p0 hu)
    let p2 := fun hu => k256 p1 hu
    let p3 := of_not_ne (fun hu => k51 hu a3 p2)
    let p4 := fun hu => k281 p3 hu
    let p5 := fun hu => k33 hu a0
    let p6 := fun hu => k513 p5 hu
    let p7 := of_not_ne (fun hu => k83 p4 hu p6)
    let p8 := fun hu => k326 hu p7
    let p9 := fun hu => k272 hu p3
    let p10 := fun hu => k236 a0 hu
    let p11 := of_not_ne (fun hu => k49 p9 p10 hu)
    let p12 := fun hu => k277 p11 hu
    k74 a2 p8 p12
  have k568 : c 26 = 0 → c 48 = 2 → c 13 ≠ 2 → c 44 ≠ 0 → c 8 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k269 a0 hu
    let p1 := fun hu => k330 hu a1
    let p2 := of_not_ne (fun hu => k77 p0 hu p1)
    let p3 := fun hu => k302 hu p2
    let p4 := fun hu => k531 hu a5
    let p5 := fun hu => k149 hu a0
    let p6 := fun hu => k566 hu p5
    let p7 := fun hu => k308 hu a1
    let p8 := of_not_ne (fun hu => k60 p6 hu p7)
    let p9 := fun hu => k207 hu p8
    let p10 := of_not_ne (fun hu => k25 hu p9 a2)
    let p11 := fun hu => k203 p10 hu
    let p12 := fun hu => k550 hu a5
    let p13 := fun hu => k567 hu p11 a3 p12
    let p14 := of_not_ne (fun hu => k32 p4 p13 hu)
    let p15 := fun hu => k240 p14 hu
    let p16 := of_not_ne (fun hu => k58 hu p3 p15)
    let p17 := fun hu => k126 hu p16
    let p18 := fun hu => k137 hu a1
    let p19 := of_not_ne (fun hu => k9 p17 hu p18)
    let p20 := fun hu => k200 p10 hu
    let p21 := fun hu => k216 hu p14
    let p22 := of_not_ne (fun hu => k558 p20 a2 p21 hu a4)
    let p23 := fun hu => k104 p22 hu
    let p24 := fun hu => k243 p14 hu
    let p25 := of_not_ne (fun hu => k68 p23 hu p24)
    k130 p19 p25
  have k569 : c 45 = 0 → c 48 = 2 → c 13 ≠ 2 → c 2 ≠ 2 → c 8 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k531 hu a5
    let p1 := fun hu => k229 hu a0
    let p2 := of_not_ne (fun hu => k31 p1 hu a5)
    let p3 := fun hu => k227 p2 hu
    let p4 := of_not_ne (fun hu => k32 p0 p3 hu)
    let p5 := fun hu => k243 p4 hu
    let p6 := fun hu => k240 p4 hu
    let p7 := fun hu => k216 hu p4
    k563 a0 a2 a3 p5 p6 p7 a1 a4
  have k570 : c 48 = 2 → c 26 ≠ 2 → c 13 ≠ 2 → c 2 ≠ 2 → c 44 ≠ 0 → c 8 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k568 hu a0 a2 a4 a5 a6
    let p1 := of_not_ne (fun hu => k46 p0 hu a1)
    let p2 := fun hu => k569 hu a0 a2 a3 a5 a6
    let p3 := fun hu => k330 hu a0
    let p4 := of_not_ne (fun hu => k77 p2 hu p3)
    k270 p1 p4
  have k571 : c 13 ≠ 0 → c 18 = 2 → c 33 ≠ 1 → c 48 ≠ 2 → c 13 ≠ 2 → c 2 ≠ 2 → c 40 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k25 a0 hu a4)
    let p1 := fun hu => k201 p0 hu
    let p2 := fun hu => k216 hu a1
    let p3 := of_not_ne (fun hu => k28 hu p1 p2)
    let p4 := fun hu => k101 hu p3
    let p5 := of_not_ne (fun hu => k4 p4 hu a5)
    let p6 := fun hu => k105 p5 hu
    let p7 := fun hu => k551 hu p6 a3 a7
    let p8 := fun hu => k234 a1 hu
    let p9 := fun hu => k550 hu a7
    let p10 := fun hu => k554 hu a0 p8 p9
    let p11 := of_not_ne (fun hu => k60 hu a2 p10)
    let p12 := fun hu => k306 p11 hu
    let p13 := of_not_ne (fun hu => k81 p12 hu a3)
    let p14 := fun hu => k136 hu p13
    let p15 := of_not_ne (fun hu => k9 p7 p14 hu)
    let p16 := fun hu => k108 p5 hu
    let p17 := of_not_ne (fun hu => k69 a6 p16 hu)
    k134 p15 p17
  have k572 : c 18 = 2 → c 33 ≠ 1 → c 48 ≠ 2 → c 13 ≠ 2 → c 2 ≠ 2 → c 40 ≠ 0 → c 8 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k550 hu a7
    let p1 := of_not_ne (fun hu => k571 hu a0 a1 a2 a3 a4 a5 a7)
    let p2 := fun hu => k203 p1 hu
    let p3 := fun hu => k523 hu a1 a3 p2
    let p4 := of_not_ne (fun hu => k51 hu p0 p3)
    let p5 := fun hu => k281 p4 hu
    let p6 := fun hu => k34 hu a0
    let p7 := fun hu => k513 p6 hu
    let p8 := of_not_ne (fun hu => k83 p5 hu p7)
    let p9 := fun hu => k320 hu p8
    let p10 := fun hu => k200 p1 hu
    let p11 := fun hu => k216 hu a0
    let p12 := of_not_ne (fun hu => k558 p10 a3 p11 hu a6)
    let p13 := fun hu => k104 p12 hu
    let p14 := of_not_ne (fun hu => k556 a0 a3 p10 p13 hu a2 p0)
    let p15 := fun hu => k134 p14 hu
    k69 a5 p9 p15
  have k573 : c 33 ≠ 1 → c 48 ≠ 2 → c 13 ≠ 2 → c 2 ≠ 2 → c 44 ≠ 0 → c 40 ≠ 0 → c 8 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k531 hu a7
    let p1 := fun hu => k572 hu a0 a1 a2 a3 a5 a6 a7
    let p2 := of_not_ne (fun hu => k32 p0 hu p1)
    let p3 := fun hu => k242 p2 hu
    let p4 := fun hu => k551 hu p3 a1 a7
    let p5 := fun hu => k550 hu a7
    let p6 := of_not_ne (fun hu => k567 p2 hu a4 p5)
    let p7 := fun hu => k203 hu p6
    let p8 := fun hu => k39 p6 hu
    let p9 := fun hu => k554 hu p7 p8 p5
    let p10 := of_not_ne (fun hu => k60 hu a0 p9)
    let p11 := fun hu => k306 p10 hu
    let p12 := of_not_ne (fun hu => k81 p11 hu a1)
    let p13 := fun hu => k136 hu p12
    let p14 := of_not_ne (fun hu => k9 p4 p13 hu)
    let p15 := fun hu => k131 p14 hu
    let p16 := of_not_ne (fun hu => k68 hu p3 p15)
    let p17 := fun hu => k104 hu p16
    let p18 := fun hu => k134 p14 hu
    let p19 := of_not_ne (fun hu => k69 a5 hu p18)
    let p20 := fun hu => k108 hu p19
    k4 p17 p20 a3
  have k574 : c 8 ≠ 1 → c 43 ≠ 2 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k531 hu a2
    let p1 := fun hu => k565 hu a0 a2
    let p2 := of_not_ne (fun hu => k72 hu p1 a1)
    let p3 := fun hu => k164 hu p2
    let p4 := of_not_ne (fun hu => k16 p3 a0 hu)
    let p5 := fun hu => k163 p4 hu
    let p6 := fun hu => k160 p4 hu
    let p7 := fun hu => k100 hu p4
    let p8 := fun hu => k322 p2 hu
    let p9 := fun hu => k570 hu p5 p6 p7 p8 a0 a2
    let p10 := fun hu => k316 hu p2
    let p11 := of_not_ne (fun hu => k573 hu p9 p6 p7 p8 p10 a0 a2)
    let p12 := fun hu => k207 hu p11
    let p13 := of_not_ne (fun hu => k25 hu p12 p6)
    let p14 := fun hu => k203 p13 hu
    let p15 := fun hu => k550 hu a2
    let p16 := fun hu => k567 hu p14 p8 p15
    let p17 := of_not_ne (fun hu => k32 p0 p16 hu)
    let p18 := fun hu => k200 p13 hu
    let p19 := fun hu => k216 hu p17
    let p20 := of_not_ne (fun hu => k558 p18 p6 p19 hu a0)
    let p21 := fun hu => k104 p20 hu
    let p22 := fun hu => k307 p11 hu
    let p23 := of_not_ne (fun hu => k81 hu p22 p9)
    let p24 := fun hu => k331 p23 hu
    let p25 := fun hu => k514 hu
    let p26 := of_not_ne (fun hu => k83 p24 hu p25)
    let p27 := fun hu => k320 hu p26
    let p28 := of_not_ne (fun hu => k69 p10 p27 hu)
    let p29 := fun hu => k134 hu p28
    k556 p17 p6 p18 p21 p29 p9 p15
  have k575 : c 48 ≠ 0 → c 21 ≠ 0 → c 13 ≠ 2 → c 48 ≠ 2 → c 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k81 a0 hu a3)
    let p1 := fun hu => k307 hu p0
    k525 p1 a4 a2 a0 a1
  have k576 : c 13 ≠ 2 → c 48 ≠ 2 → c 43 ≠ 2 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k531 hu a3
    let p1 := of_not_ne (fun hu => k574 hu a2 a3)
    let p2 := fun hu => k159 p1 hu
    let p3 := of_not_ne (fun hu => k25 hu p2 a0)
    let p4 := fun hu => k203 p3 hu
    let p5 := fun hu => k165 p1 hu
    let p6 := of_not_ne (fun hu => k72 hu p5 a2)
    let p7 := fun hu => k322 p6 hu
    let p8 := fun hu => k550 hu a3
    let p9 := fun hu => k567 hu p4 p7 p8
    let p10 := of_not_ne (fun hu => k32 p0 p9 hu)
    let p11 := fun hu => k200 p3 hu
    let p12 := fun hu => k99 hu p1
    let p13 := fun hu => k316 hu p6
    let p14 := of_not_ne (fun hu => k575 hu p4 a0 a1 p8)
    let p15 := fun hu => k331 p14 hu
    let p16 := fun hu => k514 hu
    let p17 := of_not_ne (fun hu => k83 p15 hu p16)
    let p18 := fun hu => k320 hu p17
    let p19 := of_not_ne (fun hu => k69 p13 p18 hu)
    let p20 := fun hu => k134 hu p19
    let p21 := fun hu => k546 hu p12 p20 p13
    k556 p10 a0 p11 p21 p20 a1 p8
  have k577 : c 48 = 0 → c 13 ≠ 0 → c 40 ≠ 0 → c 2 ≠ 1 → c 8 ≠ 2 → c 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k331 a0 hu
    let p1 := fun hu => k507 a1 hu
    let p2 := of_not_ne (fun hu => k83 p0 hu p1)
    let p3 := fun hu => k320 hu p2
    let p4 := of_not_ne (fun hu => k69 a2 p3 hu)
    let p5 := fun hu => k134 hu p4
    let p6 := fun hu => k546 hu a3 p5 a2
    let p7 := fun hu => k386 hu a3 p6 a1 a4
    let p8 := of_not_ne (fun hu => k32 a5 p7 hu)
    let p9 := fun hu => k135 hu a0
    let p10 := of_not_ne (fun hu => k9 p9 hu p5)
    let p11 := fun hu => k130 p10 hu
    let p12 := of_not_ne (fun hu => k68 p6 p11 hu)
    k243 p8 p12
  have k578 : c 48 ≠ 2 → c 43 ≠ 2 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k574 hu a1 a2)
    let p1 := fun hu => k165 p0 hu
    let p2 := of_not_ne (fun hu => k72 hu p1 a1)
    let p3 := fun hu => k176 hu p2
    let p4 := of_not_ne (fun hu => k576 hu a0 a1 a2)
    let p5 := fun hu => k26 hu p4
    let p6 := fun hu => k316 hu p2
    let p7 := fun hu => k99 hu p0
    let p8 := fun hu => k19 p0 hu
    let p9 := fun hu => k531 hu a2
    let p10 := fun hu => k577 hu p5 p6 p7 p8 p9
    let p11 := of_not_ne (fun hu => k81 p10 hu a0)
    let p12 := fun hu => k329 hu p11
    let p13 := fun hu => k307 hu p11
    let p14 := fun hu => k208 p4 hu
    let p15 := of_not_ne (fun hu => k60 hu p13 p14)
    let p16 := of_not_ne (fun hu => k566 p15 hu)
    let p17 := fun hu => k149 p16 hu
    let p18 := fun hu => k537 hu p12 p17 a2
    let p19 := of_not_ne (fun hu => k20 p3 p18 hu)
    let p20 := fun hu => k152 p16 hu
    let p21 := fun hu => k14 p16 hu
    let p22 := of_not_ne (fun hu => k352 p0 p5 hu p20 p21 p13)
    k175 p19 p22
  have k579 : c 45 ≠ 1 → c 43 ≠ 2 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k574 hu a1 a2)
    let p1 := fun hu => k165 p0 hu
    let p2 := of_not_ne (fun hu => k72 hu p1 a1)
    let p3 := fun hu => k176 hu p2
    let p4 := of_not_ne (fun hu => k578 hu a1 a2)
    let p5 := fun hu => k330 hu p4
    let p6 := of_not_ne (fun hu => k77 hu a0 p5)
    let p7 := fun hu => k269 hu p6
    let p8 := fun hu => k537 hu a0 p7 a2
    let p9 := of_not_ne (fun hu => k20 p3 p8 hu)
    let p10 := fun hu => k162 p0 hu
    let p11 := of_not_ne (fun hu => k46 p7 p10 hu)
    k175 p9 p11
  have k580 : c 18 = 2 → c 32 ≠ 1 → c 38 ≠ 0 → c 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k240 a0 hu
    let p1 := of_not_ne (fun hu => k58 hu a1 p0)
    let p2 := fun hu => k126 hu p1
    let p3 := fun hu => k243 a0 hu
    let p4 := of_not_ne (fun hu => k68 a2 hu p3)
    let p5 := fun hu => k130 hu p4
    k9 p2 p5 a3
  have k581 : c 43 ≠ 2 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k531 hu a1
    let p1 := of_not_ne (fun hu => k579 hu a0 a1)
    let p2 := fun hu => k302 hu p1
    let p3 := of_not_ne (fun hu => k574 hu a0 a1)
    let p4 := fun hu => k99 hu p3
    let p5 := of_not_ne (fun hu => k578 hu a0 a1)
    let p6 := fun hu => k137 hu p5
    let p7 := fun hu => k165 p3 hu
    let p8 := of_not_ne (fun hu => k72 hu p7 a0)
    let p9 := fun hu => k316 hu p8
    let p10 := fun hu => k546 hu p4 p6 p9
    let p11 := fun hu => k580 hu p2 p10 p6
    let p12 := of_not_ne (fun hu => k32 p0 hu p11)
    let p13 := fun hu => k19 p3 hu
    let p14 := of_not_ne (fun hu => k386 p12 p4 p10 hu p13)
    let p15 := fun hu => k322 p8 hu
    let p16 := fun hu => k550 hu a1
    let p17 := of_not_ne (fun hu => k567 p12 hu p15 p16)
    k203 p14 p17
  have k582 : c 40 ≠ 0 → c 45 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k531 hu a2
    let p1 := fun hu => k302 hu a1
    let p2 := of_not_ne (fun hu => k581 hu a2)
    let p3 := fun hu => k318 hu p2
    let p4 := of_not_ne (fun hu => k69 a0 hu p3)
    let p5 := fun hu => k108 hu p4
    let p6 := fun hu => k320 p4 hu
    let p7 := fun hu => k514 hu
    let p8 := of_not_ne (fun hu => k83 hu p6 p7)
    let p9 := fun hu => k331 hu p8
    let p10 := fun hu => k329 a1 hu
    let p11 := of_not_ne (fun hu => k81 p9 p10 hu)
    let p12 := fun hu => k137 hu p11
    let p13 := fun hu => k546 hu p5 p12 a0
    let p14 := fun hu => k580 hu p1 p13 p12
    let p15 := of_not_ne (fun hu => k32 p0 hu p14)
    let p16 := fun hu => k166 hu p2
    let p17 := of_not_ne (fun hu => k386 p15 p5 p13 hu p16)
    let p18 := fun hu => k325 hu p8
    let p19 := fun hu => k550 hu a2
    let p20 := of_not_ne (fun hu => k567 p15 hu p18 p19)
    k203 p17 p20
  have k583 : c 13 = 1 → c 33 ≠ 0 → c 26 ≠ 1 → c 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k207 a0 hu
    let p1 := of_not_ne (fun hu => k60 a1 p0 hu)
    let p2 := of_not_ne (fun hu => k494 hu p1)
    let p3 := fun hu => k159 hu a0
    let p4 := of_not_ne (fun hu => k16 hu p3 a3)
    let p5 := fun hu => k161 p4 hu
    let p6 := of_not_ne (fun hu => k46 p5 a2 hu)
    k151 p2 p6
  have k584 : c 45 = 1 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k582 hu a0 a1)
    let p1 := fun hu => k107 hu p0
    let p2 := fun hu => k550 hu a1
    let p3 := fun hu => k319 p0 hu
    let p4 := fun hu => k514 hu
    let p5 := of_not_ne (fun hu => k83 p3 hu p4)
    let p6 := fun hu => k326 hu p5
    let p7 := of_not_ne (fun hu => k581 hu a1)
    let p8 := fun hu => k324 p7 hu
    let p9 := of_not_ne (fun hu => k74 hu p6 p8)
    let p10 := fun hu => k275 hu p9
    let p11 := fun hu => k531 hu a1
    let p12 := fun hu => k182 hu p9
    let p13 := fun hu => k270 hu a0
    let p14 := fun hu => k78 hu a0
    let p15 := fun hu => k504 hu a1 p13 p14
    let p16 := fun hu => k178 hu p7
    let p17 := of_not_ne (fun hu => k20 p15 hu p16)
    let p18 := fun hu => k168 p17 hu
    let p19 := of_not_ne (fun hu => k22 p12 p18 hu)
    let p20 := fun hu => k181 p19 hu
    let p21 := of_not_ne (fun hu => k32 p11 hu p20)
    let p22 := fun hu => k236 p21 hu
    let p23 := of_not_ne (fun hu => k49 p10 p22 hu)
    let p24 := fun hu => k274 p23 hu
    let p25 := of_not_ne (fun hu => k51 hu p2 p24)
    let p26 := fun hu => k278 p25 hu
    let p27 := fun hu => k166 hu p7
    let p28 := fun hu => k583 hu p26 p13 p27
    let p29 := fun hu => k254 hu p25
    let p30 := fun hu => k233 p21 hu
    let p31 := of_not_ne (fun hu => k38 p29 p30 hu)
    let p32 := fun hu => k205 hu p31
    let p33 := of_not_ne (fun hu => k25 hu p28 p32)
    let p34 := fun hu => k158 hu p33
    let p35 := of_not_ne (fun hu => k16 p34 hu p27)
    let p36 := fun hu => k99 hu p35
    let p37 := fun hu => k200 p33 hu
    let p38 := fun hu => k215 hu p21
    let p39 := of_not_ne (fun hu => k28 p37 p38 hu)
    let p40 := fun hu => k103 hu p39
    k4 p1 p36 p40
  have k585 : c 49 = 1 → c 13 = 0 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k320 hu a0
    let p1 := of_not_ne (fun hu => k581 hu a2)
    let p2 := fun hu => k318 hu p1
    let p3 := of_not_ne (fun hu => k69 hu p0 p2)
    let p4 := fun hu => k132 hu p3
    let p5 := fun hu => k158 hu a1
    let p6 := fun hu => k166 hu p1
    let p7 := of_not_ne (fun hu => k16 p5 hu p6)
    let p8 := fun hu => k73 hu p1
    let p9 := fun hu => k326 hu a0
    let p10 := fun hu => k324 p1 hu
    let p11 := of_not_ne (fun hu => k74 hu p9 p10)
    let p12 := fun hu => k182 hu p11
    let p13 := fun hu => k531 hu a2
    let p14 := fun hu => k200 a1 hu
    let p15 := fun hu => k107 hu p3
    let p16 := fun hu => k99 hu p7
    let p17 := of_not_ne (fun hu => k4 p15 p16 hu)
    let p18 := fun hu => k103 p17 hu
    let p19 := of_not_ne (fun hu => k28 p14 hu p18)
    let p20 := fun hu => k215 p19 hu
    let p21 := of_not_ne (fun hu => k32 p13 p20 hu)
    let p22 := fun hu => k181 hu p21
    let p23 := of_not_ne (fun hu => k22 p12 hu p22)
    let p24 := fun hu => k168 hu p23
    let p25 := of_not_ne (fun hu => k520 p7 hu p8 p24 a2)
    let p26 := fun hu => k301 hu p25
    let p27 := fun hu => k240 p21 hu
    let p28 := of_not_ne (fun hu => k58 p26 hu p27)
    let p29 := fun hu => k127 hu p28
    let p30 := fun hu => k328 p25 hu
    let p31 := fun hu => k203 a1 hu
    let p32 := fun hu => k26 a1 hu
    let p33 := fun hu => k282 hu a0
    let p34 := of_not_ne (fun hu => k575 p30 p31 p32 hu p33)
    let p35 := fun hu => k137 hu p34
    k9 p4 p29 p35
  have k586 : c 13 = 0 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k531 hu a1
    let p1 := fun hu => k585 hu a0 a1
    let p2 := fun hu => k514 hu
    let p3 := of_not_ne (fun hu => k83 hu p1 p2)
    let p4 := fun hu => k325 hu p3
    let p5 := of_not_ne (fun hu => k581 hu a1)
    let p6 := fun hu => k324 p5 hu
    let p7 := of_not_ne (fun hu => k74 p4 hu p6)
    let p8 := fun hu => k183 hu p7
    let p9 := fun hu => k345 hu p0 p8 a1
    let p10 := fun hu => k584 hu a1
    let p11 := fun hu => k550 hu a1
    let p12 := fun hu => k26 a0 hu
    let p13 := fun hu => k331 hu p3
    let p14 := fun hu => k203 a0 hu
    let p15 := of_not_ne (fun hu => k525 hu p11 p12 p13 p14)
    let p16 := of_not_ne (fun hu => k526 p15 hu p13 p10)
    let p17 := fun hu => k47 hu p16
    let p18 := fun hu => k537 hu p10 p17 a1
    let p19 := fun hu => k178 hu p5
    k20 p9 p18 p19
  have k587 : c 44 = 1 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k531 hu a1
    let p1 := fun hu => k183 hu a0
    let p2 := fun hu => k345 hu p0 p1 a1
    let p3 := of_not_ne (fun hu => k581 hu a1)
    let p4 := fun hu => k178 hu p3
    let p5 := of_not_ne (fun hu => k20 p2 hu p4)
    let p6 := fun hu => k584 hu a1
    let p7 := of_not_ne (fun hu => k537 p5 p6 hu a1)
    let p8 := fun hu => k149 hu p7
    let p9 := fun hu => k566 hu p8
    let p10 := fun hu => k47 p7 hu
    let p11 := fun hu => k326 a0 hu
    let p12 := fun hu => k514 hu
    let p13 := of_not_ne (fun hu => k83 hu p11 p12)
    let p14 := fun hu => k331 hu p13
    let p15 := fun hu => k526 hu p10 p14 p6
    let p16 := fun hu => k281 hu p13
    let p17 := fun hu => k550 hu a1
    let p18 := of_not_ne (fun hu => k51 p16 p17 hu)
    let p19 := fun hu => k280 p18 hu
    k60 p9 p15 p19
  have k588 : c 9 = 1 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k531 hu a1
    let p1 := fun hu => k587 hu a1
    let p2 := of_not_ne (fun hu => k581 hu a1)
    let p3 := fun hu => k324 p2 hu
    let p4 := of_not_ne (fun hu => k74 hu p1 p3)
    let p5 := fun hu => k182 hu p4
    let p6 := fun hu => k168 a0 hu
    let p7 := of_not_ne (fun hu => k22 p5 p6 hu)
    let p8 := fun hu => k181 p7 hu
    let p9 := of_not_ne (fun hu => k32 p0 hu p8)
    let p10 := fun hu => k233 p9 hu
    let p11 := fun hu => k586 hu a1
    let p12 := fun hu => k584 hu a1
    let p13 := of_not_ne (fun hu => k537 a0 p12 hu a1)
    let p14 := fun hu => k149 hu p13
    let p15 := fun hu => k566 hu p14
    let p16 := fun hu => k174 a0 hu
    let p17 := fun hu => k166 hu p2
    let p18 := fun hu => k583 hu p15 p16 p17
    let p19 := of_not_ne (fun hu => k25 p11 p18 hu)
    let p20 := fun hu => k205 p19 hu
    let p21 := of_not_ne (fun hu => k38 hu p10 p20)
    let p22 := fun hu => k254 p21 hu
    let p23 := fun hu => k550 hu a1
    let p24 := fun hu => k275 hu p4
    let p25 := fun hu => k236 p9 hu
    let p26 := of_not_ne (fun hu => k49 p24 p25 hu)
    let p27 := fun hu => k274 p26 hu
    k51 p22 p23 p27
  have k589 : c 45 = 0 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k587 hu a1
    let p1 := of_not_ne (fun hu => k581 hu a1)
    let p2 := fun hu => k324 p1 hu
    let p3 := of_not_ne (fun hu => k74 hu p0 p2)
    let p4 := fun hu => k325 p3 hu
    let p5 := fun hu => k514 hu
    let p6 := of_not_ne (fun hu => k83 p4 hu p5)
    let p7 := fun hu => k320 hu p6
    let p8 := fun hu => k318 hu p1
    let p9 := of_not_ne (fun hu => k69 hu p7 p8)
    let p10 := fun hu => k132 hu p9
    let p11 := fun hu => k301 hu a0
    let p12 := fun hu => k531 hu a1
    let p13 := fun hu => k229 hu a0
    let p14 := of_not_ne (fun hu => k31 p13 hu a1)
    let p15 := fun hu => k227 p14 hu
    let p16 := of_not_ne (fun hu => k32 p12 p15 hu)
    let p17 := fun hu => k240 p16 hu
    let p18 := of_not_ne (fun hu => k58 p11 hu p17)
    let p19 := fun hu => k127 hu p18
    let p20 := fun hu => k328 a0 hu
    let p21 := fun hu => k332 hu p6
    let p22 := of_not_ne (fun hu => k81 p20 p21 hu)
    let p23 := fun hu => k137 hu p22
    k9 p10 p19 p23
  have k590 : c 17 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k587 hu a0
    let p1 := of_not_ne (fun hu => k581 hu a0)
    let p2 := fun hu => k324 p1 hu
    let p3 := of_not_ne (fun hu => k74 hu p0 p2)
    let p4 := fun hu => k325 p3 hu
    let p5 := fun hu => k514 hu
    let p6 := of_not_ne (fun hu => k83 p4 hu p5)
    let p7 := fun hu => k332 hu p6
    let p8 := fun hu => k589 hu a0
    let p9 := fun hu => k584 hu a0
    let p10 := of_not_ne (fun hu => k77 p8 p9 hu)
    let p11 := fun hu => k330 p10 hu
    let p12 := of_not_ne (fun hu => k81 hu p7 p11)
    let p13 := fun hu => k306 hu p12
    let p14 := fun hu => k588 hu a0
    let p15 := fun hu => k178 hu p1
    let p16 := of_not_ne (fun hu => k20 hu p14 p15)
    let p17 := of_not_ne (fun hu => k504 p16 a0 hu p8)
    let p18 := fun hu => k150 hu p17
    let p19 := of_not_ne (fun hu => k489 hu p18)
    let p20 := fun hu => k121 p19 hu
    let p21 := fun hu => k586 hu a0
    let p22 := fun hu => k531 hu a0
    let p23 := of_not_ne (fun hu => k345 p16 p22 hu a0)
    let p24 := fun hu => k180 p23 hu
    let p25 := of_not_ne (fun hu => k32 p22 p24 hu)
    let p26 := fun hu => k234 p25 hu
    let p27 := fun hu => k550 hu a0
    let p28 := fun hu => k554 hu p21 p26 p27
    k60 p13 p20 p28
  have k591 : c 9 = 2 → False := fun a0 =>
    let p0 := fun hu => k178 a0 hu
    let p1 := fun hu => k172 a0 hu
    k581 p0 p1
  have k592 : c 18 = 2 → False := fun a0 =>
    let p0 := fun hu => k228 hu a0
    k590 p0
  have k593 : c 45 = 2 → False := fun a0 =>
    let p0 := fun hu => k231 hu a0
    k590 p0
  have k594 : c 44 ≠ 1 → c 49 = 0 → c 18 = 0 → c 26 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k162 hu a3
    let p1 := fun hu => k281 hu a1
    let p2 := fun hu => k235 a2 hu
    let p3 := fun hu => k524 hu a0 p2
    let p4 := of_not_ne (fun hu => k51 p1 p3 hu)
    let p5 := fun hu => k48 a3 hu
    let p6 := fun hu => k331 hu a1
    let p7 := fun hu => k270 a3 hu
    let p8 := fun hu => k526 hu p5 p6 p7
    let p9 := fun hu => k232 a2 hu
    let p10 := of_not_ne (fun hu => k523 p4 p8 hu p9)
    let p11 := fun hu => k160 hu p10
    let p12 := of_not_ne (fun hu => k16 hu p0 p11)
    let p13 := fun hu => k98 hu p12
    let p14 := fun hu => k214 hu a2
    let p15 := fun hu => k202 p10 hu
    let p16 := of_not_ne (fun hu => k28 p14 hu p15)
    let p17 := fun hu => k102 hu p16
    let p18 := fun hu => k319 hu a1
    let p19 := fun hu => k174 hu a3
    let p20 := fun hu => k591 hu
    let p21 := of_not_ne (fun hu => k20 hu p19 p20)
    let p22 := fun hu => k176 p21 hu
    let p23 := fun hu => k325 hu a1
    let p24 := of_not_ne (fun hu => k74 p23 a0 hu)
    let p25 := fun hu => k324 hu p24
    let p26 := of_not_ne (fun hu => k72 p22 hu p25)
    let p27 := fun hu => k317 hu p26
    let p28 := of_not_ne (fun hu => k69 p18 p27 hu)
    let p29 := fun hu => k109 hu p28
    k4 p13 p17 p29
  have k595 : c 49 = 0 → c 32 = 1 → c 26 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k239 hu a1
    let p1 := fun hu => k592 hu
    let p2 := of_not_ne (fun hu => k32 hu p0 p1)
    let p3 := of_not_ne (fun hu => k594 hu a0 p2 a2)
    let p4 := fun hu => k174 hu a2
    let p5 := fun hu => k591 hu
    let p6 := of_not_ne (fun hu => k20 hu p4 p5)
    let p7 := fun hu => k167 p6 hu
    let p8 := of_not_ne (fun hu => k527 p3 hu p4 p7)
    let p9 := fun hu => k162 hu a2
    let p10 := fun hu => k241 p2 hu
    let p11 := fun hu => k127 hu a1
    let p12 := fun hu => k318 hu p8
    let p13 := fun hu => k359 hu p10 p11 p12
    k515 p8 p9 a0 p13 p2
  have k596 : c 32 = 1 → c 26 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k162 hu a1
    let p1 := fun hu => k150 hu a1
    let p2 := of_not_ne (fun hu => k489 hu p1)
    let p3 := fun hu => k121 p2 hu
    let p4 := fun hu => k595 hu a0 a1
    let p5 := fun hu => k514 hu
    let p6 := of_not_ne (fun hu => k83 p4 hu p5)
    let p7 := fun hu => k282 hu p6
    let p8 := fun hu => k270 a1 hu
    let p9 := fun hu => k593 hu
    let p10 := of_not_ne (fun hu => k77 hu p8 p9)
    let p11 := fun hu => k328 p10 hu
    let p12 := fun hu => k239 hu a0
    let p13 := fun hu => k592 hu
    let p14 := of_not_ne (fun hu => k32 hu p12 p13)
    let p15 := fun hu => k232 p14 hu
    let p16 := of_not_ne (fun hu => k525 p3 p7 hu p11 p15)
    let p17 := fun hu => k160 hu p16
    let p18 := of_not_ne (fun hu => k16 hu p0 p17)
    let p19 := fun hu => k98 hu p18
    let p20 := fun hu => k214 hu p14
    let p21 := fun hu => k202 p16 hu
    let p22 := of_not_ne (fun hu => k28 p20 hu p21)
    let p23 := fun hu => k102 hu p22
    let p24 := of_not_ne (fun hu => k4 p19 p23 hu)
    let p25 := fun hu => k127 hu a0
    let p26 := fun hu => k332 hu p6
    let p27 := of_not_ne (fun hu => k81 p11 p26 hu)
    let p28 := fun hu => k137 hu p27
    let p29 := of_not_ne (fun hu => k9 hu p25 p28)
    let p30 := fun hu => k132 p29 hu
    let p31 := fun hu => k320 hu p6
    let p32 := of_not_ne (fun hu => k69 p30 p31 hu)
    k109 p24 p32
  have k597 : c 49 = 1 → c 18 = 0 → c 26 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k320 hu a0
    let p1 := fun hu => k162 hu a2
    let p2 := fun hu => k150 hu a2
    let p3 := of_not_ne (fun hu => k489 hu p2)
    let p4 := fun hu => k121 p3 hu
    let p5 := fun hu => k282 hu a0
    let p6 := fun hu => k270 a2 hu
    let p7 := fun hu => k593 hu
    let p8 := of_not_ne (fun hu => k77 hu p6 p7)
    let p9 := fun hu => k328 p8 hu
    let p10 := fun hu => k232 a1 hu
    let p11 := of_not_ne (fun hu => k525 p4 p5 hu p9 p10)
    let p12 := fun hu => k160 hu p11
    let p13 := of_not_ne (fun hu => k16 hu p1 p12)
    let p14 := fun hu => k98 hu p13
    let p15 := fun hu => k214 hu a1
    let p16 := fun hu => k202 p11 hu
    let p17 := of_not_ne (fun hu => k28 p15 hu p16)
    let p18 := fun hu => k102 hu p17
    let p19 := of_not_ne (fun hu => k4 p14 p18 hu)
    let p20 := fun hu => k109 p19 hu
    let p21 := of_not_ne (fun hu => k69 hu p0 p20)
    let p22 := fun hu => k132 hu p21
    let p23 := fun hu => k241 a1 hu
    let p24 := fun hu => k106 p19 hu
    let p25 := of_not_ne (fun hu => k68 p23 hu p24)
    let p26 := fun hu => k130 hu p25
    let p27 := fun hu => k238 a1 hu
    let p28 := fun hu => k596 hu a2
    let p29 := of_not_ne (fun hu => k58 p27 p28 hu)
    let p30 := fun hu => k128 hu p29
    k9 p22 p26 p30
  have k598 : c 18 = 0 → c 26 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k597 hu a0 a1
    let p1 := fun hu => k514 hu
    let p2 := of_not_ne (fun hu => k83 hu p0 p1)
    let p3 := of_not_ne (fun hu => k594 hu p2 a0 a1)
    let p4 := fun hu => k174 hu a1
    let p5 := fun hu => k179 hu a0
    let p6 := of_not_ne (fun hu => k527 p3 hu p4 p5)
    let p7 := fun hu => k162 hu a1
    let p8 := of_not_ne (fun hu => k515 p6 p7 p2 hu a0)
    let p9 := fun hu => k319 hu p2
    let p10 := fun hu => k318 hu p6
    let p11 := of_not_ne (fun hu => k69 p9 hu p10)
    k108 p8 p11
  have k599 : c 49 = 0 → c 26 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k598 hu a1
    let p1 := fun hu => k592 hu
    let p2 := of_not_ne (fun hu => k32 p0 hu p1)
    let p3 := fun hu => k270 a1 hu
    let p4 := fun hu => k593 hu
    let p5 := of_not_ne (fun hu => k77 hu p3 p4)
    let p6 := fun hu => k301 hu p5
    let p7 := fun hu => k319 hu a0
    let p8 := fun hu => k325 hu a0
    let p9 := fun hu => k174 hu a1
    let p10 := fun hu => k591 hu
    let p11 := of_not_ne (fun hu => k20 hu p9 p10)
    let p12 := fun hu => k167 p11 hu
    let p13 := fun hu => k180 hu p2
    let p14 := of_not_ne (fun hu => k22 p12 p13 hu)
    let p15 := fun hu => k184 p14 hu
    let p16 := of_not_ne (fun hu => k74 p8 hu p15)
    let p17 := of_not_ne (fun hu => k527 p16 hu p9 p12)
    let p18 := fun hu => k318 hu p17
    let p19 := of_not_ne (fun hu => k69 p7 hu p18)
    let p20 := fun hu => k133 hu p19
    let p21 := fun hu => k366 hu p1 p6 p20
    k367 p2 p21 p12 a1 p6 p20 p18
  have k600 : c 26 = 1 → False := fun a0 =>
    let p0 := fun hu => k599 hu a0
    let p1 := fun hu => k514 hu
    let p2 := of_not_ne (fun hu => k83 p0 hu p1)
    let p3 := fun hu => k326 hu p2
    let p4 := fun hu => k174 hu a0
    let p5 := fun hu => k591 hu
    let p6 := of_not_ne (fun hu => k20 hu p4 p5)
    let p7 := fun hu => k167 p6 hu
    let p8 := fun hu => k598 hu a0
    let p9 := fun hu => k592 hu
    let p10 := of_not_ne (fun hu => k32 p8 hu p9)
    let p11 := fun hu => k180 hu p10
    let p12 := of_not_ne (fun hu => k22 p7 p11 hu)
    let p13 := fun hu => k184 p12 hu
    let p14 := of_not_ne (fun hu => k74 hu p3 p13)
    let p15 := fun hu => k275 hu p14
    let p16 := fun hu => k236 p10 hu
    let p17 := of_not_ne (fun hu => k49 p15 p16 hu)
    let p18 := fun hu => k150 hu a0
    let p19 := of_not_ne (fun hu => k489 hu p18)
    let p20 := fun hu => k121 p19 hu
    let p21 := fun hu => k270 a0 hu
    let p22 := fun hu => k593 hu
    let p23 := of_not_ne (fun hu => k77 hu p21 p22)
    let p24 := fun hu => k328 p23 hu
    let p25 := fun hu => k332 hu p2
    let p26 := of_not_ne (fun hu => k81 p24 p25 hu)
    let p27 := fun hu => k308 hu p26
    let p28 := of_not_ne (fun hu => k60 hu p20 p27)
    let p29 := fun hu => k278 hu p28
    let p30 := fun hu => k282 hu p2
    let p31 := of_not_ne (fun hu => k51 p29 p30 hu)
    k274 p17 p31
  have k601 : c 18 = 1 → c 27 ≠ 0 → c 13 ≠ 0 → c 8 ≠ 2 → c 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k236 a0 hu
    let p1 := of_not_ne (fun hu => k49 a1 p0 hu)
    let p2 := fun hu => k274 p1 hu
    let p3 := of_not_ne (fun hu => k51 hu a4 p2)
    let p4 := fun hu => k278 p3 hu
    let p5 := fun hu => k600 hu
    let p6 := fun hu => k583 hu p4 p5 a3
    let p7 := of_not_ne (fun hu => k25 a2 p6 hu)
    let p8 := fun hu => k254 hu p3
    let p9 := fun hu => k233 a0 hu
    let p10 := of_not_ne (fun hu => k38 p8 p9 hu)
    k205 p7 p10
  have k602 : c 18 = 0 → c 38 ≠ 2 → c 5 ≠ 0 → c 48 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k241 a0 hu
    let p1 := of_not_ne (fun hu => k68 p0 hu a1)
    let p2 := fun hu => k130 hu p1
    let p3 := of_not_ne (fun hu => k9 a2 p2 hu)
    let p4 := fun hu => k137 p3 hu
    let p5 := of_not_ne (fun hu => k81 hu a3 p4)
    let p6 := fun hu => k328 hu p5
    let p7 := fun hu => k238 a0 hu
    let p8 := fun hu => k128 p3 hu
    let p9 := of_not_ne (fun hu => k58 p7 hu p8)
    let p10 := fun hu => k302 p9 hu
    let p11 := fun hu => k593 hu
    k77 p6 p10 p11
  have k603 : c 40 = 0 → c 2 ≠ 1 → c 8 ≠ 1 → c 49 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k107 hu a0
    let p1 := of_not_ne (fun hu => k4 p0 a1 hu)
    let p2 := fun hu => k106 p1 hu
    let p3 := fun hu => k132 hu a0
    let p4 := fun hu => k332 hu a3
    let p5 := fun hu => k602 hu p2 p3 p4
    let p6 := fun hu => k592 hu
    let p7 := of_not_ne (fun hu => k32 p5 hu p6)
    let p8 := fun hu => k180 hu p7
    let p9 := fun hu => k100 p1 hu
    let p10 := of_not_ne (fun hu => k16 hu a2 p9)
    let p11 := fun hu => k158 p10 hu
    let p12 := fun hu => k282 hu a3
    let p13 := of_not_ne (fun hu => k601 p7 hu p11 p9 p12)
    let p14 := fun hu => k275 p13 hu
    let p15 := fun hu => k326 hu a3
    let p16 := of_not_ne (fun hu => k74 p14 p15 hu)
    let p17 := fun hu => k184 hu p16
    let p18 := of_not_ne (fun hu => k22 hu p8 p17)
    let p19 := fun hu => k167 hu p18
    let p20 := fun hu => k316 a0 hu
    let p21 := fun hu => k324 hu p16
    let p22 := of_not_ne (fun hu => k72 p20 hu p21)
    let p23 := fun hu => k177 hu p22
    let p24 := fun hu => k591 hu
    k20 p19 p23 p24
  have k604 : c 2 ≠ 1 → c 8 ≠ 1 → c 49 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k600 hu
    let p1 := fun hu => k603 hu a0 a1 a2
    let p2 := fun hu => k320 hu a2
    let p3 := of_not_ne (fun hu => k69 p1 p2 hu)
    let p4 := fun hu => k109 hu p3
    let p5 := of_not_ne (fun hu => k4 hu a0 p4)
    let p6 := fun hu => k98 p5 hu
    let p7 := of_not_ne (fun hu => k16 p6 a1 hu)
    let p8 := fun hu => k163 p7 hu
    let p9 := of_not_ne (fun hu => k46 hu p0 p8)
    let p10 := fun hu => k173 hu p9
    let p11 := fun hu => k591 hu
    let p12 := of_not_ne (fun hu => k20 p10 hu p11)
    let p13 := fun hu => k168 p12 hu
    let p14 := fun hu => k177 p12 hu
    let p15 := fun hu => k318 p3 hu
    let p16 := of_not_ne (fun hu => k72 hu p14 p15)
    let p17 := fun hu => k322 p16 hu
    let p18 := fun hu => k326 hu a2
    let p19 := of_not_ne (fun hu => k74 p17 p18 hu)
    let p20 := fun hu => k184 hu p19
    let p21 := of_not_ne (fun hu => k22 hu p13 p20)
    let p22 := fun hu => k179 p21 hu
    let p23 := fun hu => k592 hu
    let p24 := of_not_ne (fun hu => k32 p22 hu p23)
    let p25 := fun hu => k282 hu a2
    let p26 := of_not_ne (fun hu => k567 p24 hu p17 p25)
    let p27 := fun hu => k203 hu p26
    let p28 := fun hu => k160 p7 hu
    let p29 := of_not_ne (fun hu => k25 p27 hu p28)
    let p30 := fun hu => k149 hu p9
    let p31 := fun hu => k566 hu p30
    let p32 := fun hu => k39 p26 hu
    let p33 := fun hu => k554 hu p27 p32 p25
    let p34 := of_not_ne (fun hu => k60 p31 hu p33)
    k207 p29 p34
  have k605 : c 8 = 2 → c 43 ≠ 2 → c 18 = 1 → c 28 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k600 hu
    let p1 := fun hu => k163 a0 hu
    let p2 := of_not_ne (fun hu => k46 hu p0 p1)
    let p3 := fun hu => k173 hu p2
    let p4 := fun hu => k591 hu
    let p5 := of_not_ne (fun hu => k20 p3 hu p4)
    let p6 := fun hu => k177 p5 hu
    let p7 := of_not_ne (fun hu => k72 hu p6 a1)
    let p8 := fun hu => k322 p7 hu
    let p9 := of_not_ne (fun hu => k567 a2 hu p8 a3)
    let p10 := fun hu => k203 hu p9
    let p11 := fun hu => k160 a0 hu
    let p12 := of_not_ne (fun hu => k25 p10 hu p11)
    let p13 := fun hu => k149 hu p2
    let p14 := fun hu => k566 hu p13
    let p15 := fun hu => k39 p9 hu
    let p16 := fun hu => k554 hu p10 p15 a3
    let p17 := of_not_ne (fun hu => k60 p14 hu p16)
    k207 p12 p17
  have k606 : c 43 ≠ 2 → c 18 = 1 → c 8 ≠ 1 → c 49 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k282 hu a3
    let p1 := fun hu => k605 hu a0 a1 p0
    let p2 := of_not_ne (fun hu => k16 hu a2 p1)
    let p3 := fun hu => k164 p2 hu
    let p4 := of_not_ne (fun hu => k72 p3 hu a0)
    let p5 := fun hu => k177 hu p4
    let p6 := fun hu => k591 hu
    let p7 := of_not_ne (fun hu => k20 hu p5 p6)
    let p8 := fun hu => k167 p7 hu
    let p9 := fun hu => k180 hu a1
    let p10 := fun hu => k158 p2 hu
    let p11 := of_not_ne (fun hu => k601 a1 hu p10 p1 p0)
    let p12 := fun hu => k275 p11 hu
    let p13 := fun hu => k326 hu a3
    let p14 := of_not_ne (fun hu => k74 p12 p13 hu)
    let p15 := fun hu => k184 hu p14
    k22 p8 p9 p15
  have k607 : c 18 = 1 → c 8 ≠ 1 → c 49 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k326 hu a2
    let p1 := of_not_ne (fun hu => k606 hu a0 a1 a2)
    let p2 := fun hu => k324 p1 hu
    let p3 := of_not_ne (fun hu => k74 hu p0 p2)
    let p4 := fun hu => k275 hu p3
    let p5 := fun hu => k166 hu p1
    let p6 := of_not_ne (fun hu => k16 hu a1 p5)
    let p7 := fun hu => k158 p6 hu
    let p8 := fun hu => k282 hu a2
    k601 a0 p4 p7 p5 p8
  have k608 : c 8 ≠ 2 → c 13 ≠ 2 → c 21 ≠ 0 → c 8 ≠ 1 → c 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k16 hu a3 a0)
    let p1 := fun hu => k158 p0 hu
    let p2 := of_not_ne (fun hu => k25 p1 hu a1)
    let p3 := fun hu => k207 p2 hu
    let p4 := fun hu => k523 hu p3 a1 a2
    let p5 := of_not_ne (fun hu => k51 hu a4 p4)
    let p6 := fun hu => k600 hu
    let p7 := of_not_ne (fun hu => k583 p2 hu p6 a0)
    k278 p5 p7
  have k609 : c 8 ≠ 1 → c 49 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k600 hu
    let p1 := fun hu => k607 hu a0 a1
    let p2 := fun hu => k592 hu
    let p3 := of_not_ne (fun hu => k32 hu p1 p2)
    let p4 := fun hu => k214 hu p3
    let p5 := of_not_ne (fun hu => k604 hu a0 a1)
    let p6 := fun hu => k102 p5 hu
    let p7 := of_not_ne (fun hu => k28 p4 p6 hu)
    let p8 := fun hu => k202 hu p7
    let p9 := fun hu => k232 p3 hu
    let p10 := fun hu => k282 hu a1
    let p11 := of_not_ne (fun hu => k608 hu p8 p9 a0 p10)
    let p12 := fun hu => k163 p11 hu
    let p13 := of_not_ne (fun hu => k46 hu p0 p12)
    let p14 := fun hu => k173 hu p13
    let p15 := fun hu => k591 hu
    let p16 := of_not_ne (fun hu => k20 p14 hu p15)
    let p17 := fun hu => k177 p16 hu
    let p18 := fun hu => k166 p11 hu
    let p19 := of_not_ne (fun hu => k72 hu p17 p18)
    let p20 := fun hu => k322 p19 hu
    let p21 := fun hu => k326 hu a1
    let p22 := fun hu => k179 hu p3
    let p23 := fun hu => k168 p16 hu
    let p24 := of_not_ne (fun hu => k22 p22 p23 hu)
    let p25 := fun hu => k184 p24 hu
    k74 p20 p21 p25
  have k610 : c 43 = 0 → c 10 ≠ 0 → c 44 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k176 hu a0
    let p1 := fun hu => k591 hu
    let p2 := of_not_ne (fun hu => k20 p0 hu p1)
    let p3 := fun hu => k168 p2 hu
    let p4 := fun hu => k322 a0 hu
    let p5 := of_not_ne (fun hu => k74 p4 a2 hu)
    let p6 := fun hu => k184 hu p5
    k22 a1 p3 p6
  have k611 : c 18 = 0 → c 49 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k320 hu a1
    let p1 := fun hu => k179 hu a0
    let p2 := fun hu => k326 hu a1
    let p3 := fun hu => k610 hu p1 p2
    let p4 := of_not_ne (fun hu => k609 hu a1)
    let p5 := fun hu => k165 p4 hu
    let p6 := of_not_ne (fun hu => k72 p3 p5 hu)
    let p7 := fun hu => k318 hu p6
    let p8 := of_not_ne (fun hu => k69 hu p0 p7)
    let p9 := fun hu => k107 hu p8
    let p10 := fun hu => k99 hu p4
    let p11 := of_not_ne (fun hu => k4 p9 p10 hu)
    let p12 := fun hu => k132 hu p8
    let p13 := fun hu => k332 hu a1
    let p14 := of_not_ne (fun hu => k602 a0 hu p12 p13)
    k106 p11 p14
  have k612 : c 13 = 0 → c 49 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k609 hu a1)
    let p1 := fun hu => k99 hu p0
    let p2 := fun hu => k200 a0 hu
    let p3 := fun hu => k611 hu a1
    let p4 := fun hu => k592 hu
    let p5 := of_not_ne (fun hu => k32 p3 hu p4)
    let p6 := fun hu => k215 hu p5
    let p7 := of_not_ne (fun hu => k28 p2 p6 hu)
    let p8 := fun hu => k103 hu p7
    let p9 := of_not_ne (fun hu => k4 hu p1 p8)
    let p10 := fun hu => k107 p9 hu
    let p11 := fun hu => k320 hu a1
    let p12 := fun hu => k203 a0 hu
    let p13 := fun hu => k282 hu a1
    let p14 := of_not_ne (fun hu => k567 p5 p12 hu p13)
    let p15 := fun hu => k322 hu p14
    let p16 := fun hu => k165 p0 hu
    let p17 := of_not_ne (fun hu => k72 p15 p16 hu)
    let p18 := fun hu => k318 hu p17
    k69 p10 p11 p18
  have k613 : c 49 = 1 → False := fun a0 =>
    let p0 := fun hu => k320 hu a0
    let p1 := fun hu => k611 hu a0
    let p2 := fun hu => k592 hu
    let p3 := of_not_ne (fun hu => k32 p1 hu p2)
    let p4 := of_not_ne (fun hu => k609 hu a0)
    let p5 := fun hu => k99 hu p4
    let p6 := fun hu => k612 hu a0
    let p7 := fun hu => k19 p4 hu
    let p8 := of_not_ne (fun hu => k386 p3 p5 hu p6 p7)
    let p9 := fun hu => k104 hu p8
    let p10 := of_not_ne (fun hu => k4 p9 p5 hu)
    let p11 := fun hu => k109 p10 hu
    let p12 := of_not_ne (fun hu => k69 hu p0 p11)
    let p13 := fun hu => k165 p4 hu
    let p14 := fun hu => k282 hu a0
    let p15 := of_not_ne (fun hu => k601 p3 hu p6 p7 p14)
    let p16 := fun hu => k275 p15 hu
    let p17 := fun hu => k326 hu a0
    let p18 := of_not_ne (fun hu => k74 p16 p17 hu)
    let p19 := fun hu => k324 hu p18
    let p20 := of_not_ne (fun hu => k72 hu p13 p19)
    k316 p12 p20
  have k614 : c 49 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k613 hu
    let p1 := fun hu => k514 hu
    k83 a0 p0 p1
  have k615 : c 28 = 0 → False := fun a0 =>
    let p0 := fun hu => k281 a0 hu
    k614 p0
  have k616 : c 40 = 0 → False := fun a0 =>
    let p0 := fun hu => k319 a0 hu
    k614 p0
  have k617 : c 44 = 0 → False := fun a0 =>
    let p0 := fun hu => k325 a0 hu
    k614 p0
  have k618 : c 48 = 0 → False := fun a0 =>
    let p0 := fun hu => k331 a0 hu
    k614 p0
  have k619 : c 38 = 0 → c 5 ≠ 1 → c 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k592 hu
    let p1 := of_not_ne (fun hu => k366 a0 p0 hu a1)
    let p2 := fun hu => k301 p1 hu
    let p3 := fun hu => k618 hu
    let p4 := fun hu => k129 hu a0
    let p5 := of_not_ne (fun hu => k9 p4 a1 hu)
    let p6 := fun hu => k137 p5 hu
    let p7 := of_not_ne (fun hu => k81 p3 hu p6)
    let p8 := fun hu => k329 hu p7
    let p9 := fun hu => k593 hu
    k77 p2 p8 p9
  have k620 : c 18 = 0 → c 27 ≠ 2 → c 43 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k235 a0 hu
    let p1 := of_not_ne (fun hu => k49 p0 hu a1)
    let p2 := fun hu => k179 hu a0
    let p3 := of_not_ne (fun hu => k610 a2 p2 hu)
    k276 p1 p3
  have k621 : c 33 = 2 → False := fun a0 =>
    let p0 := fun hu => k600 hu
    let p1 := of_not_ne (fun hu => k494 hu a0)
    let p2 := fun hu => k151 p1 hu
    let p3 := of_not_ne (fun hu => k46 hu p0 p2)
    let p4 := fun hu => k618 hu
    let p5 := fun hu => k308 a0 hu
    let p6 := of_not_ne (fun hu => k81 p4 hu p5)
    let p7 := fun hu => k329 hu p6
    let p8 := fun hu => k593 hu
    let p9 := of_not_ne (fun hu => k77 hu p7 p8)
    k269 p3 p9
  have k622 : c 18 = 0 → c 43 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k164 hu a1
    let p1 := fun hu => k615 hu
    let p2 := of_not_ne (fun hu => k620 a0 hu a1)
    let p3 := fun hu => k274 p2 hu
    let p4 := of_not_ne (fun hu => k51 p1 hu p3)
    let p5 := fun hu => k279 p4 hu
    let p6 := fun hu => k621 hu
    let p7 := of_not_ne (fun hu => k60 hu p5 p6)
    let p8 := fun hu => k206 hu p7
    let p9 := fun hu => k232 a0 hu
    let p10 := fun hu => k357 hu p9 p5 p3
    let p11 := of_not_ne (fun hu => k25 p8 hu p10)
    let p12 := fun hu => k159 hu p11
    let p13 := of_not_ne (fun hu => k16 p0 p12 hu)
    let p14 := of_not_ne (fun hu => k566 p7 hu)
    let p15 := fun hu => k149 p14 hu
    let p16 := fun hu => k598 a0 hu
    let p17 := of_not_ne (fun hu => k46 p15 p16 hu)
    k163 p13 p17
  have k623 : c 33 = 0 → c 38 ≠ 0 → c 2 ≠ 1 → c 18 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k566 a0 hu)
    let p1 := fun hu => k149 p0 hu
    let p2 := fun hu => k600 hu
    let p3 := fun hu => k206 hu a0
    let p4 := of_not_ne (fun hu => k386 a3 a2 a1 p3 hu)
    let p5 := fun hu => k163 p4 hu
    k46 p1 p2 p5
  have k624 : c 38 ≠ 0 → c 2 ≠ 1 → c 18 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k617 hu
    let p1 := fun hu => k623 hu a0 a1 a2
    let p2 := fun hu => k621 hu
    let p3 := of_not_ne (fun hu => k60 p1 hu p2)
    let p4 := fun hu => k279 hu p3
    let p5 := of_not_ne (fun hu => k567 a2 hu p0 p4)
    let p6 := fun hu => k203 hu p5
    let p7 := of_not_ne (fun hu => k386 a2 a1 a0 p6 hu)
    let p8 := fun hu => k207 hu p3
    let p9 := of_not_ne (fun hu => k25 p6 p8 hu)
    k160 p7 p9
  have k625 : c 38 = 0 → c 2 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k619 a0 hu a1)
    let p1 := fun hu => k10 p0 hu
    let p2 := fun hu => k616 hu
    k546 a0 a1 p1 p2
  have k626 : c 2 ≠ 1 → c 18 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k624 hu a0 a1)
    k625 p0 a0
  have k627 : c 43 = 0 → c 43 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k600 hu
    let p1 := fun hu => k164 hu a0
    let p2 := fun hu => k622 hu a0
    let p3 := fun hu => k592 hu
    let p4 := of_not_ne (fun hu => k32 p2 hu p3)
    let p5 := of_not_ne (fun hu => k626 hu p4)
    let p6 := fun hu => k99 p5 hu
    let p7 := of_not_ne (fun hu => k16 p1 p6 hu)
    let p8 := fun hu => k163 p7 hu
    let p9 := of_not_ne (fun hu => k46 hu p0 p8)
    let p10 := fun hu => k149 hu p9
    let p11 := fun hu => k566 hu p10
    let p12 := of_not_ne (fun hu => k605 p7 a1 p4 hu)
    let p13 := fun hu => k279 p12 hu
    let p14 := fun hu => k621 hu
    k60 p11 p13 p14
  have k628 : c 43 = 1 → False := fun a0 =>
    let p0 := fun hu => k177 hu a0
    let p1 := fun hu => k591 hu
    let p2 := of_not_ne (fun hu => k20 hu p0 p1)
    let p3 := fun hu => k167 p2 hu
    let p4 := fun hu => k617 hu
    let p5 := fun hu => k323 a0 hu
    let p6 := of_not_ne (fun hu => k74 p4 p5 hu)
    let p7 := fun hu => k184 hu p6
    let p8 := of_not_ne (fun hu => k22 p3 hu p7)
    let p9 := fun hu => k180 p8 hu
    let p10 := fun hu => k592 hu
    let p11 := of_not_ne (fun hu => k32 hu p9 p10)
    let p12 := fun hu => k214 hu p11
    let p13 := fun hu => k165 hu a0
    let p14 := fun hu => k173 p2 hu
    let p15 := fun hu => k600 hu
    let p16 := of_not_ne (fun hu => k46 p14 p15 hu)
    let p17 := fun hu => k163 hu p16
    let p18 := of_not_ne (fun hu => k16 hu p13 p17)
    let p19 := fun hu => k98 hu p18
    let p20 := fun hu => k616 hu
    let p21 := fun hu => k317 hu a0
    let p22 := of_not_ne (fun hu => k69 p20 p21 hu)
    let p23 := fun hu => k109 hu p22
    let p24 := of_not_ne (fun hu => k4 p19 hu p23)
    let p25 := fun hu => k102 p24 hu
    let p26 := fun hu => k232 p11 hu
    let p27 := fun hu => k235 p11 hu
    let p28 := fun hu => k524 hu p5 p27
    let p29 := of_not_ne (fun hu => k608 p17 hu p26 p13 p28)
    let p30 := fun hu => k202 p29 hu
    k28 p12 p25 p30
  have k629 : c 43 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k627 hu a0
    let p1 := fun hu => k628 hu
    k72 p0 p1 a0
  have k630 : c 40 = 2 → False := fun a0 =>
    let p0 := fun hu => k318 a0 hu
    k629 p0
  have k631 : c 44 = 2 → False := fun a0 =>
    let p0 := fun hu => k324 hu a0
    k629 p0
  have k632 : c 40 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k616 hu
    let p1 := fun hu => k630 hu
    k69 p0 a0 p1
  have k633 : c 44 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k617 hu
    let p1 := fun hu => k631 hu
    k74 p0 a0 p1
  have k634 : c 2 = 1 → False := fun a0 =>
    let p0 := fun hu => k108 a0 hu
    k632 p0
  have k635 : c 27 = 1 → False := fun a0 =>
    let p0 := fun hu => k276 a0 hu
    k633 p0
  have k636 : c 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k626 hu a0)
    k634 p0
  have k637 : c 18 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k636 hu
    let p1 := fun hu => k592 hu
    k32 a0 p0 p1
  have k638 : c 21 = 0 → False := fun a0 =>
    let p0 := fun hu => k232 hu a0
    k637 p0
  have k639 : c 27 = 0 → False := fun a0 =>
    let p0 := fun hu => k235 hu a0
    k637 p0
  have k640 : c 8 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k629 hu)
    let p1 := of_not_ne (fun hu => k614 hu)
    let p2 := fun hu => k634 hu
    let p3 := of_not_ne (fun hu => k637 hu)
    k515 p0 a0 p1 p2 p3
  have k641 : c 27 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k639 hu
    let p1 := fun hu => k635 hu
    k49 p0 p1 a0
  have k642 : c 13 = 1 → False := fun a0 =>
    let p0 := fun hu => k159 hu a0
    k640 p0
  have k643 : c 28 = 2 → False := fun a0 =>
    let p0 := fun hu => k274 hu a0
    k641 p0
  have k644 : c 28 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k615 hu
    let p1 := fun hu => k643 hu
    k51 p0 a0 p1
  have k645 : c 21 = 1 → False := fun a0 =>
    let p0 := fun hu => k255 a0 hu
    k644 p0
  have k646 : c 33 = 1 → False := fun a0 =>
    let p0 := fun hu => k279 hu a0
    k644 p0
  have k647 : c 21 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k638 hu
    let p1 := fun hu => k645 hu
    k38 p0 p1 a0
  have k648 : c 13 = 2 → False := fun a0 =>
    let p0 := fun hu => k205 a0 hu
    k647 p0
  have k649 : c 33 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k646 hu
    let p1 := fun hu => k621 hu
    k60 a0 p0 p1
  have k650 : c 13 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k642 hu
    let p1 := fun hu => k648 hu
    k25 a0 p0 p1
  have k651 : False := 
    let p0 := of_not_ne (fun hu => k650 hu)
    let p1 := of_not_ne (fun hu => k649 hu)
    k206 p0 p1
  exact k651
