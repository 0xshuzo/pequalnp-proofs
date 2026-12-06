import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27600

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

end PEqualNP.Outside.L_lib_27600

open PEqualNP.Outside.L_lib_27600 in
theorem PEqualNP.Outside.L_lib_27600 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 10), (0, 21), (0, 36), (0, 47), (1, 22), (1, 31), (1, 48), (2, 11), (2, 15), (2, 18), (2, 24), (3, 5), (3, 16), (3, 23), (3, 38), (4, 19), (4, 35), (4, 42), (5, 19), (5, 37), (6, 7), (6, 40), (6, 44), (6, 45), (7, 19), (7, 35), (8, 26), (8, 29), (8, 32), (8, 34), (9, 19), (9, 26), (9, 29), (10, 12), (10, 14), (10, 33), (11, 14), (11, 33), (11, 41), (12, 36), (12, 40), (12, 44), (13, 17), (13, 31), (13, 35), (14, 39), (14, 44), (15, 41), (15, 43), (15, 47), (16, 19), (16, 42), (17, 22), (17, 31), (17, 35), (17, 46), (18, 20), (18, 28), (18, 33), (19, 27), (19, 45), (20, 24), (20, 32), (20, 34), (21, 28), (21, 33), (21, 49), (22, 44), (23, 41), (23, 42), (23, 43), (24, 36), (24, 47), (25, 29), (25, 30), (25, 32), (25, 37), (26, 40), (26, 45), (27, 29), (27, 37), (28, 30), (28, 32), (30, 38), (30, 49), (31, 46), (34, 36), (34, 40), (35, 39), (35, 48), (37, 38), (38, 43), (39, 41), (39, 42), (43, 49), (46, 48), (47, 49)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 4) (col0 19) (col0 n)
  have h : ∀ e ∈ [(0, 10), (0, 21), (0, 36), (0, 47), (1, 22), (1, 31), (1, 48), (2, 11), (2, 15), (2, 18), (2, 24), (3, 5), (3, 16), (3, 23), (3, 38), (4, 19), (4, 35), (4, 42), (5, 19), (5, 37), (6, 7), (6, 40), (6, 44), (6, 45), (7, 19), (7, 35), (8, 26), (8, 29), (8, 32), (8, 34), (9, 19), (9, 26), (9, 29), (10, 12), (10, 14), (10, 33), (11, 14), (11, 33), (11, 41), (12, 36), (12, 40), (12, 44), (13, 17), (13, 31), (13, 35), (14, 39), (14, 44), (15, 41), (15, 43), (15, 47), (16, 19), (16, 42), (17, 22), (17, 31), (17, 35), (17, 46), (18, 20), (18, 28), (18, 33), (19, 27), (19, 45), (20, 24), (20, 32), (20, 34), (21, 28), (21, 33), (21, 49), (22, 44), (23, 41), (23, 42), (23, 43), (24, 36), (24, 47), (25, 29), (25, 30), (25, 32), (25, 37), (26, 40), (26, 45), (27, 29), (27, 37), (28, 30), (28, 32), (30, 38), (30, 49), (31, 46), (34, 36), (34, 40), (35, 39), (35, 48), (37, 38), (38, 43), (39, 41), (39, 42), (43, 49), (46, 48), (47, 49)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 19) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 4 = 0 := perm_left (col0 4) (col0 19)
  have cv0 : c 19 = 1 := perm_right (col0 4) (col0 19) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have k0 : c 4 ≠ 0 → False := fun h => h cu0
  have k1 : c 19 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k7 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k8 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k9 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k10 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k11 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k12 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k17 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k20 : c 11 = 0 → c 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k21 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k22 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k23 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k24 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k25 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k27 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k28 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k29 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k30 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k31 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k32 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k33 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k34 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k35 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k36 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k37 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k38 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k39 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k40 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k41 : c 21 = 0 → c 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k42 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k43 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k44 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k45 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k46 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k48 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k49 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k50 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k51 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k52 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k54 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k56 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k57 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k58 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k59 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k60 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k61 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k62 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k63 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k64 : c 32 = 0 → c 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k65 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k66 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k67 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k68 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k69 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k70 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k71 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k72 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k73 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k74 : c 36 = 0 → c 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k75 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k76 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k77 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k78 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k79 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k80 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k81 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k82 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k83 : c 40 = 0 → c 40 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k84 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k85 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k86 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k87 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k88 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k89 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k90 : c 43 = 0 → c 43 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k91 : c 43 = 0 → c 43 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k92 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k93 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k94 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k95 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k96 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k97 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k98 : c 21 = 0 → c 33 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k99 : c 21 = 1 → c 33 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k100 : c 21 = 2 → c 33 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k101 : c 6 = 0 → c 45 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k102 : c 6 = 2 → c 45 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k103 : c 16 = 1 → c 19 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k104 : c 4 = 0 → c 35 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k105 : c 28 = 0 → c 30 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k106 : c 28 = 1 → c 30 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k107 : c 28 = 2 → c 30 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k108 : c 46 = 0 → c 48 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k109 : c 46 = 1 → c 48 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k110 : c 46 = 2 → c 48 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k111 : c 15 = 0 → c 43 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k112 : c 15 = 1 → c 43 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k113 : c 15 = 2 → c 43 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k114 : c 39 = 1 → c 42 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k115 : c 39 = 2 → c 42 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k116 : c 8 = 0 → c 32 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k117 : c 8 = 1 → c 32 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k118 : c 8 = 2 → c 32 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k119 : c 3 = 0 → c 5 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k120 : c 3 = 2 → c 5 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k121 : c 2 = 0 → c 11 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k122 : c 2 = 1 → c 11 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k123 : c 2 = 2 → c 11 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k124 : c 0 = 0 → c 36 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k125 : c 0 = 1 → c 36 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k126 : c 0 = 2 → c 36 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k127 : c 1 = 0 → c 48 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k128 : c 1 = 1 → c 48 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k129 : c 1 = 2 → c 48 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k130 : c 7 = 2 → c 35 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k131 : c 13 = 0 → c 31 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k132 : c 13 = 1 → c 31 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k133 : c 13 = 2 → c 31 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k134 : c 5 = 1 → c 19 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k135 : c 11 = 0 → c 41 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k136 : c 11 = 1 → c 41 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k137 : c 11 = 2 → c 41 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k138 : c 8 = 0 → c 29 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k139 : c 8 = 1 → c 29 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k140 : c 8 = 2 → c 29 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k141 : c 20 = 0 → c 34 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k142 : c 20 = 1 → c 34 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k143 : c 20 = 2 → c 34 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k144 : c 17 = 0 → c 46 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k145 : c 17 = 1 → c 46 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k146 : c 17 = 2 → c 46 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k147 : c 9 = 0 → c 29 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k148 : c 9 = 2 → c 29 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k149 : c 1 = 1 → c 31 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k150 : c 1 = 2 → c 31 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k151 : c 24 = 0 → c 47 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k152 : c 24 = 1 → c 47 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k153 : c 24 = 2 → c 47 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k154 : c 25 = 0 → c 32 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k155 : c 25 = 1 → c 32 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k156 : c 25 = 2 → c 32 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k157 : c 17 = 0 → c 22 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k158 : c 17 = 1 → c 22 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k159 : c 17 = 2 → c 22 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k160 : c 39 = 0 → c 41 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k161 : c 39 = 1 → c 41 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k162 : c 39 = 2 → c 41 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k163 : c 3 = 0 → c 16 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k164 : c 12 = 0 → c 36 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k165 : c 12 = 1 → c 36 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k166 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k167 : c 47 = 0 → c 49 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k168 : c 47 = 1 → c 49 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k169 : c 47 = 2 → c 49 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k170 : c 15 = 0 → c 41 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k171 : c 15 = 1 → c 41 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k172 : c 15 = 2 → c 41 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k173 : c 2 = 0 → c 15 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k174 : c 2 = 1 → c 15 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k175 : c 2 = 2 → c 15 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k176 : c 34 = 0 → c 36 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k177 : c 34 = 1 → c 36 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k178 : c 34 = 2 → c 36 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k179 : c 26 = 0 → c 40 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k180 : c 26 = 1 → c 40 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k181 : c 26 = 2 → c 40 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k182 : c 20 = 0 → c 24 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k183 : c 20 = 1 → c 24 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k184 : c 20 = 2 → c 24 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k185 : c 16 = 2 → c 42 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k186 : c 14 = 0 → c 44 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k187 : c 14 = 1 → c 44 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k188 : c 14 = 2 → c 44 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k189 : c 12 = 0 → c 44 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k190 : c 12 = 1 → c 44 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k191 : c 12 = 2 → c 44 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k192 : c 5 = 0 → c 37 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k193 : c 5 = 2 → c 37 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k194 : c 6 = 0 → c 44 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k195 : c 6 = 1 → c 44 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k196 : c 6 = 2 → c 44 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k197 : c 0 = 0 → c 10 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k198 : c 0 = 1 → c 10 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k199 : c 0 = 2 → c 10 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k200 : c 23 = 0 → c 41 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k201 : c 23 = 1 → c 41 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k202 : c 23 = 2 → c 41 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k203 : c 27 = 0 → c 29 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k204 : c 27 = 2 → c 29 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k205 : c 23 = 1 → c 42 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k206 : c 23 = 2 → c 42 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k207 : c 0 = 0 → c 21 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k208 : c 0 = 1 → c 21 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k209 : c 0 = 2 → c 21 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k210 : c 11 = 0 → c 33 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k211 : c 11 = 1 → c 33 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k212 : c 11 = 2 → c 33 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k213 : c 27 = 0 → c 37 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k214 : c 27 = 2 → c 37 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k215 : c 15 = 0 → c 47 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k216 : c 15 = 1 → c 47 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k217 : c 15 = 2 → c 47 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k218 : c 37 = 0 → c 38 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k219 : c 37 = 1 → c 38 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k220 : c 37 = 2 → c 38 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k221 : c 0 = 0 → c 47 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k222 : c 0 = 1 → c 47 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k223 : c 0 = 2 → c 47 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k224 : c 17 = 0 → c 31 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k225 : c 17 = 1 → c 31 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k226 : c 17 = 2 → c 31 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k227 : c 8 = 0 → c 34 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k228 : c 8 = 1 → c 34 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k229 : c 8 = 2 → c 34 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k230 : c 38 = 0 → c 43 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k231 : c 38 = 1 → c 43 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k232 : c 38 = 2 → c 43 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k233 : c 6 = 0 → c 40 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k234 : c 6 = 1 → c 40 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k235 : c 6 = 2 → c 40 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k236 : c 30 = 0 → c 49 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k237 : c 30 = 1 → c 49 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k238 : c 30 = 2 → c 49 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k239 : c 8 = 0 → c 26 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k240 : c 8 = 1 → c 26 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k241 : c 8 = 2 → c 26 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k242 : c 1 = 0 → c 22 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k243 : c 1 = 1 → c 22 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k244 : c 1 = 2 → c 22 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k245 : c 3 = 0 → c 23 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k246 : c 3 = 1 → c 23 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k247 : c 3 = 2 → c 23 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k248 : c 14 = 0 → c 39 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k249 : c 14 = 1 → c 39 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k250 : c 14 = 2 → c 39 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k251 : c 25 = 0 → c 30 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k252 : c 25 = 1 → c 30 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k253 : c 25 = 2 → c 30 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k254 : c 13 = 1 → c 35 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k255 : c 13 = 2 → c 35 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k256 : c 7 = 1 → c 19 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k257 : c 3 = 1 → c 38 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k258 : c 3 = 2 → c 38 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k259 : c 30 = 0 → c 38 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k260 : c 30 = 1 → c 38 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k261 : c 30 = 2 → c 38 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k262 : c 43 = 0 → c 49 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k263 : c 43 = 1 → c 49 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k264 : c 43 = 2 → c 49 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k265 : c 2 = 0 → c 24 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k266 : c 2 = 1 → c 24 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k267 : c 2 = 2 → c 24 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k268 : c 35 = 1 → c 39 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k269 : c 35 = 2 → c 39 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k270 : c 13 = 0 → c 17 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k271 : c 13 = 1 → c 17 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k272 : c 13 = 2 → c 17 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k273 : c 10 = 0 → c 14 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k274 : c 10 = 1 → c 14 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k275 : c 10 = 2 → c 14 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k276 : c 25 = 0 → c 29 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k277 : c 25 = 1 → c 29 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k278 : c 25 = 2 → c 29 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k279 : c 11 = 0 → c 14 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k280 : c 11 = 1 → c 14 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k281 : c 11 = 2 → c 14 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k282 : c 2 = 0 → c 18 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k283 : c 2 = 1 → c 18 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k284 : c 2 = 2 → c 18 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k285 : c 34 = 0 → c 40 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k286 : c 34 = 1 → c 40 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k287 : c 34 = 2 → c 40 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k288 : c 35 = 1 → c 48 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k289 : c 35 = 2 → c 48 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k290 : c 9 = 1 → c 19 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k291 : c 20 = 0 → c 32 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k292 : c 20 = 1 → c 32 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k293 : c 20 = 2 → c 32 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k294 : c 21 = 0 → c 49 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k295 : c 21 = 1 → c 49 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k296 : c 21 = 2 → c 49 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k297 : c 10 = 0 → c 33 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k298 : c 10 = 1 → c 33 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k299 : c 10 = 2 → c 33 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k300 : c 9 = 0 → c 26 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k301 : c 9 = 2 → c 26 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k302 : c 10 = 0 → c 12 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k303 : c 10 = 1 → c 12 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k304 : c 10 = 2 → c 12 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k305 : c 28 = 0 → c 32 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k306 : c 28 = 1 → c 32 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k307 : c 28 = 2 → c 32 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k308 : c 19 = 1 → c 45 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k309 : c 6 = 0 → c 7 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k310 : c 18 = 0 → c 28 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k311 : c 18 = 1 → c 28 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k312 : c 18 = 2 → c 28 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k313 : c 23 = 0 → c 43 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k314 : c 23 = 1 → c 43 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k315 : c 23 = 2 → c 43 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k316 : c 17 = 1 → c 35 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k317 : c 17 = 2 → c 35 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k318 : c 21 = 0 → c 28 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k319 : c 21 = 1 → c 28 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k320 : c 21 = 2 → c 28 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k321 : c 26 = 0 → c 45 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k322 : c 26 = 2 → c 45 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k323 : c 18 = 0 → c 20 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k324 : c 18 = 1 → c 20 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k325 : c 18 = 2 → c 20 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k326 : c 12 = 0 → c 40 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k327 : c 12 = 1 → c 40 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k328 : c 12 = 2 → c 40 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k329 : c 25 = 0 → c 37 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k330 : c 25 = 1 → c 37 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k331 : c 25 = 2 → c 37 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k332 : c 24 = 0 → c 36 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k333 : c 24 = 1 → c 36 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k334 : c 24 = 2 → c 36 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k335 : c 22 = 1 → c 44 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k336 : c 22 = 2 → c 44 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k337 : c 31 = 1 → c 46 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k338 : c 31 = 2 → c 46 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k339 : c 19 = 1 → c 27 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k340 : c 4 = 0 → c 42 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k341 : c 18 = 0 → c 33 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k342 : c 18 = 1 → c 33 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k343 : c 18 = 2 → c 33 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k344 : c 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k103 a0 p0
  have k345 : c 35 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k104 p0 a0
  have k346 : c 5 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k134 a0 p0
  have k347 : c 7 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k256 a0 p0
  have k348 : c 9 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k290 a0 p0
  have k349 : c 45 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k308 p0 a0
  have k350 : c 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k339 p0 a0
  have k351 : c 42 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k340 p0 a0
  have k352 : c 0 = 0 → c 33 ≠ 0 → c 10 ≠ 1 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k207 a0 hu
    let p1 := of_not_ne (fun hu => k40 p0 hu a3)
    let p2 := fun hu => k99 p1 hu
    let p3 := fun hu => k197 a0 hu
    let p4 := of_not_ne (fun hu => k16 p3 a2 hu)
    let p5 := fun hu => k299 p4 hu
    k66 a1 p2 p5
  have k353 : c 34 = 1 → c 18 ≠ 1 → c 20 ≠ 2 → c 33 ≠ 0 → c 38 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k142 hu a0
    let p1 := of_not_ne (fun hu => k37 hu p0 a2)
    let p2 := fun hu => k323 hu p1
    let p3 := of_not_ne (fun hu => k33 p2 a1 hu)
    let p4 := fun hu => k343 p3 hu
    let p5 := of_not_ne (fun hu => k66 a3 hu p4)
    let p6 := fun hu => k99 hu p5
    let p7 := fun hu => k296 hu a5
    let p8 := of_not_ne (fun hu => k40 hu p6 p7)
    let p9 := fun hu => k318 p8 hu
    let p10 := fun hu => k312 p3 hu
    let p11 := of_not_ne (fun hu => k56 p9 hu p10)
    let p12 := fun hu => k106 p11 hu
    let p13 := fun hu => k238 hu a5
    let p14 := of_not_ne (fun hu => k61 hu p12 p13)
    let p15 := fun hu => k251 hu p14
    let p16 := fun hu => k291 p1 hu
    let p17 := fun hu => k306 p11 hu
    let p18 := of_not_ne (fun hu => k63 p16 p17 hu)
    let p19 := fun hu => k156 hu p18
    let p20 := of_not_ne (fun hu => k51 p15 hu p19)
    let p21 := fun hu => k330 p20 hu
    let p22 := fun hu => k259 p14 hu
    let p23 := of_not_ne (fun hu => k77 p22 a4 hu)
    let p24 := fun hu => k220 hu p23
    let p25 := of_not_ne (fun hu => k76 hu p21 p24)
    let p26 := fun hu => k213 hu p25
    let p27 := fun hu => k350 hu
    let p28 := fun hu => k228 hu a0
    let p29 := fun hu => k118 hu p18
    let p30 := of_not_ne (fun hu => k14 hu p28 p29)
    let p31 := fun hu => k138 p30 hu
    let p32 := fun hu => k277 p20 hu
    let p33 := of_not_ne (fun hu => k60 p31 p32 hu)
    let p34 := fun hu => k204 hu p33
    k55 p26 p27 p34
  have k354 : c 32 = 1 → c 28 ≠ 0 → c 18 ≠ 1 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k292 hu a0
    let p1 := of_not_ne (fun hu => k37 hu p0 a3)
    let p2 := fun hu => k323 hu p1
    let p3 := fun hu => k306 hu a0
    let p4 := of_not_ne (fun hu => k56 a1 p3 hu)
    let p5 := fun hu => k312 hu p4
    k33 p2 a2 p5
  have k355 : c 28 ≠ 0 → c 29 ≠ 0 → c 32 ≠ 0 → c 18 ≠ 1 → c 20 ≠ 2 → c 38 ≠ 1 → c 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k354 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => k63 a2 p0 hu)
    let p2 := fun hu => k307 hu p1
    let p3 := of_not_ne (fun hu => k56 a0 hu p2)
    let p4 := fun hu => k106 p3 hu
    let p5 := of_not_ne (fun hu => k61 hu p4 a6)
    let p6 := fun hu => k251 hu p5
    let p7 := fun hu => k156 hu p1
    let p8 := of_not_ne (fun hu => k51 p6 hu p7)
    let p9 := fun hu => k330 p8 hu
    let p10 := fun hu => k259 p5 hu
    let p11 := of_not_ne (fun hu => k77 p10 a5 hu)
    let p12 := fun hu => k220 hu p11
    let p13 := of_not_ne (fun hu => k76 hu p9 p12)
    let p14 := fun hu => k213 hu p13
    let p15 := fun hu => k350 hu
    let p16 := fun hu => k277 p8 hu
    let p17 := of_not_ne (fun hu => k60 a1 p16 hu)
    let p18 := fun hu => k204 hu p17
    k55 p14 p15 p18
  have k356 : c 11 = 0 → c 10 ≠ 1 → c 38 ≠ 1 → c 12 ≠ 2 → c 26 ≠ 2 → c 47 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k210 a0 hu
    let p1 := fun hu => k296 hu a6
    let p2 := fun hu => k352 hu p0 a1 p1
    let p3 := fun hu => k222 hu a5
    let p4 := of_not_ne (fun hu => k2 p2 p3 hu)
    let p5 := fun hu => k199 p4 hu
    let p6 := of_not_ne (fun hu => k16 hu a1 p5)
    let p7 := fun hu => k302 p6 hu
    let p8 := of_not_ne (fun hu => k23 p7 hu a3)
    let p9 := fun hu => k327 p8 hu
    let p10 := fun hu => k165 p8 hu
    let p11 := fun hu => k126 p4 hu
    let p12 := of_not_ne (fun hu => k73 hu p10 p11)
    let p13 := fun hu => k176 hu p12
    let p14 := fun hu => k121 hu a0
    let p15 := fun hu => k332 hu p12
    let p16 := fun hu => k152 hu a5
    let p17 := of_not_ne (fun hu => k48 p15 p16 hu)
    let p18 := fun hu => k267 hu p17
    let p19 := of_not_ne (fun hu => k5 p14 hu p18)
    let p20 := fun hu => k283 p19 hu
    let p21 := fun hu => k184 hu p17
    let p22 := fun hu => k353 hu p20 p21 p0 a2 a6
    let p23 := of_not_ne (fun hu => k70 p13 p22 hu)
    let p24 := fun hu => k287 p23 hu
    let p25 := of_not_ne (fun hu => k82 hu p9 p24)
    let p26 := fun hu => k179 hu p25
    let p27 := of_not_ne (fun hu => k53 p26 hu a4)
    let p28 := fun hu => k240 hu p27
    let p29 := fun hu => k229 hu p23
    let p30 := of_not_ne (fun hu => k14 hu p28 p29)
    let p31 := fun hu => k138 p30 hu
    let p32 := fun hu => k116 p30 hu
    let p33 := fun hu => k238 hu a6
    let p34 := of_not_ne (fun hu => k355 hu p31 p32 p20 p21 a2 p33)
    let p35 := fun hu => k318 hu p34
    let p36 := of_not_ne (fun hu => k40 p35 hu p1)
    let p37 := fun hu => k99 p36 hu
    let p38 := fun hu => k310 hu p34
    let p39 := of_not_ne (fun hu => k33 p38 p20 hu)
    let p40 := fun hu => k343 p39 hu
    k66 p0 p37 p40
  have k357 : c 8 = 0 → c 40 ≠ 0 → c 34 ≠ 1 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k239 a0 hu
    let p1 := of_not_ne (fun hu => k53 p0 hu a3)
    let p2 := fun hu => k180 p1 hu
    let p3 := fun hu => k227 a0 hu
    let p4 := of_not_ne (fun hu => k70 p3 a2 hu)
    let p5 := fun hu => k287 p4 hu
    k82 a1 p2 p5
  have k358 : c 8 = 1 → c 29 ≠ 0 → c 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k240 a0 hu
    let p1 := of_not_ne (fun hu => k53 hu p0 a2)
    let p2 := fun hu => k300 hu p1
    let p3 := fun hu => k348 hu
    let p4 := fun hu => k139 a0 hu
    let p5 := of_not_ne (fun hu => k60 a1 p4 hu)
    let p6 := fun hu => k148 hu p5
    k15 p2 p3 p6
  have k359 : c 8 = 2 → c 34 ≠ 1 → c 20 ≠ 2 → c 32 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k229 a0 hu
    let p1 := of_not_ne (fun hu => k70 hu a1 p0)
    let p2 := fun hu => k141 hu p1
    let p3 := fun hu => k118 a0 hu
    let p4 := of_not_ne (fun hu => k63 a3 hu p3)
    let p5 := fun hu => k292 hu p4
    k37 p2 p5 a2
  have k360 : c 8 = 1 → c 25 ≠ 1 → c 32 ≠ 0 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k358 a0 hu a3)
    let p1 := fun hu => k276 hu p0
    let p2 := fun hu => k117 a0 hu
    let p3 := of_not_ne (fun hu => k63 a2 p2 hu)
    let p4 := fun hu => k156 hu p3
    k51 p1 a1 p4
  have k361 : c 20 = 2 → c 18 ≠ 0 → c 2 ≠ 2 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k184 a0 hu
    let p1 := of_not_ne (fun hu => k48 hu a3 p0)
    let p2 := fun hu => k265 hu p1
    let p3 := fun hu => k325 hu a0
    let p4 := of_not_ne (fun hu => k33 a1 hu p3)
    let p5 := fun hu => k283 hu p4
    k5 p2 p5 a2
  have k362 : c 8 = 2 → c 32 ≠ 0 → c 20 ≠ 2 → c 36 ≠ 0 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k359 a0 hu a2 a1)
    let p1 := fun hu => k142 hu p0
    let p2 := of_not_ne (fun hu => k37 hu p1 a2)
    let p3 := fun hu => k182 p2 hu
    let p4 := fun hu => k177 p0 hu
    let p5 := of_not_ne (fun hu => k73 a3 p4 hu)
    let p6 := fun hu => k334 hu p5
    k48 p3 a4 p6
  have k363 : c 34 = 1 → c 20 ≠ 2 → c 36 ≠ 0 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k142 hu a0
    let p1 := of_not_ne (fun hu => k37 hu p0 a1)
    let p2 := fun hu => k182 p1 hu
    let p3 := fun hu => k177 a0 hu
    let p4 := of_not_ne (fun hu => k73 a2 p3 hu)
    let p5 := fun hu => k334 hu p4
    k48 p2 a3 p5
  have k364 : c 8 = 0 → c 34 ≠ 1 → c 36 ≠ 0 → c 12 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k357 a0 hu a1 a4)
    let p1 := fun hu => k326 hu p0
    let p2 := of_not_ne (fun hu => k23 p1 hu a3)
    let p3 := fun hu => k227 a0 hu
    let p4 := of_not_ne (fun hu => k70 p3 a1 hu)
    let p5 := fun hu => k178 p4 hu
    let p6 := of_not_ne (fun hu => k73 a2 hu p5)
    k165 p2 p6
  have k365 : c 32 ≠ 0 → c 8 ≠ 0 → c 20 ≠ 2 → c 36 ≠ 0 → c 28 ≠ 1 → c 26 ≠ 2 → c 24 ≠ 1 → c 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k362 hu a0 a2 a3 a6
    let p1 := of_not_ne (fun hu => k14 a1 hu p0)
    let p2 := fun hu => k117 p1 hu
    let p3 := of_not_ne (fun hu => k63 a0 p2 hu)
    let p4 := fun hu => k307 hu p3
    let p5 := of_not_ne (fun hu => k56 hu a4 p4)
    let p6 := of_not_ne (fun hu => k360 p1 hu a0 a5)
    let p7 := fun hu => k252 p6 hu
    let p8 := of_not_ne (fun hu => k61 hu p7 a7)
    k105 p5 p8
  have k366 : c 21 = 1 → c 33 ≠ 2 → c 2 ≠ 2 → c 10 ≠ 1 → c 12 ≠ 2 → c 26 ≠ 2 → c 47 = 1 → c 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k99 a0 hu
    let p1 := of_not_ne (fun hu => k66 hu p0 a1)
    let p2 := fun hu => k341 hu p1
    let p3 := fun hu => k152 hu a6
    let p4 := fun hu => k361 hu p2 a2 p3
    let p5 := fun hu => k208 hu a0
    let p6 := fun hu => k297 hu p1
    let p7 := of_not_ne (fun hu => k16 p6 a3 hu)
    let p8 := fun hu => k199 hu p7
    let p9 := of_not_ne (fun hu => k2 hu p5 p8)
    let p10 := fun hu => k124 p9 hu
    let p11 := fun hu => k363 hu p4 p10 p3
    let p12 := fun hu => k364 hu p11 p10 a4 a5
    let p13 := fun hu => k319 a0 hu
    let p14 := of_not_ne (fun hu => k365 hu p12 p4 p10 p13 a5 p3 a7)
    let p15 := fun hu => k291 hu p14
    let p16 := of_not_ne (fun hu => k37 p15 hu p4)
    let p17 := fun hu => k324 hu p16
    let p18 := fun hu => k305 hu p14
    let p19 := of_not_ne (fun hu => k56 p18 p13 hu)
    let p20 := fun hu => k312 hu p19
    k33 p2 p17 p20
  have k367 : c 14 = 1 → c 38 ≠ 1 → c 12 ≠ 2 → c 26 ≠ 2 → c 47 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k274 hu a0
    let p1 := fun hu => k356 hu p0 a1 a2 a3 a4 a5
    let p2 := fun hu => k280 hu a0
    let p3 := of_not_ne (fun hu => k19 p1 p2 hu)
    let p4 := fun hu => k212 p3 hu
    let p5 := fun hu => k123 hu p3
    let p6 := fun hu => k238 hu a5
    let p7 := fun hu => k366 hu p4 p5 p0 a2 a3 a4 p6
    let p8 := fun hu => k296 hu a5
    let p9 := of_not_ne (fun hu => k40 hu p7 p8)
    let p10 := fun hu => k318 p9 hu
    let p11 := fun hu => k207 hu p9
    let p12 := fun hu => k222 hu a4
    let p13 := of_not_ne (fun hu => k2 p11 p12 hu)
    let p14 := fun hu => k199 p13 hu
    let p15 := of_not_ne (fun hu => k16 hu p0 p14)
    let p16 := fun hu => k302 p15 hu
    let p17 := of_not_ne (fun hu => k23 p16 hu a2)
    let p18 := fun hu => k327 p17 hu
    let p19 := fun hu => k165 p17 hu
    let p20 := fun hu => k126 p13 hu
    let p21 := of_not_ne (fun hu => k73 hu p19 p20)
    let p22 := fun hu => k176 hu p21
    let p23 := fun hu => k98 p9 hu
    let p24 := of_not_ne (fun hu => k66 p23 hu p4)
    let p25 := fun hu => k342 hu p24
    let p26 := fun hu => k332 hu p21
    let p27 := fun hu => k152 hu a4
    let p28 := of_not_ne (fun hu => k48 p26 p27 hu)
    let p29 := fun hu => k184 hu p28
    let p30 := fun hu => k353 hu p25 p29 p23 a1 a5
    let p31 := of_not_ne (fun hu => k70 p22 p30 hu)
    let p32 := fun hu => k287 p31 hu
    let p33 := of_not_ne (fun hu => k82 hu p18 p32)
    let p34 := fun hu => k179 hu p33
    let p35 := of_not_ne (fun hu => k53 p34 hu a3)
    let p36 := fun hu => k240 hu p35
    let p37 := fun hu => k229 hu p31
    let p38 := of_not_ne (fun hu => k14 hu p36 p37)
    let p39 := fun hu => k138 p38 hu
    let p40 := fun hu => k116 p38 hu
    k355 p10 p39 p40 p25 p29 a1 p6
  have k368 : c 28 = 1 → c 2 ≠ 2 → c 33 ≠ 1 → c 11 ≠ 0 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k311 hu a0
    let p1 := fun hu => k319 hu a0
    let p2 := of_not_ne (fun hu => k40 hu p1 a4)
    let p3 := fun hu => k98 p2 hu
    let p4 := of_not_ne (fun hu => k66 p3 a2 hu)
    let p5 := fun hu => k343 hu p4
    let p6 := of_not_ne (fun hu => k33 hu p0 p5)
    let p7 := fun hu => k282 hu p6
    let p8 := fun hu => k212 hu p4
    let p9 := of_not_ne (fun hu => k19 a3 hu p8)
    let p10 := fun hu => k122 hu p9
    k5 p7 p10 a1
  have k369 : c 2 ≠ 2 → c 8 ≠ 0 → c 36 ≠ 0 → c 33 ≠ 1 → c 20 ≠ 2 → c 11 ≠ 0 → c 26 ≠ 2 → c 24 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k296 hu a8
    let p1 := fun hu => k368 hu a0 a3 a5 p0
    let p2 := fun hu => k238 hu a8
    let p3 := of_not_ne (fun hu => k365 hu a1 a4 a2 p1 a6 a7 p2)
    let p4 := fun hu => k291 hu p3
    let p5 := of_not_ne (fun hu => k37 p4 hu a4)
    let p6 := fun hu => k324 hu p5
    let p7 := fun hu => k305 hu p3
    let p8 := of_not_ne (fun hu => k56 p7 p1 hu)
    let p9 := fun hu => k312 hu p8
    let p10 := of_not_ne (fun hu => k33 hu p6 p9)
    let p11 := fun hu => k282 hu p10
    let p12 := of_not_ne (fun hu => k5 p11 hu a0)
    let p13 := fun hu => k122 p12 hu
    let p14 := fun hu => k341 p10 hu
    let p15 := of_not_ne (fun hu => k66 p14 a3 hu)
    let p16 := fun hu => k212 hu p15
    k19 a5 p13 p16
  have k370 : c 2 = 2 → c 41 ≠ 2 → c 11 ≠ 0 → c 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k175 a0 hu
    let p1 := of_not_ne (fun hu => k29 hu a3 p0)
    let p2 := fun hu => k170 p1 hu
    let p3 := fun hu => k123 a0 hu
    let p4 := of_not_ne (fun hu => k19 a2 hu p3)
    let p5 := fun hu => k136 p4 hu
    k86 p2 p5 a1
  have k371 : c 33 = 1 → c 10 ≠ 0 → c 0 ≠ 1 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k67 hu a0
    let p1 := fun hu => k298 hu a0
    let p2 := fun hu => k352 hu p0 p1 a3
    let p3 := of_not_ne (fun hu => k2 p2 a2 hu)
    let p4 := of_not_ne (fun hu => k16 a1 p1 hu)
    k199 p3 p4
  have k372 : c 36 ≠ 0 → c 20 ≠ 2 → c 34 ≠ 1 → c 33 ≠ 1 → c 2 ≠ 2 → c 11 ≠ 0 → c 12 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k364 hu a2 a0 a6 a7
    k369 a4 p0 a0 a3 a1 a5 a7 a8 a9
  have k373 : c 36 = 0 → c 10 ≠ 0 → c 12 ≠ 2 → c 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k164 hu a0
    let p1 := of_not_ne (fun hu => k23 p0 hu a2)
    let p2 := fun hu => k303 hu p1
    let p3 := fun hu => k124 hu a0
    let p4 := of_not_ne (fun hu => k2 p3 a3 hu)
    let p5 := fun hu => k199 p4 hu
    k16 a1 p2 p5
  have k374 : c 18 = 0 → c 33 ≠ 1 → c 2 ≠ 2 → c 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k282 hu a0
    let p1 := of_not_ne (fun hu => k5 p0 hu a2)
    let p2 := fun hu => k122 p1 hu
    let p3 := fun hu => k341 a0 hu
    let p4 := of_not_ne (fun hu => k66 p3 a1 hu)
    let p5 := fun hu => k212 hu p4
    k19 a3 p2 p5
  have k375 : c 14 = 0 → c 12 ≠ 2 → c 26 ≠ 2 → c 47 = 1 → c 39 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k248 a0 hu
    let p1 := of_not_ne (fun hu => k80 p0 a4 hu)
    let p2 := fun hu => k162 p1 hu
    let p3 := fun hu => k279 hu a0
    let p4 := fun hu => k216 hu a3
    let p5 := fun hu => k370 hu p2 p3 p4
    let p6 := fun hu => k273 hu a0
    let p7 := fun hu => k222 hu a3
    let p8 := fun hu => k296 hu a5
    let p9 := fun hu => k371 hu p6 p7 p8
    let p10 := fun hu => k374 hu p9 p5 p3
    let p11 := fun hu => k152 hu a3
    let p12 := fun hu => k361 hu p10 p5 p11
    let p13 := fun hu => k373 hu p6 a1 p7
    let p14 := fun hu => k363 hu p12 p13 p11
    let p15 := fun hu => k364 hu p14 p13 a1 a2
    k369 p5 p15 p13 p9 p12 p3 a2 p11 a5
  have k376 : c 33 ≠ 2 → c 33 ≠ 1 → c 2 ≠ 2 → c 10 ≠ 1 → c 12 ≠ 2 → c 26 ≠ 2 → c 47 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k66 hu a1 a0)
    let p1 := fun hu => k98 hu p0
    let p2 := fun hu => k238 hu a7
    let p3 := fun hu => k366 hu a0 a2 a3 a4 a5 a6 p2
    let p4 := fun hu => k296 hu a7
    k40 p1 p3 p4
  have k377 : c 33 = 2 → c 20 ≠ 2 → c 2 ≠ 2 → c 41 ≠ 2 → c 25 ≠ 0 → c 28 ≠ 0 → c 23 ≠ 0 → c 3 ≠ 1 → c 37 ≠ 1 → c 11 ≠ 1 → c 10 ≠ 1 → c 12 ≠ 2 → c 26 ≠ 2 → c 0 ≠ 1 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
    let p0 := fun hu => k299 hu a0
    let p1 := of_not_ne (fun hu => k16 hu a10 p0)
    let p2 := fun hu => k302 p1 hu
    let p3 := of_not_ne (fun hu => k23 p2 hu a11)
    let p4 := fun hu => k327 p3 hu
    let p5 := fun hu => k165 p3 hu
    let p6 := fun hu => k68 hu a0
    let p7 := fun hu => k352 hu p6 a10 a14
    let p8 := of_not_ne (fun hu => k2 p7 a13 hu)
    let p9 := fun hu => k126 p8 hu
    let p10 := of_not_ne (fun hu => k73 hu p5 p9)
    let p11 := fun hu => k176 hu p10
    let p12 := fun hu => k212 hu a0
    let p13 := of_not_ne (fun hu => k19 hu a9 p12)
    let p14 := fun hu => k121 hu p13
    let p15 := of_not_ne (fun hu => k5 p14 hu a2)
    let p16 := fun hu => k283 p15 hu
    let p17 := fun hu => k343 hu a0
    let p18 := of_not_ne (fun hu => k33 hu p16 p17)
    let p19 := fun hu => k323 p18 hu
    let p20 := of_not_ne (fun hu => k37 p19 hu a1)
    let p21 := fun hu => k142 p20 hu
    let p22 := of_not_ne (fun hu => k70 p11 p21 hu)
    let p23 := fun hu => k287 p22 hu
    let p24 := of_not_ne (fun hu => k82 hu p4 p23)
    let p25 := fun hu => k179 hu p24
    let p26 := of_not_ne (fun hu => k53 p25 hu a12)
    let p27 := fun hu => k240 hu p26
    let p28 := fun hu => k229 hu p22
    let p29 := of_not_ne (fun hu => k14 hu p27 p28)
    let p30 := fun hu => k138 p29 hu
    let p31 := fun hu => k135 p13 hu
    let p32 := of_not_ne (fun hu => k86 p31 hu a3)
    let p33 := fun hu => k201 hu p32
    let p34 := of_not_ne (fun hu => k45 a6 p33 hu)
    let p35 := fun hu => k247 hu p34
    let p36 := of_not_ne (fun hu => k9 hu a7 p35)
    let p37 := fun hu => k119 p36 hu
    let p38 := fun hu => k346 hu
    let p39 := of_not_ne (fun hu => k11 p37 p38 hu)
    let p40 := fun hu => k193 p39 hu
    let p41 := of_not_ne (fun hu => k76 hu a8 p40)
    let p42 := fun hu => k213 hu p41
    let p43 := fun hu => k350 hu
    let p44 := of_not_ne (fun hu => k55 p42 p43 hu)
    let p45 := fun hu => k204 p44 hu
    let p46 := of_not_ne (fun hu => k60 p30 hu p45)
    let p47 := fun hu => k277 hu p46
    let p48 := fun hu => k116 p29 hu
    let p49 := fun hu => k354 hu a5 p16 a1
    let p50 := of_not_ne (fun hu => k63 p48 p49 hu)
    let p51 := fun hu => k156 hu p50
    k51 a4 p47 p51
  have k378 : c 8 = 0 → c 29 ≠ 2 → c 32 ≠ 1 → c 25 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k138 a0 hu
    let p1 := of_not_ne (fun hu => k60 p0 hu a1)
    let p2 := fun hu => k277 hu p1
    let p3 := fun hu => k116 a0 hu
    let p4 := of_not_ne (fun hu => k63 p3 a2 hu)
    let p5 := fun hu => k156 hu p4
    k51 a3 p2 p5
  have k379 : c 8 = 1 → c 34 ≠ 0 → c 40 ≠ 1 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k240 a0 hu
    let p1 := of_not_ne (fun hu => k53 hu p0 a3)
    let p2 := fun hu => k179 p1 hu
    let p3 := fun hu => k228 a0 hu
    let p4 := of_not_ne (fun hu => k70 a1 p3 hu)
    let p5 := fun hu => k287 p4 hu
    k82 p2 a2 p5
  have k380 : c 8 = 2 → c 34 ≠ 0 → c 32 ≠ 1 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k118 a0 hu
    let p1 := of_not_ne (fun hu => k63 hu a2 p0)
    let p2 := fun hu => k291 hu p1
    let p3 := fun hu => k229 a0 hu
    let p4 := of_not_ne (fun hu => k70 a1 hu p3)
    let p5 := fun hu => k142 hu p4
    k37 p2 p5 a3
  have k381 : c 23 = 1 → c 41 ≠ 2 → c 39 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k201 a0 hu
    let p1 := of_not_ne (fun hu => k86 hu p0 a1)
    let p2 := fun hu => k160 hu p1
    let p3 := fun hu => k351 hu
    let p4 := fun hu => k205 a0 hu
    let p5 := of_not_ne (fun hu => k88 p3 p4 hu)
    let p6 := fun hu => k115 hu p5
    k80 p2 a2 p6
  have k382 : c 33 ≠ 2 → c 29 ≠ 2 → c 2 ≠ 2 → c 25 ≠ 0 → c 28 ≠ 0 → c 10 ≠ 1 → c 12 ≠ 2 → c 26 ≠ 2 → c 47 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k376 a0 hu a2 a5 a6 a7 a8 a9)
    let p1 := fun hu => k342 hu p0
    let p2 := fun hu => k222 hu a8
    let p3 := fun hu => k296 hu a9
    let p4 := of_not_ne (fun hu => k371 p0 hu p2 p3)
    let p5 := fun hu => k302 p4 hu
    let p6 := of_not_ne (fun hu => k23 p5 hu a6)
    let p7 := fun hu => k165 p6 hu
    let p8 := fun hu => k238 hu a9
    let p9 := fun hu => k366 hu a0 a2 a5 a6 a7 a8 p8
    let p10 := of_not_ne (fun hu => k40 hu p9 p3)
    let p11 := fun hu => k207 hu p10
    let p12 := of_not_ne (fun hu => k2 p11 p2 hu)
    let p13 := fun hu => k126 p12 hu
    let p14 := of_not_ne (fun hu => k73 hu p7 p13)
    let p15 := fun hu => k332 hu p14
    let p16 := fun hu => k152 hu a8
    let p17 := of_not_ne (fun hu => k48 p15 p16 hu)
    let p18 := fun hu => k184 hu p17
    let p19 := fun hu => k354 hu a4 p1 p18
    let p20 := fun hu => k378 hu a1 p19 a3
    let p21 := fun hu => k176 hu p14
    let p22 := fun hu => k327 p6 hu
    let p23 := fun hu => k379 hu p21 p22 a7
    let p24 := fun hu => k380 hu p21 p19 p18
    k14 p20 p23 p24
  have k383 : c 44 = 2 → c 26 ≠ 2 → c 47 = 1 → c 39 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k152 hu a2
    let p1 := fun hu => k191 hu a0
    let p2 := fun hu => k375 hu p1 a1 a2 a3 a4
    let p3 := fun hu => k188 hu a0
    let p4 := of_not_ne (fun hu => k28 p2 hu p3)
    let p5 := of_not_ne (fun hu => k367 p4 hu p1 a1 a2 a4)
    let p6 := fun hu => k219 hu p5
    let p7 := fun hu => k257 hu p5
    let p8 := fun hu => k231 p5 hu
    let p9 := fun hu => k264 hu a4
    let p10 := of_not_ne (fun hu => k89 hu p8 p9)
    let p11 := fun hu => k313 hu p10
    let p12 := fun hu => k111 hu p10
    let p13 := fun hu => k216 hu a2
    let p14 := of_not_ne (fun hu => k29 p12 p13 hu)
    let p15 := fun hu => k172 p14 hu
    let p16 := fun hu => k381 hu p15 a3
    let p17 := of_not_ne (fun hu => k45 p11 p16 hu)
    let p18 := fun hu => k247 hu p17
    let p19 := of_not_ne (fun hu => k9 hu p7 p18)
    let p20 := fun hu => k119 p19 hu
    let p21 := fun hu => k346 hu
    let p22 := of_not_ne (fun hu => k11 p20 p21 hu)
    let p23 := fun hu => k193 p22 hu
    let p24 := of_not_ne (fun hu => k76 hu p6 p23)
    let p25 := fun hu => k213 hu p24
    let p26 := fun hu => k350 hu
    let p27 := of_not_ne (fun hu => k55 p25 p26 hu)
    let p28 := fun hu => k204 p27 hu
    let p29 := fun hu => k175 hu p14
    let p30 := fun hu => k260 hu p5
    let p31 := fun hu => k238 hu a4
    let p32 := of_not_ne (fun hu => k61 hu p30 p31)
    let p33 := fun hu => k251 hu p32
    let p34 := fun hu => k105 hu p32
    let p35 := fun hu => k274 hu p4
    let p36 := of_not_ne (fun hu => k382 hu p28 p29 p33 p34 p35 p1 a1 a2 a4)
    let p37 := fun hu => k280 hu p4
    let p38 := fun hu => k222 hu a2
    let p39 := fun hu => k296 hu a4
    let p40 := of_not_ne (fun hu => k377 p36 hu p29 p15 p33 p34 p11 p7 p6 p37 p35 p1 a1 p38 p39)
    let p41 := fun hu => k184 p40 hu
    let p42 := of_not_ne (fun hu => k48 hu p0 p41)
    let p43 := fun hu => k332 p42 hu
    let p44 := fun hu => k299 hu p36
    let p45 := of_not_ne (fun hu => k16 hu p35 p44)
    let p46 := fun hu => k302 p45 hu
    let p47 := of_not_ne (fun hu => k23 p46 hu p1)
    let p48 := fun hu => k165 p47 hu
    let p49 := fun hu => k68 hu p36
    let p50 := fun hu => k352 hu p49 p35 p39
    let p51 := of_not_ne (fun hu => k2 p50 p38 hu)
    let p52 := fun hu => k126 p51 hu
    k73 p43 p48 p52
  have k384 : c 12 = 1 → c 33 ≠ 0 → c 36 ≠ 0 → c 0 ≠ 1 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k303 hu a0
    let p1 := fun hu => k352 hu a1 p0 a4
    let p2 := of_not_ne (fun hu => k2 p1 a3 hu)
    let p3 := fun hu => k165 a0 hu
    let p4 := of_not_ne (fun hu => k73 a2 p3 hu)
    k126 p2 p4
  have k385 : c 31 = 2 → c 35 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k254 hu a1
    let p1 := fun hu => k133 hu a0
    let p2 := of_not_ne (fun hu => k27 hu p0 p1)
    let p3 := fun hu => k316 hu a1
    let p4 := fun hu => k226 hu a0
    let p5 := of_not_ne (fun hu => k32 hu p3 p4)
    k270 p2 p5
  have k386 : c 31 = 0 → c 35 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k131 hu a0
    let p1 := fun hu => k254 hu a1
    let p2 := of_not_ne (fun hu => k27 p0 p1 hu)
    let p3 := fun hu => k224 hu a0
    let p4 := fun hu => k316 hu a1
    let p5 := of_not_ne (fun hu => k32 p3 p4 hu)
    k272 p2 p5
  have k387 : c 20 = 2 → c 23 ≠ 1 → c 6 ≠ 0 → c 40 ≠ 2 → c 34 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k143 a0 hu
    let p1 := of_not_ne (fun hu => k70 hu a4 p0)
    let p2 := fun hu => k227 hu p1
    let p3 := fun hu => k349 hu
    let p4 := fun hu => k285 p1 hu
    let p5 := of_not_ne (fun hu => k82 p4 hu a3)
    let p6 := fun hu => k234 hu p5
    let p7 := of_not_ne (fun hu => k12 a2 p6 hu)
    let p8 := fun hu => k102 p7 hu
    let p9 := of_not_ne (fun hu => k93 hu p3 p8)
    let p10 := fun hu => k321 hu p9
    let p11 := fun hu => k180 hu p5
    let p12 := of_not_ne (fun hu => k53 p10 p11 hu)
    let p13 := fun hu => k241 hu p12
    let p14 := of_not_ne (fun hu => k14 p2 hu p13)
    let p15 := fun hu => k117 p14 hu
    let p16 := fun hu => k293 a0 hu
    let p17 := of_not_ne (fun hu => k63 hu p15 p16)
    let p18 := fun hu => k154 hu p17
    let p19 := fun hu => k348 hu
    let p20 := fun hu => k301 hu p12
    let p21 := of_not_ne (fun hu => k15 hu p19 p20)
    let p22 := fun hu => k147 p21 hu
    let p23 := fun hu => k139 p14 hu
    let p24 := of_not_ne (fun hu => k60 p22 p23 hu)
    let p25 := fun hu => k278 hu p24
    let p26 := of_not_ne (fun hu => k51 p18 hu p25)
    let p27 := fun hu => k252 p26 hu
    let p28 := fun hu => k238 hu a5
    let p29 := of_not_ne (fun hu => k61 hu p27 p28)
    let p30 := fun hu => k259 p29 hu
    let p31 := fun hu => k350 hu
    let p32 := fun hu => k204 hu p24
    let p33 := of_not_ne (fun hu => k55 hu p31 p32)
    let p34 := fun hu => k213 p33 hu
    let p35 := fun hu => k330 p26 hu
    let p36 := of_not_ne (fun hu => k76 p34 p35 hu)
    let p37 := fun hu => k220 p36 hu
    let p38 := of_not_ne (fun hu => k77 p30 hu p37)
    let p39 := fun hu => k231 p38 hu
    let p40 := fun hu => k264 hu a5
    let p41 := of_not_ne (fun hu => k89 hu p39 p40)
    let p42 := fun hu => k313 hu p41
    let p43 := fun hu => k346 hu
    let p44 := fun hu => k193 hu p36
    let p45 := of_not_ne (fun hu => k11 hu p43 p44)
    let p46 := fun hu => k119 hu p45
    let p47 := fun hu => k257 hu p38
    let p48 := of_not_ne (fun hu => k9 p46 p47 hu)
    let p49 := fun hu => k247 p48 hu
    k45 p42 a1 p49
  have k388 : c 37 = 2 → c 38 ≠ 0 → c 23 ≠ 1 → c 43 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k220 a0 hu
    let p1 := of_not_ne (fun hu => k77 a1 hu p0)
    let p2 := fun hu => k231 p1 hu
    let p3 := of_not_ne (fun hu => k89 hu p2 a3)
    let p4 := fun hu => k313 hu p3
    let p5 := fun hu => k346 hu
    let p6 := fun hu => k193 hu a0
    let p7 := of_not_ne (fun hu => k11 hu p5 p6)
    let p8 := fun hu => k119 hu p7
    let p9 := fun hu => k257 hu p1
    let p10 := of_not_ne (fun hu => k9 p8 p9 hu)
    let p11 := fun hu => k247 p10 hu
    k45 p4 a2 p11
  have k389 : c 29 = 2 → c 37 ≠ 2 → c 25 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k350 hu
    let p1 := fun hu => k204 hu a0
    let p2 := of_not_ne (fun hu => k55 hu p0 p1)
    let p3 := fun hu => k213 p2 hu
    let p4 := fun hu => k278 hu a0
    let p5 := of_not_ne (fun hu => k51 a2 hu p4)
    let p6 := fun hu => k330 p5 hu
    k76 p3 p6 a1
  have k390 : c 30 = 0 → c 26 = 2 → c 32 ≠ 1 → c 23 ≠ 1 → c 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k259 a0 hu
    let p1 := fun hu => k388 hu p0 a3 a4
    let p2 := fun hu => k251 hu a0
    let p3 := fun hu => k389 hu p1 p2
    let p4 := fun hu => k378 hu p3 a2 p2
    let p5 := fun hu => k241 hu a1
    let p6 := of_not_ne (fun hu => k14 p4 hu p5)
    let p7 := fun hu => k348 hu
    let p8 := fun hu => k301 hu a1
    let p9 := of_not_ne (fun hu => k15 hu p7 p8)
    let p10 := fun hu => k147 p9 hu
    let p11 := of_not_ne (fun hu => k60 p10 hu p3)
    k139 p6 p11
  have k391 : c 26 = 2 → c 20 ≠ 2 → c 23 ≠ 1 → c 18 = 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k348 hu
    let p1 := fun hu => k301 hu a0
    let p2 := of_not_ne (fun hu => k15 hu p0 p1)
    let p3 := fun hu => k147 p2 hu
    let p4 := fun hu => k310 a3 hu
    let p5 := fun hu => k34 a3 hu
    let p6 := fun hu => k354 hu p4 p5 a1
    let p7 := fun hu => k264 hu a4
    let p8 := fun hu => k390 hu a0 p6 a2 p7
    let p9 := fun hu => k238 hu a4
    let p10 := of_not_ne (fun hu => k61 p8 hu p9)
    let p11 := fun hu => k260 p10 hu
    let p12 := of_not_ne (fun hu => k355 p4 p3 hu p5 a1 p11 p9)
    let p13 := fun hu => k116 hu p12
    let p14 := fun hu => k241 hu a0
    let p15 := of_not_ne (fun hu => k14 p13 hu p14)
    let p16 := fun hu => k139 p15 hu
    let p17 := fun hu => k154 hu p12
    let p18 := fun hu => k252 hu p10
    let p19 := of_not_ne (fun hu => k51 p17 p18 hu)
    let p20 := fun hu => k278 p19 hu
    k60 p3 p16 p20
  have k392 : c 40 = 1 → c 26 ≠ 2 → c 6 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k180 hu a0
    let p1 := of_not_ne (fun hu => k53 hu p0 a1)
    let p2 := fun hu => k321 p1 hu
    let p3 := fun hu => k349 hu
    let p4 := fun hu => k234 hu a0
    let p5 := of_not_ne (fun hu => k12 a2 p4 hu)
    let p6 := fun hu => k102 p5 hu
    k93 p2 p3 p6
  have k393 : c 23 ≠ 1 → c 18 = 0 → c 6 ≠ 0 → c 40 ≠ 2 → c 34 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k387 hu a0 a2 a3 a4 a5
    let p1 := fun hu => k391 hu p0 a0 a1 a5
    let p2 := fun hu => k392 hu p1 a2
    let p3 := of_not_ne (fun hu => k82 hu p2 a3)
    let p4 := fun hu => k285 hu p3
    let p5 := fun hu => k379 hu p4 p2 p1
    let p6 := fun hu => k323 a1 hu
    let p7 := of_not_ne (fun hu => k37 p6 hu p0)
    let p8 := fun hu => k292 p7 hu
    let p9 := fun hu => k380 hu p4 p8 p0
    let p10 := of_not_ne (fun hu => k14 hu p5 p9)
    let p11 := fun hu => k310 a1 hu
    let p12 := fun hu => k138 p10 hu
    let p13 := fun hu => k116 p10 hu
    let p14 := fun hu => k34 a1 hu
    let p15 := fun hu => k238 hu a5
    let p16 := of_not_ne (fun hu => k355 p11 p12 p13 p14 p0 hu p15)
    let p17 := fun hu => k260 hu p16
    let p18 := of_not_ne (fun hu => k61 hu p17 p15)
    let p19 := fun hu => k251 hu p18
    let p20 := of_not_ne (fun hu => k378 p10 hu p8 p19)
    let p21 := fun hu => k78 hu p16
    let p22 := fun hu => k264 hu a5
    let p23 := fun hu => k388 hu p21 a0 p22
    k389 p20 p23 p19
  have k394 : c 23 = 1 → c 15 ≠ 1 → c 39 ≠ 1 → c 43 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k314 a0 hu
    let p1 := of_not_ne (fun hu => k89 hu p0 a3)
    let p2 := fun hu => k111 hu p1
    let p3 := of_not_ne (fun hu => k381 a0 hu a2)
    let p4 := fun hu => k172 hu p3
    k29 p2 a1 p4
  have k395 : c 29 = 2 → c 25 ≠ 0 → c 23 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k278 hu a0
    let p1 := of_not_ne (fun hu => k51 a1 hu p0)
    let p2 := fun hu => k252 p1 hu
    let p3 := fun hu => k238 hu a3
    let p4 := of_not_ne (fun hu => k61 hu p2 p3)
    let p5 := of_not_ne (fun hu => k389 a0 hu a1)
    let p6 := fun hu => k264 hu a3
    let p7 := of_not_ne (fun hu => k388 p5 hu a2 p6)
    k259 p4 p7
  have k396 : c 32 = 1 → c 2 ≠ 0 → c 18 ≠ 0 → c 20 ≠ 2 → c 33 ≠ 0 → c 24 ≠ 1 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k292 hu a0
    let p1 := of_not_ne (fun hu => k37 hu p0 a3)
    let p2 := fun hu => k182 p1 hu
    let p3 := of_not_ne (fun hu => k48 p2 a5 hu)
    let p4 := fun hu => k267 hu p3
    let p5 := of_not_ne (fun hu => k5 a1 hu p4)
    let p6 := fun hu => k283 p5 hu
    let p7 := of_not_ne (fun hu => k354 a0 hu p6 a3)
    let p8 := fun hu => k318 hu p7
    let p9 := of_not_ne (fun hu => k40 p8 hu a6)
    let p10 := of_not_ne (fun hu => k33 a2 p6 hu)
    let p11 := fun hu => k343 p10 hu
    let p12 := of_not_ne (fun hu => k66 a4 hu p11)
    k99 p9 p12
  have k397 : c 25 ≠ 0 → c 8 = 0 → c 32 ≠ 1 → c 23 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k378 a1 hu a2 a0)
    k395 p0 a0 a3 a4
  have k398 : c 18 = 1 → c 2 ≠ 0 → c 20 ≠ 2 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k324 a0 hu
    let p1 := of_not_ne (fun hu => k37 hu p0 a2)
    let p2 := fun hu => k182 p1 hu
    let p3 := fun hu => k283 hu a0
    let p4 := of_not_ne (fun hu => k5 a1 p3 hu)
    let p5 := fun hu => k267 p4 hu
    k48 p2 a3 p5
  have k399 : c 2 ≠ 0 → c 18 ≠ 0 → c 20 ≠ 2 → c 6 ≠ 0 → c 40 ≠ 2 → c 33 ≠ 0 → c 23 ≠ 1 → c 24 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k398 hu a0 a2 a7
    let p1 := of_not_ne (fun hu => k33 a1 p0 hu)
    let p2 := fun hu => k343 p1 hu
    let p3 := of_not_ne (fun hu => k66 a5 hu p2)
    let p4 := fun hu => k99 hu p3
    let p5 := fun hu => k296 hu a8
    let p6 := of_not_ne (fun hu => k40 hu p4 p5)
    let p7 := fun hu => k318 p6 hu
    let p8 := fun hu => k312 p1 hu
    let p9 := of_not_ne (fun hu => k56 p7 hu p8)
    let p10 := fun hu => k106 p9 hu
    let p11 := fun hu => k238 hu a8
    let p12 := of_not_ne (fun hu => k61 hu p10 p11)
    let p13 := fun hu => k251 hu p12
    let p14 := fun hu => k396 hu a0 a1 a2 a5 a7 p5
    let p15 := fun hu => k397 p13 hu p14 a6 a8
    let p16 := fun hu => k264 hu a8
    let p17 := fun hu => k390 p12 hu p14 a6 p16
    let p18 := fun hu => k392 hu p17 a3
    let p19 := of_not_ne (fun hu => k82 hu p18 a4)
    let p20 := fun hu => k285 hu p19
    let p21 := fun hu => k379 hu p20 p18 p17
    let p22 := fun hu => k380 hu p20 p14 a2
    k14 p15 p21 p22
  have k400 : c 18 ≠ 1 → c 18 ≠ 0 → c 20 ≠ 2 → c 6 ≠ 0 → c 40 ≠ 2 → c 33 ≠ 0 → c 23 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k33 a1 a0 hu)
    let p1 := fun hu => k343 p0 hu
    let p2 := of_not_ne (fun hu => k66 a5 hu p1)
    let p3 := fun hu => k99 hu p2
    let p4 := fun hu => k296 hu a7
    let p5 := of_not_ne (fun hu => k40 hu p3 p4)
    let p6 := fun hu => k318 p5 hu
    let p7 := fun hu => k312 p0 hu
    let p8 := of_not_ne (fun hu => k56 p6 hu p7)
    let p9 := fun hu => k106 p8 hu
    let p10 := fun hu => k238 hu a7
    let p11 := of_not_ne (fun hu => k61 hu p9 p10)
    let p12 := fun hu => k251 hu p11
    let p13 := fun hu => k354 hu p6 a0 a2
    let p14 := fun hu => k397 p12 hu p13 a6 a7
    let p15 := fun hu => k264 hu a7
    let p16 := fun hu => k390 p11 hu p13 a6 p15
    let p17 := fun hu => k392 hu p16 a3
    let p18 := of_not_ne (fun hu => k82 hu p17 a4)
    let p19 := fun hu => k285 hu p18
    let p20 := fun hu => k379 hu p19 p17 p16
    let p21 := fun hu => k380 hu p19 p13 a2
    k14 p14 p20 p21
  have k401 : c 0 = 2 → c 10 ≠ 1 → c 12 ≠ 1 → c 36 ≠ 0 → c 47 = 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k216 hu a4
    let p1 := fun hu => k345 hu
    let p2 := fun hu => k289 hu a5
    let p3 := of_not_ne (fun hu => k72 p1 hu p2)
    let p4 := fun hu => k268 p3 hu
    let p5 := fun hu => k264 hu a6
    let p6 := fun hu => k394 hu p0 p4 p5
    let p7 := fun hu => k386 hu p3
    let p8 := fun hu => k385 hu p3
    let p9 := of_not_ne (fun hu => k62 p7 hu p8)
    let p10 := fun hu => k149 hu p9
    let p11 := fun hu => k129 hu a5
    let p12 := of_not_ne (fun hu => k4 hu p10 p11)
    let p13 := fun hu => k242 p12 hu
    let p14 := fun hu => k337 p9 hu
    let p15 := fun hu => k110 hu a5
    let p16 := of_not_ne (fun hu => k94 hu p14 p15)
    let p17 := fun hu => k144 hu p16
    let p18 := fun hu => k316 hu p3
    let p19 := of_not_ne (fun hu => k32 p17 p18 hu)
    let p20 := fun hu => k159 p19 hu
    let p21 := of_not_ne (fun hu => k44 p13 hu p20)
    let p22 := fun hu => k335 p21 hu
    let p23 := fun hu => k199 a0 hu
    let p24 := of_not_ne (fun hu => k16 hu a1 p23)
    let p25 := fun hu => k302 p24 hu
    let p26 := of_not_ne (fun hu => k23 p25 a2 hu)
    let p27 := fun hu => k191 p26 hu
    let p28 := of_not_ne (fun hu => k92 hu p22 p27)
    let p29 := fun hu => k194 hu p28
    let p30 := fun hu => k328 p26 hu
    let p31 := fun hu => k126 a0 hu
    let p32 := of_not_ne (fun hu => k73 a3 hu p31)
    let p33 := fun hu => k177 hu p32
    let p34 := fun hu => k393 p6 hu p29 p30 p33 a6
    let p35 := fun hu => k387 hu p6 p29 p30 p33 a6
    let p36 := fun hu => k297 p24 hu
    let p37 := fun hu => k152 hu a4
    let p38 := of_not_ne (fun hu => k399 hu p34 p35 p29 p30 p36 p6 p37 a6)
    let p39 := fun hu => k121 p38 hu
    let p40 := of_not_ne (fun hu => k400 hu p34 p35 p29 p30 p36 p6 a6)
    let p41 := fun hu => k342 p40 hu
    let p42 := of_not_ne (fun hu => k66 p36 p41 hu)
    let p43 := fun hu => k212 hu p42
    let p44 := of_not_ne (fun hu => k19 p39 hu p43)
    let p45 := fun hu => k136 p44 hu
    let p46 := fun hu => k173 p38 hu
    let p47 := of_not_ne (fun hu => k29 p46 p0 hu)
    let p48 := fun hu => k172 p47 hu
    let p49 := of_not_ne (fun hu => k86 hu p45 p48)
    let p50 := fun hu => k160 hu p49
    let p51 := fun hu => k273 p24 hu
    let p52 := fun hu => k280 p44 hu
    let p53 := of_not_ne (fun hu => k28 p51 p52 hu)
    let p54 := fun hu => k250 p53 hu
    k80 p50 p4 p54
  have k402 : c 12 = 0 → c 47 = 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k349 hu
    let p1 := fun hu => k189 a0 hu
    let p2 := fun hu => k345 hu
    let p3 := fun hu => k289 hu a2
    let p4 := of_not_ne (fun hu => k72 p2 hu p3)
    let p5 := fun hu => k386 hu p4
    let p6 := fun hu => k385 hu p4
    let p7 := of_not_ne (fun hu => k62 p5 hu p6)
    let p8 := fun hu => k149 hu p7
    let p9 := fun hu => k129 hu a2
    let p10 := of_not_ne (fun hu => k4 hu p8 p9)
    let p11 := fun hu => k242 p10 hu
    let p12 := fun hu => k337 p7 hu
    let p13 := fun hu => k110 hu a2
    let p14 := of_not_ne (fun hu => k94 hu p12 p13)
    let p15 := fun hu => k144 hu p14
    let p16 := fun hu => k316 hu p4
    let p17 := of_not_ne (fun hu => k32 p15 p16 hu)
    let p18 := fun hu => k159 p17 hu
    let p19 := of_not_ne (fun hu => k44 p11 hu p18)
    let p20 := fun hu => k335 p19 hu
    let p21 := of_not_ne (fun hu => k92 p1 p20 hu)
    let p22 := fun hu => k268 p4 hu
    let p23 := of_not_ne (fun hu => k383 p21 hu a1 p22 a3)
    let p24 := fun hu => k322 p23 hu
    let p25 := of_not_ne (fun hu => k93 hu p0 p24)
    let p26 := fun hu => k101 hu p25
    let p27 := fun hu => k326 a0 hu
    let p28 := fun hu => k181 p23 hu
    let p29 := of_not_ne (fun hu => k82 p27 hu p28)
    let p30 := fun hu => k234 hu p29
    let p31 := fun hu => k196 hu p21
    k12 p26 p30 p31
  have k403 : c 14 = 2 → c 41 ≠ 2 → c 11 ≠ 0 → c 39 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k250 a0 hu
    let p1 := of_not_ne (fun hu => k80 hu a3 p0)
    let p2 := fun hu => k160 p1 hu
    let p3 := fun hu => k281 hu a0
    let p4 := of_not_ne (fun hu => k19 a2 hu p3)
    let p5 := fun hu => k136 p4 hu
    k86 p2 p5 a1
  have k404 : c 10 ≠ 1 → c 12 ≠ 1 → c 36 ≠ 0 → c 47 = 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k222 hu a3
    let p1 := fun hu => k401 hu a0 a1 a2 a3 a4 a5
    let p2 := of_not_ne (fun hu => k2 hu p0 p1)
    let p3 := fun hu => k197 p2 hu
    let p4 := fun hu => k402 hu a3 a4 a5
    let p5 := of_not_ne (fun hu => k23 p4 a1 hu)
    let p6 := fun hu => k304 hu p5
    k16 p3 a0 p6
  have k405 : c 2 = 0 → c 14 = 2 → c 15 ≠ 1 → c 39 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k173 a0 hu
    let p1 := of_not_ne (fun hu => k29 p0 a2 hu)
    let p2 := fun hu => k121 a0 hu
    let p3 := of_not_ne (fun hu => k403 a1 hu p2 a3)
    k172 p1 p3
  have k406 : c 12 ≠ 1 → c 36 ≠ 0 → c 47 = 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k345 hu
    let p1 := fun hu => k289 hu a3
    let p2 := of_not_ne (fun hu => k72 p0 hu p1)
    let p3 := fun hu => k386 hu p2
    let p4 := fun hu => k385 hu p2
    let p5 := of_not_ne (fun hu => k62 p3 hu p4)
    let p6 := fun hu => k149 hu p5
    let p7 := fun hu => k129 hu a3
    let p8 := of_not_ne (fun hu => k4 hu p6 p7)
    let p9 := fun hu => k242 p8 hu
    let p10 := fun hu => k337 p5 hu
    let p11 := fun hu => k110 hu a3
    let p12 := of_not_ne (fun hu => k94 hu p10 p11)
    let p13 := fun hu => k144 hu p12
    let p14 := fun hu => k316 hu p2
    let p15 := of_not_ne (fun hu => k32 p13 p14 hu)
    let p16 := fun hu => k159 p15 hu
    let p17 := of_not_ne (fun hu => k44 p9 hu p16)
    let p18 := fun hu => k335 p17 hu
    let p19 := fun hu => k402 hu a2 a3 a4
    let p20 := of_not_ne (fun hu => k23 p19 a0 hu)
    let p21 := fun hu => k191 p20 hu
    let p22 := of_not_ne (fun hu => k92 hu p18 p21)
    let p23 := fun hu => k186 hu p22
    let p24 := of_not_ne (fun hu => k404 hu a0 a1 a2 a3 a4)
    let p25 := fun hu => k274 p24 hu
    let p26 := of_not_ne (fun hu => k28 p23 p25 hu)
    let p27 := fun hu => k216 hu a2
    let p28 := fun hu => k268 p2 hu
    let p29 := fun hu => k405 hu p26 p27 p28
    let p30 := fun hu => k264 hu a4
    let p31 := fun hu => k394 hu p27 p28 p30
    let p32 := fun hu => k194 hu p22
    let p33 := fun hu => k328 p20 hu
    let p34 := fun hu => k166 p20 hu
    let p35 := of_not_ne (fun hu => k73 a1 hu p34)
    let p36 := fun hu => k177 hu p35
    let p37 := fun hu => k393 p31 hu p32 p33 p36 a4
    let p38 := fun hu => k387 hu p31 p32 p33 p36 a4
    let p39 := fun hu => k152 hu a2
    let p40 := fun hu => k398 hu p29 p38 p39
    let p41 := of_not_ne (fun hu => k33 p37 p40 hu)
    let p42 := fun hu => k284 hu p41
    let p43 := of_not_ne (fun hu => k5 p29 hu p42)
    let p44 := of_not_ne (fun hu => k399 p29 p37 p38 p32 p33 hu p31 p39 a4)
    let p45 := fun hu => k210 hu p44
    let p46 := fun hu => k281 hu p26
    let p47 := of_not_ne (fun hu => k19 p45 hu p46)
    k122 p43 p47
  have k407 : c 14 = 0 → c 34 ≠ 2 → c 18 ≠ 0 → c 11 ≠ 0 → c 40 ≠ 1 → c 12 ≠ 2 → c 36 ≠ 0 → c 47 = 1 → c 39 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k375 a0 a5 hu a7 a8 a9)
    let p1 := fun hu => k181 p0 hu
    let p2 := of_not_ne (fun hu => k82 hu a4 p1)
    let p3 := fun hu => k285 hu p2
    let p4 := fun hu => k248 a0 hu
    let p5 := of_not_ne (fun hu => k80 p4 a8 hu)
    let p6 := fun hu => k162 p5 hu
    let p7 := fun hu => k216 hu a7
    let p8 := fun hu => k370 hu p6 a3 p7
    let p9 := fun hu => k152 hu a7
    let p10 := fun hu => k361 hu a2 p8 p9
    let p11 := fun hu => k363 hu p10 a6 p9
    k70 p3 p11 a1
  have k408 : c 36 ≠ 0 → c 47 = 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k406 hu a0 a1 a2 a3)
    let p1 := fun hu => k222 hu a1
    let p2 := fun hu => k296 hu a3
    let p3 := of_not_ne (fun hu => k384 p0 hu a0 p1 p2)
    let p4 := fun hu => k341 hu p3
    let p5 := fun hu => k210 hu p3
    let p6 := fun hu => k165 p0 hu
    let p7 := of_not_ne (fun hu => k73 a0 p6 hu)
    let p8 := fun hu => k178 hu p7
    let p9 := fun hu => k327 p0 hu
    let p10 := fun hu => k26 p0 hu
    let p11 := fun hu => k345 hu
    let p12 := fun hu => k289 hu a2
    let p13 := of_not_ne (fun hu => k72 p11 hu p12)
    let p14 := fun hu => k268 p13 hu
    let p15 := fun hu => k407 hu p8 p4 p5 p9 p10 a0 a1 p14 a3
    let p16 := fun hu => k297 hu p3
    let p17 := fun hu => k303 hu p0
    let p18 := of_not_ne (fun hu => k16 p16 p17 hu)
    let p19 := fun hu => k275 p18 hu
    let p20 := of_not_ne (fun hu => k28 p15 hu p19)
    let p21 := fun hu => k280 hu p20
    let p22 := of_not_ne (fun hu => k19 p5 p21 hu)
    let p23 := fun hu => k123 hu p22
    let p24 := fun hu => k152 hu a1
    let p25 := fun hu => k361 hu p4 p23 p24
    let p26 := fun hu => k363 hu p25 a0 p24
    let p27 := of_not_ne (fun hu => k70 hu p26 p8)
    let p28 := fun hu => k285 p27 hu
    let p29 := fun hu => k98 hu p3
    let p30 := of_not_ne (fun hu => k40 p29 hu p2)
    let p31 := fun hu => k68 p3 hu
    let p32 := fun hu => k238 hu a3
    let p33 := of_not_ne (fun hu => k366 p30 p31 p23 p17 p10 hu a1 p32)
    let p34 := fun hu => k181 p33 hu
    k82 p28 p9 p34
  have k409 : c 6 ≠ 0 → c 40 ≠ 2 → c 33 ≠ 0 → c 18 ≠ 1 → c 49 = 2 → c 20 ≠ 2 → c 23 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k400 a3 hu a5 a0 a1 a2 a6 a4)
    let p1 := fun hu => k323 p0 hu
    let p2 := of_not_ne (fun hu => k37 p1 hu a5)
    let p3 := of_not_ne (fun hu => k393 a6 p0 a0 a1 hu a4)
    k142 p2 p3
  have k410 : c 40 ≠ 2 → c 40 ≠ 1 → c 18 ≠ 1 → c 33 ≠ 0 → c 20 ≠ 2 → c 23 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k82 hu a1 a0)
    let p1 := fun hu => k233 hu p0
    k409 p1 a0 a3 a2 a6 a4 a5
  have k411 : c 12 = 1 → c 33 = 1 → c 33 ≠ 0 → c 14 = 1 → c 20 ≠ 2 → c 34 ≠ 0 → c 23 ≠ 1 → c 47 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k327 a0 hu
    let p1 := fun hu => k342 hu a1
    let p2 := of_not_ne (fun hu => k410 hu p0 p1 a2 a4 a6 a8)
    let p3 := fun hu => k181 hu p2
    let p4 := fun hu => k379 hu a5 p0 p3
    let p5 := fun hu => k99 hu a1
    let p6 := fun hu => k296 hu a8
    let p7 := of_not_ne (fun hu => k40 hu p5 p6)
    let p8 := fun hu => k318 p7 hu
    let p9 := fun hu => k354 hu p8 p1 a4
    let p10 := fun hu => k380 hu a5 p9 a4
    let p11 := of_not_ne (fun hu => k14 hu p4 p10)
    let p12 := of_not_ne (fun hu => k397 hu p11 p9 a6 a8)
    let p13 := fun hu => k26 a0 hu
    let p14 := of_not_ne (fun hu => k367 a3 hu p13 p3 a7 a8)
    let p15 := fun hu => k260 hu p14
    let p16 := fun hu => k238 hu a8
    let p17 := of_not_ne (fun hu => k61 hu p15 p16)
    k251 p12 p17
  have k412 : c 33 = 1 → c 33 ≠ 0 → c 14 = 1 → c 20 ≠ 2 → c 34 ≠ 0 → c 12 ≠ 0 → c 23 ≠ 1 → c 47 = 1 → c 44 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k411 hu a0 a1 a2 a3 a4 a6 a7 a9
    let p1 := of_not_ne (fun hu => k23 a5 p0 hu)
    let p2 := fun hu => k328 p1 hu
    let p3 := fun hu => k342 hu a0
    let p4 := of_not_ne (fun hu => k409 hu p2 a1 p3 a9 a3 a6)
    let p5 := fun hu => k191 p1 hu
    let p6 := of_not_ne (fun hu => k92 hu a8 p5)
    k194 p4 p6
  have k413 : c 14 = 1 → c 47 = 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k216 hu a1
    let p1 := fun hu => k249 a0 hu
    let p2 := fun hu => k264 hu a3
    let p3 := fun hu => k394 hu p0 p1 p2
    let p4 := fun hu => k280 hu a0
    let p5 := fun hu => k274 hu a0
    let p6 := of_not_ne (fun hu => k408 hu a1 a2 a3)
    let p7 := fun hu => k124 hu p6
    let p8 := fun hu => k222 hu a1
    let p9 := of_not_ne (fun hu => k2 p7 p8 hu)
    let p10 := fun hu => k199 p9 hu
    let p11 := of_not_ne (fun hu => k16 hu p5 p10)
    let p12 := fun hu => k297 p11 hu
    let p13 := fun hu => k332 hu p6
    let p14 := fun hu => k152 hu a1
    let p15 := of_not_ne (fun hu => k48 p13 p14 hu)
    let p16 := fun hu => k184 hu p15
    let p17 := fun hu => k176 hu p6
    let p18 := fun hu => k402 hu a1 a2 a3
    let p19 := fun hu => k187 a0 hu
    let p20 := fun hu => k412 hu p12 a0 p16 p17 p18 p3 a1 p19 a3
    let p21 := of_not_ne (fun hu => k66 p12 p20 hu)
    let p22 := fun hu => k212 hu p21
    let p23 := of_not_ne (fun hu => k19 hu p4 p22)
    let p24 := fun hu => k121 hu p23
    let p25 := fun hu => k398 hu p24 p16 p14
    let p26 := fun hu => k343 hu p21
    let p27 := of_not_ne (fun hu => k33 hu p25 p26)
    let p28 := fun hu => k391 hu p16 p3 p27 a3
    let p29 := fun hu => k383 hu p28 a1 p1 a3
    let p30 := of_not_ne (fun hu => k92 hu p19 p29)
    let p31 := fun hu => k194 hu p30
    let p32 := fun hu => k323 p27 hu
    let p33 := of_not_ne (fun hu => k37 p32 hu p16)
    let p34 := fun hu => k142 p33 hu
    let p35 := of_not_ne (fun hu => k70 p17 p34 hu)
    let p36 := fun hu => k287 p35 hu
    k393 p3 p27 p31 p36 p34 a3
  have k414 : c 14 = 0 → c 36 = 0 → c 0 ≠ 1 → c 44 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k273 hu a0
    let p1 := of_not_ne (fun hu => k373 a1 p0 hu a2)
    let p2 := fun hu => k186 a0 hu
    let p3 := of_not_ne (fun hu => k92 p2 a3 hu)
    k191 p1 p3
  have k415 : c 47 = 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k408 hu a0 a1 a2)
    let p1 := fun hu => k176 hu p0
    let p2 := fun hu => k345 hu
    let p3 := fun hu => k289 hu a1
    let p4 := of_not_ne (fun hu => k72 p2 hu p3)
    let p5 := fun hu => k386 hu p4
    let p6 := fun hu => k385 hu p4
    let p7 := of_not_ne (fun hu => k62 p5 hu p6)
    let p8 := fun hu => k149 hu p7
    let p9 := fun hu => k129 hu a1
    let p10 := of_not_ne (fun hu => k4 hu p8 p9)
    let p11 := fun hu => k242 p10 hu
    let p12 := fun hu => k337 p7 hu
    let p13 := fun hu => k110 hu a1
    let p14 := of_not_ne (fun hu => k94 hu p12 p13)
    let p15 := fun hu => k144 hu p14
    let p16 := fun hu => k316 hu p4
    let p17 := of_not_ne (fun hu => k32 p15 p16 hu)
    let p18 := fun hu => k159 p17 hu
    let p19 := of_not_ne (fun hu => k44 p11 hu p18)
    let p20 := fun hu => k335 p19 hu
    let p21 := fun hu => k222 hu a0
    let p22 := fun hu => k414 hu p0 p21 p20
    let p23 := fun hu => k413 hu a0 a1 a2
    let p24 := of_not_ne (fun hu => k28 p22 p23 hu)
    let p25 := fun hu => k188 p24 hu
    let p26 := of_not_ne (fun hu => k92 hu p20 p25)
    let p27 := fun hu => k194 hu p26
    let p28 := fun hu => k216 hu a0
    let p29 := fun hu => k268 p4 hu
    let p30 := fun hu => k405 hu p24 p28 p29
    let p31 := fun hu => k332 hu p0
    let p32 := fun hu => k152 hu a0
    let p33 := of_not_ne (fun hu => k48 p31 p32 hu)
    let p34 := fun hu => k267 hu p33
    let p35 := of_not_ne (fun hu => k5 p30 hu p34)
    let p36 := fun hu => k122 p35 hu
    let p37 := fun hu => k281 hu p24
    let p38 := of_not_ne (fun hu => k19 hu p36 p37)
    let p39 := fun hu => k210 p38 hu
    let p40 := fun hu => k283 p35 hu
    let p41 := fun hu => k184 hu p33
    let p42 := fun hu => k264 hu a2
    let p43 := fun hu => k394 hu p28 p29 p42
    let p44 := of_not_ne (fun hu => k409 p27 hu p39 p40 a2 p41 p43)
    let p45 := fun hu => k287 hu p44
    let p46 := of_not_ne (fun hu => k70 p1 hu p45)
    let p47 := fun hu => k142 hu p46
    let p48 := of_not_ne (fun hu => k37 hu p47 p41)
    let p49 := fun hu => k323 hu p48
    let p50 := of_not_ne (fun hu => k33 p49 p40 hu)
    let p51 := fun hu => k343 p50 hu
    let p52 := of_not_ne (fun hu => k353 p46 p40 p41 p39 hu a2)
    let p53 := fun hu => k260 hu p52
    let p54 := fun hu => k238 hu a2
    let p55 := of_not_ne (fun hu => k61 hu p53 p54)
    let p56 := fun hu => k251 hu p55
    let p57 := fun hu => k105 hu p55
    let p58 := fun hu => k328 hu p44
    let p59 := of_not_ne (fun hu => k373 p0 hu p58 p21)
    let p60 := fun hu => k17 p59 hu
    let p61 := fun hu => k181 hu p44
    let p62 := of_not_ne (fun hu => k382 p51 hu p34 p56 p57 p60 p58 p61 a0 a2)
    let p63 := fun hu => k78 hu p52
    let p64 := fun hu => k388 hu p63 p43 p42
    k389 p62 p64 p56
  have k416 : c 18 ≠ 1 → c 23 ≠ 1 → c 20 ≠ 2 → c 34 = 1 → c 8 ≠ 1 → c 33 ≠ 0 → c 34 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k353 a3 a0 a2 a5 hu a7)
    let p1 := fun hu => k260 hu p0
    let p2 := fun hu => k238 hu a7
    let p3 := of_not_ne (fun hu => k61 hu p1 p2)
    let p4 := fun hu => k251 hu p3
    let p5 := fun hu => k105 hu p3
    let p6 := fun hu => k354 hu p5 a0 a2
    let p7 := fun hu => k397 p4 hu p6 a1 a7
    let p8 := fun hu => k380 hu a6 p6 a2
    k14 p7 a4 p8
  have k417 : c 15 ≠ 1 → c 2 ≠ 1 → c 14 = 2 → c 15 ≠ 0 → c 39 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k405 hu a2 a0 a4
    let p1 := of_not_ne (fun hu => k29 a3 a0 hu)
    let p2 := fun hu => k175 hu p1
    k5 p0 a1 p2
  have k418 : c 23 ≠ 1 → c 20 ≠ 2 → c 34 = 1 → c 8 ≠ 1 → c 33 ≠ 0 → c 34 ≠ 0 → c 14 = 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k416 hu a0 a1 a2 a3 a4 a5 a8)
    let p1 := fun hu => k283 hu p0
    let p2 := fun hu => k415 hu a7 a8
    let p3 := fun hu => k169 hu a8
    let p4 := of_not_ne (fun hu => k95 hu p2 p3)
    let p5 := fun hu => k215 hu p4
    let p6 := fun hu => k345 hu
    let p7 := fun hu => k289 hu a7
    let p8 := of_not_ne (fun hu => k72 p6 hu p7)
    let p9 := fun hu => k268 p8 hu
    let p10 := of_not_ne (fun hu => k417 hu p1 a6 p5 p9)
    let p11 := fun hu => k112 p10 hu
    let p12 := fun hu => k264 hu a8
    let p13 := of_not_ne (fun hu => k89 hu p11 p12)
    let p14 := fun hu => k313 hu p13
    let p15 := fun hu => k250 a6 hu
    let p16 := of_not_ne (fun hu => k80 hu p9 p15)
    let p17 := fun hu => k160 p16 hu
    let p18 := fun hu => k171 p10 hu
    let p19 := of_not_ne (fun hu => k86 p17 p18 hu)
    let p20 := fun hu => k202 hu p19
    k45 p14 a0 p20
  have k419 : c 20 ≠ 2 → c 34 = 1 → c 8 ≠ 1 → c 33 ≠ 0 → c 34 ≠ 0 → c 14 = 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k418 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p1 := fun hu => k345 hu
    let p2 := fun hu => k289 hu a6
    let p3 := of_not_ne (fun hu => k72 p1 hu p2)
    let p4 := fun hu => k268 p3 hu
    let p5 := fun hu => k264 hu a7
    let p6 := of_not_ne (fun hu => k394 p0 hu p4 p5)
    let p7 := fun hu => k174 hu p6
    let p8 := fun hu => k142 hu a1
    let p9 := of_not_ne (fun hu => k37 hu p8 a0)
    let p10 := fun hu => k323 hu p9
    let p11 := fun hu => k314 p0 hu
    let p12 := of_not_ne (fun hu => k89 hu p11 p5)
    let p13 := fun hu => k230 hu p12
    let p14 := fun hu => k344 hu
    let p15 := fun hu => k351 hu
    let p16 := fun hu => k205 p0 hu
    let p17 := of_not_ne (fun hu => k88 p15 p16 hu)
    let p18 := fun hu => k185 hu p17
    let p19 := of_not_ne (fun hu => k31 hu p14 p18)
    let p20 := fun hu => k163 hu p19
    let p21 := fun hu => k246 hu p0
    let p22 := of_not_ne (fun hu => k9 p20 p21 hu)
    let p23 := fun hu => k258 p22 hu
    let p24 := of_not_ne (fun hu => k77 p13 hu p23)
    let p25 := fun hu => k260 hu p24
    let p26 := fun hu => k238 hu a7
    let p27 := of_not_ne (fun hu => k61 hu p25 p26)
    let p28 := fun hu => k105 hu p27
    let p29 := fun hu => k291 p9 hu
    let p30 := fun hu => k251 hu p27
    let p31 := fun hu => k346 hu
    let p32 := fun hu => k120 p22 hu
    let p33 := of_not_ne (fun hu => k11 hu p31 p32)
    let p34 := fun hu => k192 p33 hu
    let p35 := fun hu => k219 hu p24
    let p36 := of_not_ne (fun hu => k76 p34 p35 hu)
    let p37 := fun hu => k331 hu p36
    let p38 := of_not_ne (fun hu => k51 p30 hu p37)
    let p39 := fun hu => k155 p38 hu
    let p40 := of_not_ne (fun hu => k63 p29 p39 hu)
    let p41 := fun hu => k307 hu p40
    let p42 := of_not_ne (fun hu => k56 p28 hu p41)
    let p43 := fun hu => k311 hu p42
    let p44 := of_not_ne (fun hu => k33 p10 p43 hu)
    let p45 := fun hu => k284 hu p44
    let p46 := of_not_ne (fun hu => k5 hu p7 p45)
    let p47 := fun hu => k121 p46 hu
    let p48 := fun hu => k343 p44 hu
    let p49 := of_not_ne (fun hu => k66 a3 hu p48)
    let p50 := fun hu => k211 hu p49
    let p51 := fun hu => k281 hu a5
    k19 p47 p50 p51
  have k420 : c 40 = 2 → c 12 = 1 → c 34 ≠ 0 → c 14 = 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k415 hu a4 a5
    let p1 := fun hu => k169 hu a5
    let p2 := of_not_ne (fun hu => k95 hu p0 p1)
    let p3 := fun hu => k151 hu p2
    let p4 := fun hu => k287 hu a0
    let p5 := of_not_ne (fun hu => k70 a2 hu p4)
    let p6 := fun hu => k85 hu a0
    let p7 := fun hu => k181 hu a0
    let p8 := fun hu => k379 hu a2 p6 p7
    let p9 := fun hu => k303 hu a1
    let p10 := fun hu => k275 hu a3
    let p11 := of_not_ne (fun hu => k16 hu p9 p10)
    let p12 := fun hu => k297 p11 hu
    let p13 := of_not_ne (fun hu => k419 hu p5 p8 p12 a2 a3 a4 a5)
    let p14 := fun hu => k184 p13 hu
    let p15 := of_not_ne (fun hu => k48 p3 hu p14)
    let p16 := fun hu => k266 hu p15
    let p17 := fun hu => k215 hu p2
    let p18 := fun hu => k345 hu
    let p19 := fun hu => k289 hu a4
    let p20 := of_not_ne (fun hu => k72 p18 hu p19)
    let p21 := fun hu => k268 p20 hu
    let p22 := of_not_ne (fun hu => k417 hu p16 a3 p17 p21)
    let p23 := fun hu => k112 p22 hu
    let p24 := fun hu => k264 hu a5
    let p25 := of_not_ne (fun hu => k89 hu p23 p24)
    let p26 := fun hu => k230 hu p25
    let p27 := fun hu => k344 hu
    let p28 := fun hu => k351 hu
    let p29 := fun hu => k313 hu p25
    let p30 := fun hu => k250 a3 hu
    let p31 := of_not_ne (fun hu => k80 hu p21 p30)
    let p32 := fun hu => k160 p31 hu
    let p33 := fun hu => k171 p22 hu
    let p34 := of_not_ne (fun hu => k86 p32 p33 hu)
    let p35 := fun hu => k202 hu p34
    let p36 := of_not_ne (fun hu => k45 p29 hu p35)
    let p37 := fun hu => k205 p36 hu
    let p38 := of_not_ne (fun hu => k88 p28 p37 hu)
    let p39 := fun hu => k185 hu p38
    let p40 := of_not_ne (fun hu => k31 hu p27 p39)
    let p41 := fun hu => k163 hu p40
    let p42 := fun hu => k246 hu p36
    let p43 := of_not_ne (fun hu => k9 p41 p42 hu)
    let p44 := fun hu => k258 p43 hu
    let p45 := of_not_ne (fun hu => k77 p26 hu p44)
    let p46 := fun hu => k260 hu p45
    let p47 := fun hu => k238 hu a5
    let p48 := of_not_ne (fun hu => k61 hu p46 p47)
    let p49 := fun hu => k251 hu p48
    let p50 := fun hu => k346 hu
    let p51 := fun hu => k120 p43 hu
    let p52 := of_not_ne (fun hu => k11 hu p50 p51)
    let p53 := fun hu => k192 p52 hu
    let p54 := fun hu => k219 hu p45
    let p55 := of_not_ne (fun hu => k76 p53 p54 hu)
    let p56 := fun hu => k331 hu p55
    let p57 := of_not_ne (fun hu => k51 p49 hu p56)
    let p58 := fun hu => k155 p57 hu
    let p59 := fun hu => k293 p13 hu
    let p60 := of_not_ne (fun hu => k63 hu p58 p59)
    let p61 := fun hu => k116 hu p60
    let p62 := fun hu => k350 hu
    let p63 := fun hu => k214 hu p55
    let p64 := of_not_ne (fun hu => k55 hu p62 p63)
    let p65 := fun hu => k203 p64 hu
    let p66 := fun hu => k277 p57 hu
    let p67 := of_not_ne (fun hu => k60 p65 p66 hu)
    let p68 := fun hu => k140 hu p67
    k14 p61 p8 p68
  have k421 : c 20 = 2 → c 8 ≠ 2 → c 32 ≠ 1 → c 34 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k293 a0 hu
    let p1 := of_not_ne (fun hu => k63 hu a2 p0)
    let p2 := fun hu => k116 hu p1
    let p3 := fun hu => k143 a0 hu
    let p4 := of_not_ne (fun hu => k70 a3 hu p3)
    let p5 := fun hu => k228 hu p4
    k14 p2 p5 a1
  have k422 : c 18 = 2 → c 2 ≠ 1 → c 33 ≠ 0 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k284 hu a0
    let p1 := of_not_ne (fun hu => k5 hu a1 p0)
    let p2 := fun hu => k121 p1 hu
    let p3 := fun hu => k343 a0 hu
    let p4 := of_not_ne (fun hu => k66 a2 hu p3)
    let p5 := fun hu => k211 hu p4
    k19 p2 p5 a3
  have k423 : c 18 = 0 → c 20 ≠ 2 → c 2 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k323 a0 hu
    let p1 := of_not_ne (fun hu => k37 p0 hu a1)
    let p2 := fun hu => k183 p1 hu
    let p3 := fun hu => k282 hu a0
    let p4 := of_not_ne (fun hu => k5 p3 a2 hu)
    let p5 := fun hu => k267 p4 hu
    k48 a3 p2 p5
  have k424 : c 15 = 1 → c 33 ≠ 0 → c 34 ≠ 0 → c 41 ≠ 0 → c 11 ≠ 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k350 hu
    let p1 := fun hu => k346 hu
    let p2 := fun hu => k344 hu
    let p3 := fun hu => k351 hu
    let p4 := fun hu => k112 a0 hu
    let p5 := fun hu => k264 hu a6
    let p6 := of_not_ne (fun hu => k89 hu p4 p5)
    let p7 := fun hu => k313 hu p6
    let p8 := fun hu => k171 a0 hu
    let p9 := of_not_ne (fun hu => k86 a3 p8 hu)
    let p10 := fun hu => k202 hu p9
    let p11 := of_not_ne (fun hu => k45 p7 hu p10)
    let p12 := fun hu => k205 p11 hu
    let p13 := of_not_ne (fun hu => k88 p3 p12 hu)
    let p14 := fun hu => k185 hu p13
    let p15 := of_not_ne (fun hu => k31 hu p2 p14)
    let p16 := fun hu => k163 hu p15
    let p17 := fun hu => k246 hu p11
    let p18 := of_not_ne (fun hu => k9 p16 p17 hu)
    let p19 := fun hu => k120 p18 hu
    let p20 := of_not_ne (fun hu => k11 hu p1 p19)
    let p21 := fun hu => k192 p20 hu
    let p22 := fun hu => k230 hu p6
    let p23 := fun hu => k258 p18 hu
    let p24 := of_not_ne (fun hu => k77 p22 hu p23)
    let p25 := fun hu => k219 hu p24
    let p26 := of_not_ne (fun hu => k76 p21 p25 hu)
    let p27 := fun hu => k214 hu p26
    let p28 := of_not_ne (fun hu => k55 hu p0 p27)
    let p29 := fun hu => k203 p28 hu
    let p30 := fun hu => k260 hu p24
    let p31 := fun hu => k238 hu a6
    let p32 := of_not_ne (fun hu => k61 hu p30 p31)
    let p33 := fun hu => k251 hu p32
    let p34 := fun hu => k331 hu p26
    let p35 := of_not_ne (fun hu => k51 p33 hu p34)
    let p36 := fun hu => k277 p35 hu
    let p37 := of_not_ne (fun hu => k60 p29 p36 hu)
    let p38 := fun hu => k140 hu p37
    let p39 := fun hu => k155 p35 hu
    let p40 := fun hu => k421 hu p38 p39 a2
    let p41 := fun hu => k174 hu a0
    let p42 := fun hu => k423 hu p40 p41 a5
    let p43 := fun hu => k422 hu p41 a1 a4
    let p44 := of_not_ne (fun hu => k33 p42 hu p43)
    let p45 := fun hu => k324 p44 hu
    let p46 := of_not_ne (fun hu => k37 hu p45 p40)
    let p47 := fun hu => k291 p46 hu
    let p48 := fun hu => k105 hu p32
    let p49 := fun hu => k311 p44 hu
    let p50 := of_not_ne (fun hu => k56 p48 p49 hu)
    let p51 := fun hu => k307 p50 hu
    k63 p47 p39 p51
  have k425 : c 12 = 1 → c 34 ≠ 0 → c 14 = 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k190 a0 hu
    let p1 := fun hu => k188 a2 hu
    let p2 := of_not_ne (fun hu => k92 hu p0 p1)
    let p3 := fun hu => k194 hu p2
    let p4 := fun hu => k420 hu a0 a1 a2 a3 a4
    let p5 := fun hu => k303 hu a0
    let p6 := fun hu => k275 hu a2
    let p7 := of_not_ne (fun hu => k16 hu p5 p6)
    let p8 := fun hu => k297 p7 hu
    let p9 := fun hu => k345 hu
    let p10 := fun hu => k289 hu a3
    let p11 := of_not_ne (fun hu => k72 p9 hu p10)
    let p12 := fun hu => k268 p11 hu
    let p13 := fun hu => k250 a2 hu
    let p14 := of_not_ne (fun hu => k80 hu p12 p13)
    let p15 := fun hu => k160 p14 hu
    let p16 := fun hu => k281 hu a2
    let p17 := fun hu => k415 hu a3 a4
    let p18 := fun hu => k169 hu a4
    let p19 := of_not_ne (fun hu => k95 hu p17 p18)
    let p20 := fun hu => k151 hu p19
    let p21 := fun hu => k424 hu p8 a1 p15 p16 p20 a4
    let p22 := fun hu => k215 hu p19
    let p23 := of_not_ne (fun hu => k417 p21 hu a2 p22 p12)
    let p24 := fun hu => k283 p23 hu
    let p25 := of_not_ne (fun hu => k29 p22 p21 hu)
    let p26 := fun hu => k172 p25 hu
    let p27 := fun hu => k381 hu p26 p12
    let p28 := of_not_ne (fun hu => k409 p3 p4 p8 p24 a4 hu p27)
    let p29 := fun hu => k266 p23 hu
    let p30 := of_not_ne (fun hu => k48 p20 p29 hu)
    k184 p28 p30
  have k426 : c 15 ≠ 1 → c 40 ≠ 2 → c 14 = 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k345 hu
    let p1 := fun hu => k289 hu a3
    let p2 := of_not_ne (fun hu => k72 p0 hu p1)
    let p3 := fun hu => k386 hu p2
    let p4 := fun hu => k385 hu p2
    let p5 := of_not_ne (fun hu => k62 p3 hu p4)
    let p6 := fun hu => k149 hu p5
    let p7 := fun hu => k129 hu a3
    let p8 := of_not_ne (fun hu => k4 hu p6 p7)
    let p9 := fun hu => k242 p8 hu
    let p10 := fun hu => k337 p5 hu
    let p11 := fun hu => k110 hu a3
    let p12 := of_not_ne (fun hu => k94 hu p10 p11)
    let p13 := fun hu => k144 hu p12
    let p14 := fun hu => k316 hu p2
    let p15 := of_not_ne (fun hu => k32 p13 p14 hu)
    let p16 := fun hu => k159 p15 hu
    let p17 := of_not_ne (fun hu => k44 p9 hu p16)
    let p18 := fun hu => k415 hu a3 a4
    let p19 := fun hu => k169 hu a4
    let p20 := of_not_ne (fun hu => k95 hu p18 p19)
    let p21 := fun hu => k215 hu p20
    let p22 := of_not_ne (fun hu => k29 p21 a0 hu)
    let p23 := fun hu => k172 p22 hu
    let p24 := fun hu => k268 p2 hu
    let p25 := of_not_ne (fun hu => k403 a2 p23 hu p24)
    let p26 := fun hu => k210 p25 hu
    let p27 := of_not_ne (fun hu => k417 a0 hu a2 p21 p24)
    let p28 := fun hu => k283 p27 hu
    let p29 := fun hu => k151 hu p20
    let p30 := fun hu => k266 p27 hu
    let p31 := of_not_ne (fun hu => k48 p29 p30 hu)
    let p32 := fun hu => k184 hu p31
    let p33 := fun hu => k264 hu a4
    let p34 := fun hu => k394 hu a0 p24 p33
    let p35 := of_not_ne (fun hu => k409 hu a1 p26 p28 a4 p32 p34)
    let p36 := fun hu => k194 p35 hu
    let p37 := fun hu => k188 a2 hu
    let p38 := of_not_ne (fun hu => k92 p36 hu p37)
    k335 p17 p38
  have k427 : c 34 ≠ 0 → c 14 = 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k345 hu
    let p1 := fun hu => k289 hu a2
    let p2 := of_not_ne (fun hu => k72 p0 hu p1)
    let p3 := fun hu => k386 hu p2
    let p4 := fun hu => k385 hu p2
    let p5 := of_not_ne (fun hu => k62 p3 hu p4)
    let p6 := fun hu => k149 hu p5
    let p7 := fun hu => k129 hu a2
    let p8 := of_not_ne (fun hu => k4 hu p6 p7)
    let p9 := fun hu => k242 p8 hu
    let p10 := fun hu => k337 p5 hu
    let p11 := fun hu => k110 hu a2
    let p12 := of_not_ne (fun hu => k94 hu p10 p11)
    let p13 := fun hu => k144 hu p12
    let p14 := fun hu => k316 hu p2
    let p15 := of_not_ne (fun hu => k32 p13 p14 hu)
    let p16 := fun hu => k159 p15 hu
    let p17 := of_not_ne (fun hu => k44 p9 hu p16)
    let p18 := fun hu => k335 p17 hu
    let p19 := fun hu => k188 a1 hu
    let p20 := of_not_ne (fun hu => k92 hu p18 p19)
    let p21 := fun hu => k189 hu p20
    let p22 := fun hu => k425 hu a0 a1 a2 a3
    let p23 := of_not_ne (fun hu => k23 p21 p22 hu)
    let p24 := fun hu => k328 p23 hu
    let p25 := of_not_ne (fun hu => k426 hu p24 a1 a2 a3)
    let p26 := fun hu => k112 p25 hu
    let p27 := fun hu => k264 hu a3
    let p28 := of_not_ne (fun hu => k89 hu p26 p27)
    let p29 := fun hu => k230 hu p28
    let p30 := fun hu => k344 hu
    let p31 := fun hu => k351 hu
    let p32 := fun hu => k313 hu p28
    let p33 := fun hu => k268 p2 hu
    let p34 := fun hu => k250 a1 hu
    let p35 := of_not_ne (fun hu => k80 hu p33 p34)
    let p36 := fun hu => k160 p35 hu
    let p37 := fun hu => k171 p25 hu
    let p38 := of_not_ne (fun hu => k86 p36 p37 hu)
    let p39 := fun hu => k202 hu p38
    let p40 := of_not_ne (fun hu => k45 p32 hu p39)
    let p41 := fun hu => k205 p40 hu
    let p42 := of_not_ne (fun hu => k88 p31 p41 hu)
    let p43 := fun hu => k185 hu p42
    let p44 := of_not_ne (fun hu => k31 hu p30 p43)
    let p45 := fun hu => k163 hu p44
    let p46 := fun hu => k246 hu p40
    let p47 := of_not_ne (fun hu => k9 p45 p46 hu)
    let p48 := fun hu => k258 p47 hu
    let p49 := of_not_ne (fun hu => k77 p29 hu p48)
    let p50 := fun hu => k260 hu p49
    let p51 := fun hu => k238 hu a3
    let p52 := of_not_ne (fun hu => k61 hu p50 p51)
    let p53 := fun hu => k251 hu p52
    let p54 := fun hu => k346 hu
    let p55 := fun hu => k120 p47 hu
    let p56 := of_not_ne (fun hu => k11 hu p54 p55)
    let p57 := fun hu => k192 p56 hu
    let p58 := fun hu => k219 hu p49
    let p59 := of_not_ne (fun hu => k76 p57 p58 hu)
    let p60 := fun hu => k331 hu p59
    let p61 := of_not_ne (fun hu => k51 p53 hu p60)
    let p62 := fun hu => k155 p61 hu
    let p63 := fun hu => k105 hu p52
    let p64 := fun hu => k281 hu a1
    let p65 := fun hu => k415 hu a2 a3
    let p66 := fun hu => k169 hu a3
    let p67 := of_not_ne (fun hu => k95 hu p65 p66)
    let p68 := fun hu => k151 hu p67
    let p69 := of_not_ne (fun hu => k424 p25 hu a0 p36 p64 p68 a3)
    let p70 := fun hu => k98 hu p69
    let p71 := fun hu => k296 hu a3
    let p72 := of_not_ne (fun hu => k40 p70 hu p71)
    let p73 := fun hu => k319 p72 hu
    let p74 := of_not_ne (fun hu => k56 p63 p73 hu)
    let p75 := fun hu => k307 p74 hu
    let p76 := of_not_ne (fun hu => k63 hu p62 p75)
    let p77 := fun hu => k291 hu p76
    let p78 := fun hu => k341 hu p69
    let p79 := fun hu => k312 hu p74
    let p80 := of_not_ne (fun hu => k33 p78 hu p79)
    let p81 := fun hu => k324 p80 hu
    let p82 := fun hu => k350 hu
    let p83 := fun hu => k214 hu p59
    let p84 := of_not_ne (fun hu => k55 hu p82 p83)
    let p85 := fun hu => k203 p84 hu
    let p86 := fun hu => k277 p61 hu
    let p87 := of_not_ne (fun hu => k60 p85 p86 hu)
    let p88 := fun hu => k140 hu p87
    let p89 := fun hu => k421 hu p88 p62 a0
    k37 p77 p81 p89
  have k428 : c 15 = 1 → c 40 ≠ 0 → c 8 ≠ 0 → c 36 ≠ 0 → c 20 ≠ 0 → c 41 ≠ 0 → c 12 ≠ 0 → c 11 ≠ 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k112 a0 hu
    let p1 := fun hu => k264 hu a9
    let p2 := of_not_ne (fun hu => k89 hu p0 p1)
    let p3 := fun hu => k230 hu p2
    let p4 := fun hu => k344 hu
    let p5 := fun hu => k351 hu
    let p6 := fun hu => k313 hu p2
    let p7 := fun hu => k171 a0 hu
    let p8 := of_not_ne (fun hu => k86 a5 p7 hu)
    let p9 := fun hu => k202 hu p8
    let p10 := of_not_ne (fun hu => k45 p6 hu p9)
    let p11 := fun hu => k205 p10 hu
    let p12 := of_not_ne (fun hu => k88 p5 p11 hu)
    let p13 := fun hu => k185 hu p12
    let p14 := of_not_ne (fun hu => k31 hu p4 p13)
    let p15 := fun hu => k163 hu p14
    let p16 := fun hu => k246 hu p10
    let p17 := of_not_ne (fun hu => k9 p15 p16 hu)
    let p18 := fun hu => k258 p17 hu
    let p19 := of_not_ne (fun hu => k77 p3 hu p18)
    let p20 := fun hu => k260 hu p19
    let p21 := fun hu => k238 hu a9
    let p22 := of_not_ne (fun hu => k61 hu p20 p21)
    let p23 := fun hu => k105 hu p22
    let p24 := fun hu => k350 hu
    let p25 := fun hu => k346 hu
    let p26 := fun hu => k120 p17 hu
    let p27 := of_not_ne (fun hu => k11 hu p25 p26)
    let p28 := fun hu => k192 p27 hu
    let p29 := fun hu => k219 hu p19
    let p30 := of_not_ne (fun hu => k76 p28 p29 hu)
    let p31 := fun hu => k214 hu p30
    let p32 := of_not_ne (fun hu => k55 hu p24 p31)
    let p33 := fun hu => k203 p32 hu
    let p34 := fun hu => k251 hu p22
    let p35 := fun hu => k331 hu p30
    let p36 := of_not_ne (fun hu => k51 p34 hu p35)
    let p37 := fun hu => k277 p36 hu
    let p38 := of_not_ne (fun hu => k60 p33 p37 hu)
    let p39 := fun hu => k140 hu p38
    let p40 := of_not_ne (fun hu => k14 a2 hu p39)
    let p41 := of_not_ne (fun hu => k358 p40 p33 hu)
    let p42 := fun hu => k181 p41 hu
    let p43 := of_not_ne (fun hu => k82 a1 hu p42)
    let p44 := fun hu => k327 hu p43
    let p45 := of_not_ne (fun hu => k23 a6 p44 hu)
    let p46 := fun hu => k166 p45 hu
    let p47 := of_not_ne (fun hu => k73 a3 hu p46)
    let p48 := fun hu => k333 hu p47
    let p49 := of_not_ne (fun hu => k48 a8 p48 hu)
    let p50 := fun hu => k267 hu p49
    let p51 := fun hu => k174 hu a0
    let p52 := of_not_ne (fun hu => k5 hu p51 p50)
    let p53 := fun hu => k121 p52 hu
    let p54 := of_not_ne (fun hu => k19 p53 hu a7)
    let p55 := fun hu => k211 p54 hu
    let p56 := fun hu => k296 hu a9
    let p57 := fun hu => k368 hu p50 p55 p53 p56
    let p58 := fun hu => k184 hu p49
    let p59 := fun hu => k423 hu p58 p51 a8
    let p60 := of_not_ne (fun hu => k37 a4 hu p58)
    let p61 := fun hu => k324 hu p60
    let p62 := of_not_ne (fun hu => k33 p59 p61 hu)
    let p63 := fun hu => k312 p62 hu
    k56 p23 p57 p63
  have k429 : c 14 = 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k427 hu a0 a1 a2)
    let p1 := fun hu => k176 p0 hu
    let p2 := fun hu => k345 hu
    let p3 := fun hu => k289 hu a1
    let p4 := of_not_ne (fun hu => k72 p2 hu p3)
    let p5 := fun hu => k386 hu p4
    let p6 := fun hu => k385 hu p4
    let p7 := of_not_ne (fun hu => k62 p5 hu p6)
    let p8 := fun hu => k149 hu p7
    let p9 := fun hu => k129 hu a1
    let p10 := of_not_ne (fun hu => k4 hu p8 p9)
    let p11 := fun hu => k242 p10 hu
    let p12 := fun hu => k337 p7 hu
    let p13 := fun hu => k110 hu a1
    let p14 := of_not_ne (fun hu => k94 hu p12 p13)
    let p15 := fun hu => k144 hu p14
    let p16 := fun hu => k316 hu p4
    let p17 := of_not_ne (fun hu => k32 p15 p16 hu)
    let p18 := fun hu => k159 p17 hu
    let p19 := of_not_ne (fun hu => k44 p11 hu p18)
    let p20 := fun hu => k335 p19 hu
    let p21 := fun hu => k188 a0 hu
    let p22 := of_not_ne (fun hu => k92 hu p20 p21)
    let p23 := fun hu => k189 hu p22
    let p24 := fun hu => k285 p0 hu
    let p25 := fun hu => k227 hu p0
    let p26 := fun hu => k141 hu p0
    let p27 := fun hu => k268 p4 hu
    let p28 := fun hu => k250 a0 hu
    let p29 := of_not_ne (fun hu => k80 hu p27 p28)
    let p30 := fun hu => k160 p29 hu
    let p31 := fun hu => k281 hu a0
    let p32 := fun hu => k415 hu a1 a2
    let p33 := fun hu => k169 hu a2
    let p34 := of_not_ne (fun hu => k95 hu p32 p33)
    let p35 := fun hu => k151 hu p34
    let p36 := fun hu => k428 hu p24 p25 p1 p26 p30 p23 p31 p35 a2
    let p37 := of_not_ne (fun hu => k426 p36 hu a0 a1 a2)
    let p38 := fun hu => k328 hu p37
    let p39 := of_not_ne (fun hu => k23 p23 hu p38)
    let p40 := fun hu => k165 p39 hu
    let p41 := fun hu => k215 hu p34
    let p42 := of_not_ne (fun hu => k417 p36 hu a0 p41 p27)
    let p43 := fun hu => k266 p42 hu
    let p44 := of_not_ne (fun hu => k48 p35 p43 hu)
    let p45 := fun hu => k334 p44 hu
    k73 p1 p40 p45
  have k430 : c 12 = 1 → c 33 ≠ 1 → c 36 ≠ 0 → c 10 ≠ 0 → c 0 ≠ 0 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k303 hu a0
    let p1 := of_not_ne (fun hu => k16 a3 p0 hu)
    let p2 := fun hu => k299 p1 hu
    let p3 := of_not_ne (fun hu => k66 hu a1 p2)
    let p4 := fun hu => k98 hu p3
    let p5 := fun hu => k165 a0 hu
    let p6 := of_not_ne (fun hu => k73 a2 p5 hu)
    let p7 := fun hu => k126 hu p6
    let p8 := of_not_ne (fun hu => k2 a4 hu p7)
    let p9 := fun hu => k208 p8 hu
    k40 p4 p9 a5
  have k431 : c 0 = 1 → c 33 ≠ 1 → c 10 ≠ 0 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k208 a0 hu
    let p1 := of_not_ne (fun hu => k40 hu p0 a3)
    let p2 := fun hu => k98 p1 hu
    let p3 := fun hu => k198 a0 hu
    let p4 := of_not_ne (fun hu => k16 a2 p3 hu)
    let p5 := fun hu => k299 p4 hu
    k66 p2 a1 p5
  have k432 : c 33 ≠ 1 → c 34 = 0 → c 26 ≠ 2 → c 2 ≠ 2 → c 12 ≠ 2 → c 11 ≠ 0 → c 10 ≠ 0 → c 0 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k227 hu a1
    let p1 := fun hu => k176 a1 hu
    let p2 := fun hu => k374 hu a0 a3 a5
    let p3 := fun hu => k296 hu a8
    let p4 := fun hu => k431 hu a0 a6 p3
    let p5 := of_not_ne (fun hu => k2 a7 p4 hu)
    let p6 := fun hu => k126 p5 hu
    let p7 := of_not_ne (fun hu => k73 p1 hu p6)
    let p8 := fun hu => k333 hu p7
    let p9 := fun hu => k361 hu p2 a3 p8
    k369 a3 p0 p1 a0 p9 a5 a2 p8 a8
  have k433 : c 34 = 0 → c 26 ≠ 2 → c 2 ≠ 2 → c 12 ≠ 2 → c 11 ≠ 0 → c 10 ≠ 0 → c 47 = 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k151 hu a6
    let p1 := fun hu => k176 a0 hu
    let p2 := fun hu => k221 hu a6
    let p3 := of_not_ne (fun hu => k432 hu a0 a1 a2 a3 a4 a5 p2 a7)
    let p4 := fun hu => k296 hu a7
    let p5 := of_not_ne (fun hu => k371 p3 a5 hu p4)
    let p6 := fun hu => k125 p5 hu
    let p7 := of_not_ne (fun hu => k73 p1 p6 hu)
    let p8 := fun hu => k334 hu p7
    let p9 := of_not_ne (fun hu => k48 p0 hu p8)
    let p10 := fun hu => k266 hu p9
    let p11 := of_not_ne (fun hu => k5 hu p10 a2)
    let p12 := fun hu => k282 p11 hu
    let p13 := fun hu => k342 hu p3
    let p14 := fun hu => k141 hu a0
    let p15 := fun hu => k183 hu p9
    let p16 := of_not_ne (fun hu => k37 p14 p15 hu)
    let p17 := fun hu => k325 hu p16
    k33 p12 p13 p17
  have k434 : c 33 = 1 → c 34 = 1 → c 8 ≠ 1 → c 34 ≠ 0 → c 2 ≠ 2 → c 23 ≠ 1 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k342 hu a0
    let p1 := fun hu => k67 hu a0
    let p2 := of_not_ne (fun hu => k416 p0 a5 hu a1 a2 p1 a3 a7)
    let p3 := fun hu => k325 hu p2
    let p4 := of_not_ne (fun hu => k33 hu p0 p3)
    let p5 := fun hu => k282 hu p4
    let p6 := fun hu => k184 p2 hu
    let p7 := of_not_ne (fun hu => k48 a6 hu p6)
    let p8 := fun hu => k266 hu p7
    k5 p5 p8 a4
  have k435 : c 40 = 2 → c 2 ≠ 2 → c 23 ≠ 1 → c 12 ≠ 2 → c 11 ≠ 0 → c 10 ≠ 0 → c 47 = 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k181 hu a0
    let p1 := fun hu => k433 hu p0 a1 a3 a4 a5 a6 a7
    let p2 := fun hu => k287 hu a0
    let p3 := of_not_ne (fun hu => k70 p1 hu p2)
    let p4 := fun hu => k228 hu p3
    let p5 := fun hu => k151 hu a6
    let p6 := fun hu => k434 hu p3 p4 p1 a1 a2 p5 a7
    let p7 := fun hu => k296 hu a7
    let p8 := fun hu => k431 hu p6 a5 p7
    let p9 := fun hu => k373 hu a5 a3 p8
    let p10 := fun hu => k177 p3 hu
    let p11 := fun hu => k221 hu a6
    let p12 := of_not_ne (fun hu => k2 p11 p8 hu)
    let p13 := fun hu => k126 p12 hu
    k73 p9 p10 p13
  have k436 : c 33 ≠ 1 → c 40 ≠ 2 → c 2 ≠ 2 → c 6 ≠ 2 → c 12 ≠ 2 → c 11 ≠ 0 → c 10 ≠ 0 → c 0 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k296 hu a8
    let p1 := fun hu => k431 hu a0 a6 p0
    let p2 := fun hu => k373 hu a6 a4 p1
    let p3 := fun hu => k430 hu a0 p2 a6 a7 p0
    let p4 := of_not_ne (fun hu => k23 hu p3 a4)
    let p5 := fun hu => k326 p4 hu
    let p6 := of_not_ne (fun hu => k82 p5 hu a1)
    let p7 := fun hu => k234 hu p6
    let p8 := of_not_ne (fun hu => k12 hu p7 a3)
    let p9 := fun hu => k349 hu
    let p10 := fun hu => k374 hu a0 a2 a5
    let p11 := of_not_ne (fun hu => k2 a7 p1 hu)
    let p12 := fun hu => k126 p11 hu
    let p13 := of_not_ne (fun hu => k73 p2 hu p12)
    let p14 := fun hu => k333 hu p13
    let p15 := fun hu => k361 hu p10 a2 p14
    let p16 := fun hu => k177 hu p13
    let p17 := of_not_ne (fun hu => k372 p2 p15 p16 a0 a2 a5 a4 hu p14 a8)
    let p18 := fun hu => k322 p17 hu
    let p19 := of_not_ne (fun hu => k93 hu p9 p18)
    k101 p8 p19
  have k437 : c 34 = 1 → c 33 = 1 → c 2 ≠ 2 → c 23 ≠ 1 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k228 hu a0
    let p1 := fun hu => k71 hu a0
    k434 a1 a0 p0 p1 a2 a3 a4 a5
  have k438 : c 20 = 2 → c 34 ≠ 1 → c 2 ≠ 2 → c 23 ≠ 1 → c 12 ≠ 2 → c 11 ≠ 0 → c 10 ≠ 0 → c 47 = 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k435 hu a2 a3 a4 a5 a6 a7 a8
    let p1 := of_not_ne (fun hu => k387 a0 a3 hu p0 a1 a8)
    let p2 := fun hu => k101 p1 hu
    let p3 := fun hu => k349 hu
    let p4 := fun hu => k143 a0 hu
    let p5 := of_not_ne (fun hu => k70 hu a1 p4)
    let p6 := of_not_ne (fun hu => k433 p5 hu a2 a4 a5 a6 a7 a8)
    let p7 := fun hu => k322 p6 hu
    k93 p2 p3 p7
  have k439 : c 2 ≠ 2 → c 23 ≠ 1 → c 6 ≠ 2 → c 12 ≠ 2 → c 11 ≠ 0 → c 10 ≠ 0 → c 47 = 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k435 hu a0 a1 a3 a4 a5 a6 a7
    let p1 := fun hu => k221 hu a6
    let p2 := of_not_ne (fun hu => k436 hu p0 a0 a2 a3 a4 a5 p1 a7)
    let p3 := fun hu => k67 hu p2
    let p4 := fun hu => k342 hu p2
    let p5 := fun hu => k151 hu a6
    let p6 := fun hu => k437 hu p2 a0 a1 p5 a7
    let p7 := fun hu => k438 hu p6 a0 a1 a3 a4 a5 a6 a7
    let p8 := of_not_ne (fun hu => k409 hu p0 p3 p4 a7 p7 a1)
    let p9 := fun hu => k101 p8 hu
    let p10 := fun hu => k349 hu
    let p11 := of_not_ne (fun hu => k93 p9 p10 hu)
    let p12 := fun hu => k322 hu p11
    let p13 := fun hu => k433 hu p12 a0 a3 a4 a5 a6 a7
    let p14 := of_not_ne (fun hu => k70 p13 p6 hu)
    let p15 := of_not_ne (fun hu => k410 p0 hu p4 p3 p7 a1 a7)
    let p16 := fun hu => k327 hu p15
    let p17 := of_not_ne (fun hu => k23 hu p16 a3)
    let p18 := fun hu => k164 p17 hu
    let p19 := fun hu => k296 hu a7
    let p20 := of_not_ne (fun hu => k371 p2 a5 hu p19)
    let p21 := fun hu => k125 p20 hu
    let p22 := of_not_ne (fun hu => k73 p18 p21 hu)
    k178 p14 p22
  have k440 : c 14 = 0 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k273 hu a0
    let p1 := fun hu => k186 a0 hu
    let p2 := fun hu => k345 hu
    let p3 := fun hu => k289 hu a1
    let p4 := of_not_ne (fun hu => k72 p2 hu p3)
    let p5 := fun hu => k386 hu p4
    let p6 := fun hu => k385 hu p4
    let p7 := of_not_ne (fun hu => k62 p5 hu p6)
    let p8 := fun hu => k149 hu p7
    let p9 := fun hu => k129 hu a1
    let p10 := of_not_ne (fun hu => k4 hu p8 p9)
    let p11 := fun hu => k242 p10 hu
    let p12 := fun hu => k337 p7 hu
    let p13 := fun hu => k110 hu a1
    let p14 := of_not_ne (fun hu => k94 hu p12 p13)
    let p15 := fun hu => k144 hu p14
    let p16 := fun hu => k316 hu p4
    let p17 := of_not_ne (fun hu => k32 p15 p16 hu)
    let p18 := fun hu => k159 p17 hu
    let p19 := of_not_ne (fun hu => k44 p11 hu p18)
    let p20 := fun hu => k335 p19 hu
    let p21 := of_not_ne (fun hu => k92 p1 p20 hu)
    let p22 := fun hu => k191 hu p21
    let p23 := fun hu => k279 hu a0
    let p24 := fun hu => k248 a0 hu
    let p25 := fun hu => k268 p4 hu
    let p26 := of_not_ne (fun hu => k80 p24 p25 hu)
    let p27 := fun hu => k162 p26 hu
    let p28 := fun hu => k381 hu p27 p25
    let p29 := fun hu => k196 hu p21
    let p30 := fun hu => k415 hu a1 a2
    let p31 := fun hu => k169 hu a2
    let p32 := of_not_ne (fun hu => k95 hu p30 p31)
    let p33 := of_not_ne (fun hu => k439 hu p28 p29 p22 p23 p0 p32 a2)
    let p34 := fun hu => k123 p33 hu
    let p35 := of_not_ne (fun hu => k19 p23 hu p34)
    let p36 := fun hu => k211 p35 hu
    let p37 := fun hu => k296 hu a2
    let p38 := fun hu => k431 hu p36 p0 p37
    let p39 := fun hu => k373 hu p0 p22 p38
    let p40 := fun hu => k151 hu p32
    let p41 := fun hu => k267 p33 hu
    let p42 := of_not_ne (fun hu => k48 p40 hu p41)
    let p43 := fun hu => k333 p42 hu
    let p44 := fun hu => k221 hu p32
    let p45 := of_not_ne (fun hu => k2 p44 p38 hu)
    let p46 := fun hu => k126 p45 hu
    k73 p39 p43 p46
  have k441 : c 10 ≠ 0 → c 33 ≠ 1 → c 10 ≠ 1 → c 0 ≠ 0 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k431 hu a1 a0 a4
    let p1 := of_not_ne (fun hu => k16 a0 a2 hu)
    let p2 := fun hu => k199 hu p1
    k2 a3 p0 p2
  have k442 : c 12 = 1 → c 0 ≠ 1 → c 33 ≠ 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k327 a0 hu
    let p1 := fun hu => k440 hu a3 a4
    let p2 := fun hu => k429 hu a3 a4
    let p3 := of_not_ne (fun hu => k28 p1 hu p2)
    let p4 := fun hu => k280 hu p3
    let p5 := fun hu => k303 hu a0
    let p6 := fun hu => k415 hu a3 a4
    let p7 := fun hu => k169 hu a4
    let p8 := of_not_ne (fun hu => k95 hu p6 p7)
    let p9 := fun hu => k221 hu p8
    let p10 := fun hu => k296 hu a4
    let p11 := of_not_ne (fun hu => k441 hu a2 p5 p9 p10)
    let p12 := fun hu => k297 p11 hu
    let p13 := of_not_ne (fun hu => k66 p12 a2 hu)
    let p14 := fun hu => k212 hu p13
    let p15 := of_not_ne (fun hu => k19 hu p4 p14)
    let p16 := fun hu => k121 hu p15
    let p17 := fun hu => k215 hu p8
    let p18 := of_not_ne (fun hu => k384 a0 p12 hu a1 p10)
    let p19 := fun hu => k176 hu p18
    let p20 := fun hu => k135 p15 hu
    let p21 := fun hu => k151 hu p8
    let p22 := fun hu => k424 hu p12 p19 p20 p14 p21 a4
    let p23 := of_not_ne (fun hu => k29 p17 p22 hu)
    let p24 := fun hu => k175 hu p23
    let p25 := of_not_ne (fun hu => k5 p16 hu p24)
    let p26 := fun hu => k283 p25 hu
    let p27 := fun hu => k266 p25 hu
    let p28 := of_not_ne (fun hu => k48 p21 p27 hu)
    let p29 := fun hu => k184 hu p28
    let p30 := fun hu => k172 p23 hu
    let p31 := fun hu => k249 p3 hu
    let p32 := fun hu => k381 hu p30 p31
    let p33 := of_not_ne (fun hu => k410 hu p0 p26 p12 p29 p32 a4)
    let p34 := fun hu => k84 hu p33
    let p35 := fun hu => k343 hu p13
    let p36 := of_not_ne (fun hu => k33 hu p26 p35)
    let p37 := fun hu => k323 p36 hu
    let p38 := of_not_ne (fun hu => k37 p37 hu p29)
    let p39 := fun hu => k142 p38 hu
    let p40 := fun hu => k391 hu p29 p32 p36 a4
    let p41 := fun hu => k357 hu p34 p39 p40
    let p42 := fun hu => k379 hu p19 p0 p40
    let p43 := fun hu => k310 p36 hu
    let p44 := fun hu => k354 hu p43 p26 p29
    let p45 := fun hu => k380 hu p19 p44 p29
    k14 p41 p42 p45
  have k443 : c 2 = 1 → c 12 = 2 → c 33 ≠ 0 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k440 hu a3 a4
    let p1 := fun hu => k429 hu a3 a4
    let p2 := of_not_ne (fun hu => k28 p0 hu p1)
    let p3 := fun hu => k187 p2 hu
    let p4 := fun hu => k191 a1 hu
    let p5 := of_not_ne (fun hu => k92 hu p3 p4)
    let p6 := fun hu => k194 hu p5
    let p7 := fun hu => k328 a1 hu
    let p8 := fun hu => k283 a0 hu
    let p9 := fun hu => k415 hu a3 a4
    let p10 := fun hu => k169 hu a4
    let p11 := of_not_ne (fun hu => k95 hu p9 p10)
    let p12 := fun hu => k151 hu p11
    let p13 := fun hu => k266 a0 hu
    let p14 := of_not_ne (fun hu => k48 p12 p13 hu)
    let p15 := fun hu => k184 hu p14
    let p16 := fun hu => k174 a0 hu
    let p17 := fun hu => k249 p2 hu
    let p18 := fun hu => k264 hu a4
    let p19 := fun hu => k394 hu p16 p17 p18
    k409 p6 p7 a2 p8 a4 p15 p19
  have k444 : c 0 ≠ 1 → c 33 ≠ 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k415 hu a2 a3
    let p1 := fun hu => k169 hu a3
    let p2 := of_not_ne (fun hu => k95 hu p0 p1)
    let p3 := fun hu => k215 hu p2
    let p4 := fun hu => k440 hu a2 a3
    let p5 := fun hu => k429 hu a2 a3
    let p6 := of_not_ne (fun hu => k28 p4 hu p5)
    let p7 := fun hu => k280 hu p6
    let p8 := fun hu => k274 hu p6
    let p9 := fun hu => k221 hu p2
    let p10 := fun hu => k296 hu a3
    let p11 := of_not_ne (fun hu => k441 hu a1 p8 p9 p10)
    let p12 := fun hu => k297 p11 hu
    let p13 := of_not_ne (fun hu => k66 p12 a1 hu)
    let p14 := fun hu => k212 hu p13
    let p15 := of_not_ne (fun hu => k19 hu p7 p14)
    let p16 := fun hu => k121 hu p15
    let p17 := fun hu => k302 p11 hu
    let p18 := fun hu => k442 hu a0 a1 a2 a3
    let p19 := of_not_ne (fun hu => k23 p17 p18 hu)
    let p20 := fun hu => k443 hu p19 p12 a2 a3
    let p21 := of_not_ne (fun hu => k5 p16 p20 hu)
    let p22 := fun hu => k175 p21 hu
    let p23 := of_not_ne (fun hu => k29 p3 hu p22)
    let p24 := fun hu => k135 p15 hu
    let p25 := fun hu => k151 hu p2
    let p26 := of_not_ne (fun hu => k424 p23 p12 hu p24 p14 p25 a3)
    let p27 := fun hu => k267 p21 hu
    let p28 := of_not_ne (fun hu => k48 p25 hu p27)
    let p29 := fun hu => k333 p28 hu
    let p30 := of_not_ne (fun hu => k2 p9 a0 hu)
    let p31 := fun hu => k126 p30 hu
    let p32 := of_not_ne (fun hu => k73 hu p29 p31)
    k176 p26 p32
  have k445 : c 12 = 2 → c 33 ≠ 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k440 hu a2 a3
    let p1 := fun hu => k429 hu a2 a3
    let p2 := of_not_ne (fun hu => k28 p0 hu p1)
    let p3 := fun hu => k280 hu p2
    let p4 := of_not_ne (fun hu => k444 hu a1 a2 a3)
    let p5 := fun hu => k208 p4 hu
    let p6 := fun hu => k296 hu a3
    let p7 := of_not_ne (fun hu => k40 hu p5 p6)
    let p8 := fun hu => k98 p7 hu
    let p9 := of_not_ne (fun hu => k66 p8 a1 hu)
    let p10 := fun hu => k212 hu p9
    let p11 := of_not_ne (fun hu => k19 hu p3 p10)
    let p12 := fun hu => k121 hu p11
    let p13 := fun hu => k443 hu a0 p8 a2 a3
    let p14 := of_not_ne (fun hu => k5 p12 p13 hu)
    let p15 := fun hu => k415 hu a2 a3
    let p16 := fun hu => k169 hu a3
    let p17 := of_not_ne (fun hu => k95 hu p15 p16)
    let p18 := fun hu => k215 hu p17
    let p19 := fun hu => k125 p4 hu
    let p20 := fun hu => k166 a0 hu
    let p21 := of_not_ne (fun hu => k73 hu p19 p20)
    let p22 := fun hu => k176 hu p21
    let p23 := fun hu => k135 p11 hu
    let p24 := fun hu => k151 hu p17
    let p25 := fun hu => k424 hu p8 p22 p23 p10 p24 a3
    let p26 := of_not_ne (fun hu => k29 p18 p25 hu)
    k175 p14 p26
  have k446 : c 15 = 1 → c 41 ≠ 0 → c 11 ≠ 2 → c 12 ≠ 0 → c 33 ≠ 0 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k424 a0 a4 hu a1 a2 a5 a6)
    let p1 := fun hu => k285 p0 hu
    let p2 := fun hu => k227 hu p0
    let p3 := fun hu => k176 p0 hu
    let p4 := fun hu => k141 hu p0
    k428 a0 p1 p2 p3 p4 a1 a3 a2 a5 a6
  have k447 : c 33 ≠ 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k444 hu a0 a1 a2)
    let p1 := fun hu => k296 hu a2
    let p2 := of_not_ne (fun hu => k431 p0 a0 hu p1)
    let p3 := fun hu => k302 p2 hu
    let p4 := fun hu => k445 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => k23 p3 hu p4)
    let p6 := fun hu => k327 p5 hu
    let p7 := fun hu => k440 hu a1 a2
    let p8 := fun hu => k429 hu a1 a2
    let p9 := of_not_ne (fun hu => k28 p7 hu p8)
    let p10 := fun hu => k280 hu p9
    let p11 := fun hu => k208 p0 hu
    let p12 := of_not_ne (fun hu => k40 hu p11 p1)
    let p13 := fun hu => k98 p12 hu
    let p14 := of_not_ne (fun hu => k66 p13 a0 hu)
    let p15 := fun hu => k212 hu p14
    let p16 := of_not_ne (fun hu => k19 hu p10 p15)
    let p17 := fun hu => k121 hu p16
    let p18 := fun hu => k415 hu a1 a2
    let p19 := fun hu => k169 hu a2
    let p20 := of_not_ne (fun hu => k95 hu p18 p19)
    let p21 := fun hu => k215 hu p20
    let p22 := fun hu => k135 p16 hu
    let p23 := fun hu => k151 hu p20
    let p24 := fun hu => k446 hu p22 p15 p3 p13 p23 a2
    let p25 := of_not_ne (fun hu => k29 p21 p24 hu)
    let p26 := fun hu => k175 hu p25
    let p27 := of_not_ne (fun hu => k5 p17 hu p26)
    let p28 := fun hu => k283 p27 hu
    let p29 := fun hu => k266 p27 hu
    let p30 := of_not_ne (fun hu => k48 p23 p29 hu)
    let p31 := fun hu => k184 hu p30
    let p32 := fun hu => k172 p25 hu
    let p33 := fun hu => k249 p9 hu
    let p34 := fun hu => k381 hu p32 p33
    let p35 := of_not_ne (fun hu => k410 hu p6 p28 p13 p31 p34 a2)
    let p36 := fun hu => k84 hu p35
    let p37 := fun hu => k343 hu p14
    let p38 := of_not_ne (fun hu => k33 hu p28 p37)
    let p39 := fun hu => k323 p38 hu
    let p40 := of_not_ne (fun hu => k37 p39 hu p31)
    let p41 := fun hu => k142 p40 hu
    let p42 := fun hu => k391 hu p31 p34 p38 a2
    let p43 := fun hu => k357 hu p36 p41 p42
    let p44 := fun hu => k125 p0 hu
    let p45 := fun hu => k334 p30 hu
    let p46 := of_not_ne (fun hu => k73 hu p44 p45)
    let p47 := fun hu => k176 hu p46
    let p48 := fun hu => k379 hu p47 p6 p42
    let p49 := fun hu => k318 p12 hu
    let p50 := fun hu => k354 hu p49 p28 p31
    let p51 := fun hu => k380 hu p47 p50 p31
    k14 p43 p48 p51
  have k448 : c 36 = 0 → c 15 ≠ 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k164 hu a0
    let p1 := fun hu => k176 hu a0
    let p2 := of_not_ne (fun hu => k447 hu a2 a3)
    let p3 := fun hu => k415 hu a2 a3
    let p4 := fun hu => k169 hu a3
    let p5 := of_not_ne (fun hu => k95 hu p3 p4)
    let p6 := fun hu => k215 hu p5
    let p7 := of_not_ne (fun hu => k29 p6 a1 hu)
    let p8 := fun hu => k175 hu p7
    let p9 := fun hu => k440 hu a2 a3
    let p10 := fun hu => k429 hu a2 a3
    let p11 := of_not_ne (fun hu => k28 p9 hu p10)
    let p12 := fun hu => k249 p11 hu
    let p13 := fun hu => k264 hu a3
    let p14 := fun hu => k394 hu a1 p12 p13
    let p15 := fun hu => k332 hu a0
    let p16 := fun hu => k437 hu p2 p8 p14 p15 a3
    let p17 := of_not_ne (fun hu => k70 p1 p16 hu)
    let p18 := fun hu => k287 p17 hu
    let p19 := fun hu => k342 hu p2
    let p20 := fun hu => k67 hu p2
    let p21 := fun hu => k143 hu p17
    let p22 := of_not_ne (fun hu => k410 p18 hu p19 p20 p21 p14 a3)
    let p23 := fun hu => k327 hu p22
    let p24 := of_not_ne (fun hu => k23 p0 p23 hu)
    let p25 := of_not_ne (fun hu => k409 hu p18 p20 p19 a3 p21 p14)
    let p26 := fun hu => k194 p25 hu
    let p27 := fun hu => k187 p11 hu
    let p28 := of_not_ne (fun hu => k92 p26 p27 hu)
    k191 p24 p28
  have k449 : c 34 = 2 → c 15 ≠ 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k447 hu a2 a3)
    let p1 := fun hu => k448 hu a1 a2 a3
    let p2 := fun hu => k178 a0 hu
    let p3 := of_not_ne (fun hu => k73 p1 hu p2)
    let p4 := fun hu => k125 hu p3
    let p5 := fun hu => k296 hu a3
    let p6 := of_not_ne (fun hu => k371 p0 hu p4 p5)
    let p7 := fun hu => k302 p6 hu
    let p8 := fun hu => k165 hu p3
    let p9 := of_not_ne (fun hu => k23 p7 p8 hu)
    let p10 := fun hu => k287 a0 hu
    let p11 := fun hu => k67 hu p0
    let p12 := fun hu => k342 hu p0
    let p13 := fun hu => k143 hu a0
    let p14 := fun hu => k440 hu a2 a3
    let p15 := fun hu => k429 hu a2 a3
    let p16 := of_not_ne (fun hu => k28 p14 hu p15)
    let p17 := fun hu => k249 p16 hu
    let p18 := fun hu => k264 hu a3
    let p19 := fun hu => k394 hu a1 p17 p18
    let p20 := of_not_ne (fun hu => k409 hu p10 p11 p12 a3 p13 p19)
    let p21 := fun hu => k194 p20 hu
    let p22 := fun hu => k187 p16 hu
    let p23 := of_not_ne (fun hu => k92 p21 p22 hu)
    k191 p9 p23
  have k450 : c 24 = 1 → c 20 ≠ 0 → c 2 ≠ 2 → c 18 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k266 hu a0
    let p1 := of_not_ne (fun hu => k5 hu p0 a2)
    let p2 := fun hu => k282 p1 hu
    let p3 := fun hu => k183 hu a0
    let p4 := of_not_ne (fun hu => k37 a1 p3 hu)
    let p5 := fun hu => k325 hu p4
    k33 p2 a3 p5
  have k451 : c 12 = 2 → c 15 ≠ 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k440 hu a2 a3
    let p1 := fun hu => k429 hu a2 a3
    let p2 := of_not_ne (fun hu => k28 p0 hu p1)
    let p3 := fun hu => k187 p2 hu
    let p4 := fun hu => k191 a0 hu
    let p5 := of_not_ne (fun hu => k92 hu p3 p4)
    let p6 := fun hu => k194 hu p5
    let p7 := fun hu => k328 a0 hu
    let p8 := of_not_ne (fun hu => k447 hu a2 a3)
    let p9 := fun hu => k67 hu p8
    let p10 := fun hu => k342 hu p8
    let p11 := fun hu => k415 hu a2 a3
    let p12 := fun hu => k169 hu a3
    let p13 := of_not_ne (fun hu => k95 hu p11 p12)
    let p14 := fun hu => k151 hu p13
    let p15 := fun hu => k448 hu a1 a2 a3
    let p16 := fun hu => k166 a0 hu
    let p17 := of_not_ne (fun hu => k73 p15 hu p16)
    let p18 := fun hu => k333 hu p17
    let p19 := of_not_ne (fun hu => k48 p14 p18 hu)
    let p20 := fun hu => k184 hu p19
    let p21 := fun hu => k249 p2 hu
    let p22 := fun hu => k264 hu a3
    let p23 := fun hu => k394 hu a1 p21 p22
    k409 p6 p7 p9 p10 a3 p20 p23
  have k452 : c 15 ≠ 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k447 hu a1 a2)
    let p1 := fun hu => k448 hu a0 a1 a2
    let p2 := fun hu => k415 hu a1 a2
    let p3 := fun hu => k169 hu a2
    let p4 := of_not_ne (fun hu => k95 hu p2 p3)
    let p5 := fun hu => k151 hu p4
    let p6 := fun hu => k215 hu p4
    let p7 := of_not_ne (fun hu => k29 p6 a0 hu)
    let p8 := fun hu => k175 hu p7
    let p9 := fun hu => k440 hu a1 a2
    let p10 := fun hu => k429 hu a1 a2
    let p11 := of_not_ne (fun hu => k28 p9 hu p10)
    let p12 := fun hu => k249 p11 hu
    let p13 := fun hu => k264 hu a2
    let p14 := fun hu => k394 hu a0 p12 p13
    let p15 := fun hu => k437 hu p0 p8 p14 p5 a2
    let p16 := fun hu => k449 hu a0 a1 a2
    let p17 := of_not_ne (fun hu => k70 hu p15 p16)
    let p18 := fun hu => k141 hu p17
    let p19 := fun hu => k342 hu p0
    let p20 := fun hu => k450 hu p18 p8 p19
    let p21 := of_not_ne (fun hu => k48 p5 p20 hu)
    let p22 := fun hu => k334 p21 hu
    let p23 := of_not_ne (fun hu => k73 p1 hu p22)
    let p24 := fun hu => k125 hu p23
    let p25 := fun hu => k296 hu a2
    let p26 := of_not_ne (fun hu => k371 p0 hu p24 p25)
    let p27 := fun hu => k165 hu p23
    let p28 := fun hu => k451 hu a0 a1 a2
    let p29 := of_not_ne (fun hu => k23 hu p27 p28)
    k302 p26 p29
  have k453 : c 23 ≠ 1 → c 12 = 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k415 hu a2 a3
    let p1 := fun hu => k169 hu a3
    let p2 := of_not_ne (fun hu => k95 hu p0 p1)
    let p3 := fun hu => k151 hu p2
    let p4 := of_not_ne (fun hu => k447 hu a2 a3)
    let p5 := of_not_ne (fun hu => k452 hu a2 a3)
    let p6 := fun hu => k171 p5 hu
    let p7 := fun hu => k112 p5 hu
    let p8 := fun hu => k264 hu a3
    let p9 := of_not_ne (fun hu => k89 hu p7 p8)
    let p10 := fun hu => k313 hu p9
    let p11 := of_not_ne (fun hu => k45 p10 a0 hu)
    let p12 := fun hu => k202 p11 hu
    let p13 := of_not_ne (fun hu => k86 hu p6 p12)
    let p14 := fun hu => k135 hu p13
    let p15 := fun hu => k211 hu p4
    let p16 := of_not_ne (fun hu => k19 p14 p15 hu)
    let p17 := fun hu => k123 hu p16
    let p18 := fun hu => k437 hu p4 p17 a0 p3 a3
    let p19 := fun hu => k327 a1 hu
    let p20 := fun hu => k342 hu p4
    let p21 := fun hu => k67 hu p4
    let p22 := fun hu => k174 hu p5
    let p23 := of_not_ne (fun hu => k5 hu p22 p17)
    let p24 := fun hu => k282 p23 hu
    let p25 := of_not_ne (fun hu => k33 p24 p20 hu)
    let p26 := fun hu => k325 p25 hu
    let p27 := of_not_ne (fun hu => k410 hu p19 p20 p21 p26 a0 a3)
    let p28 := fun hu => k287 hu p27
    let p29 := of_not_ne (fun hu => k70 hu p18 p28)
    let p30 := fun hu => k141 hu p29
    let p31 := fun hu => k450 hu p30 p17 p20
    let p32 := of_not_ne (fun hu => k48 p3 p31 hu)
    let p33 := fun hu => k176 p29 hu
    let p34 := fun hu => k165 a1 hu
    let p35 := of_not_ne (fun hu => k73 p33 p34 hu)
    k334 p32 p35
  have k454 : c 41 = 2 → c 12 ≠ 0 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k452 hu a2 a3)
    let p1 := fun hu => k87 hu a0
    let p2 := fun hu => k137 hu a0
    let p3 := of_not_ne (fun hu => k447 hu a2 a3)
    let p4 := fun hu => k67 hu p3
    let p5 := fun hu => k415 hu a2 a3
    let p6 := fun hu => k169 hu a3
    let p7 := of_not_ne (fun hu => k95 hu p5 p6)
    let p8 := fun hu => k151 hu p7
    k446 p0 p1 p2 a1 p4 p8 a3
  have k455 : c 12 ≠ 0 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k440 hu a1 a2
    let p1 := fun hu => k429 hu a1 a2
    let p2 := of_not_ne (fun hu => k28 p0 hu p1)
    let p3 := fun hu => k187 p2 hu
    let p4 := fun hu => k454 hu a0 a1 a2
    let p5 := fun hu => k249 p2 hu
    let p6 := fun hu => k381 hu p4 p5
    let p7 := fun hu => k453 p6 hu a1 a2
    let p8 := of_not_ne (fun hu => k23 a0 p7 hu)
    let p9 := fun hu => k191 p8 hu
    let p10 := of_not_ne (fun hu => k92 hu p3 p9)
    let p11 := fun hu => k194 hu p10
    let p12 := fun hu => k328 p8 hu
    let p13 := of_not_ne (fun hu => k447 hu a1 a2)
    let p14 := fun hu => k67 hu p13
    let p15 := fun hu => k342 hu p13
    let p16 := of_not_ne (fun hu => k409 p11 p12 p14 p15 a2 hu p6)
    let p17 := of_not_ne (fun hu => k452 hu a1 a2)
    let p18 := fun hu => k171 p17 hu
    let p19 := of_not_ne (fun hu => k86 hu p18 p4)
    let p20 := fun hu => k135 hu p19
    let p21 := fun hu => k211 hu p13
    let p22 := of_not_ne (fun hu => k19 p20 p21 hu)
    let p23 := fun hu => k123 hu p22
    let p24 := fun hu => k415 hu a1 a2
    let p25 := fun hu => k169 hu a2
    let p26 := of_not_ne (fun hu => k95 hu p24 p25)
    let p27 := fun hu => k151 hu p26
    let p28 := fun hu => k437 hu p13 p23 p6 p27 a2
    k387 p16 p6 p11 p12 p28 a2
  have k456 : c 23 ≠ 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k455 hu a1 a2)
    let p1 := fun hu => k189 p0 hu
    let p2 := fun hu => k440 hu a1 a2
    let p3 := fun hu => k429 hu a1 a2
    let p4 := of_not_ne (fun hu => k28 p2 hu p3)
    let p5 := fun hu => k187 p4 hu
    let p6 := of_not_ne (fun hu => k92 p1 p5 hu)
    let p7 := fun hu => k196 hu p6
    let p8 := fun hu => k25 p0 hu
    let p9 := of_not_ne (fun hu => k452 hu a1 a2)
    let p10 := fun hu => k171 p9 hu
    let p11 := fun hu => k112 p9 hu
    let p12 := fun hu => k264 hu a2
    let p13 := of_not_ne (fun hu => k89 hu p11 p12)
    let p14 := fun hu => k313 hu p13
    let p15 := of_not_ne (fun hu => k45 p14 a0 hu)
    let p16 := fun hu => k202 p15 hu
    let p17 := of_not_ne (fun hu => k86 hu p10 p16)
    let p18 := fun hu => k135 hu p17
    let p19 := fun hu => k302 hu p0
    let p20 := fun hu => k415 hu a1 a2
    let p21 := fun hu => k169 hu a2
    let p22 := of_not_ne (fun hu => k95 hu p20 p21)
    let p23 := of_not_ne (fun hu => k439 hu a0 p7 p8 p18 p19 p22 a2)
    let p24 := of_not_ne (fun hu => k447 hu a1 a2)
    let p25 := fun hu => k211 hu p24
    let p26 := of_not_ne (fun hu => k19 p18 p25 hu)
    k123 p23 p26
  have k457 : c 48 = 2 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k349 hu
    let p1 := of_not_ne (fun hu => k452 hu a0 a1)
    let p2 := of_not_ne (fun hu => k447 hu a0 a1)
    let p3 := fun hu => k67 hu p2
    let p4 := of_not_ne (fun hu => k456 hu a0 a1)
    let p5 := fun hu => k440 hu a0 a1
    let p6 := fun hu => k429 hu a0 a1
    let p7 := of_not_ne (fun hu => k28 p5 hu p6)
    let p8 := fun hu => k249 p7 hu
    let p9 := of_not_ne (fun hu => k381 p4 hu p8)
    let p10 := fun hu => k87 hu p9
    let p11 := fun hu => k137 hu p9
    let p12 := fun hu => k415 hu a0 a1
    let p13 := fun hu => k169 hu a1
    let p14 := of_not_ne (fun hu => k95 hu p12 p13)
    let p15 := fun hu => k151 hu p14
    let p16 := of_not_ne (fun hu => k424 p1 p3 hu p10 p11 p15 a1)
    let p17 := fun hu => k227 hu p16
    let p18 := fun hu => k350 hu
    let p19 := fun hu => k346 hu
    let p20 := fun hu => k344 hu
    let p21 := fun hu => k351 hu
    let p22 := fun hu => k205 p4 hu
    let p23 := of_not_ne (fun hu => k88 p21 p22 hu)
    let p24 := fun hu => k185 hu p23
    let p25 := of_not_ne (fun hu => k31 hu p20 p24)
    let p26 := fun hu => k163 hu p25
    let p27 := fun hu => k246 hu p4
    let p28 := of_not_ne (fun hu => k9 p26 p27 hu)
    let p29 := fun hu => k120 p28 hu
    let p30 := of_not_ne (fun hu => k11 hu p19 p29)
    let p31 := fun hu => k192 p30 hu
    let p32 := fun hu => k112 p1 hu
    let p33 := fun hu => k264 hu a1
    let p34 := of_not_ne (fun hu => k89 hu p32 p33)
    let p35 := fun hu => k230 hu p34
    let p36 := fun hu => k258 p28 hu
    let p37 := of_not_ne (fun hu => k77 p35 hu p36)
    let p38 := fun hu => k219 hu p37
    let p39 := of_not_ne (fun hu => k76 p31 p38 hu)
    let p40 := fun hu => k214 hu p39
    let p41 := of_not_ne (fun hu => k55 hu p18 p40)
    let p42 := fun hu => k203 p41 hu
    let p43 := fun hu => k260 hu p37
    let p44 := fun hu => k238 hu a1
    let p45 := of_not_ne (fun hu => k61 hu p43 p44)
    let p46 := fun hu => k251 hu p45
    let p47 := fun hu => k331 hu p39
    let p48 := of_not_ne (fun hu => k51 p46 hu p47)
    let p49 := fun hu => k277 p48 hu
    let p50 := of_not_ne (fun hu => k60 p42 p49 hu)
    let p51 := fun hu => k140 hu p50
    let p52 := of_not_ne (fun hu => k14 p17 hu p51)
    let p53 := of_not_ne (fun hu => k358 p52 p42 hu)
    let p54 := fun hu => k322 p53 hu
    let p55 := of_not_ne (fun hu => k93 hu p0 p54)
    let p56 := fun hu => k101 hu p55
    let p57 := of_not_ne (fun hu => k455 hu a0 a1)
    let p58 := fun hu => k326 p57 hu
    let p59 := fun hu => k181 p53 hu
    let p60 := of_not_ne (fun hu => k82 p58 hu p59)
    let p61 := fun hu => k234 hu p60
    let p62 := fun hu => k189 p57 hu
    let p63 := fun hu => k187 p7 hu
    let p64 := of_not_ne (fun hu => k92 p62 p63 hu)
    let p65 := fun hu => k196 hu p64
    k12 p56 p61 p65
  have k458 : c 26 = 2 → c 40 ≠ 0 → c 6 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k349 hu
    let p1 := fun hu => k322 a0 hu
    let p2 := of_not_ne (fun hu => k93 hu p0 p1)
    let p3 := fun hu => k101 hu p2
    let p4 := fun hu => k181 a0 hu
    let p5 := of_not_ne (fun hu => k82 a1 hu p4)
    let p6 := fun hu => k234 hu p5
    k12 p3 p6 a2
  have k459 : c 8 = 0 → c 41 ≠ 0 → c 11 ≠ 2 → c 23 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k116 a0 hu
    let p1 := fun hu => k314 a3 hu
    let p2 := fun hu => k264 hu a4
    let p3 := of_not_ne (fun hu => k89 hu p1 p2)
    let p4 := fun hu => k230 hu p3
    let p5 := fun hu => k344 hu
    let p6 := fun hu => k351 hu
    let p7 := fun hu => k205 a3 hu
    let p8 := of_not_ne (fun hu => k88 p6 p7 hu)
    let p9 := fun hu => k185 hu p8
    let p10 := of_not_ne (fun hu => k31 hu p5 p9)
    let p11 := fun hu => k163 hu p10
    let p12 := fun hu => k246 hu a3
    let p13 := of_not_ne (fun hu => k9 p11 p12 hu)
    let p14 := fun hu => k258 p13 hu
    let p15 := of_not_ne (fun hu => k77 p4 hu p14)
    let p16 := fun hu => k260 hu p15
    let p17 := fun hu => k238 hu a4
    let p18 := of_not_ne (fun hu => k61 hu p16 p17)
    let p19 := fun hu => k251 hu p18
    let p20 := fun hu => k346 hu
    let p21 := fun hu => k120 p13 hu
    let p22 := of_not_ne (fun hu => k11 hu p20 p21)
    let p23 := fun hu => k192 p22 hu
    let p24 := fun hu => k219 hu p15
    let p25 := of_not_ne (fun hu => k76 p23 p24 hu)
    let p26 := fun hu => k331 hu p25
    let p27 := of_not_ne (fun hu => k51 p19 hu p26)
    let p28 := fun hu => k155 p27 hu
    let p29 := fun hu => k105 hu p18
    let p30 := fun hu => k111 hu p3
    let p31 := fun hu => k201 a3 hu
    let p32 := of_not_ne (fun hu => k86 a1 p31 hu)
    let p33 := fun hu => k172 hu p32
    let p34 := of_not_ne (fun hu => k29 p30 hu p33)
    let p35 := fun hu => k227 a0 hu
    let p36 := fun hu => k216 p34 hu
    let p37 := fun hu => k169 hu a4
    let p38 := of_not_ne (fun hu => k95 hu p36 p37)
    let p39 := fun hu => k151 hu p38
    let p40 := of_not_ne (fun hu => k424 p34 hu p35 a1 a2 p39 a4)
    let p41 := fun hu => k98 hu p40
    let p42 := fun hu => k296 hu a4
    let p43 := of_not_ne (fun hu => k40 p41 hu p42)
    let p44 := fun hu => k319 p43 hu
    let p45 := of_not_ne (fun hu => k56 p29 p44 hu)
    let p46 := fun hu => k307 p45 hu
    k63 p0 p28 p46
  have k460 : c 34 ≠ 0 → c 41 ≠ 0 → c 11 ≠ 2 → c 23 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k314 a3 hu
    let p1 := fun hu => k264 hu a4
    let p2 := of_not_ne (fun hu => k89 hu p0 p1)
    let p3 := fun hu => k230 hu p2
    let p4 := fun hu => k344 hu
    let p5 := fun hu => k351 hu
    let p6 := fun hu => k205 a3 hu
    let p7 := of_not_ne (fun hu => k88 p5 p6 hu)
    let p8 := fun hu => k185 hu p7
    let p9 := of_not_ne (fun hu => k31 hu p4 p8)
    let p10 := fun hu => k163 hu p9
    let p11 := fun hu => k246 hu a3
    let p12 := of_not_ne (fun hu => k9 p10 p11 hu)
    let p13 := fun hu => k258 p12 hu
    let p14 := of_not_ne (fun hu => k77 p3 hu p13)
    let p15 := fun hu => k260 hu p14
    let p16 := fun hu => k238 hu a4
    let p17 := of_not_ne (fun hu => k61 hu p15 p16)
    let p18 := fun hu => k251 hu p17
    let p19 := fun hu => k346 hu
    let p20 := fun hu => k120 p12 hu
    let p21 := of_not_ne (fun hu => k11 hu p19 p20)
    let p22 := fun hu => k192 p21 hu
    let p23 := fun hu => k219 hu p14
    let p24 := of_not_ne (fun hu => k76 p22 p23 hu)
    let p25 := fun hu => k331 hu p24
    let p26 := of_not_ne (fun hu => k51 p18 hu p25)
    let p27 := fun hu => k155 p26 hu
    let p28 := fun hu => k105 hu p17
    let p29 := fun hu => k111 hu p2
    let p30 := fun hu => k201 a3 hu
    let p31 := of_not_ne (fun hu => k86 a1 p30 hu)
    let p32 := fun hu => k172 hu p31
    let p33 := of_not_ne (fun hu => k29 p29 hu p32)
    let p34 := fun hu => k216 p33 hu
    let p35 := fun hu => k169 hu a4
    let p36 := of_not_ne (fun hu => k95 hu p34 p35)
    let p37 := fun hu => k151 hu p36
    let p38 := of_not_ne (fun hu => k424 p33 hu a0 a1 a2 p37 a4)
    let p39 := fun hu => k98 hu p38
    let p40 := fun hu => k296 hu a4
    let p41 := of_not_ne (fun hu => k40 p39 hu p40)
    let p42 := fun hu => k319 p41 hu
    let p43 := of_not_ne (fun hu => k56 p28 p42 hu)
    let p44 := fun hu => k307 p43 hu
    let p45 := of_not_ne (fun hu => k63 hu p27 p44)
    let p46 := fun hu => k291 hu p45
    let p47 := fun hu => k341 hu p38
    let p48 := fun hu => k312 hu p43
    let p49 := of_not_ne (fun hu => k33 p47 hu p48)
    let p50 := fun hu => k324 p49 hu
    let p51 := fun hu => k350 hu
    let p52 := fun hu => k214 hu p24
    let p53 := of_not_ne (fun hu => k55 hu p51 p52)
    let p54 := fun hu => k203 p53 hu
    let p55 := fun hu => k277 p26 hu
    let p56 := of_not_ne (fun hu => k60 p54 p55 hu)
    let p57 := fun hu => k140 hu p56
    let p58 := fun hu => k421 hu p57 p27 a0
    k37 p46 p50 p58
  have k461 : c 33 = 0 → c 10 ≠ 0 → c 36 ≠ 0 → c 20 ≠ 0 → c 0 ≠ 0 → c 24 ≠ 0 → c 28 ≠ 0 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k341 hu a0
    let p1 := fun hu => k98 hu a0
    let p2 := of_not_ne (fun hu => k40 p1 hu a7)
    let p3 := fun hu => k319 p2 hu
    let p4 := of_not_ne (fun hu => k56 a6 p3 hu)
    let p5 := fun hu => k312 hu p4
    let p6 := of_not_ne (fun hu => k33 p0 hu p5)
    let p7 := fun hu => k324 p6 hu
    let p8 := fun hu => k67 a0 hu
    let p9 := fun hu => k431 hu p8 a1 a7
    let p10 := of_not_ne (fun hu => k2 a4 p9 hu)
    let p11 := fun hu => k126 p10 hu
    let p12 := of_not_ne (fun hu => k73 a2 hu p11)
    let p13 := fun hu => k333 hu p12
    let p14 := of_not_ne (fun hu => k48 a5 p13 hu)
    let p15 := fun hu => k184 hu p14
    k37 a3 p7 p15
  have k462 : c 20 ≠ 2 → c 18 ≠ 2 → c 20 ≠ 0 → c 24 ≠ 0 → c 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k423 hu a0 a4 a3
    let p1 := of_not_ne (fun hu => k37 a2 hu a0)
    let p2 := fun hu => k324 hu p1
    k33 p0 p2 a1
  have k463 : c 41 ≠ 0 → c 11 ≠ 2 → c 23 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k314 a2 hu
    let p1 := fun hu => k264 hu a3
    let p2 := of_not_ne (fun hu => k89 hu p0 p1)
    let p3 := fun hu => k111 hu p2
    let p4 := fun hu => k201 a2 hu
    let p5 := of_not_ne (fun hu => k86 a0 p4 hu)
    let p6 := fun hu => k172 hu p5
    let p7 := of_not_ne (fun hu => k29 p3 hu p6)
    let p8 := fun hu => k216 p7 hu
    let p9 := fun hu => k169 hu a3
    let p10 := of_not_ne (fun hu => k95 hu p8 p9)
    let p11 := fun hu => k221 hu p10
    let p12 := of_not_ne (fun hu => k460 hu a0 a1 a2 a3)
    let p13 := fun hu => k176 p12 hu
    let p14 := fun hu => k151 hu p10
    let p15 := fun hu => k174 hu p7
    let p16 := fun hu => k285 p12 hu
    let p17 := fun hu => k459 hu a0 a1 a2 a3
    let p18 := fun hu => k141 hu p12
    let p19 := of_not_ne (fun hu => k428 p7 p16 p17 p13 p18 a0 hu a1 p14 a3)
    let p20 := fun hu => k302 hu p19
    let p21 := fun hu => k230 hu p2
    let p22 := fun hu => k344 hu
    let p23 := fun hu => k351 hu
    let p24 := fun hu => k205 a2 hu
    let p25 := of_not_ne (fun hu => k88 p23 p24 hu)
    let p26 := fun hu => k185 hu p25
    let p27 := of_not_ne (fun hu => k31 hu p22 p26)
    let p28 := fun hu => k163 hu p27
    let p29 := fun hu => k246 hu a2
    let p30 := of_not_ne (fun hu => k9 p28 p29 hu)
    let p31 := fun hu => k258 p30 hu
    let p32 := of_not_ne (fun hu => k77 p21 hu p31)
    let p33 := fun hu => k260 hu p32
    let p34 := fun hu => k238 hu a3
    let p35 := of_not_ne (fun hu => k61 hu p33 p34)
    let p36 := fun hu => k105 hu p35
    let p37 := fun hu => k296 hu a3
    let p38 := fun hu => k461 hu p20 p13 p18 p11 p14 p36 p37
    let p39 := fun hu => k422 hu p15 p38 a1
    let p40 := of_not_ne (fun hu => k462 hu p39 p18 p14 p15)
    let p41 := fun hu => k184 p40 hu
    let p42 := of_not_ne (fun hu => k48 p14 hu p41)
    let p43 := fun hu => k333 p42 hu
    let p44 := of_not_ne (fun hu => k73 p13 p43 hu)
    let p45 := fun hu => k126 hu p44
    let p46 := of_not_ne (fun hu => k2 p11 hu p45)
    let p47 := of_not_ne (fun hu => k431 p46 hu p20 p37)
    let p48 := fun hu => k211 hu p47
    let p49 := of_not_ne (fun hu => k19 hu p48 a1)
    let p50 := fun hu => k189 p19 hu
    let p51 := fun hu => k350 hu
    let p52 := fun hu => k346 hu
    let p53 := fun hu => k120 p30 hu
    let p54 := of_not_ne (fun hu => k11 hu p52 p53)
    let p55 := fun hu => k192 p54 hu
    let p56 := fun hu => k219 hu p32
    let p57 := of_not_ne (fun hu => k76 p55 p56 hu)
    let p58 := fun hu => k214 hu p57
    let p59 := of_not_ne (fun hu => k55 hu p51 p58)
    let p60 := fun hu => k203 p59 hu
    let p61 := fun hu => k251 hu p35
    let p62 := fun hu => k331 hu p57
    let p63 := of_not_ne (fun hu => k51 p61 hu p62)
    let p64 := fun hu => k277 p63 hu
    let p65 := of_not_ne (fun hu => k60 p60 p64 hu)
    let p66 := fun hu => k140 hu p65
    let p67 := of_not_ne (fun hu => k14 p17 hu p66)
    let p68 := of_not_ne (fun hu => k358 p67 p60 hu)
    let p69 := of_not_ne (fun hu => k458 p68 p16 hu)
    let p70 := fun hu => k196 p69 hu
    let p71 := of_not_ne (fun hu => k92 p50 hu p70)
    let p72 := fun hu => k187 hu p71
    let p73 := fun hu => k198 p46 hu
    let p74 := of_not_ne (fun hu => k16 p20 p73 hu)
    let p75 := fun hu => k275 p74 hu
    let p76 := of_not_ne (fun hu => k28 hu p72 p75)
    k279 p49 p76
  have k464 : c 34 = 0 → c 18 ≠ 2 → c 24 ≠ 0 → c 11 = 1 → c 23 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k227 hu a0
    let p1 := fun hu => k350 hu
    let p2 := fun hu => k346 hu
    let p3 := fun hu => k344 hu
    let p4 := fun hu => k351 hu
    let p5 := fun hu => k205 a4 hu
    let p6 := of_not_ne (fun hu => k88 p4 p5 hu)
    let p7 := fun hu => k185 hu p6
    let p8 := of_not_ne (fun hu => k31 hu p3 p7)
    let p9 := fun hu => k163 hu p8
    let p10 := fun hu => k246 hu a4
    let p11 := of_not_ne (fun hu => k9 p9 p10 hu)
    let p12 := fun hu => k120 p11 hu
    let p13 := of_not_ne (fun hu => k11 hu p2 p12)
    let p14 := fun hu => k192 p13 hu
    let p15 := fun hu => k314 a4 hu
    let p16 := fun hu => k264 hu a5
    let p17 := of_not_ne (fun hu => k89 hu p15 p16)
    let p18 := fun hu => k230 hu p17
    let p19 := fun hu => k258 p11 hu
    let p20 := of_not_ne (fun hu => k77 p18 hu p19)
    let p21 := fun hu => k219 hu p20
    let p22 := of_not_ne (fun hu => k76 p14 p21 hu)
    let p23 := fun hu => k214 hu p22
    let p24 := of_not_ne (fun hu => k55 hu p1 p23)
    let p25 := fun hu => k203 p24 hu
    let p26 := fun hu => k285 a0 hu
    let p27 := fun hu => k141 hu a0
    let p28 := fun hu => k122 hu a3
    let p29 := of_not_ne (fun hu => k462 hu a1 p27 a2 p28)
    let p30 := fun hu => k184 p29 hu
    let p31 := of_not_ne (fun hu => k48 a2 hu p30)
    let p32 := fun hu => k152 p31 hu
    let p33 := fun hu => k169 hu a5
    let p34 := of_not_ne (fun hu => k95 hu p32 p33)
    let p35 := fun hu => k221 hu p34
    let p36 := fun hu => k176 a0 hu
    let p37 := fun hu => k333 p31 hu
    let p38 := of_not_ne (fun hu => k73 p36 p37 hu)
    let p39 := fun hu => k126 hu p38
    let p40 := of_not_ne (fun hu => k2 p35 hu p39)
    let p41 := fun hu => k211 a3 hu
    let p42 := fun hu => k296 hu a5
    let p43 := of_not_ne (fun hu => k431 p40 p41 hu p42)
    let p44 := fun hu => k302 p43 hu
    let p45 := fun hu => k166 hu p38
    let p46 := of_not_ne (fun hu => k23 p44 hu p45)
    let p47 := fun hu => k327 p46 hu
    let p48 := of_not_ne (fun hu => k82 p26 p47 hu)
    let p49 := fun hu => k181 hu p48
    let p50 := fun hu => k358 hu p25 p49
    let p51 := fun hu => k260 hu p20
    let p52 := fun hu => k238 hu a5
    let p53 := of_not_ne (fun hu => k61 hu p51 p52)
    let p54 := fun hu => k251 hu p53
    let p55 := fun hu => k331 hu p22
    let p56 := of_not_ne (fun hu => k51 p54 hu p55)
    let p57 := fun hu => k277 p56 hu
    let p58 := of_not_ne (fun hu => k60 p25 p57 hu)
    let p59 := fun hu => k140 hu p58
    k14 p0 p50 p59
  have k465 : c 18 ≠ 2 → c 24 ≠ 0 → c 11 = 1 → c 23 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k314 a3 hu
    let p1 := fun hu => k264 hu a4
    let p2 := of_not_ne (fun hu => k89 hu p0 p1)
    let p3 := fun hu => k230 hu p2
    let p4 := fun hu => k344 hu
    let p5 := fun hu => k351 hu
    let p6 := fun hu => k205 a3 hu
    let p7 := of_not_ne (fun hu => k88 p5 p6 hu)
    let p8 := fun hu => k185 hu p7
    let p9 := of_not_ne (fun hu => k31 hu p4 p8)
    let p10 := fun hu => k163 hu p9
    let p11 := fun hu => k246 hu a3
    let p12 := of_not_ne (fun hu => k9 p10 p11 hu)
    let p13 := fun hu => k258 p12 hu
    let p14 := of_not_ne (fun hu => k77 p3 hu p13)
    let p15 := fun hu => k260 hu p14
    let p16 := fun hu => k238 hu a4
    let p17 := of_not_ne (fun hu => k61 hu p15 p16)
    let p18 := fun hu => k105 hu p17
    let p19 := fun hu => k350 hu
    let p20 := fun hu => k346 hu
    let p21 := fun hu => k120 p12 hu
    let p22 := of_not_ne (fun hu => k11 hu p20 p21)
    let p23 := fun hu => k192 p22 hu
    let p24 := fun hu => k219 hu p14
    let p25 := of_not_ne (fun hu => k76 p23 p24 hu)
    let p26 := fun hu => k214 hu p25
    let p27 := of_not_ne (fun hu => k55 hu p19 p26)
    let p28 := fun hu => k203 p27 hu
    let p29 := fun hu => k251 hu p17
    let p30 := fun hu => k331 hu p25
    let p31 := of_not_ne (fun hu => k51 p29 hu p30)
    let p32 := fun hu => k277 p31 hu
    let p33 := of_not_ne (fun hu => k60 p28 p32 hu)
    let p34 := fun hu => k140 hu p33
    let p35 := fun hu => k155 p31 hu
    let p36 := fun hu => k464 hu a0 a1 a2 a3 a4
    let p37 := fun hu => k421 hu p34 p35 p36
    let p38 := fun hu => k122 hu a2
    let p39 := fun hu => k423 hu p37 p38 a1
    let p40 := of_not_ne (fun hu => k33 p39 hu a0)
    let p41 := fun hu => k311 p40 hu
    let p42 := of_not_ne (fun hu => k56 p18 p41 hu)
    let p43 := of_not_ne (fun hu => k462 p37 a0 hu a1 p38)
    let p44 := fun hu => k291 p43 hu
    let p45 := of_not_ne (fun hu => k63 p44 p35 hu)
    k307 p42 p45
  have k466 : c 18 = 2 → c 33 ≠ 1 → c 11 ≠ 0 → c 28 ≠ 0 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k284 hu a0
    let p1 := fun hu => k368 hu p0 a1 a2 a4
    let p2 := fun hu => k312 a0 hu
    k56 a3 p1 p2
  have k467 : c 11 ≠ 2 → c 23 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k463 hu a0 a1 a2)
    let p1 := fun hu => k135 hu p0
    let p2 := of_not_ne (fun hu => k19 p1 hu a0)
    let p3 := fun hu => k211 p2 hu
    let p4 := fun hu => k314 a1 hu
    let p5 := fun hu => k264 hu a2
    let p6 := of_not_ne (fun hu => k89 hu p4 p5)
    let p7 := fun hu => k230 hu p6
    let p8 := fun hu => k344 hu
    let p9 := fun hu => k351 hu
    let p10 := fun hu => k205 a1 hu
    let p11 := of_not_ne (fun hu => k88 p9 p10 hu)
    let p12 := fun hu => k185 hu p11
    let p13 := of_not_ne (fun hu => k31 hu p8 p12)
    let p14 := fun hu => k163 hu p13
    let p15 := fun hu => k246 hu a1
    let p16 := of_not_ne (fun hu => k9 p14 p15 hu)
    let p17 := fun hu => k258 p16 hu
    let p18 := of_not_ne (fun hu => k77 p7 hu p17)
    let p19 := fun hu => k260 hu p18
    let p20 := fun hu => k238 hu a2
    let p21 := of_not_ne (fun hu => k61 hu p19 p20)
    let p22 := fun hu => k105 hu p21
    let p23 := fun hu => k296 hu a2
    let p24 := fun hu => k466 hu p3 p1 p22 p23
    let p25 := of_not_ne (fun hu => k465 p24 hu p2 a1 a2)
    let p26 := fun hu => k265 hu p25
    let p27 := fun hu => k122 hu p2
    let p28 := of_not_ne (fun hu => k5 p26 p27 hu)
    let p29 := fun hu => k87 p0 hu
    let p30 := fun hu => k151 p25 hu
    let p31 := fun hu => k169 hu a2
    let p32 := of_not_ne (fun hu => k95 p30 hu p31)
    let p33 := fun hu => k216 hu p32
    k370 p28 p29 p1 p33
  have k468 : c 24 = 0 → c 23 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k467 hu a1 a2)
    let p1 := fun hu => k137 p0 hu
    let p2 := of_not_ne (fun hu => k381 a1 p1 hu)
    let p3 := fun hu => k249 hu p2
    let p4 := fun hu => k281 p0 hu
    let p5 := of_not_ne (fun hu => k28 hu p3 p4)
    let p6 := fun hu => k273 hu p5
    let p7 := fun hu => k151 a0 hu
    let p8 := fun hu => k169 hu a2
    let p9 := of_not_ne (fun hu => k95 p7 hu p8)
    let p10 := fun hu => k222 hu p9
    let p11 := fun hu => k296 hu a2
    let p12 := fun hu => k371 hu p6 p10 p11
    let p13 := fun hu => k123 hu p0
    let p14 := fun hu => k21 hu p0
    let p15 := fun hu => k374 hu p12 p13 p14
    let p16 := fun hu => k265 hu a0
    let p17 := of_not_ne (fun hu => k5 p16 hu p13)
    let p18 := fun hu => k283 p17 hu
    let p19 := of_not_ne (fun hu => k33 p15 p18 hu)
    let p20 := of_not_ne (fun hu => k466 p19 p12 p14 hu p11)
    let p21 := fun hu => k314 a1 hu
    let p22 := fun hu => k264 hu a2
    let p23 := of_not_ne (fun hu => k89 hu p21 p22)
    let p24 := fun hu => k230 hu p23
    let p25 := fun hu => k344 hu
    let p26 := fun hu => k351 hu
    let p27 := fun hu => k205 a1 hu
    let p28 := of_not_ne (fun hu => k88 p26 p27 hu)
    let p29 := fun hu => k185 hu p28
    let p30 := of_not_ne (fun hu => k31 hu p25 p29)
    let p31 := fun hu => k163 hu p30
    let p32 := fun hu => k246 hu a1
    let p33 := of_not_ne (fun hu => k9 p31 p32 hu)
    let p34 := fun hu => k258 p33 hu
    let p35 := of_not_ne (fun hu => k77 p24 hu p34)
    let p36 := fun hu => k260 hu p35
    let p37 := fun hu => k238 hu a2
    let p38 := of_not_ne (fun hu => k61 hu p36 p37)
    k105 p20 p38
  have k469 : c 33 ≠ 1 → c 18 ≠ 2 → c 23 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k467 hu a2 a3)
    let p1 := fun hu => k212 p0 hu
    let p2 := of_not_ne (fun hu => k66 hu a0 p1)
    let p3 := fun hu => k297 hu p2
    let p4 := fun hu => k314 a2 hu
    let p5 := fun hu => k264 hu a3
    let p6 := of_not_ne (fun hu => k89 hu p4 p5)
    let p7 := fun hu => k230 hu p6
    let p8 := fun hu => k344 hu
    let p9 := fun hu => k351 hu
    let p10 := fun hu => k205 a2 hu
    let p11 := of_not_ne (fun hu => k88 p9 p10 hu)
    let p12 := fun hu => k185 hu p11
    let p13 := of_not_ne (fun hu => k31 hu p8 p12)
    let p14 := fun hu => k163 hu p13
    let p15 := fun hu => k246 hu a2
    let p16 := of_not_ne (fun hu => k9 p14 p15 hu)
    let p17 := fun hu => k258 p16 hu
    let p18 := of_not_ne (fun hu => k77 p7 hu p17)
    let p19 := fun hu => k260 hu p18
    let p20 := fun hu => k238 hu a3
    let p21 := of_not_ne (fun hu => k61 hu p19 p20)
    let p22 := fun hu => k251 hu p21
    let p23 := fun hu => k346 hu
    let p24 := fun hu => k120 p16 hu
    let p25 := of_not_ne (fun hu => k11 hu p23 p24)
    let p26 := fun hu => k192 p25 hu
    let p27 := fun hu => k219 hu p18
    let p28 := of_not_ne (fun hu => k76 p26 p27 hu)
    let p29 := fun hu => k331 hu p28
    let p30 := of_not_ne (fun hu => k51 p22 hu p29)
    let p31 := fun hu => k155 p30 hu
    let p32 := fun hu => k105 hu p21
    let p33 := fun hu => k123 hu p0
    let p34 := fun hu => k21 hu p0
    let p35 := fun hu => k296 hu a3
    let p36 := fun hu => k368 hu p33 a0 p34 p35
    let p37 := of_not_ne (fun hu => k56 p32 p36 hu)
    let p38 := fun hu => k307 p37 hu
    let p39 := of_not_ne (fun hu => k63 hu p31 p38)
    let p40 := fun hu => k291 hu p39
    let p41 := fun hu => k468 hu a2 a3
    let p42 := fun hu => k374 hu a0 p33 p34
    let p43 := of_not_ne (fun hu => k33 p42 hu a1)
    let p44 := fun hu => k283 hu p43
    let p45 := of_not_ne (fun hu => k462 hu a1 p40 p41 p44)
    let p46 := fun hu => k350 hu
    let p47 := fun hu => k214 hu p28
    let p48 := of_not_ne (fun hu => k55 hu p46 p47)
    let p49 := fun hu => k203 p48 hu
    let p50 := fun hu => k277 p30 hu
    let p51 := of_not_ne (fun hu => k60 p49 p50 hu)
    let p52 := fun hu => k140 hu p51
    let p53 := of_not_ne (fun hu => k421 p45 p52 p31 hu)
    let p54 := fun hu => k176 p53 hu
    let p55 := of_not_ne (fun hu => k461 p2 p3 p54 p40 hu p41 p32 p35)
    let p56 := of_not_ne (fun hu => k361 p45 p42 p33 hu)
    let p57 := fun hu => k152 p56 hu
    let p58 := fun hu => k169 hu a3
    let p59 := of_not_ne (fun hu => k95 hu p57 p58)
    k221 p55 p59
  have k470 : c 22 = 0 → c 35 = 2 → c 48 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k157 hu a0
    let p1 := fun hu => k317 hu a1
    let p2 := of_not_ne (fun hu => k32 p0 hu p1)
    let p3 := fun hu => k145 p2 hu
    let p4 := fun hu => k271 hu p2
    let p5 := fun hu => k255 hu a1
    let p6 := of_not_ne (fun hu => k27 hu p4 p5)
    let p7 := fun hu => k131 p6 hu
    let p8 := fun hu => k225 p2 hu
    let p9 := of_not_ne (fun hu => k62 p7 p8 hu)
    let p10 := fun hu => k338 p9 hu
    let p11 := of_not_ne (fun hu => k94 hu p3 p10)
    let p12 := fun hu => k108 p11 hu
    let p13 := fun hu => k242 hu a0
    let p14 := fun hu => k150 hu p9
    let p15 := of_not_ne (fun hu => k4 p13 hu p14)
    let p16 := fun hu => k128 p15 hu
    k96 p12 p16 a2
  have k471 : c 22 = 1 → c 35 = 2 → c 48 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k243 hu a0
    let p1 := fun hu => k158 hu a0
    let p2 := fun hu => k317 hu a1
    let p3 := of_not_ne (fun hu => k32 hu p1 p2)
    let p4 := fun hu => k224 p3 hu
    let p5 := fun hu => k270 hu p3
    let p6 := fun hu => k255 hu a1
    let p7 := of_not_ne (fun hu => k27 p5 hu p6)
    let p8 := fun hu => k132 p7 hu
    let p9 := of_not_ne (fun hu => k62 p4 p8 hu)
    let p10 := fun hu => k150 hu p9
    let p11 := of_not_ne (fun hu => k4 hu p0 p10)
    let p12 := fun hu => k127 p11 hu
    let p13 := fun hu => k144 p3 hu
    let p14 := fun hu => k338 p9 hu
    let p15 := of_not_ne (fun hu => k94 p13 hu p14)
    let p16 := fun hu => k109 p15 hu
    k96 p12 p16 a2
  have k472 : c 18 ≠ 2 → c 23 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k469 hu a0 a1 a2)
    let p1 := of_not_ne (fun hu => k467 hu a1 a2)
    let p2 := fun hu => k137 p1 hu
    let p3 := of_not_ne (fun hu => k381 a1 p2 hu)
    let p4 := fun hu => k249 hu p3
    let p5 := fun hu => k281 p1 hu
    let p6 := of_not_ne (fun hu => k28 hu p4 p5)
    let p7 := fun hu => k273 hu p6
    let p8 := fun hu => k296 hu a2
    let p9 := of_not_ne (fun hu => k371 p0 p7 hu p8)
    let p10 := fun hu => k125 p9 hu
    let p11 := fun hu => k468 hu a1 a2
    let p12 := fun hu => k342 hu p0
    let p13 := of_not_ne (fun hu => k33 hu p12 a0)
    let p14 := fun hu => k323 p13 hu
    let p15 := fun hu => k123 hu p1
    let p16 := fun hu => k450 hu p14 p15 p12
    let p17 := of_not_ne (fun hu => k48 p11 p16 hu)
    let p18 := fun hu => k334 p17 hu
    let p19 := of_not_ne (fun hu => k73 hu p10 p18)
    let p20 := fun hu => k164 hu p19
    let p21 := fun hu => k186 p6 hu
    let p22 := fun hu => k345 hu
    let p23 := fun hu => k268 hu p3
    let p24 := of_not_ne (fun hu => k72 p22 p23 hu)
    let p25 := fun hu => k457 hu a2
    let p26 := fun hu => k470 hu p24 p25
    let p27 := fun hu => k471 hu p24 p25
    let p28 := of_not_ne (fun hu => k44 p26 p27 hu)
    let p29 := fun hu => k336 p28 hu
    let p30 := of_not_ne (fun hu => k92 p21 hu p29)
    let p31 := fun hu => k190 hu p30
    let p32 := fun hu => k298 hu p0
    let p33 := of_not_ne (fun hu => k16 p7 p32 hu)
    let p34 := fun hu => k304 p33 hu
    k23 p20 p31 p34
  have k473 : c 23 = 1 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k468 hu a0 a1
    let p1 := of_not_ne (fun hu => k467 hu a0 a1)
    let p2 := fun hu => k137 p1 hu
    let p3 := of_not_ne (fun hu => k381 a0 p2 hu)
    let p4 := fun hu => k249 hu p3
    let p5 := fun hu => k281 p1 hu
    let p6 := of_not_ne (fun hu => k28 hu p4 p5)
    let p7 := fun hu => k186 p6 hu
    let p8 := fun hu => k345 hu
    let p9 := fun hu => k268 hu p3
    let p10 := of_not_ne (fun hu => k72 p8 p9 hu)
    let p11 := fun hu => k457 hu a1
    let p12 := fun hu => k470 hu p10 p11
    let p13 := fun hu => k471 hu p10 p11
    let p14 := of_not_ne (fun hu => k44 p12 p13 hu)
    let p15 := fun hu => k336 p14 hu
    let p16 := of_not_ne (fun hu => k92 p7 hu p15)
    let p17 := fun hu => k190 hu p16
    let p18 := fun hu => k273 hu p6
    let p19 := of_not_ne (fun hu => k472 hu a0 a1)
    let p20 := fun hu => k21 hu p1
    let p21 := fun hu => k314 a0 hu
    let p22 := fun hu => k264 hu a1
    let p23 := of_not_ne (fun hu => k89 hu p21 p22)
    let p24 := fun hu => k230 hu p23
    let p25 := fun hu => k344 hu
    let p26 := fun hu => k351 hu
    let p27 := fun hu => k205 a0 hu
    let p28 := of_not_ne (fun hu => k88 p26 p27 hu)
    let p29 := fun hu => k185 hu p28
    let p30 := of_not_ne (fun hu => k31 hu p25 p29)
    let p31 := fun hu => k163 hu p30
    let p32 := fun hu => k246 hu a0
    let p33 := of_not_ne (fun hu => k9 p31 p32 hu)
    let p34 := fun hu => k258 p33 hu
    let p35 := of_not_ne (fun hu => k77 p24 hu p34)
    let p36 := fun hu => k260 hu p35
    let p37 := fun hu => k238 hu a1
    let p38 := of_not_ne (fun hu => k61 hu p36 p37)
    let p39 := fun hu => k105 hu p38
    let p40 := fun hu => k296 hu a1
    let p41 := of_not_ne (fun hu => k466 p19 hu p20 p39 p40)
    let p42 := fun hu => k298 hu p41
    let p43 := of_not_ne (fun hu => k16 p18 p42 hu)
    let p44 := fun hu => k304 p43 hu
    let p45 := of_not_ne (fun hu => k23 hu p17 p44)
    let p46 := fun hu => k164 p45 hu
    let p47 := of_not_ne (fun hu => k371 p41 p18 hu p40)
    let p48 := fun hu => k125 p47 hu
    let p49 := of_not_ne (fun hu => k73 p46 p48 hu)
    let p50 := fun hu => k334 hu p49
    let p51 := of_not_ne (fun hu => k48 p0 hu p50)
    let p52 := fun hu => k326 p45 hu
    let p53 := fun hu => k347 hu
    let p54 := fun hu => k130 hu p10
    let p55 := of_not_ne (fun hu => k13 hu p53 p54)
    let p56 := fun hu => k309 hu p55
    let p57 := fun hu => k195 hu p16
    let p58 := of_not_ne (fun hu => k12 p56 p57 hu)
    let p59 := fun hu => k235 p58 hu
    let p60 := of_not_ne (fun hu => k82 p52 hu p59)
    let p61 := fun hu => k286 hu p60
    let p62 := fun hu => k178 hu p49
    let p63 := of_not_ne (fun hu => k70 hu p61 p62)
    let p64 := fun hu => k141 hu p63
    let p65 := fun hu => k123 hu p1
    let p66 := fun hu => k36 hu p19
    k450 p51 p64 p65 p66
  have k474 : c 34 ≠ 0 → c 12 ≠ 2 → c 36 ≠ 1 → c 8 ≠ 0 → c 26 ≠ 2 → c 32 ≠ 1 → c 34 ≠ 1 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k70 a0 a6 hu)
    let p1 := fun hu => k178 p0 hu
    let p2 := of_not_ne (fun hu => k73 hu a2 p1)
    let p3 := fun hu => k164 hu p2
    let p4 := of_not_ne (fun hu => k23 p3 hu a1)
    let p5 := fun hu => k229 hu p0
    let p6 := of_not_ne (fun hu => k14 a3 hu p5)
    let p7 := of_not_ne (fun hu => k379 p6 a0 hu a4)
    k327 p4 p7
  have k475 : c 10 ≠ 0 → c 8 ≠ 0 → c 26 ≠ 2 → c 34 ≠ 1 → c 33 = 1 → c 18 = 2 → c 24 ≠ 0 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k298 hu a4
    let p1 := of_not_ne (fun hu => k16 a0 p0 hu)
    let p2 := fun hu => k304 p1 hu
    let p3 := of_not_ne (fun hu => k371 a4 a0 hu a7)
    let p4 := fun hu => k125 p3 hu
    let p5 := fun hu => k99 hu a4
    let p6 := of_not_ne (fun hu => k40 hu p5 a7)
    let p7 := fun hu => k318 p6 hu
    let p8 := fun hu => k36 hu a5
    let p9 := fun hu => k325 a5 hu
    let p10 := fun hu => k354 hu p7 p8 p9
    let p11 := of_not_ne (fun hu => k474 hu p2 p4 a1 a2 p10 a3 p9)
    let p12 := fun hu => k141 hu p11
    let p13 := fun hu => k284 hu a5
    let p14 := fun hu => k450 hu p12 p13 p8
    let p15 := of_not_ne (fun hu => k48 a6 p14 hu)
    let p16 := fun hu => k176 p11 hu
    let p17 := of_not_ne (fun hu => k73 p16 p4 hu)
    k334 p15 p17
  have k476 : c 12 = 2 → c 33 ≠ 0 → c 18 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k345 hu
    let p1 := fun hu => k328 a0 hu
    let p2 := fun hu => k36 hu a2
    let p3 := fun hu => k325 a2 hu
    let p4 := fun hu => k473 hu a3
    let p5 := of_not_ne (fun hu => k409 hu p1 a1 p2 a3 p3 p4)
    let p6 := fun hu => k309 p5 hu
    let p7 := fun hu => k347 hu
    let p8 := of_not_ne (fun hu => k13 p6 p7 hu)
    let p9 := fun hu => k130 p8 hu
    let p10 := of_not_ne (fun hu => k72 p0 hu p9)
    let p11 := fun hu => k316 hu p10
    let p12 := fun hu => k288 p10 hu
    let p13 := fun hu => k457 hu a3
    let p14 := of_not_ne (fun hu => k96 hu p12 p13)
    let p15 := fun hu => k108 hu p14
    let p16 := fun hu => k386 hu p10
    let p17 := fun hu => k385 hu p10
    let p18 := of_not_ne (fun hu => k62 p16 hu p17)
    let p19 := fun hu => k337 p18 hu
    let p20 := of_not_ne (fun hu => k94 p15 p19 hu)
    let p21 := fun hu => k146 hu p20
    let p22 := of_not_ne (fun hu => k32 hu p11 p21)
    let p23 := fun hu => k194 p5 hu
    let p24 := fun hu => k191 a0 hu
    let p25 := of_not_ne (fun hu => k92 p23 hu p24)
    let p26 := fun hu => k335 hu p25
    let p27 := fun hu => k127 hu p14
    let p28 := fun hu => k149 hu p18
    let p29 := of_not_ne (fun hu => k4 p27 p28 hu)
    let p30 := fun hu => k244 p29 hu
    let p31 := of_not_ne (fun hu => k44 hu p26 p30)
    k157 p22 p31
  have k477 : c 33 = 1 → c 18 = 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k67 hu a0
    let p1 := fun hu => k476 hu p0 a1 a3
    let p2 := fun hu => k99 hu a0
    let p3 := fun hu => k296 hu a3
    let p4 := of_not_ne (fun hu => k40 hu p2 p3)
    let p5 := fun hu => k318 p4 hu
    let p6 := fun hu => k312 a1 hu
    let p7 := of_not_ne (fun hu => k56 p5 hu p6)
    let p8 := fun hu => k106 p7 hu
    let p9 := fun hu => k238 hu a3
    let p10 := of_not_ne (fun hu => k61 hu p8 p9)
    let p11 := fun hu => k251 hu p10
    let p12 := fun hu => k36 hu a1
    let p13 := fun hu => k325 a1 hu
    let p14 := fun hu => k354 hu p5 p12 p13
    let p15 := fun hu => k473 hu a3
    let p16 := fun hu => k397 p11 hu p14 p15 a3
    let p17 := fun hu => k264 hu a3
    let p18 := fun hu => k390 p10 hu p14 p15 p17
    let p19 := fun hu => k284 hu a1
    let p20 := fun hu => k437 hu a0 p19 p15 a2 a3
    let p21 := of_not_ne (fun hu => k475 hu p16 p18 p20 a0 a1 a2 p3)
    let p22 := fun hu => k302 p21 hu
    let p23 := of_not_ne (fun hu => k23 p22 hu p1)
    let p24 := fun hu => k165 p23 hu
    let p25 := of_not_ne (fun hu => k474 hu p1 p24 p16 p18 p14 p20 p13)
    let p26 := fun hu => k141 hu p25
    let p27 := fun hu => k450 hu p26 p19 p12
    let p28 := of_not_ne (fun hu => k48 a2 p27 hu)
    let p29 := fun hu => k176 p25 hu
    let p30 := of_not_ne (fun hu => k73 p29 p24 hu)
    k334 p28 p30
  have k478 : c 12 = 1 → c 36 ≠ 0 → c 18 = 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k477 hu a2 a3 a4
    let p1 := fun hu => k343 a2 hu
    let p2 := of_not_ne (fun hu => k66 hu p0 p1)
    let p3 := fun hu => k297 hu p2
    let p4 := fun hu => k296 hu a4
    let p5 := of_not_ne (fun hu => k430 a0 p0 a1 p3 hu p4)
    let p6 := fun hu => k221 p5 hu
    let p7 := fun hu => k165 a0 hu
    let p8 := of_not_ne (fun hu => k73 a1 p7 hu)
    let p9 := fun hu => k334 hu p8
    let p10 := of_not_ne (fun hu => k48 a3 hu p9)
    let p11 := fun hu => k152 p10 hu
    let p12 := fun hu => k169 hu a4
    k95 p6 p11 p12
  have k479 : c 36 = 2 → c 0 ≠ 1 → c 24 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k126 hu a0
    let p1 := of_not_ne (fun hu => k2 hu a1 p0)
    let p2 := fun hu => k221 p1 hu
    let p3 := fun hu => k334 hu a0
    let p4 := of_not_ne (fun hu => k48 a2 hu p3)
    let p5 := fun hu => k152 p4 hu
    k95 p2 p5 a3
  have k480 : c 35 = 1 → c 22 ≠ 1 → c 48 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k316 hu a0
    let p1 := fun hu => k288 a0 hu
    let p2 := of_not_ne (fun hu => k96 hu p1 a2)
    let p3 := fun hu => k108 hu p2
    let p4 := fun hu => k386 hu a0
    let p5 := fun hu => k385 hu a0
    let p6 := of_not_ne (fun hu => k62 p4 hu p5)
    let p7 := fun hu => k337 p6 hu
    let p8 := of_not_ne (fun hu => k94 p3 p7 hu)
    let p9 := fun hu => k146 hu p8
    let p10 := of_not_ne (fun hu => k32 hu p0 p9)
    let p11 := fun hu => k127 hu p2
    let p12 := fun hu => k149 hu p6
    let p13 := of_not_ne (fun hu => k4 p11 p12 hu)
    let p14 := fun hu => k244 p13 hu
    let p15 := of_not_ne (fun hu => k44 hu a1 p14)
    k157 p10 p15
  have k481 : c 41 = 2 → c 15 ≠ 1 → c 11 ≠ 0 → c 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k172 hu a0
    let p1 := of_not_ne (fun hu => k29 hu a1 p0)
    let p2 := fun hu => k173 hu p1
    let p3 := fun hu => k137 hu a0
    let p4 := of_not_ne (fun hu => k19 a2 hu p3)
    let p5 := fun hu => k122 hu p4
    k5 p2 p5 a3
  have k482 : c 41 = 0 → c 39 ≠ 2 → c 23 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k351 hu
    let p1 := fun hu => k160 hu a0
    let p2 := of_not_ne (fun hu => k80 p1 hu a1)
    let p3 := fun hu => k114 p2 hu
    let p4 := fun hu => k200 hu a0
    let p5 := of_not_ne (fun hu => k45 p4 a2 hu)
    let p6 := fun hu => k206 p5 hu
    k88 p0 p3 p6
  have k483 : c 41 ≠ 2 → c 41 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → c 11 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k86 a1 hu a0)
    let p1 := fun hu => k161 hu p0
    let p2 := fun hu => k403 hu a0 a4 p1
    let p3 := of_not_ne (fun hu => k28 hu a3 p2)
    let p4 := of_not_ne (fun hu => k80 hu p1 a2)
    k248 p3 p4
  have k484 : c 41 = 2 → c 11 ≠ 0 → c 2 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k473 hu a3
    let p1 := fun hu => k202 hu a0
    let p2 := of_not_ne (fun hu => k45 hu p0 p1)
    let p3 := fun hu => k313 p2 hu
    let p4 := of_not_ne (fun hu => k481 a0 hu a1 a2)
    let p5 := fun hu => k112 p4 hu
    let p6 := fun hu => k264 hu a3
    k89 p3 p5 p6
  have k485 : c 14 = 1 → c 18 = 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k477 hu a1 a2 a3
    let p1 := fun hu => k343 a1 hu
    let p2 := of_not_ne (fun hu => k66 hu p0 p1)
    let p3 := fun hu => k98 hu p2
    let p4 := fun hu => k296 hu a3
    let p5 := of_not_ne (fun hu => k40 p3 hu p4)
    let p6 := fun hu => k284 hu a1
    let p7 := fun hu => k274 hu a0
    let p8 := fun hu => k297 hu p2
    let p9 := of_not_ne (fun hu => k16 p8 p7 hu)
    let p10 := fun hu => k304 p9 hu
    let p11 := of_not_ne (fun hu => k441 p8 p0 p7 hu p4)
    let p12 := fun hu => k221 p11 hu
    let p13 := fun hu => k169 hu a3
    let p14 := of_not_ne (fun hu => k95 p12 hu p13)
    let p15 := fun hu => k238 hu a3
    let p16 := of_not_ne (fun hu => k366 p5 p1 p6 p7 p10 hu p14 p15)
    let p17 := fun hu => k124 p11 hu
    let p18 := fun hu => k478 hu p17 a1 a2 a3
    let p19 := of_not_ne (fun hu => k23 hu p18 p10)
    let p20 := fun hu => k326 p19 hu
    let p21 := of_not_ne (fun hu => k458 p16 p20 hu)
    let p22 := fun hu => k189 p19 hu
    let p23 := fun hu => k187 a0 hu
    let p24 := of_not_ne (fun hu => k92 p22 p23 hu)
    k196 p21 p24
  have k486 : c 41 ≠ 0 → c 18 = 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k485 hu a1 a2 a3
    let p1 := fun hu => k477 hu a1 a2 a3
    let p2 := fun hu => k343 a1 hu
    let p3 := of_not_ne (fun hu => k66 hu p1 p2)
    let p4 := fun hu => k210 hu p3
    let p5 := fun hu => k284 hu a1
    let p6 := fun hu => k484 hu p4 p5 a3
    let p7 := of_not_ne (fun hu => k86 a0 hu p6)
    let p8 := fun hu => k161 hu p7
    let p9 := fun hu => k403 hu p6 p4 p8
    let p10 := of_not_ne (fun hu => k28 hu p0 p9)
    let p11 := fun hu => k297 hu p3
    let p12 := fun hu => k296 hu a3
    let p13 := fun hu => k431 hu p1 p11 p12
    let p14 := fun hu => k345 hu
    let p15 := of_not_ne (fun hu => k483 p6 a0 hu p0 p4)
    let p16 := fun hu => k269 hu p15
    let p17 := of_not_ne (fun hu => k72 p14 hu p16)
    let p18 := fun hu => k457 hu a3
    let p19 := of_not_ne (fun hu => k480 p17 hu p18)
    let p20 := fun hu => k335 p19 hu
    let p21 := fun hu => k414 p10 hu p13 p20
    let p22 := fun hu => k478 hu p21 a1 a2 a3
    let p23 := fun hu => k186 p10 hu
    let p24 := of_not_ne (fun hu => k92 p23 p20 hu)
    let p25 := fun hu => k191 hu p24
    let p26 := of_not_ne (fun hu => k23 hu p22 p25)
    let p27 := fun hu => k325 a1 hu
    let p28 := fun hu => k169 hu a3
    let p29 := fun hu => k479 hu p13 a2 p28
    let p30 := of_not_ne (fun hu => k73 p21 hu p29)
    let p31 := fun hu => k177 hu p30
    let p32 := fun hu => k333 hu p30
    let p33 := of_not_ne (fun hu => k372 p21 p27 p31 p1 p5 p4 p25 hu p32 a3)
    let p34 := fun hu => k196 hu p24
    let p35 := of_not_ne (fun hu => k458 p33 hu p34)
    k326 p26 p35
  have k487 : c 18 = 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k485 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => k486 hu a0 a1 a2)
    let p2 := fun hu => k473 hu a2
    let p3 := of_not_ne (fun hu => k482 p1 hu p2)
    let p4 := fun hu => k250 hu p3
    let p5 := of_not_ne (fun hu => k28 hu p0 p4)
    let p6 := fun hu => k477 hu a0 a1 a2
    let p7 := fun hu => k343 a0 hu
    let p8 := of_not_ne (fun hu => k66 hu p6 p7)
    let p9 := fun hu => k297 hu p8
    let p10 := fun hu => k296 hu a2
    let p11 := fun hu => k431 hu p6 p9 p10
    let p12 := fun hu => k345 hu
    let p13 := fun hu => k269 hu p3
    let p14 := of_not_ne (fun hu => k72 p12 hu p13)
    let p15 := fun hu => k457 hu a2
    let p16 := of_not_ne (fun hu => k480 p14 hu p15)
    let p17 := fun hu => k335 p16 hu
    let p18 := fun hu => k414 p5 hu p11 p17
    let p19 := fun hu => k478 hu p18 a0 a1 a2
    let p20 := fun hu => k186 p5 hu
    let p21 := of_not_ne (fun hu => k92 p20 p17 hu)
    let p22 := fun hu => k191 hu p21
    let p23 := of_not_ne (fun hu => k23 hu p19 p22)
    let p24 := fun hu => k325 a0 hu
    let p25 := fun hu => k169 hu a2
    let p26 := fun hu => k479 hu p11 a1 p25
    let p27 := of_not_ne (fun hu => k73 p18 hu p26)
    let p28 := fun hu => k177 hu p27
    let p29 := fun hu => k284 hu a0
    let p30 := fun hu => k135 hu p1
    let p31 := fun hu => k333 hu p27
    let p32 := of_not_ne (fun hu => k372 p18 p24 p28 p6 p29 p30 p22 hu p31 a2)
    let p33 := fun hu => k196 hu p21
    let p34 := of_not_ne (fun hu => k458 p32 hu p33)
    k326 p23 p34
  have k488 : c 14 = 0 → c 2 ≠ 2 → c 41 = 0 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k186 a0 hu
    let p1 := fun hu => k345 hu
    let p2 := fun hu => k473 hu a4
    let p3 := of_not_ne (fun hu => k482 a2 hu p2)
    let p4 := fun hu => k269 hu p3
    let p5 := of_not_ne (fun hu => k72 p1 hu p4)
    let p6 := fun hu => k457 hu a4
    let p7 := of_not_ne (fun hu => k480 p5 hu p6)
    let p8 := fun hu => k335 p7 hu
    let p9 := of_not_ne (fun hu => k92 p0 p8 hu)
    let p10 := fun hu => k191 hu p9
    let p11 := fun hu => k196 hu p9
    let p12 := fun hu => k135 hu a2
    let p13 := fun hu => k273 hu a0
    let p14 := fun hu => k439 a1 p2 p11 p10 p12 p13 hu a4
    let p15 := fun hu => k169 hu a4
    let p16 := of_not_ne (fun hu => k95 p14 hu p15)
    let p17 := fun hu => k81 hu p3
    let p18 := of_not_ne (fun hu => k375 a0 p10 hu p16 p17 a4)
    let p19 := of_not_ne (fun hu => k458 p18 hu p11)
    let p20 := fun hu => k326 hu p19
    let p21 := fun hu => k222 hu p16
    let p22 := fun hu => k373 hu p13 p10 p21
    let p23 := fun hu => k479 hu p21 a3 p15
    let p24 := of_not_ne (fun hu => k73 p22 hu p23)
    let p25 := fun hu => k165 hu p24
    k23 p20 p25 p10
  have k489 : c 36 = 2 → c 33 ≠ 2 → c 2 ≠ 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k334 hu a0
    let p1 := of_not_ne (fun hu => k48 a3 hu p0)
    let p2 := fun hu => k266 hu p1
    let p3 := of_not_ne (fun hu => k5 hu p2 a2)
    let p4 := fun hu => k282 p3 hu
    let p5 := fun hu => k487 hu a3 a4
    let p6 := of_not_ne (fun hu => k33 p4 hu p5)
    let p7 := fun hu => k169 hu a4
    let p8 := of_not_ne (fun hu => k479 a0 hu a3 p7)
    let p9 := fun hu => k208 p8 hu
    let p10 := fun hu => k296 hu a4
    let p11 := of_not_ne (fun hu => k40 hu p9 p10)
    let p12 := fun hu => k98 p11 hu
    let p13 := of_not_ne (fun hu => k66 p12 hu a1)
    k342 p6 p13
  have k490 : c 33 ≠ 0 → c 12 = 1 → c 33 ≠ 2 → c 2 ≠ 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k165 a1 hu
    let p1 := fun hu => k489 hu a2 a3 a4 a5
    let p2 := of_not_ne (fun hu => k73 hu p0 p1)
    let p3 := fun hu => k176 hu p2
    let p4 := of_not_ne (fun hu => k66 a0 hu a2)
    let p5 := fun hu => k473 hu a5
    let p6 := fun hu => k437 hu p4 a3 p5 a4 a5
    let p7 := of_not_ne (fun hu => k70 p3 p6 hu)
    let p8 := fun hu => k287 p7 hu
    let p9 := fun hu => k327 a1 hu
    let p10 := fun hu => k342 hu p4
    let p11 := fun hu => k143 hu p7
    k410 p8 p9 p10 a0 p11 p5 a5
  have k491 : c 12 = 1 → c 33 ≠ 2 → c 10 ≠ 1 → c 2 ≠ 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k165 a0 hu
    let p1 := fun hu => k489 hu a1 a3 a4 a5
    let p2 := of_not_ne (fun hu => k73 hu p0 p1)
    let p3 := of_not_ne (fun hu => k490 hu a0 a1 a3 a4 a5)
    let p4 := fun hu => k297 hu p3
    let p5 := fun hu => k26 a0 hu
    let p6 := of_not_ne (fun hu => k373 p2 p4 p5 hu)
    let p7 := fun hu => k67 p3 hu
    let p8 := fun hu => k296 hu a5
    k431 p6 p7 p4 p8
  have k492 : c 12 ≠ 2 → c 2 ≠ 2 → c 41 = 0 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k135 hu a2
    let p1 := fun hu => k488 hu a1 a2 a3 a4
    let p2 := fun hu => k473 hu a4
    let p3 := of_not_ne (fun hu => k482 a2 hu p2)
    let p4 := fun hu => k250 hu p3
    let p5 := of_not_ne (fun hu => k28 p1 hu p4)
    let p6 := fun hu => k280 hu p5
    let p7 := of_not_ne (fun hu => k19 p0 p6 hu)
    let p8 := fun hu => k212 p7 hu
    let p9 := fun hu => k274 hu p5
    let p10 := fun hu => k491 hu p8 p9 a1 a3 a4
    let p11 := of_not_ne (fun hu => k23 hu p10 a0)
    let p12 := fun hu => k326 p11 hu
    let p13 := fun hu => k164 p11 hu
    let p14 := fun hu => k489 hu p8 a1 a3 a4
    let p15 := of_not_ne (fun hu => k73 p13 hu p14)
    let p16 := fun hu => k177 hu p15
    let p17 := fun hu => k189 p11 hu
    let p18 := fun hu => k187 p5 hu
    let p19 := of_not_ne (fun hu => k92 p17 p18 hu)
    let p20 := fun hu => k196 hu p19
    let p21 := fun hu => k458 hu p12 p20
    let p22 := fun hu => k357 hu p12 p16 p21
    let p23 := fun hu => k302 hu p11
    let p24 := fun hu => k125 hu p15
    let p25 := fun hu => k296 hu a4
    let p26 := fun hu => k371 hu p23 p24 p25
    let p27 := fun hu => k333 hu p15
    let p28 := of_not_ne (fun hu => k48 a3 p27 hu)
    let p29 := fun hu => k184 hu p28
    k369 a1 p22 p13 p26 p29 p0 p21 p27 a4
  have k493 : c 2 ≠ 2 → c 41 = 0 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k488 hu a0 a1 a2 a3
    let p1 := fun hu => k473 hu a3
    let p2 := of_not_ne (fun hu => k482 a1 hu p1)
    let p3 := fun hu => k250 hu p2
    let p4 := of_not_ne (fun hu => k28 p0 hu p3)
    let p5 := fun hu => k187 p4 hu
    let p6 := of_not_ne (fun hu => k492 hu a0 a1 a2 a3)
    let p7 := fun hu => k191 p6 hu
    let p8 := of_not_ne (fun hu => k92 hu p5 p7)
    let p9 := fun hu => k194 hu p8
    let p10 := fun hu => k328 p6 hu
    let p11 := fun hu => k274 hu p4
    let p12 := fun hu => k304 hu p6
    let p13 := of_not_ne (fun hu => k16 hu p11 p12)
    let p14 := fun hu => k297 p13 hu
    let p15 := fun hu => k135 hu a1
    let p16 := fun hu => k280 hu p4
    let p17 := of_not_ne (fun hu => k19 p15 p16 hu)
    let p18 := fun hu => k212 p17 hu
    let p19 := of_not_ne (fun hu => k66 p14 hu p18)
    let p20 := fun hu => k342 hu p19
    let p21 := of_not_ne (fun hu => k409 p9 p10 p14 p20 a3 hu p1)
    let p22 := fun hu => k437 hu p19 a0 p1 a2 a3
    k387 p21 p1 p9 p10 p22 a3
  have k494 : c 41 = 0 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k493 hu a0 a1 a2)
    let p1 := fun hu => k267 p0 hu
    let p2 := of_not_ne (fun hu => k48 a1 hu p1)
    let p3 := fun hu => k333 p2 hu
    let p4 := fun hu => k135 hu a0
    let p5 := fun hu => k123 p0 hu
    let p6 := of_not_ne (fun hu => k19 p4 hu p5)
    let p7 := fun hu => k211 p6 hu
    let p8 := fun hu => k280 p6 hu
    let p9 := fun hu => k473 hu a2
    let p10 := of_not_ne (fun hu => k482 a0 hu p9)
    let p11 := fun hu => k250 hu p10
    let p12 := of_not_ne (fun hu => k28 hu p8 p11)
    let p13 := fun hu => k273 hu p12
    let p14 := fun hu => k296 hu a2
    let p15 := fun hu => k431 hu p7 p13 p14
    let p16 := fun hu => k169 hu a2
    let p17 := fun hu => k479 hu p15 a1 p16
    let p18 := of_not_ne (fun hu => k73 hu p3 p17)
    let p19 := fun hu => k186 p12 hu
    let p20 := fun hu => k345 hu
    let p21 := fun hu => k269 hu p10
    let p22 := of_not_ne (fun hu => k72 p20 hu p21)
    let p23 := fun hu => k457 hu a2
    let p24 := of_not_ne (fun hu => k480 p22 hu p23)
    let p25 := fun hu => k335 p24 hu
    let p26 := of_not_ne (fun hu => k92 p19 p25 hu)
    let p27 := fun hu => k191 hu p26
    k373 p18 p13 p27 p15
  have k495 : c 15 = 1 → c 41 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k112 a0 hu
    let p1 := fun hu => k264 hu a2
    let p2 := of_not_ne (fun hu => k89 hu p0 p1)
    let p3 := fun hu => k313 hu p2
    let p4 := fun hu => k473 hu a2
    let p5 := fun hu => k171 a0 hu
    let p6 := of_not_ne (fun hu => k86 a1 p5 hu)
    let p7 := fun hu => k202 hu p6
    k45 p3 p4 p7
  have k496 : c 44 = 0 → c 12 ≠ 1 → c 33 ≠ 0 → c 18 ≠ 1 → c 20 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k194 hu a0
    let p1 := fun hu => k189 hu a0
    let p2 := of_not_ne (fun hu => k23 p1 a1 hu)
    let p3 := fun hu => k328 p2 hu
    let p4 := fun hu => k473 hu a5
    k409 p0 p3 a2 a3 a5 a4 p4
  have k497 : c 44 = 1 → c 33 ≠ 0 → c 18 ≠ 1 → c 20 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k347 hu
    let p1 := fun hu => k345 hu
    let p2 := fun hu => k335 hu a0
    let p3 := fun hu => k457 hu a4
    let p4 := fun hu => k480 hu p2 p3
    let p5 := of_not_ne (fun hu => k72 p1 p4 hu)
    let p6 := fun hu => k130 hu p5
    let p7 := of_not_ne (fun hu => k13 hu p0 p6)
    let p8 := fun hu => k309 hu p7
    let p9 := fun hu => k195 hu a0
    let p10 := of_not_ne (fun hu => k12 p8 p9 hu)
    let p11 := fun hu => k473 hu a4
    let p12 := of_not_ne (fun hu => k409 p8 hu a1 a2 a4 a3 p11)
    k235 p10 p12
  have k498 : c 12 = 1 → c 26 ≠ 2 → c 11 = 0 → c 38 ≠ 1 → c 47 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k303 hu a0
    let p1 := fun hu => k26 a0 hu
    k356 a2 p0 a3 p1 a1 a4 a5
  have k499 : c 41 = 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k87 hu a0
    let p1 := fun hu => k495 hu p0 a2
    let p2 := fun hu => k172 hu a0
    let p3 := of_not_ne (fun hu => k29 hu p1 p2)
    let p4 := fun hu => k215 p3 hu
    let p5 := fun hu => k169 hu a2
    let p6 := of_not_ne (fun hu => k95 p4 hu p5)
    let p7 := fun hu => k152 hu p6
    let p8 := of_not_ne (fun hu => k48 a1 p7 hu)
    let p9 := fun hu => k267 hu p8
    let p10 := of_not_ne (fun hu => k481 a0 p1 hu p9)
    let p11 := fun hu => k279 p10 hu
    let p12 := fun hu => k111 p3 hu
    let p13 := fun hu => k264 hu a2
    let p14 := of_not_ne (fun hu => k89 p12 hu p13)
    let p15 := fun hu => k231 hu p14
    let p16 := fun hu => k184 hu p8
    let p17 := fun hu => k473 hu a2
    let p18 := fun hu => k173 hu p3
    let p19 := fun hu => k398 hu p18 p16 p7
    let p20 := fun hu => k487 hu a1 a2
    let p21 := of_not_ne (fun hu => k33 hu p19 p20)
    let p22 := fun hu => k391 hu p16 p17 p21 a2
    let p23 := fun hu => k498 hu p22 p10 p15 p6 a2
    let p24 := fun hu => k210 p10 hu
    let p25 := fun hu => k496 hu p23 p24 p19 p16 a2
    let p26 := fun hu => k497 hu p24 p19 p16 a2
    let p27 := of_not_ne (fun hu => k92 p25 p26 hu)
    let p28 := fun hu => k191 hu p27
    let p29 := fun hu => k367 hu p15 p28 p22 p6 a2
    let p30 := fun hu => k188 hu p27
    k28 p11 p29 p30
  have k500 : c 12 = 0 → c 0 ≠ 0 → c 10 ≠ 1 → c 36 ≠ 2 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k302 hu a0
    let p1 := of_not_ne (fun hu => k441 p0 hu a2 a1 a4)
    let p2 := fun hu => k164 a0 hu
    let p3 := of_not_ne (fun hu => k73 p2 hu a3)
    let p4 := fun hu => k125 hu p3
    k371 p1 p0 p4 a4
  have k501 : c 20 ≠ 2 → c 18 ≠ 1 → c 44 ≠ 0 → c 11 = 0 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k210 a3 hu
    let p1 := fun hu => k279 a3 hu
    let p2 := fun hu => k497 hu p0 a1 a0 a5
    let p3 := of_not_ne (fun hu => k92 a2 p2 hu)
    let p4 := fun hu => k188 hu p3
    let p5 := of_not_ne (fun hu => k28 p1 hu p4)
    let p6 := fun hu => k274 hu p5
    let p7 := fun hu => k296 hu a5
    let p8 := fun hu => k352 hu p0 p6 p7
    let p9 := fun hu => k487 hu a4 a5
    let p10 := of_not_ne (fun hu => k33 hu a1 p9)
    let p11 := fun hu => k323 p10 hu
    let p12 := of_not_ne (fun hu => k37 p11 hu a0)
    let p13 := fun hu => k183 p12 hu
    let p14 := of_not_ne (fun hu => k48 a4 p13 hu)
    let p15 := fun hu => k334 p14 hu
    let p16 := fun hu => k500 hu p8 p6 p15 p7
    let p17 := fun hu => k191 hu p3
    let p18 := of_not_ne (fun hu => k23 p16 hu p17)
    let p19 := fun hu => k165 p18 hu
    let p20 := of_not_ne (fun hu => k73 hu p19 p15)
    let p21 := fun hu => k176 hu p20
    let p22 := fun hu => k327 p18 hu
    let p23 := fun hu => k473 hu a5
    let p24 := of_not_ne (fun hu => k410 hu p22 a1 p0 a0 p23 a5)
    let p25 := fun hu => k84 hu p24
    let p26 := fun hu => k142 p12 hu
    let p27 := fun hu => k391 hu a0 p23 p10 a5
    let p28 := fun hu => k357 hu p25 p26 p27
    let p29 := fun hu => k310 p10 hu
    let p30 := fun hu => k354 hu p29 a1 a0
    k474 p21 p17 p19 p28 p27 p30 p26 a0
  have k502 : c 18 ≠ 1 → c 44 ≠ 0 → c 11 = 0 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k501 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k184 p0 hu
    let p2 := of_not_ne (fun hu => k48 a3 hu p1)
    let p3 := fun hu => k152 p2 hu
    let p4 := fun hu => k169 hu a4
    let p5 := of_not_ne (fun hu => k95 hu p3 p4)
    let p6 := fun hu => k215 hu p5
    let p7 := fun hu => k135 a2 hu
    let p8 := fun hu => k495 hu p7 a4
    let p9 := fun hu => k39 hu p0
    let p10 := of_not_ne (fun hu => k450 p2 p9 hu a0)
    let p11 := fun hu => k175 p10 hu
    k29 p6 p8 p11
  have k503 : c 2 = 2 → c 15 ≠ 1 → c 24 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k175 a0 hu
    let p1 := of_not_ne (fun hu => k29 hu a1 p0)
    let p2 := fun hu => k215 p1 hu
    let p3 := fun hu => k267 a0 hu
    let p4 := of_not_ne (fun hu => k48 a2 hu p3)
    let p5 := fun hu => k152 p4 hu
    k95 p2 p5 a3
  have k504 : c 11 = 0 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k121 hu a0
    let p1 := fun hu => k135 a0 hu
    let p2 := fun hu => k495 hu p1 a2
    let p3 := fun hu => k169 hu a2
    let p4 := fun hu => k503 hu p2 a1 p3
    let p5 := of_not_ne (fun hu => k5 p0 hu p4)
    let p6 := fun hu => k283 p5 hu
    let p7 := of_not_ne (fun hu => k502 p6 hu a0 a1 a2)
    let p8 := fun hu => k210 a0 hu
    let p9 := fun hu => k266 p5 hu
    let p10 := of_not_ne (fun hu => k48 a1 p9 hu)
    let p11 := fun hu => k184 hu p10
    let p12 := of_not_ne (fun hu => k496 p7 hu p8 p6 p11 a2)
    let p13 := fun hu => k26 p12 hu
    let p14 := fun hu => k165 p12 hu
    let p15 := fun hu => k194 hu p7
    let p16 := fun hu => k473 hu a2
    let p17 := of_not_ne (fun hu => k409 p15 hu p8 p6 a2 p11 p16)
    let p18 := fun hu => k84 hu p17
    let p19 := fun hu => k487 hu a1 a2
    let p20 := of_not_ne (fun hu => k33 hu p6 p19)
    let p21 := fun hu => k323 p20 hu
    let p22 := of_not_ne (fun hu => k37 p21 hu p11)
    let p23 := fun hu => k142 p22 hu
    let p24 := fun hu => k391 hu p11 p16 p20 a2
    let p25 := fun hu => k357 hu p18 p23 p24
    let p26 := fun hu => k310 p20 hu
    let p27 := fun hu => k354 hu p26 p6 p11
    let p28 := of_not_ne (fun hu => k474 hu p13 p14 p25 p24 p27 p23 p11)
    let p29 := fun hu => k334 p10 hu
    let p30 := of_not_ne (fun hu => k73 hu p14 p29)
    k176 p28 p30
  have k505 : c 18 ≠ 1 → c 20 ≠ 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k487 hu a2 a3
    let p1 := of_not_ne (fun hu => k33 hu a0 p0)
    let p2 := fun hu => k341 p1 hu
    let p3 := fun hu => k494 hu a2 a3
    let p4 := fun hu => k495 hu p3 a3
    let p5 := fun hu => k169 hu a3
    let p6 := fun hu => k503 hu p4 a2 p5
    let p7 := fun hu => k504 hu a2 a3
    let p8 := of_not_ne (fun hu => k374 p1 hu p6 p7)
    let p9 := fun hu => k298 hu p8
    let p10 := fun hu => k296 hu a3
    let p11 := fun hu => k352 hu p2 p9 p10
    let p12 := fun hu => k323 p1 hu
    let p13 := fun hu => k450 hu p12 p6 a0
    let p14 := of_not_ne (fun hu => k48 a2 p13 hu)
    let p15 := fun hu => k334 p14 hu
    let p16 := fun hu => k500 hu p11 p9 p15 p10
    let p17 := fun hu => k69 p8 hu
    let p18 := fun hu => k490 p2 hu p17 p6 a2 a3
    let p19 := of_not_ne (fun hu => k23 p16 p18 hu)
    let p20 := fun hu => k496 hu p18 p2 a0 a1 a3
    let p21 := fun hu => k497 hu p2 a0 a1 a3
    let p22 := of_not_ne (fun hu => k92 p20 p21 hu)
    k191 p19 p22
  have k506 : c 44 = 1 → c 11 ≠ 0 → c 41 ≠ 2 → c 41 ≠ 0 → c 48 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k345 hu
    let p1 := fun hu => k335 hu a0
    let p2 := fun hu => k480 hu p1 a4
    let p3 := of_not_ne (fun hu => k72 p0 p2 hu)
    let p4 := fun hu => k187 hu a0
    let p5 := of_not_ne (fun hu => k483 a2 a3 hu p4 a1)
    k269 p3 p5
  have k507 : c 44 = 2 → c 24 = 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k267 hu a1
    let p1 := fun hu => k473 hu a3
    let p2 := fun hu => k196 hu a0
    let p3 := fun hu => k191 hu a0
    let p4 := fun hu => k504 hu a2 a3
    let p5 := fun hu => k184 hu a1
    let p6 := of_not_ne (fun hu => k505 hu p5 a2 a3)
    let p7 := fun hu => k342 p6 hu
    let p8 := fun hu => k494 hu a2 a3
    let p9 := fun hu => k499 hu a2 a3
    let p10 := of_not_ne (fun hu => k86 p8 hu p9)
    let p11 := fun hu => k136 hu p10
    let p12 := of_not_ne (fun hu => k19 p4 p11 hu)
    let p13 := fun hu => k212 p12 hu
    let p14 := of_not_ne (fun hu => k66 hu p7 p13)
    let p15 := fun hu => k297 hu p14
    let p16 := fun hu => k439 p0 p1 p2 p3 p4 p15 hu a3
    let p17 := fun hu => k153 a1 hu
    let p18 := of_not_ne (fun hu => k95 p16 hu p17)
    let p19 := fun hu => k161 hu p10
    let p20 := of_not_ne (fun hu => k383 a0 hu p18 p19 a3)
    let p21 := of_not_ne (fun hu => k458 p20 hu p2)
    let p22 := fun hu => k326 hu p21
    let p23 := fun hu => k296 hu a3
    let p24 := fun hu => k431 hu p7 p15 p23
    let p25 := fun hu => k373 hu p15 p3 p24
    let p26 := fun hu => k334 a1 hu
    let p27 := of_not_ne (fun hu => k73 p25 hu p26)
    let p28 := fun hu => k165 hu p27
    k23 p22 p28 p3
  have k508 : c 24 = 2 → c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k184 hu a0
    let p1 := of_not_ne (fun hu => k505 hu p0 a1 a2)
    let p2 := fun hu => k342 p1 hu
    let p3 := fun hu => k504 hu a1 a2
    let p4 := fun hu => k494 hu a1 a2
    let p5 := fun hu => k499 hu a1 a2
    let p6 := of_not_ne (fun hu => k86 p4 hu p5)
    let p7 := fun hu => k136 hu p6
    let p8 := of_not_ne (fun hu => k19 p3 p7 hu)
    let p9 := fun hu => k212 p8 hu
    let p10 := of_not_ne (fun hu => k66 hu p2 p9)
    let p11 := fun hu => k297 hu p10
    let p12 := fun hu => k457 hu a2
    let p13 := fun hu => k506 hu p3 p5 p4 p12
    let p14 := fun hu => k507 hu a0 a1 a2
    let p15 := of_not_ne (fun hu => k92 hu p13 p14)
    let p16 := fun hu => k186 hu p15
    let p17 := fun hu => k161 hu p6
    let p18 := fun hu => k403 hu p5 p3 p17
    let p19 := of_not_ne (fun hu => k28 p16 hu p18)
    let p20 := fun hu => k274 hu p19
    let p21 := fun hu => k189 hu p15
    let p22 := fun hu => k267 hu a0
    let p23 := fun hu => k491 hu p9 p20 p22 a1 a2
    let p24 := of_not_ne (fun hu => k23 p21 p23 hu)
    let p25 := fun hu => k304 hu p24
    k16 p11 p20 p25
  have k509 : c 24 ≠ 0 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k508 hu a0 a1
    let p1 := of_not_ne (fun hu => k48 a0 hu p0)
    let p2 := fun hu => k333 p1 hu
    let p3 := fun hu => k504 hu a0 a1
    let p4 := fun hu => k494 hu a0 a1
    let p5 := fun hu => k499 hu a0 a1
    let p6 := of_not_ne (fun hu => k86 p4 hu p5)
    let p7 := fun hu => k136 hu p6
    let p8 := of_not_ne (fun hu => k19 p3 p7 hu)
    let p9 := fun hu => k212 p8 hu
    let p10 := fun hu => k495 hu p4 a1
    let p11 := fun hu => k169 hu a1
    let p12 := fun hu => k503 hu p10 a0 p11
    let p13 := fun hu => k489 hu p9 p12 a0 a1
    let p14 := of_not_ne (fun hu => k73 hu p2 p13)
    let p15 := fun hu => k266 hu p1
    let p16 := of_not_ne (fun hu => k5 hu p15 p12)
    let p17 := fun hu => k282 p16 hu
    let p18 := fun hu => k487 hu a0 a1
    let p19 := of_not_ne (fun hu => k33 p17 hu p18)
    let p20 := fun hu => k342 p19 hu
    let p21 := of_not_ne (fun hu => k66 hu p20 p9)
    let p22 := fun hu => k297 hu p21
    let p23 := fun hu => k296 hu a1
    let p24 := fun hu => k431 hu p20 p22 p23
    let p25 := fun hu => k457 hu a1
    let p26 := fun hu => k506 hu p3 p5 p4 p25
    let p27 := fun hu => k414 hu p14 p24 p26
    let p28 := fun hu => k152 p1 hu
    let p29 := of_not_ne (fun hu => k95 hu p28 p11)
    let p30 := fun hu => k221 hu p29
    let p31 := of_not_ne (fun hu => k441 p22 p20 hu p30 p23)
    let p32 := fun hu => k274 p31 hu
    let p33 := fun hu => k161 hu p6
    let p34 := fun hu => k403 hu p5 p3 p33
    k28 p27 p32 p34
  have k510 : c 33 = 0 → c 14 ≠ 1 → c 33 ≠ 1 → c 2 ≠ 2 → c 44 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k509 hu a5)
    let p1 := fun hu => k332 p0 hu
    let p2 := fun hu => k341 hu a0
    let p3 := fun hu => k49 p0 hu
    let p4 := fun hu => k361 hu p2 a3 p3
    let p5 := fun hu => k363 hu p4 p1 p3
    let p6 := fun hu => k210 hu a0
    let p7 := fun hu => k265 hu p0
    let p8 := of_not_ne (fun hu => k5 p7 hu a3)
    let p9 := fun hu => k122 p8 hu
    let p10 := of_not_ne (fun hu => k19 p6 p9 hu)
    let p11 := fun hu => k281 p10 hu
    let p12 := of_not_ne (fun hu => k28 hu a1 p11)
    let p13 := fun hu => k186 p12 hu
    let p14 := of_not_ne (fun hu => k92 p13 a4 hu)
    let p15 := fun hu => k191 hu p14
    let p16 := of_not_ne (fun hu => k372 p1 p4 p5 a2 a3 p6 p15 hu p3 a5)
    let p17 := fun hu => k196 hu p14
    let p18 := of_not_ne (fun hu => k458 p16 hu p17)
    let p19 := fun hu => k326 hu p18
    let p20 := of_not_ne (fun hu => k23 p19 hu p15)
    let p21 := fun hu => k165 p20 hu
    let p22 := fun hu => k285 hu p18
    let p23 := of_not_ne (fun hu => k70 p22 p5 hu)
    let p24 := fun hu => k178 p23 hu
    k73 p1 p21 p24
  have k511 : c 14 ≠ 1 → c 33 ≠ 1 → c 2 ≠ 2 → c 44 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k509 hu a4)
    let p1 := fun hu => k265 hu p0
    let p2 := of_not_ne (fun hu => k5 p1 hu a2)
    let p3 := fun hu => k122 p2 hu
    let p4 := fun hu => k510 hu a0 a1 a2 a3 a4
    let p5 := of_not_ne (fun hu => k66 p4 a1 hu)
    let p6 := fun hu => k212 hu p5
    let p7 := of_not_ne (fun hu => k19 hu p3 p6)
    let p8 := fun hu => k279 p7 hu
    let p9 := of_not_ne (fun hu => k28 p8 a0 hu)
    let p10 := fun hu => k188 p9 hu
    let p11 := of_not_ne (fun hu => k92 hu a3 p10)
    let p12 := fun hu => k332 p0 hu
    let p13 := fun hu => k151 p0 hu
    let p14 := fun hu => k169 hu a4
    let p15 := of_not_ne (fun hu => k95 p13 hu p14)
    let p16 := fun hu => k222 hu p15
    let p17 := fun hu => k296 hu a4
    let p18 := fun hu => k384 hu p4 p12 p16 p17
    let p19 := fun hu => k283 p2 hu
    let p20 := of_not_ne (fun hu => k496 p11 p18 p4 p19 hu a4)
    let p21 := fun hu => k473 hu a4
    let p22 := fun hu => k194 hu p11
    let p23 := fun hu => k189 hu p11
    let p24 := of_not_ne (fun hu => k23 p23 p18 hu)
    let p25 := fun hu => k328 p24 hu
    let p26 := of_not_ne (fun hu => k387 p20 p21 p22 p25 hu a4)
    let p27 := fun hu => k166 p24 hu
    let p28 := of_not_ne (fun hu => k73 p12 hu p27)
    k177 p26 p28
  have k512 : c 12 = 0 → c 26 = 2 → c 44 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k326 a0 hu
    let p1 := of_not_ne (fun hu => k458 a1 p0 hu)
    let p2 := fun hu => k189 a0 hu
    let p3 := of_not_ne (fun hu => k92 p2 a2 hu)
    k196 p1 p3
  have k513 : c 10 ≠ 0 → c 33 ≠ 1 → c 2 ≠ 2 → c 44 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k511 hu a1 a2 a3 a4)
    let p1 := fun hu => k274 hu p0
    let p2 := of_not_ne (fun hu => k16 a0 p1 hu)
    let p3 := fun hu => k299 p2 hu
    let p4 := fun hu => k304 p2 hu
    let p5 := of_not_ne (fun hu => k509 hu a4)
    let p6 := fun hu => k151 p5 hu
    let p7 := fun hu => k169 hu a4
    let p8 := of_not_ne (fun hu => k95 p6 hu p7)
    let p9 := of_not_ne (fun hu => k376 p3 a1 a2 p1 p4 hu p8 a4)
    let p10 := fun hu => k512 hu p9 a3
    let p11 := of_not_ne (fun hu => k23 p10 hu p4)
    let p12 := fun hu => k327 p11 hu
    let p13 := fun hu => k181 p9 hu
    let p14 := of_not_ne (fun hu => k82 hu p12 p13)
    let p15 := fun hu => k285 hu p14
    let p16 := fun hu => k296 hu a4
    let p17 := of_not_ne (fun hu => k441 a0 a1 p1 hu p16)
    let p18 := of_not_ne (fun hu => k352 p17 hu p1 p16)
    let p19 := fun hu => k341 hu p18
    let p20 := fun hu => k49 p5 hu
    let p21 := fun hu => k361 hu p19 a2 p20
    let p22 := fun hu => k332 p5 hu
    let p23 := fun hu => k363 hu p21 p22 p20
    let p24 := fun hu => k165 p11 hu
    let p25 := of_not_ne (fun hu => k73 p22 p24 hu)
    let p26 := fun hu => k178 hu p25
    k70 p15 p23 p26
  have k514 : c 33 ≠ 1 → c 2 ≠ 2 → c 44 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k473 hu a3
    let p1 := of_not_ne (fun hu => k509 hu a3)
    let p2 := fun hu => k265 hu p1
    let p3 := of_not_ne (fun hu => k5 p2 hu a1)
    let p4 := fun hu => k283 p3 hu
    let p5 := of_not_ne (fun hu => k513 hu a0 a1 a2 a3)
    let p6 := fun hu => k297 p5 hu
    let p7 := of_not_ne (fun hu => k66 p6 a0 hu)
    let p8 := fun hu => k343 hu p7
    let p9 := of_not_ne (fun hu => k33 hu p4 p8)
    let p10 := fun hu => k302 p5 hu
    let p11 := fun hu => k332 p1 hu
    let p12 := fun hu => k151 p1 hu
    let p13 := fun hu => k169 hu a3
    let p14 := of_not_ne (fun hu => k95 p12 hu p13)
    let p15 := fun hu => k222 hu p14
    let p16 := fun hu => k296 hu a3
    let p17 := fun hu => k384 hu p6 p11 p15 p16
    let p18 := of_not_ne (fun hu => k23 p10 p17 hu)
    let p19 := fun hu => k191 p18 hu
    let p20 := of_not_ne (fun hu => k92 hu a2 p19)
    let p21 := fun hu => k194 hu p20
    let p22 := fun hu => k328 p18 hu
    let p23 := fun hu => k197 hu p5
    let p24 := of_not_ne (fun hu => k2 p23 p15 hu)
    let p25 := fun hu => k126 p24 hu
    let p26 := of_not_ne (fun hu => k73 p11 hu p25)
    let p27 := fun hu => k177 hu p26
    k393 p0 p9 p21 p22 p27 a3
  have k515 : c 2 ≠ 2 → c 44 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k473 hu a2
    let p1 := of_not_ne (fun hu => k514 hu a0 a1 a2)
    let p2 := fun hu => k342 hu p1
    let p3 := of_not_ne (fun hu => k509 hu a2)
    let p4 := fun hu => k151 p3 hu
    let p5 := fun hu => k169 hu a2
    let p6 := of_not_ne (fun hu => k95 p4 hu p5)
    let p7 := fun hu => k222 hu p6
    let p8 := fun hu => k296 hu a2
    let p9 := of_not_ne (fun hu => k371 p1 hu p7 p8)
    let p10 := fun hu => k302 p9 hu
    let p11 := fun hu => k67 hu p1
    let p12 := fun hu => k332 p3 hu
    let p13 := fun hu => k384 hu p11 p12 p7 p8
    let p14 := of_not_ne (fun hu => k23 p10 p13 hu)
    let p15 := fun hu => k476 p14 p11 hu a2
    let p16 := of_not_ne (fun hu => k33 hu p2 p15)
    let p17 := fun hu => k191 p14 hu
    let p18 := of_not_ne (fun hu => k92 hu a1 p17)
    let p19 := fun hu => k194 hu p18
    let p20 := fun hu => k328 p14 hu
    let p21 := fun hu => k298 hu p1
    let p22 := fun hu => k352 hu p11 p21 p8
    let p23 := of_not_ne (fun hu => k2 p22 p7 hu)
    let p24 := fun hu => k126 p23 hu
    let p25 := of_not_ne (fun hu => k73 p12 hu p24)
    let p26 := fun hu => k177 hu p25
    k393 p0 p16 p19 p20 p26 a2
  have k516 : c 12 = 2 → c 44 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k473 hu a2
    let p1 := fun hu => k191 a0 hu
    let p2 := of_not_ne (fun hu => k92 hu a1 p1)
    let p3 := fun hu => k194 hu p2
    let p4 := fun hu => k328 a0 hu
    let p5 := of_not_ne (fun hu => k509 hu a2)
    let p6 := fun hu => k332 p5 hu
    let p7 := fun hu => k166 a0 hu
    let p8 := of_not_ne (fun hu => k73 p6 hu p7)
    let p9 := fun hu => k177 hu p8
    let p10 := fun hu => k393 p0 hu p3 p4 p9 a2
    let p11 := of_not_ne (fun hu => k515 hu a1 a2)
    let p12 := fun hu => k7 hu p11
    let p13 := fun hu => k387 hu p0 p3 p4 p9 a2
    let p14 := fun hu => k49 p5 hu
    let p15 := fun hu => k398 hu p12 p13 p14
    let p16 := fun hu => k284 p11 hu
    k33 p10 p15 p16
  have k517 : c 12 = 0 → c 44 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k345 hu
    let p1 := fun hu => k189 a0 hu
    let p2 := of_not_ne (fun hu => k92 p1 a1 hu)
    let p3 := fun hu => k512 a0 hu a1
    let p4 := of_not_ne (fun hu => k509 hu a2)
    let p5 := fun hu => k151 p4 hu
    let p6 := fun hu => k169 hu a2
    let p7 := of_not_ne (fun hu => k95 p5 hu p6)
    let p8 := of_not_ne (fun hu => k383 p2 p3 p7 hu a2)
    let p9 := fun hu => k268 hu p8
    let p10 := of_not_ne (fun hu => k72 p0 p9 hu)
    let p11 := fun hu => k457 hu a2
    let p12 := fun hu => k470 hu p10 p11
    let p13 := fun hu => k471 hu p10 p11
    let p14 := fun hu => k336 hu p2
    k44 p12 p13 p14
  have k518 : c 44 ≠ 1 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k345 hu
    let p1 := fun hu => k517 hu a0 a1
    let p2 := fun hu => k516 hu a0 a1
    let p3 := of_not_ne (fun hu => k23 p1 hu p2)
    let p4 := of_not_ne (fun hu => k509 hu a1)
    let p5 := fun hu => k332 p4 hu
    let p6 := fun hu => k151 p4 hu
    let p7 := fun hu => k169 hu a1
    let p8 := of_not_ne (fun hu => k95 p6 hu p7)
    let p9 := fun hu => k222 hu p8
    let p10 := fun hu => k296 hu a1
    let p11 := of_not_ne (fun hu => k384 p3 hu p5 p9 p10)
    let p12 := fun hu => k210 hu p11
    let p13 := of_not_ne (fun hu => k515 hu a0 a1)
    let p14 := fun hu => k123 p13 hu
    let p15 := of_not_ne (fun hu => k19 p12 hu p14)
    let p16 := fun hu => k280 p15 hu
    let p17 := fun hu => k165 p3 hu
    let p18 := of_not_ne (fun hu => k73 p5 p17 hu)
    let p19 := fun hu => k126 hu p18
    let p20 := of_not_ne (fun hu => k2 hu p9 p19)
    let p21 := fun hu => k197 p20 hu
    let p22 := fun hu => k303 hu p3
    let p23 := of_not_ne (fun hu => k16 p21 p22 hu)
    let p24 := fun hu => k275 p23 hu
    let p25 := of_not_ne (fun hu => k28 hu p16 p24)
    let p26 := fun hu => k178 hu p18
    let p27 := fun hu => k341 hu p11
    let p28 := fun hu => k327 p3 hu
    let p29 := of_not_ne (fun hu => k407 p25 p26 p27 p12 p28 p2 p5 p8 hu a1)
    let p30 := fun hu => k268 hu p29
    let p31 := of_not_ne (fun hu => k72 p0 p30 hu)
    let p32 := fun hu => k457 hu a1
    let p33 := fun hu => k470 hu p31 p32
    let p34 := fun hu => k471 hu p31 p32
    let p35 := fun hu => k186 p25 hu
    let p36 := of_not_ne (fun hu => k92 p35 a0 hu)
    let p37 := fun hu => k336 hu p36
    k44 p33 p34 p37
  have k519 : c 34 ≠ 1 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k509 hu a1)
    let p1 := fun hu => k151 p0 hu
    let p2 := fun hu => k169 hu a1
    let p3 := of_not_ne (fun hu => k95 p1 hu p2)
    let p4 := fun hu => k216 hu p3
    let p5 := fun hu => k265 hu p0
    let p6 := fun hu => k473 hu a1
    let p7 := fun hu => k347 hu
    let p8 := fun hu => k345 hu
    let p9 := of_not_ne (fun hu => k518 hu a1)
    let p10 := fun hu => k335 hu p9
    let p11 := fun hu => k457 hu a1
    let p12 := fun hu => k480 hu p10 p11
    let p13 := of_not_ne (fun hu => k72 p8 p12 hu)
    let p14 := fun hu => k130 hu p13
    let p15 := of_not_ne (fun hu => k13 hu p7 p14)
    let p16 := fun hu => k309 hu p15
    let p17 := fun hu => k195 hu p9
    let p18 := of_not_ne (fun hu => k12 p16 p17 hu)
    let p19 := fun hu => k235 p18 hu
    let p20 := fun hu => k393 p6 hu p16 p19 a0 a1
    let p21 := fun hu => k387 hu p6 p16 p19 a0 a1
    let p22 := fun hu => k49 p0 hu
    let p23 := of_not_ne (fun hu => k399 p5 p20 p21 p16 p19 hu p6 p22 a1)
    let p24 := fun hu => k210 hu p23
    let p25 := fun hu => k398 hu p5 p21 p22
    let p26 := of_not_ne (fun hu => k33 p20 p25 hu)
    let p27 := fun hu => k284 hu p26
    let p28 := fun hu => k481 hu p4 p24 p27
    let p29 := fun hu => k269 p13 hu
    let p30 := fun hu => k482 hu p29 p6
    let p31 := fun hu => k187 hu p9
    k483 p28 p30 p29 p31 p24
  have k520 : c 49 = 2 → False := fun a0 =>
    let p0 := fun hu => k347 hu
    let p1 := fun hu => k345 hu
    let p2 := of_not_ne (fun hu => k518 hu a0)
    let p3 := fun hu => k335 hu p2
    let p4 := fun hu => k457 hu a0
    let p5 := fun hu => k480 hu p3 p4
    let p6 := of_not_ne (fun hu => k72 p1 p5 hu)
    let p7 := fun hu => k130 hu p6
    let p8 := of_not_ne (fun hu => k13 hu p0 p7)
    let p9 := fun hu => k309 hu p8
    let p10 := fun hu => k195 hu p2
    let p11 := of_not_ne (fun hu => k12 p9 p10 hu)
    let p12 := fun hu => k190 hu p2
    let p13 := of_not_ne (fun hu => k509 hu a0)
    let p14 := fun hu => k332 p13 hu
    let p15 := of_not_ne (fun hu => k519 hu a0)
    let p16 := fun hu => k177 p15 hu
    let p17 := of_not_ne (fun hu => k73 p14 p16 hu)
    let p18 := fun hu => k166 hu p17
    let p19 := of_not_ne (fun hu => k23 hu p12 p18)
    let p20 := fun hu => k326 p19 hu
    let p21 := fun hu => k286 p15 hu
    let p22 := of_not_ne (fun hu => k82 p20 p21 hu)
    k235 p11 p22
  have k521 : c 0 = 2 → c 2 ≠ 2 → c 33 = 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k98 hu a2
    let p1 := fun hu => k209 a0 hu
    let p2 := of_not_ne (fun hu => k40 p0 hu p1)
    let p3 := fun hu => k295 p2 hu
    let p4 := fun hu => k520 hu
    let p5 := of_not_ne (fun hu => k97 hu p3 p4)
    let p6 := fun hu => k262 hu p5
    let p7 := fun hu => k167 hu p5
    let p8 := fun hu => k223 a0 hu
    let p9 := of_not_ne (fun hu => k95 p7 hu p8)
    let p10 := fun hu => k216 hu p9
    let p11 := fun hu => k210 hu a2
    let p12 := fun hu => k481 hu p10 p11 a1
    let p13 := of_not_ne (fun hu => k483 p12 hu a3 a4 p11)
    let p14 := of_not_ne (fun hu => k482 p13 a3 hu)
    let p15 := fun hu => k314 p14 hu
    let p16 := fun hu => k170 hu p13
    let p17 := of_not_ne (fun hu => k29 p16 p10 hu)
    let p18 := fun hu => k113 p17 hu
    k89 p6 p15 p18
  have k522 : c 47 = 1 → c 15 ≠ 0 → c 43 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k168 a0 hu
    let p1 := fun hu => k520 hu
    let p2 := of_not_ne (fun hu => k97 hu p0 p1)
    let p3 := fun hu => k262 hu p2
    let p4 := fun hu => k216 hu a0
    let p5 := of_not_ne (fun hu => k29 a1 p4 hu)
    let p6 := fun hu => k113 p5 hu
    k89 p3 a2 p6
  have k523 : c 15 ≠ 0 → c 43 ≠ 1 → c 24 ≠ 1 → c 47 ≠ 0 → c 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k522 hu a0 a1
    let p1 := of_not_ne (fun hu => k95 a3 p0 hu)
    let p2 := fun hu => k153 hu p1
    let p3 := of_not_ne (fun hu => k48 hu a2 p2)
    let p4 := fun hu => k265 hu p3
    let p5 := fun hu => k217 hu p1
    let p6 := of_not_ne (fun hu => k29 a0 hu p5)
    let p7 := fun hu => k174 hu p6
    k5 p4 p7 a4
  have k524 : c 15 = 0 → c 2 ≠ 2 → c 11 ≠ 0 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k30 a0 hu
    let p1 := fun hu => k481 hu p0 a2 a1
    let p2 := fun hu => k170 a0 hu
    k506 a4 a2 p1 p2 a3
  have k525 : c 43 = 1 → c 2 ≠ 2 → c 11 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k112 hu a0
    let p1 := fun hu => k481 hu p0 a2 a1
    let p2 := fun hu => k314 hu a0
    let p3 := fun hu => k482 hu a3 p2
    k483 p1 p3 a3 a4 a2
  have k526 : c 36 = 2 → c 24 = 1 → c 2 ≠ 2 → c 21 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k166 hu a0
    let p1 := of_not_ne (fun hu => k23 hu a6 p0)
    let p2 := fun hu => k326 p1 hu
    let p3 := of_not_ne (fun hu => k82 p2 hu a4)
    let p4 := fun hu => k286 hu p3
    let p5 := fun hu => k178 hu a0
    let p6 := of_not_ne (fun hu => k70 hu p4 p5)
    let p7 := fun hu => k227 hu p6
    let p8 := of_not_ne (fun hu => k392 p3 hu a5)
    let p9 := fun hu => k241 hu p8
    let p10 := of_not_ne (fun hu => k14 p7 hu p9)
    let p11 := fun hu => k117 p10 hu
    let p12 := fun hu => k141 hu p6
    let p13 := fun hu => k183 hu a1
    let p14 := of_not_ne (fun hu => k37 p12 p13 hu)
    let p15 := fun hu => k293 p14 hu
    let p16 := of_not_ne (fun hu => k63 hu p11 p15)
    let p17 := fun hu => k154 hu p16
    let p18 := fun hu => k348 hu
    let p19 := fun hu => k301 hu p8
    let p20 := of_not_ne (fun hu => k15 hu p18 p19)
    let p21 := fun hu => k147 p20 hu
    let p22 := fun hu => k139 p10 hu
    let p23 := of_not_ne (fun hu => k60 p21 p22 hu)
    let p24 := fun hu => k278 hu p23
    let p25 := of_not_ne (fun hu => k51 p17 hu p24)
    let p26 := fun hu => k252 p25 hu
    let p27 := fun hu => k305 hu p16
    let p28 := of_not_ne (fun hu => k450 a1 p12 a2 hu)
    let p29 := fun hu => k311 p28 hu
    let p30 := of_not_ne (fun hu => k56 p27 p29 hu)
    let p31 := fun hu => k107 p30 hu
    let p32 := of_not_ne (fun hu => k61 hu p26 p31)
    let p33 := fun hu => k236 p32 hu
    let p34 := fun hu => k320 hu p30
    let p35 := of_not_ne (fun hu => k40 a3 hu p34)
    let p36 := fun hu => k295 p35 hu
    let p37 := fun hu => k49 hu a1
    let p38 := fun hu => k509 p37 hu
    k97 p33 p36 p38
  have k527 : c 36 = 0 → c 0 ≠ 2 → c 10 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k124 hu a0
    let p1 := of_not_ne (fun hu => k2 p0 hu a1)
    let p2 := fun hu => k198 p1 hu
    let p3 := fun hu => k164 hu a0
    let p4 := of_not_ne (fun hu => k23 p3 a3 hu)
    let p5 := fun hu => k304 hu p4
    k16 a2 p2 p5
  have k528 : c 36 = 2 → c 24 ≠ 0 → c 2 ≠ 2 → c 21 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k526 a0 hu a2 a3 a4 a5 a6
    let p1 := fun hu => k334 hu a0
    k48 a1 p0 p1
  have k529 : c 36 = 1 → c 43 ≠ 1 → c 15 ≠ 0 → c 0 ≠ 2 → c 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k125 hu a0
    let p1 := of_not_ne (fun hu => k2 hu p0 a3)
    let p2 := fun hu => k333 hu a0
    let p3 := of_not_ne (fun hu => k523 a2 a1 p2 hu a4)
    k221 p1 p3
  have k530 : c 2 ≠ 2 → c 33 = 0 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k210 hu a1
    let p1 := fun hu => k524 hu a0 p0 a2 a3
    let p2 := fun hu => k345 hu
    let p3 := fun hu => k335 hu a3
    let p4 := fun hu => k480 hu p3 a2
    let p5 := of_not_ne (fun hu => k72 p2 p4 hu)
    let p6 := fun hu => k269 p5 hu
    let p7 := fun hu => k187 hu a3
    let p8 := fun hu => k525 hu a0 p0 p6 p7
    let p9 := fun hu => k521 hu a0 a1 p6 p7
    let p10 := fun hu => k297 hu a1
    let p11 := fun hu => k190 hu a3
    let p12 := fun hu => k527 hu p9 p10 p11
    let p13 := fun hu => k529 hu p8 p1 p9 a0
    let p14 := of_not_ne (fun hu => k73 p12 p13 hu)
    let p15 := fun hu => k98 hu a1
    let p16 := fun hu => k347 hu
    let p17 := fun hu => k130 hu p5
    let p18 := of_not_ne (fun hu => k13 hu p16 p17)
    let p19 := fun hu => k309 hu p18
    let p20 := fun hu => k195 hu a3
    let p21 := of_not_ne (fun hu => k12 p19 p20 hu)
    let p22 := fun hu => k235 p21 hu
    let p23 := fun hu => k526 p14 hu a0 p15 p22 p19 p11
    let p24 := of_not_ne (fun hu => k528 p14 hu a0 p15 p22 p19 p11)
    let p25 := fun hu => k151 p24 hu
    k523 p1 p8 p23 p25 a0
  have k531 : c 36 = 2 → c 20 ≠ 1 → c 28 ≠ 1 → c 21 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k166 hu a0
    let p1 := of_not_ne (fun hu => k23 hu a6 p0)
    let p2 := fun hu => k326 p1 hu
    let p3 := of_not_ne (fun hu => k82 p2 hu a4)
    let p4 := fun hu => k286 hu p3
    let p5 := fun hu => k178 hu a0
    let p6 := of_not_ne (fun hu => k70 hu p4 p5)
    let p7 := fun hu => k227 hu p6
    let p8 := of_not_ne (fun hu => k392 p3 hu a5)
    let p9 := fun hu => k241 hu p8
    let p10 := of_not_ne (fun hu => k14 p7 hu p9)
    let p11 := fun hu => k117 p10 hu
    let p12 := fun hu => k141 hu p6
    let p13 := of_not_ne (fun hu => k37 p12 a1 hu)
    let p14 := fun hu => k293 p13 hu
    let p15 := of_not_ne (fun hu => k63 hu p11 p14)
    let p16 := fun hu => k154 hu p15
    let p17 := fun hu => k348 hu
    let p18 := fun hu => k301 hu p8
    let p19 := of_not_ne (fun hu => k15 hu p17 p18)
    let p20 := fun hu => k147 p19 hu
    let p21 := fun hu => k139 p10 hu
    let p22 := of_not_ne (fun hu => k60 p20 p21 hu)
    let p23 := fun hu => k278 hu p22
    let p24 := of_not_ne (fun hu => k51 p16 hu p23)
    let p25 := fun hu => k252 p24 hu
    let p26 := fun hu => k305 hu p15
    let p27 := of_not_ne (fun hu => k56 p26 a2 hu)
    let p28 := fun hu => k107 p27 hu
    let p29 := of_not_ne (fun hu => k61 hu p25 p28)
    let p30 := fun hu => k236 p29 hu
    let p31 := fun hu => k320 hu p27
    let p32 := of_not_ne (fun hu => k40 a3 hu p31)
    let p33 := fun hu => k295 p32 hu
    let p34 := fun hu => k520 hu
    k97 p30 p33 p34
  have k532 : c 36 = 0 → c 24 ≠ 2 → c 10 ≠ 0 → c 21 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k332 hu a0
    let p1 := of_not_ne (fun hu => k48 p0 hu a1)
    let p2 := fun hu => k152 p1 hu
    let p3 := of_not_ne (fun hu => k527 a0 hu a2 a4)
    let p4 := fun hu => k223 p3 hu
    let p5 := of_not_ne (fun hu => k95 hu p2 p4)
    let p6 := fun hu => k167 p5 hu
    let p7 := fun hu => k209 p3 hu
    let p8 := of_not_ne (fun hu => k40 a3 hu p7)
    let p9 := fun hu => k295 p8 hu
    let p10 := fun hu => k509 p0 hu
    k97 p6 p9 p10
  have k533 : c 33 = 0 → c 18 ≠ 0 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k530 hu a0 a2 a3)
    let p1 := fun hu => k267 p0 hu
    let p2 := fun hu => k297 hu a0
    let p3 := fun hu => k98 hu a0
    let p4 := fun hu => k190 hu a3
    let p5 := fun hu => k532 hu p1 p2 p3 p4
    let p6 := fun hu => k284 p0 hu
    let p7 := of_not_ne (fun hu => k33 a1 hu p6)
    let p8 := fun hu => k324 p7 hu
    let p9 := fun hu => k311 p7 hu
    let p10 := fun hu => k347 hu
    let p11 := fun hu => k345 hu
    let p12 := fun hu => k335 hu a3
    let p13 := fun hu => k480 hu p12 a2
    let p14 := of_not_ne (fun hu => k72 p11 p13 hu)
    let p15 := fun hu => k130 hu p14
    let p16 := of_not_ne (fun hu => k13 hu p10 p15)
    let p17 := fun hu => k309 hu p16
    let p18 := fun hu => k195 hu a3
    let p19 := of_not_ne (fun hu => k12 p17 p18 hu)
    let p20 := fun hu => k235 p19 hu
    let p21 := fun hu => k531 hu p8 p9 p3 p20 p17 p4
    let p22 := of_not_ne (fun hu => k73 p5 hu p21)
    let p23 := fun hu => k177 hu p22
    let p24 := fun hu => k7 hu p0
    let p25 := fun hu => k333 hu p22
    let p26 := of_not_ne (fun hu => k398 p7 p24 hu p25)
    let p27 := fun hu => k143 p26 hu
    let p28 := of_not_ne (fun hu => k70 hu p23 p27)
    let p29 := fun hu => k227 hu p28
    let p30 := fun hu => k285 p28 hu
    let p31 := of_not_ne (fun hu => k82 p30 hu p20)
    let p32 := of_not_ne (fun hu => k392 p31 hu p17)
    let p33 := fun hu => k241 hu p32
    let p34 := of_not_ne (fun hu => k14 p29 hu p33)
    let p35 := fun hu => k117 p34 hu
    let p36 := fun hu => k293 p26 hu
    let p37 := of_not_ne (fun hu => k63 hu p35 p36)
    let p38 := fun hu => k154 hu p37
    let p39 := fun hu => k348 hu
    let p40 := fun hu => k301 hu p32
    let p41 := of_not_ne (fun hu => k15 hu p39 p40)
    let p42 := fun hu => k147 p41 hu
    let p43 := fun hu => k139 p34 hu
    let p44 := of_not_ne (fun hu => k60 p42 p43 hu)
    let p45 := fun hu => k278 hu p44
    let p46 := of_not_ne (fun hu => k51 p38 hu p45)
    let p47 := fun hu => k252 p46 hu
    let p48 := fun hu => k305 hu p37
    let p49 := of_not_ne (fun hu => k56 p48 p9 hu)
    let p50 := fun hu => k107 p49 hu
    let p51 := of_not_ne (fun hu => k61 hu p47 p50)
    let p52 := fun hu => k236 p51 hu
    let p53 := fun hu => k320 hu p49
    let p54 := of_not_ne (fun hu => k40 p3 hu p53)
    let p55 := fun hu => k295 p54 hu
    let p56 := fun hu => k520 hu
    k97 p52 p55 p56
  have k534 : c 36 = 1 → c 2 ≠ 0 → c 18 = 1 → c 28 ≠ 1 → c 30 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k177 hu a0
    let p1 := fun hu => k333 hu a0
    let p2 := of_not_ne (fun hu => k398 a2 a1 hu p1)
    let p3 := fun hu => k143 p2 hu
    let p4 := of_not_ne (fun hu => k70 hu p0 p3)
    let p5 := fun hu => k227 hu p4
    let p6 := fun hu => k285 p4 hu
    let p7 := of_not_ne (fun hu => k82 p6 hu a5)
    let p8 := of_not_ne (fun hu => k392 p7 hu a6)
    let p9 := fun hu => k241 hu p8
    let p10 := of_not_ne (fun hu => k14 p5 hu p9)
    let p11 := fun hu => k117 p10 hu
    let p12 := fun hu => k293 p2 hu
    let p13 := of_not_ne (fun hu => k63 hu p11 p12)
    let p14 := fun hu => k154 hu p13
    let p15 := fun hu => k348 hu
    let p16 := fun hu => k301 hu p8
    let p17 := of_not_ne (fun hu => k15 hu p15 p16)
    let p18 := fun hu => k147 p17 hu
    let p19 := fun hu => k139 p10 hu
    let p20 := of_not_ne (fun hu => k60 p18 p19 hu)
    let p21 := fun hu => k278 hu p20
    let p22 := of_not_ne (fun hu => k51 p14 hu p21)
    let p23 := fun hu => k252 p22 hu
    let p24 := fun hu => k305 hu p13
    let p25 := of_not_ne (fun hu => k56 p24 a3 hu)
    let p26 := fun hu => k107 p25 hu
    k61 a4 p23 p26
  have k535 : c 2 = 2 → c 18 = 1 → c 28 ≠ 1 → c 0 ≠ 1 → c 49 = 0 → c 36 ≠ 2 → c 40 ≠ 2 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k167 hu a4
    let p1 := fun hu => k7 hu a0
    let p2 := fun hu => k236 hu a4
    let p3 := fun hu => k534 hu p1 a1 a2 p2 a6 a7
    let p4 := of_not_ne (fun hu => k73 hu p3 a5)
    let p5 := fun hu => k332 hu p4
    let p6 := fun hu => k267 a0 hu
    let p7 := of_not_ne (fun hu => k48 p5 hu p6)
    let p8 := fun hu => k152 p7 hu
    let p9 := fun hu => k124 hu p4
    let p10 := of_not_ne (fun hu => k2 p9 a3 hu)
    let p11 := fun hu => k223 p10 hu
    k95 p0 p8 p11
  have k536 : c 21 = 1 → c 49 = 0 → c 36 ≠ 2 → c 33 ≠ 0 → c 18 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k208 hu a0
    let p1 := fun hu => k167 hu a1
    let p2 := fun hu => k99 a0 hu
    let p3 := of_not_ne (fun hu => k66 a3 p2 hu)
    let p4 := fun hu => k343 hu p3
    let p5 := of_not_ne (fun hu => k33 a4 hu p4)
    let p6 := fun hu => k283 hu p5
    let p7 := fun hu => k319 a0 hu
    let p8 := fun hu => k535 hu p5 p7 p0 a1 a2 a5 a6
    let p9 := of_not_ne (fun hu => k5 hu p6 p8)
    let p10 := fun hu => k173 p9 hu
    let p11 := fun hu => k121 p9 hu
    let p12 := fun hu => k525 hu p8 p11 a7 a8
    let p13 := fun hu => k522 hu p10 p12
    let p14 := of_not_ne (fun hu => k95 p1 p13 hu)
    let p15 := fun hu => k223 hu p14
    let p16 := of_not_ne (fun hu => k2 hu p0 p15)
    let p17 := of_not_ne (fun hu => k523 p10 p12 hu p1 p8)
    let p18 := fun hu => k333 p17 hu
    let p19 := of_not_ne (fun hu => k73 hu p18 a2)
    k124 p16 p19
  have k537 : c 36 = 0 → c 18 = 2 → c 0 ≠ 2 → c 47 ≠ 0 → c 33 ≠ 0 → c 44 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k190 hu a5
    let p1 := of_not_ne (fun hu => k527 a0 a2 hu p0)
    let p2 := fun hu => k273 p1 hu
    let p3 := fun hu => k187 hu a5
    let p4 := of_not_ne (fun hu => k28 p2 p3 hu)
    let p5 := fun hu => k281 hu p4
    let p6 := of_not_ne (fun hu => k422 a1 hu a4 p5)
    let p7 := fun hu => k332 hu a0
    let p8 := fun hu => k124 hu a0
    let p9 := of_not_ne (fun hu => k2 p8 hu a2)
    let p10 := fun hu => k222 p9 hu
    let p11 := of_not_ne (fun hu => k95 a3 p10 hu)
    let p12 := fun hu => k153 hu p11
    let p13 := of_not_ne (fun hu => k48 p7 hu p12)
    k266 p6 p13
  have k538 : c 49 = 0 → c 21 ≠ 0 → c 36 ≠ 2 → c 18 ≠ 0 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k533 hu a3 a4 a5
    let p1 := fun hu => k347 hu
    let p2 := fun hu => k345 hu
    let p3 := fun hu => k335 hu a5
    let p4 := fun hu => k480 hu p3 a4
    let p5 := of_not_ne (fun hu => k72 p2 p4 hu)
    let p6 := fun hu => k130 hu p5
    let p7 := of_not_ne (fun hu => k13 hu p1 p6)
    let p8 := fun hu => k309 hu p7
    let p9 := fun hu => k195 hu a5
    let p10 := of_not_ne (fun hu => k12 p8 p9 hu)
    let p11 := fun hu => k235 p10 hu
    let p12 := fun hu => k269 p5 hu
    let p13 := fun hu => k187 hu a5
    let p14 := fun hu => k536 hu a0 a2 p0 a3 p11 p8 p12 p13
    let p15 := of_not_ne (fun hu => k40 a1 p14 hu)
    let p16 := fun hu => k100 p15 hu
    let p17 := of_not_ne (fun hu => k66 p0 hu p16)
    let p18 := fun hu => k342 hu p17
    let p19 := of_not_ne (fun hu => k33 a3 p18 hu)
    let p20 := fun hu => k209 hu p15
    let p21 := fun hu => k167 hu a0
    let p22 := fun hu => k537 hu p19 p20 p21 p0 a5
    let p23 := of_not_ne (fun hu => k73 p22 hu a2)
    let p24 := fun hu => k284 hu p19
    let p25 := fun hu => k125 hu p23
    let p26 := of_not_ne (fun hu => k2 hu p25 p20)
    let p27 := fun hu => k197 p26 hu
    let p28 := fun hu => k298 hu p17
    let p29 := of_not_ne (fun hu => k16 p27 p28 hu)
    let p30 := fun hu => k275 p29 hu
    let p31 := of_not_ne (fun hu => k28 hu p13 p30)
    let p32 := fun hu => k279 hu p31
    let p33 := fun hu => k525 hu p24 p32 p12 p13
    let p34 := fun hu => k524 hu p24 p32 a4 a5
    k529 p23 p33 p34 p20 p24
  have k539 : c 36 = 1 → c 2 ≠ 2 → c 10 ≠ 1 → c 0 ≠ 2 → c 43 ≠ 1 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k529 a0 a4 hu a3 a1)
    let p1 := of_not_ne (fun hu => k524 p0 a1 hu a5 a6)
    let p2 := fun hu => k279 p1 hu
    let p3 := fun hu => k187 hu a6
    let p4 := fun hu => k125 hu a0
    let p5 := of_not_ne (fun hu => k2 hu p4 a3)
    let p6 := fun hu => k197 p5 hu
    let p7 := of_not_ne (fun hu => k16 p6 a2 hu)
    let p8 := fun hu => k275 p7 hu
    k28 p2 p3 p8
  have k540 : c 30 = 2 → c 37 ≠ 2 → c 38 ≠ 0 → c 34 ≠ 0 → c 20 ≠ 2 → c 26 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k261 a0 hu
    let p1 := of_not_ne (fun hu => k77 a2 hu p0)
    let p2 := fun hu => k219 hu p1
    let p3 := of_not_ne (fun hu => k76 hu p2 a1)
    let p4 := fun hu => k329 hu p3
    let p5 := fun hu => k253 hu a0
    let p6 := of_not_ne (fun hu => k51 p4 hu p5)
    let p7 := fun hu => k277 p6 hu
    let p8 := fun hu => k389 hu a1 p4
    let p9 := of_not_ne (fun hu => k60 hu p7 p8)
    let p10 := fun hu => k147 hu p9
    let p11 := fun hu => k348 hu
    let p12 := of_not_ne (fun hu => k15 p10 p11 hu)
    let p13 := fun hu => k155 p6 hu
    let p14 := fun hu => k378 hu p8 p13 p4
    let p15 := fun hu => k380 hu a3 p13 a4
    let p16 := of_not_ne (fun hu => k14 p14 hu p15)
    let p17 := fun hu => k240 p16 hu
    let p18 := of_not_ne (fun hu => k53 a5 p17 hu)
    k301 p12 p18
  have k541 : c 21 ≠ 0 → c 36 ≠ 2 → c 18 ≠ 0 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k538 hu a0 a1 a2 a3 a4
    let p1 := fun hu => k520 hu
    let p2 := of_not_ne (fun hu => k97 p0 hu p1)
    let p3 := fun hu => k263 hu p2
    let p4 := fun hu => k533 hu a2 a3 a4
    let p5 := fun hu => k295 hu p2
    let p6 := of_not_ne (fun hu => k40 a0 p5 hu)
    let p7 := fun hu => k100 p6 hu
    let p8 := of_not_ne (fun hu => k66 p4 hu p7)
    let p9 := fun hu => k342 hu p8
    let p10 := of_not_ne (fun hu => k33 a2 p9 hu)
    let p11 := fun hu => k284 hu p10
    let p12 := fun hu => k298 hu p8
    let p13 := fun hu => k209 hu p6
    let p14 := fun hu => k539 hu p11 p12 p13 p3 a3 a4
    let p15 := of_not_ne (fun hu => k73 hu p14 a1)
    let p16 := of_not_ne (fun hu => k537 p15 p10 p13 hu p4 a4)
    let p17 := fun hu => k215 hu p16
    let p18 := fun hu => k190 hu a4
    let p19 := of_not_ne (fun hu => k527 p15 p13 hu p18)
    let p20 := fun hu => k273 p19 hu
    let p21 := fun hu => k187 hu a4
    let p22 := of_not_ne (fun hu => k28 p20 p21 hu)
    let p23 := fun hu => k281 hu p22
    let p24 := of_not_ne (fun hu => k422 p10 hu p4 p23)
    let p25 := fun hu => k174 p24 hu
    let p26 := of_not_ne (fun hu => k29 p17 p25 hu)
    let p27 := fun hu => k113 p26 hu
    let p28 := of_not_ne (fun hu => k89 hu p3 p27)
    let p29 := fun hu => k230 hu p28
    let p30 := fun hu => k211 hu p8
    let p31 := of_not_ne (fun hu => k19 hu p30 p23)
    let p32 := fun hu => k135 p31 hu
    let p33 := fun hu => k172 p26 hu
    let p34 := of_not_ne (fun hu => k86 p32 hu p33)
    let p35 := fun hu => k201 hu p34
    let p36 := fun hu => k388 hu p29 p35 p27
    let p37 := fun hu => k237 hu p2
    let p38 := fun hu => k176 hu p15
    let p39 := fun hu => k325 p10 hu
    let p40 := fun hu => k349 hu
    let p41 := fun hu => k347 hu
    let p42 := fun hu => k345 hu
    let p43 := fun hu => k335 hu a4
    let p44 := fun hu => k480 hu p43 a3
    let p45 := of_not_ne (fun hu => k72 p42 p44 hu)
    let p46 := fun hu => k130 hu p45
    let p47 := of_not_ne (fun hu => k13 hu p41 p46)
    let p48 := fun hu => k309 hu p47
    let p49 := fun hu => k195 hu a4
    let p50 := of_not_ne (fun hu => k12 p48 p49 hu)
    let p51 := fun hu => k102 p50 hu
    let p52 := of_not_ne (fun hu => k93 hu p40 p51)
    let p53 := fun hu => k321 hu p52
    let p54 := fun hu => k540 hu p36 p29 p38 p39 p53
    let p55 := of_not_ne (fun hu => k61 hu p37 p54)
    let p56 := fun hu => k251 hu p55
    let p57 := fun hu => k389 hu p36 p56
    let p58 := fun hu => k105 hu p55
    let p59 := fun hu => k354 hu p58 p9 p39
    let p60 := fun hu => k378 hu p57 p59 p56
    let p61 := fun hu => k390 p55 hu p59 p35 p27
    let p62 := of_not_ne (fun hu => k53 p53 hu p61)
    let p63 := fun hu => k240 hu p62
    let p64 := fun hu => k380 hu p38 p59 p39
    k14 p60 p63 p64
  have k542 : c 36 = 0 → c 41 ≠ 0 → c 24 ≠ 1 → c 15 ≠ 1 → c 32 ≠ 1 → c 20 ≠ 2 → c 49 = 1 → c 26 ≠ 0 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k263 hu a6
    let p1 := fun hu => k168 hu a6
    let p2 := fun hu => k332 hu a0
    let p3 := of_not_ne (fun hu => k48 p2 a2 hu)
    let p4 := fun hu => k153 p3 hu
    let p5 := of_not_ne (fun hu => k95 hu p1 p4)
    let p6 := fun hu => k215 hu p5
    let p7 := of_not_ne (fun hu => k29 p6 a3 hu)
    let p8 := fun hu => k113 p7 hu
    let p9 := of_not_ne (fun hu => k89 hu p0 p8)
    let p10 := fun hu => k230 hu p9
    let p11 := fun hu => k172 p7 hu
    let p12 := of_not_ne (fun hu => k86 a1 hu p11)
    let p13 := fun hu => k201 hu p12
    let p14 := fun hu => k388 hu p10 p13 p8
    let p15 := fun hu => k237 hu a6
    let p16 := fun hu => k176 hu a0
    let p17 := fun hu => k540 hu p14 p10 p16 a5 a7
    let p18 := of_not_ne (fun hu => k61 hu p15 p17)
    let p19 := fun hu => k251 hu p18
    let p20 := fun hu => k389 hu p14 p19
    let p21 := fun hu => k378 hu p20 a4 p19
    let p22 := fun hu => k390 p18 hu a4 p13 p8
    let p23 := of_not_ne (fun hu => k53 a7 hu p22)
    let p24 := fun hu => k240 hu p23
    let p25 := fun hu => k380 hu p16 a4 a5
    k14 p21 p24 p25
  have k543 : c 30 = 0 → c 37 ≠ 2 → c 23 ≠ 1 → c 43 ≠ 2 → c 32 ≠ 1 → c 20 ≠ 2 → c 26 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k251 hu a0
    let p1 := fun hu => k389 hu a1 p0
    let p2 := fun hu => k378 hu p1 a4 p0
    let p3 := fun hu => k390 a0 hu a4 a2 a3
    let p4 := of_not_ne (fun hu => k53 a6 hu p3)
    let p5 := fun hu => k240 hu p4
    let p6 := fun hu => k392 hu p3 a8
    let p7 := of_not_ne (fun hu => k82 hu p6 a7)
    let p8 := fun hu => k285 hu p7
    let p9 := fun hu => k380 hu p8 a4 a5
    k14 p2 p5 p9
  have k544 : c 18 = 2 → c 49 = 1 → c 28 ≠ 0 → c 0 ≠ 0 → c 21 ≠ 2 → c 36 ≠ 2 → c 33 ≠ 0 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k348 hu
    let p1 := fun hu => k263 hu a1
    let p2 := fun hu => k168 hu a1
    let p3 := fun hu => k343 a0 hu
    let p4 := of_not_ne (fun hu => k66 a6 hu p3)
    let p5 := fun hu => k211 hu p4
    let p6 := fun hu => k298 hu p4
    let p7 := fun hu => k500 hu a3 p6 a5 a4
    let p8 := fun hu => k190 hu a8
    let p9 := of_not_ne (fun hu => k23 p7 p8 hu)
    let p10 := fun hu => k304 hu p9
    let p11 := of_not_ne (fun hu => k16 hu p6 p10)
    let p12 := fun hu => k273 p11 hu
    let p13 := fun hu => k187 hu a8
    let p14 := of_not_ne (fun hu => k28 p12 p13 hu)
    let p15 := fun hu => k281 hu p14
    let p16 := of_not_ne (fun hu => k19 hu p5 p15)
    let p17 := fun hu => k135 p16 hu
    let p18 := of_not_ne (fun hu => k422 a0 hu a6 p15)
    let p19 := fun hu => k266 p18 hu
    let p20 := fun hu => k174 p18 hu
    let p21 := fun hu => k36 hu a0
    let p22 := fun hu => k325 a0 hu
    let p23 := fun hu => k354 hu a2 p21 p22
    let p24 := fun hu => k349 hu
    let p25 := fun hu => k347 hu
    let p26 := fun hu => k345 hu
    let p27 := fun hu => k335 hu a8
    let p28 := fun hu => k480 hu p27 a7
    let p29 := of_not_ne (fun hu => k72 p26 p28 hu)
    let p30 := fun hu => k130 hu p29
    let p31 := of_not_ne (fun hu => k13 hu p25 p30)
    let p32 := fun hu => k309 hu p31
    let p33 := fun hu => k195 hu a8
    let p34 := of_not_ne (fun hu => k12 p32 p33 hu)
    let p35 := fun hu => k102 p34 hu
    let p36 := of_not_ne (fun hu => k93 hu p24 p35)
    let p37 := fun hu => k321 hu p36
    let p38 := fun hu => k542 hu p17 p19 p20 p23 p22 a1 p37 p32
    let p39 := of_not_ne (fun hu => k73 p38 hu a5)
    let p40 := fun hu => k284 hu a0
    let p41 := of_not_ne (fun hu => k539 p39 p40 p6 hu p1 a7 a8)
    let p42 := fun hu => k223 p41 hu
    let p43 := of_not_ne (fun hu => k95 hu p2 p42)
    let p44 := fun hu => k215 hu p43
    let p45 := of_not_ne (fun hu => k29 p44 p20 hu)
    let p46 := fun hu => k113 p45 hu
    let p47 := of_not_ne (fun hu => k89 hu p1 p46)
    let p48 := fun hu => k230 hu p47
    let p49 := fun hu => k172 p45 hu
    let p50 := of_not_ne (fun hu => k86 p17 hu p49)
    let p51 := fun hu => k201 hu p50
    let p52 := fun hu => k388 hu p48 p51 p46
    let p53 := fun hu => k328 p9 hu
    let p54 := fun hu => k543 hu p52 p51 p46 p23 p22 p37 p53 p32
    let p55 := fun hu => k237 hu a1
    let p56 := of_not_ne (fun hu => k61 p54 p55 hu)
    let p57 := of_not_ne (fun hu => k540 p56 p52 p48 hu p22 p37)
    let p58 := fun hu => k285 p57 hu
    let p59 := of_not_ne (fun hu => k82 p58 hu p53)
    let p60 := of_not_ne (fun hu => k392 p59 hu p32)
    let p61 := fun hu => k301 hu p60
    let p62 := of_not_ne (fun hu => k15 hu p0 p61)
    let p63 := fun hu => k261 p56 hu
    let p64 := of_not_ne (fun hu => k77 p48 hu p63)
    let p65 := fun hu => k219 hu p64
    let p66 := of_not_ne (fun hu => k76 hu p65 p52)
    let p67 := fun hu => k329 hu p66
    let p68 := fun hu => k253 hu p56
    let p69 := of_not_ne (fun hu => k51 p67 hu p68)
    let p70 := fun hu => k277 p69 hu
    let p71 := fun hu => k389 hu p52 p67
    let p72 := of_not_ne (fun hu => k60 hu p70 p71)
    k147 p62 p72
  have k545 : c 43 = 0 → c 23 ≠ 1 → c 2 ≠ 1 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k313 hu a0
    let p1 := of_not_ne (fun hu => k45 p0 a1 hu)
    let p2 := fun hu => k202 p1 hu
    let p3 := fun hu => k482 hu a3 a1
    let p4 := of_not_ne (fun hu => k483 p2 p3 a3 a4 hu)
    let p5 := fun hu => k279 p4 hu
    let p6 := of_not_ne (fun hu => k86 p3 hu p2)
    let p7 := fun hu => k171 hu p6
    let p8 := fun hu => k111 hu a0
    let p9 := fun hu => k351 hu
    let p10 := fun hu => k206 p1 hu
    let p11 := of_not_ne (fun hu => k88 p9 hu p10)
    let p12 := fun hu => k114 hu p11
    let p13 := fun hu => k417 p7 a2 hu p8 p12
    k28 p5 a4 p13
  have k546 : c 23 ≠ 1 → c 37 ≠ 2 → c 38 ≠ 0 → c 2 ≠ 1 → c 43 ≠ 1 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k545 hu a0 a3 a5 a6
    let p1 := of_not_ne (fun hu => k89 p0 a4 hu)
    let p2 := fun hu => k232 hu p1
    let p3 := of_not_ne (fun hu => k77 a2 hu p2)
    let p4 := fun hu => k219 hu p3
    let p5 := of_not_ne (fun hu => k76 hu p4 a1)
    let p6 := fun hu => k192 hu p5
    let p7 := fun hu => k346 hu
    let p8 := fun hu => k315 hu p1
    let p9 := of_not_ne (fun hu => k45 hu a0 p8)
    let p10 := fun hu => k245 hu p9
    let p11 := fun hu => k257 hu p3
    let p12 := of_not_ne (fun hu => k9 p10 p11 hu)
    let p13 := fun hu => k120 p12 hu
    k11 p6 p7 p13
  have k547 : c 37 ≠ 2 → c 38 ≠ 0 → c 14 ≠ 1 → c 2 ≠ 1 → c 43 ≠ 1 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k346 hu
    let p1 := fun hu => k344 hu
    let p2 := fun hu => k351 hu
    let p3 := of_not_ne (fun hu => k546 hu a0 a1 a3 a4 a5 a2)
    let p4 := fun hu => k205 p3 hu
    let p5 := of_not_ne (fun hu => k88 p2 p4 hu)
    let p6 := fun hu => k185 hu p5
    let p7 := of_not_ne (fun hu => k31 hu p1 p6)
    let p8 := fun hu => k163 hu p7
    let p9 := fun hu => k246 hu p3
    let p10 := of_not_ne (fun hu => k9 p8 p9 hu)
    let p11 := fun hu => k120 p10 hu
    let p12 := of_not_ne (fun hu => k11 hu p0 p11)
    let p13 := fun hu => k192 p12 hu
    let p14 := fun hu => k258 p10 hu
    let p15 := of_not_ne (fun hu => k77 a1 hu p14)
    let p16 := fun hu => k219 hu p15
    k76 p13 p16 a0
  have k548 : c 36 ≠ 2 → c 18 ≠ 0 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k541 hu a0 a1 a2 a3)
    let p1 := fun hu => k294 p0 hu
    let p2 := fun hu => k520 hu
    let p3 := of_not_ne (fun hu => k97 p1 hu p2)
    let p4 := fun hu => k237 hu p3
    let p5 := fun hu => k318 p0 hu
    let p6 := fun hu => k207 hu p0
    let p7 := fun hu => k42 p0 hu
    let p8 := fun hu => k533 hu a1 a2 a3
    let p9 := fun hu => k544 hu p3 p5 p6 p7 a0 p8 a2 a3
    let p10 := of_not_ne (fun hu => k33 a1 hu p9)
    let p11 := fun hu => k311 p10 hu
    let p12 := of_not_ne (fun hu => k56 p5 p11 hu)
    let p13 := fun hu => k107 p12 hu
    let p14 := of_not_ne (fun hu => k61 hu p4 p13)
    let p15 := fun hu => k251 hu p14
    let p16 := fun hu => k259 p14 hu
    let p17 := fun hu => k187 hu a3
    let p18 := fun hu => k283 hu p10
    let p19 := fun hu => k263 hu p3
    let p20 := fun hu => k345 hu
    let p21 := fun hu => k335 hu a3
    let p22 := fun hu => k480 hu p21 a2
    let p23 := of_not_ne (fun hu => k72 p20 p22 hu)
    let p24 := fun hu => k269 p23 hu
    let p25 := of_not_ne (fun hu => k547 hu p16 p17 p18 p19 p24)
    let p26 := fun hu => k331 hu p25
    let p27 := of_not_ne (fun hu => k51 p15 hu p26)
    let p28 := fun hu => k155 p27 hu
    let p29 := fun hu => k307 p12 hu
    let p30 := of_not_ne (fun hu => k63 hu p28 p29)
    let p31 := fun hu => k291 hu p30
    let p32 := fun hu => k324 p10 hu
    let p33 := of_not_ne (fun hu => k37 p31 p32 hu)
    let p34 := fun hu => k350 hu
    let p35 := fun hu => k214 hu p25
    let p36 := of_not_ne (fun hu => k55 hu p34 p35)
    let p37 := fun hu => k203 p36 hu
    let p38 := fun hu => k277 p27 hu
    let p39 := of_not_ne (fun hu => k60 p37 p38 hu)
    let p40 := fun hu => k140 hu p39
    let p41 := of_not_ne (fun hu => k421 p33 p40 p28 hu)
    let p42 := fun hu => k176 p41 hu
    let p43 := of_not_ne (fun hu => k73 p42 hu a0)
    let p44 := fun hu => k333 hu p43
    let p45 := fun hu => k184 p33 hu
    let p46 := of_not_ne (fun hu => k48 hu p44 p45)
    let p47 := fun hu => k151 p46 hu
    let p48 := fun hu => k168 hu p3
    let p49 := fun hu => k125 hu p43
    let p50 := of_not_ne (fun hu => k2 p6 p49 hu)
    let p51 := fun hu => k223 p50 hu
    k95 p47 p48 p51
  have k549 : c 18 = 1 → c 36 = 2 → c 40 ≠ 2 → c 6 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k324 a0 hu
    let p1 := fun hu => k311 a0 hu
    let p2 := of_not_ne (fun hu => k531 a1 p0 p1 hu a2 a3 a4)
    let p3 := fun hu => k207 hu p2
    let p4 := fun hu => k342 a0 hu
    let p5 := fun hu => k166 hu a1
    let p6 := of_not_ne (fun hu => k23 hu a4 p5)
    let p7 := fun hu => k302 hu p6
    let p8 := fun hu => k42 p2 hu
    let p9 := fun hu => k431 hu p4 p7 p8
    let p10 := fun hu => k126 hu a1
    k2 p3 p9 p10
  have k550 : c 18 ≠ 0 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k548 hu a0 a1 a2)
    let p1 := fun hu => k347 hu
    let p2 := fun hu => k345 hu
    let p3 := fun hu => k335 hu a2
    let p4 := fun hu => k480 hu p3 a1
    let p5 := of_not_ne (fun hu => k72 p2 p4 hu)
    let p6 := fun hu => k130 hu p5
    let p7 := of_not_ne (fun hu => k13 hu p1 p6)
    let p8 := fun hu => k309 hu p7
    let p9 := fun hu => k195 hu a2
    let p10 := of_not_ne (fun hu => k12 p8 p9 hu)
    let p11 := fun hu => k235 p10 hu
    let p12 := fun hu => k190 hu a2
    let p13 := fun hu => k549 hu p0 p11 p8 p12
    let p14 := of_not_ne (fun hu => k33 a0 p13 hu)
    let p15 := fun hu => k284 hu p14
    let p16 := fun hu => k187 hu a2
    let p17 := fun hu => k166 hu p0
    let p18 := of_not_ne (fun hu => k23 hu p12 p17)
    let p19 := fun hu => k302 hu p18
    let p20 := fun hu => k533 hu a0 a1 a2
    let p21 := fun hu => k343 p14 hu
    let p22 := of_not_ne (fun hu => k66 p20 hu p21)
    let p23 := fun hu => k298 hu p22
    let p24 := of_not_ne (fun hu => k16 p19 p23 hu)
    let p25 := fun hu => k275 p24 hu
    let p26 := of_not_ne (fun hu => k28 hu p16 p25)
    let p27 := fun hu => k279 hu p26
    let p28 := fun hu => k524 hu p15 p27 a1 a2
    let p29 := fun hu => k269 p5 hu
    let p30 := fun hu => k525 hu p15 p27 p29 p16
    let p31 := fun hu => k326 p18 hu
    let p32 := of_not_ne (fun hu => k82 p31 hu p11)
    let p33 := fun hu => k286 hu p32
    let p34 := fun hu => k178 hu p0
    let p35 := of_not_ne (fun hu => k70 hu p33 p34)
    let p36 := fun hu => k141 hu p35
    let p37 := fun hu => k450 hu p36 p15 p13
    let p38 := fun hu => k334 hu p0
    let p39 := of_not_ne (fun hu => k48 hu p37 p38)
    let p40 := fun hu => k151 p39 hu
    k523 p28 p30 p37 p40 p15
  have k551 : c 33 = 1 → c 36 = 2 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k187 hu a3
    let p1 := fun hu => k190 hu a3
    let p2 := fun hu => k166 hu a1
    let p3 := of_not_ne (fun hu => k23 hu p1 p2)
    let p4 := fun hu => k302 hu p3
    let p5 := fun hu => k298 hu a0
    let p6 := of_not_ne (fun hu => k16 p4 p5 hu)
    let p7 := fun hu => k275 p6 hu
    let p8 := of_not_ne (fun hu => k28 hu p0 p7)
    let p9 := fun hu => k279 hu p8
    let p10 := fun hu => k211 hu a0
    let p11 := of_not_ne (fun hu => k19 p9 p10 hu)
    let p12 := fun hu => k123 hu p11
    let p13 := fun hu => k524 hu p12 p9 a2 a3
    let p14 := fun hu => k345 hu
    let p15 := fun hu => k335 hu a3
    let p16 := fun hu => k480 hu p15 a2
    let p17 := of_not_ne (fun hu => k72 p14 p16 hu)
    let p18 := fun hu => k269 p17 hu
    let p19 := fun hu => k525 hu p12 p9 p18 p0
    let p20 := of_not_ne (fun hu => k550 hu a2 a3)
    let p21 := fun hu => k323 p20 hu
    let p22 := fun hu => k342 hu a0
    let p23 := fun hu => k450 hu p21 p12 p22
    let p24 := fun hu => k334 hu a1
    let p25 := of_not_ne (fun hu => k48 hu p23 p24)
    let p26 := fun hu => k151 p25 hu
    k523 p13 p19 p23 p26 p12
  have k552 : c 36 = 2 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k551 hu a0 a1 a2
    let p1 := fun hu => k190 hu a2
    let p2 := fun hu => k166 hu a0
    let p3 := of_not_ne (fun hu => k23 hu p1 p2)
    let p4 := fun hu => k302 hu p3
    let p5 := of_not_ne (fun hu => k550 hu a1 a2)
    let p6 := fun hu => k341 p5 hu
    let p7 := of_not_ne (fun hu => k66 p6 p0 hu)
    let p8 := fun hu => k100 hu p7
    let p9 := fun hu => k431 hu p0 p4 p8
    let p10 := fun hu => k126 hu a0
    let p11 := of_not_ne (fun hu => k2 hu p9 p10)
    let p12 := fun hu => k207 p11 hu
    let p13 := of_not_ne (fun hu => k40 p12 hu p8)
    let p14 := fun hu => k319 p13 hu
    let p15 := fun hu => k347 hu
    let p16 := fun hu => k345 hu
    let p17 := fun hu => k335 hu a2
    let p18 := fun hu => k480 hu p17 a1
    let p19 := of_not_ne (fun hu => k72 p16 p18 hu)
    let p20 := fun hu => k130 hu p19
    let p21 := of_not_ne (fun hu => k13 hu p15 p20)
    let p22 := fun hu => k309 hu p21
    let p23 := fun hu => k195 hu a2
    let p24 := of_not_ne (fun hu => k12 p22 p23 hu)
    let p25 := fun hu => k235 p24 hu
    let p26 := of_not_ne (fun hu => k531 a0 hu p14 p12 p25 p22 p1)
    let p27 := fun hu => k292 p26 hu
    let p28 := fun hu => k310 p5 hu
    let p29 := of_not_ne (fun hu => k56 p28 p14 hu)
    let p30 := fun hu => k307 p29 hu
    let p31 := of_not_ne (fun hu => k63 hu p27 p30)
    let p32 := fun hu => k154 hu p31
    let p33 := fun hu => k295 p13 hu
    let p34 := fun hu => k520 hu
    let p35 := of_not_ne (fun hu => k97 hu p33 p34)
    let p36 := fun hu => k236 hu p35
    let p37 := fun hu => k107 p29 hu
    let p38 := of_not_ne (fun hu => k61 p36 hu p37)
    let p39 := fun hu => k252 hu p38
    let p40 := of_not_ne (fun hu => k51 p32 p39 hu)
    let p41 := fun hu => k348 hu
    let p42 := fun hu => k326 p3 hu
    let p43 := of_not_ne (fun hu => k82 p42 hu p25)
    let p44 := of_not_ne (fun hu => k392 p43 hu p22)
    let p45 := fun hu => k301 hu p44
    let p46 := of_not_ne (fun hu => k15 hu p41 p45)
    let p47 := fun hu => k147 p46 hu
    let p48 := fun hu => k286 hu p43
    let p49 := fun hu => k178 hu a0
    let p50 := of_not_ne (fun hu => k70 hu p48 p49)
    let p51 := fun hu => k227 hu p50
    let p52 := fun hu => k241 hu p44
    let p53 := of_not_ne (fun hu => k14 p51 hu p52)
    let p54 := fun hu => k139 p53 hu
    let p55 := of_not_ne (fun hu => k60 p47 p54 hu)
    k278 p40 p55
  have k553 : c 21 = 1 → c 25 ≠ 2 → c 32 ≠ 1 → c 28 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k319 a0 hu
    let p1 := of_not_ne (fun hu => k56 a3 p0 hu)
    let p2 := fun hu => k307 p1 hu
    let p3 := of_not_ne (fun hu => k63 hu a2 p2)
    let p4 := fun hu => k154 hu p3
    let p5 := fun hu => k295 a0 hu
    let p6 := fun hu => k520 hu
    let p7 := of_not_ne (fun hu => k97 hu p5 p6)
    let p8 := fun hu => k236 hu p7
    let p9 := fun hu => k107 p1 hu
    let p10 := of_not_ne (fun hu => k61 p8 hu p9)
    let p11 := fun hu => k252 hu p10
    k51 p4 p11 a1
  have k554 : c 34 = 0 → c 0 ≠ 1 → c 33 ≠ 1 → c 36 ≠ 2 → c 18 = 0 → c 40 ≠ 2 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k348 hu
    let p1 := fun hu => k285 a0 hu
    let p2 := of_not_ne (fun hu => k82 p1 hu a5)
    let p3 := of_not_ne (fun hu => k392 p2 hu a6)
    let p4 := fun hu => k301 hu p3
    let p5 := of_not_ne (fun hu => k15 hu p0 p4)
    let p6 := fun hu => k147 p5 hu
    let p7 := fun hu => k227 hu a0
    let p8 := fun hu => k241 hu p3
    let p9 := of_not_ne (fun hu => k14 p7 hu p8)
    let p10 := fun hu => k139 p9 hu
    let p11 := of_not_ne (fun hu => k60 p6 p10 hu)
    let p12 := fun hu => k278 hu p11
    let p13 := fun hu => k117 p9 hu
    let p14 := fun hu => k310 a4 hu
    let p15 := fun hu => k553 hu p12 p13 p14
    let p16 := fun hu => k341 a4 hu
    let p17 := of_not_ne (fun hu => k66 p16 a2 hu)
    let p18 := fun hu => k100 hu p17
    let p19 := of_not_ne (fun hu => k40 hu p15 p18)
    let p20 := fun hu => k294 p19 hu
    let p21 := fun hu => k71 a0 hu
    let p22 := fun hu => k519 p21 hu
    let p23 := of_not_ne (fun hu => k97 p20 hu p22)
    let p24 := fun hu => k263 hu p23
    let p25 := fun hu => k168 hu p23
    let p26 := fun hu => k207 hu p19
    let p27 := of_not_ne (fun hu => k2 p26 a1 hu)
    let p28 := fun hu => k223 p27 hu
    let p29 := of_not_ne (fun hu => k95 hu p25 p28)
    let p30 := fun hu => k215 hu p29
    let p31 := fun hu => k151 hu p29
    let p32 := fun hu => k176 a0 hu
    let p33 := of_not_ne (fun hu => k73 p32 hu a3)
    let p34 := fun hu => k333 hu p33
    let p35 := of_not_ne (fun hu => k48 p31 p34 hu)
    let p36 := fun hu => k184 hu p35
    let p37 := of_not_ne (fun hu => k423 a4 p36 hu p31)
    let p38 := fun hu => k174 p37 hu
    let p39 := of_not_ne (fun hu => k29 p30 p38 hu)
    let p40 := fun hu => k113 p39 hu
    let p41 := of_not_ne (fun hu => k89 hu p24 p40)
    let p42 := fun hu => k230 hu p41
    let p43 := fun hu => k350 hu
    let p44 := fun hu => k204 hu p11
    let p45 := of_not_ne (fun hu => k55 hu p43 p44)
    let p46 := fun hu => k213 p45 hu
    let p47 := fun hu => k267 hu p35
    let p48 := of_not_ne (fun hu => k374 a4 a2 p47 hu)
    let p49 := fun hu => k135 p48 hu
    let p50 := fun hu => k172 p39 hu
    let p51 := of_not_ne (fun hu => k86 p49 hu p50)
    let p52 := fun hu => k201 hu p51
    let p53 := fun hu => k388 hu p42 p52 p40
    let p54 := of_not_ne (fun hu => k76 p46 hu p53)
    let p55 := fun hu => k219 p54 hu
    let p56 := fun hu => k390 hu p3 p13 p52 p40
    let p57 := fun hu => k237 hu p23
    let p58 := of_not_ne (fun hu => k61 p56 p57 hu)
    let p59 := fun hu => k261 p58 hu
    k77 p42 p55 p59
  have k555 : c 20 ≠ 2 → c 30 = 2 → c 15 ≠ 0 → c 24 ≠ 0 → c 43 ≠ 1 → c 34 ≠ 0 → c 33 ≠ 1 → c 18 = 0 → c 26 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k423 a7 a0 hu a3)
    let p1 := fun hu => k174 p0 hu
    let p2 := of_not_ne (fun hu => k29 a2 p1 hu)
    let p3 := fun hu => k113 p2 hu
    let p4 := of_not_ne (fun hu => k89 hu a4 p3)
    let p5 := fun hu => k230 hu p4
    let p6 := fun hu => k310 a7 hu
    let p7 := fun hu => k107 hu a1
    let p8 := of_not_ne (fun hu => k56 p6 hu p7)
    let p9 := fun hu => k8 p0 hu
    let p10 := fun hu => k341 a7 hu
    let p11 := of_not_ne (fun hu => k66 p10 a6 hu)
    let p12 := fun hu => k100 hu p11
    let p13 := of_not_ne (fun hu => k368 p8 p9 a6 hu p12)
    let p14 := fun hu => k135 p13 hu
    let p15 := fun hu => k172 p2 hu
    let p16 := of_not_ne (fun hu => k86 p14 hu p15)
    let p17 := fun hu => k201 hu p16
    let p18 := fun hu => k388 hu p5 p17 p3
    k540 a1 p18 p5 a5 a0 a8
  have k556 : c 30 = 2 → c 15 ≠ 0 → c 24 ≠ 0 → c 43 ≠ 1 → c 34 ≠ 0 → c 33 ≠ 1 → c 18 = 0 → c 26 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k310 a6 hu
    let p1 := fun hu => k107 hu a0
    let p2 := of_not_ne (fun hu => k56 p0 hu p1)
    let p3 := fun hu => k306 p2 hu
    let p4 := of_not_ne (fun hu => k555 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p5 := fun hu => k293 p4 hu
    let p6 := of_not_ne (fun hu => k63 hu p3 p5)
    let p7 := fun hu => k154 hu p6
    let p8 := fun hu => k253 hu a0
    let p9 := of_not_ne (fun hu => k51 p7 hu p8)
    let p10 := fun hu => k330 p9 hu
    let p11 := fun hu => k277 p9 hu
    let p12 := of_not_ne (fun hu => k421 p4 hu p3 a4)
    let p13 := fun hu => k140 p12 hu
    let p14 := of_not_ne (fun hu => k60 hu p11 p13)
    let p15 := fun hu => k203 hu p14
    let p16 := fun hu => k350 hu
    let p17 := of_not_ne (fun hu => k55 p15 p16 hu)
    let p18 := fun hu => k214 p17 hu
    let p19 := of_not_ne (fun hu => k76 hu p10 p18)
    let p20 := fun hu => k184 p4 hu
    let p21 := of_not_ne (fun hu => k48 a2 hu p20)
    let p22 := fun hu => k266 hu p21
    let p23 := of_not_ne (fun hu => k547 p18 hu a9 p22 a3 a8)
    k218 p19 p23
  have k557 : c 8 = 2 → c 32 ≠ 1 → c 38 ≠ 0 → c 25 ≠ 0 → c 24 ≠ 0 → c 43 ≠ 1 → c 34 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k350 hu
    let p1 := of_not_ne (fun hu => k380 a0 a6 a1 hu)
    let p2 := fun hu => k184 p1 hu
    let p3 := of_not_ne (fun hu => k48 a4 hu p2)
    let p4 := fun hu => k266 hu p3
    let p5 := of_not_ne (fun hu => k547 hu a2 a8 p4 a5 a7)
    let p6 := fun hu => k214 hu p5
    let p7 := of_not_ne (fun hu => k55 hu p0 p6)
    let p8 := fun hu => k203 p7 hu
    let p9 := fun hu => k331 hu p5
    let p10 := of_not_ne (fun hu => k51 a3 hu p9)
    let p11 := fun hu => k277 p10 hu
    let p12 := fun hu => k140 a0 hu
    k60 p8 p11 p12
  have k558 : c 32 ≠ 1 → c 30 = 0 → c 15 ≠ 0 → c 24 ≠ 0 → c 43 ≠ 1 → c 34 ≠ 0 → c 33 ≠ 1 → c 18 = 0 → c 26 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => k259 a1 hu
    let p1 := fun hu => k251 hu a1
    let p2 := fun hu => k557 hu a0 p0 p1 a3 a4 a5 a11 a12
    let p3 := fun hu => k421 hu p2 a0 a5
    let p4 := of_not_ne (fun hu => k423 a7 p3 hu a3)
    let p5 := fun hu => k8 p4 hu
    let p6 := of_not_ne (fun hu => k374 a7 a6 p5 hu)
    let p7 := fun hu => k135 p6 hu
    let p8 := fun hu => k174 p4 hu
    let p9 := of_not_ne (fun hu => k29 a2 p8 hu)
    let p10 := fun hu => k172 p9 hu
    let p11 := of_not_ne (fun hu => k86 p7 hu p10)
    let p12 := fun hu => k201 hu p11
    let p13 := fun hu => k113 p9 hu
    let p14 := fun hu => k388 hu p0 p12 p13
    k543 a1 p14 p12 p13 a0 p3 a8 a9 a10
  have k559 : c 21 = 0 → c 34 ≠ 0 → c 0 ≠ 1 → c 33 ≠ 1 → c 18 = 0 → c 26 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k294 a0 hu
    let p1 := fun hu => k520 hu
    let p2 := of_not_ne (fun hu => k97 p0 hu p1)
    let p3 := fun hu => k237 hu p2
    let p4 := fun hu => k168 hu p2
    let p5 := fun hu => k207 hu a0
    let p6 := of_not_ne (fun hu => k2 p5 a2 hu)
    let p7 := fun hu => k223 p6 hu
    let p8 := of_not_ne (fun hu => k95 hu p4 p7)
    let p9 := fun hu => k215 hu p8
    let p10 := fun hu => k151 hu p8
    let p11 := fun hu => k263 hu p2
    let p12 := fun hu => k556 hu p9 p10 p11 a1 a3 a4 a5 a8 a9
    let p13 := of_not_ne (fun hu => k61 hu p3 p12)
    let p14 := fun hu => k251 hu p13
    let p15 := of_not_ne (fun hu => k558 hu p13 p9 p10 p11 a1 a3 a4 a5 a6 a7 a8 a9)
    let p16 := fun hu => k155 hu p15
    let p17 := of_not_ne (fun hu => k51 p14 p16 hu)
    let p18 := fun hu => k331 p17 hu
    let p19 := fun hu => k259 p13 hu
    let p20 := of_not_ne (fun hu => k547 p18 p19 a9 hu p11 a8)
    let p21 := fun hu => k310 a4 hu
    let p22 := fun hu => k34 a4 hu
    let p23 := of_not_ne (fun hu => k354 p15 p21 p22 hu)
    let p24 := fun hu => k184 p23 hu
    let p25 := of_not_ne (fun hu => k48 p10 hu p24)
    k266 p20 p25
  have k560 : c 20 = 2 → c 21 ≠ 0 → c 34 ≠ 0 → c 10 ≠ 0 → c 36 ≠ 2 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k143 a0 hu
    let p1 := of_not_ne (fun hu => k70 a2 hu p0)
    let p2 := fun hu => k184 a0 hu
    let p3 := fun hu => k532 hu p2 a3 a1 a5
    let p4 := of_not_ne (fun hu => k73 p3 hu a4)
    k177 p1 p4
  have k561 : c 33 ≠ 1 → c 10 ≠ 0 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k550 hu a2 a3)
    let p1 := fun hu => k341 p0 hu
    let p2 := of_not_ne (fun hu => k66 p1 a0 hu)
    let p3 := fun hu => k100 hu p2
    let p4 := fun hu => k431 hu a0 a1 p3
    let p5 := fun hu => k552 hu a2 a3
    let p6 := fun hu => k347 hu
    let p7 := fun hu => k345 hu
    let p8 := fun hu => k335 hu a3
    let p9 := fun hu => k480 hu p8 a2
    let p10 := of_not_ne (fun hu => k72 p7 p9 hu)
    let p11 := fun hu => k130 hu p10
    let p12 := of_not_ne (fun hu => k13 hu p6 p11)
    let p13 := fun hu => k309 hu p12
    let p14 := fun hu => k195 hu a3
    let p15 := of_not_ne (fun hu => k12 p13 p14 hu)
    let p16 := fun hu => k235 p15 hu
    let p17 := fun hu => k554 hu p4 a0 p5 p0 p16 p13
    let p18 := fun hu => k349 hu
    let p19 := fun hu => k102 p15 hu
    let p20 := of_not_ne (fun hu => k93 hu p18 p19)
    let p21 := fun hu => k321 hu p20
    let p22 := fun hu => k269 p10 hu
    let p23 := fun hu => k187 hu a3
    let p24 := fun hu => k559 hu p17 p4 a0 p0 p21 p16 p13 p22 p23
    let p25 := of_not_ne (fun hu => k40 p24 hu p3)
    let p26 := fun hu => k323 p0 hu
    let p27 := fun hu => k190 hu a3
    let p28 := fun hu => k560 hu p24 p17 a1 p5 p27
    let p29 := of_not_ne (fun hu => k37 p26 hu p28)
    let p30 := fun hu => k292 p29 hu
    let p31 := fun hu => k310 p0 hu
    let p32 := of_not_ne (fun hu => k553 p25 hu p30 p31)
    let p33 := fun hu => k278 p32 hu
    let p34 := fun hu => k52 hu p32
    let p35 := fun hu => k378 hu p33 p30 p34
    let p36 := fun hu => k380 hu p17 p30 p28
    let p37 := of_not_ne (fun hu => k14 p35 hu p36)
    let p38 := fun hu => k139 p37 hu
    let p39 := of_not_ne (fun hu => k60 hu p38 p33)
    let p40 := fun hu => k147 hu p39
    let p41 := fun hu => k348 hu
    let p42 := fun hu => k240 p37 hu
    let p43 := of_not_ne (fun hu => k53 p21 p42 hu)
    let p44 := fun hu => k301 hu p43
    k15 p40 p41 p44
  have k562 : c 10 ≠ 0 → c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k561 hu a0 a1 a2)
    let p1 := fun hu => k298 hu p0
    let p2 := of_not_ne (fun hu => k16 a0 p1 hu)
    let p3 := fun hu => k199 hu p2
    let p4 := fun hu => k190 hu a2
    let p5 := fun hu => k527 hu p3 a0 p4
    let p6 := fun hu => k552 hu a1 a2
    let p7 := of_not_ne (fun hu => k73 p5 hu p6)
    let p8 := fun hu => k187 hu a2
    let p9 := fun hu => k275 p2 hu
    let p10 := of_not_ne (fun hu => k28 hu p8 p9)
    let p11 := fun hu => k279 hu p10
    let p12 := fun hu => k211 hu p0
    let p13 := of_not_ne (fun hu => k19 p11 p12 hu)
    let p14 := fun hu => k123 hu p13
    let p15 := fun hu => k345 hu
    let p16 := fun hu => k335 hu a2
    let p17 := fun hu => k480 hu p16 a1
    let p18 := of_not_ne (fun hu => k72 p15 p17 hu)
    let p19 := fun hu => k269 p18 hu
    let p20 := fun hu => k525 hu p14 p11 p19 p8
    let p21 := fun hu => k524 hu p14 p11 a1 a2
    k529 p7 p20 p21 p3 p14
  have k563 : c 36 = 1 → c 41 ≠ 0 → c 21 ≠ 1 → c 0 ≠ 0 → c 20 ≠ 0 → c 28 ≠ 0 → c 18 ≠ 2 → c 18 ≠ 1 → c 26 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k348 hu
    let p1 := fun hu => k125 hu a0
    let p2 := of_not_ne (fun hu => k2 a3 p1 hu)
    let p3 := fun hu => k209 p2 hu
    let p4 := of_not_ne (fun hu => k40 hu a2 p3)
    let p5 := fun hu => k294 p4 hu
    let p6 := fun hu => k177 hu a0
    let p7 := fun hu => k519 p6 hu
    let p8 := of_not_ne (fun hu => k97 p5 hu p7)
    let p9 := fun hu => k263 hu p8
    let p10 := fun hu => k168 hu p8
    let p11 := fun hu => k223 p2 hu
    let p12 := of_not_ne (fun hu => k95 hu p10 p11)
    let p13 := fun hu => k215 hu p12
    let p14 := of_not_ne (fun hu => k33 hu a7 a6)
    let p15 := fun hu => k151 hu p12
    let p16 := fun hu => k333 hu a0
    let p17 := of_not_ne (fun hu => k48 p15 p16 hu)
    let p18 := fun hu => k184 hu p17
    let p19 := of_not_ne (fun hu => k423 p14 p18 hu p15)
    let p20 := fun hu => k174 p19 hu
    let p21 := of_not_ne (fun hu => k29 p13 p20 hu)
    let p22 := fun hu => k113 p21 hu
    let p23 := of_not_ne (fun hu => k89 hu p9 p22)
    let p24 := fun hu => k230 hu p23
    let p25 := fun hu => k172 p21 hu
    let p26 := of_not_ne (fun hu => k86 a1 hu p25)
    let p27 := fun hu => k201 hu p26
    let p28 := fun hu => k388 hu p24 p27 p22
    let p29 := fun hu => k354 hu a5 a7 p18
    let p30 := fun hu => k543 hu p28 p27 p22 p29 p18 a8 a9 a10
    let p31 := fun hu => k237 hu p8
    let p32 := of_not_ne (fun hu => k61 p30 p31 hu)
    let p33 := of_not_ne (fun hu => k540 p32 p28 p24 hu p18 a8)
    let p34 := fun hu => k285 p33 hu
    let p35 := of_not_ne (fun hu => k82 p34 hu a9)
    let p36 := of_not_ne (fun hu => k392 p35 hu a10)
    let p37 := fun hu => k301 hu p36
    let p38 := of_not_ne (fun hu => k15 hu p0 p37)
    let p39 := fun hu => k261 p32 hu
    let p40 := of_not_ne (fun hu => k77 p24 hu p39)
    let p41 := fun hu => k219 hu p40
    let p42 := of_not_ne (fun hu => k76 hu p41 p28)
    let p43 := fun hu => k329 hu p42
    let p44 := fun hu => k253 hu p32
    let p45 := of_not_ne (fun hu => k51 p43 hu p44)
    let p46 := fun hu => k277 p45 hu
    let p47 := fun hu => k389 hu p28 p43
    let p48 := of_not_ne (fun hu => k60 hu p46 p47)
    k147 p38 p48
  have k564 : c 20 ≠ 2 → c 32 ≠ 1 → c 49 = 1 → c 36 = 0 → c 41 ≠ 0 → c 20 ≠ 0 → c 18 ≠ 2 → c 26 ≠ 0 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k332 hu a3
    let p1 := of_not_ne (fun hu => k462 a0 a6 a5 p0 hu)
    let p2 := of_not_ne (fun hu => k37 a5 hu a0)
    let p3 := fun hu => k183 p2 hu
    let p4 := of_not_ne (fun hu => k542 a3 a4 p3 hu a1 a0 a2 a7 a8)
    k174 p1 p4
  have k565 : c 32 ≠ 1 → c 49 = 1 → c 43 ≠ 1 → c 36 = 0 → c 41 ≠ 0 → c 20 ≠ 0 → c 18 ≠ 2 → c 26 ≠ 0 → c 6 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => k564 hu a0 a1 a3 a4 a5 a6 a7 a8)
    let p1 := fun hu => k293 p0 hu
    let p2 := of_not_ne (fun hu => k63 hu a0 p1)
    let p3 := fun hu => k154 hu p2
    let p4 := fun hu => k176 hu a3
    let p5 := of_not_ne (fun hu => k421 p0 hu a0 p4)
    let p6 := fun hu => k332 hu a3
    let p7 := of_not_ne (fun hu => k557 p5 a0 hu p3 p6 a2 p4 a9 a10)
    let p8 := fun hu => k259 hu p7
    let p9 := fun hu => k237 hu a1
    let p10 := of_not_ne (fun hu => k61 p8 p9 hu)
    let p11 := fun hu => k253 hu p10
    let p12 := of_not_ne (fun hu => k51 p3 hu p11)
    let p13 := fun hu => k277 p12 hu
    let p14 := fun hu => k140 p5 hu
    let p15 := of_not_ne (fun hu => k60 hu p13 p14)
    let p16 := fun hu => k203 hu p15
    let p17 := fun hu => k350 hu
    let p18 := fun hu => k218 hu p7
    let p19 := fun hu => k330 p12 hu
    let p20 := of_not_ne (fun hu => k76 p18 p19 hu)
    let p21 := fun hu => k214 hu p20
    k55 p16 p17 p21
  have k566 : c 49 = 1 → c 43 ≠ 1 → c 36 = 0 → c 41 ≠ 0 → c 20 ≠ 0 → c 28 ≠ 0 → c 18 ≠ 2 → c 18 ≠ 1 → c 26 ≠ 0 → c 6 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => k237 hu a0
    let p1 := of_not_ne (fun hu => k565 hu a0 a1 a2 a3 a4 a6 a8 a9 a10 a11)
    let p2 := fun hu => k306 hu p1
    let p3 := of_not_ne (fun hu => k56 a5 p2 hu)
    let p4 := fun hu => k107 p3 hu
    let p5 := of_not_ne (fun hu => k61 hu p0 p4)
    let p6 := fun hu => k251 hu p5
    let p7 := fun hu => k155 hu p1
    let p8 := of_not_ne (fun hu => k51 p6 p7 hu)
    let p9 := fun hu => k259 p5 hu
    let p10 := fun hu => k332 hu a2
    let p11 := of_not_ne (fun hu => k354 p1 a5 a7 hu)
    let p12 := fun hu => k184 p11 hu
    let p13 := of_not_ne (fun hu => k48 p10 hu p12)
    let p14 := fun hu => k266 hu p13
    let p15 := of_not_ne (fun hu => k547 hu p9 a11 p14 a1 a10)
    k331 p8 p15
  have k567 : c 20 = 2 → c 25 ≠ 2 → c 32 ≠ 1 → c 43 ≠ 1 → c 36 = 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k293 a0 hu
    let p1 := of_not_ne (fun hu => k63 hu a2 p0)
    let p2 := fun hu => k154 hu p1
    let p3 := of_not_ne (fun hu => k51 p2 hu a1)
    let p4 := fun hu => k277 p3 hu
    let p5 := fun hu => k176 hu a4
    let p6 := of_not_ne (fun hu => k421 a0 hu a2 p5)
    let p7 := fun hu => k140 p6 hu
    let p8 := of_not_ne (fun hu => k60 hu p4 p7)
    let p9 := fun hu => k203 hu p8
    let p10 := fun hu => k350 hu
    let p11 := fun hu => k332 hu a4
    let p12 := of_not_ne (fun hu => k557 p6 a2 hu p2 p11 a3 p5 a5 a6)
    let p13 := fun hu => k218 hu p12
    let p14 := fun hu => k330 p3 hu
    let p15 := of_not_ne (fun hu => k76 p13 p14 hu)
    let p16 := fun hu => k214 hu p15
    k55 p9 p10 p16
  have k568 : c 43 ≠ 1 → c 36 = 0 → c 41 ≠ 0 → c 21 ≠ 1 → c 0 ≠ 0 → c 20 ≠ 0 → c 28 ≠ 0 → c 18 ≠ 2 → c 18 ≠ 1 → c 26 ≠ 0 → c 6 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => k566 hu a0 a1 a2 a5 a6 a7 a8 a9 a10 a11 a12
    let p1 := fun hu => k332 hu a1
    let p2 := fun hu => k509 p1 hu
    let p3 := of_not_ne (fun hu => k97 hu p0 p2)
    let p4 := fun hu => k236 hu p3
    let p5 := fun hu => k294 hu p3
    let p6 := of_not_ne (fun hu => k40 p5 a3 hu)
    let p7 := fun hu => k320 p6 hu
    let p8 := of_not_ne (fun hu => k56 a6 hu p7)
    let p9 := fun hu => k106 p8 hu
    let p10 := of_not_ne (fun hu => k61 p4 p9 hu)
    let p11 := fun hu => k253 hu p10
    let p12 := fun hu => k306 p8 hu
    let p13 := fun hu => k567 hu p11 p12 a0 a1 a11 a12
    let p14 := of_not_ne (fun hu => k37 a5 hu p13)
    let p15 := fun hu => k167 hu p3
    let p16 := fun hu => k209 hu p6
    let p17 := of_not_ne (fun hu => k2 a4 hu p16)
    let p18 := fun hu => k222 p17 hu
    let p19 := of_not_ne (fun hu => k95 p15 p18 hu)
    let p20 := fun hu => k153 hu p19
    let p21 := of_not_ne (fun hu => k48 p1 hu p20)
    k183 p14 p21
  have k569 : c 33 = 1 → c 11 ≠ 2 → c 0 ≠ 0 → c 36 ≠ 2 → c 20 ≠ 0 → c 28 ≠ 0 → c 18 ≠ 2 → c 18 ≠ 1 → c 26 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => k211 hu a0
    let p1 := of_not_ne (fun hu => k19 hu p0 a1)
    let p2 := fun hu => k135 p1 hu
    let p3 := fun hu => k99 hu a0
    let p4 := fun hu => k563 hu p2 p3 a2 a4 a5 a6 a7 a8 a9 a10
    let p5 := of_not_ne (fun hu => k73 hu p4 a3)
    let p6 := of_not_ne (fun hu => k568 hu p5 p2 p3 a2 a4 a5 a6 a7 a8 a10 a11 a12)
    let p7 := fun hu => k263 p6 hu
    let p8 := fun hu => k520 hu
    let p9 := of_not_ne (fun hu => k97 hu p7 p8)
    let p10 := fun hu => k294 hu p9
    let p11 := of_not_ne (fun hu => k40 p10 p3 hu)
    let p12 := fun hu => k320 p11 hu
    let p13 := of_not_ne (fun hu => k56 a5 hu p12)
    let p14 := fun hu => k306 p13 hu
    let p15 := of_not_ne (fun hu => k33 hu a7 a6)
    let p16 := fun hu => k332 hu p5
    let p17 := fun hu => k167 hu p9
    let p18 := fun hu => k209 hu p11
    let p19 := of_not_ne (fun hu => k2 a2 hu p18)
    let p20 := fun hu => k222 p19 hu
    let p21 := of_not_ne (fun hu => k95 p17 p20 hu)
    let p22 := fun hu => k153 hu p21
    let p23 := of_not_ne (fun hu => k48 p16 hu p22)
    let p24 := fun hu => k266 hu p23
    let p25 := of_not_ne (fun hu => k423 p15 hu p24 p16)
    let p26 := fun hu => k293 p25 hu
    let p27 := of_not_ne (fun hu => k63 hu p14 p26)
    let p28 := fun hu => k154 hu p27
    let p29 := fun hu => k236 hu p9
    let p30 := fun hu => k106 p13 hu
    let p31 := of_not_ne (fun hu => k61 p29 p30 hu)
    let p32 := fun hu => k253 hu p31
    let p33 := of_not_ne (fun hu => k51 p28 hu p32)
    let p34 := fun hu => k277 p33 hu
    let p35 := fun hu => k176 hu p5
    let p36 := of_not_ne (fun hu => k421 p25 hu p14 p35)
    let p37 := fun hu => k140 p36 hu
    let p38 := of_not_ne (fun hu => k60 hu p34 p37)
    let p39 := fun hu => k203 hu p38
    let p40 := fun hu => k350 hu
    let p41 := fun hu => k231 hu p6
    let p42 := fun hu => k261 p31 hu
    let p43 := of_not_ne (fun hu => k77 hu p41 p42)
    let p44 := fun hu => k218 hu p43
    let p45 := fun hu => k330 p33 hu
    let p46 := of_not_ne (fun hu => k76 p44 p45 hu)
    let p47 := fun hu => k214 hu p46
    k55 p39 p40 p47
  have k570 : c 43 = 1 → c 2 = 2 → c 24 ≠ 0 → c 21 ≠ 2 → c 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k112 hu a0
    let p1 := of_not_ne (fun hu => k503 a1 p0 a2 hu)
    let p2 := fun hu => k223 hu p1
    let p3 := of_not_ne (fun hu => k2 a4 hu p2)
    let p4 := fun hu => k263 a0 hu
    let p5 := fun hu => k509 a2 hu
    let p6 := of_not_ne (fun hu => k97 hu p4 p5)
    let p7 := fun hu => k294 hu p6
    let p8 := of_not_ne (fun hu => k40 p7 hu a3)
    k208 p3 p8
  have k571 : c 20 = 2 → c 32 ≠ 1 → c 36 = 0 → c 21 ≠ 2 → c 0 ≠ 0 → c 20 ≠ 0 → c 18 ≠ 1 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k176 hu a2
    let p1 := of_not_ne (fun hu => k421 a0 hu a1 p0)
    let p2 := fun hu => k293 a0 hu
    let p3 := of_not_ne (fun hu => k63 hu a1 p2)
    let p4 := fun hu => k154 hu p3
    let p5 := fun hu => k332 hu a2
    let p6 := fun hu => k184 a0 hu
    let p7 := of_not_ne (fun hu => k48 p5 hu p6)
    let p8 := of_not_ne (fun hu => k450 p7 a5 hu a6)
    let p9 := fun hu => k570 hu p8 p5 a3 a4
    let p10 := of_not_ne (fun hu => k557 p1 a1 hu p4 p5 p9 p0 a7 a8)
    let p11 := fun hu => k259 hu p10
    let p12 := of_not_ne (fun hu => k567 a0 hu a1 p9 a2 a7 a8)
    let p13 := fun hu => k253 p12 hu
    let p14 := of_not_ne (fun hu => k61 p11 hu p13)
    let p15 := fun hu => k237 p14 hu
    let p16 := fun hu => k509 p5 hu
    let p17 := of_not_ne (fun hu => k97 hu p15 p16)
    let p18 := fun hu => k294 hu p17
    let p19 := of_not_ne (fun hu => k40 p18 hu a3)
    let p20 := fun hu => k208 hu p19
    let p21 := fun hu => k167 hu p17
    let p22 := fun hu => k152 p7 hu
    let p23 := of_not_ne (fun hu => k95 p21 p22 hu)
    let p24 := fun hu => k223 hu p23
    k2 a4 p20 p24
  have k572 : c 32 ≠ 1 → c 36 = 0 → c 33 ≠ 1 → c 0 ≠ 0 → c 18 = 0 → c 26 ≠ 0 → c 6 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k341 a4 hu
    let p1 := of_not_ne (fun hu => k66 p0 a2 hu)
    let p2 := fun hu => k100 hu p1
    let p3 := fun hu => k323 a4 hu
    let p4 := fun hu => k34 a4 hu
    let p5 := fun hu => k571 hu a0 a1 p2 a3 p3 p4 a7 a8
    let p6 := fun hu => k332 hu a1
    let p7 := of_not_ne (fun hu => k423 a4 p5 hu p6)
    let p8 := fun hu => k8 p7 hu
    let p9 := of_not_ne (fun hu => k374 a4 a2 p8 hu)
    let p10 := fun hu => k135 p9 hu
    let p11 := of_not_ne (fun hu => k37 p3 hu p5)
    let p12 := fun hu => k183 p11 hu
    let p13 := fun hu => k174 p7 hu
    let p14 := fun hu => k542 a1 p10 p12 p13 a0 p5 hu a5 a6
    let p15 := fun hu => k509 p6 hu
    let p16 := of_not_ne (fun hu => k97 hu p14 p15)
    let p17 := fun hu => k294 hu p16
    let p18 := of_not_ne (fun hu => k40 p17 hu p2)
    let p19 := fun hu => k310 a4 hu
    let p20 := of_not_ne (fun hu => k553 p18 hu a0 p19)
    let p21 := fun hu => k278 p20 hu
    let p22 := fun hu => k52 hu p20
    let p23 := fun hu => k378 hu p21 a0 p22
    let p24 := fun hu => k176 hu a1
    let p25 := fun hu => k380 hu p24 a0 p5
    let p26 := of_not_ne (fun hu => k14 p23 hu p25)
    let p27 := fun hu => k139 p26 hu
    let p28 := of_not_ne (fun hu => k60 hu p27 p21)
    let p29 := fun hu => k147 hu p28
    let p30 := fun hu => k348 hu
    let p31 := fun hu => k240 p26 hu
    let p32 := of_not_ne (fun hu => k53 a5 p31 hu)
    let p33 := fun hu => k301 hu p32
    k15 p29 p30 p33
  have k573 : c 49 = 0 → c 47 ≠ 1 → c 21 ≠ 2 → c 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k294 hu a0
    let p1 := of_not_ne (fun hu => k40 p0 hu a2)
    let p2 := fun hu => k208 hu p1
    let p3 := fun hu => k167 hu a0
    let p4 := of_not_ne (fun hu => k95 p3 a1 hu)
    let p5 := fun hu => k223 hu p4
    k2 a3 p2 p5
  have k574 : c 36 = 0 → c 33 ≠ 1 → c 0 ≠ 0 → c 18 = 0 → c 26 ≠ 0 → c 6 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k332 hu a0
    let p1 := of_not_ne (fun hu => k572 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p2 := fun hu => k310 a3 hu
    let p3 := fun hu => k34 a3 hu
    let p4 := of_not_ne (fun hu => k354 p1 p2 p3 hu)
    let p5 := fun hu => k184 p4 hu
    let p6 := of_not_ne (fun hu => k48 p0 hu p5)
    let p7 := fun hu => k152 p6 hu
    let p8 := fun hu => k341 a3 hu
    let p9 := of_not_ne (fun hu => k66 p8 a1 hu)
    let p10 := fun hu => k100 hu p9
    let p11 := fun hu => k573 hu p7 p10 a2
    let p12 := fun hu => k509 p0 hu
    let p13 := of_not_ne (fun hu => k97 p11 hu p12)
    let p14 := fun hu => k237 hu p13
    let p15 := fun hu => k306 hu p1
    let p16 := of_not_ne (fun hu => k56 p2 p15 hu)
    let p17 := fun hu => k107 p16 hu
    let p18 := of_not_ne (fun hu => k61 hu p14 p17)
    let p19 := fun hu => k251 hu p18
    let p20 := fun hu => k155 hu p1
    let p21 := of_not_ne (fun hu => k51 p19 p20 hu)
    let p22 := fun hu => k259 p18 hu
    let p23 := fun hu => k266 hu p6
    let p24 := fun hu => k323 a3 hu
    let p25 := of_not_ne (fun hu => k450 p6 p24 hu p3)
    let p26 := fun hu => k570 hu p25 p0 p10 a2
    let p27 := of_not_ne (fun hu => k547 hu p22 a7 p23 p26 a6)
    k331 p21 p27
  have k575 : c 48 ≠ 2 → c 44 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k562 hu a0 a1)
    let p1 := fun hu => k273 p0 hu
    let p2 := fun hu => k187 hu a1
    let p3 := of_not_ne (fun hu => k28 p1 p2 hu)
    let p4 := fun hu => k281 hu p3
    let p5 := fun hu => k197 hu p0
    let p6 := fun hu => k552 hu a0 a1
    let p7 := of_not_ne (fun hu => k550 hu a0 a1)
    let p8 := fun hu => k323 p7 hu
    let p9 := fun hu => k310 p7 hu
    let p10 := fun hu => k35 p7 hu
    let p11 := fun hu => k34 p7 hu
    let p12 := fun hu => k349 hu
    let p13 := fun hu => k347 hu
    let p14 := fun hu => k345 hu
    let p15 := fun hu => k335 hu a1
    let p16 := fun hu => k480 hu p15 a0
    let p17 := of_not_ne (fun hu => k72 p14 p16 hu)
    let p18 := fun hu => k130 hu p17
    let p19 := of_not_ne (fun hu => k13 hu p13 p18)
    let p20 := fun hu => k309 hu p19
    let p21 := fun hu => k195 hu a1
    let p22 := of_not_ne (fun hu => k12 p20 p21 hu)
    let p23 := fun hu => k102 p22 hu
    let p24 := of_not_ne (fun hu => k93 hu p12 p23)
    let p25 := fun hu => k321 hu p24
    let p26 := fun hu => k302 p0 hu
    let p27 := fun hu => k190 hu a1
    let p28 := of_not_ne (fun hu => k23 p26 p27 hu)
    let p29 := fun hu => k328 p28 hu
    let p30 := fun hu => k269 p17 hu
    let p31 := fun hu => k569 hu p4 p5 p6 p8 p9 p10 p11 p25 p29 p20 p30 p2
    let p32 := fun hu => k574 hu p31 p5 p7 p25 p20 p30 p2
    let p33 := of_not_ne (fun hu => k73 p32 hu p6)
    let p34 := fun hu => k125 hu p33
    let p35 := fun hu => k554 hu p34 p31 p6 p7 p29 p20
    let p36 := fun hu => k559 hu p35 p34 p31 p7 p25 p29 p20 p30 p2
    let p37 := fun hu => k297 p0 hu
    let p38 := of_not_ne (fun hu => k66 p37 p31 hu)
    let p39 := fun hu => k100 hu p38
    let p40 := of_not_ne (fun hu => k40 p36 hu p39)
    let p41 := fun hu => k177 hu p33
    let p42 := of_not_ne (fun hu => k70 p35 p41 hu)
    let p43 := fun hu => k143 hu p42
    let p44 := fun hu => k354 hu p9 p11 p43
    let p45 := of_not_ne (fun hu => k553 p40 hu p44 p9)
    let p46 := fun hu => k278 p45 hu
    let p47 := fun hu => k52 hu p45
    let p48 := fun hu => k378 hu p46 p44 p47
    let p49 := fun hu => k229 hu p42
    let p50 := of_not_ne (fun hu => k14 p48 hu p49)
    let p51 := fun hu => k139 p50 hu
    let p52 := of_not_ne (fun hu => k60 hu p51 p46)
    let p53 := fun hu => k147 hu p52
    let p54 := fun hu => k348 hu
    let p55 := fun hu => k240 p50 hu
    let p56 := of_not_ne (fun hu => k53 p25 p55 hu)
    let p57 := fun hu => k301 hu p56
    k15 p53 p54 p57
  have k576 : c 44 = 1 → False := fun a0 =>
    let p0 := fun hu => k345 hu
    let p1 := of_not_ne (fun hu => k575 hu a0)
    let p2 := fun hu => k289 hu p1
    let p3 := of_not_ne (fun hu => k72 p0 hu p2)
    let p4 := fun hu => k386 hu p3
    let p5 := fun hu => k385 hu p3
    let p6 := of_not_ne (fun hu => k62 p4 hu p5)
    let p7 := fun hu => k337 p6 hu
    let p8 := fun hu => k110 hu p1
    let p9 := of_not_ne (fun hu => k94 hu p7 p8)
    let p10 := fun hu => k144 hu p9
    let p11 := fun hu => k316 hu p3
    let p12 := of_not_ne (fun hu => k32 p10 p11 hu)
    let p13 := fun hu => k149 hu p6
    let p14 := fun hu => k129 hu p1
    let p15 := of_not_ne (fun hu => k4 hu p13 p14)
    let p16 := fun hu => k242 p15 hu
    let p17 := fun hu => k335 hu a0
    let p18 := of_not_ne (fun hu => k44 p16 p17 hu)
    k159 p12 p18
  have k577 : c 26 ≠ 0 → c 40 ≠ 2 → c 0 ≠ 1 → c 36 ≠ 2 → c 18 = 0 → c 6 ≠ 0 → c 11 ≠ 2 → c 39 ≠ 2 → c 14 ≠ 1 → c 25 = 2 → c 20 ≠ 2 → c 32 ≠ 1 → c 18 ≠ 1 → c 20 ≠ 0 → c 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
    let p0 := fun hu => k278 a9 hu
    let p1 := fun hu => k52 hu a9
    let p2 := fun hu => k378 hu p0 a11 p1
    let p3 := fun hu => k310 a4 hu
    let p4 := fun hu => k35 a4 hu
    let p5 := fun hu => k569 hu a6 a14 a3 a13 p3 p4 a12 a0 a1 a5 a7 a8
    let p6 := fun hu => k554 hu a2 p5 a3 a4 a1 a5
    let p7 := of_not_ne (fun hu => k37 a13 hu a10)
    let p8 := fun hu => k142 p7 hu
    let p9 := of_not_ne (fun hu => k70 p6 p8 hu)
    let p10 := fun hu => k229 hu p9
    let p11 := of_not_ne (fun hu => k14 p2 hu p10)
    let p12 := fun hu => k139 p11 hu
    let p13 := of_not_ne (fun hu => k60 hu p12 p0)
    let p14 := fun hu => k147 hu p13
    let p15 := fun hu => k348 hu
    let p16 := fun hu => k240 p11 hu
    let p17 := of_not_ne (fun hu => k53 a0 p16 hu)
    let p18 := fun hu => k301 hu p17
    k15 p14 p15 p18
  have k578 : c 40 ≠ 2 → c 0 ≠ 1 → c 0 ≠ 0 → c 36 ≠ 2 → c 18 = 0 → c 6 ≠ 0 → c 11 ≠ 2 → c 39 ≠ 2 → c 14 ≠ 1 → c 25 = 2 → c 20 ≠ 2 → c 32 ≠ 1 → c 18 ≠ 1 → c 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let p0 := of_not_ne (fun hu => k577 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a2)
    let p1 := fun hu => k179 p0 hu
    let p2 := fun hu => k54 p0 hu
    let p3 := fun hu => k392 hu p2 a5
    k82 p1 p3 a0
  have k579 : c 36 ≠ 2 → c 18 = 0 → c 14 ≠ 1 → c 25 = 2 → c 20 ≠ 2 → c 32 ≠ 1 → c 18 ≠ 1 → c 20 ≠ 0 → c 36 ≠ 0 → c 10 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k302 a9 hu
    let p1 := of_not_ne (fun hu => k73 a8 hu a0)
    let p2 := fun hu => k165 hu p1
    let p3 := of_not_ne (fun hu => k23 p0 p2 hu)
    let p4 := fun hu => k328 p3 hu
    let p5 := fun hu => k125 hu p1
    let p6 := fun hu => k197 hu a9
    let p7 := fun hu => k273 a9 hu
    let p8 := of_not_ne (fun hu => k28 p7 a2 hu)
    let p9 := fun hu => k281 hu p8
    let p10 := fun hu => k250 p8 hu
    let p11 := of_not_ne (fun hu => k578 p4 p5 p6 a0 a1 hu p9 p10 a2 a3 a4 a5 a6 a7)
    let p12 := fun hu => k576 hu
    let p13 := fun hu => k188 p8 hu
    let p14 := of_not_ne (fun hu => k92 hu p12 p13)
    k194 p11 p14
  have k580 : c 36 = 2 → c 39 ≠ 2 → c 14 ≠ 1 → c 25 = 2 → c 24 ≠ 1 → c 21 ≠ 2 → c 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k351 hu
    let p1 := fun hu => k126 hu a0
    let p2 := of_not_ne (fun hu => k2 a6 hu p1)
    let p3 := fun hu => k222 p2 hu
    let p4 := fun hu => k573 hu p3 a5 a6
    let p5 := fun hu => k520 hu
    let p6 := of_not_ne (fun hu => k97 p4 hu p5)
    let p7 := fun hu => k237 hu p6
    let p8 := fun hu => k253 a3 hu
    let p9 := of_not_ne (fun hu => k61 hu p7 p8)
    let p10 := fun hu => k259 p9 hu
    let p11 := fun hu => k263 hu p6
    let p12 := fun hu => k334 hu a0
    let p13 := of_not_ne (fun hu => k48 hu a4 p12)
    let p14 := fun hu => k151 p13 hu
    let p15 := fun hu => k331 a3 hu
    let p16 := of_not_ne (fun hu => k547 p15 p10 a2 hu p11 a1)
    let p17 := fun hu => k8 p16 hu
    let p18 := of_not_ne (fun hu => k523 hu p11 a4 p14 p17)
    let p19 := fun hu => k111 p18 hu
    let p20 := of_not_ne (fun hu => k89 p19 p11 hu)
    let p21 := fun hu => k232 hu p20
    let p22 := of_not_ne (fun hu => k77 p10 hu p21)
    let p23 := fun hu => k257 hu p22
    let p24 := fun hu => k219 hu p22
    let p25 := of_not_ne (fun hu => k76 hu p24 p15)
    let p26 := fun hu => k192 hu p25
    let p27 := fun hu => k346 hu
    let p28 := of_not_ne (fun hu => k11 p26 p27 hu)
    let p29 := fun hu => k120 hu p28
    let p30 := of_not_ne (fun hu => k9 hu p23 p29)
    let p31 := fun hu => k245 p30 hu
    let p32 := fun hu => k315 hu p20
    let p33 := of_not_ne (fun hu => k45 p31 hu p32)
    let p34 := fun hu => k205 p33 hu
    let p35 := fun hu => k163 p30 hu
    let p36 := fun hu => k344 hu
    let p37 := of_not_ne (fun hu => k31 p35 p36 hu)
    let p38 := fun hu => k185 p37 hu
    k88 p0 p34 p38
  have k581 : c 23 ≠ 1 → c 6 ≠ 0 → c 43 ≠ 2 → c 37 ≠ 2 → c 32 ≠ 1 → c 20 ≠ 2 → c 30 = 0 → c 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k543 a6 a3 a0 a2 a4 a5 hu a7 a1)
    let p1 := fun hu => k390 a6 hu a4 a0 a2
    let p2 := fun hu => k392 hu p1 a1
    let p3 := of_not_ne (fun hu => k82 hu p2 a7)
    k179 p0 p3
  have k582 : c 14 ≠ 1 → c 25 = 2 → c 20 ≠ 2 → c 32 ≠ 1 → c 18 ≠ 1 → c 20 ≠ 0 → c 36 ≠ 0 → c 21 ≠ 2 → c 10 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k576 hu
    let p1 := fun hu => k273 a8 hu
    let p2 := of_not_ne (fun hu => k28 p1 a0 hu)
    let p3 := fun hu => k188 p2 hu
    let p4 := of_not_ne (fun hu => k92 hu p0 p3)
    let p5 := fun hu => k194 hu p4
    let p6 := fun hu => k156 a1 hu
    let p7 := of_not_ne (fun hu => k63 hu a3 p6)
    let p8 := fun hu => k305 hu p7
    let p9 := fun hu => k250 p2 hu
    let p10 := of_not_ne (fun hu => k37 a5 hu a2)
    let p11 := fun hu => k183 p10 hu
    let p12 := fun hu => k197 hu a8
    let p13 := fun hu => k580 hu p9 a0 a1 p11 a7 p12
    let p14 := fun hu => k579 p13 hu a0 a1 a2 a3 a4 a5 a6 a8
    let p15 := of_not_ne (fun hu => k33 p14 a4 hu)
    let p16 := fun hu => k312 p15 hu
    let p17 := of_not_ne (fun hu => k56 p8 hu p16)
    let p18 := fun hu => k106 p17 hu
    let p19 := fun hu => k253 a1 hu
    let p20 := of_not_ne (fun hu => k61 hu p18 p19)
    let p21 := fun hu => k236 p20 hu
    let p22 := fun hu => k142 p10 hu
    let p23 := fun hu => k519 p22 hu
    let p24 := of_not_ne (fun hu => k97 p21 hu p23)
    let p25 := fun hu => k168 hu p24
    let p26 := of_not_ne (fun hu => k73 a6 hu p13)
    let p27 := fun hu => k125 hu p26
    let p28 := of_not_ne (fun hu => k2 p12 p27 hu)
    let p29 := fun hu => k223 p28 hu
    let p30 := of_not_ne (fun hu => k95 hu p25 p29)
    let p31 := fun hu => k215 hu p30
    let p32 := fun hu => k297 a8 hu
    let p33 := fun hu => k281 hu p2
    let p34 := of_not_ne (fun hu => k422 p15 hu p32 p33)
    let p35 := fun hu => k174 p34 hu
    let p36 := of_not_ne (fun hu => k29 p31 p35 hu)
    let p37 := fun hu => k113 p36 hu
    let p38 := fun hu => k331 a1 hu
    let p39 := fun hu => k302 a8 hu
    let p40 := fun hu => k165 hu p26
    let p41 := of_not_ne (fun hu => k23 p39 p40 hu)
    let p42 := fun hu => k328 p41 hu
    let p43 := of_not_ne (fun hu => k581 hu p5 p37 p38 a3 a2 p20 p42)
    let p44 := fun hu => k122 p34 hu
    let p45 := of_not_ne (fun hu => k19 hu p44 p33)
    let p46 := fun hu => k135 p45 hu
    let p47 := fun hu => k172 p36 hu
    let p48 := of_not_ne (fun hu => k86 p46 hu p47)
    k201 p43 p48
  have k583 : c 3 = 2 → c 38 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k346 hu
    let p1 := fun hu => k120 a0 hu
    let p2 := of_not_ne (fun hu => k11 hu p0 p1)
    let p3 := fun hu => k192 p2 hu
    let p4 := fun hu => k258 a0 hu
    let p5 := of_not_ne (fun hu => k77 a1 hu p4)
    let p6 := fun hu => k219 hu p5
    k76 p3 p6 a2
  have k584 : c 47 ≠ 0 → c 23 = 2 → c 49 = 1 → c 11 ≠ 1 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k263 hu a2
    let p1 := fun hu => k315 a1 hu
    let p2 := of_not_ne (fun hu => k89 hu p0 p1)
    let p3 := fun hu => k111 hu p2
    let p4 := of_not_ne (fun hu => k523 p3 p0 a4 a0 hu)
    let p5 := fun hu => k123 p4 hu
    let p6 := of_not_ne (fun hu => k19 hu a3 p5)
    let p7 := fun hu => k168 hu a2
    let p8 := of_not_ne (fun hu => k95 a0 p7 hu)
    let p9 := fun hu => k217 hu p8
    let p10 := of_not_ne (fun hu => k29 p3 hu p9)
    let p11 := fun hu => k171 p10 hu
    let p12 := fun hu => k202 a1 hu
    let p13 := of_not_ne (fun hu => k86 hu p11 p12)
    k135 p6 p13
  have k585 : c 3 = 0 → c 30 = 0 → c 11 ≠ 1 → c 37 ≠ 2 → c 24 ≠ 1 → c 20 ≠ 2 → c 32 ≠ 1 → c 36 ≠ 0 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k351 hu
    let p1 := fun hu => k163 a0 hu
    let p2 := fun hu => k344 hu
    let p3 := of_not_ne (fun hu => k31 p1 p2 hu)
    let p4 := fun hu => k185 p3 hu
    let p5 := of_not_ne (fun hu => k88 p0 hu p4)
    let p6 := fun hu => k205 hu p5
    let p7 := fun hu => k245 a0 hu
    let p8 := of_not_ne (fun hu => k45 p7 p6 hu)
    let p9 := fun hu => k315 p8 hu
    let p10 := fun hu => k236 a1 hu
    let p11 := fun hu => k363 hu a5 a7 a4
    let p12 := fun hu => k519 p11 hu
    let p13 := of_not_ne (fun hu => k97 p10 hu p12)
    let p14 := of_not_ne (fun hu => k584 hu p8 p13 a2 a4)
    let p15 := fun hu => k151 hu p14
    let p16 := of_not_ne (fun hu => k48 p15 a4 hu)
    let p17 := fun hu => k334 p16 hu
    let p18 := of_not_ne (fun hu => k73 a7 hu p17)
    let p19 := fun hu => k165 hu p18
    let p20 := of_not_ne (fun hu => k23 a8 p19 hu)
    let p21 := fun hu => k328 p20 hu
    let p22 := of_not_ne (fun hu => k581 p6 hu p9 a3 a6 a5 a1 p21)
    let p23 := fun hu => k576 hu
    let p24 := fun hu => k191 p20 hu
    let p25 := of_not_ne (fun hu => k92 hu p23 p24)
    k194 p22 p25
  have k586 : c 30 = 0 → c 11 ≠ 1 → c 37 ≠ 2 → c 24 ≠ 1 → c 20 ≠ 2 → c 32 ≠ 1 → c 36 ≠ 0 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k585 hu a0 a1 a2 a3 a4 a5 a6 a7
    let p1 := fun hu => k259 a0 hu
    let p2 := fun hu => k583 hu p1 a2
    let p3 := of_not_ne (fun hu => k9 p0 hu p2)
    let p4 := fun hu => k246 p3 hu
    let p5 := fun hu => k257 p3 hu
    let p6 := of_not_ne (fun hu => k77 p1 p5 hu)
    let p7 := fun hu => k232 p6 hu
    let p8 := fun hu => k236 a0 hu
    let p9 := fun hu => k363 hu a4 a6 a3
    let p10 := fun hu => k519 p9 hu
    let p11 := of_not_ne (fun hu => k97 p8 hu p10)
    let p12 := fun hu => k263 hu p11
    let p13 := of_not_ne (fun hu => k89 hu p12 p7)
    let p14 := fun hu => k313 hu p13
    let p15 := of_not_ne (fun hu => k45 p14 p4 hu)
    let p16 := of_not_ne (fun hu => k584 hu p15 p11 a1 a3)
    let p17 := fun hu => k151 hu p16
    let p18 := of_not_ne (fun hu => k48 p17 a3 hu)
    let p19 := fun hu => k334 p18 hu
    let p20 := of_not_ne (fun hu => k73 a6 hu p19)
    let p21 := fun hu => k165 hu p20
    let p22 := of_not_ne (fun hu => k23 a7 p21 hu)
    let p23 := fun hu => k328 p22 hu
    let p24 := of_not_ne (fun hu => k581 p4 hu p7 a2 a5 a4 a0 p23)
    let p25 := fun hu => k576 hu
    let p26 := fun hu => k191 p22 hu
    let p27 := of_not_ne (fun hu => k92 hu p25 p26)
    k194 p24 p27
  have k587 : c 25 = 2 → c 20 ≠ 2 → c 32 ≠ 1 → c 18 ≠ 1 → c 20 ≠ 0 → c 36 ≠ 0 → c 21 ≠ 2 → c 10 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k278 a0 hu
    let p1 := fun hu => k52 hu a0
    let p2 := fun hu => k378 hu p0 a2 p1
    let p3 := of_not_ne (fun hu => k582 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p4 := fun hu => k280 hu p3
    let p5 := fun hu => k331 a0 hu
    let p6 := of_not_ne (fun hu => k37 a4 hu a1)
    let p7 := fun hu => k183 p6 hu
    let p8 := fun hu => k302 a7 hu
    let p9 := fun hu => k586 hu p4 p5 p7 a1 a2 a5 p8
    let p10 := fun hu => k253 a0 hu
    let p11 := of_not_ne (fun hu => k61 p9 hu p10)
    let p12 := fun hu => k237 p11 hu
    let p13 := fun hu => k142 p6 hu
    let p14 := fun hu => k519 p13 hu
    let p15 := of_not_ne (fun hu => k97 hu p12 p14)
    let p16 := fun hu => k294 hu p15
    let p17 := of_not_ne (fun hu => k40 p16 hu a6)
    let p18 := fun hu => k208 hu p17
    let p19 := fun hu => k99 p17 hu
    let p20 := fun hu => k197 hu a7
    let p21 := of_not_ne (fun hu => k2 p20 p18 hu)
    let p22 := fun hu => k126 p21 hu
    let p23 := fun hu => k156 a0 hu
    let p24 := of_not_ne (fun hu => k63 hu a2 p23)
    let p25 := fun hu => k305 hu p24
    let p26 := fun hu => k106 hu p11
    let p27 := of_not_ne (fun hu => k56 p25 p26 hu)
    let p28 := fun hu => k312 hu p27
    let p29 := of_not_ne (fun hu => k33 hu a3 p28)
    let p30 := fun hu => k297 a7 hu
    let p31 := fun hu => k384 hu p30 a5 p18 a6
    let p32 := of_not_ne (fun hu => k23 p8 p31 hu)
    let p33 := fun hu => k328 p32 hu
    let p34 := fun hu => k576 hu
    let p35 := fun hu => k191 p32 hu
    let p36 := of_not_ne (fun hu => k92 hu p34 p35)
    let p37 := fun hu => k194 hu p36
    let p38 := fun hu => k554 hu p18 p19 p22 p29 p33 p37
    let p39 := of_not_ne (fun hu => k70 p38 p13 hu)
    let p40 := fun hu => k229 hu p39
    let p41 := of_not_ne (fun hu => k14 p2 hu p40)
    let p42 := fun hu => k139 p41 hu
    let p43 := of_not_ne (fun hu => k60 hu p42 p0)
    let p44 := fun hu => k147 hu p43
    let p45 := fun hu => k348 hu
    let p46 := of_not_ne (fun hu => k15 p44 p45 hu)
    let p47 := fun hu => k301 p46 hu
    let p48 := of_not_ne (fun hu => k379 p41 p38 hu p47)
    k392 p48 p47 p37
  have k588 : c 36 = 1 → c 10 = 0 → c 40 ≠ 2 → c 6 ≠ 0 → c 32 ≠ 1 → c 25 ≠ 2 → c 49 = 0 → c 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k294 hu a6
    let p1 := fun hu => k197 hu a1
    let p2 := fun hu => k125 hu a0
    let p3 := of_not_ne (fun hu => k2 p1 p2 hu)
    let p4 := fun hu => k209 p3 hu
    let p5 := of_not_ne (fun hu => k40 p0 hu p4)
    let p6 := of_not_ne (fun hu => k553 p5 a5 a4 hu)
    let p7 := fun hu => k310 hu p6
    let p8 := fun hu => k297 a1 hu
    let p9 := fun hu => k99 p5 hu
    let p10 := of_not_ne (fun hu => k66 p8 p9 hu)
    let p11 := fun hu => k343 hu p10
    let p12 := of_not_ne (fun hu => k33 p7 hu p11)
    let p13 := fun hu => k212 hu p10
    let p14 := of_not_ne (fun hu => k19 hu a7 p13)
    let p15 := fun hu => k121 hu p14
    let p16 := fun hu => k305 p6 hu
    let p17 := of_not_ne (fun hu => k63 p16 a4 hu)
    let p18 := fun hu => k293 hu p17
    let p19 := fun hu => k333 hu a0
    k398 p12 p15 p18 p19
  have k589 : c 12 = 2 → c 40 ≠ 2 → c 6 ≠ 0 → c 20 ≠ 2 → c 32 ≠ 1 → c 25 ≠ 2 → c 24 ≠ 1 → c 49 = 0 → c 14 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k294 hu a7
    let p1 := fun hu => k274 hu a8
    let p2 := fun hu => k304 hu a0
    let p3 := of_not_ne (fun hu => k16 hu p1 p2)
    let p4 := fun hu => k197 hu p3
    let p5 := fun hu => k167 hu a7
    let p6 := fun hu => k280 hu a8
    let p7 := fun hu => k588 hu p3 a1 a2 a4 a5 a7 p6
    let p8 := fun hu => k166 a0 hu
    let p9 := of_not_ne (fun hu => k73 hu p7 p8)
    let p10 := fun hu => k332 hu p9
    let p11 := of_not_ne (fun hu => k48 p10 a6 hu)
    let p12 := fun hu => k153 p11 hu
    let p13 := of_not_ne (fun hu => k95 p5 hu p12)
    let p14 := fun hu => k222 hu p13
    let p15 := of_not_ne (fun hu => k2 p4 p14 hu)
    let p16 := fun hu => k209 p15 hu
    let p17 := of_not_ne (fun hu => k40 p0 hu p16)
    let p18 := of_not_ne (fun hu => k553 p17 a5 a4 hu)
    let p19 := fun hu => k310 hu p18
    let p20 := fun hu => k297 p3 hu
    let p21 := fun hu => k99 p17 hu
    let p22 := of_not_ne (fun hu => k66 p20 p21 hu)
    let p23 := fun hu => k343 hu p22
    let p24 := of_not_ne (fun hu => k33 p19 hu p23)
    let p25 := fun hu => k212 hu p22
    let p26 := of_not_ne (fun hu => k19 hu p6 p25)
    let p27 := fun hu => k121 hu p26
    k398 p24 p27 a3 a6
  have k590 : c 40 = 1 → c 6 ≠ 0 → c 12 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k327 hu a0
    let p1 := of_not_ne (fun hu => k23 hu p0 a2)
    let p2 := of_not_ne (fun hu => k392 a0 hu a1)
    let p3 := fun hu => k576 hu
    k512 p1 p2 p3
  have k591 : c 36 = 2 → c 34 ≠ 0 → c 20 ≠ 2 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k75 hu a0
    let p1 := fun hu => k363 hu a2 p0 a3
    let p2 := fun hu => k178 hu a0
    k70 a1 p1 p2
  have k592 : c 36 = 0 → c 47 ≠ 0 → c 24 ≠ 1 → c 12 ≠ 2 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k373 a0 a4 a3 hu)
    let p1 := fun hu => k222 p0 hu
    let p2 := fun hu => k332 hu a0
    let p3 := of_not_ne (fun hu => k48 p2 a2 hu)
    let p4 := fun hu => k153 p3 hu
    k95 a1 p1 p4
  have k593 : c 25 = 1 → c 37 ≠ 2 → c 49 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k351 hu
    let p1 := fun hu => k330 a0 hu
    let p2 := of_not_ne (fun hu => k76 hu p1 a1)
    let p3 := fun hu => k218 p2 hu
    let p4 := fun hu => k236 hu a2
    let p5 := fun hu => k252 a0 hu
    let p6 := of_not_ne (fun hu => k61 p4 p5 hu)
    let p7 := fun hu => k261 p6 hu
    let p8 := of_not_ne (fun hu => k77 p3 hu p7)
    let p9 := fun hu => k257 hu p8
    let p10 := fun hu => k583 hu p3 a1
    let p11 := of_not_ne (fun hu => k9 hu p9 p10)
    let p12 := fun hu => k245 p11 hu
    let p13 := fun hu => k262 hu a2
    let p14 := fun hu => k231 p8 hu
    let p15 := of_not_ne (fun hu => k89 p13 p14 hu)
    let p16 := fun hu => k315 hu p15
    let p17 := of_not_ne (fun hu => k45 p12 hu p16)
    let p18 := fun hu => k205 p17 hu
    let p19 := fun hu => k163 p11 hu
    let p20 := fun hu => k344 hu
    let p21 := of_not_ne (fun hu => k31 p19 p20 hu)
    let p22 := fun hu => k185 p21 hu
    k88 p0 p18 p22
  have k594 : c 28 = 2 → c 18 ≠ 1 → c 0 = 0 → c 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k312 hu a0
    let p1 := of_not_ne (fun hu => k33 hu a1 p0)
    let p2 := fun hu => k320 hu a0
    let p3 := of_not_ne (fun hu => k352 a2 hu a3 p2)
    k341 p1 p3
  have k595 : c 32 ≠ 0 → c 20 ≠ 2 → c 49 = 0 → c 8 ≠ 0 → c 26 ≠ 2 → c 36 ≠ 0 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k362 hu a0 a1 a5 a6
    let p1 := of_not_ne (fun hu => k14 a3 hu p0)
    let p2 := of_not_ne (fun hu => k358 p1 hu a4)
    let p3 := fun hu => k203 hu p2
    let p4 := fun hu => k350 hu
    let p5 := of_not_ne (fun hu => k360 p1 hu a0 a4)
    let p6 := of_not_ne (fun hu => k593 p5 hu a2)
    let p7 := fun hu => k214 hu p6
    k55 p3 p4 p7
  have k596 : c 25 = 1 → c 49 = 0 → c 8 ≠ 0 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k350 hu
    let p1 := of_not_ne (fun hu => k593 a0 hu a1)
    let p2 := fun hu => k214 hu p1
    let p3 := of_not_ne (fun hu => k55 hu p0 p2)
    let p4 := fun hu => k203 p3 hu
    let p5 := fun hu => k358 hu p4 a3
    let p6 := of_not_ne (fun hu => k14 a2 p5 hu)
    let p7 := fun hu => k277 a0 hu
    let p8 := of_not_ne (fun hu => k60 p4 p7 hu)
    k140 p6 p8
  have k597 : c 35 = 2 → c 22 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k289 a0 hu
    let p1 := fun hu => k470 hu a0 p0
    let p2 := fun hu => k471 hu a0 p0
    k44 p1 p2 a1
  have k598 : c 33 = 0 → c 24 ≠ 1 → c 39 ≠ 1 → c 20 = 2 → c 14 ≠ 2 → c 43 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k210 hu a0
    let p1 := fun hu => k341 hu a0
    let p2 := of_not_ne (fun hu => k361 a3 p1 hu a1)
    let p3 := fun hu => k123 p2 hu
    let p4 := of_not_ne (fun hu => k19 p0 hu p3)
    let p5 := fun hu => k136 p4 hu
    let p6 := fun hu => k280 p4 hu
    let p7 := of_not_ne (fun hu => k28 hu p6 a4)
    let p8 := fun hu => k248 p7 hu
    let p9 := of_not_ne (fun hu => k80 p8 a2 hu)
    let p10 := fun hu => k162 p9 hu
    let p11 := of_not_ne (fun hu => k86 hu p5 p10)
    let p12 := fun hu => k200 hu p11
    let p13 := fun hu => k381 hu p10 a2
    let p14 := of_not_ne (fun hu => k45 p12 p13 hu)
    let p15 := of_not_ne (fun hu => k370 p2 p10 p0 hu)
    let p16 := fun hu => k112 p15 hu
    let p17 := of_not_ne (fun hu => k89 a5 p16 hu)
    k315 p14 p17
  have k599 : c 33 = 2 → c 2 ≠ 0 → c 12 = 0 → c 43 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k302 hu a2
    let p1 := fun hu => k299 hu a0
    let p2 := of_not_ne (fun hu => k16 p0 hu p1)
    let p3 := fun hu => k274 p2 hu
    let p4 := fun hu => k189 a2 hu
    let p5 := fun hu => k576 hu
    let p6 := of_not_ne (fun hu => k92 p4 p5 hu)
    let p7 := fun hu => k188 hu p6
    let p8 := of_not_ne (fun hu => k28 hu p3 p7)
    let p9 := fun hu => k279 hu p8
    let p10 := fun hu => k212 hu a0
    let p11 := of_not_ne (fun hu => k19 p9 hu p10)
    let p12 := fun hu => k122 hu p11
    let p13 := of_not_ne (fun hu => k5 a1 p12 hu)
    let p14 := fun hu => k248 p8 hu
    let p15 := fun hu => k345 hu
    let p16 := fun hu => k336 hu p6
    let p17 := fun hu => k597 hu p16
    let p18 := of_not_ne (fun hu => k72 p15 hu p17)
    let p19 := fun hu => k268 p18 hu
    let p20 := of_not_ne (fun hu => k80 p14 p19 hu)
    let p21 := fun hu => k162 p20 hu
    let p22 := of_not_ne (fun hu => k370 p13 p21 p9 hu)
    let p23 := fun hu => k112 p22 hu
    let p24 := fun hu => k136 p11 hu
    let p25 := of_not_ne (fun hu => k86 hu p24 p21)
    let p26 := fun hu => k200 hu p25
    let p27 := fun hu => k381 hu p21 p19
    let p28 := of_not_ne (fun hu => k45 p26 p27 hu)
    let p29 := fun hu => k315 p28 hu
    k89 a3 p23 p29
  have k600 : c 33 = 1 → c 28 ≠ 1 → c 18 ≠ 2 → c 21 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k342 hu a0
    let p1 := of_not_ne (fun hu => k33 hu p0 a2)
    let p2 := fun hu => k310 p1 hu
    let p3 := fun hu => k99 hu a0
    let p4 := of_not_ne (fun hu => k40 a3 p3 hu)
    let p5 := fun hu => k320 p4 hu
    k56 p2 a1 p5
  have k601 : c 0 = 0 → c 6 ≠ 0 → c 12 ≠ 0 → c 18 = 0 → c 20 = 2 → c 33 ≠ 1 → c 33 ≠ 0 → c 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k3 a0 hu
    let p1 := fun hu => k124 a0 hu
    let p2 := of_not_ne (fun hu => k66 a6 a5 hu)
    let p3 := fun hu => k100 hu p2
    let p4 := fun hu => k384 hu a6 p1 p0 p3
    let p5 := of_not_ne (fun hu => k23 a2 p4 hu)
    let p6 := fun hu => k166 p5 hu
    let p7 := fun hu => k328 p5 hu
    let p8 := fun hu => k554 hu p0 a5 p6 a3 p7 a1
    let p9 := fun hu => k197 a0 hu
    k560 a4 a7 p8 p9 p6 p4
  have k602 : c 6 ≠ 0 → c 18 = 0 → c 20 = 2 → c 33 ≠ 1 → c 33 ≠ 0 → c 49 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k294 hu a5
    let p1 := of_not_ne (fun hu => k66 a4 a3 hu)
    let p2 := fun hu => k100 hu p1
    let p3 := of_not_ne (fun hu => k40 p0 hu p2)
    let p4 := fun hu => k208 hu p3
    let p5 := fun hu => k282 hu a1
    let p6 := fun hu => k262 hu a5
    let p7 := fun hu => k599 p1 p5 hu p6
    let p8 := fun hu => k601 hu a0 p7 a1 a2 a3 a4 p0
    let p9 := of_not_ne (fun hu => k2 p8 p4 hu)
    let p10 := fun hu => k126 p9 hu
    let p11 := of_not_ne (fun hu => k573 a5 hu p2 p8)
    let p12 := fun hu => k152 hu p11
    let p13 := fun hu => k184 a2 hu
    let p14 := of_not_ne (fun hu => k48 hu p12 p13)
    let p15 := fun hu => k332 p14 hu
    let p16 := fun hu => k384 hu a4 p15 p4 p2
    let p17 := of_not_ne (fun hu => k23 p7 p16 hu)
    let p18 := fun hu => k328 p17 hu
    let p19 := fun hu => k554 hu p4 a3 p10 a1 p18 a0
    let p20 := of_not_ne (fun hu => k73 p15 hu p10)
    let p21 := fun hu => k177 hu p20
    let p22 := fun hu => k143 a2 hu
    k70 p19 p21 p22
  have k603 : c 12 = 1 → c 24 ≠ 2 → c 21 ≠ 2 → c 33 ≠ 0 → c 49 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k303 hu a0
    let p1 := fun hu => k352 hu a3 p0 a2
    let p2 := of_not_ne (fun hu => k573 a4 hu a2 p1)
    let p3 := fun hu => k152 hu p2
    let p4 := of_not_ne (fun hu => k48 hu p3 a1)
    let p5 := fun hu => k294 hu a4
    let p6 := of_not_ne (fun hu => k40 p5 hu a2)
    let p7 := fun hu => k208 hu p6
    let p8 := of_not_ne (fun hu => k384 a0 a3 hu p7 a2)
    k332 p4 p8
  have k604 : c 3 = 0 → c 23 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k351 hu
    let p1 := fun hu => k245 a0 hu
    let p2 := of_not_ne (fun hu => k45 p1 hu a1)
    let p3 := fun hu => k205 p2 hu
    let p4 := fun hu => k163 a0 hu
    let p5 := fun hu => k344 hu
    let p6 := of_not_ne (fun hu => k31 p4 p5 hu)
    let p7 := fun hu => k185 p6 hu
    k88 p0 p3 p7
  have k605 : c 30 = 0 → c 38 ≠ 2 → c 3 ≠ 0 → c 34 ≠ 0 → c 20 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k251 hu a0
    let p1 := fun hu => k259 a0 hu
    let p2 := of_not_ne (fun hu => k77 p1 hu a1)
    let p3 := fun hu => k257 hu p2
    let p4 := of_not_ne (fun hu => k9 a2 p3 hu)
    let p5 := of_not_ne (fun hu => k583 p4 p1 hu)
    let p6 := fun hu => k331 hu p5
    let p7 := of_not_ne (fun hu => k51 p0 hu p6)
    let p8 := fun hu => k155 p7 hu
    let p9 := of_not_ne (fun hu => k421 a4 hu p8 a3)
    let p10 := fun hu => k350 hu
    let p11 := fun hu => k214 hu p5
    let p12 := of_not_ne (fun hu => k55 hu p10 p11)
    let p13 := fun hu => k203 p12 hu
    let p14 := fun hu => k277 p7 hu
    let p15 := of_not_ne (fun hu => k60 p13 p14 hu)
    k140 p9 p15
  have k606 : c 38 ≠ 2 → c 3 ≠ 0 → c 28 ≠ 0 → c 30 ≠ 1 → c 34 ≠ 0 → c 20 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k605 hu a0 a1 a4 a5
    let p1 := of_not_ne (fun hu => k61 p0 a3 hu)
    let p2 := fun hu => k107 hu p1
    let p3 := of_not_ne (fun hu => k56 a2 hu p2)
    let p4 := fun hu => k306 p3 hu
    let p5 := fun hu => k293 a5 hu
    let p6 := of_not_ne (fun hu => k63 hu p4 p5)
    let p7 := fun hu => k154 hu p6
    let p8 := fun hu => k253 hu p1
    let p9 := of_not_ne (fun hu => k51 p7 hu p8)
    let p10 := fun hu => k330 p9 hu
    let p11 := fun hu => k277 p9 hu
    let p12 := of_not_ne (fun hu => k421 a5 hu p4 a4)
    let p13 := fun hu => k140 p12 hu
    let p14 := of_not_ne (fun hu => k60 hu p11 p13)
    let p15 := fun hu => k203 hu p14
    let p16 := fun hu => k350 hu
    let p17 := of_not_ne (fun hu => k55 p15 p16 hu)
    let p18 := fun hu => k214 p17 hu
    let p19 := of_not_ne (fun hu => k76 hu p10 p18)
    let p20 := fun hu => k218 p19 hu
    let p21 := fun hu => k583 hu p20 p18
    let p22 := of_not_ne (fun hu => k9 a1 hu p21)
    let p23 := of_not_ne (fun hu => k77 p20 hu a0)
    k257 p22 p23
  have k607 : c 23 ≠ 2 → c 28 ≠ 0 → c 43 ≠ 1 → c 30 ≠ 1 → c 34 ≠ 0 → c 20 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k604 hu a0
    let p1 := of_not_ne (fun hu => k606 hu p0 a1 a3 a4 a5)
    let p2 := fun hu => k232 p1 hu
    let p3 := of_not_ne (fun hu => k89 hu a2 p2)
    let p4 := fun hu => k313 hu p3
    let p5 := fun hu => k258 hu p1
    let p6 := of_not_ne (fun hu => k9 p0 hu p5)
    let p7 := fun hu => k246 p6 hu
    k45 p4 p7 a0
  have k608 : c 11 ≠ 0 → c 11 ≠ 2 → c 14 ≠ 0 → c 23 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k19 a0 hu a1)
    let p1 := fun hu => k280 p0 hu
    let p2 := of_not_ne (fun hu => k28 a2 p1 hu)
    let p3 := fun hu => k202 a3 hu
    let p4 := fun hu => k351 hu
    let p5 := fun hu => k206 a3 hu
    let p6 := of_not_ne (fun hu => k88 p4 hu p5)
    let p7 := fun hu => k114 hu p6
    k403 p2 p3 a0 p7
  have k609 : c 11 = 2 → c 24 = 1 → c 20 ≠ 0 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k123 hu a0
    let p1 := of_not_ne (fun hu => k450 a1 a2 p0 hu)
    let p2 := fun hu => k212 a0 hu
    let p3 := of_not_ne (fun hu => k66 a3 hu p2)
    k342 p1 p3
  have k610 : c 11 ≠ 0 → c 11 ≠ 2 → c 23 = 2 → c 36 = 0 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k608 a0 a1 hu a2)
    let p1 := fun hu => k576 hu
    let p2 := of_not_ne (fun hu => k414 p0 a3 hu p1)
    let p3 := of_not_ne (fun hu => k19 a0 hu a1)
    let p4 := fun hu => k211 p3 hu
    let p5 := fun hu => k273 hu p0
    k431 p2 p4 p5 a4
  have k611 : c 36 = 0 → c 21 ≠ 2 → c 20 = 2 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k332 hu a0
    let p1 := fun hu => k184 a2 hu
    let p2 := of_not_ne (fun hu => k48 p0 hu p1)
    let p3 := fun hu => k152 p2 hu
    let p4 := fun hu => k124 hu a0
    let p5 := fun hu => k573 hu p3 a1 p4
    let p6 := fun hu => k509 p0 hu
    let p7 := of_not_ne (fun hu => k97 p5 hu p6)
    let p8 := fun hu => k263 hu p7
    let p9 := fun hu => k295 hu p7
    let p10 := of_not_ne (fun hu => k40 hu p9 a1)
    let p11 := fun hu => k318 p10 hu
    let p12 := fun hu => k237 hu p7
    let p13 := fun hu => k176 hu a0
    let p14 := of_not_ne (fun hu => k607 hu p11 p8 p12 p13 a2)
    let p15 := fun hu => k315 p14 hu
    let p16 := of_not_ne (fun hu => k89 hu p8 p15)
    let p17 := fun hu => k111 hu p16
    let p18 := fun hu => k39 hu a2
    let p19 := fun hu => k609 hu p2 p18 a3
    let p20 := of_not_ne (fun hu => k610 hu p19 p14 a0 a1)
    let p21 := fun hu => k135 p20 hu
    let p22 := fun hu => k202 p14 hu
    let p23 := of_not_ne (fun hu => k86 p21 hu p22)
    let p24 := fun hu => k171 hu p23
    let p25 := fun hu => k121 hu p20
    let p26 := fun hu => k266 hu p2
    let p27 := of_not_ne (fun hu => k5 p25 p26 hu)
    let p28 := fun hu => k175 p27 hu
    k29 p17 p24 p28
  have k612 : c 24 = 1 → c 11 = 0 → c 23 = 2 → c 12 ≠ 0 → c 36 ≠ 0 → c 21 ≠ 2 → c 24 ≠ 2 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k135 a1 hu
    let p1 := fun hu => k202 a2 hu
    let p2 := of_not_ne (fun hu => k86 p0 hu p1)
    let p3 := fun hu => k171 hu p2
    let p4 := fun hu => k121 hu a1
    let p5 := fun hu => k266 hu a0
    let p6 := of_not_ne (fun hu => k5 p4 p5 hu)
    let p7 := fun hu => k175 p6 hu
    let p8 := of_not_ne (fun hu => k29 hu p3 p7)
    let p9 := fun hu => k111 p8 hu
    let p10 := fun hu => k49 hu a0
    let p11 := fun hu => k333 a0 hu
    let p12 := of_not_ne (fun hu => k73 a4 p11 hu)
    let p13 := fun hu => k166 hu p12
    let p14 := of_not_ne (fun hu => k23 a3 hu p13)
    let p15 := fun hu => k303 hu p14
    let p16 := fun hu => k352 hu a7 p15 a5
    let p17 := fun hu => k570 hu p6 p10 a5 p16
    let p18 := fun hu => k315 a2 hu
    k89 p9 p17 p18
  have k613 : c 11 = 0 → c 23 = 2 → c 12 ≠ 0 → c 21 ≠ 2 → c 20 = 2 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k576 hu
    let p1 := fun hu => k184 a4 hu
    let p2 := fun hu => k611 hu a3 a4 a5
    let p3 := fun hu => k612 hu a0 a1 a2 p2 a3 p1 a5
    let p4 := of_not_ne (fun hu => k48 hu p3 p1)
    let p5 := fun hu => k151 p4 hu
    let p6 := fun hu => k20 a0 hu
    let p7 := fun hu => k584 p5 a1 hu p6 p3
    let p8 := fun hu => k520 hu
    let p9 := of_not_ne (fun hu => k97 hu p7 p8)
    let p10 := fun hu => k603 hu p1 a3 a5 p9
    let p11 := of_not_ne (fun hu => k23 a2 p10 hu)
    let p12 := fun hu => k191 p11 hu
    let p13 := of_not_ne (fun hu => k92 hu p0 p12)
    let p14 := fun hu => k194 hu p13
    let p15 := fun hu => k294 hu p9
    let p16 := of_not_ne (fun hu => k40 p15 hu a3)
    let p17 := fun hu => k99 p16 hu
    let p18 := fun hu => k602 p14 hu a4 p17 a5 p9
    let p19 := fun hu => k166 p11 hu
    let p20 := of_not_ne (fun hu => k73 p2 hu p19)
    let p21 := fun hu => k121 hu a0
    let p22 := fun hu => k319 p16 hu
    let p23 := fun hu => k236 hu p9
    let p24 := fun hu => k328 p11 hu
    let p25 := fun hu => k534 p20 p21 hu p22 p23 p24 p14
    let p26 := fun hu => k325 hu a4
    k33 p18 p25 p26
  have k614 : c 11 ≠ 2 → c 11 ≠ 0 → c 23 = 2 → c 12 ≠ 0 → c 36 ≠ 0 → c 21 ≠ 2 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k608 a1 a0 hu a2)
    let p1 := fun hu => k273 hu p0
    let p2 := of_not_ne (fun hu => k19 a1 hu a0)
    let p3 := fun hu => k211 p2 hu
    let p4 := of_not_ne (fun hu => k66 a6 p3 hu)
    let p5 := fun hu => k299 hu p4
    let p6 := of_not_ne (fun hu => k16 p1 hu p5)
    let p7 := fun hu => k303 p6 hu
    let p8 := fun hu => k186 p0 hu
    let p9 := fun hu => k576 hu
    let p10 := of_not_ne (fun hu => k92 p8 p9 hu)
    let p11 := fun hu => k191 hu p10
    k23 a3 p7 p11
  have k615 : c 23 = 2 → c 12 ≠ 0 → c 21 ≠ 2 → c 20 = 2 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k613 hu a0 a1 a2 a3 a4
    let p1 := fun hu => k611 hu a2 a3 a4
    let p2 := of_not_ne (fun hu => k614 hu p0 a0 a1 p1 a2 a4)
    let p3 := fun hu => k212 p2 hu
    let p4 := of_not_ne (fun hu => k66 a4 hu p3)
    let p5 := fun hu => k99 hu p4
    let p6 := of_not_ne (fun hu => k40 hu p5 a2)
    let p7 := fun hu => k39 hu a3
    let p8 := fun hu => k609 p2 hu p7 a4
    let p9 := fun hu => k184 a3 hu
    let p10 := of_not_ne (fun hu => k48 hu p8 p9)
    let p11 := fun hu => k151 p10 hu
    let p12 := fun hu => k22 hu p2
    let p13 := fun hu => k584 p11 a0 hu p12 p8
    let p14 := fun hu => k520 hu
    let p15 := of_not_ne (fun hu => k97 hu p13 p14)
    k294 p6 p15
  have k616 : c 29 ≠ 0 → c 29 ≠ 1 → c 26 ≠ 2 → c 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k358 hu a0 a2
    let p1 := of_not_ne (fun hu => k60 a0 a1 hu)
    let p2 := fun hu => k140 hu p1
    k14 a3 p0 p2
  have k617 : c 25 = 1 → c 26 ≠ 2 → c 38 ≠ 2 → c 8 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k330 a0 hu
    let p1 := fun hu => k277 a0 hu
    let p2 := of_not_ne (fun hu => k616 hu p1 a1 a3)
    let p3 := fun hu => k203 hu p2
    let p4 := fun hu => k350 hu
    let p5 := of_not_ne (fun hu => k55 p3 p4 hu)
    let p6 := fun hu => k214 p5 hu
    let p7 := of_not_ne (fun hu => k76 hu p0 p6)
    let p8 := fun hu => k218 p7 hu
    let p9 := fun hu => k583 hu p8 p6
    let p10 := of_not_ne (fun hu => k9 a4 hu p9)
    let p11 := of_not_ne (fun hu => k77 p8 hu a2)
    k257 p10 p11
  have k618 : c 29 = 0 → c 25 ≠ 1 → c 38 ≠ 2 → c 30 ≠ 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k276 hu a0
    let p1 := of_not_ne (fun hu => k51 p0 a1 hu)
    let p2 := fun hu => k253 p1 hu
    let p3 := of_not_ne (fun hu => k61 hu a3 p2)
    let p4 := fun hu => k259 p3 hu
    let p5 := fun hu => k203 hu a0
    let p6 := fun hu => k350 hu
    let p7 := of_not_ne (fun hu => k55 p5 p6 hu)
    let p8 := fun hu => k214 p7 hu
    let p9 := fun hu => k583 hu p4 p8
    let p10 := of_not_ne (fun hu => k9 a4 hu p9)
    let p11 := of_not_ne (fun hu => k77 p4 hu a2)
    k257 p10 p11
  have k619 : c 30 = 2 → c 25 ≠ 1 → c 28 ≠ 0 → c 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k253 hu a0
    let p1 := of_not_ne (fun hu => k51 hu a1 p0)
    let p2 := fun hu => k154 p1 hu
    let p3 := fun hu => k107 hu a0
    let p4 := of_not_ne (fun hu => k56 a2 hu p3)
    let p5 := fun hu => k306 p4 hu
    k63 p2 p5 a3
  have k620 : c 33 = 1 → c 12 ≠ 0 → c 21 ≠ 2 → c 36 ≠ 0 → c 33 ≠ 0 → c 20 = 2 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k604 hu a7
    let p1 := fun hu => k99 hu a0
    let p2 := of_not_ne (fun hu => k40 hu p1 a2)
    let p3 := fun hu => k294 p2 hu
    let p4 := fun hu => k520 hu
    let p5 := of_not_ne (fun hu => k97 p3 hu p4)
    let p6 := fun hu => k237 hu p5
    let p7 := fun hu => k342 hu a0
    let p8 := fun hu => k325 hu a5
    let p9 := of_not_ne (fun hu => k33 hu p7 p8)
    let p10 := fun hu => k310 p9 hu
    let p11 := fun hu => k263 hu p5
    let p12 := of_not_ne (fun hu => k607 a7 p10 p11 p6 hu a5)
    let p13 := fun hu => k285 p12 hu
    let p14 := fun hu => k298 hu a0
    let p15 := fun hu => k352 hu a4 p14 a2
    let p16 := fun hu => k39 hu a5
    let p17 := fun hu => k211 hu a0
    let p18 := of_not_ne (fun hu => k19 a6 p17 hu)
    let p19 := fun hu => k123 hu p18
    let p20 := fun hu => k450 hu p16 p19 p7
    let p21 := fun hu => k184 a5 hu
    let p22 := of_not_ne (fun hu => k48 hu p20 p21)
    let p23 := fun hu => k151 p22 hu
    let p24 := fun hu => k168 hu p5
    let p25 := of_not_ne (fun hu => k95 p23 p24 hu)
    let p26 := fun hu => k223 hu p25
    let p27 := of_not_ne (fun hu => k2 p15 hu p26)
    let p28 := fun hu => k125 p27 hu
    let p29 := of_not_ne (fun hu => k73 a3 p28 hu)
    let p30 := fun hu => k166 hu p29
    let p31 := of_not_ne (fun hu => k23 a1 hu p30)
    let p32 := fun hu => k327 p31 hu
    let p33 := of_not_ne (fun hu => k82 p13 p32 hu)
    let p34 := fun hu => k181 hu p33
    let p35 := of_not_ne (fun hu => k523 hu p11 p20 p23 p19)
    let p36 := fun hu => k111 p35 hu
    let p37 := of_not_ne (fun hu => k89 p36 p11 hu)
    let p38 := fun hu => k232 hu p37
    let p39 := fun hu => k227 hu p12
    let p40 := fun hu => k617 hu p34 p38 p39 p0
    let p41 := fun hu => k293 a5 hu
    let p42 := fun hu => k619 hu p40 p10 p41
    let p43 := of_not_ne (fun hu => k61 hu p6 p42)
    let p44 := fun hu => k259 p43 hu
    let p45 := of_not_ne (fun hu => k77 p44 hu p38)
    let p46 := fun hu => k257 hu p45
    let p47 := fun hu => k251 hu p43
    let p48 := of_not_ne (fun hu => k51 p47 p40 hu)
    let p49 := fun hu => k331 p48 hu
    let p50 := fun hu => k583 hu p44 p49
    k9 p0 p46 p50
  have k621 : c 38 ≠ 0 → c 37 ≠ 2 → c 38 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k77 a0 hu a2)
    let p1 := fun hu => k257 hu p0
    let p2 := fun hu => k583 hu a0 a1
    k9 a3 p1 p2
  have k622 : c 49 = 0 → c 14 ≠ 1 → c 33 ≠ 1 → c 12 ≠ 0 → c 21 ≠ 2 → c 33 ≠ 0 → c 20 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k611 hu a4 a6 a5
    let p1 := fun hu => k184 a6 hu
    let p2 := fun hu => k603 hu p1 a4 a5 a0
    let p3 := of_not_ne (fun hu => k23 a3 p2 hu)
    let p4 := fun hu => k166 p3 hu
    let p5 := of_not_ne (fun hu => k73 p0 hu p4)
    let p6 := fun hu => k333 hu p5
    let p7 := of_not_ne (fun hu => k48 hu p6 p1)
    let p8 := fun hu => k265 hu p7
    let p9 := fun hu => k576 hu
    let p10 := fun hu => k191 p3 hu
    let p11 := of_not_ne (fun hu => k92 hu p9 p10)
    let p12 := fun hu => k194 hu p11
    let p13 := fun hu => k602 p12 hu a6 a2 a5 a0
    let p14 := fun hu => k325 hu a6
    let p15 := of_not_ne (fun hu => k33 p13 hu p14)
    let p16 := fun hu => k294 hu a0
    let p17 := of_not_ne (fun hu => k40 p16 hu a4)
    let p18 := fun hu => k319 p17 hu
    let p19 := fun hu => k236 hu a0
    let p20 := fun hu => k328 p3 hu
    k534 p5 p8 p15 p18 p19 p20 p12
  have k623 : c 25 ≠ 1 → c 28 ≠ 0 → c 43 ≠ 1 → c 30 ≠ 1 → c 14 ≠ 1 → c 2 ≠ 1 → c 32 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k604 hu a7
    let p1 := fun hu => k619 hu a0 a1 a6
    let p2 := of_not_ne (fun hu => k61 hu a3 p1)
    let p3 := fun hu => k259 p2 hu
    let p4 := fun hu => k251 hu p2
    let p5 := of_not_ne (fun hu => k51 p4 a0 hu)
    let p6 := fun hu => k331 p5 hu
    let p7 := fun hu => k583 hu p3 p6
    let p8 := of_not_ne (fun hu => k9 p0 hu p7)
    let p9 := fun hu => k246 p8 hu
    let p10 := of_not_ne (fun hu => k45 hu p9 a7)
    let p11 := of_not_ne (fun hu => k621 p3 p6 hu p0)
    let p12 := fun hu => k232 p11 hu
    let p13 := of_not_ne (fun hu => k89 hu a2 p12)
    k313 p10 p13
  have k624 : c 39 = 2 → c 41 ≠ 1 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k162 a0 hu
    let p1 := fun hu => k81 hu a0
    let p2 := fun hu => k381 hu p0 p1
    let p3 := of_not_ne (fun hu => k45 hu p2 a2)
    let p4 := of_not_ne (fun hu => k86 hu a1 p0)
    k200 p3 p4
  have k625 : c 36 = 1 → c 0 ≠ 0 → c 47 ≠ 1 → c 24 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k333 hu a0
    let p1 := of_not_ne (fun hu => k48 hu p0 a3)
    let p2 := fun hu => k151 p1 hu
    let p3 := fun hu => k125 hu a0
    let p4 := of_not_ne (fun hu => k2 a1 p3 hu)
    let p5 := fun hu => k223 p4 hu
    k95 p2 a2 p5
  have k626 : c 12 ≠ 0 → c 21 ≠ 2 → c 36 ≠ 0 → c 33 ≠ 0 → c 20 = 2 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k620 hu a0 a1 a2 a3 a4 a5 a6
    let p1 := of_not_ne (fun hu => k66 a3 p0 hu)
    let p2 := fun hu => k212 hu p1
    let p3 := of_not_ne (fun hu => k19 a5 hu p2)
    let p4 := fun hu => k280 p3 hu
    let p5 := fun hu => k622 hu p4 p0 a0 a1 a3 a4
    let p6 := fun hu => k520 hu
    let p7 := of_not_ne (fun hu => k97 p5 hu p6)
    let p8 := fun hu => k295 hu p7
    let p9 := of_not_ne (fun hu => k40 hu p8 a1)
    let p10 := fun hu => k318 p9 hu
    let p11 := fun hu => k263 hu p7
    let p12 := fun hu => k237 hu p7
    let p13 := fun hu => k122 hu p3
    let p14 := fun hu => k293 a4 hu
    let p15 := of_not_ne (fun hu => k623 hu p10 p11 p12 p4 p13 p14 a6)
    let p16 := of_not_ne (fun hu => k607 a6 p10 p11 p12 hu a4)
    let p17 := fun hu => k285 p16 hu
    let p18 := fun hu => k207 hu p9
    let p19 := fun hu => k168 hu p7
    let p20 := fun hu => k184 a4 hu
    let p21 := fun hu => k625 hu p18 p19 p20
    let p22 := of_not_ne (fun hu => k73 a2 p21 hu)
    let p23 := fun hu => k166 hu p22
    let p24 := of_not_ne (fun hu => k23 a0 hu p23)
    let p25 := fun hu => k327 p24 hu
    let p26 := of_not_ne (fun hu => k82 p17 p25 hu)
    let p27 := fun hu => k181 hu p26
    let p28 := fun hu => k227 hu p16
    let p29 := fun hu => k604 hu a6
    let p30 := of_not_ne (fun hu => k617 p15 p27 hu p28 p29)
    let p31 := fun hu => k220 hu p30
    let p32 := fun hu => k79 hu p30
    let p33 := fun hu => k136 p3 hu
    let p34 := fun hu => k624 hu p33 a6
    k547 p31 p32 p4 p13 p11 p34
  have k627 : c 21 = 0 → c 39 ≠ 1 → c 26 ≠ 2 → c 10 ≠ 0 → c 21 ≠ 2 → c 36 ≠ 0 → c 20 = 2 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k294 a0 hu
    let p1 := fun hu => k520 hu
    let p2 := of_not_ne (fun hu => k97 p0 hu p1)
    let p3 := fun hu => k237 hu p2
    let p4 := fun hu => k207 hu a0
    let p5 := fun hu => k168 hu p2
    let p6 := fun hu => k184 a6 hu
    let p7 := fun hu => k625 hu p4 p5 p6
    let p8 := of_not_ne (fun hu => k73 a5 p7 hu)
    let p9 := fun hu => k126 hu p8
    let p10 := of_not_ne (fun hu => k2 p4 hu p9)
    let p11 := of_not_ne (fun hu => k431 p10 hu a3 a4)
    let p12 := fun hu => k211 hu p11
    let p13 := of_not_ne (fun hu => k19 a7 p12 hu)
    let p14 := fun hu => k137 p13 hu
    let p15 := fun hu => k381 hu p14 a1
    let p16 := of_not_ne (fun hu => k45 hu p15 a8)
    let p17 := fun hu => k313 p16 hu
    let p18 := fun hu => k263 hu p2
    let p19 := of_not_ne (fun hu => k89 p17 p18 hu)
    let p20 := fun hu => k232 hu p19
    let p21 := fun hu => k318 a0 hu
    let p22 := of_not_ne (fun hu => k607 a8 p21 p18 p3 hu a6)
    let p23 := fun hu => k227 hu p22
    let p24 := fun hu => k604 hu a8
    let p25 := fun hu => k617 hu a2 p20 p23 p24
    let p26 := fun hu => k293 a6 hu
    let p27 := fun hu => k619 hu p25 p21 p26
    let p28 := of_not_ne (fun hu => k61 hu p3 p27)
    let p29 := fun hu => k251 hu p28
    let p30 := of_not_ne (fun hu => k51 p29 p25 hu)
    let p31 := fun hu => k259 p28 hu
    let p32 := of_not_ne (fun hu => k621 p31 hu p20 p24)
    k331 p30 p32
  have k628 : c 21 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 2 → c 33 ≠ 0 → c 20 = 2 → c 11 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k626 hu a0 a1 a3 a4 a5 a2)
    let p1 := fun hu => k302 hu p0
    let p2 := fun hu => k345 hu
    let p3 := fun hu => k189 p0 hu
    let p4 := fun hu => k576 hu
    let p5 := of_not_ne (fun hu => k92 p3 p4 hu)
    let p6 := fun hu => k336 hu p5
    let p7 := fun hu => k597 hu p6
    let p8 := of_not_ne (fun hu => k72 p2 hu p7)
    let p9 := fun hu => k268 p8 hu
    let p10 := fun hu => k512 p0 hu p4
    let p11 := fun hu => k627 hu p9 p10 p1 a0 a1 a4 a5 a2
    let p12 := of_not_ne (fun hu => k40 p11 hu a0)
    let p13 := fun hu => k99 p12 hu
    let p14 := of_not_ne (fun hu => k66 a3 p13 hu)
    let p15 := fun hu => k299 hu p14
    let p16 := of_not_ne (fun hu => k16 p1 hu p15)
    let p17 := fun hu => k274 p16 hu
    let p18 := fun hu => k188 hu p5
    let p19 := of_not_ne (fun hu => k28 hu p17 p18)
    let p20 := fun hu => k212 hu p14
    let p21 := of_not_ne (fun hu => k19 a5 hu p20)
    let p22 := fun hu => k136 p21 hu
    let p23 := fun hu => k624 hu p22 a2
    let p24 := of_not_ne (fun hu => k80 hu p9 p23)
    k248 p19 p24
  have k629 : c 49 = 0 → c 26 ≠ 2 → c 28 = 1 → c 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k236 hu a0
    let p1 := fun hu => k106 a2 hu
    let p2 := of_not_ne (fun hu => k61 p0 p1 hu)
    let p3 := fun hu => k306 a2 hu
    let p4 := of_not_ne (fun hu => k63 hu p3 a3)
    let p5 := fun hu => k116 hu p4
    let p6 := fun hu => k596 hu a0 p5 a1
    let p7 := fun hu => k57 hu a2
    k619 p2 p6 p7 a3
  have k630 : c 26 ≠ 2 → c 47 ≠ 0 → c 24 ≠ 1 → c 2 ≠ 2 → c 28 = 1 → c 32 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k106 a4 hu
    let p1 := fun hu => k629 hu a0 a4 a5
    let p2 := fun hu => k520 hu
    let p3 := of_not_ne (fun hu => k97 p1 hu p2)
    let p4 := fun hu => k263 hu p3
    let p5 := of_not_ne (fun hu => k523 hu p4 a2 a1 a3)
    let p6 := fun hu => k111 p5 hu
    let p7 := of_not_ne (fun hu => k89 p6 p4 hu)
    let p8 := fun hu => k232 hu p7
    let p9 := fun hu => k306 a4 hu
    let p10 := of_not_ne (fun hu => k63 hu p9 a5)
    let p11 := fun hu => k116 hu p10
    let p12 := fun hu => k617 hu a0 p8 p11 a6
    let p13 := fun hu => k57 hu a4
    let p14 := fun hu => k619 hu p12 p13 a5
    let p15 := of_not_ne (fun hu => k61 hu p0 p14)
    let p16 := fun hu => k259 p15 hu
    let p17 := fun hu => k154 hu p10
    let p18 := of_not_ne (fun hu => k51 p17 p12 hu)
    let p19 := fun hu => k331 p18 hu
    k621 p16 p19 p8 a6
  have k631 : c 36 ≠ 0 → c 33 ≠ 0 → c 20 = 2 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k628 hu a0 a4 a1 a2 a3)
    let p1 := fun hu => k100 p0 hu
    let p2 := of_not_ne (fun hu => k66 a1 hu p1)
    let p3 := fun hu => k298 hu p2
    let p4 := fun hu => k39 hu a2
    let p5 := fun hu => k211 hu p2
    let p6 := of_not_ne (fun hu => k19 a3 p5 hu)
    let p7 := fun hu => k123 hu p6
    let p8 := fun hu => k342 hu p2
    let p9 := fun hu => k450 hu p4 p7 p8
    let p10 := fun hu => k184 a2 hu
    let p11 := of_not_ne (fun hu => k48 hu p9 p10)
    let p12 := fun hu => k151 p11 hu
    let p13 := fun hu => k325 hu a2
    let p14 := fun hu => k42 hu p0
    let p15 := of_not_ne (fun hu => k600 p2 hu p13 p14)
    let p16 := fun hu => k293 a2 hu
    let p17 := fun hu => k604 hu a4
    let p18 := of_not_ne (fun hu => k630 hu p12 p9 p7 p15 p16 p17)
    let p19 := fun hu => k241 hu p18
    let p20 := fun hu => k306 p15 hu
    let p21 := of_not_ne (fun hu => k421 a2 p19 p20 hu)
    let p22 := fun hu => k285 p21 hu
    let p23 := fun hu => k181 p18 hu
    let p24 := of_not_ne (fun hu => k82 p22 hu p23)
    let p25 := fun hu => k349 hu
    let p26 := fun hu => k322 p18 hu
    let p27 := of_not_ne (fun hu => k93 hu p25 p26)
    let p28 := fun hu => k101 hu p27
    let p29 := of_not_ne (fun hu => k590 p24 p28 hu)
    let p30 := fun hu => k304 hu p29
    let p31 := of_not_ne (fun hu => k16 hu p3 p30)
    let p32 := fun hu => k197 hu p31
    let p33 := fun hu => k166 p29 hu
    let p34 := of_not_ne (fun hu => k73 a0 hu p33)
    let p35 := fun hu => k125 hu p34
    let p36 := fun hu => k209 hu p0
    k2 p32 p35 p36
  have k632 : c 33 ≠ 0 → c 20 = 2 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k631 hu a0 a1 a2 a3)
    let p1 := fun hu => k332 hu p0
    let p2 := fun hu => k184 a1 hu
    let p3 := of_not_ne (fun hu => k48 p1 hu p2)
    let p4 := fun hu => k39 hu a1
    let p5 := fun hu => k609 hu p3 p4 a0
    let p6 := of_not_ne (fun hu => k19 a2 hu p5)
    let p7 := of_not_ne (fun hu => k611 p0 hu a1 a0)
    let p8 := fun hu => k100 p7 hu
    let p9 := of_not_ne (fun hu => k66 a0 hu p8)
    k211 p6 p9
  have k633 : c 14 = 0 → c 39 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k345 hu
    let p1 := fun hu => k248 a0 hu
    let p2 := of_not_ne (fun hu => k80 p1 hu a1)
    let p3 := fun hu => k268 hu p2
    let p4 := fun hu => k186 a0 hu
    let p5 := fun hu => k576 hu
    let p6 := of_not_ne (fun hu => k92 p4 p5 hu)
    let p7 := fun hu => k336 hu p6
    let p8 := fun hu => k597 hu p7
    k72 p0 p3 p8
  have k634 : c 14 = 2 → c 18 ≠ 0 → c 10 ≠ 0 → c 21 ≠ 0 → c 20 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k184 a4 hu
    let p1 := fun hu => k275 hu a0
    let p2 := of_not_ne (fun hu => k16 a2 hu p1)
    let p3 := fun hu => k303 p2 hu
    let p4 := fun hu => k532 hu p0 a2 a3 p3
    let p5 := fun hu => k576 hu
    let p6 := fun hu => k188 a0 hu
    let p7 := of_not_ne (fun hu => k92 hu p5 p6)
    let p8 := fun hu => k189 hu p7
    let p9 := of_not_ne (fun hu => k23 p8 p3 hu)
    let p10 := fun hu => k166 p9 hu
    let p11 := of_not_ne (fun hu => k73 p4 hu p10)
    let p12 := fun hu => k333 hu p11
    let p13 := of_not_ne (fun hu => k361 a4 a1 hu p12)
    let p14 := fun hu => k7 hu p13
    let p15 := fun hu => k325 hu a4
    let p16 := of_not_ne (fun hu => k33 a1 hu p15)
    let p17 := fun hu => k311 p16 hu
    let p18 := fun hu => k328 p9 hu
    let p19 := fun hu => k194 hu p7
    let p20 := of_not_ne (fun hu => k534 p11 p14 p16 p17 hu p18 p19)
    let p21 := fun hu => k105 hu p20
    let p22 := fun hu => k198 hu p2
    let p23 := fun hu => k535 p13 p16 p17 p22 hu p10 p18 p19
    let p24 := fun hu => k520 hu
    let p25 := of_not_ne (fun hu => k97 p23 hu p24)
    let p26 := fun hu => k295 hu p25
    let p27 := of_not_ne (fun hu => k40 a3 p26 hu)
    let p28 := fun hu => k320 p27 hu
    k56 p21 p17 p28
  have k635 : c 9 ≠ 0 → c 9 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k15 a0 hu a1)
    k348 p0
  have k636 : c 27 ≠ 0 → c 27 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k55 a0 hu a1)
    k350 p0
  have k637 : c 42 ≠ 1 → c 42 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k88 hu a0 a1)
    k351 p0
  have k638 : c 44 ≠ 2 → c 44 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k92 a1 hu a0)
    k576 p0
  have k639 : c 45 ≠ 0 → c 45 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k93 a0 hu a1)
    k349 p0
  have k640 : c 49 ≠ 1 → c 49 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k97 a1 a0 hu)
    k520 p0
  have k641 : c 12 = 0 → c 26 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k512 a0 a1 hu)
    k576 p0
  have k642 : c 14 = 1 → c 20 = 2 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k280 hu a0
    let p1 := of_not_ne (fun hu => k19 a2 p0 hu)
    let p2 := fun hu => k137 p1 hu
    let p3 := fun hu => k249 a0 hu
    let p4 := fun hu => k381 hu p2 p3
    let p5 := of_not_ne (fun hu => k45 hu p4 a3)
    let p6 := fun hu => k313 p5 hu
    let p7 := of_not_ne (fun hu => k632 hu a1 a2 a3)
    let p8 := fun hu => k341 hu p7
    let p9 := fun hu => k123 hu p1
    let p10 := of_not_ne (fun hu => k361 a1 p8 p9 hu)
    let p11 := fun hu => k266 hu p10
    let p12 := of_not_ne (fun hu => k5 hu p11 p9)
    let p13 := fun hu => k173 p12 hu
    let p14 := fun hu => k200 p5 hu
    let p15 := of_not_ne (fun hu => k86 p14 hu p2)
    let p16 := fun hu => k171 hu p15
    let p17 := of_not_ne (fun hu => k29 p13 p16 hu)
    let p18 := fun hu => k113 p17 hu
    let p19 := of_not_ne (fun hu => k89 p6 hu p18)
    let p20 := fun hu => k263 p19 hu
    let p21 := fun hu => k152 p10 hu
    let p22 := fun hu => k217 p17 hu
    let p23 := of_not_ne (fun hu => k95 hu p21 p22)
    let p24 := fun hu => k167 p23 hu
    k640 p20 p24
  have k643 : c 20 = 2 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k642 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => k632 hu a0 a1 a2)
    let p2 := fun hu => k341 hu p1
    let p3 := fun hu => k297 hu p1
    let p4 := fun hu => k98 hu p1
    let p5 := fun hu => k634 hu p2 p3 p4 a0
    let p6 := of_not_ne (fun hu => k28 hu p0 p5)
    let p7 := of_not_ne (fun hu => k633 p6 hu)
    let p8 := fun hu => k162 p7 hu
    let p9 := fun hu => k81 hu p7
    let p10 := fun hu => k381 hu p8 p9
    let p11 := of_not_ne (fun hu => k45 hu p10 a2)
    let p12 := fun hu => k313 p11 hu
    let p13 := fun hu => k325 hu a0
    let p14 := of_not_ne (fun hu => k33 p2 hu p13)
    let p15 := fun hu => k283 hu p14
    let p16 := of_not_ne (fun hu => k624 p7 hu a2)
    let p17 := fun hu => k171 hu p16
    let p18 := fun hu => k370 hu p8 a1 p17
    let p19 := of_not_ne (fun hu => k5 hu p15 p18)
    let p20 := fun hu => k173 p19 hu
    let p21 := of_not_ne (fun hu => k29 p20 p17 hu)
    let p22 := fun hu => k113 p21 hu
    let p23 := of_not_ne (fun hu => k89 p12 hu p22)
    let p24 := fun hu => k263 p23 hu
    let p25 := of_not_ne (fun hu => k598 p1 hu p9 a0 p5 p12)
    let p26 := fun hu => k152 p25 hu
    let p27 := fun hu => k217 p21 hu
    let p28 := of_not_ne (fun hu => k95 hu p26 p27)
    let p29 := fun hu => k167 p28 hu
    k640 p24 p29
  have k644 : c 24 = 1 → c 43 ≠ 0 → c 2 ≠ 2 → c 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k266 hu a0
    let p1 := of_not_ne (fun hu => k5 hu p0 a2)
    let p2 := fun hu => k173 p1 hu
    let p3 := of_not_ne (fun hu => k29 p2 a3 hu)
    let p4 := fun hu => k113 p3 hu
    let p5 := of_not_ne (fun hu => k89 a1 hu p4)
    let p6 := fun hu => k263 p5 hu
    let p7 := fun hu => k152 a0 hu
    let p8 := fun hu => k217 p3 hu
    let p9 := of_not_ne (fun hu => k95 hu p7 p8)
    let p10 := fun hu => k167 p9 hu
    k640 p6 p10
  have k645 : c 2 = 0 → c 36 ≠ 0 → c 49 = 0 → c 24 ≠ 1 → c 12 ≠ 2 → c 41 ≠ 2 → c 20 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k265 a0 hu
    let p1 := of_not_ne (fun hu => k48 p0 a3 hu)
    let p2 := fun hu => k334 p1 hu
    let p3 := of_not_ne (fun hu => k73 a1 hu p2)
    let p4 := fun hu => k165 hu p3
    let p5 := of_not_ne (fun hu => k23 hu p4 a4)
    let p6 := fun hu => k326 p5 hu
    let p7 := fun hu => k363 hu a6 a1 a3
    let p8 := fun hu => k641 p5 hu
    let p9 := fun hu => k357 hu p6 p7 p8
    let p10 := of_not_ne (fun hu => k595 hu a6 a2 p9 p8 a1 a3)
    let p11 := fun hu => k291 hu p10
    let p12 := fun hu => k6 a0 hu
    let p13 := of_not_ne (fun hu => k462 a6 hu p11 p0 p12)
    let p14 := fun hu => k305 hu p10
    let p15 := fun hu => k65 p10 hu
    let p16 := fun hu => k629 a2 p8 hu p15
    let p17 := of_not_ne (fun hu => k56 p14 p16 hu)
    k312 p13 p17
  have k646 : c 12 = 0 → c 28 ≠ 2 → c 36 ≠ 0 → c 49 = 0 → c 24 ≠ 1 → c 12 ≠ 2 → c 41 ≠ 2 → c 20 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k326 a0 hu
    let p1 := fun hu => k363 hu a7 a2 a4
    let p2 := fun hu => k641 a0 hu
    let p3 := fun hu => k357 hu p0 p1 p2
    let p4 := of_not_ne (fun hu => k595 hu a7 a3 p3 p2 a2 a4)
    let p5 := fun hu => k305 hu p4
    let p6 := fun hu => k65 p4 hu
    let p7 := fun hu => k629 a3 p2 hu p6
    k56 p5 p7 a1
  have k647 : c 28 ≠ 2 → c 36 ≠ 0 → c 49 = 0 → c 24 ≠ 1 → c 6 ≠ 2 → c 12 ≠ 2 → c 41 ≠ 2 → c 20 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k646 hu a0 a1 a2 a3 a5 a6 a7 a8
    let p1 := of_not_ne (fun hu => k23 p0 hu a5)
    let p2 := fun hu => k165 p1 hu
    let p3 := of_not_ne (fun hu => k73 a1 p2 hu)
    let p4 := of_not_ne (fun hu => k591 p3 hu a7 a3)
    let p5 := fun hu => k227 hu p4
    let p6 := fun hu => k285 p4 hu
    let p7 := fun hu => k458 hu p6 a4
    let p8 := of_not_ne (fun hu => k595 hu a7 a2 p5 p7 a1 a3)
    let p9 := fun hu => k305 hu p8
    let p10 := fun hu => k65 p8 hu
    let p11 := fun hu => k629 a2 p7 hu p10
    k56 p9 p11 a0
  have k648 : c 49 = 0 → c 14 = 0 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k167 hu a0
    let p1 := fun hu => k262 hu a0
    let p2 := of_not_ne (fun hu => k633 a1 hu)
    let p3 := fun hu => k162 p2 hu
    let p4 := of_not_ne (fun hu => k624 p2 hu a3)
    let p5 := fun hu => k171 hu p4
    let p6 := fun hu => k370 hu p3 a2 p5
    let p7 := fun hu => k644 hu p1 p6 p5
    let p8 := fun hu => k186 a1 hu
    let p9 := of_not_ne (fun hu => k638 hu p8)
    let p10 := fun hu => k191 hu p9
    let p11 := fun hu => k273 hu a1
    let p12 := fun hu => k592 hu p0 p7 p10 p11
    let p13 := fun hu => k643 hu a2 a3
    let p14 := fun hu => k645 hu p12 a0 p7 p10 p3 p13 a3
    let p15 := of_not_ne (fun hu => k5 p14 hu p6)
    let p16 := fun hu => k283 p15 hu
    let p17 := fun hu => k196 hu p9
    let p18 := of_not_ne (fun hu => k647 hu p12 a0 p7 p17 p10 p3 p13 a3)
    let p19 := fun hu => k312 hu p18
    let p20 := of_not_ne (fun hu => k33 hu p16 p19)
    let p21 := fun hu => k59 hu p18
    let p22 := fun hu => k294 hu a0
    let p23 := fun hu => k600 hu p21 p19 p22
    let p24 := fun hu => k136 hu p4
    let p25 := of_not_ne (fun hu => k19 a2 p24 hu)
    let p26 := fun hu => k212 p25 hu
    let p27 := of_not_ne (fun hu => k66 hu p23 p26)
    k341 p20 p27
  have k649 : c 28 ≠ 1 → c 33 = 1 → c 28 ≠ 0 → c 18 ≠ 2 → c 24 ≠ 2 → c 36 ≠ 0 → c 38 ≠ 2 → c 30 ≠ 1 → c 47 ≠ 1 → c 24 ≠ 1 → c 6 ≠ 2 → c 20 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => k342 hu a1
    let p1 := fun hu => k354 hu a2 p0 a11
    let p2 := of_not_ne (fun hu => k56 a2 a0 hu)
    let p3 := fun hu => k307 p2 hu
    let p4 := of_not_ne (fun hu => k63 hu p1 p3)
    let p5 := fun hu => k154 hu p4
    let p6 := fun hu => k67 hu a1
    let p7 := fun hu => k298 hu a1
    let p8 := fun hu => k320 hu p2
    let p9 := fun hu => k352 hu p6 p7 p8
    let p10 := fun hu => k625 hu p9 a8 a4
    let p11 := of_not_ne (fun hu => k73 a5 p10 hu)
    let p12 := of_not_ne (fun hu => k591 p11 hu a11 a9)
    let p13 := fun hu => k285 p12 hu
    let p14 := fun hu => k458 hu p13 a10
    let p15 := fun hu => k116 hu p4
    let p16 := fun hu => k617 hu p14 a6 p15 a12
    let p17 := fun hu => k107 p2 hu
    let p18 := of_not_ne (fun hu => k61 hu a7 p17)
    let p19 := fun hu => k259 p18 hu
    let p20 := of_not_ne (fun hu => k621 p19 hu a6 a12)
    let p21 := fun hu => k331 hu p20
    k51 p5 p16 p21
  have k650 : c 34 = 0 → c 28 = 1 → c 47 ≠ 0 → c 38 ≠ 2 → c 30 ≠ 1 → c 24 ≠ 1 → c 2 ≠ 2 → c 6 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k227 hu a0
    let p1 := fun hu => k285 a0 hu
    let p2 := fun hu => k458 hu p1 a7
    let p3 := fun hu => k617 hu p2 a3 p0 a8
    let p4 := fun hu => k618 hu p3 a3 a4 a8
    let p5 := fun hu => k358 hu p4 p2
    let p6 := of_not_ne (fun hu => k630 p2 a2 a5 a6 a1 hu a8)
    let p7 := fun hu => k118 hu p6
    k14 p0 p5 p7
  have k651 : c 28 = 1 → c 32 ≠ 1 → c 36 ≠ 0 → c 47 ≠ 0 → c 38 ≠ 2 → c 30 ≠ 1 → c 24 ≠ 1 → c 2 ≠ 2 → c 6 ≠ 2 → c 12 ≠ 2 → c 41 ≠ 2 → c 20 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => k604 hu a12
    let p1 := fun hu => k650 hu a0 a3 a4 a5 a6 a7 a8 p0
    let p2 := fun hu => k363 hu a11 a2 a6
    let p3 := of_not_ne (fun hu => k70 p1 p2 hu)
    let p4 := fun hu => k178 p3 hu
    let p5 := of_not_ne (fun hu => k73 a2 hu p4)
    let p6 := fun hu => k165 hu p5
    let p7 := of_not_ne (fun hu => k23 hu p6 a9)
    let p8 := fun hu => k326 p7 hu
    let p9 := fun hu => k458 hu p8 a8
    let p10 := fun hu => k357 hu p8 p2 p9
    let p11 := fun hu => k229 hu p3
    let p12 := of_not_ne (fun hu => k14 p10 hu p11)
    let p13 := fun hu => k617 hu p9 a4 p10 p0
    let p14 := fun hu => k618 hu p13 a4 a5 p0
    k358 p12 p14 p9
  have k652 : c 18 ≠ 2 → c 28 ≠ 1 → c 24 ≠ 2 → c 36 ≠ 0 → c 18 ≠ 1 → c 38 ≠ 2 → c 30 ≠ 1 → c 47 ≠ 1 → c 24 ≠ 1 → c 2 ≠ 2 → c 6 ≠ 2 → c 20 ≠ 2 → c 11 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let p0 := of_not_ne (fun hu => k33 hu a4 a0)
    let p1 := of_not_ne (fun hu => k374 p0 hu a9 a12)
    let p2 := fun hu => k310 p0 hu
    k649 a1 p1 p2 a0 a2 a3 a5 a6 a7 a8 a10 a11 a13
  have k653 : c 26 ≠ 2 → c 8 ≠ 2 → c 32 ≠ 0 → c 34 ≠ 1 → c 36 ≠ 0 → c 38 ≠ 2 → c 12 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k364 hu a3 a4 a6 a0
    let p1 := of_not_ne (fun hu => k14 p0 hu a1)
    let p2 := fun hu => k617 hu a0 a5 p0 a7
    k360 p1 p2 a2 a0
  have k654 : c 14 = 0 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k633 a0 hu)
    let p1 := of_not_ne (fun hu => k624 p0 hu a2)
    let p2 := fun hu => k171 hu p1
    let p3 := fun hu => k162 p0 hu
    let p4 := fun hu => k81 hu p0
    let p5 := fun hu => k381 hu p3 p4
    let p6 := of_not_ne (fun hu => k45 hu p5 a2)
    let p7 := fun hu => k313 p6 hu
    let p8 := fun hu => k648 hu a0 a1 a2
    let p9 := of_not_ne (fun hu => k640 hu p8)
    let p10 := fun hu => k263 hu p9
    let p11 := of_not_ne (fun hu => k89 p7 p10 hu)
    let p12 := fun hu => k113 hu p11
    let p13 := of_not_ne (fun hu => k29 hu p2 p12)
    let p14 := fun hu => k215 p13 hu
    let p15 := fun hu => k370 hu p3 a1 p2
    let p16 := fun hu => k644 hu p7 p15 p2
    let p17 := fun hu => k186 a0 hu
    let p18 := of_not_ne (fun hu => k638 hu p17)
    let p19 := fun hu => k191 hu p18
    let p20 := fun hu => k273 hu a0
    let p21 := fun hu => k592 hu p14 p16 p19 p20
    let p22 := fun hu => k643 hu a1 a2
    let p23 := fun hu => k363 hu p22 p21 p16
    let p24 := fun hu => k168 hu p9
    let p25 := of_not_ne (fun hu => k95 p14 p24 hu)
    let p26 := fun hu => k153 hu p25
    let p27 := of_not_ne (fun hu => k48 hu p16 p26)
    let p28 := fun hu => k182 hu p27
    let p29 := of_not_ne (fun hu => k37 p28 hu p22)
    let p30 := fun hu => k292 p29 hu
    let p31 := fun hu => k232 hu p11
    let p32 := fun hu => k237 hu p9
    let p33 := fun hu => k196 hu p18
    let p34 := fun hu => k651 hu p30 p21 p14 p31 p32 p16 p15 p33 p19 p3 p22 a2
    let p35 := fun hu => k173 hu p13
    let p36 := fun hu => k398 hu p35 p22 p16
    let p37 := fun hu => k604 hu a2
    let p38 := of_not_ne (fun hu => k652 hu p34 p26 p21 p36 p31 p32 p24 p16 p15 p33 p22 a1 p37)
    let p39 := fun hu => k312 p38 hu
    let p40 := of_not_ne (fun hu => k56 hu p34 p39)
    let p41 := fun hu => k305 p40 hu
    let p42 := fun hu => k359 hu p23 p22 p41
    let p43 := of_not_ne (fun hu => k653 hu p42 p41 p23 p21 p31 p19 p37)
    let p44 := fun hu => k641 hu p43
    let p45 := of_not_ne (fun hu => k23 p44 hu p19)
    let p46 := fun hu => k165 p45 hu
    let p47 := of_not_ne (fun hu => k458 p43 hu p33)
    let p48 := fun hu => k285 hu p47
    let p49 := fun hu => k591 hu p48 p22 p16
    k73 p21 p46 p49
  have k655 : c 2 ≠ 2 → c 43 ≠ 1 → c 47 ≠ 0 → c 24 ≠ 1 → c 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k5 hu a4 a0)
    let p1 := fun hu => k173 p0 hu
    k523 p1 a1 a3 a2 a0
  have k656 : c 2 = 2 → c 18 ≠ 0 → c 24 ≠ 1 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k7 hu a0
    let p1 := fun hu => k398 hu p0 a3 a2
    let p2 := fun hu => k284 a0 hu
    k33 a1 p1 p2
  have k657 : c 26 = 2 → c 8 ≠ 2 → c 34 ≠ 0 → c 40 ≠ 2 → c 0 ≠ 1 → c 32 ≠ 1 → c 18 = 0 → c 33 ≠ 1 → c 6 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k54 hu a0
    let p1 := fun hu => k559 hu a2 a4 a7 a6 p0 a3 a8 a9 a10
    let p2 := fun hu => k341 a6 hu
    let p3 := of_not_ne (fun hu => k66 p2 a7 hu)
    let p4 := fun hu => k100 hu p3
    let p5 := of_not_ne (fun hu => k40 p1 hu p4)
    let p6 := fun hu => k310 a6 hu
    let p7 := of_not_ne (fun hu => k553 p5 hu a5 p6)
    let p8 := fun hu => k278 p7 hu
    let p9 := fun hu => k52 hu p7
    let p10 := fun hu => k378 hu p8 a5 p9
    let p11 := of_not_ne (fun hu => k14 p10 hu a1)
    let p12 := fun hu => k301 hu a0
    let p13 := of_not_ne (fun hu => k635 hu p12)
    let p14 := fun hu => k147 p13 hu
    let p15 := of_not_ne (fun hu => k60 p14 hu p8)
    k139 p11 p15
  have k658 : c 10 ≠ 0 → c 32 ≠ 1 → c 18 = 0 → c 33 ≠ 1 → c 6 ≠ 0 → c 12 ≠ 0 → c 10 ≠ 2 → c 39 ≠ 2 → c 14 ≠ 1 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k16 a0 hu a6)
    let p1 := fun hu => k198 hu p0
    let p2 := fun hu => k303 p0 hu
    let p3 := of_not_ne (fun hu => k23 a5 p2 hu)
    let p4 := fun hu => k166 p3 hu
    let p5 := fun hu => k328 p3 hu
    let p6 := fun hu => k554 hu p1 a3 p4 a2 p5 a4
    let p7 := fun hu => k323 a2 hu
    let p8 := of_not_ne (fun hu => k37 p7 hu a9)
    let p9 := fun hu => k142 p8 hu
    let p10 := of_not_ne (fun hu => k70 p6 p9 hu)
    let p11 := fun hu => k229 hu p10
    let p12 := fun hu => k657 hu p11 p6 p5 p1 a1 a2 a3 a4 a7 a8
    let p13 := fun hu => k392 hu p12 a4
    let p14 := of_not_ne (fun hu => k82 hu p13 p5)
    let p15 := fun hu => k179 hu p14
    let p16 := fun hu => k559 hu p6 p1 a3 a2 p15 p5 a4 a7 a8
    let p17 := fun hu => k341 a2 hu
    let p18 := of_not_ne (fun hu => k66 p17 a3 hu)
    let p19 := fun hu => k100 hu p18
    let p20 := of_not_ne (fun hu => k40 p16 hu p19)
    let p21 := fun hu => k310 a2 hu
    let p22 := of_not_ne (fun hu => k553 p20 hu a1 p21)
    let p23 := fun hu => k379 hu p6 p13 p12
    let p24 := of_not_ne (fun hu => k14 hu p23 p11)
    let p25 := fun hu => k116 p24 hu
    let p26 := of_not_ne (fun hu => k63 p25 a1 hu)
    k156 p22 p26
  have k659 : c 29 = 0 → c 26 ≠ 2 → c 8 ≠ 0 → c 43 ≠ 1 → c 25 ≠ 2 → c 2 ≠ 1 → c 39 ≠ 2 → c 14 ≠ 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k203 hu a0
    let p1 := of_not_ne (fun hu => k636 p0 hu)
    let p2 := fun hu => k214 p1 hu
    let p3 := of_not_ne (fun hu => k547 p2 hu a7 a5 a3 a6)
    let p4 := fun hu => k276 hu a0
    let p5 := of_not_ne (fun hu => k51 p4 hu a4)
    let p6 := of_not_ne (fun hu => k617 p5 a1 hu a2 a8)
    k79 p3 p6
  have k660 : c 36 ≠ 0 → c 10 = 0 → c 21 ≠ 2 → c 20 ≠ 0 → c 28 ≠ 0 → c 18 ≠ 1 → c 24 ≠ 2 → c 24 ≠ 1 → c 2 ≠ 1 → c 6 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 1 → c 20 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let p0 := fun hu => k197 hu a1
    let p1 := of_not_ne (fun hu => k37 a3 hu a12)
    let p2 := fun hu => k292 p1 hu
    let p3 := fun hu => k587 hu a12 p2 a5 a3 a0 a2 a1
    let p4 := fun hu => k553 hu p3 p2 a4
    let p5 := of_not_ne (fun hu => k40 hu p4 a2)
    let p6 := fun hu => k294 p5 hu
    let p7 := of_not_ne (fun hu => k640 hu p6)
    let p8 := fun hu => k168 hu p7
    let p9 := fun hu => k625 hu p0 p8 a6
    let p10 := of_not_ne (fun hu => k73 a0 p9 hu)
    let p11 := of_not_ne (fun hu => k591 p10 hu a12 a7)
    let p12 := fun hu => k285 p11 hu
    let p13 := fun hu => k166 hu p10
    let p14 := fun hu => k590 hu a9 p13
    let p15 := of_not_ne (fun hu => k82 p12 p14 hu)
    let p16 := fun hu => k181 hu p15
    let p17 := fun hu => k227 hu p11
    let p18 := fun hu => k263 hu p7
    let p19 := fun hu => k604 hu a13
    let p20 := fun hu => k659 hu p16 p17 p18 p3 a8 a10 a11 p19
    let p21 := of_not_ne (fun hu => k616 p20 hu p16 p17)
    let p22 := fun hu => k277 hu p21
    let p23 := fun hu => k237 hu p7
    let p24 := fun hu => k358 hu p20 p16
    let p25 := of_not_ne (fun hu => k14 p17 p24 hu)
    let p26 := fun hu => k118 p25 hu
    k623 p22 a4 p18 p23 a11 a8 p26 a13
  have k661 : c 2 = 2 → c 24 ≠ 1 → c 33 ≠ 1 → c 2 ≠ 1 → c 6 ≠ 0 → c 12 ≠ 0 → c 10 ≠ 2 → c 39 ≠ 2 → c 14 ≠ 1 → c 20 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k267 a0 hu
    let p1 := of_not_ne (fun hu => k48 hu a1 p0)
    let p2 := fun hu => k332 p1 hu
    let p3 := of_not_ne (fun hu => k656 a0 hu a1 a9)
    let p4 := fun hu => k310 p3 hu
    let p5 := fun hu => k7 hu a0
    let p6 := fun hu => k398 hu p5 a9 a1
    let p7 := fun hu => k354 hu p4 p6 a9
    let p8 := of_not_ne (fun hu => k658 hu p7 p3 a2 a4 a5 a6 a7 a8 a9)
    let p9 := fun hu => k182 hu p1
    let p10 := of_not_ne (fun hu => k660 p2 p8 hu p9 p4 p6 p0 a1 a3 a4 a7 a8 a9 a10)
    let p11 := fun hu => k341 p3 hu
    let p12 := of_not_ne (fun hu => k66 p11 a2 hu)
    k100 p10 p12
  have k662 : c 33 = 0 → c 0 ≠ 0 → c 2 ≠ 2 → c 10 ≠ 2 → c 39 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k521 hu a2 a0 a4 a5
    let p1 := of_not_ne (fun hu => k2 a1 hu p0)
    let p2 := fun hu => k297 hu a0
    let p3 := of_not_ne (fun hu => k16 p2 hu a3)
    k198 p1 p3
  have k663 : c 24 ≠ 1 → c 14 ≠ 1 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k654 hu a2 a3
    let p1 := of_not_ne (fun hu => k28 p0 a1 hu)
    let p2 := fun hu => k281 hu p1
    let p3 := of_not_ne (fun hu => k19 a2 hu p2)
    let p4 := fun hu => k211 p3 hu
    let p5 := fun hu => k122 hu p3
    let p6 := fun hu => k188 p1 hu
    let p7 := of_not_ne (fun hu => k638 p6 hu)
    let p8 := fun hu => k194 hu p7
    let p9 := fun hu => k189 hu p7
    let p10 := fun hu => k275 hu p1
    let p11 := fun hu => k250 p1 hu
    let p12 := fun hu => k643 hu a2 a3
    let p13 := fun hu => k661 hu a0 p4 p5 p8 p9 p10 p11 a1 p12 a3
    let p14 := fun hu => k525 hu p13 a2 p11 a1
    let p15 := of_not_ne (fun hu => k655 p13 p14 hu a0 p5)
    let p16 := fun hu => k167 p15 hu
    let p17 := of_not_ne (fun hu => k640 hu p16)
    let p18 := fun hu => k295 hu p17
    let p19 := fun hu => k221 hu p15
    let p20 := fun hu => k662 hu p19 p13 p10 p11 a1
    let p21 := of_not_ne (fun hu => k66 p20 p4 hu)
    let p22 := fun hu => k100 hu p21
    let p23 := of_not_ne (fun hu => k40 hu p18 p22)
    let p24 := fun hu => k318 p23 hu
    let p25 := fun hu => k237 hu p17
    let p26 := fun hu => k368 hu p13 p4 a2 p22
    let p27 := of_not_ne (fun hu => k56 p24 p26 hu)
    let p28 := fun hu => k307 p27 hu
    let p29 := of_not_ne (fun hu => k623 hu p24 p14 p25 a1 p5 p28 a3)
    let p30 := fun hu => k343 hu p21
    let p31 := of_not_ne (fun hu => k5 hu p5 p13)
    let p32 := fun hu => k265 p31 hu
    let p33 := of_not_ne (fun hu => k462 p12 p30 hu p32 p5)
    let p34 := fun hu => k291 p33 hu
    let p35 := of_not_ne (fun hu => k63 p34 hu p28)
    k155 p29 p35
  have k664 : c 47 = 0 → c 2 ≠ 2 → c 14 ≠ 1 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k167 a0 hu
    let p1 := of_not_ne (fun hu => k640 hu p0)
    let p2 := fun hu => k295 hu p1
    let p3 := fun hu => k221 hu a0
    let p4 := fun hu => k654 hu a3 a4
    let p5 := of_not_ne (fun hu => k28 p4 a2 hu)
    let p6 := fun hu => k275 hu p5
    let p7 := fun hu => k250 p5 hu
    let p8 := fun hu => k662 hu p3 a1 p6 p7 a2
    let p9 := fun hu => k281 hu p5
    let p10 := of_not_ne (fun hu => k19 a3 hu p9)
    let p11 := fun hu => k211 p10 hu
    let p12 := of_not_ne (fun hu => k66 p8 p11 hu)
    let p13 := fun hu => k100 hu p12
    let p14 := of_not_ne (fun hu => k40 hu p2 p13)
    let p15 := fun hu => k318 p14 hu
    let p16 := fun hu => k263 hu p1
    let p17 := fun hu => k237 hu p1
    let p18 := of_not_ne (fun hu => k663 hu a2 a3 a4)
    let p19 := fun hu => k266 hu p18
    let p20 := fun hu => k643 hu a3 a4
    let p21 := fun hu => k151 hu a0
    let p22 := fun hu => k423 hu p20 p19 p21
    let p23 := fun hu => k422 hu p19 p8 p9
    let p24 := of_not_ne (fun hu => k33 p22 hu p23)
    let p25 := fun hu => k311 p24 hu
    let p26 := of_not_ne (fun hu => k56 p15 p25 hu)
    let p27 := fun hu => k307 p26 hu
    let p28 := of_not_ne (fun hu => k623 hu p15 p16 p17 a2 p19 p27 a4)
    let p29 := fun hu => k183 hu p18
    let p30 := of_not_ne (fun hu => k37 hu p29 p20)
    let p31 := fun hu => k291 p30 hu
    let p32 := of_not_ne (fun hu => k63 p31 hu p27)
    k155 p28 p32
  have k665 : c 0 ≠ 0 → c 28 ≠ 1 → c 21 ≠ 2 → c 0 ≠ 2 → c 43 ≠ 1 → c 32 ≠ 0 → c 47 ≠ 1 → c 2 ≠ 1 → c 14 ≠ 1 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k2 a0 hu a3)
    let p1 := fun hu => k208 p0 hu
    let p2 := of_not_ne (fun hu => k40 hu p1 a2)
    let p3 := fun hu => k318 p2 hu
    let p4 := fun hu => k573 hu a6 a2 a0
    let p5 := of_not_ne (fun hu => k640 hu p4)
    let p6 := fun hu => k237 hu p5
    let p7 := of_not_ne (fun hu => k56 p3 a1 hu)
    let p8 := fun hu => k307 p7 hu
    let p9 := of_not_ne (fun hu => k623 hu p3 a4 p6 a8 a7 p8 a9)
    let p10 := of_not_ne (fun hu => k63 a5 hu p8)
    k155 p9 p10
  have k666 : c 33 ≠ 0 → c 2 ≠ 2 → c 14 ≠ 1 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k654 hu a3 a4
    let p1 := of_not_ne (fun hu => k28 p0 a2 hu)
    let p2 := fun hu => k188 p1 hu
    let p3 := of_not_ne (fun hu => k638 p2 hu)
    let p4 := fun hu => k189 hu p3
    let p5 := fun hu => k643 hu a3 a4
    let p6 := of_not_ne (fun hu => k663 hu a2 a3 a4)
    let p7 := fun hu => k266 hu p6
    let p8 := fun hu => k49 hu p6
    let p9 := fun hu => k423 hu p5 p7 p8
    let p10 := fun hu => k281 hu p1
    let p11 := fun hu => k422 hu p7 a0 p10
    let p12 := of_not_ne (fun hu => k33 p9 hu p11)
    let p13 := fun hu => k311 p12 hu
    let p14 := of_not_ne (fun hu => k19 a3 hu p10)
    let p15 := fun hu => k211 p14 hu
    let p16 := of_not_ne (fun hu => k66 a0 p15 hu)
    let p17 := fun hu => k100 hu p16
    let p18 := fun hu => k664 hu a1 a2 a3 a4
    let p19 := fun hu => k152 p6 hu
    let p20 := of_not_ne (fun hu => k95 p18 p19 hu)
    let p21 := fun hu => k223 hu p20
    let p22 := fun hu => k250 p1 hu
    let p23 := fun hu => k525 hu a1 a3 p22 a2
    let p24 := of_not_ne (fun hu => k462 p5 p11 hu p8 p7)
    let p25 := fun hu => k291 p24 hu
    let p26 := of_not_ne (fun hu => k665 hu p13 p17 p21 p23 p25 p19 p7 a2 a4)
    let p27 := fun hu => k124 p26 hu
    let p28 := fun hu => k3 p26 hu
    let p29 := fun hu => k384 hu a0 p27 p28 p17
    let p30 := of_not_ne (fun hu => k23 p4 p29 hu)
    let p31 := fun hu => k333 p6 hu
    let p32 := of_not_ne (fun hu => k73 p27 p31 hu)
    k166 p30 p32
  have k667 : c 2 ≠ 2 → c 14 ≠ 1 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k654 hu a2 a3
    let p1 := of_not_ne (fun hu => k28 p0 a1 hu)
    let p2 := fun hu => k188 p1 hu
    let p3 := of_not_ne (fun hu => k638 p2 hu)
    let p4 := fun hu => k189 hu p3
    let p5 := of_not_ne (fun hu => k666 hu a0 a1 a2 a3)
    let p6 := fun hu => k297 hu p5
    let p7 := fun hu => k275 hu p1
    let p8 := of_not_ne (fun hu => k16 p6 hu p7)
    let p9 := fun hu => k303 p8 hu
    let p10 := of_not_ne (fun hu => k23 p4 p9 hu)
    let p11 := fun hu => k250 p1 hu
    let p12 := of_not_ne (fun hu => k662 p5 hu a0 p7 p11 a1)
    let p13 := fun hu => k124 p12 hu
    let p14 := of_not_ne (fun hu => k663 hu a1 a2 a3)
    let p15 := fun hu => k333 p14 hu
    let p16 := of_not_ne (fun hu => k73 p13 p15 hu)
    k166 p10 p16
  have k668 : c 0 = 0 → c 36 ≠ 1 → c 12 ≠ 0 → c 10 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k197 a0 hu
    let p1 := of_not_ne (fun hu => k16 p0 hu a3)
    let p2 := fun hu => k303 p1 hu
    let p3 := fun hu => k124 a0 hu
    let p4 := of_not_ne (fun hu => k73 p3 a1 hu)
    let p5 := fun hu => k166 hu p4
    k23 a2 p2 p5
  have k669 : c 0 ≠ 2 → c 0 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 32 ≠ 0 → c 47 ≠ 1 → c 24 ≠ 0 → c 33 ≠ 1 → c 2 ≠ 1 → c 10 ≠ 2 → c 14 ≠ 1 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := of_not_ne (fun hu => k2 a1 hu a0)
    let p1 := fun hu => k198 p0 hu
    let p2 := of_not_ne (fun hu => k16 hu p1 a9)
    let p3 := fun hu => k297 p2 hu
    let p4 := of_not_ne (fun hu => k66 p3 a7 hu)
    let p5 := fun hu => k100 hu p4
    let p6 := fun hu => k570 hu a3 a6 p5 a1
    k665 a1 a2 p5 a0 p6 a4 a5 a8 a10 a11
  have k670 : c 0 ≠ 0 → c 28 ≠ 1 → c 23 ≠ 2 → c 2 = 2 → c 32 ≠ 0 → c 47 ≠ 1 → c 24 ≠ 0 → c 33 ≠ 1 → c 2 ≠ 1 → c 10 ≠ 2 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => k669 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a2)
    let p1 := fun hu => k209 p0 hu
    let p2 := fun hu => k573 hu a5 p1 a0
    let p3 := of_not_ne (fun hu => k640 hu p2)
    let p4 := fun hu => k295 hu p3
    let p5 := of_not_ne (fun hu => k40 hu p4 p1)
    let p6 := fun hu => k318 p5 hu
    let p7 := fun hu => k570 hu a3 a6 p1 a0
    let p8 := fun hu => k237 hu p3
    let p9 := of_not_ne (fun hu => k56 p6 a1 hu)
    let p10 := fun hu => k307 p9 hu
    let p11 := of_not_ne (fun hu => k623 hu p6 p7 p8 a10 a8 p10 a2)
    let p12 := of_not_ne (fun hu => k63 a4 hu p10)
    k155 p11 p12
  have k671 : c 14 ≠ 1 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k663 hu a0 a1 a2)
    let p1 := fun hu => k333 p0 hu
    let p2 := fun hu => k654 hu a1 a2
    let p3 := of_not_ne (fun hu => k28 p2 a0 hu)
    let p4 := fun hu => k188 p3 hu
    let p5 := of_not_ne (fun hu => k638 p4 hu)
    let p6 := fun hu => k189 hu p5
    let p7 := fun hu => k275 hu p3
    let p8 := fun hu => k668 hu p1 p6 p7
    let p9 := fun hu => k643 hu a1 a2
    let p10 := of_not_ne (fun hu => k667 hu a0 a1 a2)
    let p11 := fun hu => k8 hu p10
    let p12 := fun hu => k49 hu p0
    let p13 := fun hu => k423 hu p9 p11 p12
    let p14 := fun hu => k284 p10 hu
    let p15 := of_not_ne (fun hu => k33 p13 hu p14)
    let p16 := fun hu => k311 p15 hu
    let p17 := of_not_ne (fun hu => k462 p9 p14 hu p12 p11)
    let p18 := fun hu => k291 p17 hu
    let p19 := fun hu => k152 p0 hu
    let p20 := fun hu => k123 p10 hu
    let p21 := of_not_ne (fun hu => k19 a1 hu p20)
    let p22 := fun hu => k211 p21 hu
    k670 p8 p16 a2 p10 p18 p19 p12 p22 p11 p7 a0
  have k672 : c 15 = 2 → c 21 ≠ 1 → c 0 ≠ 0 → c 43 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k113 a0 hu
    let p1 := of_not_ne (fun hu => k89 a3 hu p0)
    let p2 := fun hu => k263 p1 hu
    let p3 := of_not_ne (fun hu => k640 p2 hu)
    let p4 := fun hu => k167 hu p3
    let p5 := fun hu => k217 a0 hu
    let p6 := of_not_ne (fun hu => k95 p4 hu p5)
    let p7 := fun hu => k222 hu p6
    let p8 := fun hu => k294 hu p3
    let p9 := of_not_ne (fun hu => k40 p8 a1 hu)
    let p10 := fun hu => k209 hu p9
    k2 a2 p7 p10
  have k673 : c 47 = 1 → c 21 ≠ 1 → c 0 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k168 a0 hu
    let p1 := of_not_ne (fun hu => k640 p0 hu)
    let p2 := fun hu => k294 hu p1
    let p3 := fun hu => k222 hu a0
    let p4 := of_not_ne (fun hu => k2 a2 p3 hu)
    let p5 := fun hu => k209 p4 hu
    k40 p2 a1 p5
  have k674 : c 21 ≠ 2 → c 10 = 0 → c 0 ≠ 0 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k671 hu a3 a4)
    let p1 := fun hu => k280 hu p0
    let p2 := of_not_ne (fun hu => k19 a3 p1 hu)
    let p3 := fun hu => k137 p2 hu
    let p4 := fun hu => k249 p0 hu
    let p5 := fun hu => k381 hu p3 p4
    let p6 := of_not_ne (fun hu => k45 hu p5 a4)
    let p7 := fun hu => k313 p6 hu
    let p8 := fun hu => k123 hu p2
    let p9 := fun hu => k200 p6 hu
    let p10 := of_not_ne (fun hu => k86 p9 hu p3)
    let p11 := fun hu => k171 hu p10
    let p12 := fun hu => k644 hu p7 p8 p11
    let p13 := fun hu => k297 a1 hu
    let p14 := fun hu => k212 p2 hu
    let p15 := of_not_ne (fun hu => k66 p13 hu p14)
    let p16 := fun hu => k99 hu p15
    let p17 := fun hu => k672 hu p16 a2 p7
    let p18 := of_not_ne (fun hu => k29 hu p11 p17)
    let p19 := fun hu => k215 p18 hu
    let p20 := fun hu => k673 hu p16 a2
    let p21 := of_not_ne (fun hu => k95 p19 p20 hu)
    let p22 := fun hu => k153 hu p21
    let p23 := of_not_ne (fun hu => k48 hu p12 p22)
    let p24 := fun hu => k332 p23 hu
    let p25 := fun hu => k625 hu a2 p20 p22
    let p26 := of_not_ne (fun hu => k73 p24 p25 hu)
    let p27 := fun hu => k643 hu a3 a4
    let p28 := of_not_ne (fun hu => k591 p26 hu p27 p12)
    let p29 := of_not_ne (fun hu => k40 hu p16 a0)
    let p30 := fun hu => k294 p29 hu
    let p31 := of_not_ne (fun hu => k640 hu p30)
    let p32 := fun hu => k263 hu p31
    let p33 := of_not_ne (fun hu => k89 p7 p32 hu)
    let p34 := fun hu => k232 hu p33
    let p35 := fun hu => k237 hu p31
    let p36 := fun hu => k285 p28 hu
    let p37 := fun hu => k302 a1 hu
    let p38 := fun hu => k166 hu p26
    let p39 := of_not_ne (fun hu => k23 p37 hu p38)
    let p40 := fun hu => k327 p39 hu
    let p41 := of_not_ne (fun hu => k82 p36 p40 hu)
    let p42 := fun hu => k235 hu p41
    let p43 := fun hu => k604 hu a4
    let p44 := fun hu => k650 p28 hu p19 p34 p35 p12 p8 p42 p43
    let p45 := fun hu => k342 hu p15
    let p46 := of_not_ne (fun hu => k652 hu p44 p22 p24 p45 p34 p35 p20 p12 p8 p42 p27 a3 p43)
    let p47 := fun hu => k318 p29 hu
    let p48 := of_not_ne (fun hu => k56 p47 p44 hu)
    k312 p46 p48
  have k675 : c 10 = 0 → c 0 ≠ 0 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k671 hu a2 a3)
    let p1 := fun hu => k280 hu p0
    let p2 := of_not_ne (fun hu => k19 a2 p1 hu)
    let p3 := fun hu => k137 p2 hu
    let p4 := fun hu => k249 p0 hu
    let p5 := fun hu => k381 hu p3 p4
    let p6 := of_not_ne (fun hu => k45 hu p5 a3)
    let p7 := fun hu => k313 p6 hu
    let p8 := fun hu => k123 hu p2
    let p9 := fun hu => k200 p6 hu
    let p10 := of_not_ne (fun hu => k86 p9 hu p3)
    let p11 := fun hu => k171 hu p10
    let p12 := fun hu => k644 hu p7 p8 p11
    let p13 := of_not_ne (fun hu => k674 hu a0 a1 a2 a3)
    let p14 := fun hu => k43 hu p13
    let p15 := fun hu => k672 hu p14 a1 p7
    let p16 := of_not_ne (fun hu => k29 hu p11 p15)
    let p17 := fun hu => k215 p16 hu
    let p18 := fun hu => k673 hu p14 a1
    let p19 := of_not_ne (fun hu => k95 p17 p18 hu)
    let p20 := fun hu => k153 hu p19
    let p21 := of_not_ne (fun hu => k48 hu p12 p20)
    let p22 := fun hu => k332 p21 hu
    let p23 := fun hu => k209 hu p13
    let p24 := of_not_ne (fun hu => k2 a1 hu p23)
    let p25 := fun hu => k125 p24 hu
    let p26 := of_not_ne (fun hu => k73 p22 p25 hu)
    let p27 := fun hu => k643 hu a2 a3
    let p28 := of_not_ne (fun hu => k591 p26 hu p27 p12)
    let p29 := fun hu => k285 p28 hu
    let p30 := fun hu => k302 a0 hu
    let p31 := fun hu => k166 hu p26
    let p32 := of_not_ne (fun hu => k23 p30 hu p31)
    let p33 := fun hu => k327 p32 hu
    let p34 := of_not_ne (fun hu => k82 p29 p33 hu)
    let p35 := fun hu => k181 hu p34
    let p36 := fun hu => k363 hu p27 p22 p12
    let p37 := fun hu => k320 p13 hu
    let p38 := fun hu => k235 hu p34
    let p39 := fun hu => k647 p37 p22 hu p12 p38 p31 p3 p27 a3
    let p40 := of_not_ne (fun hu => k640 hu p39)
    let p41 := fun hu => k263 hu p40
    let p42 := of_not_ne (fun hu => k89 p7 p41 hu)
    let p43 := fun hu => k232 hu p42
    let p44 := fun hu => k237 hu p40
    let p45 := fun hu => k604 hu a3
    let p46 := fun hu => k650 p28 hu p17 p43 p44 p12 p8 p38 p45
    let p47 := of_not_ne (fun hu => k56 hu p46 p37)
    let p48 := fun hu => k305 p47 hu
    let p49 := fun hu => k359 hu p36 p27 p48
    k653 p35 p49 p48 p36 p22 p43 p31 p45
  have k676 : c 26 = 2 → c 40 ≠ 0 → c 12 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k641 hu a0
    let p1 := of_not_ne (fun hu => k23 p0 hu a2)
    let p2 := fun hu => k181 a0 hu
    let p3 := of_not_ne (fun hu => k82 a1 hu p2)
    k327 p1 p3
  have k677 : c 8 = 2 → c 28 ≠ 2 → c 26 ≠ 2 → c 34 ≠ 1 → c 47 ≠ 0 → c 24 ≠ 1 → c 2 ≠ 2 → c 20 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k118 a0 hu
    let p1 := fun hu => k630 a2 a4 a5 a6 hu p0 a8
    let p2 := of_not_ne (fun hu => k56 hu p1 a1)
    let p3 := of_not_ne (fun hu => k359 a0 a3 a7 hu)
    k305 p2 p3
  have k678 : c 28 ≠ 2 → c 0 ≠ 0 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k671 hu a2 a3)
    let p1 := fun hu => k280 hu p0
    let p2 := of_not_ne (fun hu => k19 a2 p1 hu)
    let p3 := fun hu => k137 p2 hu
    let p4 := fun hu => k249 p0 hu
    let p5 := fun hu => k381 hu p3 p4
    let p6 := of_not_ne (fun hu => k45 hu p5 a3)
    let p7 := fun hu => k200 p6 hu
    let p8 := of_not_ne (fun hu => k86 p7 hu p3)
    let p9 := fun hu => k171 hu p8
    let p10 := fun hu => k675 hu a1 a2 a3
    let p11 := fun hu => k274 hu p0
    let p12 := of_not_ne (fun hu => k16 p10 p11 hu)
    let p13 := fun hu => k199 hu p12
    let p14 := of_not_ne (fun hu => k2 a1 hu p13)
    let p15 := fun hu => k208 p14 hu
    let p16 := fun hu => k313 p6 hu
    let p17 := fun hu => k672 hu p15 a1 p16
    let p18 := of_not_ne (fun hu => k29 hu p9 p17)
    let p19 := fun hu => k215 p18 hu
    let p20 := fun hu => k123 hu p2
    let p21 := fun hu => k644 hu p16 p20 p9
    let p22 := fun hu => k304 p12 hu
    let p23 := fun hu => k592 hu p19 p21 p22 p10
    let p24 := fun hu => k125 p14 hu
    let p25 := of_not_ne (fun hu => k73 p23 p24 hu)
    let p26 := fun hu => k643 hu a2 a3
    let p27 := of_not_ne (fun hu => k591 p25 hu p26 p21)
    let p28 := fun hu => k227 hu p27
    let p29 := fun hu => k285 p27 hu
    let p30 := fun hu => k676 hu p29 p22
    let p31 := fun hu => k363 hu p26 p23 p21
    let p32 := fun hu => k604 hu a3
    let p33 := fun hu => k677 hu a0 p30 p31 p19 p21 p20 p26 p32
    let p34 := of_not_ne (fun hu => k14 p28 hu p33)
    let p35 := of_not_ne (fun hu => k358 p34 hu p30)
    let p36 := fun hu => k240 p34 hu
    let p37 := of_not_ne (fun hu => k53 hu p36 p30)
    let p38 := fun hu => k321 p37 hu
    let p39 := of_not_ne (fun hu => k639 p38 hu)
    let p40 := fun hu => k102 hu p39
    let p41 := fun hu => k647 a0 p23 hu p21 p40 p22 p3 p26 a3
    let p42 := of_not_ne (fun hu => k640 hu p41)
    let p43 := fun hu => k263 hu p42
    let p44 := of_not_ne (fun hu => k89 p16 p43 hu)
    let p45 := fun hu => k232 hu p44
    let p46 := fun hu => k617 hu p30 p45 p28 p32
    let p47 := fun hu => k237 hu p42
    k618 p35 p46 p45 p47 p32
  have k679 : c 0 ≠ 0 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k671 hu a1 a2)
    let p1 := fun hu => k280 hu p0
    let p2 := of_not_ne (fun hu => k19 a1 p1 hu)
    let p3 := fun hu => k137 p2 hu
    let p4 := fun hu => k249 p0 hu
    let p5 := fun hu => k381 hu p3 p4
    let p6 := of_not_ne (fun hu => k45 hu p5 a2)
    let p7 := fun hu => k200 p6 hu
    let p8 := of_not_ne (fun hu => k86 p7 hu p3)
    let p9 := fun hu => k171 hu p8
    let p10 := fun hu => k675 hu a0 a1 a2
    let p11 := fun hu => k274 hu p0
    let p12 := of_not_ne (fun hu => k678 hu a0 a1 a2)
    let p13 := fun hu => k320 hu p12
    let p14 := of_not_ne (fun hu => k441 p10 hu p11 a0 p13)
    let p15 := fun hu => k59 hu p12
    let p16 := fun hu => k312 hu p12
    let p17 := of_not_ne (fun hu => k600 p14 p15 p16 hu)
    let p18 := fun hu => k41 p17 hu
    let p19 := fun hu => k313 p6 hu
    let p20 := fun hu => k672 hu p18 a0 p19
    let p21 := of_not_ne (fun hu => k29 hu p9 p20)
    let p22 := fun hu => k215 p21 hu
    let p23 := fun hu => k58 hu p12
    let p24 := fun hu => k342 hu p14
    let p25 := fun hu => k643 hu a1 a2
    let p26 := fun hu => k354 hu p23 p24 p25
    let p27 := fun hu => k307 p12 hu
    let p28 := of_not_ne (fun hu => k63 hu p26 p27)
    let p29 := fun hu => k291 hu p28
    let p30 := fun hu => k123 hu p2
    let p31 := fun hu => k450 hu p29 p30 p24
    let p32 := of_not_ne (fun hu => k16 p10 p11 hu)
    let p33 := fun hu => k304 p32 hu
    let p34 := fun hu => k592 hu p22 p31 p33 p10
    let p35 := of_not_ne (fun hu => k371 p14 p10 hu p13)
    let p36 := fun hu => k125 p35 hu
    let p37 := of_not_ne (fun hu => k73 p34 p36 hu)
    let p38 := of_not_ne (fun hu => k591 p37 hu p25 p31)
    let p39 := fun hu => k294 p17 hu
    let p40 := of_not_ne (fun hu => k640 hu p39)
    let p41 := fun hu => k237 hu p40
    let p42 := fun hu => k107 p12 hu
    let p43 := of_not_ne (fun hu => k61 hu p41 p42)
    let p44 := fun hu => k259 p43 hu
    let p45 := fun hu => k263 hu p40
    let p46 := of_not_ne (fun hu => k89 p19 p45 hu)
    let p47 := fun hu => k232 hu p46
    let p48 := fun hu => k604 hu a2
    let p49 := of_not_ne (fun hu => k621 p44 hu p47 p48)
    let p50 := fun hu => k214 hu p49
    let p51 := of_not_ne (fun hu => k636 hu p50)
    let p52 := fun hu => k203 p51 hu
    let p53 := fun hu => k154 hu p28
    let p54 := fun hu => k331 hu p49
    let p55 := of_not_ne (fun hu => k51 p53 hu p54)
    let p56 := fun hu => k277 p55 hu
    let p57 := fun hu => k116 hu p28
    let p58 := of_not_ne (fun hu => k616 p52 p56 hu p57)
    let p59 := of_not_ne (fun hu => k676 p58 hu p33)
    k285 p38 p59
  have k680 : c 21 ≠ 2 → c 26 ≠ 2 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k679 hu a2 a3)
    let p1 := fun hu => k207 p0 hu
    let p2 := of_not_ne (fun hu => k40 p1 hu a0)
    let p3 := fun hu => k319 p2 hu
    let p4 := fun hu => k124 p0 hu
    let p5 := fun hu => k295 p2 hu
    let p6 := of_not_ne (fun hu => k640 p5 hu)
    let p7 := fun hu => k262 hu p6
    let p8 := of_not_ne (fun hu => k671 hu a2 a3)
    let p9 := fun hu => k280 hu p8
    let p10 := of_not_ne (fun hu => k19 a2 p9 hu)
    let p11 := fun hu => k123 hu p10
    let p12 := fun hu => k137 p10 hu
    let p13 := fun hu => k249 p8 hu
    let p14 := fun hu => k381 hu p12 p13
    let p15 := of_not_ne (fun hu => k45 hu p14 a3)
    let p16 := fun hu => k200 p15 hu
    let p17 := of_not_ne (fun hu => k86 p16 hu p12)
    let p18 := fun hu => k171 hu p17
    let p19 := fun hu => k644 hu p7 p11 p18
    let p20 := fun hu => k197 p0 hu
    let p21 := fun hu => k274 hu p8
    let p22 := of_not_ne (fun hu => k16 p20 p21 hu)
    let p23 := fun hu => k304 p22 hu
    let p24 := fun hu => k643 hu a2 a3
    let p25 := fun hu => k645 hu p4 p6 p19 p23 p12 p24 a3
    let p26 := of_not_ne (fun hu => k5 p25 hu p11)
    let p27 := fun hu => k283 p26 hu
    let p28 := fun hu => k594 hu p27 p0 p21
    let p29 := of_not_ne (fun hu => k56 hu p3 p28)
    let p30 := fun hu => k363 hu p24 p4 p19
    let p31 := fun hu => k364 hu p30 p4 p23 a1
    let p32 := of_not_ne (fun hu => k595 hu p24 p6 p31 a1 p4 p19)
    k305 p29 p32
  have k681 : c 26 ≠ 2 → c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k643 hu a1 a2
    let p1 := of_not_ne (fun hu => k679 hu a1 a2)
    let p2 := fun hu => k124 p1 hu
    let p3 := of_not_ne (fun hu => k671 hu a1 a2)
    let p4 := fun hu => k280 hu p3
    let p5 := of_not_ne (fun hu => k19 a1 p4 hu)
    let p6 := fun hu => k137 p5 hu
    let p7 := fun hu => k249 p3 hu
    let p8 := fun hu => k381 hu p6 p7
    let p9 := of_not_ne (fun hu => k45 hu p8 a2)
    let p10 := fun hu => k313 p9 hu
    let p11 := fun hu => k123 hu p5
    let p12 := fun hu => k200 p9 hu
    let p13 := of_not_ne (fun hu => k86 p12 hu p6)
    let p14 := fun hu => k171 hu p13
    let p15 := fun hu => k644 hu p10 p11 p14
    let p16 := fun hu => k363 hu p0 p2 p15
    let p17 := fun hu => k197 p1 hu
    let p18 := fun hu => k274 hu p3
    let p19 := of_not_ne (fun hu => k16 p17 p18 hu)
    let p20 := fun hu => k304 p19 hu
    let p21 := fun hu => k364 hu p16 p2 p20 a0
    let p22 := of_not_ne (fun hu => k680 hu a0 a1 a2)
    let p23 := fun hu => k320 p22 hu
    let p24 := fun hu => k221 p1 hu
    let p25 := fun hu => k604 hu a2
    let p26 := fun hu => k677 hu p23 a0 p16 p24 p15 p11 p0 p25
    let p27 := of_not_ne (fun hu => k14 p21 hu p26)
    let p28 := of_not_ne (fun hu => k358 p27 hu a0)
    let p29 := fun hu => k240 p27 hu
    let p30 := of_not_ne (fun hu => k53 hu p29 a0)
    let p31 := fun hu => k321 p30 hu
    let p32 := of_not_ne (fun hu => k639 p31 hu)
    let p33 := fun hu => k102 hu p32
    let p34 := fun hu => k647 p23 p2 hu p15 p33 p20 p6 p0 a2
    let p35 := of_not_ne (fun hu => k640 hu p34)
    let p36 := fun hu => k263 hu p35
    let p37 := of_not_ne (fun hu => k89 p10 p36 hu)
    let p38 := fun hu => k232 hu p37
    let p39 := fun hu => k617 hu a0 p38 p21 p25
    let p40 := fun hu => k237 hu p35
    k618 p28 p39 p38 p40 p25
  have k682 : c 11 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k679 hu a0 a1)
    let p1 := fun hu => k124 p0 hu
    let p2 := of_not_ne (fun hu => k681 hu a0 a1)
    let p3 := fun hu => k641 hu p2
    let p4 := fun hu => k197 p0 hu
    let p5 := of_not_ne (fun hu => k671 hu a0 a1)
    let p6 := fun hu => k274 hu p5
    let p7 := of_not_ne (fun hu => k16 p4 p6 hu)
    let p8 := fun hu => k304 p7 hu
    let p9 := of_not_ne (fun hu => k23 p3 hu p8)
    let p10 := fun hu => k165 p9 hu
    let p11 := of_not_ne (fun hu => k73 p1 p10 hu)
    let p12 := of_not_ne (fun hu => k676 p2 hu p8)
    let p13 := fun hu => k285 hu p12
    let p14 := fun hu => k643 hu a0 a1
    let p15 := of_not_ne (fun hu => k591 p11 p13 p14 hu)
    let p16 := fun hu => k280 hu p5
    let p17 := of_not_ne (fun hu => k19 a0 p16 hu)
    let p18 := fun hu => k137 p17 hu
    let p19 := fun hu => k249 p5 hu
    let p20 := fun hu => k381 hu p18 p19
    let p21 := of_not_ne (fun hu => k45 hu p20 a1)
    let p22 := fun hu => k313 p21 hu
    let p23 := fun hu => k123 hu p17
    let p24 := fun hu => k200 p21 hu
    let p25 := of_not_ne (fun hu => k86 p24 hu p18)
    let p26 := fun hu => k171 hu p25
    k644 p15 p22 p23 p26
  have k683 : c 28 ≠ 0 → c 28 ≠ 1 → c 20 = 2 → c 24 ≠ 2 → c 34 ≠ 0 → c 12 = 1 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k56 a0 a1 hu)
    let p1 := fun hu => k320 hu p0
    let p2 := of_not_ne (fun hu => k682 hu a6)
    let p3 := fun hu => k210 p2 hu
    let p4 := fun hu => k603 a5 a3 p1 p3 hu
    let p5 := of_not_ne (fun hu => k640 hu p4)
    let p6 := fun hu => k263 hu p5
    let p7 := fun hu => k237 hu p5
    k607 a6 a0 p6 p7 a4 a2
  have k684 : c 20 = 2 → c 34 ≠ 0 → c 12 = 1 → c 8 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k682 hu a5)
    let p1 := fun hu => k210 p0 hu
    let p2 := of_not_ne (fun hu => k421 a0 a3 hu a1)
    let p3 := fun hu => k306 hu p2
    let p4 := fun hu => k325 hu a0
    let p5 := fun hu => k184 a0 hu
    let p6 := of_not_ne (fun hu => k683 hu p3 a0 p5 a1 a2 a5)
    let p7 := fun hu => k318 hu p6
    let p8 := fun hu => k600 hu p3 p4 p7
    let p9 := of_not_ne (fun hu => k66 p1 p8 hu)
    let p10 := fun hu => k100 hu p9
    let p11 := of_not_ne (fun hu => k384 a2 p1 a4 hu p10)
    let p12 := of_not_ne (fun hu => k40 p7 hu p10)
    k208 p11 p12
  have k685 : c 26 = 2 → c 12 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k604 hu a3
    let p1 := fun hu => k641 hu a0
    let p2 := of_not_ne (fun hu => k23 p1 hu a1)
    let p3 := fun hu => k165 p2 hu
    let p4 := of_not_ne (fun hu => k73 a2 p3 hu)
    let p5 := of_not_ne (fun hu => k676 a0 hu a1)
    let p6 := fun hu => k285 hu p5
    let p7 := fun hu => k241 hu a0
    let p8 := fun hu => k684 hu p6 p2 p7 a2 a3
    let p9 := of_not_ne (fun hu => k591 p4 p6 p8 hu)
    let p10 := fun hu => k152 p9 hu
    let p11 := of_not_ne (fun hu => k682 hu a3)
    let p12 := fun hu => k210 p11 hu
    let p13 := fun hu => k266 hu p9
    let p14 := fun hu => k49 hu p9
    let p15 := fun hu => k423 hu p8 p13 p14
    let p16 := fun hu => k21 p11 hu
    let p17 := fun hu => k422 hu p13 p12 p16
    let p18 := of_not_ne (fun hu => k33 p15 hu p17)
    let p19 := fun hu => k342 p18 hu
    let p20 := of_not_ne (fun hu => k66 p12 p19 hu)
    let p21 := fun hu => k100 hu p20
    let p22 := fun hu => k303 hu p2
    let p23 := fun hu => k352 hu p12 p22 p21
    let p24 := fun hu => k573 hu p10 p21 p23
    let p25 := of_not_ne (fun hu => k640 hu p24)
    let p26 := fun hu => k237 hu p25
    let p27 := of_not_ne (fun hu => k384 p2 p12 a2 hu p21)
    let p28 := fun hu => k208 p27 hu
    let p29 := of_not_ne (fun hu => k40 hu p28 p21)
    let p30 := fun hu => k318 p29 hu
    let p31 := fun hu => k311 p18 hu
    let p32 := of_not_ne (fun hu => k56 p30 p31 hu)
    let p33 := fun hu => k107 p32 hu
    let p34 := of_not_ne (fun hu => k61 hu p26 p33)
    let p35 := fun hu => k259 p34 hu
    let p36 := fun hu => k251 hu p34
    let p37 := fun hu => k178 hu p4
    let p38 := of_not_ne (fun hu => k70 p6 hu p37)
    let p39 := fun hu => k228 hu p38
    let p40 := of_not_ne (fun hu => k14 hu p39 p7)
    let p41 := fun hu => k116 p40 hu
    let p42 := fun hu => k307 p32 hu
    let p43 := of_not_ne (fun hu => k63 p41 hu p42)
    let p44 := fun hu => k155 hu p43
    let p45 := of_not_ne (fun hu => k51 p36 p44 hu)
    let p46 := fun hu => k331 p45 hu
    let p47 := fun hu => k583 hu p35 p46
    let p48 := of_not_ne (fun hu => k9 p0 hu p47)
    let p49 := fun hu => k246 p48 hu
    let p50 := of_not_ne (fun hu => k45 hu p49 a3)
    let p51 := fun hu => k121 hu p11
    let p52 := of_not_ne (fun hu => k5 p51 p13 hu)
    let p53 := fun hu => k570 hu p52 p14 p21 p23
    let p54 := of_not_ne (fun hu => k621 p35 p46 hu p0)
    let p55 := fun hu => k232 p54 hu
    let p56 := of_not_ne (fun hu => k89 hu p53 p55)
    k313 p50 p56
  have k686 : c 12 ≠ 0 → c 20 ≠ 2 → c 24 = 1 → c 12 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k604 hu a5
    let p1 := fun hu => k152 a2 hu
    let p2 := of_not_ne (fun hu => k682 hu a5)
    let p3 := fun hu => k210 p2 hu
    let p4 := fun hu => k266 hu a2
    let p5 := fun hu => k49 hu a2
    let p6 := fun hu => k423 hu a1 p4 p5
    let p7 := fun hu => k21 p2 hu
    let p8 := fun hu => k422 hu p4 p3 p7
    let p9 := of_not_ne (fun hu => k33 p6 hu p8)
    let p10 := fun hu => k342 p9 hu
    let p11 := of_not_ne (fun hu => k66 p3 p10 hu)
    let p12 := fun hu => k100 hu p11
    let p13 := of_not_ne (fun hu => k23 a0 hu a3)
    let p14 := fun hu => k303 hu p13
    let p15 := fun hu => k352 hu p3 p14 p12
    let p16 := fun hu => k573 hu p1 p12 p15
    let p17 := of_not_ne (fun hu => k640 hu p16)
    let p18 := fun hu => k237 hu p17
    let p19 := of_not_ne (fun hu => k384 p13 p3 a4 hu p12)
    let p20 := fun hu => k208 p19 hu
    let p21 := of_not_ne (fun hu => k40 hu p20 p12)
    let p22 := fun hu => k318 p21 hu
    let p23 := fun hu => k311 p9 hu
    let p24 := of_not_ne (fun hu => k56 p22 p23 hu)
    let p25 := fun hu => k107 p24 hu
    let p26 := of_not_ne (fun hu => k61 hu p18 p25)
    let p27 := fun hu => k259 p26 hu
    let p28 := fun hu => k251 hu p26
    let p29 := fun hu => k183 hu a2
    let p30 := of_not_ne (fun hu => k37 hu p29 a1)
    let p31 := fun hu => k291 p30 hu
    let p32 := fun hu => k307 p24 hu
    let p33 := of_not_ne (fun hu => k63 p31 hu p32)
    let p34 := fun hu => k155 hu p33
    let p35 := of_not_ne (fun hu => k51 p28 p34 hu)
    let p36 := fun hu => k331 p35 hu
    let p37 := fun hu => k583 hu p27 p36
    let p38 := of_not_ne (fun hu => k9 p0 hu p37)
    let p39 := fun hu => k246 p38 hu
    let p40 := of_not_ne (fun hu => k45 hu p39 a5)
    let p41 := fun hu => k121 hu p2
    let p42 := of_not_ne (fun hu => k5 p41 p4 hu)
    let p43 := fun hu => k570 hu p42 p5 p12 p15
    let p44 := of_not_ne (fun hu => k621 p27 p36 hu p0)
    let p45 := fun hu => k232 p44 hu
    let p46 := of_not_ne (fun hu => k89 hu p43 p45)
    k313 p40 p46
  have k687 : c 20 ≠ 2 → c 24 = 1 → c 12 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k686 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k302 hu p0
    let p2 := fun hu => k266 hu a1
    let p3 := fun hu => k49 hu a1
    let p4 := fun hu => k423 hu a0 p2 p3
    let p5 := of_not_ne (fun hu => k682 hu a4)
    let p6 := fun hu => k210 p5 hu
    let p7 := fun hu => k21 p5 hu
    let p8 := fun hu => k422 hu p2 p6 p7
    let p9 := of_not_ne (fun hu => k33 p4 hu p8)
    let p10 := fun hu => k342 p9 hu
    let p11 := fun hu => k279 p5 hu
    let p12 := fun hu => k189 p0 hu
    let p13 := of_not_ne (fun hu => k638 hu p12)
    let p14 := fun hu => k188 hu p13
    let p15 := of_not_ne (fun hu => k28 p11 hu p14)
    let p16 := fun hu => k274 hu p15
    let p17 := of_not_ne (fun hu => k66 p6 p10 hu)
    let p18 := fun hu => k100 hu p17
    let p19 := fun hu => k352 hu p6 p16 p18
    k441 p1 p10 p16 p19 p18
  have k688 : c 37 ≠ 2 → c 38 ≠ 0 → c 43 ≠ 1 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k604 hu a3
    let p1 := fun hu => k583 hu a1 a0
    let p2 := of_not_ne (fun hu => k9 p0 hu p1)
    let p3 := fun hu => k246 p2 hu
    let p4 := of_not_ne (fun hu => k45 hu p3 a3)
    let p5 := of_not_ne (fun hu => k621 a1 a0 hu p0)
    let p6 := fun hu => k232 p5 hu
    let p7 := of_not_ne (fun hu => k89 hu a2 p6)
    k313 p4 p7
  have k689 : c 30 = 0 → c 8 ≠ 0 → c 43 ≠ 1 → c 26 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k251 hu a0
    let p1 := fun hu => k259 a0 hu
    let p2 := of_not_ne (fun hu => k688 hu p1 a2 a4)
    let p3 := fun hu => k220 p2 hu
    let p4 := fun hu => k604 hu a4
    let p5 := fun hu => k617 hu a3 p3 a1 p4
    let p6 := fun hu => k331 hu p2
    k51 p0 p5 p6
  have k690 : c 21 ≠ 2 → c 28 ≠ 0 → c 10 ≠ 1 → c 20 = 2 → c 2 = 2 → c 47 ≠ 1 → c 24 ≠ 0 → c 26 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k681 a7 hu a8)
    let p1 := fun hu => k210 p0 hu
    let p2 := fun hu => k352 hu p1 a2 a0
    let p3 := fun hu => k570 hu a4 a6 a0 p2
    let p4 := fun hu => k573 hu a5 a0 p2
    let p5 := of_not_ne (fun hu => k640 hu p4)
    let p6 := fun hu => k237 hu p5
    let p7 := of_not_ne (fun hu => k607 a8 a1 p3 p6 hu a3)
    let p8 := fun hu => k227 hu p7
    let p9 := fun hu => k689 hu p8 p3 a7 a8
    let p10 := of_not_ne (fun hu => k61 p9 p6 hu)
    let p11 := fun hu => k261 p10 hu
    let p12 := fun hu => k604 hu a8
    let p13 := fun hu => k617 hu a7 p11 p8 p12
    let p14 := fun hu => k293 a3 hu
    k619 p10 p13 a1 p14
  have k691 : c 12 = 0 → c 20 = 2 → c 18 ≠ 2 → c 2 = 2 → c 47 ≠ 1 → c 24 ≠ 0 → c 26 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k681 a6 hu a7)
    let p1 := fun hu => k210 p0 hu
    let p2 := fun hu => k302 hu a0
    let p3 := fun hu => k279 p0 hu
    let p4 := fun hu => k189 a0 hu
    let p5 := of_not_ne (fun hu => k638 hu p4)
    let p6 := fun hu => k188 hu p5
    let p7 := of_not_ne (fun hu => k28 p3 hu p6)
    let p8 := fun hu => k274 hu p7
    let p9 := of_not_ne (fun hu => k16 p2 p8 hu)
    let p10 := fun hu => k299 p9 hu
    let p11 := of_not_ne (fun hu => k66 p1 hu p10)
    let p12 := fun hu => k342 hu p11
    let p13 := of_not_ne (fun hu => k33 hu p12 a2)
    let p14 := fun hu => k310 p13 hu
    let p15 := of_not_ne (fun hu => k690 hu p14 p8 a1 a3 a4 a5 a6 a7)
    let p16 := fun hu => k42 hu p15
    let p17 := of_not_ne (fun hu => k600 p11 hu a2 p16)
    let p18 := fun hu => k306 p17 hu
    let p19 := fun hu => k293 a1 hu
    let p20 := of_not_ne (fun hu => k63 hu p18 p19)
    let p21 := fun hu => k116 hu p20
    let p22 := fun hu => k629 hu a6 p17 p19
    let p23 := of_not_ne (fun hu => k640 hu p22)
    let p24 := fun hu => k263 hu p23
    let p25 := fun hu => k689 hu p21 p24 a6 a7
    let p26 := fun hu => k106 p17 hu
    let p27 := of_not_ne (fun hu => k61 p25 p26 hu)
    let p28 := fun hu => k261 p27 hu
    let p29 := fun hu => k604 hu a7
    let p30 := fun hu => k617 hu a6 p28 p21 p29
    k619 p27 p30 p14 p19
  have k692 : c 28 = 1 → c 32 ≠ 2 → c 26 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k306 a0 hu
    let p1 := of_not_ne (fun hu => k63 hu p0 a1)
    let p2 := fun hu => k116 hu p1
    let p3 := fun hu => k629 hu a2 a0 a1
    let p4 := of_not_ne (fun hu => k640 hu p3)
    let p5 := fun hu => k263 hu p4
    let p6 := fun hu => k689 hu p2 p5 a2 a3
    let p7 := fun hu => k106 a0 hu
    let p8 := of_not_ne (fun hu => k61 p6 p7 hu)
    let p9 := fun hu => k261 p8 hu
    let p10 := fun hu => k604 hu a3
    let p11 := fun hu => k617 hu a2 p9 p2 p10
    let p12 := fun hu => k57 hu a0
    k619 p8 p11 p12 a1
  have k693 : c 21 ≠ 0 → c 28 ≠ 1 → c 12 = 1 → c 18 ≠ 2 → c 36 ≠ 0 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k600 hu a1 a3 a0
    let p1 := of_not_ne (fun hu => k66 a5 p0 hu)
    let p2 := fun hu => k100 hu p1
    let p3 := of_not_ne (fun hu => k384 a2 a5 a4 hu p2)
    let p4 := of_not_ne (fun hu => k40 a0 hu p2)
    k208 p3 p4
  have k694 : c 24 = 1 → c 12 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k687 hu a0 a1 a2 a3)
    let p1 := fun hu => k293 p0 hu
    let p2 := fun hu => k685 hu a1 a2 a3
    let p3 := fun hu => k692 hu p1 p2 a3
    let p4 := fun hu => k325 hu p0
    let p5 := of_not_ne (fun hu => k682 hu a3)
    let p6 := fun hu => k121 hu p5
    let p7 := fun hu => k266 hu a0
    let p8 := of_not_ne (fun hu => k5 p6 p7 hu)
    let p9 := fun hu => k152 a0 hu
    let p10 := fun hu => k49 hu a0
    let p11 := fun hu => k691 hu p0 p4 p8 p9 p10 p2 a3
    let p12 := of_not_ne (fun hu => k23 p11 hu a1)
    let p13 := fun hu => k210 p5 hu
    let p14 := of_not_ne (fun hu => k693 hu p3 p12 p4 a2 p13)
    let p15 := fun hu => k42 p14 hu
    let p16 := fun hu => k318 p14 hu
    let p17 := fun hu => k303 hu p12
    k690 p15 p16 p17 p0 p8 p9 p10 p2 a3
  have k695 : c 49 = 1 → c 30 ≠ 2 → c 28 ≠ 0 → c 12 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k237 hu a0
    let p1 := of_not_ne (fun hu => k61 hu p0 a1)
    let p2 := fun hu => k263 hu a0
    let p3 := fun hu => k685 hu a3 a4 a5
    let p4 := of_not_ne (fun hu => k689 p1 hu p2 p3 a5)
    let p5 := of_not_ne (fun hu => k364 p4 hu a4 a3 p3)
    let p6 := fun hu => k259 p1 hu
    let p7 := of_not_ne (fun hu => k688 hu p6 p2 a5)
    let p8 := fun hu => k220 p7 hu
    let p9 := fun hu => k604 hu a5
    let p10 := fun hu => k227 p4 hu
    let p11 := fun hu => k605 p1 p8 p9 p10 hu
    let p12 := fun hu => k694 hu a3 a4 a5
    k363 p5 p11 a4 p12
  have k696 : c 28 ≠ 1 → c 28 ≠ 0 → c 12 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k682 hu a4)
    let p1 := fun hu => k210 p0 hu
    let p2 := of_not_ne (fun hu => k56 a1 a0 hu)
    let p3 := fun hu => k312 hu p2
    let p4 := fun hu => k107 p2 hu
    let p5 := fun hu => k695 hu p4 a1 a2 a3 a4
    let p6 := of_not_ne (fun hu => k640 p5 hu)
    let p7 := fun hu => k294 hu p6
    let p8 := fun hu => k600 hu a0 p3 p7
    let p9 := of_not_ne (fun hu => k66 p1 p8 hu)
    let p10 := fun hu => k121 hu p0
    let p11 := fun hu => k693 p7 a0 hu p3 a3 p1
    let p12 := of_not_ne (fun hu => k23 hu p11 a2)
    let p13 := fun hu => k262 hu p6
    k599 p9 p10 p12 p13
  have k697 : c 28 ≠ 0 → c 12 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k696 hu a0 a1 a2 a3)
    let p1 := fun hu => k685 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => k692 p0 hu p1 a3)
    let p3 := fun hu => k65 hu p2
    let p4 := fun hu => k293 hu p2
    let p5 := fun hu => k694 hu a1 a2 a3
    let p6 := fun hu => k363 hu p4 a2 p5
    let p7 := fun hu => k364 hu p6 a2 a1 p1
    let p8 := fun hu => k595 p3 p4 hu p7 p1 a2 p5
    let p9 := of_not_ne (fun hu => k640 hu p8)
    let p10 := of_not_ne (fun hu => k695 p9 hu a0 a1 a2 a3)
    let p11 := fun hu => k118 hu p2
    let p12 := fun hu => k604 hu a3
    let p13 := of_not_ne (fun hu => k653 p1 p11 p3 p6 a2 hu a1 p12)
    k261 p10 p13
  have k698 : c 20 ≠ 2 → c 30 ≠ 2 → c 32 ≠ 0 → c 28 ≠ 1 → c 24 ≠ 1 → c 26 ≠ 2 → c 12 ≠ 2 → c 36 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k363 hu a0 a7 a4
    let p1 := fun hu => k364 hu p0 a7 a6 a5
    k365 a2 p1 a0 a7 a3 a5 a4 a1
  have k699 : c 30 ≠ 2 → c 21 ≠ 0 → c 32 ≠ 0 → c 30 ≠ 0 → c 28 ≠ 1 → c 24 ≠ 1 → c 26 ≠ 2 → c 12 ≠ 2 → c 36 ≠ 0 → c 11 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k210 a9 hu
    let p1 := of_not_ne (fun hu => k698 hu a0 a2 a4 a5 a6 a7 a8)
    let p2 := fun hu => k325 hu p1
    let p3 := fun hu => k600 hu a4 p2 a1
    let p4 := of_not_ne (fun hu => k66 p0 p3 hu)
    let p5 := fun hu => k121 hu a9
    let p6 := fun hu => k693 a1 a4 hu p2 a8 p0
    let p7 := of_not_ne (fun hu => k23 hu p6 a7)
    let p8 := of_not_ne (fun hu => k61 a3 hu a0)
    let p9 := fun hu => k237 p8 hu
    let p10 := of_not_ne (fun hu => k640 p9 hu)
    let p11 := fun hu => k262 hu p10
    k599 p4 p5 p7 p11
  have k700 : c 20 = 2 → c 21 ≠ 0 → c 18 ≠ 0 → c 28 ≠ 1 → c 12 ≠ 2 → c 36 ≠ 0 → c 11 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k325 hu a0
    let p1 := fun hu => k210 a6 hu
    let p2 := fun hu => k693 a1 a3 hu p0 a5 p1
    let p3 := of_not_ne (fun hu => k23 hu p2 a4)
    let p4 := fun hu => k302 hu p3
    let p5 := fun hu => k600 hu a3 p0 a1
    let p6 := of_not_ne (fun hu => k66 p1 p5 hu)
    let p7 := fun hu => k299 hu p6
    let p8 := of_not_ne (fun hu => k16 p4 hu p7)
    let p9 := fun hu => k279 a6 hu
    let p10 := fun hu => k634 hu a2 p4 a1 a0
    let p11 := of_not_ne (fun hu => k28 p9 hu p10)
    k274 p8 p11
  have k701 : c 12 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k685 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => k697 hu a0 a1 a2)
    let p2 := fun hu => k305 p1 hu
    let p3 := fun hu => k318 hu p1
    let p4 := fun hu => k310 hu p1
    let p5 := fun hu => k57 p1 hu
    let p6 := of_not_ne (fun hu => k682 hu a2)
    let p7 := fun hu => k700 hu p3 p4 p5 a0 a1 p6
    let p8 := fun hu => k694 hu a0 a1 a2
    let p9 := fun hu => k362 hu p2 p7 a1 p8
    let p10 := fun hu => k363 hu p7 a1 p8
    let p11 := fun hu => k105 p1 hu
    let p12 := of_not_ne (fun hu => k699 hu p3 p2 p11 p5 p8 p0 a0 a1 p6)
    let p13 := fun hu => k261 p12 hu
    let p14 := fun hu => k604 hu a2
    k653 p0 p9 p2 p10 a1 p13 a0 p14
  have k702 : c 28 = 0 → c 18 ≠ 1 → c 0 ≠ 1 → c 10 ≠ 2 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k310 hu a0
    let p1 := of_not_ne (fun hu => k33 p0 a1 hu)
    let p2 := fun hu => k343 p1 hu
    let p3 := of_not_ne (fun hu => k66 a4 hu p2)
    let p4 := fun hu => k298 hu p3
    let p5 := of_not_ne (fun hu => k16 hu p4 a3)
    let p6 := fun hu => k197 hu p5
    let p7 := fun hu => k318 hu a0
    let p8 := fun hu => k99 hu p3
    let p9 := of_not_ne (fun hu => k40 p7 p8 hu)
    let p10 := fun hu => k209 hu p9
    k2 p6 a2 p10
  have k703 : c 18 = 2 → c 21 ≠ 0 → c 28 ≠ 0 → c 0 ≠ 1 → c 10 ≠ 2 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k343 a0 hu
    let p1 := of_not_ne (fun hu => k66 a5 hu p0)
    let p2 := fun hu => k298 hu p1
    let p3 := of_not_ne (fun hu => k16 hu p2 a4)
    let p4 := fun hu => k197 hu p3
    let p5 := fun hu => k99 hu p1
    let p6 := of_not_ne (fun hu => k40 a1 p5 hu)
    let p7 := fun hu => k209 hu p6
    k2 p4 a3 p7
  have k704 : c 33 = 1 → c 21 ≠ 0 → c 0 ≠ 1 → c 10 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k298 hu a0
    let p1 := of_not_ne (fun hu => k16 hu p0 a3)
    let p2 := fun hu => k197 hu p1
    let p3 := fun hu => k99 hu a0
    let p4 := of_not_ne (fun hu => k40 a1 p3 hu)
    let p5 := fun hu => k209 hu p4
    k2 p2 a2 p5
  have k705 : c 21 ≠ 0 → c 18 ≠ 1 → c 20 ≠ 2 → c 6 ≠ 0 → c 0 ≠ 1 → c 10 ≠ 2 → c 12 ≠ 0 → c 36 ≠ 0 → c 11 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k279 a8 hu
    let p1 := fun hu => k210 a8 hu
    let p2 := fun hu => k704 hu a0 a4 a5
    let p3 := of_not_ne (fun hu => k66 p1 p2 hu)
    let p4 := fun hu => k100 hu p3
    let p5 := of_not_ne (fun hu => k40 a0 hu p4)
    let p6 := fun hu => k702 hu a1 a4 a5 p1
    let p7 := fun hu => k354 hu p6 a1 a2
    let p8 := of_not_ne (fun hu => k553 p5 hu p7 p6)
    let p9 := fun hu => k703 hu a0 p6 a4 a5 p1
    let p10 := of_not_ne (fun hu => k33 hu a1 p9)
    let p11 := fun hu => k323 p10 hu
    let p12 := fun hu => k587 p8 a2 p7 a1 p11 a7 p4 hu
    let p13 := of_not_ne (fun hu => k16 p12 hu a5)
    let p14 := fun hu => k274 p13 hu
    let p15 := of_not_ne (fun hu => k28 p0 p14 hu)
    let p16 := of_not_ne (fun hu => k658 p12 p7 p10 p2 a3 a6 a5 hu p14 a2)
    k250 p15 p16
  have k706 : c 21 = 0 → c 36 = 1 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k41 a0 hu
    let p1 := fun hu => k207 hu a0
    let p2 := fun hu => k673 hu p0 p1
    let p3 := fun hu => k125 hu a1
    let p4 := of_not_ne (fun hu => k2 p1 p3 hu)
    let p5 := fun hu => k223 p4 hu
    let p6 := of_not_ne (fun hu => k95 hu p2 p5)
    let p7 := fun hu => k215 hu p6
    let p8 := of_not_ne (fun hu => k679 p1 hu a2)
    let p9 := fun hu => k121 hu p8
    let p10 := of_not_ne (fun hu => k625 a1 p1 p2 hu)
    let p11 := fun hu => k267 hu p10
    let p12 := of_not_ne (fun hu => k5 p9 hu p11)
    let p13 := fun hu => k174 p12 hu
    let p14 := of_not_ne (fun hu => k29 p7 p13 hu)
    let p15 := of_not_ne (fun hu => k672 p14 p0 p1 hu)
    let p16 := fun hu => k230 hu p15
    let p17 := fun hu => k135 p8 hu
    let p18 := fun hu => k172 p14 hu
    let p19 := of_not_ne (fun hu => k86 p17 hu p18)
    let p20 := fun hu => k201 hu p19
    let p21 := fun hu => k113 p14 hu
    let p22 := fun hu => k388 hu p16 p20 p21
    let p23 := fun hu => k294 a0 hu
    let p24 := of_not_ne (fun hu => k640 hu p23)
    let p25 := fun hu => k263 hu p24
    k688 p22 p16 p25 a2
  have k707 : c 36 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k701 hu a0 a1)
    let p1 := fun hu => k191 p0 hu
    let p2 := of_not_ne (fun hu => k638 p1 hu)
    let p3 := fun hu => k194 hu p2
    let p4 := fun hu => k166 p0 hu
    let p5 := of_not_ne (fun hu => k73 a0 hu p4)
    let p6 := of_not_ne (fun hu => k682 hu a1)
    let p7 := fun hu => k121 hu p6
    let p8 := fun hu => k706 hu p5 a1
    let p9 := fun hu => k210 p6 hu
    let p10 := fun hu => k125 hu p5
    let p11 := fun hu => k304 hu p0
    let p12 := fun hu => k704 hu p8 p10 p11
    let p13 := of_not_ne (fun hu => k66 p9 p12 hu)
    let p14 := fun hu => k100 hu p13
    let p15 := of_not_ne (fun hu => k40 p8 hu p14)
    let p16 := fun hu => k319 p15 hu
    let p17 := fun hu => k295 p15 hu
    let p18 := of_not_ne (fun hu => k640 p17 hu)
    let p19 := fun hu => k236 hu p18
    let p20 := fun hu => k328 p0 hu
    let p21 := fun hu => k534 p5 p7 hu p16 p19 p20 p3
    let p22 := fun hu => k343 hu p13
    let p23 := of_not_ne (fun hu => k33 hu p21 p22)
    let p24 := fun hu => k25 hu p0
    let p25 := of_not_ne (fun hu => k705 p8 p21 hu p3 p10 p11 p24 a0 p6)
    k602 p3 p23 p25 p12 p9 p18
  have k708 : c 21 = 1 → c 10 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k707 hu a2)
    let p1 := fun hu => k176 hu p0
    let p2 := fun hu => k74 p0 hu
    let p3 := of_not_ne (fun hu => k682 hu a2)
    let p4 := fun hu => k121 hu p3
    let p5 := fun hu => k43 a0 hu
    let p6 := fun hu => k210 p3 hu
    let p7 := fun hu => k611 p0 p5 hu p6
    let p8 := fun hu => k295 a0 hu
    let p9 := of_not_ne (fun hu => k640 p8 hu)
    let p10 := fun hu => k124 hu p0
    let p11 := of_not_ne (fun hu => k573 p9 hu p5 p10)
    let p12 := fun hu => k152 hu p11
    let p13 := fun hu => k398 hu p4 p7 p12
    let p14 := fun hu => k208 hu a0
    let p15 := fun hu => k702 hu p13 p14 a1 p6
    let p16 := fun hu => k354 hu p15 p13 p7
    let p17 := fun hu => k319 a0 hu
    let p18 := of_not_ne (fun hu => k56 p15 p17 hu)
    let p19 := fun hu => k307 p18 hu
    let p20 := of_not_ne (fun hu => k63 hu p16 p19)
    let p21 := fun hu => k116 hu p20
    let p22 := fun hu => k380 hu p1 p16 p7
    let p23 := of_not_ne (fun hu => k14 p21 hu p22)
    let p24 := fun hu => k139 p23 hu
    let p25 := of_not_ne (fun hu => k553 a0 hu p16 p15)
    let p26 := fun hu => k278 p25 hu
    let p27 := of_not_ne (fun hu => k60 hu p24 p26)
    let p28 := fun hu => k147 hu p27
    let p29 := of_not_ne (fun hu => k635 p28 hu)
    let p30 := fun hu => k301 p29 hu
    let p31 := fun hu => k99 a0 hu
    let p32 := of_not_ne (fun hu => k66 p6 p31 hu)
    let p33 := fun hu => k343 hu p32
    let p34 := of_not_ne (fun hu => k33 hu p13 p33)
    let p35 := fun hu => k323 p34 hu
    let p36 := of_not_ne (fun hu => k37 p35 hu p7)
    let p37 := fun hu => k142 p36 hu
    let p38 := of_not_ne (fun hu => k474 p1 hu p2 p21 p30 p16 p37 p7)
    let p39 := fun hu => k191 p38 hu
    let p40 := of_not_ne (fun hu => k379 p23 p1 hu p30)
    let p41 := of_not_ne (fun hu => k392 p40 p30 hu)
    let p42 := fun hu => k194 p41 hu
    k638 p39 p42
  have k709 : c 15 = 2 → c 21 ≠ 1 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k707 hu a2)
    let p1 := fun hu => k124 hu p0
    let p2 := of_not_ne (fun hu => k672 a0 a1 p1 hu)
    let p3 := fun hu => k230 hu p2
    let p4 := of_not_ne (fun hu => k682 hu a2)
    let p5 := fun hu => k135 p4 hu
    let p6 := fun hu => k172 a0 hu
    let p7 := of_not_ne (fun hu => k86 p5 hu p6)
    let p8 := fun hu => k201 hu p7
    let p9 := fun hu => k113 a0 hu
    let p10 := fun hu => k388 hu p3 p8 p9
    let p11 := fun hu => k90 p2 hu
    k688 p10 p3 p11 a2
  have k710 : c 2 ≠ 1 → c 20 ≠ 2 → c 18 ≠ 1 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k707 hu a3)
    let p1 := fun hu => k332 hu p0
    let p2 := fun hu => k423 hu a1 a0 p1
    let p3 := of_not_ne (fun hu => k682 hu a3)
    let p4 := fun hu => k210 p3 hu
    let p5 := fun hu => k21 p3 hu
    let p6 := fun hu => k422 hu a0 p4 p5
    k33 p2 a2 p6
  have k711 : c 2 = 1 → c 15 ≠ 2 → c 47 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k174 a0 hu
    let p1 := of_not_ne (fun hu => k29 hu p0 a1)
    let p2 := fun hu => k215 p1 hu
    let p3 := fun hu => k266 a0 hu
    let p4 := of_not_ne (fun hu => k48 a3 p3 hu)
    let p5 := fun hu => k153 p4 hu
    k95 p2 a2 p5
  have k712 : c 21 ≠ 1 → c 21 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k709 hu a0 a2
    let p1 := of_not_ne (fun hu => k707 hu a2)
    let p2 := fun hu => k124 hu p1
    let p3 := fun hu => k673 hu a0 p2
    let p4 := fun hu => k332 hu p1
    let p5 := fun hu => k711 hu p0 p3 p4
    let p6 := of_not_ne (fun hu => k682 hu a2)
    let p7 := fun hu => k210 p6 hu
    let p8 := of_not_ne (fun hu => k40 a1 a0 hu)
    let p9 := fun hu => k100 p8 hu
    let p10 := of_not_ne (fun hu => k66 p7 hu p9)
    let p11 := fun hu => k342 hu p10
    let p12 := of_not_ne (fun hu => k710 p5 hu p11 a2)
    let p13 := fun hu => k121 hu p6
    let p14 := of_not_ne (fun hu => k5 p13 p5 hu)
    let p15 := fun hu => k284 p14 hu
    let p16 := of_not_ne (fun hu => k600 p10 hu p15 a1)
    let p17 := fun hu => k306 p16 hu
    let p18 := fun hu => k176 hu p1
    let p19 := of_not_ne (fun hu => k421 p12 hu p17 p18)
    let p20 := fun hu => k293 p12 hu
    let p21 := of_not_ne (fun hu => k692 p16 p20 hu a2)
    k241 p19 p21
  have k713 : c 21 = 1 → c 23 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k707 hu a1)
    let p1 := of_not_ne (fun hu => k708 a0 hu a1)
    let p2 := fun hu => k18 hu p1
    let p3 := fun hu => k304 p1 hu
    let p4 := fun hu => k208 hu a0
    k373 p0 p2 p3 p4
  have k714 : c 23 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k713 hu a0
    let p1 := of_not_ne (fun hu => k712 p0 hu a0)
    let p2 := fun hu => k294 p1 hu
    let p3 := of_not_ne (fun hu => k640 hu p2)
    let p4 := fun hu => k237 hu p3
    let p5 := fun hu => k318 p1 hu
    let p6 := fun hu => k709 hu p0 a0
    let p7 := of_not_ne (fun hu => k707 hu a0)
    let p8 := fun hu => k124 hu p7
    let p9 := fun hu => k673 hu p0 p8
    let p10 := fun hu => k332 hu p7
    let p11 := fun hu => k711 hu p6 p9 p10
    let p12 := fun hu => k42 p1 hu
    let p13 := of_not_ne (fun hu => k682 hu a0)
    let p14 := fun hu => k210 p13 hu
    let p15 := fun hu => k611 p7 p12 hu p14
    let p16 := of_not_ne (fun hu => k710 p11 p15 hu a0)
    let p17 := fun hu => k311 p16 hu
    let p18 := of_not_ne (fun hu => k56 p5 p17 hu)
    let p19 := fun hu => k107 p18 hu
    let p20 := of_not_ne (fun hu => k61 hu p4 p19)
    let p21 := fun hu => k251 hu p20
    let p22 := fun hu => k121 hu p13
    let p23 := of_not_ne (fun hu => k5 p22 p11 hu)
    let p24 := fun hu => k284 p23 hu
    let p25 := of_not_ne (fun hu => k462 p15 p24 hu p10 p11)
    let p26 := fun hu => k291 p25 hu
    let p27 := fun hu => k307 p18 hu
    let p28 := of_not_ne (fun hu => k63 p26 hu p27)
    let p29 := fun hu => k155 hu p28
    let p30 := of_not_ne (fun hu => k51 p21 p29 hu)
    let p31 := fun hu => k259 p20 hu
    let p32 := fun hu => k570 hu p23 p10 p12 p8
    let p33 := of_not_ne (fun hu => k688 hu p31 p32 a0)
    k331 p30 p33
  have k715 : c 23 = 0 → False := fun a0 =>
    let p0 := fun hu => k46 a0 hu
    k714 p0
  have k716 : c 23 = 1 → False := fun a0 =>
    let p0 := fun hu => k47 a0 hu
    k714 p0
  have k717 : c 41 = 2 → False := fun a0 =>
    let p0 := fun hu => k202 hu a0
    k714 p0
  have k718 : c 42 = 2 → False := fun a0 =>
    let p0 := fun hu => k206 hu a0
    k714 p0
  have k719 : c 43 = 2 → False := fun a0 =>
    let p0 := fun hu => k315 hu a0
    k714 p0
  have k720 : c 39 = 1 → False := fun a0 =>
    let p0 := fun hu => k114 a0 hu
    let p1 := of_not_ne (fun hu => k637 p0 hu)
    k718 p1
  have k721 : c 11 ≠ 0 → c 32 ≠ 0 → c 20 ≠ 2 → c 30 ≠ 2 → c 28 ≠ 1 → c 0 ≠ 0 → c 33 ≠ 0 → c 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k66 a6 a7 hu)
    let p1 := fun hu => k212 hu p0
    let p2 := of_not_ne (fun hu => k679 a5 a0 hu)
    let p3 := fun hu => k100 hu p0
    let p4 := fun hu => k610 a0 p1 p2 hu p3
    let p5 := of_not_ne (fun hu => k614 p1 a0 p2 hu p4 p3 a6)
    let p6 := fun hu => k641 p5 hu
    let p7 := fun hu => k25 p5 hu
    let p8 := of_not_ne (fun hu => k698 a2 a3 a1 a4 hu p6 p7 p4)
    let p9 := fun hu => k333 p8 hu
    let p10 := of_not_ne (fun hu => k608 a0 p1 hu p2)
    let p11 := fun hu => k273 hu p10
    let p12 := fun hu => k431 hu a7 p11 p3
    let p13 := of_not_ne (fun hu => k2 a5 p12 hu)
    let p14 := fun hu => k126 p13 hu
    k73 p4 p9 p14
  have k722 : c 20 ≠ 2 → c 30 ≠ 2 → c 20 ≠ 1 → c 28 ≠ 1 → c 2 ≠ 1 → c 15 ≠ 0 → c 0 ≠ 0 → c 33 ≠ 0 → c 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k37 hu a2 a0)
    let p1 := fun hu => k291 p0 hu
    let p2 := of_not_ne (fun hu => k721 hu p1 a0 a1 a3 a6 a7 a8)
    let p3 := fun hu => k135 p2 hu
    let p4 := fun hu => k717 hu
    let p5 := of_not_ne (fun hu => k86 p3 hu p4)
    let p6 := fun hu => k171 hu p5
    let p7 := fun hu => k121 hu p2
    let p8 := of_not_ne (fun hu => k5 p7 a4 hu)
    let p9 := fun hu => k175 p8 hu
    k29 a5 p6 p9
  have k723 : c 20 = 2 → c 47 ≠ 1 → c 0 ≠ 0 → c 33 ≠ 0 → c 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k66 a3 a4 hu)
    let p1 := fun hu => k100 hu p0
    let p2 := fun hu => k611 hu p1 a0 a3
    let p3 := fun hu => k184 a0 hu
    let p4 := fun hu => k625 hu a2 a1 p3
    let p5 := of_not_ne (fun hu => k73 p2 p4 hu)
    let p6 := fun hu => k126 hu p5
    let p7 := of_not_ne (fun hu => k2 a2 hu p6)
    let p8 := of_not_ne (fun hu => k707 p2 hu)
    let p9 := of_not_ne (fun hu => k615 p8 hu p1 a0 a3)
    let p10 := fun hu => k302 hu p9
    k431 p7 a4 p10 p1
  have k724 : c 2 ≠ 1 → c 30 ≠ 2 → c 28 ≠ 1 → c 49 = 1 → c 47 ≠ 1 → c 0 ≠ 0 → c 33 ≠ 0 → c 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k723 hu a4 a5 a6 a7
    let p1 := of_not_ne (fun hu => k66 a6 a7 hu)
    let p2 := fun hu => k343 hu p1
    let p3 := fun hu => k263 hu a3
    let p4 := fun hu => k719 hu
    let p5 := of_not_ne (fun hu => k89 hu p3 p4)
    let p6 := fun hu => k111 hu p5
    let p7 := of_not_ne (fun hu => k722 p0 a1 hu a2 a0 p6 a5 a6 a7)
    let p8 := fun hu => k38 hu p7
    let p9 := of_not_ne (fun hu => k462 p0 p2 p8 hu a0)
    let p10 := fun hu => k332 p9 hu
    let p11 := fun hu => k50 p9 hu
    let p12 := fun hu => k625 hu a5 a4 p11
    let p13 := of_not_ne (fun hu => k73 p10 p12 hu)
    let p14 := fun hu => k126 hu p13
    let p15 := of_not_ne (fun hu => k2 a5 hu p14)
    let p16 := fun hu => k151 p9 hu
    let p17 := of_not_ne (fun hu => k714 hu)
    let p18 := fun hu => k183 p7 hu
    let p19 := of_not_ne (fun hu => k584 p16 p17 a3 hu p18)
    let p20 := fun hu => k20 hu p19
    let p21 := fun hu => k212 hu p1
    let p22 := of_not_ne (fun hu => k608 p20 p21 hu p17)
    let p23 := fun hu => k273 hu p22
    let p24 := fun hu => k100 hu p1
    k431 p15 a7 p23 p24
  have k725 : c 36 ≠ 1 → c 34 ≠ 1 → c 36 ≠ 2 → c 32 ≠ 1 → c 30 = 0 → c 20 ≠ 2 → c 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k73 hu a0 a2)
    let p1 := fun hu => k176 hu p0
    let p2 := fun hu => k251 hu a4
    let p3 := fun hu => k389 hu a6 p2
    let p4 := fun hu => k378 hu p3 a3 p2
    let p5 := fun hu => k716 hu
    let p6 := fun hu => k719 hu
    let p7 := fun hu => k390 a4 hu a3 p5 p6
    let p8 := of_not_ne (fun hu => k474 p1 hu a0 p4 p7 a3 a1 a5)
    let p9 := fun hu => k191 p8 hu
    let p10 := of_not_ne (fun hu => k70 p1 a1 hu)
    let p11 := fun hu => k287 p10 hu
    let p12 := of_not_ne (fun hu => k581 p5 hu p6 a6 a3 a5 a4 p11)
    let p13 := fun hu => k194 p12 hu
    k638 p9 p13
  have k726 : c 28 ≠ 1 → c 49 = 1 → c 47 ≠ 1 → c 28 ≠ 0 → c 0 ≠ 0 → c 33 ≠ 0 → c 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k56 a3 a0 hu)
    let p1 := fun hu => k107 p0 hu
    let p2 := of_not_ne (fun hu => k724 hu p1 a0 a1 a2 a4 a5 a6)
    let p3 := fun hu => k122 p2 hu
    let p4 := of_not_ne (fun hu => k66 a5 a6 hu)
    let p5 := fun hu => k212 hu p4
    let p6 := of_not_ne (fun hu => k19 hu p3 p5)
    let p7 := fun hu => k279 p6 hu
    let p8 := fun hu => k237 hu a1
    let p9 := of_not_ne (fun hu => k61 hu p8 p1)
    let p10 := fun hu => k263 hu a1
    let p11 := fun hu => k719 hu
    let p12 := of_not_ne (fun hu => k89 hu p10 p11)
    let p13 := fun hu => k230 hu p12
    let p14 := fun hu => k716 hu
    let p15 := fun hu => k388 hu p13 p14 p11
    let p16 := fun hu => k266 p2 hu
    let p17 := fun hu => k723 hu a2 a4 a5 a6
    let p18 := fun hu => k283 p2 hu
    let p19 := fun hu => k354 hu a3 p18 p17
    let p20 := fun hu => k307 p0 hu
    let p21 := of_not_ne (fun hu => k63 hu p19 p20)
    let p22 := fun hu => k291 hu p21
    let p23 := of_not_ne (fun hu => k37 p22 hu p17)
    let p24 := fun hu => k142 p23 hu
    let p25 := fun hu => k111 hu p12
    let p26 := fun hu => k8 p2 hu
    let p27 := of_not_ne (fun hu => k523 p25 p10 p16 hu p26)
    let p28 := fun hu => k151 hu p27
    let p29 := of_not_ne (fun hu => k48 p28 p16 hu)
    let p30 := fun hu => k334 p29 hu
    let p31 := of_not_ne (fun hu => k725 hu p24 p30 p19 p9 p17 p15)
    let p32 := fun hu => k74 hu p31
    let p33 := of_not_ne (fun hu => k586 p9 p3 p15 p16 p17 p19 p32 hu)
    let p34 := fun hu => k302 hu p33
    let p35 := fun hu => k100 hu p4
    let p36 := of_not_ne (fun hu => k441 p34 a6 hu a4 p35)
    let p37 := fun hu => k274 p36 hu
    let p38 := fun hu => k189 p33 hu
    let p39 := of_not_ne (fun hu => k638 hu p38)
    let p40 := fun hu => k188 hu p39
    k28 p7 p37 p40
  have k727 : c 36 = 1 → c 36 ≠ 0 → c 30 = 0 → c 28 = 1 → c 20 ≠ 2 → c 37 ≠ 2 → c 47 ≠ 1 → c 0 ≠ 0 → c 18 ≠ 2 → c 21 ≠ 2 → c 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => k625 a0 a7 a6 hu)
    let p1 := fun hu => k267 hu p0
    let p2 := of_not_ne (fun hu => k368 a3 p1 a10 hu a9)
    let p3 := fun hu => k279 p2 hu
    let p4 := fun hu => k20 p2 hu
    let p5 := fun hu => k333 hu a0
    let p6 := fun hu => k306 a3 hu
    let p7 := of_not_ne (fun hu => k586 a2 p4 a5 p5 a4 p6 a1 hu)
    let p8 := fun hu => k302 hu p7
    let p9 := of_not_ne (fun hu => k441 p8 a10 hu a7 a9)
    let p10 := fun hu => k274 p9 hu
    let p11 := fun hu => k189 p7 hu
    let p12 := of_not_ne (fun hu => k638 hu p11)
    let p13 := fun hu => k188 hu p12
    k28 p3 p10 p13
  have k728 : c 36 = 2 → c 24 ≠ 1 → c 49 = 1 → c 0 ≠ 0 → c 11 ≠ 2 → c 21 ≠ 2 → c 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k334 hu a0
    let p1 := of_not_ne (fun hu => k48 hu a1 p0)
    let p2 := fun hu => k151 p1 hu
    let p3 := fun hu => k75 hu a0
    let p4 := of_not_ne (fun hu => k707 p3 hu)
    let p5 := of_not_ne (fun hu => k584 p2 p4 a2 hu a1)
    let p6 := fun hu => k20 hu p5
    let p7 := fun hu => k126 hu a0
    let p8 := of_not_ne (fun hu => k2 a3 hu p7)
    let p9 := of_not_ne (fun hu => k431 p8 a6 hu a5)
    let p10 := fun hu => k273 p9 hu
    k608 p6 a4 p10 p4
  have k729 : c 30 = 0 → c 36 ≠ 2 → c 28 = 1 → c 20 ≠ 2 → c 37 ≠ 2 → c 47 ≠ 1 → c 0 ≠ 0 → c 18 ≠ 2 → c 21 ≠ 2 → c 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k311 hu a2
    let p1 := of_not_ne (fun hu => k33 hu p0 a7)
    let p2 := fun hu => k323 p1 hu
    let p3 := of_not_ne (fun hu => k37 p2 hu a3)
    let p4 := fun hu => k142 p3 hu
    let p5 := fun hu => k306 a2 hu
    let p6 := of_not_ne (fun hu => k725 hu p4 a1 p5 a0 a3 a4)
    let p7 := of_not_ne (fun hu => k727 p6 hu a0 a2 a3 a4 a5 a6 a7 a8 a9)
    k74 p7 p6
  have k730 : c 12 = 2 → c 41 ≠ 0 → c 36 = 1 → c 26 ≠ 2 → c 18 ≠ 1 → c 28 ≠ 0 → c 0 ≠ 0 → c 18 ≠ 2 → c 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k33 hu a4 a7)
    let p1 := fun hu => k323 p0 hu
    let p2 := fun hu => k328 a0 hu
    let p3 := fun hu => k191 a0 hu
    let p4 := of_not_ne (fun hu => k638 p3 hu)
    let p5 := fun hu => k194 hu p4
    let p6 := of_not_ne (fun hu => k563 a2 a1 a8 a6 p1 a5 a7 a4 hu p2 p5)
    let p7 := fun hu => k392 hu a3 p5
    let p8 := of_not_ne (fun hu => k82 hu p7 p2)
    k179 p6 p8
  have k731 : c 36 = 1 → c 33 ≠ 0 → c 33 ≠ 1 → c 21 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k66 a1 a2 hu)
    let p1 := fun hu => k100 hu p0
    let p2 := of_not_ne (fun hu => k40 hu a3 p1)
    let p3 := fun hu => k294 p2 hu
    let p4 := of_not_ne (fun hu => k640 hu p3)
    let p5 := fun hu => k207 hu p2
    let p6 := fun hu => k673 hu a3 p5
    let p7 := fun hu => k318 p2 hu
    let p8 := of_not_ne (fun hu => k726 hu p4 p6 p7 p5 a1 a2)
    let p9 := of_not_ne (fun hu => k625 a0 p5 p6 hu)
    let p10 := fun hu => k267 hu p9
    let p11 := of_not_ne (fun hu => k368 p8 p10 a2 hu p1)
    let p12 := fun hu => k279 p11 hu
    let p13 := fun hu => k723 hu p6 p5 a1 a2
    let p14 := fun hu => k717 hu
    let p15 := fun hu => k263 hu p4
    let p16 := fun hu => k719 hu
    let p17 := of_not_ne (fun hu => k89 hu p15 p16)
    let p18 := fun hu => k230 hu p17
    let p19 := fun hu => k74 hu a0
    let p20 := fun hu => k716 hu
    let p21 := fun hu => k388 hu p18 p20 p16
    let p22 := fun hu => k343 hu p0
    let p23 := fun hu => k727 a0 p19 hu p8 p13 p21 p6 p5 p22 p1 a2
    let p24 := fun hu => k106 p8 hu
    let p25 := of_not_ne (fun hu => k61 p23 p24 hu)
    let p26 := fun hu => k261 p25 hu
    let p27 := of_not_ne (fun hu => k77 p18 hu p26)
    let p28 := fun hu => k219 hu p27
    let p29 := of_not_ne (fun hu => k76 hu p28 p21)
    let p30 := fun hu => k329 hu p29
    let p31 := fun hu => k715 hu
    let p32 := of_not_ne (fun hu => k621 p18 p21 p26 hu)
    let p33 := fun hu => k10 p32 hu
    let p34 := fun hu => k20 p11 hu
    let p35 := fun hu => k135 p11 hu
    let p36 := fun hu => k253 hu p25
    let p37 := of_not_ne (fun hu => k51 p30 hu p36)
    let p38 := fun hu => k277 p37 hu
    let p39 := fun hu => k389 hu p21 p30
    let p40 := of_not_ne (fun hu => k60 hu p38 p39)
    let p41 := fun hu => k147 hu p40
    let p42 := of_not_ne (fun hu => k635 p41 hu)
    let p43 := fun hu => k301 p42 hu
    let p44 := fun hu => k311 hu p8
    let p45 := fun hu => k730 hu p35 a0 p43 p44 p7 p5 p22 a3
    let p46 := fun hu => k125 hu a0
    let p47 := of_not_ne (fun hu => k377 p0 p13 p10 p14 p30 p7 p31 p33 p28 p34 hu p45 p43 p46 p1)
    let p48 := fun hu => k274 p47 hu
    let p49 := fun hu => k165 hu a0
    let p50 := of_not_ne (fun hu => k23 hu p49 p45)
    let p51 := fun hu => k189 p50 hu
    let p52 := of_not_ne (fun hu => k638 hu p51)
    let p53 := fun hu => k188 hu p52
    k28 p12 p48 p53
  have k732 : c 33 ≠ 0 → c 33 ≠ 1 → c 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k66 a0 a1 hu)
    let p1 := fun hu => k100 hu p0
    let p2 := of_not_ne (fun hu => k40 hu a2 p1)
    let p3 := fun hu => k294 p2 hu
    let p4 := of_not_ne (fun hu => k640 hu p3)
    let p5 := fun hu => k207 hu p2
    let p6 := fun hu => k673 hu a2 p5
    let p7 := fun hu => k318 p2 hu
    let p8 := of_not_ne (fun hu => k726 hu p4 p6 p7 p5 a0 a1)
    let p9 := fun hu => k311 hu p8
    let p10 := fun hu => k343 hu p0
    let p11 := of_not_ne (fun hu => k33 hu p9 p10)
    let p12 := fun hu => k323 p11 hu
    let p13 := fun hu => k723 hu p6 p5 a0 a1
    let p14 := of_not_ne (fun hu => k37 p12 hu p13)
    let p15 := fun hu => k183 p14 hu
    let p16 := fun hu => k212 hu p0
    let p17 := fun hu => k728 hu p15 p4 p5 p16 p1 a1
    let p18 := fun hu => k263 hu p4
    let p19 := fun hu => k719 hu
    let p20 := of_not_ne (fun hu => k89 hu p18 p19)
    let p21 := fun hu => k230 hu p20
    let p22 := fun hu => k716 hu
    let p23 := fun hu => k388 hu p21 p22 p19
    let p24 := fun hu => k729 hu p17 p8 p13 p23 p6 p5 p10 p1 a1
    let p25 := fun hu => k106 p8 hu
    let p26 := of_not_ne (fun hu => k61 p24 p25 hu)
    let p27 := fun hu => k731 hu a0 a1 a2
    let p28 := of_not_ne (fun hu => k73 hu p27 p17)
    let p29 := fun hu => k176 hu p28
    let p30 := of_not_ne (fun hu => k540 p26 p23 p21 p29 p13 hu)
    let p31 := fun hu => k179 p30 hu
    let p32 := fun hu => k142 p14 hu
    let p33 := of_not_ne (fun hu => k70 p29 p32 hu)
    let p34 := fun hu => k287 p33 hu
    let p35 := of_not_ne (fun hu => k82 p31 hu p34)
    let p36 := fun hu => k54 p30 hu
    let p37 := of_not_ne (fun hu => k392 p35 p36 hu)
    let p38 := fun hu => k239 hu p30
    let p39 := fun hu => k306 p8 hu
    let p40 := of_not_ne (fun hu => k474 p29 hu p27 p38 p36 p39 p32 p13)
    let p41 := fun hu => k191 p40 hu
    let p42 := of_not_ne (fun hu => k638 p41 hu)
    k194 p37 p42
  have k733 : c 38 ≠ 0 → c 26 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → c 28 = 1 → c 20 ≠ 2 → c 34 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k716 hu
    let p1 := fun hu => k719 hu
    let p2 := fun hu => k388 hu a0 p0 p1
    let p3 := fun hu => k306 a4 hu
    let p4 := fun hu => k581 p0 a3 p1 p2 p3 a5 hu a2
    let p5 := fun hu => k106 a4 hu
    let p6 := fun hu => k540 hu p2 a0 a6 a5 a1
    k61 p4 p5 p6
  have k734 : c 43 ≠ 0 → c 2 ≠ 2 → c 24 ≠ 0 → c 0 ≠ 0 → c 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k672 hu a4 a3 a0
    let p1 := fun hu => k673 hu a4 a3
    let p2 := fun hu => k711 hu p0 p1 a2
    let p3 := of_not_ne (fun hu => k5 hu p2 a1)
    let p4 := fun hu => k173 p3 hu
    let p5 := fun hu => k719 hu
    let p6 := of_not_ne (fun hu => k89 a0 hu p5)
    let p7 := fun hu => k112 hu p6
    k29 p4 p7 p0
  have k735 : c 40 ≠ 2 → c 6 ≠ 0 → c 38 ≠ 0 → c 28 = 1 → c 20 ≠ 2 → c 40 ≠ 1 → c 34 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k82 hu a5 a0)
    let p1 := fun hu => k179 hu p0
    k733 a2 p1 a0 a1 a3 a4 a6
  have k736 : c 8 = 0 → c 38 ≠ 0 → c 32 ≠ 1 → c 30 ≠ 1 → c 20 ≠ 2 → c 34 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k716 hu
    let p1 := fun hu => k719 hu
    let p2 := fun hu => k388 hu a1 p0 p1
    let p3 := fun hu => k239 a0 hu
    let p4 := fun hu => k540 hu p2 a1 a5 a4 p3
    let p5 := of_not_ne (fun hu => k61 hu a3 p4)
    let p6 := fun hu => k251 hu p5
    let p7 := of_not_ne (fun hu => k378 a0 hu a2 p6)
    k389 p7 p2 p6
  have k737 : c 28 = 1 → c 20 ≠ 2 → c 40 ≠ 1 → c 24 ≠ 0 → c 34 ≠ 0 → c 36 ≠ 2 → c 36 ≠ 1 → c 0 ≠ 0 → c 18 ≠ 0 → c 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k311 hu a0
    let p1 := of_not_ne (fun hu => k33 a8 p0 hu)
    let p2 := fun hu => k284 hu p1
    let p3 := of_not_ne (fun hu => k734 hu p2 a3 a7 a9)
    let p4 := fun hu => k230 hu p3
    let p5 := fun hu => k306 a0 hu
    let p6 := fun hu => k106 a0 hu
    let p7 := fun hu => k736 hu p4 p5 p6 a1 a4
    let p8 := fun hu => k380 hu a4 p5 a1
    let p9 := of_not_ne (fun hu => k14 p7 hu p8)
    let p10 := of_not_ne (fun hu => k379 p9 a4 a2 hu)
    let p11 := fun hu => k716 hu
    let p12 := fun hu => k719 hu
    let p13 := fun hu => k390 hu p10 p5 p11 p12
    let p14 := of_not_ne (fun hu => k61 p13 p6 hu)
    let p15 := fun hu => k388 hu p4 p11 p12
    let p16 := fun hu => k54 hu p10
    k540 p14 p15 p4 a4 a1 p16
  have k738 : c 30 = 2 → c 38 ≠ 0 → c 20 ≠ 2 → c 40 ≠ 1 → c 34 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k716 hu
    let p1 := fun hu => k719 hu
    let p2 := fun hu => k388 hu a1 p0 p1
    let p3 := of_not_ne (fun hu => k540 a0 p2 a1 a4 a2 hu)
    let p4 := fun hu => k239 hu p3
    let p5 := fun hu => k54 p3 hu
    let p6 := fun hu => k379 hu a4 a3 p5
    let p7 := of_not_ne (fun hu => k14 p4 p6 hu)
    let p8 := fun hu => k261 a0 hu
    let p9 := of_not_ne (fun hu => k77 a1 hu p8)
    let p10 := fun hu => k219 hu p9
    let p11 := of_not_ne (fun hu => k76 hu p10 p2)
    let p12 := fun hu => k329 hu p11
    let p13 := fun hu => k253 hu a0
    let p14 := of_not_ne (fun hu => k51 p12 hu p13)
    let p15 := fun hu => k155 p14 hu
    k380 p7 a4 p15 a2
  have k739 : c 43 ≠ 0 → c 24 ≠ 0 → c 0 ≠ 0 → c 11 ≠ 0 → c 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k734 a0 hu a1 a2 a4)
    let p1 := fun hu => k717 hu
    let p2 := fun hu => k719 hu
    let p3 := of_not_ne (fun hu => k89 a0 hu p2)
    let p4 := fun hu => k112 hu p3
    k370 p0 p1 a3 p4
  have k740 : c 28 = 0 → c 30 ≠ 1 → c 38 ≠ 0 → c 40 ≠ 1 → c 34 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k105 a0 hu
    let p1 := of_not_ne (fun hu => k61 p0 a1 hu)
    let p2 := fun hu => k261 p1 hu
    let p3 := of_not_ne (fun hu => k77 a2 hu p2)
    let p4 := fun hu => k219 hu p3
    let p5 := fun hu => k716 hu
    let p6 := fun hu => k719 hu
    let p7 := fun hu => k388 hu a2 p5 p6
    let p8 := of_not_ne (fun hu => k76 hu p4 p7)
    let p9 := fun hu => k329 hu p8
    let p10 := fun hu => k305 a0 hu
    let p11 := of_not_ne (fun hu => k738 p1 a2 hu a3 a4)
    let p12 := fun hu => k293 p11 hu
    let p13 := of_not_ne (fun hu => k63 p10 hu p12)
    let p14 := fun hu => k155 hu p13
    let p15 := fun hu => k253 hu p1
    k51 p9 p14 p15
  have k741 : c 36 = 0 → c 0 ≠ 0 → c 33 = 0 → c 21 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k341 hu a2
    let p1 := fun hu => k332 hu a0
    let p2 := fun hu => k210 hu a2
    let p3 := of_not_ne (fun hu => k739 hu p1 a1 p2 a3)
    let p4 := fun hu => k262 p3 hu
    let p5 := of_not_ne (fun hu => k640 hu p4)
    let p6 := fun hu => k237 hu p5
    let p7 := fun hu => k230 hu p3
    let p8 := fun hu => k98 hu a2
    let p9 := of_not_ne (fun hu => k40 p8 a3 hu)
    let p10 := fun hu => k209 hu p9
    let p11 := fun hu => k297 hu a2
    let p12 := of_not_ne (fun hu => k527 a0 p10 p11 hu)
    let p13 := fun hu => k327 p12 hu
    let p14 := fun hu => k176 hu a0
    let p15 := fun hu => k740 hu p6 p7 p13 p14
    let p16 := fun hu => k320 p9 hu
    let p17 := of_not_ne (fun hu => k56 p15 hu p16)
    let p18 := fun hu => k311 hu p17
    let p19 := of_not_ne (fun hu => k33 p0 p18 hu)
    let p20 := fun hu => k75 a0 hu
    let p21 := fun hu => k74 a0 hu
    let p22 := of_not_ne (fun hu => k737 p17 hu p13 p1 p14 p20 p21 a1 p0 a3)
    k325 p19 p22
  have k742 : c 20 = 2 → c 43 = 0 → c 28 ≠ 2 → c 18 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k325 hu a0
    let p1 := of_not_ne (fun hu => k33 a3 hu p0)
    let p2 := fun hu => k311 p1 hu
    let p3 := of_not_ne (fun hu => k56 hu p2 a2)
    let p4 := fun hu => k305 p3 hu
    let p5 := fun hu => k293 a0 hu
    let p6 := of_not_ne (fun hu => k63 p4 hu p5)
    let p7 := fun hu => k155 hu p6
    let p8 := fun hu => k105 p3 hu
    let p9 := fun hu => k262 a1 hu
    let p10 := of_not_ne (fun hu => k640 hu p9)
    let p11 := fun hu => k237 hu p10
    let p12 := of_not_ne (fun hu => k61 p8 p11 hu)
    let p13 := fun hu => k253 hu p12
    let p14 := of_not_ne (fun hu => k51 hu p7 p13)
    let p15 := fun hu => k329 p14 hu
    let p16 := fun hu => k230 hu a1
    let p17 := fun hu => k261 p12 hu
    let p18 := of_not_ne (fun hu => k77 p16 hu p17)
    let p19 := fun hu => k219 hu p18
    let p20 := fun hu => k716 hu
    let p21 := fun hu => k91 a1 hu
    let p22 := fun hu => k388 hu p16 p20 p21
    k76 p15 p19 p22
  have k743 : c 24 ≠ 1 → c 20 ≠ 2 → c 15 ≠ 0 → c 43 ≠ 1 → c 24 ≠ 2 → c 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k48 hu a0 a4)
    let p1 := fun hu => k151 p0 hu
    let p2 := of_not_ne (fun hu => k523 a2 a3 a0 p1 hu)
    k656 p2 a5 a0 a1
  have k744 : c 43 = 0 → c 36 = 2 → c 28 ≠ 2 → c 18 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k230 hu a0
    let p1 := fun hu => k262 a0 hu
    let p2 := of_not_ne (fun hu => k640 hu p1)
    let p3 := fun hu => k237 hu p2
    let p4 := fun hu => k742 hu a0 a2 a3
    let p5 := fun hu => k111 hu a0
    let p6 := fun hu => k90 a0 hu
    let p7 := fun hu => k334 hu a1
    let p8 := of_not_ne (fun hu => k743 hu p4 p5 p6 p7 a3)
    let p9 := fun hu => k183 hu p8
    let p10 := of_not_ne (fun hu => k37 hu p9 p4)
    let p11 := fun hu => k141 p10 hu
    let p12 := fun hu => k178 hu a1
    let p13 := of_not_ne (fun hu => k70 p11 hu p12)
    let p14 := fun hu => k286 p13 hu
    let p15 := fun hu => k740 hu p3 p0 p14 p11
    let p16 := of_not_ne (fun hu => k56 p15 hu a2)
    let p17 := fun hu => k306 p16 hu
    let p18 := fun hu => k736 hu p0 p17 p3 p4 p11
    let p19 := fun hu => k228 hu p13
    let p20 := fun hu => k380 hu p11 p17 p4
    k14 p18 p19 p20
  have k745 : c 0 ≠ 0 → c 33 = 0 → c 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k341 hu a1
    let p1 := fun hu => k717 hu
    let p2 := fun hu => k210 hu a1
    let p3 := fun hu => k741 hu a0 a1 a2
    let p4 := fun hu => k98 hu a1
    let p5 := of_not_ne (fun hu => k40 p4 a2 hu)
    let p6 := fun hu => k209 hu p5
    let p7 := of_not_ne (fun hu => k2 a0 hu p6)
    let p8 := fun hu => k125 p7 hu
    let p9 := of_not_ne (fun hu => k73 p3 p8 hu)
    let p10 := fun hu => k320 p5 hu
    let p11 := fun hu => k744 hu p9 p10 p0
    let p12 := fun hu => k719 hu
    let p13 := of_not_ne (fun hu => k89 p11 hu p12)
    let p14 := fun hu => k112 hu p13
    let p15 := fun hu => k370 hu p1 p2 p14
    let p16 := fun hu => k644 hu p11 p15 p14
    let p17 := fun hu => k361 hu p0 p15 p16
    let p18 := fun hu => k263 p13 hu
    let p19 := of_not_ne (fun hu => k640 p18 hu)
    let p20 := of_not_ne (fun hu => k591 p9 hu p17 p16)
    let p21 := fun hu => k227 hu p20
    let p22 := fun hu => k285 p20 hu
    let p23 := fun hu => k166 hu p9
    let p24 := fun hu => k676 hu p22 p23
    let p25 := of_not_ne (fun hu => k595 hu p17 p19 p21 p24 p3 p16)
    let p26 := fun hu => k305 hu p25
    let p27 := fun hu => k65 p25 hu
    let p28 := fun hu => k629 p19 p24 hu p27
    k56 p26 p28 p10
  have k746 : c 36 = 2 → c 20 ≠ 2 → c 24 ≠ 1 → c 49 = 0 → c 36 ≠ 0 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k591 a0 hu a1 a2)
    let p1 := fun hu => k227 hu p0
    let p2 := fun hu => k285 p0 hu
    let p3 := fun hu => k166 hu a0
    let p4 := fun hu => k676 hu p2 p3
    let p5 := of_not_ne (fun hu => k595 hu a1 a3 p1 p4 a4 a2)
    let p6 := fun hu => k305 hu p5
    let p7 := fun hu => k65 p5 hu
    let p8 := fun hu => k629 a3 p4 hu p7
    k56 p6 p8 a5
  have k747 : c 8 ≠ 0 → c 32 ≠ 0 → c 12 ≠ 1 → c 20 ≠ 2 → c 24 ≠ 1 → c 49 = 0 → c 36 ≠ 0 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k595 a1 a3 a5 a0 hu a6 a4)
    let p1 := fun hu => k641 hu p0
    let p2 := of_not_ne (fun hu => k23 p1 a2 hu)
    let p3 := fun hu => k191 p2 hu
    let p4 := of_not_ne (fun hu => k638 p3 hu)
    let p5 := fun hu => k186 hu p4
    let p6 := fun hu => k181 p0 hu
    let p7 := fun hu => k322 p0 hu
    let p8 := of_not_ne (fun hu => k639 hu p7)
    let p9 := fun hu => k101 hu p8
    let p10 := fun hu => k362 hu a1 a3 a6 a4
    let p11 := of_not_ne (fun hu => k14 a0 hu p10)
    let p12 := fun hu => k117 p11 hu
    let p13 := of_not_ne (fun hu => k63 a1 p12 hu)
    let p14 := fun hu => k156 hu p13
    let p15 := fun hu => k589 p2 p6 p9 a3 p12 p14 a4 a5 hu
    k28 p5 p15 a7
  have k748 : c 12 = 2 → c 33 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k191 a0 hu
    let p1 := of_not_ne (fun hu => k638 p0 hu)
    let p2 := fun hu => k186 hu p1
    let p3 := fun hu => k297 hu a1
    let p4 := fun hu => k304 hu a0
    let p5 := of_not_ne (fun hu => k16 p3 hu p4)
    let p6 := fun hu => k274 p5 hu
    let p7 := fun hu => k717 hu
    let p8 := fun hu => k210 hu a1
    let p9 := fun hu => k720 hu
    let p10 := fun hu => k403 hu p7 p8 p9
    k28 p2 p6 p10
  have k749 : c 43 ≠ 0 → c 36 ≠ 0 → c 28 ≠ 2 → c 33 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k341 hu a3
    let p1 := fun hu => k717 hu
    let p2 := fun hu => k210 hu a3
    let p3 := fun hu => k719 hu
    let p4 := of_not_ne (fun hu => k89 a0 hu p3)
    let p5 := fun hu => k112 hu p4
    let p6 := fun hu => k370 hu p1 p2 p5
    let p7 := fun hu => k644 hu a0 p6 p5
    let p8 := fun hu => k361 hu p0 p6 p7
    let p9 := fun hu => k263 p4 hu
    let p10 := of_not_ne (fun hu => k640 p9 hu)
    let p11 := fun hu => k746 hu p8 p7 p10 a1 a2
    let p12 := of_not_ne (fun hu => k73 a1 hu p11)
    let p13 := fun hu => k165 hu p12
    let p14 := fun hu => k748 hu a3
    let p15 := of_not_ne (fun hu => k23 hu p13 p14)
    let p16 := fun hu => k326 p15 hu
    let p17 := fun hu => k363 hu p8 a1 p7
    let p18 := fun hu => k641 p15 hu
    let p19 := fun hu => k357 hu p16 p17 p18
    let p20 := of_not_ne (fun hu => k595 hu p8 p10 p19 p18 a1 p7)
    let p21 := fun hu => k305 hu p20
    let p22 := fun hu => k65 p20 hu
    let p23 := fun hu => k629 p10 p18 hu p22
    k56 p21 p23 a2
  have k750 : c 33 = 0 → c 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k745 hu a0 a1)
    let p1 := fun hu => k124 p0 hu
    let p2 := fun hu => k98 hu a0
    let p3 := of_not_ne (fun hu => k40 p2 a1 hu)
    let p4 := fun hu => k320 p3 hu
    let p5 := of_not_ne (fun hu => k749 hu p1 p4 a0)
    let p6 := fun hu => k111 hu p5
    let p7 := fun hu => k90 p5 hu
    let p8 := fun hu => k341 hu a0
    let p9 := fun hu => k744 p5 hu p4 p8
    let p10 := of_not_ne (fun hu => k73 p1 hu p9)
    let p11 := fun hu => k333 hu p10
    let p12 := fun hu => k221 p0 hu
    let p13 := of_not_ne (fun hu => k523 p6 p7 p11 p12 hu)
    let p14 := fun hu => k742 hu p5 p4 p8
    k656 p13 p8 p11 p14
  have k751 : c 24 ≠ 1 → c 20 ≠ 2 → c 43 = 0 → c 36 ≠ 0 → c 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k707 a3 hu)
    let p1 := fun hu => k262 a2 hu
    let p2 := of_not_ne (fun hu => k640 hu p1)
    let p3 := fun hu => k750 hu a4
    let p4 := of_not_ne (fun hu => k732 p3 hu a4)
    let p5 := fun hu => k211 hu p4
    let p6 := of_not_ne (fun hu => k584 hu p0 p2 p5 a0)
    let p7 := fun hu => k221 hu p6
    let p8 := fun hu => k298 hu p4
    let p9 := fun hu => k151 hu p6
    let p10 := of_not_ne (fun hu => k48 p9 a0 hu)
    let p11 := fun hu => k334 p10 hu
    let p12 := of_not_ne (fun hu => k73 a3 hu p11)
    let p13 := fun hu => k90 a2 hu
    let p14 := fun hu => k111 hu a2
    let p15 := fun hu => k267 hu p10
    let p16 := of_not_ne (fun hu => k529 p12 p13 p14 hu p15)
    let p17 := fun hu => k209 p16 hu
    let p18 := fun hu => k500 hu p7 p8 p11 p17
    let p19 := fun hu => k165 hu p12
    let p20 := of_not_ne (fun hu => k23 p18 p19 hu)
    let p21 := fun hu => k328 p20 hu
    let p22 := fun hu => k191 p20 hu
    let p23 := of_not_ne (fun hu => k638 p22 hu)
    let p24 := fun hu => k194 hu p23
    let p25 := fun hu => k230 hu a2
    let p26 := fun hu => k342 hu p4
    let p27 := fun hu => k125 hu p12
    let p28 := fun hu => k199 p16 hu
    let p29 := fun hu => k702 hu p26 p27 p28 p3
    let p30 := fun hu => k716 hu
    let p31 := fun hu => k91 a2 hu
    let p32 := fun hu => k388 hu p25 p30 p31
    let p33 := fun hu => k354 hu p29 p26 a1
    let p34 := fun hu => k586 hu p5 p32 a0 a1 p33 a3 p18
    let p35 := fun hu => k237 hu p2
    let p36 := of_not_ne (fun hu => k61 p34 p35 hu)
    let p37 := fun hu => k107 hu p36
    let p38 := of_not_ne (fun hu => k56 p29 hu p37)
    let p39 := fun hu => k261 p36 hu
    let p40 := of_not_ne (fun hu => k77 p25 hu p39)
    let p41 := fun hu => k219 hu p40
    let p42 := of_not_ne (fun hu => k76 hu p41 p32)
    let p43 := fun hu => k329 hu p42
    let p44 := fun hu => k253 hu p36
    let p45 := of_not_ne (fun hu => k51 p43 hu p44)
    let p46 := fun hu => k277 p45 hu
    let p47 := fun hu => k389 hu p32 p43
    let p48 := of_not_ne (fun hu => k60 hu p46 p47)
    let p49 := fun hu => k147 hu p48
    let p50 := of_not_ne (fun hu => k635 p49 hu)
    let p51 := fun hu => k301 p50 hu
    let p52 := fun hu => k392 hu p51 p24
    let p53 := of_not_ne (fun hu => k735 p21 p24 p25 p38 a1 p52 hu)
    let p54 := of_not_ne (fun hu => k82 hu p52 p21)
    k285 p53 p54
  have k752 : c 20 ≠ 2 → c 43 = 0 → c 36 ≠ 0 → c 21 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k751 hu a0 a1 a2 a3)
    let p1 := fun hu => k266 hu p0
    let p2 := fun hu => k49 hu p0
    let p3 := fun hu => k423 hu a0 p1 p2
    let p4 := fun hu => k750 hu a3
    let p5 := of_not_ne (fun hu => k732 p4 hu a3)
    let p6 := fun hu => k342 hu p5
    let p7 := of_not_ne (fun hu => k33 p3 p6 hu)
    let p8 := fun hu => k333 p0 hu
    let p9 := of_not_ne (fun hu => k73 a2 p8 hu)
    let p10 := of_not_ne (fun hu => k744 a1 p9 hu p3)
    k312 p7 p10
  have k753 : c 24 = 1 → c 20 ≠ 0 → c 15 ≠ 0 → c 21 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k750 hu a3
    let p1 := of_not_ne (fun hu => k732 p0 hu a3)
    let p2 := fun hu => k342 hu p1
    let p3 := of_not_ne (fun hu => k450 a0 a1 hu p2)
    let p4 := fun hu => k175 p3 hu
    let p5 := of_not_ne (fun hu => k29 a2 hu p4)
    let p6 := fun hu => k211 hu p1
    let p7 := fun hu => k609 hu a0 a1 p0
    let p8 := of_not_ne (fun hu => k19 hu p6 p7)
    let p9 := fun hu => k135 p8 hu
    let p10 := fun hu => k717 hu
    let p11 := of_not_ne (fun hu => k86 p9 hu p10)
    k171 p5 p11
  have k754 : c 43 = 0 → c 36 ≠ 0 → c 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k752 hu a0 a1 a2)
    let p1 := fun hu => k39 hu p0
    let p2 := fun hu => k111 hu a0
    let p3 := fun hu => k753 hu p1 p2 a2
    let p4 := fun hu => k184 p0 hu
    let p5 := of_not_ne (fun hu => k48 hu p3 p4)
    let p6 := fun hu => k151 p5 hu
    let p7 := of_not_ne (fun hu => k707 a1 hu)
    let p8 := fun hu => k262 a0 hu
    let p9 := of_not_ne (fun hu => k640 hu p8)
    let p10 := fun hu => k750 hu a2
    let p11 := of_not_ne (fun hu => k732 p10 hu a2)
    let p12 := fun hu => k211 hu p11
    k584 p6 p7 p9 p12 p3
  have k755 : c 12 = 2 → c 21 ≠ 0 → c 36 ≠ 0 → c 33 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k304 hu a0
    let p1 := of_not_ne (fun hu => k704 a3 a1 hu p0)
    let p2 := fun hu => k166 a0 hu
    let p3 := of_not_ne (fun hu => k73 a2 hu p2)
    k125 p1 p3
  have k756 : c 20 = 2 → c 26 ≠ 2 → c 49 = 0 → c 33 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k325 hu a0
    let p1 := fun hu => k294 hu a2
    let p2 := of_not_ne (fun hu => k600 a3 hu p0 p1)
    let p3 := fun hu => k293 a0 hu
    k629 a2 a1 p2 p3
  have k757 : c 36 = 1 → c 28 ≠ 2 → c 49 = 0 → c 36 ≠ 0 → c 33 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k165 hu a0
    let p1 := fun hu => k294 hu a2
    let p2 := fun hu => k755 hu p1 a3 a4
    let p3 := of_not_ne (fun hu => k23 hu p0 p2)
    let p4 := fun hu => k641 p3 hu
    let p5 := fun hu => k756 hu p4 a2 a4
    let p6 := fun hu => k326 p3 hu
    let p7 := fun hu => k177 hu a0
    let p8 := fun hu => k357 hu p6 p7 p4
    let p9 := fun hu => k333 hu a0
    let p10 := of_not_ne (fun hu => k595 hu p5 a2 p8 p4 a3 p9)
    let p11 := fun hu => k305 hu p10
    let p12 := fun hu => k65 p10 hu
    let p13 := fun hu => k629 a2 p4 hu p12
    k56 p11 p13 a1
  have k758 : c 20 ≠ 2 → c 36 = 2 → c 28 ≠ 2 → c 43 ≠ 0 → c 36 ≠ 0 → c 18 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k719 hu
    let p1 := of_not_ne (fun hu => k89 a3 hu p0)
    let p2 := fun hu => k263 p1 hu
    let p3 := of_not_ne (fun hu => k640 p2 hu)
    let p4 := of_not_ne (fun hu => k746 a1 a0 hu p3 a4 a2)
    let p5 := fun hu => k112 hu p1
    let p6 := of_not_ne (fun hu => k644 p4 a3 hu p5)
    let p7 := fun hu => k266 hu p4
    let p8 := fun hu => k49 hu p4
    let p9 := fun hu => k423 hu a0 p7 p8
    let p10 := of_not_ne (fun hu => k33 p9 a5 hu)
    k284 p6 p10
  have k759 : c 36 ≠ 0 → c 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k754 hu a0 a1
    let p1 := fun hu => k719 hu
    let p2 := of_not_ne (fun hu => k89 p0 hu p1)
    let p3 := fun hu => k263 p2 hu
    let p4 := of_not_ne (fun hu => k640 p3 hu)
    let p5 := fun hu => k294 hu p4
    let p6 := of_not_ne (fun hu => k40 p5 a1 hu)
    let p7 := fun hu => k320 p6 hu
    let p8 := fun hu => k750 hu a1
    let p9 := of_not_ne (fun hu => k732 p8 hu a1)
    let p10 := fun hu => k757 hu p7 p4 a0 p9
    let p11 := of_not_ne (fun hu => k73 a0 p10 hu)
    let p12 := fun hu => k342 hu p9
    let p13 := of_not_ne (fun hu => k758 hu p11 p7 p0 a0 p12)
    let p14 := fun hu => k325 hu p13
    let p15 := of_not_ne (fun hu => k600 p9 hu p14 p5)
    let p16 := fun hu => k293 p13 hu
    let p17 := of_not_ne (fun hu => k629 p4 hu p15 p16)
    let p18 := fun hu => k241 hu p17
    let p19 := fun hu => k306 p15 hu
    let p20 := fun hu => k755 hu p5 a0 p9
    let p21 := of_not_ne (fun hu => k676 p17 hu p20)
    let p22 := fun hu => k285 hu p21
    k421 p13 p18 p19 p22
  have k760 : c 49 = 0 → c 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k750 hu a1
    let p1 := of_not_ne (fun hu => k732 p0 hu a1)
    let p2 := fun hu => k342 hu p1
    let p3 := fun hu => k262 hu a0
    let p4 := of_not_ne (fun hu => k759 hu a1)
    let p5 := fun hu => k332 hu p4
    let p6 := fun hu => k124 hu p4
    let p7 := of_not_ne (fun hu => k734 p3 hu p5 p6 a1)
    let p8 := fun hu => k284 p7 hu
    let p9 := of_not_ne (fun hu => k33 hu p2 p8)
    let p10 := fun hu => k672 hu a1 p6 p3
    let p11 := fun hu => k673 hu a1 p6
    let p12 := fun hu => k711 hu p10 p11 p5
    let p13 := of_not_ne (fun hu => k423 p9 hu p12 p5)
    let p14 := of_not_ne (fun hu => k756 p13 hu a0 p1)
    let p15 := fun hu => k241 hu p14
    let p16 := fun hu => k294 hu a0
    let p17 := of_not_ne (fun hu => k600 p1 hu p8 p16)
    let p18 := fun hu => k306 p17 hu
    let p19 := fun hu => k176 hu p4
    k421 p13 p15 p18 p19
  have k761 : c 20 = 2 → c 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k759 hu a1)
    let p1 := fun hu => k332 hu p0
    let p2 := fun hu => k184 a0 hu
    let p3 := of_not_ne (fun hu => k48 p1 hu p2)
    let p4 := fun hu => k39 hu a0
    let p5 := of_not_ne (fun hu => k753 p3 p4 hu a1)
    let p6 := fun hu => k760 hu a1
    let p7 := of_not_ne (fun hu => k640 hu p6)
    let p8 := fun hu => k263 hu p7
    let p9 := fun hu => k719 hu
    let p10 := of_not_ne (fun hu => k89 hu p8 p9)
    k111 p5 p10
  have k762 : c 26 = 2 → c 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k760 hu a1
    let p1 := of_not_ne (fun hu => k640 hu p0)
    let p2 := fun hu => k237 hu p1
    let p3 := fun hu => k263 hu p1
    let p4 := fun hu => k719 hu
    let p5 := of_not_ne (fun hu => k89 hu p3 p4)
    let p6 := fun hu => k230 hu p5
    let p7 := fun hu => k716 hu
    let p8 := fun hu => k388 hu p6 p7 p4
    let p9 := of_not_ne (fun hu => k759 hu a1)
    let p10 := fun hu => k176 hu p9
    let p11 := fun hu => k761 hu a1
    let p12 := fun hu => k54 hu a0
    let p13 := fun hu => k540 hu p8 p6 p10 p11 p12
    let p14 := of_not_ne (fun hu => k61 hu p2 p13)
    let p15 := fun hu => k105 hu p14
    let p16 := fun hu => k750 hu a1
    let p17 := of_not_ne (fun hu => k732 p16 hu a1)
    let p18 := fun hu => k342 hu p17
    let p19 := fun hu => k354 hu p15 p18 p11
    k390 p14 a0 p19 p7 p4
  have k763 : c 32 = 1 → c 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k750 hu a1
    let p1 := of_not_ne (fun hu => k732 p0 hu a1)
    let p2 := fun hu => k342 hu p1
    let p3 := fun hu => k761 hu a1
    let p4 := of_not_ne (fun hu => k354 a0 hu p2 p3)
    let p5 := fun hu => k760 hu a1
    let p6 := of_not_ne (fun hu => k640 hu p5)
    let p7 := fun hu => k237 hu p6
    let p8 := fun hu => k263 hu p6
    let p9 := fun hu => k719 hu
    let p10 := of_not_ne (fun hu => k89 hu p8 p9)
    let p11 := fun hu => k230 hu p10
    let p12 := fun hu => k292 hu a0
    let p13 := of_not_ne (fun hu => k37 hu p12 p3)
    let p14 := fun hu => k141 p13 hu
    let p15 := of_not_ne (fun hu => k740 p4 p7 p11 hu p14)
    let p16 := fun hu => k83 hu p15
    let p17 := fun hu => k286 hu p15
    let p18 := fun hu => k762 hu a1
    let p19 := fun hu => k357 hu p16 p17 p18
    let p20 := fun hu => k117 hu a0
    let p21 := fun hu => k64 hu a0
    let p22 := fun hu => k359 hu p17 p3 p21
    k14 p19 p20 p22
  have k764 : c 21 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k759 hu a0)
    let p1 := fun hu => k176 hu p0
    let p2 := fun hu => k74 p0 hu
    let p3 := fun hu => k760 hu a0
    let p4 := of_not_ne (fun hu => k640 hu p3)
    let p5 := fun hu => k263 hu p4
    let p6 := fun hu => k719 hu
    let p7 := of_not_ne (fun hu => k89 hu p5 p6)
    let p8 := fun hu => k230 hu p7
    let p9 := fun hu => k763 hu a0
    let p10 := fun hu => k237 hu p4
    let p11 := fun hu => k761 hu a0
    let p12 := fun hu => k736 hu p8 p9 p10 p11 p1
    let p13 := fun hu => k762 hu a0
    let p14 := fun hu => k380 hu p1 p9 p11
    let p15 := of_not_ne (fun hu => k14 p12 hu p14)
    let p16 := fun hu => k228 p15 hu
    let p17 := of_not_ne (fun hu => k474 p1 hu p2 p12 p13 p9 p16 p11)
    let p18 := fun hu => k191 p17 hu
    let p19 := of_not_ne (fun hu => k379 p15 p1 hu p13)
    let p20 := of_not_ne (fun hu => k392 p19 p13 hu)
    let p21 := fun hu => k194 p20 hu
    k638 p18 p21
  have k765 : c 21 = 2 → False := fun a0 =>
    let p0 := fun hu => k43 hu a0
    k764 p0
  have k766 : c 33 = 1 → False := fun a0 =>
    let p0 := fun hu => k99 hu a0
    k764 p0
  have k767 : c 0 = 1 → False := fun a0 =>
    let p0 := fun hu => k208 a0 hu
    k764 p0
  have k768 : c 49 = 1 → False := fun a0 =>
    let p0 := fun hu => k295 hu a0
    k764 p0
  have k769 : c 28 = 1 → False := fun a0 =>
    let p0 := fun hu => k319 hu a0
    k764 p0
  have k770 : c 49 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k640 hu a0)
    k768 p0
  have k771 : c 43 = 0 → False := fun a0 =>
    let p0 := fun hu => k262 a0 hu
    let p1 := of_not_ne (fun hu => k640 hu p0)
    k768 p1
  have k772 : c 43 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k771 hu
    let p1 := fun hu => k719 hu
    k89 p0 a0 p1
  have k773 : c 15 = 1 → False := fun a0 =>
    let p0 := fun hu => k112 a0 hu
    k772 p0
  have k774 : c 28 = 0 → c 18 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k771 hu
    let p1 := fun hu => k58 a0 hu
    let p2 := fun hu => k766 hu
    let p3 := fun hu => k310 hu a0
    let p4 := of_not_ne (fun hu => k33 p3 a1 hu)
    let p5 := fun hu => k343 p4 hu
    let p6 := of_not_ne (fun hu => k66 hu p2 p5)
    let p7 := of_not_ne (fun hu => k749 p0 hu p1 p6)
    let p8 := fun hu => k297 hu p6
    let p9 := fun hu => k748 hu p6
    let p10 := fun hu => k767 hu
    k373 p7 p8 p9 p10
  have k775 : c 40 = 1 → c 12 ≠ 0 → c 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k327 hu a0
    let p1 := of_not_ne (fun hu => k23 a1 p0 hu)
    let p2 := fun hu => k191 p1 hu
    let p3 := of_not_ne (fun hu => k392 a0 a2 hu)
    let p4 := fun hu => k194 p3 hu
    k638 p2 p4
  have k776 : c 34 ≠ 0 → c 8 ≠ 0 → c 32 ≠ 1 → c 40 ≠ 1 → c 26 ≠ 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k379 hu a0 a3 a4
    let p1 := fun hu => k380 hu a0 a2 a5
    k14 a1 p0 p1
  have k777 : c 34 = 0 → c 40 ≠ 1 → c 12 ≠ 0 → c 33 ≠ 0 → c 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k176 a0 hu
    let p1 := fun hu => k767 hu
    let p2 := fun hu => k765 hu
    let p3 := fun hu => k384 hu a3 p0 p1 p2
    let p4 := fun hu => k285 a0 hu
    let p5 := of_not_ne (fun hu => k82 p4 a1 hu)
    let p6 := fun hu => k328 hu p5
    k23 a2 p3 p6
  have k778 : c 18 ≠ 1 → c 26 ≠ 2 → c 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k774 hu a0
    let p1 := fun hu => k354 hu p0 a0 a2
    let p2 := fun hu => k769 hu
    let p3 := of_not_ne (fun hu => k56 p0 p2 hu)
    let p4 := fun hu => k307 p3 hu
    let p5 := of_not_ne (fun hu => k63 hu p1 p4)
    let p6 := fun hu => k116 hu p5
    let p7 := fun hu => k312 hu p3
    let p8 := of_not_ne (fun hu => k33 hu a0 p7)
    let p9 := fun hu => k341 p8 hu
    let p10 := fun hu => k766 hu
    let p11 := of_not_ne (fun hu => k66 p9 p10 hu)
    let p12 := fun hu => k282 hu p8
    let p13 := fun hu => k771 hu
    let p14 := fun hu => k599 p11 p12 hu p13
    let p15 := fun hu => k775 hu p14 a1
    let p16 := of_not_ne (fun hu => k776 hu p6 p1 p15 a1 a2)
    k777 p16 p15 p14 p9 p7
  have k779 : c 2 ≠ 0 → c 10 ≠ 2 → c 12 ≠ 0 → c 18 = 1 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k772 hu)
    let p1 := fun hu => k283 hu a3
    let p2 := of_not_ne (fun hu => k5 a0 p1 hu)
    let p3 := of_not_ne (fun hu => k398 a3 a0 a4 hu)
    let p4 := fun hu => k49 hu p3
    let p5 := fun hu => k765 hu
    let p6 := of_not_ne (fun hu => k570 p0 p2 p4 p5 hu)
    let p7 := fun hu => k333 p3 hu
    k668 p6 p7 a2 a1
  have k780 : c 11 ≠ 0 → c 33 ≠ 0 → c 11 ≠ 2 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k19 a0 hu a2)
    let p1 := fun hu => k280 p0 hu
    let p2 := of_not_ne (fun hu => k671 p1 a0 hu)
    let p3 := fun hu => k765 hu
    let p4 := fun hu => k610 a0 a2 p2 hu p3
    k614 a2 a0 p2 a3 p4 p3 a1
  have k781 : c 33 = 2 → c 12 ≠ 0 → c 18 = 1 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k299 hu a0
    let p1 := of_not_ne (fun hu => k779 hu p0 a1 a2 a3)
    let p2 := fun hu => k68 hu a0
    let p3 := fun hu => k212 hu a0
    let p4 := of_not_ne (fun hu => k780 hu p2 p3 a1)
    k121 p1 p4
  have k782 : c 33 = 0 → c 26 ≠ 2 → c 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k778 hu a1 a2)
    let p1 := fun hu => k324 p0 hu
    let p2 := of_not_ne (fun hu => k37 hu p1 a2)
    let p3 := fun hu => k291 p2 hu
    let p4 := fun hu => k297 hu a0
    let p5 := fun hu => k748 hu a0
    let p6 := fun hu => k767 hu
    let p7 := fun hu => k373 hu p4 p5 p6
    let p8 := fun hu => k771 hu
    let p9 := fun hu => k717 hu
    let p10 := fun hu => k210 hu a0
    let p11 := fun hu => k773 hu
    let p12 := fun hu => k370 hu p9 p10 p11
    let p13 := fun hu => k644 hu p8 p12 p11
    let p14 := fun hu => k363 hu a2 p7 p13
    let p15 := fun hu => k364 hu p14 p7 p5 a1
    let p16 := fun hu => k769 hu
    let p17 := of_not_ne (fun hu => k749 p8 p7 hu a0)
    let p18 := fun hu => k107 p17 hu
    k365 p3 p15 a2 p7 p16 a1 p13 p18
  have k783 : c 26 ≠ 2 → c 20 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k778 hu a0 a1)
    let p1 := fun hu => k324 p0 hu
    let p2 := of_not_ne (fun hu => k37 hu p1 a1)
    let p3 := fun hu => k291 p2 hu
    let p4 := fun hu => k782 hu a0 a1
    let p5 := fun hu => k766 hu
    let p6 := of_not_ne (fun hu => k66 p4 p5 hu)
    let p7 := of_not_ne (fun hu => k781 p6 hu p0 a1)
    let p8 := fun hu => k24 p7 hu
    let p9 := fun hu => k771 hu
    let p10 := of_not_ne (fun hu => k599 p6 hu p7 p9)
    let p11 := fun hu => k7 p10 hu
    let p12 := fun hu => k773 hu
    let p13 := fun hu => k644 hu p9 p11 p12
    let p14 := of_not_ne (fun hu => k770 hu)
    let p15 := fun hu => k164 p7 hu
    let p16 := fun hu => k189 p7 hu
    let p17 := of_not_ne (fun hu => k638 hu p16)
    let p18 := fun hu => k188 hu p17
    let p19 := of_not_ne (fun hu => k747 hu p3 p8 a1 p13 p14 p15 p18)
    let p20 := fun hu => k326 p7 hu
    let p21 := of_not_ne (fun hu => k357 p19 p20 hu a0)
    k363 p21 a1 p15 p13
  have k784 : c 18 ≠ 1 → c 20 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k774 hu a0
    let p1 := fun hu => k354 hu p0 a0 a1
    let p2 := fun hu => k769 hu
    let p3 := of_not_ne (fun hu => k56 p0 p2 hu)
    let p4 := fun hu => k307 p3 hu
    let p5 := of_not_ne (fun hu => k63 hu p1 p4)
    let p6 := fun hu => k116 hu p5
    let p7 := of_not_ne (fun hu => k783 hu a1)
    let p8 := fun hu => k241 hu p7
    let p9 := of_not_ne (fun hu => k14 p6 hu p8)
    let p10 := fun hu => k301 hu p7
    let p11 := of_not_ne (fun hu => k635 hu p10)
    let p12 := fun hu => k147 p11 hu
    let p13 := of_not_ne (fun hu => k764 hu)
    let p14 := of_not_ne (fun hu => k553 p13 hu p1 p0)
    let p15 := fun hu => k278 p14 hu
    let p16 := of_not_ne (fun hu => k60 p12 hu p15)
    k139 p9 p16
  have k785 : c 20 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k766 hu
    let p1 := of_not_ne (fun hu => k783 hu a0)
    let p2 := fun hu => k641 hu p1
    let p3 := of_not_ne (fun hu => k784 hu a0)
    let p4 := fun hu => k781 hu p2 p3 a0
    let p5 := of_not_ne (fun hu => k66 hu p0 p4)
    let p6 := fun hu => k297 hu p5
    let p7 := fun hu => k748 hu p5
    let p8 := fun hu => k767 hu
    let p9 := fun hu => k373 hu p6 p7 p8
    let p10 := of_not_ne (fun hu => k23 p2 hu p7)
    let p11 := fun hu => k165 p10 hu
    let p12 := fun hu => k324 p3 hu
    let p13 := of_not_ne (fun hu => k37 hu p12 a0)
    let p14 := fun hu => k182 p13 hu
    let p15 := fun hu => k771 hu
    let p16 := fun hu => k717 hu
    let p17 := fun hu => k210 hu p5
    let p18 := fun hu => k773 hu
    let p19 := fun hu => k370 hu p16 p17 p18
    let p20 := fun hu => k644 hu p15 p19 p18
    let p21 := of_not_ne (fun hu => k48 p14 p20 hu)
    let p22 := fun hu => k334 p21 hu
    k73 p9 p11 p22
  have k786 : c 24 = 2 → False := fun a0 =>
    let p0 := fun hu => k184 hu a0
    k785 p0
  have k787 : c 33 = 0 → False := fun a0 =>
    let p0 := fun hu => k720 hu
    let p1 := of_not_ne (fun hu => k785 hu)
    let p2 := fun hu => k717 hu
    let p3 := fun hu => k210 hu a0
    let p4 := fun hu => k403 hu p2 p3 p0
    let p5 := fun hu => k771 hu
    let p6 := of_not_ne (fun hu => k598 a0 hu p0 p1 p4 p5)
    let p7 := fun hu => k773 hu
    let p8 := fun hu => k370 hu p2 p3 p7
    k644 p6 p5 p8 p7
  have k788 : c 33 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k787 hu
    let p1 := fun hu => k766 hu
    k66 p0 p1 a0
  have k789 : c 12 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k714 hu)
    let p1 := fun hu => k765 hu
    let p2 := of_not_ne (fun hu => k785 hu)
    let p3 := fun hu => k787 hu
    k615 p0 a0 p1 p2 p3
  have k790 : c 2 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k788 hu)
    let p1 := of_not_ne (fun hu => k789 hu)
    let p2 := fun hu => k771 hu
    k599 p0 a0 p1 p2
  have k791 : c 2 = 2 → False := fun a0 =>
    let p0 := fun hu => k7 hu a0
    k790 p0
  have k792 : c 24 = 0 → False := fun a0 =>
    let p0 := fun hu => k265 hu a0
    k790 p0
  have k793 : c 24 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k792 hu
    let p1 := fun hu => k786 hu
    k48 p0 a0 p1
  have k794 : False := 
    let p0 := of_not_ne (fun hu => k793 hu)
    let p1 := fun hu => k771 hu
    let p2 := fun hu => k791 hu
    let p3 := fun hu => k773 hu
    k644 p0 p1 p2 p3
  exact k794
