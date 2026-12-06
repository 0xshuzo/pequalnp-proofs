import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27608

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

end PEqualNP.Outside.L_lib_27608

open PEqualNP.Outside.L_lib_27608 in
theorem PEqualNP.Outside.L_lib_27608 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 19), (0, 21), (0, 46), (1, 7), (1, 11), (1, 26), (1, 42), (2, 33), (2, 41), (2, 46), (3, 7), (3, 19), (3, 21), (3, 26), (4, 28), (4, 30), (4, 38), (4, 44), (5, 22), (5, 29), (5, 30), (6, 43), (6, 46), (6, 48), (7, 14), (7, 18), (8, 28), (8, 29), (8, 30), (9, 41), (9, 43), (9, 46), (10, 23), (10, 24), (10, 43), (10, 48), (11, 18), (11, 33), (11, 41), (12, 15), (12, 17), (12, 25), (12, 49), (13, 22), (13, 32), (13, 35), (13, 47), (14, 19), (14, 23), (14, 48), (15, 33), (15, 46), (16, 22), (16, 29), (16, 32), (17, 18), (17, 20), (17, 33), (18, 22), (18, 30), (18, 47), (19, 34), (20, 23), (20, 24), (20, 25), (21, 25), (21, 49), (23, 44), (24, 26), (24, 42), (25, 26), (27, 28), (27, 29), (27, 39), (28, 45), (29, 31), (29, 35), (29, 36), (29, 37), (29, 38), (29, 44), (29, 47), (31, 32), (31, 40), (32, 50), (34, 46), (34, 48), (35, 50), (36, 40), (36, 45), (37, 39), (37, 50), (38, 45), (39, 40), (39, 45), (40, 50), (41, 42), (42, 43), (46, 49)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 5) (col0 29) (col0 n)
  have h : ∀ e ∈ [(0, 19), (0, 21), (0, 46), (1, 7), (1, 11), (1, 26), (1, 42), (2, 33), (2, 41), (2, 46), (3, 7), (3, 19), (3, 21), (3, 26), (4, 28), (4, 30), (4, 38), (4, 44), (5, 22), (5, 29), (5, 30), (6, 43), (6, 46), (6, 48), (7, 14), (7, 18), (8, 28), (8, 29), (8, 30), (9, 41), (9, 43), (9, 46), (10, 23), (10, 24), (10, 43), (10, 48), (11, 18), (11, 33), (11, 41), (12, 15), (12, 17), (12, 25), (12, 49), (13, 22), (13, 32), (13, 35), (13, 47), (14, 19), (14, 23), (14, 48), (15, 33), (15, 46), (16, 22), (16, 29), (16, 32), (17, 18), (17, 20), (17, 33), (18, 22), (18, 30), (18, 47), (19, 34), (20, 23), (20, 24), (20, 25), (21, 25), (21, 49), (23, 44), (24, 26), (24, 42), (25, 26), (27, 28), (27, 29), (27, 39), (28, 45), (29, 31), (29, 35), (29, 36), (29, 37), (29, 38), (29, 44), (29, 47), (31, 32), (31, 40), (32, 50), (34, 46), (34, 48), (35, 50), (36, 40), (36, 45), (37, 39), (37, 50), (38, 45), (39, 40), (39, 45), (40, 50), (41, 42), (42, 43), (46, 49)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 5) (col0 29) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 5 = 0 := perm_left (col0 5) (col0 29)
  have cv0 : c 29 = 1 := perm_right (col0 5) (col0 29) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨e96, h⟩ := peel h
  have ⟨e97, h⟩ := peel h
  have e98 := (peel h).1
  have k0 : c 5 ≠ 0 → False := fun h => h cu0
  have k1 : c 29 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 1 = 0 → c 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k5 : c 1 = 0 → c 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k6 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k7 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k8 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k9 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k10 : c 3 = 0 → c 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k11 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k12 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 7 = 0 → c 7 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k15 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k16 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k17 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k18 : c 9 = 0 → c 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k19 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k20 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k21 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k22 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k23 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k24 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k25 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k27 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k28 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k29 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k30 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k31 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k32 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k33 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k34 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k35 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k36 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k38 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k39 : c 19 = 0 → c 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k40 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k41 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k42 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k43 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k44 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k45 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k46 : c 23 = 0 → c 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k47 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k48 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k49 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k50 : c 24 = 1 → c 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k51 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k52 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k54 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k55 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k56 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k57 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k58 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k59 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k60 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k61 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k62 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k63 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k64 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k65 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k66 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k67 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k68 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k69 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k70 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k71 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k72 : c 41 = 0 → c 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k73 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k74 : c 41 = 1 → c 41 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k75 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k76 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k77 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k78 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k79 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k80 : c 43 = 0 → c 43 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k81 : c 43 = 1 → c 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k82 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k83 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k84 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k85 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k86 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k87 : c 48 = 0 → c 48 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k88 : c 48 = 1 → c 48 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k89 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k90 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k91 : c 0 = 0 → c 19 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k92 : c 0 = 1 → c 19 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k93 : c 0 = 2 → c 19 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k94 : c 0 = 0 → c 21 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k95 : c 0 = 1 → c 21 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k96 : c 0 = 2 → c 21 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k97 : c 0 = 0 → c 46 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k98 : c 0 = 1 → c 46 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k99 : c 0 = 2 → c 46 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k100 : c 1 = 0 → c 7 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k101 : c 1 = 1 → c 7 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k102 : c 1 = 2 → c 7 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k103 : c 1 = 0 → c 11 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k104 : c 1 = 1 → c 11 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k105 : c 1 = 2 → c 11 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k106 : c 1 = 0 → c 26 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k107 : c 1 = 1 → c 26 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k108 : c 1 = 2 → c 26 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k109 : c 1 = 0 → c 42 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k110 : c 1 = 1 → c 42 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k111 : c 1 = 2 → c 42 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k112 : c 2 = 0 → c 33 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k113 : c 2 = 1 → c 33 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k114 : c 2 = 2 → c 33 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k115 : c 2 = 0 → c 41 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k116 : c 2 = 1 → c 41 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k117 : c 2 = 2 → c 41 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k118 : c 2 = 0 → c 46 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k119 : c 2 = 1 → c 46 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k120 : c 2 = 2 → c 46 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k121 : c 3 = 0 → c 7 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k122 : c 3 = 1 → c 7 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k123 : c 3 = 2 → c 7 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k124 : c 3 = 0 → c 19 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k125 : c 3 = 1 → c 19 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k126 : c 3 = 2 → c 19 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k127 : c 3 = 0 → c 21 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k128 : c 3 = 1 → c 21 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k129 : c 3 = 2 → c 21 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k130 : c 3 = 0 → c 26 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k131 : c 3 = 1 → c 26 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k132 : c 3 = 2 → c 26 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k133 : c 4 = 0 → c 28 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k134 : c 4 = 1 → c 28 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k135 : c 4 = 2 → c 28 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k136 : c 4 = 1 → c 30 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k137 : c 4 = 2 → c 30 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k138 : c 4 = 0 → c 38 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k139 : c 4 = 2 → c 38 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k140 : c 4 = 0 → c 44 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k141 : c 4 = 2 → c 44 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k142 : c 5 = 0 → c 22 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k143 : c 5 = 0 → c 30 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k144 : c 6 = 0 → c 43 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k145 : c 6 = 1 → c 43 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k146 : c 6 = 2 → c 43 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k147 : c 6 = 0 → c 46 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k148 : c 6 = 1 → c 46 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k149 : c 6 = 2 → c 46 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k150 : c 6 = 0 → c 48 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k151 : c 6 = 1 → c 48 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k152 : c 6 = 2 → c 48 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k153 : c 7 = 0 → c 14 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k154 : c 7 = 1 → c 14 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k155 : c 7 = 2 → c 14 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k156 : c 7 = 0 → c 18 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k157 : c 7 = 1 → c 18 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k158 : c 7 = 2 → c 18 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k159 : c 8 = 0 → c 28 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k160 : c 8 = 1 → c 29 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k161 : c 8 = 2 → c 30 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k162 : c 9 = 0 → c 41 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k163 : c 9 = 1 → c 41 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k164 : c 9 = 2 → c 41 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k165 : c 9 = 0 → c 43 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k166 : c 9 = 1 → c 43 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k167 : c 9 = 2 → c 43 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k168 : c 9 = 0 → c 46 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k169 : c 9 = 1 → c 46 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k170 : c 9 = 2 → c 46 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k171 : c 10 = 0 → c 23 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k172 : c 10 = 1 → c 23 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k173 : c 10 = 2 → c 23 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k174 : c 10 = 0 → c 24 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k175 : c 10 = 1 → c 24 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k176 : c 10 = 2 → c 24 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k177 : c 10 = 0 → c 43 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k178 : c 10 = 1 → c 43 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k179 : c 10 = 2 → c 43 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k180 : c 10 = 0 → c 48 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k181 : c 10 = 1 → c 48 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k182 : c 10 = 2 → c 48 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k183 : c 11 = 0 → c 18 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k184 : c 11 = 2 → c 18 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k185 : c 11 = 0 → c 33 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k186 : c 11 = 1 → c 33 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k187 : c 11 = 2 → c 33 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k188 : c 11 = 0 → c 41 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k189 : c 11 = 1 → c 41 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k190 : c 11 = 2 → c 41 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k191 : c 12 = 0 → c 15 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k192 : c 12 = 1 → c 15 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k193 : c 12 = 2 → c 15 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k194 : c 12 = 0 → c 17 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k195 : c 12 = 1 → c 17 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k196 : c 12 = 2 → c 17 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k197 : c 12 = 0 → c 25 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k198 : c 12 = 1 → c 25 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k199 : c 12 = 2 → c 25 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k200 : c 12 = 0 → c 49 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k201 : c 12 = 1 → c 49 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k202 : c 12 = 2 → c 49 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k203 : c 13 = 1 → c 22 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k204 : c 13 = 2 → c 22 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k205 : c 13 = 0 → c 32 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k206 : c 13 = 1 → c 32 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k207 : c 13 = 2 → c 32 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k208 : c 13 = 0 → c 35 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k209 : c 13 = 2 → c 35 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k210 : c 13 = 0 → c 47 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k211 : c 13 = 2 → c 47 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k212 : c 14 = 0 → c 19 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k213 : c 14 = 1 → c 19 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k214 : c 14 = 2 → c 19 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k215 : c 14 = 0 → c 23 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k216 : c 14 = 1 → c 23 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k217 : c 14 = 2 → c 23 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k218 : c 14 = 0 → c 48 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k219 : c 14 = 1 → c 48 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k220 : c 14 = 2 → c 48 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k221 : c 15 = 0 → c 33 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k222 : c 15 = 1 → c 33 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k223 : c 15 = 2 → c 33 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k224 : c 15 = 0 → c 46 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k225 : c 15 = 1 → c 46 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k226 : c 15 = 2 → c 46 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k227 : c 16 = 2 → c 22 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k228 : c 16 = 1 → c 29 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k229 : c 16 = 0 → c 32 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k230 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k231 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k232 : c 17 = 0 → c 20 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k233 : c 17 = 1 → c 20 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k234 : c 17 = 2 → c 20 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k235 : c 17 = 0 → c 33 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k236 : c 17 = 1 → c 33 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k237 : c 17 = 2 → c 33 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k238 : c 18 = 1 → c 22 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k239 : c 18 = 2 → c 22 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k240 : c 18 = 1 → c 30 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k241 : c 18 = 2 → c 30 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k242 : c 18 = 0 → c 47 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k243 : c 18 = 2 → c 47 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k244 : c 19 = 0 → c 34 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k245 : c 19 = 1 → c 34 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k246 : c 19 = 2 → c 34 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k247 : c 20 = 0 → c 23 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k248 : c 20 = 1 → c 23 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k249 : c 20 = 2 → c 23 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k250 : c 20 = 0 → c 24 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k251 : c 20 = 1 → c 24 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k252 : c 20 = 2 → c 24 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k253 : c 20 = 0 → c 25 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k254 : c 20 = 1 → c 25 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k255 : c 20 = 2 → c 25 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k256 : c 21 = 0 → c 25 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k257 : c 21 = 1 → c 25 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k258 : c 21 = 2 → c 25 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k259 : c 21 = 0 → c 49 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k260 : c 21 = 1 → c 49 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k261 : c 21 = 2 → c 49 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k262 : c 23 = 0 → c 44 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k263 : c 23 = 2 → c 44 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k264 : c 24 = 0 → c 26 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k265 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k266 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k267 : c 24 = 0 → c 42 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k268 : c 24 = 1 → c 42 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k269 : c 24 = 2 → c 42 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k270 : c 25 = 0 → c 26 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k271 : c 25 = 1 → c 26 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k272 : c 25 = 2 → c 26 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k273 : c 27 = 0 → c 28 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k274 : c 27 = 2 → c 28 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k275 : c 27 = 1 → c 29 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k276 : c 27 = 0 → c 39 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k277 : c 27 = 2 → c 39 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k278 : c 28 = 1 → c 45 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k279 : c 28 = 2 → c 45 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k280 : c 29 = 1 → c 31 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k281 : c 29 = 1 → c 35 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k282 : c 29 = 1 → c 36 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k283 : c 29 = 1 → c 37 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k284 : c 29 = 1 → c 38 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k285 : c 29 = 1 → c 44 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k286 : c 29 = 1 → c 47 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k287 : c 31 = 0 → c 32 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k288 : c 31 = 2 → c 32 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k289 : c 31 = 0 → c 40 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k290 : c 31 = 2 → c 40 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k291 : c 32 = 1 → c 50 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k292 : c 32 = 2 → c 50 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k293 : c 34 = 0 → c 46 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k294 : c 34 = 1 → c 46 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k295 : c 34 = 2 → c 46 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k296 : c 34 = 0 → c 48 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k297 : c 34 = 1 → c 48 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k298 : c 34 = 2 → c 48 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k299 : c 35 = 0 → c 50 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k300 : c 35 = 2 → c 50 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k301 : c 36 = 0 → c 40 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k302 : c 36 = 2 → c 40 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k303 : c 36 = 0 → c 45 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k304 : c 36 = 2 → c 45 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k305 : c 37 = 0 → c 39 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k306 : c 37 = 2 → c 39 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k307 : c 37 = 0 → c 50 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k308 : c 37 = 2 → c 50 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k309 : c 38 = 0 → c 45 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k310 : c 38 = 2 → c 45 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k311 : c 39 = 0 → c 40 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k312 : c 39 = 1 → c 40 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k313 : c 39 = 2 → c 40 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k314 : c 39 = 0 → c 45 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k315 : c 39 = 1 → c 45 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k316 : c 39 = 2 → c 45 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k317 : c 40 = 0 → c 50 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k318 : c 40 = 1 → c 50 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k319 : c 40 = 2 → c 50 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k320 : c 41 = 0 → c 42 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k321 : c 41 = 1 → c 42 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k322 : c 41 = 2 → c 42 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k323 : c 42 = 0 → c 43 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k324 : c 42 = 1 → c 43 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k325 : c 42 = 2 → c 43 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k326 : c 46 = 0 → c 49 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k327 : c 46 = 1 → c 49 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k328 : c 46 = 2 → c 49 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k329 : c 22 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k142 p0 a0
  have k330 : c 30 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k143 p0 a0
  have k331 : c 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k160 a0 p0
  have k332 : c 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k228 a0 p0
  have k333 : c 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k275 a0 p0
  have k334 : c 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k280 p0 a0
  have k335 : c 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k281 p0 a0
  have k336 : c 36 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k282 p0 a0
  have k337 : c 37 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k283 p0 a0
  have k338 : c 38 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k284 p0 a0
  have k339 : c 44 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k285 p0 a0
  have k340 : c 47 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k286 p0 a0
  have k341 : c 13 = 1 → c 32 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k206 a0 hu
    let p1 := of_not_ne (fun hu => k59 hu p0 a1)
    let p2 := fun hu => k229 hu p1
    let p3 := fun hu => k332 hu
    let p4 := fun hu => k329 hu
    let p5 := fun hu => k203 a0 hu
    let p6 := of_not_ne (fun hu => k44 p4 p5 hu)
    let p7 := fun hu => k227 hu p6
    k34 p2 p3 p7
  have k342 : c 45 = 2 → c 50 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k337 hu
    let p1 := fun hu => k308 hu a1
    let p2 := of_not_ne (fun hu => k67 hu p0 p1)
    let p3 := fun hu => k305 p2 hu
    let p4 := fun hu => k316 hu a0
    let p5 := of_not_ne (fun hu => k69 p3 hu p4)
    let p6 := fun hu => k336 hu
    let p7 := fun hu => k304 hu a0
    let p8 := of_not_ne (fun hu => k66 hu p6 p7)
    let p9 := fun hu => k301 p8 hu
    let p10 := fun hu => k319 hu a1
    let p11 := of_not_ne (fun hu => k70 p9 hu p10)
    k312 p5 p11
  have k343 : c 26 = 2 → c 42 = 1 → c 23 ≠ 2 → c 48 = 2 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k110 hu a1
    let p1 := fun hu => k108 hu a0
    let p2 := of_not_ne (fun hu => k3 hu p0 p1)
    let p3 := fun hu => k100 p2 hu
    let p4 := of_not_ne (fun hu => k13 p3 hu a4)
    let p5 := fun hu => k154 p4 hu
    let p6 := fun hu => k220 hu a3
    let p7 := of_not_ne (fun hu => k28 hu p5 p6)
    let p8 := fun hu => k268 hu a1
    let p9 := fun hu => k266 hu a0
    let p10 := of_not_ne (fun hu => k48 hu p8 p9)
    let p11 := fun hu => k174 hu p10
    let p12 := fun hu => k182 hu a3
    let p13 := of_not_ne (fun hu => k19 p11 hu p12)
    let p14 := fun hu => k172 p13 hu
    let p15 := of_not_ne (fun hu => k45 hu p14 a2)
    k215 p7 p15
  have k344 : c 24 = 0 → c 26 ≠ 2 → c 23 ≠ 2 → c 19 ≠ 0 → c 48 = 2 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k174 hu a0
    let p1 := fun hu => k182 hu a4
    let p2 := of_not_ne (fun hu => k19 p0 hu p1)
    let p3 := fun hu => k172 p2 hu
    let p4 := of_not_ne (fun hu => k45 hu p3 a2)
    let p5 := fun hu => k215 hu p4
    let p6 := fun hu => k220 hu a4
    let p7 := of_not_ne (fun hu => k28 p5 hu p6)
    let p8 := fun hu => k154 hu p7
    let p9 := of_not_ne (fun hu => k13 hu p8 a5)
    let p10 := fun hu => k121 hu p9
    let p11 := fun hu => k264 a0 hu
    let p12 := of_not_ne (fun hu => k53 p11 hu a1)
    let p13 := fun hu => k131 hu p12
    let p14 := fun hu => k213 p7 hu
    let p15 := of_not_ne (fun hu => k38 a3 p14 hu)
    let p16 := fun hu => k126 hu p15
    k9 p10 p13 p16
  have k345 : c 14 = 1 → c 19 ≠ 0 → c 0 ≠ 1 → c 21 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k213 a0 hu
    let p1 := of_not_ne (fun hu => k38 a1 p0 hu)
    let p2 := fun hu => k93 hu p1
    let p3 := of_not_ne (fun hu => k2 hu a2 p2)
    let p4 := fun hu => k94 p3 hu
    let p5 := fun hu => k154 hu a0
    let p6 := of_not_ne (fun hu => k13 hu p5 a4)
    let p7 := fun hu => k121 hu p6
    let p8 := fun hu => k126 hu p1
    let p9 := of_not_ne (fun hu => k9 p7 hu p8)
    let p10 := fun hu => k128 p9 hu
    k42 p4 p10 a3
  have k346 : c 42 = 1 → c 41 ≠ 0 → c 20 ≠ 1 → c 23 ≠ 2 → c 46 = 1 → c 48 = 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k158 hu a7
    let p1 := fun hu => k343 hu a0 a3 a5 p0
    let p2 := fun hu => k294 hu a4
    let p3 := fun hu => k298 hu a5
    let p4 := of_not_ne (fun hu => k64 hu p2 p3)
    let p5 := fun hu => k244 hu p4
    let p6 := fun hu => k344 hu p1 a3 p5 a5 p0
    let p7 := fun hu => k268 hu a0
    let p8 := of_not_ne (fun hu => k48 p6 p7 hu)
    let p9 := fun hu => k252 hu p8
    let p10 := of_not_ne (fun hu => k40 hu a2 p9)
    let p11 := fun hu => k232 hu p10
    let p12 := fun hu => k231 hu a7
    let p13 := of_not_ne (fun hu => k35 p11 hu p12)
    let p14 := fun hu => k195 hu p13
    let p15 := of_not_ne (fun hu => k23 hu p14 a6)
    let p16 := fun hu => k191 p15 hu
    let p17 := fun hu => k225 hu a4
    let p18 := fun hu => k119 hu a4
    let p19 := fun hu => k321 hu a0
    let p20 := of_not_ne (fun hu => k71 a1 p19 hu)
    let p21 := fun hu => k117 hu p20
    let p22 := of_not_ne (fun hu => k7 hu p18 p21)
    let p23 := fun hu => k112 p22 hu
    let p24 := fun hu => k236 p13 hu
    let p25 := of_not_ne (fun hu => k61 p23 p24 hu)
    let p26 := fun hu => k223 hu p25
    k31 p16 p17 p26
  have k347 : c 33 = 0 → c 41 ≠ 0 → c 2 ≠ 1 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k185 hu a0
    let p1 := of_not_ne (fun hu => k21 p0 hu a3)
    let p2 := fun hu => k189 p1 hu
    let p3 := fun hu => k112 hu a0
    let p4 := of_not_ne (fun hu => k7 p3 a2 hu)
    let p5 := fun hu => k117 p4 hu
    k71 a1 p2 p5
  have k348 : c 17 = 0 → c 26 ≠ 2 → c 24 ≠ 0 → c 20 ≠ 1 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k194 hu a0
    let p1 := of_not_ne (fun hu => k23 p0 hu a4)
    let p2 := fun hu => k198 p1 hu
    let p3 := fun hu => k232 a0 hu
    let p4 := of_not_ne (fun hu => k40 p3 a3 hu)
    let p5 := fun hu => k255 p4 hu
    let p6 := of_not_ne (fun hu => k51 hu p2 p5)
    let p7 := fun hu => k270 p6 hu
    let p8 := fun hu => k252 p4 hu
    let p9 := of_not_ne (fun hu => k48 a2 hu p8)
    let p10 := fun hu => k265 p9 hu
    k53 p7 p10 a1
  have k349 : c 43 = 2 → c 24 ≠ 0 → c 20 ≠ 1 → c 23 ≠ 2 → c 1 ≠ 1 → c 46 = 1 → c 48 = 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k169 hu a5
    let p1 := fun hu => k167 hu a0
    let p2 := of_not_ne (fun hu => k17 hu p0 p1)
    let p3 := fun hu => k162 p2 hu
    let p4 := fun hu => k346 hu p3 a2 a3 a5 a6 a7 a8
    let p5 := fun hu => k325 hu a0
    let p6 := of_not_ne (fun hu => k75 hu p4 p5)
    let p7 := fun hu => k109 hu p6
    let p8 := of_not_ne (fun hu => k3 p7 a4 hu)
    let p9 := fun hu => k108 p8 hu
    let p10 := fun hu => k348 hu p9 a1 a2 a7
    let p11 := fun hu => k231 hu a8
    let p12 := of_not_ne (fun hu => k35 p10 hu p11)
    let p13 := fun hu => k195 hu p12
    let p14 := of_not_ne (fun hu => k23 hu p13 a7)
    let p15 := fun hu => k191 p14 hu
    let p16 := fun hu => k225 hu a5
    let p17 := fun hu => k119 hu a5
    let p18 := fun hu => k184 hu a8
    let p19 := fun hu => k347 hu p3 p17 p18
    let p20 := fun hu => k236 p12 hu
    let p21 := of_not_ne (fun hu => k61 p19 p20 hu)
    let p22 := fun hu => k223 hu p21
    k31 p15 p16 p22
  have k350 : c 26 ≠ 2 → c 42 ≠ 1 → c 24 ≠ 0 → c 20 ≠ 1 → c 1 ≠ 1 → c 15 ≠ 1 → c 2 ≠ 1 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k348 hu a0 a2 a3 a7
    let p1 := fun hu => k231 hu a8
    let p2 := of_not_ne (fun hu => k35 p0 hu p1)
    let p3 := fun hu => k236 p2 hu
    let p4 := fun hu => k195 hu p2
    let p5 := of_not_ne (fun hu => k23 hu p4 a7)
    let p6 := fun hu => k191 p5 hu
    let p7 := of_not_ne (fun hu => k31 p6 a5 hu)
    let p8 := fun hu => k223 p7 hu
    let p9 := of_not_ne (fun hu => k61 hu p3 p8)
    let p10 := fun hu => k184 hu a8
    let p11 := of_not_ne (fun hu => k347 p9 hu a6 p10)
    let p12 := fun hu => k320 p11 hu
    let p13 := of_not_ne (fun hu => k75 p12 a1 hu)
    let p14 := fun hu => k111 hu p13
    let p15 := of_not_ne (fun hu => k3 hu a4 p14)
    let p16 := fun hu => k106 p15 hu
    let p17 := fun hu => k269 hu p13
    let p18 := of_not_ne (fun hu => k48 a2 hu p17)
    let p19 := fun hu => k265 p18 hu
    k53 p16 p19 a0
  have k351 : c 23 ≠ 2 → c 46 = 1 → c 48 = 2 → c 49 = 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k294 hu a1
    let p1 := fun hu => k298 hu a2
    let p2 := of_not_ne (fun hu => k64 hu p0 p1)
    let p3 := fun hu => k244 hu p2
    let p4 := fun hu => k98 hu a1
    let p5 := fun hu => k261 hu a3
    let p6 := fun hu => k158 hu a4
    let p7 := fun hu => k345 hu p3 p4 p5 p6
    let p8 := fun hu => k220 hu a2
    let p9 := of_not_ne (fun hu => k28 hu p7 p8)
    let p10 := fun hu => k153 hu p9
    let p11 := of_not_ne (fun hu => k13 p10 hu p6)
    let p12 := fun hu => k122 hu p11
    let p13 := fun hu => k148 hu a1
    let p14 := fun hu => k152 hu a2
    let p15 := of_not_ne (fun hu => k12 hu p13 p14)
    let p16 := fun hu => k144 p15 hu
    let p17 := fun hu => k215 p9 hu
    let p18 := of_not_ne (fun hu => k45 p17 hu a0)
    let p19 := fun hu => k172 hu p18
    let p20 := fun hu => k182 hu a2
    let p21 := of_not_ne (fun hu => k19 hu p19 p20)
    let p22 := fun hu => k174 p21 hu
    let p23 := fun hu => k248 hu p18
    let p24 := fun hu => k101 hu p11
    let p25 := fun hu => k202 hu a3
    let p26 := fun hu => k349 hu p22 p23 a0 p24 a1 a2 p25 a4
    let p27 := of_not_ne (fun hu => k79 p16 hu p26)
    let p28 := fun hu => k324 hu p27
    let p29 := fun hu => k225 hu a1
    let p30 := fun hu => k119 hu a1
    let p31 := of_not_ne (fun hu => k350 hu p28 p22 p23 p24 p29 p30 p25 a4)
    let p32 := fun hu => k132 hu p31
    let p33 := of_not_ne (fun hu => k9 hu p12 p32)
    let p34 := fun hu => k127 p33 hu
    let p35 := of_not_ne (fun hu => k42 p34 hu p5)
    let p36 := fun hu => k257 p35 hu
    let p37 := fun hu => k272 hu p31
    let p38 := of_not_ne (fun hu => k51 hu p36 p37)
    let p39 := fun hu => k197 hu p38
    let p40 := of_not_ne (fun hu => k23 p39 hu p25)
    let p41 := fun hu => k195 p40 hu
    let p42 := fun hu => k231 hu a4
    let p43 := of_not_ne (fun hu => k35 hu p41 p42)
    let p44 := fun hu => k108 hu p31
    let p45 := of_not_ne (fun hu => k3 hu p24 p44)
    let p46 := fun hu => k103 p45 hu
    let p47 := fun hu => k184 hu a4
    let p48 := of_not_ne (fun hu => k21 p46 hu p47)
    let p49 := fun hu => k186 p48 hu
    let p50 := fun hu => k189 p48 hu
    let p51 := fun hu => k109 p45 hu
    let p52 := of_not_ne (fun hu => k75 p51 p28 hu)
    let p53 := fun hu => k322 hu p52
    let p54 := of_not_ne (fun hu => k71 hu p50 p53)
    let p55 := fun hu => k115 hu p54
    let p56 := of_not_ne (fun hu => k7 p55 p30 hu)
    let p57 := fun hu => k114 p56 hu
    let p58 := of_not_ne (fun hu => k61 hu p49 p57)
    k235 p43 p58
  have k352 : c 4 = 2 → c 50 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k338 hu
    let p1 := fun hu => k139 a0 hu
    let p2 := of_not_ne (fun hu => k68 hu p0 p1)
    let p3 := fun hu => k309 p2 hu
    let p4 := fun hu => k342 hu a1
    let p5 := of_not_ne (fun hu => k83 p3 hu p4)
    let p6 := fun hu => k278 hu p5
    let p7 := fun hu => k135 a0 hu
    let p8 := of_not_ne (fun hu => k56 hu p6 p7)
    let p9 := fun hu => k273 hu p8
    let p10 := fun hu => k333 hu
    let p11 := fun hu => k337 hu
    let p12 := fun hu => k308 hu a1
    let p13 := of_not_ne (fun hu => k67 hu p11 p12)
    let p14 := fun hu => k305 p13 hu
    let p15 := fun hu => k315 hu p5
    let p16 := of_not_ne (fun hu => k69 p14 p15 hu)
    let p17 := fun hu => k277 hu p16
    k55 p9 p10 p17
  have k353 : c 10 = 0 → c 42 ≠ 1 → c 1 ≠ 2 → c 43 ≠ 1 → c 14 ≠ 2 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k171 a0 hu
    let p1 := fun hu => k177 a0 hu
    let p2 := of_not_ne (fun hu => k79 p1 a3 hu)
    let p3 := fun hu => k325 hu p2
    let p4 := of_not_ne (fun hu => k75 hu a1 p3)
    let p5 := fun hu => k109 hu p4
    let p6 := of_not_ne (fun hu => k3 p5 hu a2)
    let p7 := fun hu => k101 p6 hu
    let p8 := fun hu => k340 hu
    let p9 := fun hu => k335 hu
    let p10 := fun hu => k300 hu a5
    let p11 := of_not_ne (fun hu => k65 hu p9 p10)
    let p12 := fun hu => k208 hu p11
    let p13 := fun hu => k292 hu a5
    let p14 := fun hu => k341 hu p13
    let p15 := of_not_ne (fun hu => k27 p12 p14 hu)
    let p16 := fun hu => k211 p15 hu
    let p17 := of_not_ne (fun hu => k85 hu p8 p16)
    let p18 := fun hu => k242 hu p17
    let p19 := fun hu => k329 hu
    let p20 := fun hu => k204 p15 hu
    let p21 := of_not_ne (fun hu => k44 p19 hu p20)
    let p22 := fun hu => k238 hu p21
    let p23 := of_not_ne (fun hu => k37 p18 p22 hu)
    let p24 := fun hu => k158 hu p23
    let p25 := of_not_ne (fun hu => k13 hu p7 p24)
    let p26 := fun hu => k153 p25 hu
    let p27 := of_not_ne (fun hu => k28 p26 hu a4)
    let p28 := fun hu => k216 p27 hu
    let p29 := of_not_ne (fun hu => k45 p0 p28 hu)
    let p30 := fun hu => k330 hu
    let p31 := fun hu => k241 p23 hu
    let p32 := of_not_ne (fun hu => k57 p30 hu p31)
    let p33 := fun hu => k136 hu p32
    let p34 := fun hu => k352 hu a5
    let p35 := of_not_ne (fun hu => k11 hu p33 p34)
    let p36 := fun hu => k140 p35 hu
    let p37 := fun hu => k339 hu
    let p38 := of_not_ne (fun hu => k82 p36 p37 hu)
    k263 p29 p38
  have k354 : c 26 = 2 → c 48 = 2 → c 49 = 2 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k330 hu
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k335 hu
    let p3 := fun hu => k300 hu a3
    let p4 := of_not_ne (fun hu => k65 hu p2 p3)
    let p5 := fun hu => k208 hu p4
    let p6 := fun hu => k292 hu a3
    let p7 := fun hu => k341 hu p6
    let p8 := of_not_ne (fun hu => k27 p5 p7 hu)
    let p9 := fun hu => k211 p8 hu
    let p10 := of_not_ne (fun hu => k85 hu p1 p9)
    let p11 := fun hu => k242 hu p10
    let p12 := fun hu => k329 hu
    let p13 := fun hu => k204 p8 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k238 hu p14
    let p16 := of_not_ne (fun hu => k37 p11 p15 hu)
    let p17 := fun hu => k241 p16 hu
    let p18 := of_not_ne (fun hu => k57 p0 hu p17)
    let p19 := fun hu => k136 hu p18
    let p20 := fun hu => k352 hu a3
    let p21 := of_not_ne (fun hu => k11 hu p19 p20)
    let p22 := fun hu => k140 p21 hu
    let p23 := fun hu => k339 hu
    let p24 := of_not_ne (fun hu => k82 p22 p23 hu)
    let p25 := fun hu => k263 hu p24
    let p26 := fun hu => k158 hu p16
    let p27 := fun hu => k343 a0 hu p25 a1 p26
    let p28 := fun hu => k108 hu a0
    let p29 := fun hu => k351 p25 hu a1 a2 p16
    let p30 := fun hu => k328 hu a2
    let p31 := of_not_ne (fun hu => k84 hu p29 p30)
    let p32 := fun hu => k147 hu p31
    let p33 := fun hu => k152 hu a1
    let p34 := of_not_ne (fun hu => k12 p32 hu p33)
    let p35 := fun hu => k145 p34 hu
    let p36 := fun hu => k220 hu a1
    let p37 := fun hu => k353 hu p27 p28 p35 p36 a3
    let p38 := fun hu => k182 hu a1
    let p39 := of_not_ne (fun hu => k19 p37 hu p38)
    let p40 := fun hu => k172 p39 hu
    let p41 := of_not_ne (fun hu => k45 hu p40 p25)
    let p42 := fun hu => k215 hu p41
    let p43 := of_not_ne (fun hu => k28 p42 hu p36)
    let p44 := fun hu => k154 hu p43
    let p45 := of_not_ne (fun hu => k13 hu p44 p26)
    let p46 := fun hu => k121 hu p45
    let p47 := fun hu => k132 hu a0
    let p48 := of_not_ne (fun hu => k9 p46 hu p47)
    let p49 := fun hu => k128 p48 hu
    let p50 := fun hu => k261 hu a2
    let p51 := of_not_ne (fun hu => k42 hu p49 p50)
    let p52 := fun hu => k256 p51 hu
    let p53 := fun hu => k272 hu a0
    let p54 := of_not_ne (fun hu => k51 p52 hu p53)
    let p55 := fun hu => k198 hu p54
    let p56 := fun hu => k202 hu a2
    let p57 := of_not_ne (fun hu => k23 hu p55 p56)
    let p58 := fun hu => k194 p57 hu
    let p59 := fun hu => k231 hu p16
    let p60 := of_not_ne (fun hu => k35 p58 hu p59)
    let p61 := fun hu => k100 hu p45
    let p62 := of_not_ne (fun hu => k3 p61 hu p28)
    let p63 := fun hu => k104 p62 hu
    let p64 := fun hu => k184 hu p16
    let p65 := of_not_ne (fun hu => k21 hu p63 p64)
    let p66 := fun hu => k185 p65 hu
    let p67 := fun hu => k118 hu p31
    let p68 := fun hu => k188 p65 hu
    let p69 := fun hu => k175 p39 hu
    let p70 := fun hu => k266 hu a0
    let p71 := of_not_ne (fun hu => k48 hu p69 p70)
    let p72 := fun hu => k267 p71 hu
    let p73 := of_not_ne (fun hu => k75 p72 p27 hu)
    let p74 := fun hu => k322 hu p73
    let p75 := of_not_ne (fun hu => k71 p68 hu p74)
    let p76 := fun hu => k116 hu p75
    let p77 := of_not_ne (fun hu => k7 p67 p76 hu)
    let p78 := fun hu => k114 p77 hu
    let p79 := of_not_ne (fun hu => k61 p66 hu p78)
    k236 p60 p79
  have k355 : c 1 = 1 → c 24 ≠ 1 → c 20 ≠ 0 → c 26 ≠ 2 → c 43 ≠ 1 → c 15 ≠ 0 → c 9 ≠ 0 → c 2 ≠ 0 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k104 a0 hu
    let p1 := fun hu => k184 hu a9
    let p2 := of_not_ne (fun hu => k21 hu p0 p1)
    let p3 := fun hu => k188 p2 hu
    let p4 := fun hu => k110 a0 hu
    let p5 := fun hu => k107 a0 hu
    let p6 := of_not_ne (fun hu => k53 hu p5 a3)
    let p7 := fun hu => k264 hu p6
    let p8 := of_not_ne (fun hu => k48 p7 a1 hu)
    let p9 := fun hu => k269 p8 hu
    let p10 := of_not_ne (fun hu => k75 hu p4 p9)
    let p11 := fun hu => k323 p10 hu
    let p12 := of_not_ne (fun hu => k79 p11 a4 hu)
    let p13 := fun hu => k167 hu p12
    let p14 := of_not_ne (fun hu => k17 a6 hu p13)
    let p15 := fun hu => k163 p14 hu
    let p16 := of_not_ne (fun hu => k71 p3 p15 hu)
    let p17 := fun hu => k117 hu p16
    let p18 := of_not_ne (fun hu => k7 a7 hu p17)
    let p19 := fun hu => k185 p2 hu
    let p20 := fun hu => k252 hu p8
    let p21 := of_not_ne (fun hu => k40 a2 hu p20)
    let p22 := fun hu => k233 hu p21
    let p23 := fun hu => k231 hu a9
    let p24 := of_not_ne (fun hu => k35 hu p22 p23)
    let p25 := fun hu => k194 hu p24
    let p26 := of_not_ne (fun hu => k23 p25 hu a8)
    let p27 := fun hu => k192 p26 hu
    let p28 := of_not_ne (fun hu => k31 a5 p27 hu)
    let p29 := fun hu => k223 p28 hu
    let p30 := of_not_ne (fun hu => k61 p19 hu p29)
    k113 p18 p30
  have k356 : c 42 = 0 → c 24 ≠ 1 → c 20 ≠ 0 → c 43 ≠ 1 → c 15 ≠ 0 → c 9 ≠ 0 → c 2 ≠ 0 → c 12 ≠ 2 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k267 hu a0
    let p1 := of_not_ne (fun hu => k48 p0 a1 hu)
    let p2 := fun hu => k252 hu p1
    let p3 := of_not_ne (fun hu => k40 a2 hu p2)
    let p4 := fun hu => k233 hu p3
    let p5 := of_not_ne (fun hu => k35 hu p4 a8)
    let p6 := fun hu => k194 hu p5
    let p7 := of_not_ne (fun hu => k23 p6 hu a7)
    let p8 := fun hu => k192 p7 hu
    let p9 := of_not_ne (fun hu => k31 a4 p8 hu)
    let p10 := fun hu => k235 p5 hu
    let p11 := fun hu => k320 hu a0
    let p12 := fun hu => k323 a0 hu
    let p13 := of_not_ne (fun hu => k79 p12 a3 hu)
    let p14 := fun hu => k167 hu p13
    let p15 := of_not_ne (fun hu => k17 a5 hu p14)
    let p16 := fun hu => k163 p15 hu
    let p17 := of_not_ne (fun hu => k71 p11 p16 hu)
    let p18 := fun hu => k117 hu p17
    let p19 := of_not_ne (fun hu => k7 a6 hu p18)
    let p20 := fun hu => k113 p19 hu
    let p21 := of_not_ne (fun hu => k61 p10 p20 hu)
    k223 p9 p21
  have k357 : c 33 = 1 → c 41 ≠ 1 → c 2 ≠ 0 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k186 hu a0
    let p1 := of_not_ne (fun hu => k21 hu p0 a3)
    let p2 := fun hu => k188 p1 hu
    let p3 := fun hu => k113 hu a0
    let p4 := of_not_ne (fun hu => k7 a2 p3 hu)
    let p5 := fun hu => k117 p4 hu
    k71 p2 a1 p5
  have k358 : c 17 = 1 → c 24 ≠ 1 → c 20 ≠ 0 → c 26 ≠ 2 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k233 a0 hu
    let p1 := of_not_ne (fun hu => k40 a2 p0 hu)
    let p2 := fun hu => k252 p1 hu
    let p3 := of_not_ne (fun hu => k48 hu a1 p2)
    let p4 := fun hu => k264 p3 hu
    let p5 := fun hu => k195 hu a0
    let p6 := of_not_ne (fun hu => k23 hu p5 a4)
    let p7 := fun hu => k197 p6 hu
    let p8 := fun hu => k255 p1 hu
    let p9 := of_not_ne (fun hu => k51 p7 hu p8)
    let p10 := fun hu => k271 p9 hu
    k53 p4 p10 a3
  have k359 : c 23 = 0 → c 26 ≠ 2 → c 43 ≠ 1 → c 15 ≠ 0 → c 9 ≠ 0 → c 2 ≠ 0 → c 14 ≠ 2 → c 10 ≠ 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k171 hu a0
    let p1 := of_not_ne (fun hu => k19 p0 hu a7)
    let p2 := fun hu => k175 p1 hu
    let p3 := fun hu => k247 hu a0
    let p4 := fun hu => k358 hu p2 p3 a1 a8
    let p5 := fun hu => k231 hu a9
    let p6 := of_not_ne (fun hu => k35 hu p4 p5)
    let p7 := fun hu => k235 p6 hu
    let p8 := fun hu => k356 hu p2 p3 a2 a3 a4 a5 a8 p5
    let p9 := fun hu => k215 hu a0
    let p10 := of_not_ne (fun hu => k28 p9 hu a6)
    let p11 := fun hu => k154 hu p10
    let p12 := fun hu => k158 hu a9
    let p13 := of_not_ne (fun hu => k13 hu p11 p12)
    let p14 := fun hu => k100 hu p13
    let p15 := fun hu => k355 hu p2 p3 a1 a2 a3 a4 a5 a8 a9
    let p16 := of_not_ne (fun hu => k3 p14 p15 hu)
    let p17 := fun hu => k111 p16 hu
    let p18 := of_not_ne (fun hu => k75 p8 hu p17)
    let p19 := fun hu => k321 hu p18
    let p20 := fun hu => k184 hu a9
    let p21 := fun hu => k357 hu p19 a5 p20
    let p22 := fun hu => k194 hu p6
    let p23 := of_not_ne (fun hu => k23 p22 hu a8)
    let p24 := fun hu => k192 p23 hu
    let p25 := of_not_ne (fun hu => k31 a3 p24 hu)
    let p26 := fun hu => k223 p25 hu
    k61 p7 p21 p26
  have k360 : c 48 = 2 → c 49 = 2 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k354 hu a0 a1 a2
    let p1 := fun hu => k330 hu
    let p2 := fun hu => k340 hu
    let p3 := fun hu => k335 hu
    let p4 := fun hu => k300 hu a2
    let p5 := of_not_ne (fun hu => k65 hu p3 p4)
    let p6 := fun hu => k208 hu p5
    let p7 := fun hu => k292 hu a2
    let p8 := fun hu => k341 hu p7
    let p9 := of_not_ne (fun hu => k27 p6 p8 hu)
    let p10 := fun hu => k211 p9 hu
    let p11 := of_not_ne (fun hu => k85 hu p2 p10)
    let p12 := fun hu => k242 hu p11
    let p13 := fun hu => k329 hu
    let p14 := fun hu => k204 p9 hu
    let p15 := of_not_ne (fun hu => k44 p13 hu p14)
    let p16 := fun hu => k238 hu p15
    let p17 := of_not_ne (fun hu => k37 p12 p16 hu)
    let p18 := fun hu => k241 p17 hu
    let p19 := of_not_ne (fun hu => k57 p1 hu p18)
    let p20 := fun hu => k136 hu p19
    let p21 := fun hu => k352 hu a2
    let p22 := of_not_ne (fun hu => k11 hu p20 p21)
    let p23 := fun hu => k140 p22 hu
    let p24 := fun hu => k339 hu
    let p25 := of_not_ne (fun hu => k82 p23 p24 hu)
    let p26 := fun hu => k263 hu p25
    let p27 := fun hu => k351 p26 hu a0 a1 p17
    let p28 := fun hu => k328 hu a1
    let p29 := of_not_ne (fun hu => k84 hu p27 p28)
    let p30 := fun hu => k147 hu p29
    let p31 := fun hu => k152 hu a0
    let p32 := of_not_ne (fun hu => k12 p30 hu p31)
    let p33 := fun hu => k145 p32 hu
    let p34 := fun hu => k224 hu p29
    let p35 := fun hu => k168 hu p29
    let p36 := fun hu => k118 hu p29
    let p37 := fun hu => k220 hu a0
    let p38 := fun hu => k182 hu a0
    let p39 := fun hu => k202 hu a1
    let p40 := fun hu => k359 hu p0 p33 p34 p35 p36 p37 p38 p39 p17
    let p41 := of_not_ne (fun hu => k45 p40 hu p26)
    let p42 := fun hu => k216 hu p41
    let p43 := of_not_ne (fun hu => k28 hu p42 p37)
    let p44 := fun hu => k153 hu p43
    let p45 := fun hu => k158 hu p17
    let p46 := of_not_ne (fun hu => k13 p44 hu p45)
    let p47 := fun hu => k122 hu p46
    let p48 := fun hu => k212 p43 hu
    let p49 := fun hu => k293 hu p29
    let p50 := fun hu => k298 hu a0
    let p51 := of_not_ne (fun hu => k64 p49 hu p50)
    let p52 := fun hu => k245 hu p51
    let p53 := of_not_ne (fun hu => k38 p48 p52 hu)
    let p54 := fun hu => k126 hu p53
    let p55 := of_not_ne (fun hu => k9 hu p47 p54)
    let p56 := fun hu => k127 p55 hu
    let p57 := fun hu => k97 hu p29
    let p58 := fun hu => k93 hu p53
    let p59 := of_not_ne (fun hu => k2 p57 hu p58)
    let p60 := fun hu => k95 p59 hu
    let p61 := fun hu => k261 hu a1
    k42 p56 p60 p61
  have k361 : c 33 = 1 → c 1 ≠ 1 → c 42 ≠ 0 → c 2 ≠ 0 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k186 hu a0
    let p1 := of_not_ne (fun hu => k21 hu p0 a4)
    let p2 := fun hu => k103 hu p1
    let p3 := of_not_ne (fun hu => k3 p2 a1 hu)
    let p4 := of_not_ne (fun hu => k357 a0 hu a3 a4)
    let p5 := fun hu => k321 p4 hu
    let p6 := of_not_ne (fun hu => k75 a2 p5 hu)
    k111 p3 p6
  have k362 : c 17 = 0 → c 33 ≠ 1 → c 15 ≠ 0 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k194 hu a0
    let p1 := of_not_ne (fun hu => k23 p0 hu a3)
    let p2 := fun hu => k192 p1 hu
    let p3 := fun hu => k235 a0 hu
    let p4 := of_not_ne (fun hu => k61 p3 a1 hu)
    let p5 := fun hu => k223 hu p4
    k31 a2 p2 p5
  have k363 : c 24 ≠ 1 → c 17 = 1 → c 24 ≠ 2 → c 26 ≠ 2 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k48 hu a0 a2)
    let p1 := fun hu => k250 hu p0
    k358 a1 a0 p1 a3 a4
  have k364 : c 1 ≠ 1 → c 42 ≠ 0 → c 24 ≠ 2 → c 15 ≠ 0 → c 2 ≠ 0 → c 26 ≠ 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k184 hu a7
    let p1 := fun hu => k361 hu a0 a1 a4 p0
    let p2 := fun hu => k362 hu p1 a3 a6
    let p3 := fun hu => k231 hu a7
    let p4 := of_not_ne (fun hu => k35 p2 hu p3)
    let p5 := of_not_ne (fun hu => k363 hu p4 a2 a5 a6)
    let p6 := fun hu => k265 p5 hu
    let p7 := of_not_ne (fun hu => k53 hu p6 a5)
    let p8 := fun hu => k106 hu p7
    let p9 := fun hu => k268 p5 hu
    let p10 := of_not_ne (fun hu => k75 a1 p9 hu)
    let p11 := fun hu => k111 hu p10
    k3 p8 a0 p11
  have k365 : c 10 = 2 → c 43 ≠ 1 → c 15 ≠ 0 → c 2 ≠ 0 → c 26 ≠ 2 → c 20 ≠ 1 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k179 a0 hu
    let p1 := of_not_ne (fun hu => k79 hu a1 p0)
    let p2 := fun hu => k323 hu p1
    let p3 := fun hu => k176 a0 hu
    let p4 := of_not_ne (fun hu => k364 hu p2 p3 a2 a3 a4 a6 a7)
    let p5 := fun hu => k104 p4 hu
    let p6 := fun hu => k184 hu a7
    let p7 := of_not_ne (fun hu => k21 hu p5 p6)
    let p8 := fun hu => k188 p7 hu
    let p9 := fun hu => k110 p4 hu
    let p10 := of_not_ne (fun hu => k75 p2 p9 hu)
    let p11 := fun hu => k322 hu p10
    let p12 := of_not_ne (fun hu => k71 p8 hu p11)
    let p13 := fun hu => k116 hu p12
    let p14 := of_not_ne (fun hu => k7 a3 p13 hu)
    let p15 := fun hu => k185 p7 hu
    let p16 := fun hu => k107 p4 hu
    let p17 := of_not_ne (fun hu => k53 hu p16 a4)
    let p18 := fun hu => k264 hu p17
    let p19 := fun hu => k348 hu a4 p18 a5 a6
    let p20 := fun hu => k231 hu a7
    let p21 := of_not_ne (fun hu => k35 p19 hu p20)
    let p22 := fun hu => k236 p21 hu
    let p23 := of_not_ne (fun hu => k61 p15 p22 hu)
    k114 p14 p23
  have k366 : c 43 ≠ 1 → c 46 = 0 → c 2 ≠ 0 → c 26 ≠ 2 → c 23 = 1 → c 48 ≠ 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k147 hu a1
    let p1 := fun hu => k172 hu a4
    let p2 := fun hu => k224 hu a1
    let p3 := fun hu => k248 hu a4
    let p4 := fun hu => k365 hu a0 p2 a2 a3 p3 a6 a7
    let p5 := of_not_ne (fun hu => k19 hu p1 p4)
    let p6 := fun hu => k180 p5 hu
    let p7 := of_not_ne (fun hu => k86 p6 hu a5)
    let p8 := fun hu => k151 hu p7
    let p9 := fun hu => k177 p5 hu
    let p10 := of_not_ne (fun hu => k79 p9 a0 hu)
    let p11 := fun hu => k146 hu p10
    k12 p0 p8 p11
  have k367 : c 11 = 0 → c 33 ≠ 1 → c 41 ≠ 2 → c 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k188 a0 hu
    let p1 := of_not_ne (fun hu => k71 p0 hu a2)
    let p2 := fun hu => k116 hu p1
    let p3 := fun hu => k185 a0 hu
    let p4 := of_not_ne (fun hu => k61 p3 a1 hu)
    let p5 := fun hu => k114 hu p4
    k7 a3 p2 p5
  have k368 : c 11 = 1 → c 41 ≠ 2 → c 42 ≠ 1 → c 15 ≠ 0 → c 2 ≠ 0 → c 26 ≠ 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k104 hu a0
    let p1 := fun hu => k189 a0 hu
    let p2 := of_not_ne (fun hu => k71 hu p1 a1)
    let p3 := fun hu => k320 p2 hu
    let p4 := of_not_ne (fun hu => k364 p0 p3 hu a3 a4 a5 a6 a7)
    let p5 := of_not_ne (fun hu => k75 p3 a2 hu)
    k269 p4 p5
  have k369 : c 46 = 0 → c 2 ≠ 0 → c 26 ≠ 2 → c 23 = 1 → c 48 ≠ 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k168 hu a0
    let p1 := of_not_ne (fun hu => k366 hu a0 a1 a2 a3 a4 a5 a6)
    let p2 := fun hu => k166 hu p1
    let p3 := of_not_ne (fun hu => k17 p0 p2 hu)
    let p4 := fun hu => k164 p3 hu
    let p5 := fun hu => k324 hu p1
    let p6 := fun hu => k224 hu a0
    let p7 := fun hu => k368 hu p4 p5 p6 a1 a2 a5 a6
    let p8 := fun hu => k184 hu a6
    let p9 := of_not_ne (fun hu => k21 hu p7 p8)
    let p10 := of_not_ne (fun hu => k367 p9 hu p4 a1)
    let p11 := fun hu => k236 hu p10
    let p12 := fun hu => k231 hu a6
    let p13 := of_not_ne (fun hu => k35 hu p11 p12)
    let p14 := fun hu => k248 hu a3
    let p15 := of_not_ne (fun hu => k348 p13 a2 hu p14 a5)
    let p16 := fun hu => k267 p15 hu
    let p17 := of_not_ne (fun hu => k361 p10 hu p16 a1 p8)
    let p18 := fun hu => k264 p15 hu
    let p19 := of_not_ne (fun hu => k53 p18 hu a2)
    k107 p17 p19
  have k370 : c 33 = 1 → c 2 ≠ 0 → c 26 ≠ 2 → c 20 ≠ 1 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k236 hu a0
    let p1 := fun hu => k231 hu a5
    let p2 := of_not_ne (fun hu => k35 hu p0 p1)
    let p3 := of_not_ne (fun hu => k348 p2 a2 hu a3 a4)
    let p4 := fun hu => k267 p3 hu
    let p5 := fun hu => k184 hu a5
    let p6 := of_not_ne (fun hu => k361 a0 hu p4 a1 p5)
    let p7 := fun hu => k264 p3 hu
    let p8 := of_not_ne (fun hu => k53 p7 hu a2)
    k107 p6 p8
  have k371 : c 2 ≠ 0 → c 26 ≠ 2 → c 23 = 1 → c 48 ≠ 2 → c 46 ≠ 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k172 hu a2
    let p1 := fun hu => k248 hu a2
    let p2 := fun hu => k370 hu a0 a1 p1 a5 a6
    let p3 := fun hu => k369 hu a0 a1 a2 a3 a5 a6
    let p4 := of_not_ne (fun hu => k84 p3 hu a4)
    let p5 := fun hu => k119 hu p4
    let p6 := of_not_ne (fun hu => k7 a0 p5 hu)
    let p7 := fun hu => k117 p6 hu
    let p8 := fun hu => k367 hu p2 p7 a0
    let p9 := fun hu => k184 hu a6
    let p10 := of_not_ne (fun hu => k21 p8 hu p9)
    let p11 := fun hu => k114 p6 hu
    let p12 := of_not_ne (fun hu => k61 hu p2 p11)
    let p13 := fun hu => k221 hu p12
    let p14 := of_not_ne (fun hu => k368 p10 p7 hu p13 a0 a1 a5 a6)
    let p15 := fun hu => k324 p14 hu
    let p16 := fun hu => k365 hu p15 p13 a0 a1 p1 a5 a6
    let p17 := of_not_ne (fun hu => k19 hu p0 p16)
    let p18 := fun hu => k177 p17 hu
    let p19 := of_not_ne (fun hu => k347 p12 hu p5 p9)
    let p20 := fun hu => k162 hu p19
    let p21 := fun hu => k169 hu p4
    let p22 := of_not_ne (fun hu => k17 p20 p21 hu)
    let p23 := fun hu => k167 p22 hu
    k79 p18 p15 p23
  have k372 : c 11 = 1 → c 15 ≠ 1 → c 9 ≠ 1 → c 41 ≠ 0 → c 33 ≠ 0 → c 26 ≠ 2 → c 23 = 1 → c 12 ≠ 2 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k189 a0 hu
    let p1 := of_not_ne (fun hu => k71 a3 p0 hu)
    let p2 := fun hu => k164 hu p1
    let p3 := of_not_ne (fun hu => k17 hu a2 p2)
    let p4 := fun hu => k165 p3 hu
    let p5 := fun hu => k186 a0 hu
    let p6 := of_not_ne (fun hu => k61 a4 p5 hu)
    let p7 := fun hu => k223 hu p6
    let p8 := of_not_ne (fun hu => k31 hu a1 p7)
    let p9 := fun hu => k191 hu p8
    let p10 := of_not_ne (fun hu => k23 p9 hu a7)
    let p11 := fun hu => k195 p10 hu
    let p12 := of_not_ne (fun hu => k35 hu p11 a8)
    let p13 := fun hu => k248 hu a6
    let p14 := of_not_ne (fun hu => k348 p12 a5 hu p13 a7)
    let p15 := fun hu => k267 p14 hu
    let p16 := fun hu => k322 p1 hu
    let p17 := of_not_ne (fun hu => k75 p15 hu p16)
    let p18 := fun hu => k324 p17 hu
    let p19 := fun hu => k174 hu p14
    let p20 := fun hu => k172 hu a6
    let p21 := of_not_ne (fun hu => k19 p19 p20 hu)
    let p22 := fun hu => k179 p21 hu
    k79 p4 p18 p22
  have k373 : c 24 = 0 → c 43 ≠ 0 → c 42 ≠ 2 → c 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k267 a0 hu
    let p1 := of_not_ne (fun hu => k75 p0 hu a2)
    let p2 := fun hu => k324 p1 hu
    let p3 := fun hu => k174 hu a0
    let p4 := of_not_ne (fun hu => k19 p3 a3 hu)
    let p5 := fun hu => k179 p4 hu
    k79 a1 p2 p5
  have k374 : c 17 = 1 → c 15 ≠ 1 → c 33 ≠ 0 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k195 hu a0
    let p1 := of_not_ne (fun hu => k23 hu p0 a3)
    let p2 := fun hu => k191 p1 hu
    let p3 := fun hu => k236 a0 hu
    let p4 := of_not_ne (fun hu => k61 a2 p3 hu)
    let p5 := fun hu => k223 hu p4
    k31 p2 a1 p5
  have k375 : c 26 ≠ 2 → c 23 = 1 → c 48 ≠ 2 → c 46 ≠ 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k371 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => k118 p0 hu
    let p2 := of_not_ne (fun hu => k84 p1 hu a3)
    let p3 := fun hu => k225 hu p2
    let p4 := fun hu => k112 p0 hu
    let p5 := fun hu => k374 hu p3 p4 a4
    let p6 := fun hu => k231 hu a5
    let p7 := of_not_ne (fun hu => k35 hu p5 p6)
    let p8 := fun hu => k248 hu a1
    let p9 := of_not_ne (fun hu => k348 p7 a0 hu p8 a4)
    let p10 := fun hu => k169 hu p2
    let p11 := fun hu => k115 p0 hu
    let p12 := fun hu => k372 hu p3 p10 p11 p4 a0 a1 a4 p6
    let p13 := fun hu => k184 hu a5
    let p14 := of_not_ne (fun hu => k21 hu p12 p13)
    let p15 := fun hu => k103 hu p14
    let p16 := fun hu => k264 p9 hu
    let p17 := of_not_ne (fun hu => k53 p16 hu a0)
    let p18 := fun hu => k107 hu p17
    let p19 := of_not_ne (fun hu => k3 p15 p18 hu)
    let p20 := fun hu => k111 p19 hu
    let p21 := fun hu => k172 hu a1
    let p22 := of_not_ne (fun hu => k373 p9 hu p20 p21)
    let p23 := fun hu => k165 hu p22
    let p24 := of_not_ne (fun hu => k17 p23 p10 hu)
    let p25 := fun hu => k267 p9 hu
    let p26 := of_not_ne (fun hu => k75 p25 hu p20)
    let p27 := fun hu => k321 hu p26
    let p28 := of_not_ne (fun hu => k71 p11 p27 hu)
    k164 p24 p28
  have k376 : c 17 = 0 → c 25 ≠ 2 → c 24 ≠ 2 → c 3 ≠ 2 → c 1 ≠ 2 → c 10 ≠ 1 → c 49 = 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k194 hu a0
    let p1 := fun hu => k202 hu a6
    let p2 := of_not_ne (fun hu => k23 p0 hu p1)
    let p3 := fun hu => k198 p2 hu
    let p4 := of_not_ne (fun hu => k51 hu p3 a1)
    let p5 := fun hu => k256 hu p4
    let p6 := fun hu => k261 hu a6
    let p7 := of_not_ne (fun hu => k42 p5 hu p6)
    let p8 := fun hu => k128 hu p7
    let p9 := of_not_ne (fun hu => k9 hu p8 a3)
    let p10 := fun hu => k121 p9 hu
    let p11 := fun hu => k158 hu a7
    let p12 := of_not_ne (fun hu => k13 p10 hu p11)
    let p13 := fun hu => k101 hu p12
    let p14 := of_not_ne (fun hu => k3 hu p13 a4)
    let p15 := fun hu => k103 p14 hu
    let p16 := fun hu => k184 hu a7
    let p17 := of_not_ne (fun hu => k21 p15 hu p16)
    let p18 := fun hu => k186 p17 hu
    let p19 := of_not_ne (fun hu => k362 a0 p18 hu p1)
    let p20 := fun hu => k224 p19 hu
    let p21 := fun hu => k328 hu a6
    let p22 := of_not_ne (fun hu => k84 p20 hu p21)
    let p23 := fun hu => k169 hu p22
    let p24 := fun hu => k119 hu p22
    let p25 := fun hu => k235 a0 hu
    let p26 := of_not_ne (fun hu => k61 p25 p18 hu)
    let p27 := fun hu => k114 hu p26
    let p28 := of_not_ne (fun hu => k7 hu p24 p27)
    let p29 := fun hu => k115 p28 hu
    let p30 := fun hu => k189 p17 hu
    let p31 := of_not_ne (fun hu => k71 p29 p30 hu)
    let p32 := fun hu => k164 hu p31
    let p33 := of_not_ne (fun hu => k17 hu p23 p32)
    let p34 := fun hu => k165 p33 hu
    let p35 := fun hu => k322 p31 hu
    let p36 := fun hu => k373 hu p34 p35 a5
    let p37 := fun hu => k109 p14 hu
    let p38 := of_not_ne (fun hu => k75 p37 hu p35)
    let p39 := fun hu => k268 hu p38
    k48 p36 p39 a2
  have k377 : c 23 = 1 → c 48 ≠ 2 → c 49 = 2 → c 18 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k172 hu a0
    let p1 := fun hu => k328 hu a2
    let p2 := fun hu => k202 hu a2
    let p3 := of_not_ne (fun hu => k375 hu a0 a1 p1 p2 a3)
    let p4 := fun hu => k272 hu p3
    let p5 := fun hu => k266 hu p3
    let p6 := fun hu => k132 hu p3
    let p7 := fun hu => k108 hu p3
    let p8 := fun hu => k376 hu p4 p5 p6 p7 p0 a2 a3
    let p9 := fun hu => k231 hu a3
    let p10 := of_not_ne (fun hu => k35 p8 hu p9)
    let p11 := fun hu => k195 hu p10
    let p12 := of_not_ne (fun hu => k23 hu p11 p2)
    let p13 := fun hu => k197 p12 hu
    let p14 := of_not_ne (fun hu => k51 p13 hu p4)
    let p15 := fun hu => k257 hu p14
    let p16 := fun hu => k261 hu a2
    let p17 := of_not_ne (fun hu => k42 hu p15 p16)
    let p18 := fun hu => k127 hu p17
    let p19 := of_not_ne (fun hu => k9 p18 hu p6)
    let p20 := fun hu => k122 p19 hu
    let p21 := fun hu => k158 hu a3
    let p22 := of_not_ne (fun hu => k13 hu p20 p21)
    let p23 := fun hu => k100 hu p22
    let p24 := of_not_ne (fun hu => k3 p23 hu p7)
    let p25 := fun hu => k110 p24 hu
    let p26 := fun hu => k104 p24 hu
    let p27 := fun hu => k184 hu a3
    let p28 := of_not_ne (fun hu => k21 hu p26 p27)
    let p29 := fun hu => k236 p10 hu
    let p30 := fun hu => k185 p28 hu
    let p31 := of_not_ne (fun hu => k374 p10 hu p30 p2)
    let p32 := fun hu => k225 p31 hu
    let p33 := of_not_ne (fun hu => k84 hu p32 p1)
    let p34 := fun hu => k118 hu p33
    let p35 := of_not_ne (fun hu => k367 p28 p29 hu p34)
    let p36 := fun hu => k322 p35 hu
    let p37 := of_not_ne (fun hu => k75 hu p25 p36)
    let p38 := fun hu => k323 p37 hu
    let p39 := fun hu => k168 hu p33
    let p40 := fun hu => k164 hu p35
    let p41 := of_not_ne (fun hu => k17 p39 hu p40)
    let p42 := fun hu => k166 p41 hu
    let p43 := of_not_ne (fun hu => k79 p38 p42 hu)
    let p44 := fun hu => k179 hu p43
    let p45 := of_not_ne (fun hu => k19 hu p0 p44)
    let p46 := fun hu => k180 p45 hu
    let p47 := fun hu => k147 hu p33
    let p48 := fun hu => k146 hu p43
    let p49 := of_not_ne (fun hu => k12 p47 hu p48)
    let p50 := fun hu => k151 p49 hu
    k86 p46 p50 a1
  have k378 : c 42 = 0 → c 43 ≠ 1 → c 9 ≠ 0 → c 2 ≠ 0 → c 15 ≠ 0 → c 20 ≠ 0 → c 10 ≠ 0 → c 12 ≠ 2 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k356 a0 hu a5 a1 a4 a2 a3 a7 a8)
    let p1 := fun hu => k175 hu p0
    let p2 := fun hu => k323 a0 hu
    let p3 := of_not_ne (fun hu => k79 p2 a1 hu)
    let p4 := fun hu => k179 hu p3
    k19 a6 p1 p4
  have k379 : c 41 = 2 → c 9 ≠ 0 → c 2 ≠ 0 → c 3 ≠ 0 → c 24 ≠ 2 → c 15 ≠ 0 → c 20 ≠ 0 → c 10 ≠ 0 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k164 hu a0
    let p1 := of_not_ne (fun hu => k17 a1 hu p0)
    let p2 := fun hu => k166 p1 hu
    let p3 := fun hu => k231 hu a9
    let p4 := fun hu => k378 hu p2 a1 a2 a5 a6 a7 a8 p3
    let p5 := fun hu => k322 a0 hu
    let p6 := of_not_ne (fun hu => k75 p4 hu p5)
    let p7 := fun hu => k110 hu p6
    let p8 := fun hu => k74 hu a0
    let p9 := fun hu => k184 hu a9
    let p10 := fun hu => k357 hu p8 a2 p9
    let p11 := fun hu => k362 hu p10 a5 a8
    let p12 := of_not_ne (fun hu => k35 p11 hu p3)
    let p13 := fun hu => k268 hu p6
    let p14 := of_not_ne (fun hu => k358 p12 p13 a6 hu a8)
    let p15 := fun hu => k108 hu p14
    let p16 := of_not_ne (fun hu => k3 hu p7 p15)
    let p17 := fun hu => k100 p16 hu
    let p18 := fun hu => k132 hu p14
    let p19 := of_not_ne (fun hu => k9 a3 hu p18)
    let p20 := fun hu => k122 p19 hu
    let p21 := fun hu => k158 hu a9
    k13 p17 p20 p21
  have k380 : c 33 ≠ 0 → c 2 ≠ 0 → c 3 ≠ 0 → c 17 = 1 → c 20 ≠ 0 → c 10 ≠ 0 → c 46 ≠ 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k236 a3 hu
    let p1 := of_not_ne (fun hu => k61 a0 p0 hu)
    let p2 := fun hu => k114 hu p1
    let p3 := of_not_ne (fun hu => k7 a1 hu p2)
    let p4 := fun hu => k116 p3 hu
    let p5 := of_not_ne (fun hu => k374 a3 hu a0 a7)
    let p6 := fun hu => k225 p5 hu
    let p7 := of_not_ne (fun hu => k84 hu p6 a6)
    let p8 := fun hu => k168 hu p7
    let p9 := fun hu => k233 a3 hu
    let p10 := of_not_ne (fun hu => k40 a4 p9 hu)
    let p11 := fun hu => k252 p10 hu
    let p12 := fun hu => k32 hu p5
    let p13 := fun hu => k379 hu p8 a1 a2 p11 p12 a4 a5 a7 a8
    let p14 := of_not_ne (fun hu => k71 hu p4 p13)
    let p15 := fun hu => k188 hu p14
    let p16 := fun hu => k184 hu a8
    let p17 := of_not_ne (fun hu => k21 p15 hu p16)
    let p18 := fun hu => k104 hu p17
    let p19 := fun hu => k320 p14 hu
    let p20 := of_not_ne (fun hu => k364 p18 p19 p11 p12 a1 hu a7 a8)
    let p21 := fun hu => k108 hu p20
    let p22 := of_not_ne (fun hu => k3 hu p18 p21)
    let p23 := fun hu => k100 p22 hu
    let p24 := fun hu => k132 hu p20
    let p25 := of_not_ne (fun hu => k9 a2 hu p24)
    let p26 := fun hu => k122 p25 hu
    let p27 := fun hu => k158 hu a8
    k13 p23 p26 p27
  have k381 : c 26 = 2 → c 1 ≠ 1 → c 3 ≠ 0 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k108 hu a0
    let p1 := of_not_ne (fun hu => k3 hu a1 p0)
    let p2 := fun hu => k100 p1 hu
    let p3 := fun hu => k132 hu a0
    let p4 := of_not_ne (fun hu => k9 a2 hu p3)
    let p5 := fun hu => k122 p4 hu
    k13 p2 p5 a3
  have k382 : c 2 ≠ 0 → c 3 ≠ 0 → c 17 = 1 → c 20 ≠ 0 → c 10 ≠ 0 → c 46 ≠ 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k380 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p1 := fun hu => k185 hu p0
    let p2 := fun hu => k184 hu a7
    let p3 := of_not_ne (fun hu => k21 p1 hu p2)
    let p4 := fun hu => k104 hu p3
    let p5 := fun hu => k233 a2 hu
    let p6 := of_not_ne (fun hu => k40 a3 p5 hu)
    let p7 := fun hu => k252 p6 hu
    let p8 := fun hu => k195 hu a2
    let p9 := of_not_ne (fun hu => k23 hu p8 a6)
    let p10 := fun hu => k191 p9 hu
    let p11 := fun hu => k158 hu a7
    let p12 := fun hu => k381 hu p4 a1 p11
    let p13 := of_not_ne (fun hu => k364 p4 hu p7 p10 a0 p12 a6 a7)
    let p14 := fun hu => k76 p13 hu
    let p15 := of_not_ne (fun hu => k368 p3 hu p14 p10 a0 p12 a6 a7)
    let p16 := of_not_ne (fun hu => k379 p15 hu a0 a1 p7 p10 a3 a4 a6 a7)
    let p17 := fun hu => k168 p16 hu
    let p18 := fun hu => k320 hu p13
    let p19 := of_not_ne (fun hu => k347 p0 p18 hu p2)
    let p20 := fun hu => k119 p19 hu
    k84 p17 p20 a5
  have k383 : c 3 ≠ 0 → c 17 = 1 → c 18 = 2 → c 20 ≠ 0 → c 10 ≠ 0 → c 46 ≠ 2 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k382 hu a0 a1 a3 a4 a5 a6 a2)
    let p1 := fun hu => k112 p0 hu
    let p2 := of_not_ne (fun hu => k374 a1 hu p1 a6)
    let p3 := fun hu => k118 p0 hu
    let p4 := of_not_ne (fun hu => k84 p3 hu a5)
    k225 p2 p4
  have k384 : c 17 = 1 → c 20 ≠ 0 → c 10 ≠ 0 → c 46 ≠ 2 → c 21 ≠ 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k383 hu a0 a6 a1 a2 a3 a5)
    let p1 := fun hu => k127 p0 hu
    let p2 := of_not_ne (fun hu => k42 p1 hu a4)
    let p3 := fun hu => k195 hu a0
    let p4 := of_not_ne (fun hu => k23 hu p3 a5)
    let p5 := fun hu => k197 p4 hu
    let p6 := fun hu => k233 a0 hu
    let p7 := of_not_ne (fun hu => k40 a1 p6 hu)
    let p8 := fun hu => k255 p7 hu
    let p9 := of_not_ne (fun hu => k51 p5 hu p8)
    k257 p2 p9
  have k385 : c 42 = 0 → c 6 ≠ 1 → c 24 ≠ 1 → c 10 ≠ 0 → c 48 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k267 hu a0
    let p1 := of_not_ne (fun hu => k48 p0 a2 hu)
    let p2 := fun hu => k176 hu p1
    let p3 := of_not_ne (fun hu => k19 a3 hu p2)
    let p4 := fun hu => k181 p3 hu
    let p5 := of_not_ne (fun hu => k86 hu p4 a4)
    let p6 := fun hu => k150 hu p5
    let p7 := fun hu => k323 a0 hu
    let p8 := fun hu => k178 p3 hu
    let p9 := of_not_ne (fun hu => k79 p7 p8 hu)
    let p10 := fun hu => k146 hu p9
    k12 p6 a1 p10
  have k386 : c 24 = 2 → c 42 ≠ 0 → c 9 ≠ 1 → c 6 ≠ 1 → c 41 ≠ 0 → c 10 ≠ 0 → c 48 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k269 a0 hu
    let p1 := of_not_ne (fun hu => k75 a1 hu p0)
    let p2 := fun hu => k321 hu p1
    let p3 := of_not_ne (fun hu => k71 a4 p2 hu)
    let p4 := fun hu => k164 hu p3
    let p5 := of_not_ne (fun hu => k17 hu a2 p4)
    let p6 := fun hu => k165 p5 hu
    let p7 := fun hu => k176 hu a0
    let p8 := of_not_ne (fun hu => k19 a5 hu p7)
    let p9 := fun hu => k178 p8 hu
    let p10 := fun hu => k181 p8 hu
    let p11 := of_not_ne (fun hu => k86 hu p10 a6)
    let p12 := fun hu => k150 hu p11
    let p13 := of_not_ne (fun hu => k12 p12 a3 hu)
    let p14 := fun hu => k146 p13 hu
    k79 p6 p9 p14
  have k387 : c 43 = 2 → c 6 ≠ 1 → c 10 ≠ 0 → c 48 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k146 hu a0
    let p1 := of_not_ne (fun hu => k12 hu a1 p0)
    let p2 := fun hu => k150 p1 hu
    let p3 := fun hu => k179 hu a0
    let p4 := of_not_ne (fun hu => k19 a2 hu p3)
    let p5 := fun hu => k181 p4 hu
    k86 p2 p5 a3
  have k388 : c 41 = 1 → c 1 ≠ 1 → c 42 ≠ 0 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k189 hu a0
    let p1 := of_not_ne (fun hu => k21 hu p0 a3)
    let p2 := fun hu => k103 hu p1
    let p3 := fun hu => k321 a0 hu
    let p4 := of_not_ne (fun hu => k75 a2 p3 hu)
    let p5 := fun hu => k111 hu p4
    k3 p2 a1 p5
  have k389 : c 2 = 0 → c 24 ≠ 1 → c 26 ≠ 2 → c 10 ≠ 0 → c 48 ≠ 2 → c 46 ≠ 2 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k118 a0 hu
    let p1 := of_not_ne (fun hu => k84 p0 hu a5)
    let p2 := fun hu => k169 hu p1
    let p3 := fun hu => k115 a0 hu
    let p4 := fun hu => k148 hu p1
    let p5 := fun hu => k385 hu p4 a1 a3 a4
    let p6 := fun hu => k386 hu p5 p2 p4 p3 a3 a4
    let p7 := of_not_ne (fun hu => k48 hu a1 p6)
    let p8 := fun hu => k264 p7 hu
    let p9 := of_not_ne (fun hu => k53 p8 hu a2)
    let p10 := fun hu => k107 hu p9
    let p11 := fun hu => k388 hu p10 p5 a6
    let p12 := of_not_ne (fun hu => k71 p3 p11 hu)
    let p13 := fun hu => k164 hu p12
    let p14 := of_not_ne (fun hu => k17 hu p2 p13)
    let p15 := fun hu => k165 p14 hu
    let p16 := fun hu => k322 p12 hu
    let p17 := of_not_ne (fun hu => k75 p5 hu p16)
    let p18 := fun hu => k324 p17 hu
    let p19 := fun hu => k387 hu p4 a3 a4
    k79 p15 p18 p19
  have k390 : c 33 ≠ 1 → c 2 ≠ 0 → c 17 = 0 → c 46 ≠ 2 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k235 a2 hu
    let p1 := of_not_ne (fun hu => k61 p0 a0 hu)
    let p2 := fun hu => k114 hu p1
    let p3 := of_not_ne (fun hu => k7 a1 hu p2)
    let p4 := of_not_ne (fun hu => k362 a2 a0 hu a4)
    let p5 := fun hu => k224 p4 hu
    let p6 := of_not_ne (fun hu => k84 p5 hu a3)
    k119 p3 p6
  have k391 : c 6 ≠ 1 → c 33 = 1 → c 2 ≠ 0 → c 24 ≠ 1 → c 26 ≠ 2 → c 10 ≠ 0 → c 48 ≠ 2 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k385 hu a0 a3 a5 a6
    let p1 := of_not_ne (fun hu => k357 a1 hu a2 a7)
    let p2 := fun hu => k163 hu p1
    let p3 := fun hu => k72 hu p1
    let p4 := fun hu => k386 hu p0 p2 a0 p3 a5 a6
    let p5 := of_not_ne (fun hu => k48 hu a3 p4)
    let p6 := of_not_ne (fun hu => k388 p1 hu p0 a7)
    let p7 := fun hu => k107 p6 hu
    let p8 := of_not_ne (fun hu => k53 hu p7 a4)
    k264 p5 p8
  have k392 : c 25 = 2 → c 17 = 0 → c 20 ≠ 0 → c 10 ≠ 0 → c 48 ≠ 2 → c 46 ≠ 2 → c 12 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k255 hu a0
    let p1 := of_not_ne (fun hu => k40 a2 hu p0)
    let p2 := fun hu => k251 p1 hu
    let p3 := fun hu => k272 a0 hu
    let p4 := fun hu => k184 hu a7
    let p5 := fun hu => k389 hu p2 p3 a3 a4 a5 p4
    let p6 := of_not_ne (fun hu => k390 hu p5 a1 a5 a6)
    let p7 := of_not_ne (fun hu => k391 hu p6 p5 p2 p3 a3 a4 p4)
    let p8 := fun hu => k145 p7 hu
    let p9 := fun hu => k148 p7 hu
    let p10 := of_not_ne (fun hu => k84 hu p9 a5)
    let p11 := fun hu => k224 hu p10
    let p12 := fun hu => k168 hu p10
    let p13 := fun hu => k355 hu p2 a2 p3 p8 p11 p12 p5 a6 a7
    let p14 := fun hu => k36 a1 hu
    let p15 := fun hu => k356 hu p2 a2 p8 p11 p12 p5 a6 p14
    k361 p6 p13 p15 p5 p4
  have k393 : c 26 ≠ 2 → c 26 ≠ 0 → c 17 = 0 → c 10 ≠ 0 → c 48 ≠ 2 → c 46 ≠ 2 → c 12 ≠ 2 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k53 a1 hu a0)
    let p1 := fun hu => k265 hu p0
    let p2 := fun hu => k389 hu p1 a0 a3 a4 a5 a7
    let p3 := of_not_ne (fun hu => k390 hu p2 a2 a5 a6)
    let p4 := fun hu => k107 hu p0
    let p5 := of_not_ne (fun hu => k361 p3 p4 hu p2 a7)
    let p6 := fun hu => k232 a2 hu
    let p7 := of_not_ne (fun hu => k391 hu p3 p2 p1 a0 a3 a4 a7)
    let p8 := fun hu => k145 p7 hu
    let p9 := fun hu => k148 p7 hu
    let p10 := of_not_ne (fun hu => k84 hu p9 a5)
    let p11 := fun hu => k224 hu p10
    let p12 := fun hu => k168 hu p10
    let p13 := fun hu => k36 a2 hu
    k356 p5 p1 p6 p8 p11 p12 p2 a6 p13
  have k394 : c 49 = 2 → c 50 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k360 hu a0 a1
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k335 hu
    let p3 := fun hu => k300 hu a1
    let p4 := of_not_ne (fun hu => k65 hu p2 p3)
    let p5 := fun hu => k208 hu p4
    let p6 := fun hu => k292 hu a1
    let p7 := fun hu => k341 hu p6
    let p8 := of_not_ne (fun hu => k27 p5 p7 hu)
    let p9 := fun hu => k211 p8 hu
    let p10 := of_not_ne (fun hu => k85 hu p1 p9)
    let p11 := fun hu => k242 hu p10
    let p12 := fun hu => k329 hu
    let p13 := fun hu => k204 p8 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k238 hu p14
    let p16 := of_not_ne (fun hu => k37 p11 p15 hu)
    let p17 := fun hu => k377 hu p0 a0 p16
    let p18 := fun hu => k330 hu
    let p19 := fun hu => k241 p16 hu
    let p20 := of_not_ne (fun hu => k57 p18 hu p19)
    let p21 := fun hu => k136 hu p20
    let p22 := fun hu => k352 hu a1
    let p23 := of_not_ne (fun hu => k11 hu p21 p22)
    let p24 := fun hu => k140 p23 hu
    let p25 := fun hu => k339 hu
    let p26 := of_not_ne (fun hu => k82 p24 p25 hu)
    let p27 := fun hu => k263 hu p26
    let p28 := of_not_ne (fun hu => k45 hu p17 p27)
    let p29 := fun hu => k247 hu p28
    let p30 := fun hu => k171 hu p28
    let p31 := fun hu => k328 hu a0
    let p32 := fun hu => k261 hu a0
    let p33 := fun hu => k202 hu a0
    let p34 := fun hu => k384 hu p29 p30 p31 p32 p33 p16
    let p35 := fun hu => k231 hu p16
    let p36 := of_not_ne (fun hu => k35 hu p34 p35)
    let p37 := fun hu => k194 hu p36
    let p38 := of_not_ne (fun hu => k23 p37 hu p33)
    let p39 := fun hu => k198 p38 hu
    let p40 := fun hu => k392 hu p36 p29 p30 p0 p31 p33 p16
    let p41 := of_not_ne (fun hu => k51 hu p39 p40)
    let p42 := fun hu => k256 hu p41
    let p43 := of_not_ne (fun hu => k42 p42 hu p32)
    let p44 := fun hu => k128 hu p43
    let p45 := fun hu => k270 p41 hu
    let p46 := fun hu => k184 hu p16
    let p47 := of_not_ne (fun hu => k393 hu p45 p36 p30 p0 p31 p33 p46)
    let p48 := fun hu => k132 hu p47
    let p49 := of_not_ne (fun hu => k9 hu p44 p48)
    let p50 := fun hu => k121 p49 hu
    let p51 := fun hu => k158 hu p16
    let p52 := of_not_ne (fun hu => k13 p50 hu p51)
    let p53 := fun hu => k101 hu p52
    let p54 := fun hu => k108 hu p47
    let p55 := of_not_ne (fun hu => k3 hu p53 p54)
    let p56 := fun hu => k103 p55 hu
    let p57 := of_not_ne (fun hu => k21 p56 hu p46)
    let p58 := fun hu => k186 p57 hu
    let p59 := of_not_ne (fun hu => k390 p58 hu p36 p31 p33)
    let p60 := fun hu => k118 p59 hu
    let p61 := of_not_ne (fun hu => k84 p60 hu p31)
    let p62 := fun hu => k169 hu p61
    let p63 := fun hu => k115 p59 hu
    let p64 := fun hu => k266 hu p47
    let p65 := of_not_ne (fun hu => k376 p36 p40 p64 p48 p54 hu a0 p16)
    let p66 := fun hu => k175 p65 hu
    let p67 := of_not_ne (fun hu => k48 hu p66 p64)
    let p68 := fun hu => k267 p67 hu
    let p69 := fun hu => k388 hu p53 p68 p46
    let p70 := of_not_ne (fun hu => k71 p63 p69 hu)
    let p71 := fun hu => k164 hu p70
    let p72 := of_not_ne (fun hu => k17 hu p62 p71)
    let p73 := fun hu => k178 p65 hu
    let p74 := fun hu => k148 hu p61
    let p75 := fun hu => k387 hu p74 p30 p0
    let p76 := of_not_ne (fun hu => k79 hu p73 p75)
    k165 p72 p76
  have k395 : c 41 = 2 → c 43 ≠ 2 → c 42 ≠ 0 → c 9 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k164 hu a0
    let p1 := of_not_ne (fun hu => k17 hu a3 p0)
    let p2 := fun hu => k165 p1 hu
    let p3 := fun hu => k322 a0 hu
    let p4 := of_not_ne (fun hu => k75 a2 hu p3)
    let p5 := fun hu => k324 p4 hu
    k79 p2 p5 a1
  have k396 : c 46 ≠ 2 → c 2 = 0 → c 24 ≠ 1 → c 48 ≠ 2 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k118 a1 hu
    let p1 := of_not_ne (fun hu => k84 p0 hu a0)
    let p2 := fun hu => k294 hu p1
    let p3 := fun hu => k98 hu p1
    let p4 := fun hu => k327 p1 hu
    let p5 := fun hu => k394 hu a5
    let p6 := of_not_ne (fun hu => k89 hu p4 p5)
    let p7 := fun hu => k259 hu p6
    let p8 := fun hu => k115 a1 hu
    let p9 := fun hu => k148 hu p1
    let p10 := fun hu => k387 hu p9 a4 a3
    let p11 := fun hu => k385 hu p9 a2 a4 a3
    let p12 := fun hu => k169 hu p1
    let p13 := fun hu => k395 hu p10 p11 p12
    let p14 := of_not_ne (fun hu => k71 p8 hu p13)
    let p15 := fun hu => k340 hu
    let p16 := fun hu => k335 hu
    let p17 := fun hu => k300 hu a5
    let p18 := of_not_ne (fun hu => k65 hu p16 p17)
    let p19 := fun hu => k208 hu p18
    let p20 := fun hu => k292 hu a5
    let p21 := fun hu => k341 hu p20
    let p22 := of_not_ne (fun hu => k27 p19 p21 hu)
    let p23 := fun hu => k211 p22 hu
    let p24 := of_not_ne (fun hu => k85 hu p15 p23)
    let p25 := fun hu => k242 hu p24
    let p26 := fun hu => k329 hu
    let p27 := fun hu => k204 p22 hu
    let p28 := of_not_ne (fun hu => k44 p26 hu p27)
    let p29 := fun hu => k238 hu p28
    let p30 := of_not_ne (fun hu => k37 p25 p29 hu)
    let p31 := fun hu => k184 hu p30
    let p32 := of_not_ne (fun hu => k388 p14 hu p11 p31)
    let p33 := fun hu => k101 p32 hu
    let p34 := fun hu => k158 hu p30
    let p35 := of_not_ne (fun hu => k13 hu p33 p34)
    let p36 := fun hu => k121 hu p35
    let p37 := of_not_ne (fun hu => k389 a1 a2 hu a4 a3 a0 p31)
    let p38 := fun hu => k132 hu p37
    let p39 := of_not_ne (fun hu => k9 p36 hu p38)
    let p40 := fun hu => k128 p39 hu
    let p41 := of_not_ne (fun hu => k42 p7 p40 hu)
    let p42 := fun hu => k96 hu p41
    let p43 := of_not_ne (fun hu => k2 hu p3 p42)
    let p44 := fun hu => k91 p43 hu
    let p45 := fun hu => k125 p39 hu
    let p46 := of_not_ne (fun hu => k38 p44 p45 hu)
    let p47 := fun hu => k246 p46 hu
    let p48 := of_not_ne (fun hu => k64 hu p2 p47)
    let p49 := fun hu => k296 p48 hu
    let p50 := fun hu => k153 p35 hu
    let p51 := fun hu => k214 hu p46
    let p52 := of_not_ne (fun hu => k28 p50 hu p51)
    let p53 := fun hu => k219 p52 hu
    k86 p49 p53 a3
  have k397 : c 6 ≠ 1 → c 34 ≠ 2 → c 6 ≠ 2 → c 41 ≠ 0 → c 24 ≠ 1 → c 48 ≠ 2 → c 10 ≠ 0 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k12 hu a0 a2)
    let p1 := fun hu => k150 p0 hu
    let p2 := of_not_ne (fun hu => k86 p1 hu a5)
    let p3 := fun hu => k297 hu p2
    let p4 := of_not_ne (fun hu => k64 hu p3 a1)
    let p5 := fun hu => k244 hu p4
    let p6 := fun hu => k387 hu a0 a6 a5
    let p7 := fun hu => k385 hu a0 a4 a6 a5
    let p8 := fun hu => k144 p0 hu
    let p9 := of_not_ne (fun hu => k79 p8 hu p6)
    let p10 := fun hu => k166 hu p9
    let p11 := fun hu => k395 hu p6 p7 p10
    let p12 := of_not_ne (fun hu => k71 a3 hu p11)
    let p13 := fun hu => k184 hu a7
    let p14 := of_not_ne (fun hu => k388 p12 hu p7 p13)
    let p15 := fun hu => k101 p14 hu
    let p16 := fun hu => k158 hu a7
    let p17 := of_not_ne (fun hu => k13 hu p15 p16)
    let p18 := fun hu => k121 hu p17
    let p19 := fun hu => k386 hu p7 p10 a0 a3 a6 a5
    let p20 := of_not_ne (fun hu => k48 hu a4 p19)
    let p21 := fun hu => k264 p20 hu
    let p22 := fun hu => k107 p14 hu
    let p23 := of_not_ne (fun hu => k53 p21 p22 hu)
    let p24 := fun hu => k132 hu p23
    let p25 := of_not_ne (fun hu => k9 p18 hu p24)
    let p26 := fun hu => k125 p25 hu
    let p27 := fun hu => k153 p17 hu
    let p28 := fun hu => k219 hu p2
    let p29 := of_not_ne (fun hu => k28 p27 p28 hu)
    let p30 := fun hu => k214 p29 hu
    k38 p5 p26 p30
  have k398 : c 3 = 0 → c 19 ≠ 1 → c 14 ≠ 0 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k121 a0 hu
    let p1 := of_not_ne (fun hu => k13 p0 hu a3)
    let p2 := fun hu => k154 p1 hu
    let p3 := fun hu => k124 a0 hu
    let p4 := of_not_ne (fun hu => k38 p3 a1 hu)
    let p5 := fun hu => k214 hu p4
    k28 a2 p2 p5
  have k399 : c 12 ≠ 2 → c 12 ≠ 1 → c 26 ≠ 2 → c 20 ≠ 0 → c 24 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k23 hu a1 a0)
    let p1 := fun hu => k194 p0 hu
    let p2 := fun hu => k358 hu a4 a3 a2 a0
    k35 p1 p2 a5
  have k400 : c 25 = 1 → c 26 ≠ 2 → c 20 ≠ 0 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k271 a0 hu
    let p1 := of_not_ne (fun hu => k53 hu p0 a1)
    let p2 := fun hu => k264 hu p1
    let p3 := fun hu => k254 hu a0
    let p4 := of_not_ne (fun hu => k40 a2 p3 hu)
    let p5 := fun hu => k252 p4 hu
    k48 p2 a3 p5
  have k401 : c 25 = 0 → c 26 ≠ 2 → c 3 ≠ 0 → c 19 ≠ 1 → c 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k270 a0 hu
    let p1 := of_not_ne (fun hu => k53 p0 hu a1)
    let p2 := fun hu => k131 hu p1
    let p3 := of_not_ne (fun hu => k9 a2 p2 hu)
    let p4 := fun hu => k126 p3 hu
    let p5 := of_not_ne (fun hu => k38 hu a3 p4)
    let p6 := fun hu => k91 hu p5
    let p7 := fun hu => k256 hu a0
    let p8 := fun hu => k129 p3 hu
    let p9 := of_not_ne (fun hu => k42 p7 hu p8)
    let p10 := fun hu => k95 hu p9
    k2 p6 p10 a4
  have k402 : c 21 = 1 → c 3 ≠ 0 → c 19 ≠ 1 → c 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k95 hu a0
    let p1 := of_not_ne (fun hu => k2 hu p0 a3)
    let p2 := fun hu => k91 p1 hu
    let p3 := fun hu => k128 hu a0
    let p4 := of_not_ne (fun hu => k9 a1 p3 hu)
    let p5 := fun hu => k126 p4 hu
    k38 p2 a2 p5
  have k403 : c 26 ≠ 2 → c 25 ≠ 2 → c 20 ≠ 0 → c 3 ≠ 0 → c 19 ≠ 1 → c 0 ≠ 2 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k401 hu a0 a3 a4 a5
    let p1 := fun hu => k400 hu a0 a2 a6
    k51 p0 p1 a1
  have k404 : c 42 = 2 → c 43 ≠ 1 → c 9 ≠ 2 → c 41 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k325 a0 hu
    let p1 := of_not_ne (fun hu => k79 hu a1 p0)
    let p2 := fun hu => k165 hu p1
    let p3 := fun hu => k322 hu a0
    let p4 := of_not_ne (fun hu => k71 a3 hu p3)
    let p5 := fun hu => k163 hu p4
    k17 p2 p5 a2
  have k405 : c 20 ≠ 0 → c 26 ≠ 2 → c 3 ≠ 0 → c 19 ≠ 1 → c 0 ≠ 2 → c 24 ≠ 1 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k403 a1 hu a0 a2 a3 a4 a5)
    let p1 := fun hu => k199 hu p0
    let p2 := fun hu => k402 hu a2 a3 a4
    let p3 := fun hu => k258 hu p0
    let p4 := of_not_ne (fun hu => k42 hu p2 p3)
    let p5 := fun hu => k259 p4 hu
    let p6 := fun hu => k394 hu a6
    let p7 := of_not_ne (fun hu => k89 p5 hu p6)
    let p8 := fun hu => k201 hu p7
    let p9 := of_not_ne (fun hu => k399 p1 p8 a1 a0 a5 hu)
    let p10 := fun hu => k340 hu
    let p11 := fun hu => k335 hu
    let p12 := fun hu => k300 hu a6
    let p13 := of_not_ne (fun hu => k65 hu p11 p12)
    let p14 := fun hu => k208 hu p13
    let p15 := fun hu => k292 hu a6
    let p16 := fun hu => k341 hu p15
    let p17 := of_not_ne (fun hu => k27 p14 p16 hu)
    let p18 := fun hu => k211 p17 hu
    let p19 := of_not_ne (fun hu => k85 hu p10 p18)
    let p20 := fun hu => k242 hu p19
    let p21 := fun hu => k329 hu
    let p22 := fun hu => k204 p17 hu
    let p23 := of_not_ne (fun hu => k44 p21 hu p22)
    let p24 := fun hu => k238 hu p23
    let p25 := of_not_ne (fun hu => k37 p20 p24 hu)
    k231 p9 p25
  have k406 : c 20 = 0 → c 24 ≠ 1 → c 10 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k247 a0 hu
    let p1 := of_not_ne (fun hu => k45 p0 hu a3)
    let p2 := fun hu => k172 hu p1
    let p3 := fun hu => k250 a0 hu
    let p4 := of_not_ne (fun hu => k48 p3 a1 hu)
    let p5 := fun hu => k176 hu p4
    k19 a2 p2 p5
  have k407 : c 2 = 0 → c 24 ≠ 1 → c 48 ≠ 2 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k330 hu
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k335 hu
    let p3 := fun hu => k300 hu a4
    let p4 := of_not_ne (fun hu => k65 hu p2 p3)
    let p5 := fun hu => k208 hu p4
    let p6 := fun hu => k292 hu a4
    let p7 := fun hu => k341 hu p6
    let p8 := of_not_ne (fun hu => k27 p5 p7 hu)
    let p9 := fun hu => k211 p8 hu
    let p10 := of_not_ne (fun hu => k85 hu p1 p9)
    let p11 := fun hu => k242 hu p10
    let p12 := fun hu => k329 hu
    let p13 := fun hu => k204 p8 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k238 hu p14
    let p16 := of_not_ne (fun hu => k37 p11 p15 hu)
    let p17 := fun hu => k241 p16 hu
    let p18 := of_not_ne (fun hu => k57 p0 hu p17)
    let p19 := fun hu => k136 hu p18
    let p20 := fun hu => k352 hu a4
    let p21 := of_not_ne (fun hu => k11 hu p19 p20)
    let p22 := fun hu => k140 p21 hu
    let p23 := fun hu => k339 hu
    let p24 := of_not_ne (fun hu => k82 p22 p23 hu)
    let p25 := fun hu => k263 hu p24
    let p26 := fun hu => k406 hu a1 a3 p25
    let p27 := of_not_ne (fun hu => k396 hu a0 a1 a2 a3 a4)
    let p28 := fun hu => k295 hu p27
    let p29 := fun hu => k149 hu p27
    let p30 := fun hu => k115 a0 hu
    let p31 := of_not_ne (fun hu => k397 hu p28 p29 p30 a1 a2 a3 p16)
    let p32 := fun hu => k151 p31 hu
    let p33 := of_not_ne (fun hu => k86 hu p32 a2)
    let p34 := fun hu => k296 hu p33
    let p35 := of_not_ne (fun hu => k64 p34 hu p28)
    let p36 := fun hu => k245 hu p35
    let p37 := fun hu => k218 hu p33
    let p38 := fun hu => k158 hu p16
    let p39 := fun hu => k398 hu p36 p37 p38
    let p40 := fun hu => k99 hu p27
    let p41 := of_not_ne (fun hu => k405 p26 hu p39 p36 p40 a1 a4)
    let p42 := fun hu => k266 hu p41
    let p43 := of_not_ne (fun hu => k48 hu a1 p42)
    let p44 := fun hu => k267 p43 hu
    let p45 := of_not_ne (fun hu => k381 p41 hu p39 p38)
    let p46 := fun hu => k110 p45 hu
    let p47 := fun hu => k145 p31 hu
    let p48 := fun hu => k170 hu p27
    let p49 := fun hu => k404 hu p47 p48 p30
    k75 p44 p46 p49
  have k408 : c 46 = 0 → c 12 ≠ 0 → c 15 ≠ 1 → c 49 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k326 a0 hu
    let p1 := of_not_ne (fun hu => k89 p0 hu a3)
    let p2 := fun hu => k201 hu p1
    let p3 := fun hu => k224 hu a0
    let p4 := of_not_ne (fun hu => k31 p3 a2 hu)
    let p5 := fun hu => k193 hu p4
    k23 a1 p2 p5
  have k409 : c 0 ≠ 2 → c 19 ≠ 1 → c 3 ≠ 0 → c 2 ≠ 0 → c 20 ≠ 0 → c 24 ≠ 1 → c 48 ≠ 2 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k405 a4 hu a2 a1 a0 a5 a7)
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k335 hu
    let p3 := fun hu => k300 hu a7
    let p4 := of_not_ne (fun hu => k65 hu p2 p3)
    let p5 := fun hu => k208 hu p4
    let p6 := fun hu => k292 hu a7
    let p7 := fun hu => k341 hu p6
    let p8 := of_not_ne (fun hu => k27 p5 p7 hu)
    let p9 := fun hu => k211 p8 hu
    let p10 := of_not_ne (fun hu => k85 hu p1 p9)
    let p11 := fun hu => k242 hu p10
    let p12 := fun hu => k329 hu
    let p13 := fun hu => k204 p8 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k238 hu p14
    let p16 := of_not_ne (fun hu => k37 p11 p15 hu)
    let p17 := fun hu => k158 hu p16
    let p18 := of_not_ne (fun hu => k381 p0 hu a2 p17)
    let p19 := fun hu => k104 p18 hu
    let p20 := fun hu => k184 hu p16
    let p21 := of_not_ne (fun hu => k21 hu p19 p20)
    let p22 := fun hu => k266 hu p0
    let p23 := of_not_ne (fun hu => k48 hu a5 p22)
    let p24 := fun hu => k267 p23 hu
    let p25 := fun hu => k110 p18 hu
    let p26 := of_not_ne (fun hu => k75 p24 p25 hu)
    let p27 := fun hu => k322 hu p26
    let p28 := of_not_ne (fun hu => k367 p21 hu p27 a3)
    let p29 := fun hu => k236 hu p28
    let p30 := fun hu => k231 hu p16
    let p31 := of_not_ne (fun hu => k35 hu p29 p30)
    let p32 := fun hu => k194 hu p31
    let p33 := fun hu => k222 hu p28
    let p34 := fun hu => k394 hu a7
    let p35 := fun hu => k408 hu p32 p33 p34
    let p36 := fun hu => k113 hu p28
    let p37 := of_not_ne (fun hu => k7 a3 p36 hu)
    let p38 := fun hu => k120 p37 hu
    let p39 := of_not_ne (fun hu => k84 p35 hu p38)
    let p40 := fun hu => k294 hu p39
    let p41 := fun hu => k98 hu p39
    let p42 := of_not_ne (fun hu => k2 hu p41 a0)
    let p43 := fun hu => k91 p42 hu
    let p44 := of_not_ne (fun hu => k38 p43 a1 hu)
    let p45 := fun hu => k246 p44 hu
    let p46 := of_not_ne (fun hu => k64 hu p40 p45)
    let p47 := fun hu => k296 p46 hu
    let p48 := fun hu => k132 hu p0
    let p49 := of_not_ne (fun hu => k9 a2 hu p48)
    let p50 := fun hu => k122 p49 hu
    let p51 := of_not_ne (fun hu => k13 hu p50 p17)
    let p52 := fun hu => k153 p51 hu
    let p53 := fun hu => k214 hu p44
    let p54 := of_not_ne (fun hu => k28 p52 hu p53)
    let p55 := fun hu => k219 p54 hu
    k86 p47 p55 a6
  have k410 : c 46 = 1 → c 33 ≠ 0 → c 21 ≠ 2 → c 3 ≠ 0 → c 24 ≠ 1 → c 48 ≠ 2 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k148 hu a0
    let p1 := fun hu => k407 hu a4 a5 a6 a7
    let p2 := fun hu => k119 hu a0
    let p3 := of_not_ne (fun hu => k7 p1 p2 hu)
    let p4 := fun hu => k114 p3 hu
    let p5 := of_not_ne (fun hu => k61 a1 hu p4)
    let p6 := fun hu => k327 a0 hu
    let p7 := fun hu => k394 hu a7
    let p8 := of_not_ne (fun hu => k89 hu p6 p7)
    let p9 := fun hu => k259 hu p8
    let p10 := of_not_ne (fun hu => k42 p9 hu a2)
    let p11 := fun hu => k128 hu p10
    let p12 := of_not_ne (fun hu => k9 a3 p11 hu)
    let p13 := fun hu => k132 p12 hu
    let p14 := of_not_ne (fun hu => k391 p0 p5 p1 a4 p13 a6 a5 hu)
    let p15 := fun hu => k340 hu
    let p16 := fun hu => k335 hu
    let p17 := fun hu => k300 hu a7
    let p18 := of_not_ne (fun hu => k65 hu p16 p17)
    let p19 := fun hu => k208 hu p18
    let p20 := fun hu => k292 hu a7
    let p21 := fun hu => k341 hu p20
    let p22 := of_not_ne (fun hu => k27 p19 p21 hu)
    let p23 := fun hu => k211 p22 hu
    let p24 := of_not_ne (fun hu => k85 hu p15 p23)
    let p25 := fun hu => k242 hu p24
    let p26 := fun hu => k329 hu
    let p27 := fun hu => k204 p22 hu
    let p28 := of_not_ne (fun hu => k44 p26 hu p27)
    let p29 := fun hu => k238 hu p28
    let p30 := of_not_ne (fun hu => k37 p25 p29 hu)
    k184 p14 p30
  have k411 : c 17 = 0 → c 0 = 2 → c 3 ≠ 0 → c 24 ≠ 1 → c 48 ≠ 2 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k235 a0 hu
    let p1 := fun hu => k96 a1 hu
    let p2 := fun hu => k410 hu p0 p1 a2 a3 a4 a5 a6
    let p3 := fun hu => k99 a1 hu
    let p4 := of_not_ne (fun hu => k84 hu p2 p3)
    let p5 := fun hu => k326 p4 hu
    let p6 := fun hu => k394 hu a6
    let p7 := of_not_ne (fun hu => k89 p5 hu p6)
    let p8 := fun hu => k260 hu p7
    let p9 := of_not_ne (fun hu => k42 hu p8 p1)
    let p10 := fun hu => k256 p9 hu
    let p11 := fun hu => k194 hu a0
    let p12 := of_not_ne (fun hu => k408 p4 p11 hu p6)
    let p13 := fun hu => k222 p12 hu
    let p14 := fun hu => k224 hu p4
    let p15 := of_not_ne (fun hu => k362 a0 p13 p14 hu)
    let p16 := fun hu => k199 p15 hu
    let p17 := of_not_ne (fun hu => k51 p10 hu p16)
    let p18 := fun hu => k232 a0 hu
    let p19 := of_not_ne (fun hu => k400 p17 hu p18 a3)
    let p20 := fun hu => k230 a0 hu
    let p21 := fun hu => k329 hu
    let p22 := fun hu => k335 hu
    let p23 := fun hu => k300 hu a6
    let p24 := of_not_ne (fun hu => k65 hu p22 p23)
    let p25 := fun hu => k208 hu p24
    let p26 := fun hu => k292 hu a6
    let p27 := fun hu => k341 hu p26
    let p28 := of_not_ne (fun hu => k27 p25 p27 hu)
    let p29 := fun hu => k204 p28 hu
    let p30 := of_not_ne (fun hu => k44 p21 hu p29)
    let p31 := fun hu => k238 hu p30
    let p32 := of_not_ne (fun hu => k37 p20 p31 hu)
    let p33 := fun hu => k158 hu p32
    let p34 := of_not_ne (fun hu => k381 p19 hu a2 p33)
    let p35 := fun hu => k104 p34 hu
    let p36 := of_not_ne (fun hu => k61 p0 p13 hu)
    let p37 := fun hu => k187 hu p36
    let p38 := of_not_ne (fun hu => k21 hu p35 p37)
    let p39 := fun hu => k254 hu p17
    let p40 := of_not_ne (fun hu => k40 p18 p39 hu)
    let p41 := fun hu => k252 p40 hu
    let p42 := of_not_ne (fun hu => k48 hu a3 p41)
    let p43 := fun hu => k267 p42 hu
    let p44 := fun hu => k110 p34 hu
    let p45 := of_not_ne (fun hu => k75 p43 p44 hu)
    let p46 := fun hu => k322 hu p45
    let p47 := fun hu => k407 hu a3 a4 a5 a6
    k367 p38 p13 p46 p47
  have k412 : c 1 = 1 → c 42 ≠ 0 → c 33 ≠ 1 → c 2 ≠ 0 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k104 a0 hu
    let p1 := of_not_ne (fun hu => k21 hu p0 a4)
    let p2 := fun hu => k110 a0 hu
    let p3 := of_not_ne (fun hu => k75 a1 p2 hu)
    let p4 := fun hu => k322 hu p3
    k367 p1 a2 p4 a3
  have k413 : c 0 = 2 → c 3 ≠ 0 → c 24 ≠ 1 → c 48 ≠ 2 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k330 hu
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k335 hu
    let p3 := fun hu => k300 hu a5
    let p4 := of_not_ne (fun hu => k65 hu p2 p3)
    let p5 := fun hu => k208 hu p4
    let p6 := fun hu => k292 hu a5
    let p7 := fun hu => k341 hu p6
    let p8 := of_not_ne (fun hu => k27 p5 p7 hu)
    let p9 := fun hu => k211 p8 hu
    let p10 := of_not_ne (fun hu => k85 hu p1 p9)
    let p11 := fun hu => k242 hu p10
    let p12 := fun hu => k329 hu
    let p13 := fun hu => k204 p8 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k238 hu p14
    let p16 := of_not_ne (fun hu => k37 p11 p15 hu)
    let p17 := fun hu => k241 p16 hu
    let p18 := of_not_ne (fun hu => k57 p0 hu p17)
    let p19 := fun hu => k136 hu p18
    let p20 := fun hu => k352 hu a5
    let p21 := of_not_ne (fun hu => k11 hu p19 p20)
    let p22 := fun hu => k140 p21 hu
    let p23 := fun hu => k339 hu
    let p24 := of_not_ne (fun hu => k82 p22 p23 hu)
    let p25 := fun hu => k263 hu p24
    let p26 := fun hu => k406 hu a2 a4 p25
    let p27 := fun hu => k411 hu a0 a1 a2 a3 a4 a5
    let p28 := fun hu => k231 hu p16
    let p29 := of_not_ne (fun hu => k35 p27 hu p28)
    let p30 := fun hu => k233 p29 hu
    let p31 := of_not_ne (fun hu => k40 p26 p30 hu)
    let p32 := fun hu => k252 p31 hu
    let p33 := of_not_ne (fun hu => k48 hu a2 p32)
    let p34 := fun hu => k267 p33 hu
    let p35 := fun hu => k236 p29 hu
    let p36 := fun hu => k407 hu a2 a3 a4 a5
    let p37 := fun hu => k184 hu p16
    let p38 := fun hu => k412 hu p34 p35 p36 p37
    let p39 := fun hu => k158 hu p16
    let p40 := fun hu => k381 hu p38 a1 p39
    let p41 := fun hu => k400 hu p40 p26 a2
    let p42 := fun hu => k255 p31 hu
    let p43 := of_not_ne (fun hu => k51 hu p41 p42)
    let p44 := fun hu => k256 hu p43
    let p45 := fun hu => k96 a0 hu
    let p46 := of_not_ne (fun hu => k42 p44 hu p45)
    let p47 := fun hu => k260 p46 hu
    let p48 := fun hu => k394 hu a5
    let p49 := of_not_ne (fun hu => k89 hu p47 p48)
    let p50 := fun hu => k326 hu p49
    let p51 := fun hu => k99 a0 hu
    let p52 := of_not_ne (fun hu => k84 p50 hu p51)
    let p53 := fun hu => k225 hu p52
    let p54 := of_not_ne (fun hu => k383 a1 p29 p16 p26 a4 p51 hu)
    let p55 := fun hu => k193 p54 hu
    let p56 := of_not_ne (fun hu => k31 hu p53 p55)
    let p57 := of_not_ne (fun hu => k410 p52 hu p45 a1 a2 a3 a4 a5)
    k221 p56 p57
  have k414 : c 46 = 1 → c 15 ≠ 2 → c 3 ≠ 0 → c 24 ≠ 1 → c 48 ≠ 2 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k413 hu a2 a3 a4 a5 a6
    let p1 := fun hu => k225 hu a0
    let p2 := of_not_ne (fun hu => k31 hu p1 a1)
    let p3 := fun hu => k221 p2 hu
    let p4 := of_not_ne (fun hu => k410 a0 p3 hu a2 a3 a4 a5 a6)
    let p5 := fun hu => k129 hu p4
    let p6 := of_not_ne (fun hu => k9 a2 hu p5)
    let p7 := fun hu => k125 p6 hu
    let p8 := fun hu => k407 hu a3 a4 a5 a6
    let p9 := of_not_ne (fun hu => k409 p0 p7 a2 p8 hu a3 a4 a6)
    let p10 := fun hu => k232 hu p9
    let p11 := fun hu => k119 hu a0
    let p12 := of_not_ne (fun hu => k7 p8 p11 hu)
    let p13 := fun hu => k114 p12 hu
    let p14 := of_not_ne (fun hu => k61 p3 hu p13)
    let p15 := fun hu => k236 hu p14
    let p16 := fun hu => k340 hu
    let p17 := fun hu => k335 hu
    let p18 := fun hu => k300 hu a6
    let p19 := of_not_ne (fun hu => k65 hu p17 p18)
    let p20 := fun hu => k208 hu p19
    let p21 := fun hu => k292 hu a6
    let p22 := fun hu => k341 hu p21
    let p23 := of_not_ne (fun hu => k27 p20 p22 hu)
    let p24 := fun hu => k211 p23 hu
    let p25 := of_not_ne (fun hu => k85 hu p16 p24)
    let p26 := fun hu => k242 hu p25
    let p27 := fun hu => k329 hu
    let p28 := fun hu => k204 p23 hu
    let p29 := of_not_ne (fun hu => k44 p27 hu p28)
    let p30 := fun hu => k238 hu p29
    let p31 := of_not_ne (fun hu => k37 p26 p30 hu)
    let p32 := fun hu => k231 hu p31
    k35 p10 p15 p32
  have k415 : c 46 = 2 → c 34 ≠ 1 → c 24 ≠ 1 → c 48 ≠ 2 → c 10 ≠ 0 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k295 hu a0
    let p1 := of_not_ne (fun hu => k64 hu a1 p0)
    let p2 := fun hu => k296 p1 hu
    let p3 := of_not_ne (fun hu => k86 p2 hu a3)
    let p4 := fun hu => k151 hu p3
    let p5 := fun hu => k149 hu a0
    let p6 := of_not_ne (fun hu => k397 p4 p0 p5 hu a2 a3 a4 a5)
    let p7 := fun hu => k162 hu p6
    let p8 := fun hu => k170 hu a0
    let p9 := of_not_ne (fun hu => k17 p7 hu p8)
    let p10 := of_not_ne (fun hu => k12 hu p4 p5)
    let p11 := fun hu => k144 p10 hu
    let p12 := fun hu => k387 hu p4 a4 a3
    let p13 := of_not_ne (fun hu => k79 p11 hu p12)
    k166 p9 p13
  have k416 : c 3 ≠ 0 → c 24 ≠ 1 → c 48 ≠ 2 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k413 hu a0 a1 a2 a3 a4
    let p1 := fun hu => k407 hu a1 a2 a3 a4
    let p2 := fun hu => k330 hu
    let p3 := fun hu => k340 hu
    let p4 := fun hu => k335 hu
    let p5 := fun hu => k300 hu a4
    let p6 := of_not_ne (fun hu => k65 hu p4 p5)
    let p7 := fun hu => k208 hu p6
    let p8 := fun hu => k292 hu a4
    let p9 := fun hu => k341 hu p8
    let p10 := of_not_ne (fun hu => k27 p7 p9 hu)
    let p11 := fun hu => k211 p10 hu
    let p12 := of_not_ne (fun hu => k85 hu p3 p11)
    let p13 := fun hu => k242 hu p12
    let p14 := fun hu => k329 hu
    let p15 := fun hu => k204 p10 hu
    let p16 := of_not_ne (fun hu => k44 p14 hu p15)
    let p17 := fun hu => k238 hu p16
    let p18 := of_not_ne (fun hu => k37 p13 p17 hu)
    let p19 := fun hu => k241 p18 hu
    let p20 := of_not_ne (fun hu => k57 p2 hu p19)
    let p21 := fun hu => k136 hu p20
    let p22 := fun hu => k352 hu a4
    let p23 := of_not_ne (fun hu => k11 hu p21 p22)
    let p24 := fun hu => k140 p23 hu
    let p25 := fun hu => k339 hu
    let p26 := of_not_ne (fun hu => k82 p24 p25 hu)
    let p27 := fun hu => k263 hu p26
    let p28 := fun hu => k406 hu a1 a3 p27
    let p29 := of_not_ne (fun hu => k409 p0 hu a0 p1 p28 a1 a2 a4)
    let p30 := fun hu => k92 hu p29
    let p31 := of_not_ne (fun hu => k2 hu p30 p0)
    let p32 := fun hu => k97 p31 hu
    let p33 := fun hu => k245 p29 hu
    let p34 := fun hu => k415 hu p33 a1 a2 a3 p18
    let p35 := of_not_ne (fun hu => k84 p32 hu p34)
    let p36 := fun hu => k125 hu p29
    let p37 := of_not_ne (fun hu => k9 a0 p36 hu)
    let p38 := fun hu => k129 p37 hu
    let p39 := of_not_ne (fun hu => k410 p35 hu p38 a0 a1 a2 a3 a4)
    let p40 := fun hu => k235 hu p39
    let p41 := fun hu => k132 p37 hu
    let p42 := of_not_ne (fun hu => k414 p35 hu a0 a1 a2 a3 a4)
    let p43 := fun hu => k193 hu p42
    let p44 := fun hu => k358 hu a1 p28 p41 p43
    let p45 := fun hu => k231 hu p18
    k35 p40 p44 p45
  have k417 : c 46 = 0 → c 0 ≠ 2 → c 3 = 0 → c 48 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k293 hu a0
    let p1 := fun hu => k124 a2 hu
    let p2 := fun hu => k97 hu a0
    let p3 := of_not_ne (fun hu => k2 p2 hu a1)
    let p4 := fun hu => k92 p3 hu
    let p5 := of_not_ne (fun hu => k38 p1 p4 hu)
    let p6 := fun hu => k246 p5 hu
    let p7 := of_not_ne (fun hu => k64 p0 hu p6)
    let p8 := of_not_ne (fun hu => k398 a2 p4 hu a4)
    let p9 := fun hu => k218 p8 hu
    let p10 := of_not_ne (fun hu => k86 p9 hu a3)
    k297 p7 p10
  have k418 : c 34 = 1 → c 3 = 0 → c 48 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k245 hu a0
    let p1 := of_not_ne (fun hu => k398 a1 p0 hu a3)
    let p2 := fun hu => k297 a0 hu
    let p3 := of_not_ne (fun hu => k86 hu p2 a2)
    k218 p1 p3
  have k419 : c 46 = 1 → c 12 ≠ 1 → c 15 ≠ 0 → c 49 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k327 a0 hu
    let p1 := of_not_ne (fun hu => k89 hu p0 a3)
    let p2 := fun hu => k200 hu p1
    let p3 := fun hu => k225 hu a0
    let p4 := of_not_ne (fun hu => k31 a2 p3 hu)
    let p5 := fun hu => k193 hu p4
    k23 p2 a1 p5
  have k420 : c 46 = 0 → c 3 = 0 → c 48 ≠ 2 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k340 hu
    let p1 := fun hu => k335 hu
    let p2 := fun hu => k300 hu a3
    let p3 := of_not_ne (fun hu => k65 hu p1 p2)
    let p4 := fun hu => k208 hu p3
    let p5 := fun hu => k292 hu a3
    let p6 := fun hu => k341 hu p5
    let p7 := of_not_ne (fun hu => k27 p4 p6 hu)
    let p8 := fun hu => k211 p7 hu
    let p9 := of_not_ne (fun hu => k85 hu p0 p8)
    let p10 := fun hu => k242 hu p9
    let p11 := fun hu => k329 hu
    let p12 := fun hu => k204 p7 hu
    let p13 := of_not_ne (fun hu => k44 p11 hu p12)
    let p14 := fun hu => k238 hu p13
    let p15 := fun hu => k127 a1 hu
    let p16 := fun hu => k326 a0 hu
    let p17 := fun hu => k394 hu a3
    let p18 := of_not_ne (fun hu => k89 p16 hu p17)
    let p19 := fun hu => k260 hu p18
    let p20 := of_not_ne (fun hu => k42 p15 p19 hu)
    let p21 := fun hu => k96 hu p20
    let p22 := of_not_ne (fun hu => k417 a0 p21 a1 a2 hu)
    let p23 := fun hu => k158 p22 hu
    k37 p10 p14 p23
  have k421 : c 24 ≠ 1 → c 48 ≠ 2 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k416 hu a0 a1 a2 a3)
    let p1 := fun hu => k420 hu p0 a1 a3
    let p2 := fun hu => k340 hu
    let p3 := fun hu => k335 hu
    let p4 := fun hu => k300 hu a3
    let p5 := of_not_ne (fun hu => k65 hu p3 p4)
    let p6 := fun hu => k208 hu p5
    let p7 := fun hu => k292 hu a3
    let p8 := fun hu => k341 hu p7
    let p9 := of_not_ne (fun hu => k27 p6 p8 hu)
    let p10 := fun hu => k211 p9 hu
    let p11 := of_not_ne (fun hu => k85 hu p2 p10)
    let p12 := fun hu => k242 hu p11
    let p13 := fun hu => k329 hu
    let p14 := fun hu => k204 p9 hu
    let p15 := of_not_ne (fun hu => k44 p13 hu p14)
    let p16 := fun hu => k238 hu p15
    let p17 := of_not_ne (fun hu => k37 p12 p16 hu)
    let p18 := fun hu => k158 hu p17
    let p19 := fun hu => k418 hu p0 a1 p18
    let p20 := fun hu => k415 hu p19 a0 a1 a2 p17
    let p21 := of_not_ne (fun hu => k84 p1 hu p20)
    let p22 := fun hu => k121 p0 hu
    let p23 := of_not_ne (fun hu => k13 p22 hu p18)
    let p24 := fun hu => k101 hu p23
    let p25 := fun hu => k148 hu p21
    let p26 := fun hu => k385 hu p25 a0 a2 a1
    let p27 := fun hu => k184 hu p17
    let p28 := fun hu => k388 hu p24 p26 p27
    let p29 := fun hu => k407 hu a0 a1 a2 a3
    let p30 := fun hu => k357 hu p28 p29 p27
    let p31 := fun hu => k119 hu p21
    let p32 := of_not_ne (fun hu => k7 p29 p31 hu)
    let p33 := fun hu => k114 p32 hu
    let p34 := of_not_ne (fun hu => k61 hu p30 p33)
    let p35 := fun hu => k221 hu p34
    let p36 := fun hu => k394 hu a3
    let p37 := of_not_ne (fun hu => k419 p21 hu p35 p36)
    let p38 := fun hu => k235 hu p34
    let p39 := fun hu => k231 hu p17
    let p40 := of_not_ne (fun hu => k35 p38 hu p39)
    k195 p37 p40
  have k422 : c 33 = 0 → c 46 = 1 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k340 hu
    let p1 := fun hu => k335 hu
    let p2 := fun hu => k300 hu a2
    let p3 := of_not_ne (fun hu => k65 hu p1 p2)
    let p4 := fun hu => k208 hu p3
    let p5 := fun hu => k292 hu a2
    let p6 := fun hu => k341 hu p5
    let p7 := of_not_ne (fun hu => k27 p4 p6 hu)
    let p8 := fun hu => k211 p7 hu
    let p9 := of_not_ne (fun hu => k85 hu p0 p8)
    let p10 := fun hu => k242 hu p9
    let p11 := fun hu => k329 hu
    let p12 := fun hu => k204 p7 hu
    let p13 := of_not_ne (fun hu => k44 p11 hu p12)
    let p14 := fun hu => k238 hu p13
    let p15 := fun hu => k235 hu a0
    let p16 := fun hu => k221 hu a0
    let p17 := fun hu => k394 hu a2
    let p18 := of_not_ne (fun hu => k419 a1 hu p16 p17)
    let p19 := fun hu => k195 p18 hu
    let p20 := of_not_ne (fun hu => k35 p15 p19 hu)
    let p21 := fun hu => k231 p20 hu
    k37 p10 p14 p21
  have k423 : c 3 = 0 → c 41 ≠ 0 → c 9 ≠ 1 → c 43 ≠ 2 → c 26 ≠ 1 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k121 a0 hu
    let p1 := fun hu => k158 hu a5
    let p2 := of_not_ne (fun hu => k13 p0 hu p1)
    let p3 := fun hu => k101 hu p2
    let p4 := fun hu => k130 a0 hu
    let p5 := of_not_ne (fun hu => k53 p4 a4 hu)
    let p6 := fun hu => k108 hu p5
    let p7 := of_not_ne (fun hu => k3 hu p3 p6)
    let p8 := fun hu => k109 p7 hu
    let p9 := fun hu => k184 hu a5
    let p10 := fun hu => k388 hu p3 p8 p9
    let p11 := fun hu => k395 hu a3 p8 a2
    k71 a1 p10 p11
  have k424 : c 21 = 2 → c 3 ≠ 0 → c 46 = 1 → c 48 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k294 hu a2
    let p1 := fun hu => k98 hu a2
    let p2 := fun hu => k96 hu a0
    let p3 := of_not_ne (fun hu => k2 hu p1 p2)
    let p4 := fun hu => k91 p3 hu
    let p5 := fun hu => k129 hu a0
    let p6 := of_not_ne (fun hu => k9 a1 hu p5)
    let p7 := fun hu => k125 p6 hu
    let p8 := of_not_ne (fun hu => k38 p4 p7 hu)
    let p9 := fun hu => k246 p8 hu
    let p10 := of_not_ne (fun hu => k64 hu p0 p9)
    let p11 := fun hu => k296 p10 hu
    let p12 := fun hu => k122 p6 hu
    let p13 := of_not_ne (fun hu => k13 hu p12 a4)
    let p14 := fun hu => k153 p13 hu
    let p15 := fun hu => k214 hu p8
    let p16 := of_not_ne (fun hu => k28 p14 hu p15)
    let p17 := fun hu => k219 p16 hu
    k86 p11 p17 a3
  have k425 : c 17 = 1 → c 33 ≠ 0 → c 21 ≠ 0 → c 46 = 1 → c 43 ≠ 2 → c 26 ≠ 1 → c 48 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k119 hu a3
    let p1 := fun hu => k236 a0 hu
    let p2 := of_not_ne (fun hu => k61 a1 p1 hu)
    let p3 := fun hu => k114 hu p2
    let p4 := of_not_ne (fun hu => k7 hu p0 p3)
    let p5 := fun hu => k115 p4 hu
    let p6 := fun hu => k169 hu a3
    let p7 := fun hu => k423 hu p5 p6 a4 a5 a7
    let p8 := fun hu => k158 hu a7
    let p9 := fun hu => k424 hu p7 a3 a6 p8
    let p10 := of_not_ne (fun hu => k42 a2 hu p9)
    let p11 := fun hu => k257 p10 hu
    let p12 := fun hu => k225 hu a3
    let p13 := of_not_ne (fun hu => k374 a0 p12 a1 hu)
    let p14 := fun hu => k199 p13 hu
    let p15 := of_not_ne (fun hu => k51 hu p11 p14)
    let p16 := fun hu => k270 p15 hu
    let p17 := fun hu => k128 hu p10
    let p18 := of_not_ne (fun hu => k9 p7 p17 hu)
    let p19 := fun hu => k132 p18 hu
    k53 p16 a5 p19
  have k426 : c 3 ≠ 0 → c 25 ≠ 2 → c 21 ≠ 0 → c 46 = 1 → c 26 ≠ 1 → c 48 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k424 hu a0 a3 a5 a6
    let p1 := of_not_ne (fun hu => k42 a2 hu p0)
    let p2 := fun hu => k257 p1 hu
    let p3 := of_not_ne (fun hu => k51 hu p2 a1)
    let p4 := fun hu => k270 p3 hu
    let p5 := fun hu => k128 hu p1
    let p6 := of_not_ne (fun hu => k9 a0 p5 hu)
    let p7 := fun hu => k132 p6 hu
    k53 p4 a4 p7
  have k427 : c 46 = 1 → c 43 ≠ 2 → c 26 ≠ 1 → c 20 ≠ 1 → c 48 ≠ 2 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k422 hu a0 a5
    let p1 := fun hu => k327 a0 hu
    let p2 := fun hu => k394 hu a5
    let p3 := of_not_ne (fun hu => k89 hu p1 p2)
    let p4 := fun hu => k259 hu p3
    let p5 := fun hu => k340 hu
    let p6 := fun hu => k335 hu
    let p7 := fun hu => k300 hu a5
    let p8 := of_not_ne (fun hu => k65 hu p6 p7)
    let p9 := fun hu => k208 hu p8
    let p10 := fun hu => k292 hu a5
    let p11 := fun hu => k341 hu p10
    let p12 := of_not_ne (fun hu => k27 p9 p11 hu)
    let p13 := fun hu => k211 p12 hu
    let p14 := of_not_ne (fun hu => k85 hu p5 p13)
    let p15 := fun hu => k242 hu p14
    let p16 := fun hu => k329 hu
    let p17 := fun hu => k204 p12 hu
    let p18 := of_not_ne (fun hu => k44 p16 hu p17)
    let p19 := fun hu => k238 hu p18
    let p20 := of_not_ne (fun hu => k37 p15 p19 hu)
    let p21 := fun hu => k425 hu p0 p4 a0 a1 a2 a4 p20
    let p22 := fun hu => k231 hu p20
    let p23 := of_not_ne (fun hu => k35 hu p21 p22)
    let p24 := fun hu => k232 p23 hu
    let p25 := of_not_ne (fun hu => k40 p24 a3 hu)
    let p26 := fun hu => k255 p25 hu
    let p27 := fun hu => k158 hu p20
    let p28 := of_not_ne (fun hu => k426 hu p26 p4 a0 a2 a4 p27)
    let p29 := fun hu => k169 hu a0
    let p30 := of_not_ne (fun hu => k423 p28 hu p29 a1 a2 p20)
    let p31 := fun hu => k115 hu p30
    let p32 := fun hu => k119 hu a0
    let p33 := of_not_ne (fun hu => k7 p31 p32 hu)
    let p34 := fun hu => k72 p30 hu
    let p35 := fun hu => k184 hu p20
    let p36 := fun hu => k357 hu p34 p31 p35
    let p37 := of_not_ne (fun hu => k61 p0 p36 hu)
    k114 p33 p37
  have k428 : c 41 = 0 → c 1 ≠ 0 → c 2 ≠ 0 → c 42 ≠ 1 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k320 a0 hu
    let p1 := fun hu => k72 a0 hu
    let p2 := fun hu => k357 hu p1 a2 a4
    let p3 := fun hu => k412 hu p0 p2 a2 a4
    let p4 := of_not_ne (fun hu => k3 a1 p3 hu)
    let p5 := of_not_ne (fun hu => k75 p0 a3 hu)
    k111 p4 p5
  have k429 : c 41 = 2 → c 9 ≠ 0 → c 43 ≠ 2 → c 42 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k322 a0 hu
    let p1 := of_not_ne (fun hu => k75 hu a3 p0)
    let p2 := fun hu => k323 p1 hu
    let p3 := fun hu => k164 hu a0
    let p4 := of_not_ne (fun hu => k17 a1 hu p3)
    let p5 := fun hu => k166 p4 hu
    k79 p2 p5 a2
  have k430 : c 33 = 1 → c 46 = 0 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k340 hu
    let p1 := fun hu => k335 hu
    let p2 := fun hu => k300 hu a2
    let p3 := of_not_ne (fun hu => k65 hu p1 p2)
    let p4 := fun hu => k208 hu p3
    let p5 := fun hu => k292 hu a2
    let p6 := fun hu => k341 hu p5
    let p7 := of_not_ne (fun hu => k27 p4 p6 hu)
    let p8 := fun hu => k211 p7 hu
    let p9 := of_not_ne (fun hu => k85 hu p0 p8)
    let p10 := fun hu => k242 hu p9
    let p11 := fun hu => k329 hu
    let p12 := fun hu => k204 p7 hu
    let p13 := of_not_ne (fun hu => k44 p11 hu p12)
    let p14 := fun hu => k238 hu p13
    let p15 := fun hu => k222 hu a0
    let p16 := fun hu => k394 hu a2
    let p17 := of_not_ne (fun hu => k408 a1 hu p15 p16)
    let p18 := fun hu => k194 p17 hu
    let p19 := fun hu => k236 hu a0
    let p20 := of_not_ne (fun hu => k35 p18 p19 hu)
    let p21 := fun hu => k231 p20 hu
    k37 p10 p14 p21
  have k431 : c 46 = 0 → c 43 ≠ 2 → c 42 ≠ 1 → c 26 ≠ 1 → c 48 ≠ 2 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k430 hu a0 a5
    let p1 := fun hu => k168 hu a0
    let p2 := fun hu => k429 hu p1 a1 a2
    let p3 := fun hu => k118 hu a0
    let p4 := fun hu => k367 hu p0 p2 p3
    let p5 := fun hu => k340 hu
    let p6 := fun hu => k335 hu
    let p7 := fun hu => k300 hu a5
    let p8 := of_not_ne (fun hu => k65 hu p6 p7)
    let p9 := fun hu => k208 hu p8
    let p10 := fun hu => k292 hu a5
    let p11 := fun hu => k341 hu p10
    let p12 := of_not_ne (fun hu => k27 p9 p11 hu)
    let p13 := fun hu => k211 p12 hu
    let p14 := of_not_ne (fun hu => k85 hu p5 p13)
    let p15 := fun hu => k242 hu p14
    let p16 := fun hu => k329 hu
    let p17 := fun hu => k204 p12 hu
    let p18 := of_not_ne (fun hu => k44 p16 hu p17)
    let p19 := fun hu => k238 hu p18
    let p20 := of_not_ne (fun hu => k37 p15 p19 hu)
    let p21 := fun hu => k184 hu p20
    let p22 := of_not_ne (fun hu => k21 p4 hu p21)
    let p23 := fun hu => k189 p22 hu
    let p24 := of_not_ne (fun hu => k71 hu p23 p2)
    let p25 := fun hu => k104 hu p22
    let p26 := fun hu => k420 a0 hu a4 a5
    let p27 := fun hu => k158 hu p20
    let p28 := fun hu => k381 hu p25 p26 p27
    let p29 := of_not_ne (fun hu => k53 hu a3 p28)
    let p30 := fun hu => k106 hu p29
    k428 p24 p30 p3 a2 p21
  have k432 : c 2 ≠ 0 → c 41 ≠ 2 → c 34 ≠ 2 → c 9 ≠ 2 → c 6 ≠ 2 → c 2 ≠ 2 → c 43 ≠ 2 → c 42 ≠ 1 → c 26 ≠ 1 → c 48 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => k7 a0 hu a5)
    let p1 := fun hu => k116 p0 hu
    let p2 := of_not_ne (fun hu => k71 hu p1 a1)
    let p3 := fun hu => k184 hu a10
    let p4 := of_not_ne (fun hu => k428 p2 hu a0 a7 p3)
    let p5 := fun hu => k106 p4 hu
    let p6 := of_not_ne (fun hu => k53 p5 a8 hu)
    let p7 := fun hu => k113 p0 hu
    let p8 := fun hu => k367 hu p7 a1 a0
    let p9 := of_not_ne (fun hu => k21 p8 hu p3)
    let p10 := fun hu => k104 hu p9
    let p11 := fun hu => k158 hu a10
    let p12 := of_not_ne (fun hu => k381 p6 p10 hu p11)
    let p13 := fun hu => k418 hu p12 a9 p11
    let p14 := of_not_ne (fun hu => k64 hu p13 a2)
    let p15 := fun hu => k296 p14 hu
    let p16 := fun hu => k162 hu p2
    let p17 := of_not_ne (fun hu => k17 p16 hu a3)
    let p18 := fun hu => k166 p17 hu
    let p19 := of_not_ne (fun hu => k79 hu p18 a6)
    let p20 := fun hu => k144 hu p19
    let p21 := of_not_ne (fun hu => k12 p20 hu a4)
    let p22 := fun hu => k151 p21 hu
    k86 p15 p22 a9
  have k433 : c 3 = 2 → c 21 ≠ 1 → c 19 ≠ 0 → c 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k129 a0 hu
    let p1 := of_not_ne (fun hu => k42 hu a1 p0)
    let p2 := fun hu => k94 hu p1
    let p3 := fun hu => k126 a0 hu
    let p4 := of_not_ne (fun hu => k38 a2 hu p3)
    let p5 := fun hu => k92 hu p4
    k2 p2 p5 a3
  have k434 : c 3 = 1 → c 19 ≠ 0 → c 14 ≠ 1 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k122 a0 hu
    let p1 := of_not_ne (fun hu => k13 hu p0 a3)
    let p2 := fun hu => k153 p1 hu
    let p3 := fun hu => k125 a0 hu
    let p4 := of_not_ne (fun hu => k38 a1 p3 hu)
    let p5 := fun hu => k214 hu p4
    k28 p2 a2 p5
  have k435 : c 1 ≠ 1 → c 12 ≠ 0 → c 25 ≠ 1 → c 3 ≠ 0 → c 2 ≠ 1 → c 24 = 1 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k265 a5 hu
    let p1 := fun hu => k158 hu a6
    let p2 := fun hu => k381 hu a0 a3 p1
    let p3 := of_not_ne (fun hu => k53 hu p0 p2)
    let p4 := fun hu => k270 hu p3
    let p5 := of_not_ne (fun hu => k51 p4 a2 hu)
    let p6 := fun hu => k199 hu p5
    let p7 := of_not_ne (fun hu => k23 a1 hu p6)
    let p8 := fun hu => k268 a5 hu
    let p9 := fun hu => k49 hu a5
    let p10 := fun hu => k251 hu a5
    let p11 := of_not_ne (fun hu => k350 p2 p8 p9 p10 a0 hu a4 p6 a6)
    k192 p7 p11
  have k436 : c 41 ≠ 2 → c 43 ≠ 2 → c 42 ≠ 1 → c 26 ≠ 1 → c 20 ≠ 1 → c 24 ≠ 0 → c 48 ≠ 2 → c 50 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k431 hu a1 a2 a3 a6 a7
    let p1 := fun hu => k427 hu a1 a3 a4 a6 a7
    let p2 := of_not_ne (fun hu => k84 p0 p1 hu)
    let p3 := fun hu => k295 hu p2
    let p4 := fun hu => k170 hu p2
    let p5 := fun hu => k149 hu p2
    let p6 := fun hu => k120 hu p2
    let p7 := fun hu => k340 hu
    let p8 := fun hu => k335 hu
    let p9 := fun hu => k300 hu a7
    let p10 := of_not_ne (fun hu => k65 hu p8 p9)
    let p11 := fun hu => k208 hu p10
    let p12 := fun hu => k292 hu a7
    let p13 := fun hu => k341 hu p12
    let p14 := of_not_ne (fun hu => k27 p11 p13 hu)
    let p15 := fun hu => k211 p14 hu
    let p16 := of_not_ne (fun hu => k85 hu p7 p15)
    let p17 := fun hu => k242 hu p16
    let p18 := fun hu => k329 hu
    let p19 := fun hu => k204 p14 hu
    let p20 := of_not_ne (fun hu => k44 p18 hu p19)
    let p21 := fun hu => k238 hu p20
    let p22 := of_not_ne (fun hu => k37 p17 p21 hu)
    let p23 := of_not_ne (fun hu => k432 hu a0 p3 p4 p5 p6 a1 a2 a3 a6 p22)
    let p24 := fun hu => k115 p23 hu
    let p25 := of_not_ne (fun hu => k71 p24 hu a0)
    let p26 := fun hu => k163 hu p25
    let p27 := fun hu => k423 hu p24 p26 a1 a3 p22
    let p28 := of_not_ne (fun hu => k17 hu p26 p4)
    let p29 := fun hu => k165 p28 hu
    let p30 := of_not_ne (fun hu => k79 p29 hu a1)
    let p31 := fun hu => k145 hu p30
    let p32 := of_not_ne (fun hu => k12 hu p31 p5)
    let p33 := fun hu => k150 p32 hu
    let p34 := of_not_ne (fun hu => k86 p33 hu a6)
    let p35 := fun hu => k297 hu p34
    let p36 := of_not_ne (fun hu => k64 hu p35 p3)
    let p37 := fun hu => k244 hu p36
    let p38 := fun hu => k219 hu p34
    let p39 := fun hu => k158 hu p22
    let p40 := fun hu => k434 hu p37 p38 p39
    let p41 := of_not_ne (fun hu => k9 p27 p40 hu)
    let p42 := fun hu => k99 hu p2
    let p43 := of_not_ne (fun hu => k433 p41 hu p37 p42)
    let p44 := fun hu => k260 p43 hu
    let p45 := fun hu => k394 hu a7
    let p46 := of_not_ne (fun hu => k89 hu p44 p45)
    let p47 := fun hu => k200 hu p46
    let p48 := fun hu => k132 p41 hu
    let p49 := of_not_ne (fun hu => k53 hu a3 p48)
    let p50 := fun hu => k270 hu p49
    let p51 := fun hu => k257 p43 hu
    let p52 := of_not_ne (fun hu => k51 p50 p51 hu)
    let p53 := fun hu => k199 hu p52
    let p54 := of_not_ne (fun hu => k23 p47 hu p53)
    let p55 := fun hu => k348 hu p48 a5 a4 p53
    let p56 := fun hu => k231 hu p22
    let p57 := of_not_ne (fun hu => k35 p55 hu p56)
    k195 p54 p57
  have k437 : c 48 ≠ 2 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k421 hu a0 a1 a2)
    let p1 := fun hu => k175 hu p0
    let p2 := of_not_ne (fun hu => k19 a1 p1 hu)
    let p3 := fun hu => k179 p2 hu
    let p4 := fun hu => k268 p0 hu
    let p5 := fun hu => k265 p0 hu
    let p6 := fun hu => k251 hu p0
    let p7 := fun hu => k49 hu p0
    let p8 := of_not_ne (fun hu => k436 hu p3 p4 p5 p6 p7 a0 a2)
    let p9 := fun hu => k73 hu p8
    let p10 := of_not_ne (fun hu => k429 p8 hu p3 p4)
    let p11 := fun hu => k18 p10 hu
    let p12 := fun hu => k340 hu
    let p13 := fun hu => k335 hu
    let p14 := fun hu => k300 hu a2
    let p15 := of_not_ne (fun hu => k65 hu p13 p14)
    let p16 := fun hu => k208 hu p15
    let p17 := fun hu => k292 hu a2
    let p18 := fun hu => k341 hu p17
    let p19 := of_not_ne (fun hu => k27 p16 p18 hu)
    let p20 := fun hu => k211 p19 hu
    let p21 := of_not_ne (fun hu => k85 hu p12 p20)
    let p22 := fun hu => k242 hu p21
    let p23 := fun hu => k329 hu
    let p24 := fun hu => k204 p19 hu
    let p25 := of_not_ne (fun hu => k44 p23 hu p24)
    let p26 := fun hu => k238 hu p25
    let p27 := of_not_ne (fun hu => k37 p22 p26 hu)
    let p28 := fun hu => k423 hu p9 p11 p3 p5 p27
    let p29 := fun hu => k165 p10 hu
    let p30 := of_not_ne (fun hu => k79 p29 hu p3)
    let p31 := fun hu => k145 hu p30
    let p32 := fun hu => k431 hu p3 p4 p5 a0 a2
    let p33 := fun hu => k427 hu p3 p5 p6 a0 a2
    let p34 := of_not_ne (fun hu => k84 p32 p33 hu)
    let p35 := fun hu => k149 hu p34
    let p36 := of_not_ne (fun hu => k12 hu p31 p35)
    let p37 := fun hu => k150 p36 hu
    let p38 := of_not_ne (fun hu => k86 p37 hu a0)
    let p39 := fun hu => k297 hu p38
    let p40 := fun hu => k295 hu p34
    let p41 := of_not_ne (fun hu => k64 hu p39 p40)
    let p42 := fun hu => k244 hu p41
    let p43 := fun hu => k219 hu p38
    let p44 := fun hu => k158 hu p27
    let p45 := fun hu => k434 hu p42 p43 p44
    let p46 := of_not_ne (fun hu => k9 p28 p45 hu)
    let p47 := fun hu => k99 hu p34
    let p48 := of_not_ne (fun hu => k433 p46 hu p42 p47)
    let p49 := fun hu => k260 p48 hu
    let p50 := fun hu => k394 hu a2
    let p51 := of_not_ne (fun hu => k89 hu p49 p50)
    let p52 := fun hu => k200 hu p51
    let p53 := fun hu => k132 p46 hu
    let p54 := of_not_ne (fun hu => k53 hu p5 p53)
    let p55 := fun hu => k270 hu p54
    let p56 := fun hu => k257 p48 hu
    let p57 := of_not_ne (fun hu => k51 p55 p56 hu)
    let p58 := fun hu => k199 hu p57
    let p59 := of_not_ne (fun hu => k23 p52 hu p58)
    let p60 := fun hu => k348 hu p53 p7 p6 p58
    let p61 := fun hu => k231 hu p27
    let p62 := of_not_ne (fun hu => k35 p60 hu p61)
    k195 p59 p62
  have k438 : c 21 = 1 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k437 hu a1 a2)
    let p1 := fun hu => k182 hu p0
    let p2 := of_not_ne (fun hu => k19 a1 hu p1)
    let p3 := fun hu => k172 p2 hu
    let p4 := fun hu => k330 hu
    let p5 := fun hu => k340 hu
    let p6 := fun hu => k335 hu
    let p7 := fun hu => k300 hu a2
    let p8 := of_not_ne (fun hu => k65 hu p6 p7)
    let p9 := fun hu => k208 hu p8
    let p10 := fun hu => k292 hu a2
    let p11 := fun hu => k341 hu p10
    let p12 := of_not_ne (fun hu => k27 p9 p11 hu)
    let p13 := fun hu => k211 p12 hu
    let p14 := of_not_ne (fun hu => k85 hu p5 p13)
    let p15 := fun hu => k242 hu p14
    let p16 := fun hu => k329 hu
    let p17 := fun hu => k204 p12 hu
    let p18 := of_not_ne (fun hu => k44 p16 hu p17)
    let p19 := fun hu => k238 hu p18
    let p20 := of_not_ne (fun hu => k37 p15 p19 hu)
    let p21 := fun hu => k241 p20 hu
    let p22 := of_not_ne (fun hu => k57 p4 hu p21)
    let p23 := fun hu => k136 hu p22
    let p24 := fun hu => k352 hu a2
    let p25 := of_not_ne (fun hu => k11 hu p23 p24)
    let p26 := fun hu => k140 p25 hu
    let p27 := fun hu => k339 hu
    let p28 := of_not_ne (fun hu => k82 p26 p27 hu)
    let p29 := fun hu => k263 hu p28
    let p30 := of_not_ne (fun hu => k45 hu p3 p29)
    let p31 := fun hu => k215 hu p30
    let p32 := fun hu => k220 hu p0
    let p33 := of_not_ne (fun hu => k28 p31 hu p32)
    let p34 := fun hu => k95 hu a0
    let p35 := fun hu => k43 a0 hu
    let p36 := fun hu => k158 hu p20
    let p37 := of_not_ne (fun hu => k345 p33 hu p34 p35 p36)
    let p38 := fun hu => k244 p37 hu
    let p39 := fun hu => k298 hu p0
    let p40 := of_not_ne (fun hu => k64 p38 hu p39)
    let p41 := fun hu => k260 a0 hu
    let p42 := fun hu => k394 hu a2
    let p43 := of_not_ne (fun hu => k89 hu p41 p42)
    let p44 := fun hu => k326 hu p43
    let p45 := fun hu => k213 p33 hu
    let p46 := fun hu => k398 hu p45 p31 p36
    let p47 := of_not_ne (fun hu => k402 a0 p46 p45 hu)
    let p48 := fun hu => k99 p47 hu
    let p49 := of_not_ne (fun hu => k84 p44 hu p48)
    k294 p40 p49
  have k439 : c 49 = 0 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k437 hu a1 a2)
    let p1 := fun hu => k182 hu p0
    let p2 := of_not_ne (fun hu => k19 a1 hu p1)
    let p3 := fun hu => k178 p2 hu
    let p4 := fun hu => k175 p2 hu
    let p5 := fun hu => k259 hu a0
    let p6 := fun hu => k438 hu a1 a2
    let p7 := of_not_ne (fun hu => k42 p5 p6 hu)
    let p8 := fun hu => k258 p7 hu
    let p9 := fun hu => k330 hu
    let p10 := fun hu => k340 hu
    let p11 := fun hu => k335 hu
    let p12 := fun hu => k300 hu a2
    let p13 := of_not_ne (fun hu => k65 hu p11 p12)
    let p14 := fun hu => k208 hu p13
    let p15 := fun hu => k292 hu a2
    let p16 := fun hu => k341 hu p15
    let p17 := of_not_ne (fun hu => k27 p14 p16 hu)
    let p18 := fun hu => k211 p17 hu
    let p19 := of_not_ne (fun hu => k85 hu p10 p18)
    let p20 := fun hu => k242 hu p19
    let p21 := fun hu => k329 hu
    let p22 := fun hu => k204 p17 hu
    let p23 := of_not_ne (fun hu => k44 p21 hu p22)
    let p24 := fun hu => k238 hu p23
    let p25 := of_not_ne (fun hu => k37 p20 p24 hu)
    let p26 := fun hu => k241 p25 hu
    let p27 := of_not_ne (fun hu => k57 p9 hu p26)
    let p28 := fun hu => k136 hu p27
    let p29 := fun hu => k352 hu a2
    let p30 := of_not_ne (fun hu => k11 hu p28 p29)
    let p31 := fun hu => k140 p30 hu
    let p32 := fun hu => k339 hu
    let p33 := of_not_ne (fun hu => k82 p31 p32 hu)
    let p34 := fun hu => k263 hu p33
    let p35 := fun hu => k406 hu p4 a1 p34
    let p36 := fun hu => k172 p2 hu
    let p37 := of_not_ne (fun hu => k45 hu p36 p34)
    let p38 := fun hu => k215 hu p37
    let p39 := fun hu => k220 hu p0
    let p40 := of_not_ne (fun hu => k28 p38 hu p39)
    let p41 := fun hu => k213 p40 hu
    let p42 := fun hu => k158 hu p25
    let p43 := fun hu => k398 hu p41 p38 p42
    let p44 := fun hu => k96 hu p7
    let p45 := of_not_ne (fun hu => k403 hu p8 p35 p43 p41 p44 p4)
    let p46 := fun hu => k266 hu p45
    let p47 := of_not_ne (fun hu => k48 hu p4 p46)
    let p48 := fun hu => k267 p47 hu
    let p49 := fun hu => k343 p45 hu p34 p0 p42
    let p50 := of_not_ne (fun hu => k75 p48 p49 hu)
    let p51 := fun hu => k325 p50 hu
    let p52 := of_not_ne (fun hu => k79 hu p3 p51)
    let p53 := fun hu => k144 hu p52
    let p54 := fun hu => k152 hu p0
    let p55 := of_not_ne (fun hu => k12 p53 hu p54)
    let p56 := fun hu => k326 hu a0
    let p57 := of_not_ne (fun hu => k381 p45 hu p43 p42)
    let p58 := fun hu => k104 p57 hu
    let p59 := fun hu => k184 hu p25
    let p60 := of_not_ne (fun hu => k21 hu p58 p59)
    let p61 := fun hu => k188 p60 hu
    let p62 := of_not_ne (fun hu => k404 p50 p3 hu p61)
    let p63 := fun hu => k170 p62 hu
    let p64 := of_not_ne (fun hu => k84 p56 hu p63)
    k148 p55 p64
  have k440 : c 26 = 2 → c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k437 hu a1 a2)
    let p1 := fun hu => k182 hu p0
    let p2 := of_not_ne (fun hu => k19 a1 hu p1)
    let p3 := fun hu => k172 p2 hu
    let p4 := fun hu => k330 hu
    let p5 := fun hu => k340 hu
    let p6 := fun hu => k335 hu
    let p7 := fun hu => k300 hu a2
    let p8 := of_not_ne (fun hu => k65 hu p6 p7)
    let p9 := fun hu => k208 hu p8
    let p10 := fun hu => k292 hu a2
    let p11 := fun hu => k341 hu p10
    let p12 := of_not_ne (fun hu => k27 p9 p11 hu)
    let p13 := fun hu => k211 p12 hu
    let p14 := of_not_ne (fun hu => k85 hu p5 p13)
    let p15 := fun hu => k242 hu p14
    let p16 := fun hu => k329 hu
    let p17 := fun hu => k204 p12 hu
    let p18 := of_not_ne (fun hu => k44 p16 hu p17)
    let p19 := fun hu => k238 hu p18
    let p20 := of_not_ne (fun hu => k37 p15 p19 hu)
    let p21 := fun hu => k241 p20 hu
    let p22 := of_not_ne (fun hu => k57 p4 hu p21)
    let p23 := fun hu => k136 hu p22
    let p24 := fun hu => k352 hu a2
    let p25 := of_not_ne (fun hu => k11 hu p23 p24)
    let p26 := fun hu => k140 p25 hu
    let p27 := fun hu => k339 hu
    let p28 := of_not_ne (fun hu => k82 p26 p27 hu)
    let p29 := fun hu => k263 hu p28
    let p30 := of_not_ne (fun hu => k45 hu p3 p29)
    let p31 := fun hu => k215 hu p30
    let p32 := fun hu => k220 hu p0
    let p33 := of_not_ne (fun hu => k28 p31 hu p32)
    let p34 := fun hu => k213 p33 hu
    let p35 := fun hu => k158 hu p20
    let p36 := fun hu => k398 hu p34 p31 p35
    let p37 := of_not_ne (fun hu => k381 a0 hu p36 p35)
    let p38 := fun hu => k104 p37 hu
    let p39 := fun hu => k184 hu p20
    let p40 := of_not_ne (fun hu => k21 hu p38 p39)
    let p41 := fun hu => k175 p2 hu
    let p42 := fun hu => k266 hu a0
    let p43 := of_not_ne (fun hu => k48 hu p41 p42)
    let p44 := fun hu => k267 p43 hu
    let p45 := fun hu => k343 a0 hu p29 p0 p35
    let p46 := of_not_ne (fun hu => k75 p44 p45 hu)
    let p47 := fun hu => k322 hu p46
    let p48 := fun hu => k439 hu a1 a2
    let p49 := fun hu => k394 hu a2
    let p50 := of_not_ne (fun hu => k89 p48 hu p49)
    let p51 := fun hu => k327 hu p50
    let p52 := fun hu => k178 p2 hu
    let p53 := fun hu => k188 p40 hu
    let p54 := of_not_ne (fun hu => k404 p46 p52 hu p53)
    let p55 := fun hu => k170 p54 hu
    let p56 := of_not_ne (fun hu => k84 hu p51 p55)
    let p57 := fun hu => k118 hu p56
    let p58 := of_not_ne (fun hu => k367 p40 hu p47 p57)
    k430 p58 p56 a2
  have k441 : c 10 ≠ 0 → c 50 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k440 hu a0 a1
    let p1 := of_not_ne (fun hu => k437 hu a0 a1)
    let p2 := fun hu => k182 hu p1
    let p3 := of_not_ne (fun hu => k19 a0 hu p2)
    let p4 := fun hu => k175 p3 hu
    let p5 := fun hu => k330 hu
    let p6 := fun hu => k340 hu
    let p7 := fun hu => k335 hu
    let p8 := fun hu => k300 hu a1
    let p9 := of_not_ne (fun hu => k65 hu p7 p8)
    let p10 := fun hu => k208 hu p9
    let p11 := fun hu => k292 hu a1
    let p12 := fun hu => k341 hu p11
    let p13 := of_not_ne (fun hu => k27 p10 p12 hu)
    let p14 := fun hu => k211 p13 hu
    let p15 := of_not_ne (fun hu => k85 hu p6 p14)
    let p16 := fun hu => k242 hu p15
    let p17 := fun hu => k329 hu
    let p18 := fun hu => k204 p13 hu
    let p19 := of_not_ne (fun hu => k44 p17 hu p18)
    let p20 := fun hu => k238 hu p19
    let p21 := of_not_ne (fun hu => k37 p16 p20 hu)
    let p22 := fun hu => k241 p21 hu
    let p23 := of_not_ne (fun hu => k57 p5 hu p22)
    let p24 := fun hu => k136 hu p23
    let p25 := fun hu => k352 hu a1
    let p26 := of_not_ne (fun hu => k11 hu p24 p25)
    let p27 := fun hu => k140 p26 hu
    let p28 := fun hu => k339 hu
    let p29 := of_not_ne (fun hu => k82 p27 p28 hu)
    let p30 := fun hu => k263 hu p29
    let p31 := fun hu => k406 hu p4 a0 p30
    let p32 := fun hu => k400 hu p0 p31 p4
    let p33 := fun hu => k439 hu a0 a1
    let p34 := fun hu => k394 hu a1
    let p35 := of_not_ne (fun hu => k89 p33 hu p34)
    let p36 := fun hu => k201 hu p35
    let p37 := fun hu => k231 hu p21
    let p38 := of_not_ne (fun hu => k399 hu p36 p0 p31 p4 p37)
    let p39 := fun hu => k199 p38 hu
    let p40 := of_not_ne (fun hu => k51 hu p32 p39)
    let p41 := fun hu => k256 hu p40
    let p42 := fun hu => k438 hu a0 a1
    let p43 := fun hu => k172 p3 hu
    let p44 := of_not_ne (fun hu => k45 hu p43 p30)
    let p45 := fun hu => k215 hu p44
    let p46 := fun hu => k220 hu p1
    let p47 := of_not_ne (fun hu => k28 p45 hu p46)
    let p48 := fun hu => k213 p47 hu
    let p49 := fun hu => k158 hu p21
    let p50 := fun hu => k398 hu p48 p45 p49
    let p51 := of_not_ne (fun hu => k403 p0 p39 p31 p50 p48 hu p4)
    let p52 := fun hu => k96 p51 hu
    k42 p41 p42 p52
  have k442 : c 25 = 1 → c 48 ≠ 2 → c 0 = 2 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k257 hu a0
    let p1 := fun hu => k96 a2 hu
    let p2 := of_not_ne (fun hu => k42 hu p0 p1)
    let p3 := fun hu => k259 p2 hu
    let p4 := fun hu => k394 hu a3
    let p5 := of_not_ne (fun hu => k89 p3 hu p4)
    let p6 := fun hu => k327 hu p5
    let p7 := fun hu => k99 a2 hu
    let p8 := of_not_ne (fun hu => k84 hu p6 p7)
    let p9 := fun hu => k147 hu p8
    let p10 := of_not_ne (fun hu => k441 hu a3)
    let p11 := fun hu => k180 p10 hu
    let p12 := of_not_ne (fun hu => k86 p11 hu a1)
    let p13 := fun hu => k151 hu p12
    let p14 := of_not_ne (fun hu => k12 p9 p13 hu)
    let p15 := fun hu => k146 p14 hu
    let p16 := fun hu => k271 a0 hu
    let p17 := of_not_ne (fun hu => k431 p8 p15 hu p16 a1 a3)
    let p18 := fun hu => k177 p10 hu
    let p19 := of_not_ne (fun hu => k79 p18 hu p15)
    k324 p17 p19
  have k443 : c 25 = 2 → c 48 ≠ 2 → c 46 ≠ 2 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k330 hu
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k335 hu
    let p3 := fun hu => k300 hu a3
    let p4 := of_not_ne (fun hu => k65 hu p2 p3)
    let p5 := fun hu => k208 hu p4
    let p6 := fun hu => k292 hu a3
    let p7 := fun hu => k341 hu p6
    let p8 := of_not_ne (fun hu => k27 p5 p7 hu)
    let p9 := fun hu => k211 p8 hu
    let p10 := of_not_ne (fun hu => k85 hu p1 p9)
    let p11 := fun hu => k242 hu p10
    let p12 := fun hu => k329 hu
    let p13 := fun hu => k204 p8 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k238 hu p14
    let p16 := of_not_ne (fun hu => k37 p11 p15 hu)
    let p17 := fun hu => k241 p16 hu
    let p18 := of_not_ne (fun hu => k57 p0 hu p17)
    let p19 := fun hu => k136 hu p18
    let p20 := fun hu => k352 hu a3
    let p21 := of_not_ne (fun hu => k11 hu p19 p20)
    let p22 := fun hu => k339 hu
    let p23 := of_not_ne (fun hu => k441 hu a3)
    let p24 := fun hu => k171 p23 hu
    let p25 := fun hu => k272 a0 hu
    let p26 := fun hu => k199 hu a0
    let p27 := fun hu => k375 p25 hu a1 a2 p26 p16
    let p28 := of_not_ne (fun hu => k45 p24 p27 hu)
    let p29 := fun hu => k263 p28 hu
    let p30 := of_not_ne (fun hu => k82 hu p22 p29)
    k140 p21 p30
  have k444 : c 25 = 0 → c 21 ≠ 2 → c 3 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k330 hu
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k335 hu
    let p3 := fun hu => k300 hu a3
    let p4 := of_not_ne (fun hu => k65 hu p2 p3)
    let p5 := fun hu => k208 hu p4
    let p6 := fun hu => k292 hu a3
    let p7 := fun hu => k341 hu p6
    let p8 := of_not_ne (fun hu => k27 p5 p7 hu)
    let p9 := fun hu => k211 p8 hu
    let p10 := of_not_ne (fun hu => k85 hu p1 p9)
    let p11 := fun hu => k242 hu p10
    let p12 := fun hu => k329 hu
    let p13 := fun hu => k204 p8 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k238 hu p14
    let p16 := of_not_ne (fun hu => k37 p11 p15 hu)
    let p17 := fun hu => k241 p16 hu
    let p18 := of_not_ne (fun hu => k57 p0 hu p17)
    let p19 := fun hu => k136 hu p18
    let p20 := fun hu => k352 hu a3
    let p21 := of_not_ne (fun hu => k11 hu p19 p20)
    let p22 := fun hu => k140 p21 hu
    let p23 := fun hu => k339 hu
    let p24 := of_not_ne (fun hu => k441 hu a3)
    let p25 := fun hu => k171 p24 hu
    let p26 := fun hu => k253 hu a0
    let p27 := fun hu => k174 p24 hu
    let p28 := fun hu => k270 a0 hu
    let p29 := fun hu => k256 hu a0
    let p30 := of_not_ne (fun hu => k42 p29 hu a1)
    let p31 := fun hu => k128 hu p30
    let p32 := of_not_ne (fun hu => k9 a2 p31 hu)
    let p33 := fun hu => k132 p32 hu
    let p34 := of_not_ne (fun hu => k53 p28 hu p33)
    let p35 := fun hu => k265 hu p34
    let p36 := of_not_ne (fun hu => k48 p27 p35 hu)
    let p37 := fun hu => k252 hu p36
    let p38 := of_not_ne (fun hu => k40 p26 hu p37)
    let p39 := fun hu => k248 p38 hu
    let p40 := of_not_ne (fun hu => k45 p25 p39 hu)
    let p41 := fun hu => k263 p40 hu
    k82 p22 p23 p41
  have k445 : c 25 = 2 → c 0 = 2 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k441 hu a2)
    let p1 := fun hu => k171 p0 hu
    let p2 := fun hu => k330 hu
    let p3 := fun hu => k340 hu
    let p4 := fun hu => k335 hu
    let p5 := fun hu => k300 hu a2
    let p6 := of_not_ne (fun hu => k65 hu p4 p5)
    let p7 := fun hu => k208 hu p6
    let p8 := fun hu => k292 hu a2
    let p9 := fun hu => k341 hu p8
    let p10 := of_not_ne (fun hu => k27 p7 p9 hu)
    let p11 := fun hu => k211 p10 hu
    let p12 := of_not_ne (fun hu => k85 hu p3 p11)
    let p13 := fun hu => k242 hu p12
    let p14 := fun hu => k329 hu
    let p15 := fun hu => k204 p10 hu
    let p16 := of_not_ne (fun hu => k44 p14 hu p15)
    let p17 := fun hu => k238 hu p16
    let p18 := of_not_ne (fun hu => k37 p13 p17 hu)
    let p19 := fun hu => k241 p18 hu
    let p20 := of_not_ne (fun hu => k57 p2 hu p19)
    let p21 := fun hu => k136 hu p20
    let p22 := fun hu => k352 hu a2
    let p23 := of_not_ne (fun hu => k11 hu p21 p22)
    let p24 := fun hu => k140 p23 hu
    let p25 := fun hu => k339 hu
    let p26 := of_not_ne (fun hu => k82 p24 p25 hu)
    let p27 := fun hu => k263 hu p26
    let p28 := of_not_ne (fun hu => k45 p1 hu p27)
    let p29 := fun hu => k216 hu p28
    let p30 := fun hu => k99 a1 hu
    let p31 := of_not_ne (fun hu => k443 a0 hu p30 a2)
    let p32 := fun hu => k220 hu p31
    let p33 := of_not_ne (fun hu => k28 hu p29 p32)
    let p34 := fun hu => k212 p33 hu
    let p35 := fun hu => k93 a1 hu
    let p36 := of_not_ne (fun hu => k38 p34 hu p35)
    let p37 := fun hu => k245 p36 hu
    let p38 := fun hu => k298 hu p31
    let p39 := of_not_ne (fun hu => k64 hu p37 p38)
    let p40 := fun hu => k272 a0 hu
    let p41 := fun hu => k174 p0 hu
    let p42 := fun hu => k248 hu p28
    let p43 := fun hu => k199 hu a0
    let p44 := fun hu => k348 hu p40 p41 p42 p43
    let p45 := fun hu => k231 hu p18
    let p46 := of_not_ne (fun hu => k35 p44 hu p45)
    let p47 := fun hu => k195 hu p46
    let p48 := of_not_ne (fun hu => k23 hu p47 p43)
    let p49 := fun hu => k191 p48 hu
    let p50 := fun hu => k394 hu a2
    let p51 := fun hu => k419 hu p47 p49 p50
    let p52 := of_not_ne (fun hu => k84 hu p51 p30)
    k293 p39 p52
  have k446 : c 0 = 2 → c 3 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k441 hu a2)
    let p1 := fun hu => k171 p0 hu
    let p2 := fun hu => k96 a0 hu
    let p3 := fun hu => k444 hu p2 a1 a2
    let p4 := fun hu => k445 hu a0 a2
    let p5 := of_not_ne (fun hu => k51 p3 hu p4)
    let p6 := fun hu => k257 hu p5
    let p7 := of_not_ne (fun hu => k42 hu p6 p2)
    let p8 := fun hu => k259 p7 hu
    let p9 := fun hu => k394 hu a2
    let p10 := of_not_ne (fun hu => k89 p8 hu p9)
    let p11 := fun hu => k327 hu p10
    let p12 := fun hu => k99 a0 hu
    let p13 := of_not_ne (fun hu => k84 hu p11 p12)
    let p14 := fun hu => k293 hu p13
    let p15 := of_not_ne (fun hu => k442 p5 hu a0 a2)
    let p16 := fun hu => k298 hu p15
    let p17 := of_not_ne (fun hu => k64 p14 hu p16)
    let p18 := fun hu => k245 hu p17
    let p19 := fun hu => k93 a0 hu
    let p20 := of_not_ne (fun hu => k38 hu p18 p19)
    let p21 := fun hu => k212 hu p20
    let p22 := fun hu => k220 hu p15
    let p23 := of_not_ne (fun hu => k28 p21 hu p22)
    let p24 := fun hu => k216 p23 hu
    let p25 := fun hu => k330 hu
    let p26 := fun hu => k340 hu
    let p27 := fun hu => k335 hu
    let p28 := fun hu => k300 hu a2
    let p29 := of_not_ne (fun hu => k65 hu p27 p28)
    let p30 := fun hu => k208 hu p29
    let p31 := fun hu => k292 hu a2
    let p32 := fun hu => k341 hu p31
    let p33 := of_not_ne (fun hu => k27 p30 p32 hu)
    let p34 := fun hu => k211 p33 hu
    let p35 := of_not_ne (fun hu => k85 hu p26 p34)
    let p36 := fun hu => k242 hu p35
    let p37 := fun hu => k329 hu
    let p38 := fun hu => k204 p33 hu
    let p39 := of_not_ne (fun hu => k44 p37 hu p38)
    let p40 := fun hu => k238 hu p39
    let p41 := of_not_ne (fun hu => k37 p36 p40 hu)
    let p42 := fun hu => k241 p41 hu
    let p43 := of_not_ne (fun hu => k57 p25 hu p42)
    let p44 := fun hu => k136 hu p43
    let p45 := fun hu => k352 hu a2
    let p46 := of_not_ne (fun hu => k11 hu p44 p45)
    let p47 := fun hu => k140 p46 hu
    let p48 := fun hu => k339 hu
    let p49 := of_not_ne (fun hu => k82 p47 p48 hu)
    let p50 := fun hu => k263 hu p49
    k45 p1 p24 p50
  have k447 : c 19 ≠ 0 → c 21 ≠ 1 → c 3 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k330 hu
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k335 hu
    let p3 := fun hu => k300 hu a3
    let p4 := of_not_ne (fun hu => k65 hu p2 p3)
    let p5 := fun hu => k208 hu p4
    let p6 := fun hu => k292 hu a3
    let p7 := fun hu => k341 hu p6
    let p8 := of_not_ne (fun hu => k27 p5 p7 hu)
    let p9 := fun hu => k211 p8 hu
    let p10 := of_not_ne (fun hu => k85 hu p1 p9)
    let p11 := fun hu => k242 hu p10
    let p12 := fun hu => k329 hu
    let p13 := fun hu => k204 p8 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k238 hu p14
    let p16 := of_not_ne (fun hu => k37 p11 p15 hu)
    let p17 := fun hu => k241 p16 hu
    let p18 := of_not_ne (fun hu => k57 p0 hu p17)
    let p19 := fun hu => k136 hu p18
    let p20 := fun hu => k352 hu a3
    let p21 := of_not_ne (fun hu => k11 hu p19 p20)
    let p22 := fun hu => k140 p21 hu
    let p23 := fun hu => k339 hu
    let p24 := of_not_ne (fun hu => k441 hu a3)
    let p25 := fun hu => k171 p24 hu
    let p26 := fun hu => k446 hu a2 a3
    let p27 := fun hu => k433 hu a1 a0 p26
    let p28 := of_not_ne (fun hu => k9 a2 hu p27)
    let p29 := fun hu => k158 hu p16
    let p30 := of_not_ne (fun hu => k434 p28 a0 hu p29)
    let p31 := fun hu => k216 p30 hu
    let p32 := of_not_ne (fun hu => k45 p25 p31 hu)
    let p33 := fun hu => k263 p32 hu
    k82 p22 p23 p33
  have k448 : c 25 = 1 → c 3 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k257 hu a0
    let p1 := of_not_ne (fun hu => k447 hu p0 a1 a2)
    let p2 := fun hu => k91 hu p1
    let p3 := fun hu => k446 hu a1 a2
    let p4 := of_not_ne (fun hu => k2 p2 hu p3)
    let p5 := fun hu => k98 p4 hu
    let p6 := fun hu => k244 p1 hu
    let p7 := of_not_ne (fun hu => k441 hu a2)
    let p8 := fun hu => k180 p7 hu
    let p9 := fun hu => k212 hu p1
    let p10 := fun hu => k171 p7 hu
    let p11 := fun hu => k330 hu
    let p12 := fun hu => k340 hu
    let p13 := fun hu => k335 hu
    let p14 := fun hu => k300 hu a2
    let p15 := of_not_ne (fun hu => k65 hu p13 p14)
    let p16 := fun hu => k208 hu p15
    let p17 := fun hu => k292 hu a2
    let p18 := fun hu => k341 hu p17
    let p19 := of_not_ne (fun hu => k27 p16 p18 hu)
    let p20 := fun hu => k211 p19 hu
    let p21 := of_not_ne (fun hu => k85 hu p12 p20)
    let p22 := fun hu => k242 hu p21
    let p23 := fun hu => k329 hu
    let p24 := fun hu => k204 p19 hu
    let p25 := of_not_ne (fun hu => k44 p23 hu p24)
    let p26 := fun hu => k238 hu p25
    let p27 := of_not_ne (fun hu => k37 p22 p26 hu)
    let p28 := fun hu => k241 p27 hu
    let p29 := of_not_ne (fun hu => k57 p11 hu p28)
    let p30 := fun hu => k136 hu p29
    let p31 := fun hu => k352 hu a2
    let p32 := of_not_ne (fun hu => k11 hu p30 p31)
    let p33 := fun hu => k140 p32 hu
    let p34 := fun hu => k339 hu
    let p35 := of_not_ne (fun hu => k82 p33 p34 hu)
    let p36 := fun hu => k263 hu p35
    let p37 := of_not_ne (fun hu => k45 p10 hu p36)
    let p38 := fun hu => k216 hu p37
    let p39 := of_not_ne (fun hu => k28 p9 p38 hu)
    let p40 := fun hu => k220 p39 hu
    let p41 := of_not_ne (fun hu => k86 p8 hu p40)
    let p42 := fun hu => k297 hu p41
    let p43 := of_not_ne (fun hu => k64 p6 p42 hu)
    let p44 := fun hu => k295 p43 hu
    let p45 := of_not_ne (fun hu => k84 hu p5 p44)
    let p46 := fun hu => k147 hu p45
    let p47 := fun hu => k151 hu p41
    let p48 := of_not_ne (fun hu => k12 p46 p47 hu)
    let p49 := fun hu => k146 p48 hu
    let p50 := fun hu => k271 a0 hu
    let p51 := of_not_ne (fun hu => k431 p45 p49 hu p50 p40 a2)
    let p52 := fun hu => k177 p7 hu
    let p53 := of_not_ne (fun hu => k79 p52 hu p49)
    k324 p51 p53
  have k449 : c 19 = 0 → c 48 ≠ 2 → c 3 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k91 hu a0
    let p1 := fun hu => k446 hu a2 a3
    let p2 := of_not_ne (fun hu => k2 p0 hu p1)
    let p3 := fun hu => k98 p2 hu
    let p4 := fun hu => k244 a0 hu
    let p5 := of_not_ne (fun hu => k441 hu a3)
    let p6 := fun hu => k180 p5 hu
    let p7 := of_not_ne (fun hu => k86 p6 hu a1)
    let p8 := fun hu => k297 hu p7
    let p9 := of_not_ne (fun hu => k64 p4 p8 hu)
    let p10 := fun hu => k295 p9 hu
    let p11 := of_not_ne (fun hu => k84 hu p3 p10)
    let p12 := fun hu => k147 hu p11
    let p13 := fun hu => k151 hu p7
    let p14 := of_not_ne (fun hu => k12 p12 p13 hu)
    let p15 := fun hu => k146 p14 hu
    let p16 := fun hu => k39 a0 hu
    let p17 := fun hu => k118 hu p11
    let p18 := fun hu => k448 hu a2 a3
    let p19 := fun hu => k443 hu a1 p10 a3
    let p20 := of_not_ne (fun hu => k51 hu p18 p19)
    let p21 := fun hu => k253 hu p20
    let p22 := of_not_ne (fun hu => k409 p1 p16 a2 p17 p21 hu a1 a3)
    let p23 := fun hu => k268 p22 hu
    let p24 := of_not_ne (fun hu => k401 p20 hu a2 p16 p1)
    let p25 := fun hu => k54 hu p24
    k431 p11 p15 p23 p25 a1 a3
  have k450 : c 19 ≠ 0 → c 3 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k441 hu a2)
    let p1 := fun hu => k171 p0 hu
    let p2 := of_not_ne (fun hu => k447 a0 hu a1 a2)
    let p3 := fun hu => k260 p2 hu
    let p4 := fun hu => k394 hu a2
    let p5 := of_not_ne (fun hu => k89 hu p3 p4)
    let p6 := fun hu => k200 hu p5
    let p7 := fun hu => k43 p2 hu
    let p8 := fun hu => k444 hu p7 a1 a2
    let p9 := fun hu => k448 hu a1 a2
    let p10 := of_not_ne (fun hu => k51 p8 p9 hu)
    let p11 := fun hu => k199 hu p10
    let p12 := of_not_ne (fun hu => k23 p6 hu p11)
    let p13 := fun hu => k195 p12 hu
    let p14 := fun hu => k340 hu
    let p15 := fun hu => k335 hu
    let p16 := fun hu => k300 hu a2
    let p17 := of_not_ne (fun hu => k65 hu p15 p16)
    let p18 := fun hu => k208 hu p17
    let p19 := fun hu => k292 hu a2
    let p20 := fun hu => k341 hu p19
    let p21 := of_not_ne (fun hu => k27 p18 p20 hu)
    let p22 := fun hu => k211 p21 hu
    let p23 := of_not_ne (fun hu => k85 hu p14 p22)
    let p24 := fun hu => k242 hu p23
    let p25 := fun hu => k329 hu
    let p26 := fun hu => k204 p21 hu
    let p27 := of_not_ne (fun hu => k44 p25 hu p26)
    let p28 := fun hu => k238 hu p27
    let p29 := of_not_ne (fun hu => k37 p24 p28 hu)
    let p30 := fun hu => k231 hu p29
    let p31 := of_not_ne (fun hu => k35 hu p13 p30)
    let p32 := fun hu => k128 hu p2
    let p33 := of_not_ne (fun hu => k9 a1 p32 hu)
    let p34 := fun hu => k132 p33 hu
    let p35 := fun hu => k174 p0 hu
    let p36 := of_not_ne (fun hu => k348 p31 p34 p35 hu p11)
    let p37 := fun hu => k248 p36 hu
    let p38 := of_not_ne (fun hu => k45 p1 p37 hu)
    let p39 := fun hu => k330 hu
    let p40 := fun hu => k241 p29 hu
    let p41 := of_not_ne (fun hu => k57 p39 hu p40)
    let p42 := fun hu => k136 hu p41
    let p43 := fun hu => k352 hu a2
    let p44 := of_not_ne (fun hu => k11 hu p42 p43)
    let p45 := fun hu => k140 p44 hu
    let p46 := fun hu => k339 hu
    let p47 := of_not_ne (fun hu => k82 p45 p46 hu)
    k263 p38 p47
  have k451 : c 3 ≠ 0 → c 50 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k339 hu
    let p1 := of_not_ne (fun hu => k441 hu a1)
    let p2 := fun hu => k171 p1 hu
    let p3 := of_not_ne (fun hu => k450 hu a0 a1)
    let p4 := fun hu => k212 hu p3
    let p5 := of_not_ne (fun hu => k449 p3 hu a0 a1)
    let p6 := fun hu => k220 hu p5
    let p7 := of_not_ne (fun hu => k28 p4 hu p6)
    let p8 := fun hu => k216 p7 hu
    let p9 := of_not_ne (fun hu => k45 p2 p8 hu)
    let p10 := fun hu => k263 p9 hu
    let p11 := of_not_ne (fun hu => k82 hu p0 p10)
    let p12 := fun hu => k140 hu p11
    let p13 := fun hu => k330 hu
    let p14 := fun hu => k340 hu
    let p15 := fun hu => k335 hu
    let p16 := fun hu => k300 hu a1
    let p17 := of_not_ne (fun hu => k65 hu p15 p16)
    let p18 := fun hu => k208 hu p17
    let p19 := fun hu => k292 hu a1
    let p20 := fun hu => k341 hu p19
    let p21 := of_not_ne (fun hu => k27 p18 p20 hu)
    let p22 := fun hu => k211 p21 hu
    let p23 := of_not_ne (fun hu => k85 hu p14 p22)
    let p24 := fun hu => k242 hu p23
    let p25 := fun hu => k329 hu
    let p26 := fun hu => k204 p21 hu
    let p27 := of_not_ne (fun hu => k44 p25 hu p26)
    let p28 := fun hu => k238 hu p27
    let p29 := of_not_ne (fun hu => k37 p24 p28 hu)
    let p30 := fun hu => k241 p29 hu
    let p31 := of_not_ne (fun hu => k57 p13 hu p30)
    let p32 := fun hu => k136 hu p31
    let p33 := fun hu => k352 hu a1
    k11 p12 p32 p33
  have k452 : c 25 = 2 → c 50 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k441 hu a1)
    let p1 := fun hu => k171 p0 hu
    let p2 := of_not_ne (fun hu => k451 hu a1)
    let p3 := fun hu => k127 p2 hu
    let p4 := fun hu => k258 hu a0
    let p5 := of_not_ne (fun hu => k42 p3 hu p4)
    let p6 := fun hu => k260 p5 hu
    let p7 := fun hu => k394 hu a1
    let p8 := of_not_ne (fun hu => k89 hu p6 p7)
    let p9 := fun hu => k200 hu p8
    let p10 := fun hu => k199 hu a0
    let p11 := of_not_ne (fun hu => k23 p9 hu p10)
    let p12 := fun hu => k195 p11 hu
    let p13 := fun hu => k340 hu
    let p14 := fun hu => k335 hu
    let p15 := fun hu => k300 hu a1
    let p16 := of_not_ne (fun hu => k65 hu p14 p15)
    let p17 := fun hu => k208 hu p16
    let p18 := fun hu => k292 hu a1
    let p19 := fun hu => k341 hu p18
    let p20 := of_not_ne (fun hu => k27 p17 p19 hu)
    let p21 := fun hu => k211 p20 hu
    let p22 := of_not_ne (fun hu => k85 hu p13 p21)
    let p23 := fun hu => k242 hu p22
    let p24 := fun hu => k329 hu
    let p25 := fun hu => k204 p20 hu
    let p26 := of_not_ne (fun hu => k44 p24 hu p25)
    let p27 := fun hu => k238 hu p26
    let p28 := of_not_ne (fun hu => k37 p23 p27 hu)
    let p29 := fun hu => k231 hu p28
    let p30 := of_not_ne (fun hu => k35 hu p12 p29)
    let p31 := fun hu => k272 a0 hu
    let p32 := fun hu => k174 p0 hu
    let p33 := of_not_ne (fun hu => k348 p30 p31 p32 hu p10)
    let p34 := fun hu => k248 p33 hu
    let p35 := of_not_ne (fun hu => k45 p1 p34 hu)
    let p36 := fun hu => k330 hu
    let p37 := fun hu => k241 p28 hu
    let p38 := of_not_ne (fun hu => k57 p36 hu p37)
    let p39 := fun hu => k136 hu p38
    let p40 := fun hu => k352 hu a1
    let p41 := of_not_ne (fun hu => k11 hu p39 p40)
    let p42 := fun hu => k140 p41 hu
    let p43 := fun hu => k339 hu
    let p44 := of_not_ne (fun hu => k82 p42 p43 hu)
    k263 p35 p44
  have k453 : c 24 = 1 → c 48 = 2 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k451 hu a2)
    let p1 := of_not_ne (fun hu => k441 hu a2)
    let p2 := fun hu => k268 a0 hu
    let p3 := fun hu => k130 p0 hu
    let p4 := fun hu => k265 a0 hu
    let p5 := of_not_ne (fun hu => k53 p3 p4 hu)
    let p6 := fun hu => k108 hu p5
    let p7 := fun hu => k220 hu a1
    let p8 := of_not_ne (fun hu => k353 p1 p2 p6 hu p7 a2)
    let p9 := fun hu => k166 hu p8
    let p10 := fun hu => k81 p8 hu
    let p11 := fun hu => k340 hu
    let p12 := fun hu => k335 hu
    let p13 := fun hu => k300 hu a2
    let p14 := of_not_ne (fun hu => k65 hu p12 p13)
    let p15 := fun hu => k208 hu p14
    let p16 := fun hu => k292 hu a2
    let p17 := fun hu => k341 hu p16
    let p18 := of_not_ne (fun hu => k27 p15 p17 hu)
    let p19 := fun hu => k211 p18 hu
    let p20 := of_not_ne (fun hu => k85 hu p11 p19)
    let p21 := fun hu => k242 hu p20
    let p22 := fun hu => k329 hu
    let p23 := fun hu => k204 p18 hu
    let p24 := of_not_ne (fun hu => k44 p22 hu p23)
    let p25 := fun hu => k238 hu p24
    let p26 := of_not_ne (fun hu => k37 p21 p25 hu)
    let p27 := of_not_ne (fun hu => k423 p0 hu p9 p10 p4 p26)
    let p28 := fun hu => k115 hu p27
    let p29 := fun hu => k145 hu p8
    let p30 := fun hu => k152 hu a1
    let p31 := of_not_ne (fun hu => k12 hu p29 p30)
    let p32 := fun hu => k147 p31 hu
    let p33 := fun hu => k162 hu p27
    let p34 := of_not_ne (fun hu => k17 p33 p9 hu)
    let p35 := fun hu => k170 p34 hu
    let p36 := of_not_ne (fun hu => k84 p32 hu p35)
    let p37 := fun hu => k119 hu p36
    let p38 := of_not_ne (fun hu => k7 p28 p37 hu)
    let p39 := fun hu => k422 hu p36 a2
    let p40 := fun hu => k72 p27 hu
    let p41 := fun hu => k184 hu p26
    let p42 := fun hu => k357 hu p40 p28 p41
    let p43 := of_not_ne (fun hu => k61 p39 p42 hu)
    k114 p38 p43
  have k454 : c 24 = 2 → c 50 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k330 hu
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k335 hu
    let p3 := fun hu => k300 hu a1
    let p4 := of_not_ne (fun hu => k65 hu p2 p3)
    let p5 := fun hu => k208 hu p4
    let p6 := fun hu => k292 hu a1
    let p7 := fun hu => k341 hu p6
    let p8 := of_not_ne (fun hu => k27 p5 p7 hu)
    let p9 := fun hu => k211 p8 hu
    let p10 := of_not_ne (fun hu => k85 hu p1 p9)
    let p11 := fun hu => k242 hu p10
    let p12 := fun hu => k329 hu
    let p13 := fun hu => k204 p8 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k238 hu p14
    let p16 := of_not_ne (fun hu => k37 p11 p15 hu)
    let p17 := fun hu => k241 p16 hu
    let p18 := of_not_ne (fun hu => k57 p0 hu p17)
    let p19 := fun hu => k136 hu p18
    let p20 := fun hu => k352 hu a1
    let p21 := of_not_ne (fun hu => k11 hu p19 p20)
    let p22 := fun hu => k339 hu
    let p23 := of_not_ne (fun hu => k441 hu a1)
    let p24 := fun hu => k171 p23 hu
    let p25 := of_not_ne (fun hu => k451 hu a1)
    let p26 := fun hu => k130 p25 hu
    let p27 := fun hu => k266 a0 hu
    let p28 := of_not_ne (fun hu => k53 p26 hu p27)
    let p29 := fun hu => k271 hu p28
    let p30 := fun hu => k452 hu a1
    let p31 := of_not_ne (fun hu => k51 hu p29 p30)
    let p32 := fun hu => k253 hu p31
    let p33 := fun hu => k252 hu a0
    let p34 := of_not_ne (fun hu => k40 p32 hu p33)
    let p35 := fun hu => k248 p34 hu
    let p36 := of_not_ne (fun hu => k45 p24 p35 hu)
    let p37 := fun hu => k263 p36 hu
    let p38 := of_not_ne (fun hu => k82 hu p22 p37)
    k140 p21 p38
  have k455 : c 50 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k451 hu a0)
    let p1 := fun hu => k121 p0 hu
    let p2 := fun hu => k340 hu
    let p3 := fun hu => k335 hu
    let p4 := fun hu => k300 hu a0
    let p5 := of_not_ne (fun hu => k65 hu p3 p4)
    let p6 := fun hu => k208 hu p5
    let p7 := fun hu => k292 hu a0
    let p8 := fun hu => k341 hu p7
    let p9 := of_not_ne (fun hu => k27 p6 p8 hu)
    let p10 := fun hu => k211 p9 hu
    let p11 := of_not_ne (fun hu => k85 hu p2 p10)
    let p12 := fun hu => k242 hu p11
    let p13 := fun hu => k329 hu
    let p14 := fun hu => k204 p9 hu
    let p15 := of_not_ne (fun hu => k44 p13 hu p14)
    let p16 := fun hu => k238 hu p15
    let p17 := of_not_ne (fun hu => k37 p12 p16 hu)
    let p18 := fun hu => k158 hu p17
    let p19 := of_not_ne (fun hu => k13 p1 hu p18)
    let p20 := fun hu => k101 hu p19
    let p21 := fun hu => k130 p0 hu
    let p22 := of_not_ne (fun hu => k441 hu a0)
    let p23 := fun hu => k174 p22 hu
    let p24 := fun hu => k454 hu a0
    let p25 := of_not_ne (fun hu => k48 p23 hu p24)
    let p26 := fun hu => k265 p25 hu
    let p27 := of_not_ne (fun hu => k53 p21 p26 hu)
    let p28 := fun hu => k108 hu p27
    let p29 := of_not_ne (fun hu => k3 hu p20 p28)
    let p30 := fun hu => k109 p29 hu
    let p31 := fun hu => k268 p25 hu
    let p32 := of_not_ne (fun hu => k75 p30 p31 hu)
    let p33 := fun hu => k322 hu p32
    let p34 := fun hu => k325 p32 hu
    let p35 := fun hu => k251 hu p25
    let p36 := fun hu => k453 p25 hu a0
    k436 p33 p34 p31 p26 p35 p23 p36 a0
  have k456 : c 33 = 0 → c 15 ≠ 1 → c 17 ≠ 2 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k235 hu a0
    let p1 := of_not_ne (fun hu => k35 p0 hu a2)
    let p2 := fun hu => k195 hu p1
    let p3 := fun hu => k221 hu a0
    let p4 := of_not_ne (fun hu => k31 p3 a1 hu)
    let p5 := fun hu => k193 hu p4
    k23 a3 p2 p5
  have k457 : c 39 = 2 → c 32 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k337 hu
    let p1 := fun hu => k306 hu a0
    let p2 := of_not_ne (fun hu => k67 hu p0 p1)
    let p3 := fun hu => k307 p2 hu
    let p4 := fun hu => k455 hu
    let p5 := of_not_ne (fun hu => k90 p3 hu p4)
    let p6 := fun hu => k318 hu p5
    let p7 := fun hu => k313 a0 hu
    let p8 := of_not_ne (fun hu => k70 hu p6 p7)
    let p9 := fun hu => k289 hu p8
    let p10 := fun hu => k334 hu
    let p11 := fun hu => k291 hu p5
    let p12 := of_not_ne (fun hu => k59 a1 p11 hu)
    let p13 := fun hu => k288 hu p12
    k58 p9 p10 p13
  have k458 : c 40 = 0 → c 32 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k317 a0 hu
    let p1 := fun hu => k455 hu
    let p2 := of_not_ne (fun hu => k90 p0 hu p1)
    let p3 := fun hu => k291 hu p2
    let p4 := fun hu => k289 hu a0
    let p5 := fun hu => k334 hu
    let p6 := of_not_ne (fun hu => k58 p4 p5 hu)
    let p7 := fun hu => k288 p6 hu
    k59 a1 p3 p7
  have k459 : c 39 = 0 → c 45 ≠ 2 → c 28 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k314 a0 hu
    let p1 := of_not_ne (fun hu => k83 p0 hu a1)
    let p2 := fun hu => k278 hu p1
    let p3 := fun hu => k276 hu a0
    let p4 := fun hu => k333 hu
    let p5 := of_not_ne (fun hu => k55 p3 p4 hu)
    let p6 := fun hu => k274 p5 hu
    k56 a2 p2 p6
  have k460 : c 45 ≠ 2 → c 18 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k331 hu
    let p1 := fun hu => k330 hu
    let p2 := fun hu => k240 a1 hu
    let p3 := of_not_ne (fun hu => k57 p1 p2 hu)
    let p4 := fun hu => k161 hu p3
    let p5 := of_not_ne (fun hu => k16 hu p0 p4)
    let p6 := fun hu => k159 p5 hu
    let p7 := fun hu => k459 hu a0 p6
    let p8 := fun hu => k332 hu
    let p9 := fun hu => k329 hu
    let p10 := fun hu => k238 a1 hu
    let p11 := of_not_ne (fun hu => k44 p9 p10 hu)
    let p12 := fun hu => k227 hu p11
    let p13 := of_not_ne (fun hu => k34 hu p8 p12)
    let p14 := fun hu => k229 p13 hu
    let p15 := fun hu => k457 hu p14
    let p16 := of_not_ne (fun hu => k69 p7 hu p15)
    let p17 := fun hu => k315 p16 hu
    let p18 := of_not_ne (fun hu => k83 hu p17 a0)
    let p19 := fun hu => k303 hu p18
    let p20 := fun hu => k336 hu
    let p21 := fun hu => k458 hu p14
    let p22 := fun hu => k312 p16 hu
    let p23 := of_not_ne (fun hu => k70 p21 p22 hu)
    let p24 := fun hu => k302 hu p23
    k66 p19 p20 p24
  have k461 : c 18 = 1 → False := fun a0 =>
    let p0 := fun hu => k338 hu
    let p1 := of_not_ne (fun hu => k460 hu a0)
    let p2 := fun hu => k310 hu p1
    let p3 := of_not_ne (fun hu => k68 hu p0 p2)
    let p4 := fun hu => k138 hu p3
    let p5 := fun hu => k330 hu
    let p6 := fun hu => k240 a0 hu
    let p7 := of_not_ne (fun hu => k57 p5 p6 hu)
    let p8 := fun hu => k137 hu p7
    let p9 := of_not_ne (fun hu => k11 p4 hu p8)
    let p10 := fun hu => k331 hu
    let p11 := fun hu => k161 hu p7
    let p12 := of_not_ne (fun hu => k16 hu p10 p11)
    let p13 := fun hu => k159 p12 hu
    let p14 := fun hu => k279 hu p1
    let p15 := of_not_ne (fun hu => k56 p13 hu p14)
    k134 p9 p15
  have k462 : c 18 = 0 → c 43 ≠ 2 → c 33 ≠ 0 → c 9 ≠ 1 → c 2 ≠ 1 → c 17 ≠ 2 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k230 hu a0
    let p1 := of_not_ne (fun hu => k35 p0 hu a5)
    let p2 := fun hu => k236 p1 hu
    let p3 := of_not_ne (fun hu => k61 a2 p2 hu)
    let p4 := fun hu => k114 hu p3
    let p5 := of_not_ne (fun hu => k7 hu a4 p4)
    let p6 := fun hu => k115 p5 hu
    let p7 := fun hu => k183 hu a0
    let p8 := fun hu => k187 hu p3
    let p9 := of_not_ne (fun hu => k21 p7 hu p8)
    let p10 := fun hu => k189 p9 hu
    let p11 := of_not_ne (fun hu => k71 p6 p10 hu)
    let p12 := fun hu => k104 hu p9
    let p13 := of_not_ne (fun hu => k3 hu p12 a6)
    let p14 := fun hu => k109 p13 hu
    k395 p11 a1 p14 a3
  have k463 : c 43 ≠ 2 → c 33 ≠ 0 → c 9 ≠ 1 → c 2 ≠ 1 → c 3 = 0 → c 17 ≠ 2 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k54 hu a6
    let p1 := fun hu => k108 hu a6
    let p2 := fun hu => k462 hu a0 a1 a2 a3 a5 p1
    let p3 := fun hu => k461 hu
    let p4 := of_not_ne (fun hu => k37 p2 p3 hu)
    let p5 := of_not_ne (fun hu => k423 a4 hu a2 a0 p0 p4)
    let p6 := fun hu => k115 hu p5
    let p7 := of_not_ne (fun hu => k7 p6 a3 hu)
    let p8 := fun hu => k72 p5 hu
    let p9 := fun hu => k184 hu p4
    let p10 := fun hu => k357 hu p8 p6 p9
    let p11 := of_not_ne (fun hu => k61 a1 p10 hu)
    k114 p7 p11
  have k464 : c 46 = 1 → c 3 = 0 → c 17 ≠ 2 → c 12 ≠ 0 → c 42 ≠ 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k225 hu a0
    let p1 := fun hu => k456 hu p0 a2 a3
    let p2 := fun hu => k461 hu
    let p3 := fun hu => k121 a1 hu
    let p4 := fun hu => k169 hu a0
    let p5 := fun hu => k119 hu a0
    let p6 := of_not_ne (fun hu => k463 hu p1 p4 p5 a1 a2 a5)
    let p7 := fun hu => k325 hu p6
    let p8 := of_not_ne (fun hu => k75 hu a4 p7)
    let p9 := fun hu => k109 hu p8
    let p10 := fun hu => k108 hu a5
    let p11 := of_not_ne (fun hu => k3 p9 hu p10)
    let p12 := fun hu => k101 p11 hu
    let p13 := of_not_ne (fun hu => k13 p3 p12 hu)
    let p14 := fun hu => k158 p13 hu
    let p15 := of_not_ne (fun hu => k37 hu p2 p14)
    let p16 := fun hu => k230 hu p15
    let p17 := of_not_ne (fun hu => k35 p16 hu a2)
    let p18 := fun hu => k236 p17 hu
    let p19 := fun hu => k183 hu p15
    let p20 := fun hu => k104 p11 hu
    let p21 := of_not_ne (fun hu => k21 p19 p20 hu)
    let p22 := fun hu => k187 p21 hu
    k61 p1 p18 p22
  have k465 : c 45 = 2 → c 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k338 hu
    let p1 := fun hu => k310 hu a0
    let p2 := of_not_ne (fun hu => k68 hu p0 p1)
    let p3 := fun hu => k138 hu p2
    let p4 := of_not_ne (fun hu => k11 p3 hu a1)
    let p5 := fun hu => k134 p4 hu
    let p6 := fun hu => k279 hu a0
    let p7 := of_not_ne (fun hu => k56 hu p5 p6)
    let p8 := fun hu => k159 hu p7
    let p9 := fun hu => k331 hu
    let p10 := fun hu => k330 hu
    let p11 := fun hu => k136 p4 hu
    let p12 := of_not_ne (fun hu => k57 p10 p11 hu)
    let p13 := fun hu => k161 hu p12
    k16 p8 p9 p13
  have k466 : c 28 = 0 → c 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k330 hu
    let p1 := fun hu => k133 hu a0
    let p2 := of_not_ne (fun hu => k11 p1 hu a1)
    let p3 := fun hu => k136 p2 hu
    let p4 := fun hu => k159 hu a0
    let p5 := fun hu => k331 hu
    let p6 := of_not_ne (fun hu => k16 p4 p5 hu)
    let p7 := fun hu => k161 p6 hu
    k57 p0 p3 p7
  have k467 : c 32 = 0 → c 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k205 hu a0
    let p1 := fun hu => k60 a0 hu
    let p2 := fun hu => k341 hu p1
    k27 p0 p2 a1
  have k468 : c 18 = 0 → c 46 = 0 → c 14 ≠ 2 → c 48 ≠ 2 → c 19 ≠ 0 → c 23 ≠ 2 → c 17 ≠ 2 → c 21 ≠ 0 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k293 hu a1
    let p1 := fun hu => k97 hu a1
    let p2 := fun hu => k326 a1 hu
    let p3 := fun hu => k230 hu a0
    let p4 := of_not_ne (fun hu => k35 p3 hu a6)
    let p5 := fun hu => k195 hu p4
    let p6 := of_not_ne (fun hu => k23 a8 p5 hu)
    let p7 := fun hu => k202 p6 hu
    let p8 := of_not_ne (fun hu => k89 p2 hu p7)
    let p9 := fun hu => k260 hu p8
    let p10 := of_not_ne (fun hu => k42 a7 p9 hu)
    let p11 := fun hu => k96 hu p10
    let p12 := of_not_ne (fun hu => k2 p1 hu p11)
    let p13 := fun hu => k92 p12 hu
    let p14 := of_not_ne (fun hu => k38 a4 p13 hu)
    let p15 := fun hu => k246 p14 hu
    let p16 := of_not_ne (fun hu => k64 p0 hu p15)
    let p17 := fun hu => k297 p16 hu
    let p18 := of_not_ne (fun hu => k86 hu p17 a3)
    let p19 := fun hu => k218 hu p18
    let p20 := of_not_ne (fun hu => k28 p19 hu a2)
    let p21 := fun hu => k216 p20 hu
    let p22 := of_not_ne (fun hu => k45 hu p21 a5)
    let p23 := fun hu => k262 p22 hu
    let p24 := fun hu => k339 hu
    let p25 := of_not_ne (fun hu => k82 p23 p24 hu)
    let p26 := fun hu => k141 hu p25
    let p27 := fun hu => k465 hu p26
    let p28 := fun hu => k466 hu p26
    let p29 := fun hu => k459 hu p27 p28
    let p30 := fun hu => k242 a0 hu
    let p31 := fun hu => k340 hu
    let p32 := of_not_ne (fun hu => k85 p30 p31 hu)
    let p33 := fun hu => k211 hu p32
    let p34 := fun hu => k467 hu p33
    let p35 := fun hu => k457 hu p34
    let p36 := of_not_ne (fun hu => k69 p29 hu p35)
    let p37 := fun hu => k315 p36 hu
    let p38 := of_not_ne (fun hu => k83 hu p37 p27)
    let p39 := fun hu => k303 hu p38
    let p40 := fun hu => k336 hu
    let p41 := fun hu => k458 hu p34
    let p42 := fun hu => k312 p36 hu
    let p43 := of_not_ne (fun hu => k70 p41 p42 hu)
    let p44 := fun hu => k302 hu p43
    k66 p39 p40 p44
  have k469 : c 46 = 0 → c 14 ≠ 2 → c 48 ≠ 2 → c 3 = 0 → c 23 ≠ 2 → c 17 ≠ 2 → c 21 ≠ 0 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k121 a3 hu
    let p1 := fun hu => k124 a3 hu
    let p2 := fun hu => k468 hu a0 a1 a2 p1 a4 a5 a6 a7
    let p3 := fun hu => k461 hu
    let p4 := of_not_ne (fun hu => k37 p2 p3 hu)
    let p5 := fun hu => k158 hu p4
    let p6 := of_not_ne (fun hu => k13 p0 hu p5)
    let p7 := fun hu => k154 p6 hu
    let p8 := of_not_ne (fun hu => k28 hu p7 a1)
    let p9 := fun hu => k215 p8 hu
    let p10 := of_not_ne (fun hu => k45 p9 hu a4)
    let p11 := fun hu => k326 a0 hu
    let p12 := of_not_ne (fun hu => k417 a0 hu a3 a2 p5)
    let p13 := fun hu => k96 p12 hu
    let p14 := of_not_ne (fun hu => k42 a6 hu p13)
    let p15 := fun hu => k260 p14 hu
    let p16 := of_not_ne (fun hu => k89 p11 p15 hu)
    k377 p10 a2 p16 p4
  have k470 : c 18 = 2 → c 46 = 2 → c 48 ≠ 2 → c 7 ≠ 0 → c 42 ≠ 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k158 hu a0
    let p1 := of_not_ne (fun hu => k13 a3 hu p0)
    let p2 := fun hu => k101 hu p1
    let p3 := fun hu => k108 hu a5
    let p4 := of_not_ne (fun hu => k3 hu p2 p3)
    let p5 := fun hu => k109 p4 hu
    let p6 := of_not_ne (fun hu => k75 p5 a4 hu)
    let p7 := fun hu => k322 hu p6
    let p8 := fun hu => k295 hu a1
    let p9 := fun hu => k170 hu a1
    let p10 := fun hu => k149 hu a1
    let p11 := fun hu => k120 hu a1
    let p12 := fun hu => k325 p6 hu
    let p13 := fun hu => k54 hu a5
    let p14 := of_not_ne (fun hu => k432 hu p7 p8 p9 p10 p11 p12 a4 p13 a2 a0)
    let p15 := fun hu => k184 hu a0
    let p16 := fun hu => k388 hu p2 p5 p15
    let p17 := of_not_ne (fun hu => k71 hu p16 p7)
    k115 p14 p17
  have k471 : c 7 ≠ 2 → c 46 = 2 → c 48 ≠ 2 → c 3 = 0 → c 17 ≠ 2 → c 42 ≠ 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k418 hu a3 a2 a0
    let p1 := fun hu => k295 hu a1
    let p2 := of_not_ne (fun hu => k64 hu p0 p1)
    let p3 := fun hu => k296 p2 hu
    let p4 := of_not_ne (fun hu => k86 p3 hu a2)
    let p5 := fun hu => k151 hu p4
    let p6 := fun hu => k149 hu a1
    let p7 := of_not_ne (fun hu => k12 hu p5 p6)
    let p8 := fun hu => k144 p7 hu
    let p9 := fun hu => k121 a3 hu
    let p10 := of_not_ne (fun hu => k13 p9 hu a0)
    let p11 := fun hu => k101 hu p10
    let p12 := fun hu => k108 hu a6
    let p13 := of_not_ne (fun hu => k3 hu p11 p12)
    let p14 := fun hu => k109 p13 hu
    let p15 := of_not_ne (fun hu => k75 p14 a5 hu)
    let p16 := fun hu => k325 p15 hu
    let p17 := of_not_ne (fun hu => k79 p8 hu p16)
    let p18 := fun hu => k166 hu p17
    let p19 := fun hu => k170 hu a1
    let p20 := of_not_ne (fun hu => k17 hu p18 p19)
    let p21 := fun hu => k162 p20 hu
    let p22 := fun hu => k322 hu p15
    let p23 := of_not_ne (fun hu => k71 p21 hu p22)
    let p24 := fun hu => k116 hu p23
    let p25 := fun hu => k120 hu a1
    let p26 := of_not_ne (fun hu => k7 hu p24 p25)
    let p27 := fun hu => k461 hu
    let p28 := fun hu => k470 hu a1 a2 p9 a5 a6
    let p29 := of_not_ne (fun hu => k37 hu p27 p28)
    let p30 := of_not_ne (fun hu => k462 p29 p16 hu p18 p24 a4 p12)
    k112 p26 p30
  have k472 : c 2 = 0 → c 42 = 2 → c 43 ≠ 2 → c 18 = 0 → c 9 ≠ 2 → c 17 ≠ 2 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k112 a0 hu
    let p1 := fun hu => k8 a0 hu
    let p2 := of_not_ne (fun hu => k462 a3 a2 p0 hu p1 a5 a6)
    let p3 := fun hu => k115 a0 hu
    let p4 := fun hu => k322 hu a1
    let p5 := of_not_ne (fun hu => k71 p3 hu p4)
    k163 p2 p5
  have k473 : c 4 ≠ 2 → c 32 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k465 hu a0
    let p1 := fun hu => k466 hu a0
    let p2 := fun hu => k459 hu p0 p1
    let p3 := fun hu => k457 hu a1
    let p4 := of_not_ne (fun hu => k69 p2 hu p3)
    let p5 := fun hu => k315 p4 hu
    let p6 := of_not_ne (fun hu => k83 hu p5 p0)
    let p7 := fun hu => k303 hu p6
    let p8 := fun hu => k336 hu
    let p9 := fun hu => k458 hu a1
    let p10 := fun hu => k312 p4 hu
    let p11 := of_not_ne (fun hu => k70 p9 p10 hu)
    let p12 := fun hu => k302 hu p11
    k66 p7 p8 p12
  have k474 : c 42 ≠ 0 → c 9 ≠ 1 → c 43 ≠ 2 → c 18 = 0 → c 9 ≠ 2 → c 2 ≠ 2 → c 17 ≠ 2 → c 42 ≠ 1 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k75 a0 a7 hu)
    let p1 := fun hu => k472 hu p0 a2 a3 a4 a6 a8
    let p2 := of_not_ne (fun hu => k7 p1 hu a5)
    let p3 := of_not_ne (fun hu => k17 hu a1 a4)
    let p4 := fun hu => k162 p3 hu
    let p5 := fun hu => k322 hu p0
    let p6 := of_not_ne (fun hu => k71 p4 hu p5)
    k116 p2 p6
  have k475 : c 43 ≠ 2 → c 43 ≠ 0 → c 18 = 0 → c 9 ≠ 2 → c 2 ≠ 2 → c 17 ≠ 2 → c 42 ≠ 1 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k230 hu a2
    let p1 := of_not_ne (fun hu => k35 p0 hu a5)
    let p2 := fun hu => k236 p1 hu
    let p3 := fun hu => k183 hu a2
    let p4 := of_not_ne (fun hu => k79 a1 hu a0)
    let p5 := fun hu => k166 hu p4
    let p6 := of_not_ne (fun hu => k474 hu p5 a0 a2 a3 a4 a5 a6 a7)
    let p7 := fun hu => k109 hu p6
    let p8 := of_not_ne (fun hu => k3 p7 hu a7)
    let p9 := fun hu => k104 p8 hu
    let p10 := of_not_ne (fun hu => k21 p3 p9 hu)
    let p11 := fun hu => k187 p10 hu
    let p12 := of_not_ne (fun hu => k61 hu p2 p11)
    let p13 := fun hu => k112 hu p12
    let p14 := of_not_ne (fun hu => k17 hu p5 a3)
    let p15 := fun hu => k162 p14 hu
    let p16 := fun hu => k190 p10 hu
    let p17 := of_not_ne (fun hu => k71 p15 hu p16)
    let p18 := fun hu => k116 hu p17
    k7 p13 p18 a4
  have k476 : c 14 ≠ 2 → c 48 ≠ 2 → c 3 = 0 → c 23 ≠ 2 → c 17 ≠ 2 → c 21 ≠ 0 → c 12 ≠ 0 → c 42 ≠ 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k469 hu a0 a1 a2 a3 a4 a5 a6
    let p2 := fun hu => k464 hu a2 a4 a6 a7 a8
    let p3 := of_not_ne (fun hu => k84 p1 p2 hu)
    let p4 := fun hu => k121 a2 hu
    let p5 := fun hu => k470 hu p3 a1 p4 a7 a8
    let p6 := of_not_ne (fun hu => k37 hu p0 p5)
    let p7 := fun hu => k230 hu p6
    let p8 := of_not_ne (fun hu => k35 p7 hu a4)
    let p9 := fun hu => k236 p8 hu
    let p10 := fun hu => k183 hu p6
    let p11 := fun hu => k339 hu
    let p12 := fun hu => k242 p6 hu
    let p13 := fun hu => k340 hu
    let p14 := of_not_ne (fun hu => k85 p12 p13 hu)
    let p15 := fun hu => k211 hu p14
    let p16 := fun hu => k467 hu p15
    let p17 := of_not_ne (fun hu => k473 hu p16)
    let p18 := fun hu => k141 p17 hu
    let p19 := of_not_ne (fun hu => k82 hu p11 p18)
    let p20 := fun hu => k262 hu p19
    let p21 := of_not_ne (fun hu => k45 p20 hu a3)
    let p22 := fun hu => k216 hu p21
    let p23 := of_not_ne (fun hu => k28 hu p22 a0)
    let p24 := fun hu => k218 p23 hu
    let p25 := of_not_ne (fun hu => k86 p24 hu a1)
    let p26 := fun hu => k151 hu p25
    let p27 := fun hu => k149 hu p3
    let p28 := of_not_ne (fun hu => k12 hu p26 p27)
    let p29 := fun hu => k144 p28 hu
    let p30 := fun hu => k170 hu p3
    let p31 := fun hu => k120 hu p3
    let p32 := fun hu => k108 hu a8
    let p33 := of_not_ne (fun hu => k475 hu p29 p6 p30 p31 a4 a7 p32)
    let p34 := fun hu => k325 hu p33
    let p35 := of_not_ne (fun hu => k75 hu a7 p34)
    let p36 := fun hu => k109 hu p35
    let p37 := of_not_ne (fun hu => k3 p36 hu p32)
    let p38 := fun hu => k104 p37 hu
    let p39 := of_not_ne (fun hu => k21 p10 p38 hu)
    let p40 := fun hu => k187 p39 hu
    let p41 := of_not_ne (fun hu => k61 hu p9 p40)
    let p42 := fun hu => k112 hu p41
    let p43 := fun hu => k320 hu p35
    let p44 := fun hu => k190 p39 hu
    let p45 := of_not_ne (fun hu => k71 p43 hu p44)
    let p46 := fun hu => k116 hu p45
    k7 p42 p46 p31
  have k477 : c 49 = 2 → c 17 ≠ 2 → c 12 ≠ 0 → c 10 ≠ 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k202 hu a0
    let p1 := of_not_ne (fun hu => k23 a2 hu p0)
    let p2 := fun hu => k195 p1 hu
    let p3 := of_not_ne (fun hu => k35 hu p2 a1)
    let p4 := fun hu => k230 p3 hu
    let p5 := fun hu => k461 hu
    let p6 := fun hu => k272 hu a4
    let p7 := fun hu => k266 hu a4
    let p8 := fun hu => k132 hu a4
    let p9 := fun hu => k108 hu a4
    let p10 := fun hu => k376 p3 p6 p7 p8 p9 a3 a0 hu
    k37 p4 p5 p10
  have k478 : c 46 = 0 → c 0 ≠ 2 → c 11 ≠ 0 → c 3 = 0 → c 25 = 0 → c 24 = 1 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k268 a5 hu
    let p1 := fun hu => k175 hu a5
    let p2 := fun hu => k124 a3 hu
    let p3 := fun hu => k97 hu a0
    let p4 := of_not_ne (fun hu => k2 p3 hu a1)
    let p5 := fun hu => k92 p4 hu
    let p6 := of_not_ne (fun hu => k38 p2 p5 hu)
    let p7 := fun hu => k214 hu p6
    let p8 := fun hu => k253 hu a4
    let p9 := fun hu => k251 hu a5
    let p10 := of_not_ne (fun hu => k40 p8 p9 hu)
    let p11 := fun hu => k249 p10 hu
    let p12 := fun hu => k234 hu p10
    let p13 := fun hu => k127 a3 hu
    let p14 := fun hu => k197 hu a4
    let p15 := of_not_ne (fun hu => k469 a0 p7 hu a3 p11 p12 p13 p14)
    let p16 := fun hu => k182 hu p15
    let p17 := of_not_ne (fun hu => k19 hu p1 p16)
    let p18 := fun hu => k177 p17 hu
    let p19 := fun hu => k147 hu a0
    let p20 := fun hu => k152 hu p15
    let p21 := of_not_ne (fun hu => k12 p19 hu p20)
    let p22 := fun hu => k145 p21 hu
    let p23 := of_not_ne (fun hu => k79 p18 p22 hu)
    let p24 := fun hu => k325 hu p23
    let p25 := of_not_ne (fun hu => k75 hu p0 p24)
    let p26 := fun hu => k109 hu p25
    let p27 := of_not_ne (fun hu => k3 p26 hu a6)
    let p28 := fun hu => k104 p27 hu
    let p29 := fun hu => k320 hu p25
    let p30 := fun hu => k168 hu a0
    let p31 := fun hu => k167 hu p23
    let p32 := of_not_ne (fun hu => k17 p30 hu p31)
    let p33 := fun hu => k163 p32 hu
    let p34 := of_not_ne (fun hu => k71 p29 p33 hu)
    let p35 := fun hu => k190 hu p34
    k21 a2 p28 p35
  have k479 : c 42 = 0 → c 2 ≠ 2 → c 33 ≠ 1 → c 11 ≠ 0 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k109 hu a0
    let p1 := of_not_ne (fun hu => k3 p0 hu a4)
    let p2 := fun hu => k104 p1 hu
    let p3 := of_not_ne (fun hu => k21 a3 p2 hu)
    let p4 := fun hu => k187 p3 hu
    let p5 := of_not_ne (fun hu => k61 hu a2 p4)
    let p6 := fun hu => k112 hu p5
    let p7 := fun hu => k320 hu a0
    let p8 := fun hu => k190 p3 hu
    let p9 := of_not_ne (fun hu => k71 p7 hu p8)
    let p10 := fun hu => k116 hu p9
    k7 p6 p10 a1
  have k480 : c 46 = 2 → c 18 = 0 → c 3 = 0 → c 25 = 0 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k120 hu a0
    let p1 := fun hu => k230 hu a1
    let p2 := fun hu => k253 hu a3
    let p3 := fun hu => k251 hu a4
    let p4 := of_not_ne (fun hu => k40 p2 p3 hu)
    let p5 := fun hu => k234 hu p4
    let p6 := of_not_ne (fun hu => k35 p1 hu p5)
    let p7 := fun hu => k236 p6 hu
    let p8 := fun hu => k183 hu a1
    let p9 := fun hu => k108 hu a5
    let p10 := fun hu => k479 hu p0 p7 p8 p9
    let p11 := fun hu => k268 a4 hu
    let p12 := of_not_ne (fun hu => k75 p10 p11 hu)
    let p13 := fun hu => k325 p12 hu
    let p14 := fun hu => k170 hu a0
    let p15 := of_not_ne (fun hu => k475 p13 hu a1 p14 p0 p5 p11 p9)
    let p16 := fun hu => k177 hu p15
    let p17 := fun hu => k175 hu a4
    let p18 := of_not_ne (fun hu => k19 p16 p17 hu)
    let p19 := fun hu => k182 p18 hu
    let p20 := of_not_ne (fun hu => k471 hu a0 p19 a2 p5 p11 a5)
    let p21 := fun hu => k249 p4 hu
    let p22 := fun hu => k127 a2 hu
    let p23 := fun hu => k197 hu a3
    let p24 := of_not_ne (fun hu => k476 hu p19 a2 p21 p5 p22 p23 p11 a5)
    k155 p20 p24
  have k481 : c 18 = 0 → c 3 = 0 → c 25 = 0 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k127 a1 hu
    let p1 := fun hu => k253 hu a2
    let p2 := fun hu => k251 hu a3
    let p3 := of_not_ne (fun hu => k40 p1 p2 hu)
    let p4 := fun hu => k234 hu p3
    let p5 := fun hu => k197 hu a2
    let p6 := fun hu => k268 a3 hu
    let p7 := fun hu => k464 hu a1 p4 p5 p6 a4
    let p8 := fun hu => k480 hu a0 a1 a2 a3 a4
    let p9 := of_not_ne (fun hu => k84 hu p7 p8)
    let p10 := fun hu => k326 p9 hu
    let p11 := fun hu => k175 hu a3
    let p12 := fun hu => k477 hu p4 p5 p11 a4
    let p13 := of_not_ne (fun hu => k89 p10 hu p12)
    let p14 := fun hu => k260 hu p13
    let p15 := fun hu => k183 hu a0
    let p16 := fun hu => k108 hu a4
    let p17 := of_not_ne (fun hu => k478 p9 hu p15 a1 a2 a3 p16)
    let p18 := fun hu => k96 p17 hu
    k42 p0 p14 p18
  have k482 : c 46 = 0 → c 11 ≠ 0 → c 3 = 0 → c 49 ≠ 2 → c 25 = 0 → c 24 = 1 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k127 a2 hu
    let p1 := fun hu => k326 a0 hu
    let p2 := of_not_ne (fun hu => k89 p1 hu a3)
    let p3 := fun hu => k260 hu p2
    let p4 := of_not_ne (fun hu => k478 a0 hu a1 a2 a4 a5 a6)
    let p5 := fun hu => k96 p4 hu
    k42 p0 p3 p5
  have k483 : c 3 = 0 → c 25 = 0 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k175 hu a2
    let p1 := fun hu => k481 hu a0 a1 a2 a3
    let p2 := fun hu => k461 hu
    let p3 := of_not_ne (fun hu => k37 p1 p2 hu)
    let p4 := fun hu => k121 a0 hu
    let p5 := fun hu => k158 hu p3
    let p6 := of_not_ne (fun hu => k13 p4 hu p5)
    let p7 := fun hu => k101 hu p6
    let p8 := fun hu => k108 hu a3
    let p9 := of_not_ne (fun hu => k3 hu p7 p8)
    let p10 := fun hu => k103 p9 hu
    let p11 := fun hu => k231 hu p3
    let p12 := fun hu => k197 hu a1
    let p13 := fun hu => k477 hu p11 p12 p0 a3
    let p14 := fun hu => k482 hu p10 a0 p13 a1 a2 p8
    let p15 := fun hu => k268 a2 hu
    let p16 := fun hu => k464 hu a0 p11 p12 p15 a3
    let p17 := of_not_ne (fun hu => k84 p14 p16 hu)
    let p18 := of_not_ne (fun hu => k470 p3 p17 hu p4 p15 a3)
    let p19 := fun hu => k182 hu p18
    let p20 := of_not_ne (fun hu => k19 hu p0 p19)
    let p21 := fun hu => k177 p20 hu
    let p22 := fun hu => k109 p9 hu
    let p23 := fun hu => k184 hu p3
    let p24 := fun hu => k388 hu p7 p22 p23
    let p25 := of_not_ne (fun hu => k75 p22 p15 hu)
    let p26 := fun hu => k322 hu p25
    let p27 := of_not_ne (fun hu => k71 hu p24 p26)
    let p28 := fun hu => k162 hu p27
    let p29 := fun hu => k170 hu p17
    let p30 := of_not_ne (fun hu => k17 p28 hu p29)
    let p31 := fun hu => k166 p30 hu
    let p32 := fun hu => k325 p25 hu
    k79 p21 p31 p32
  have k484 : c 1 = 0 → c 46 = 2 → c 25 = 0 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k109 a0 hu
    let p1 := fun hu => k268 a3 hu
    let p2 := of_not_ne (fun hu => k75 p0 p1 hu)
    let p3 := fun hu => k325 p2 hu
    let p4 := fun hu => k461 hu
    let p5 := fun hu => k4 a0 hu
    let p6 := fun hu => k483 hu a2 a3 a4
    let p7 := of_not_ne (fun hu => k381 a4 p5 p6 hu)
    let p8 := fun hu => k158 p7 hu
    let p9 := of_not_ne (fun hu => k37 hu p4 p8)
    let p10 := fun hu => k170 hu a1
    let p11 := fun hu => k120 hu a1
    let p12 := fun hu => k253 hu a2
    let p13 := fun hu => k251 hu a3
    let p14 := of_not_ne (fun hu => k40 p12 p13 hu)
    let p15 := fun hu => k234 hu p14
    let p16 := fun hu => k5 a0 hu
    let p17 := of_not_ne (fun hu => k475 p3 hu p9 p10 p11 p15 p1 p16)
    let p18 := fun hu => k144 hu p17
    let p19 := fun hu => k149 hu a1
    let p20 := of_not_ne (fun hu => k12 p18 hu p19)
    let p21 := fun hu => k151 p20 hu
    let p22 := fun hu => k177 hu p17
    let p23 := fun hu => k175 hu a3
    let p24 := of_not_ne (fun hu => k19 p22 p23 hu)
    let p25 := fun hu => k182 p24 hu
    let p26 := of_not_ne (fun hu => k86 hu p21 p25)
    let p27 := fun hu => k218 hu p26
    let p28 := fun hu => k155 p7 hu
    let p29 := of_not_ne (fun hu => k28 p27 hu p28)
    let p30 := fun hu => k339 hu
    let p31 := fun hu => k242 p9 hu
    let p32 := fun hu => k340 hu
    let p33 := of_not_ne (fun hu => k85 p31 p32 hu)
    let p34 := fun hu => k211 hu p33
    let p35 := fun hu => k467 hu p34
    let p36 := of_not_ne (fun hu => k473 hu p35)
    let p37 := fun hu => k141 p36 hu
    let p38 := of_not_ne (fun hu => k82 hu p30 p37)
    let p39 := fun hu => k262 hu p38
    let p40 := fun hu => k249 p14 hu
    let p41 := of_not_ne (fun hu => k45 p39 hu p40)
    k216 p29 p41
  have k485 : c 11 ≠ 0 → c 11 ≠ 1 → c 9 ≠ 2 → c 6 ≠ 2 → c 2 ≠ 2 → c 7 ≠ 1 → c 23 ≠ 2 → c 17 ≠ 2 → c 24 = 1 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k461 hu
    let p2 := of_not_ne (fun hu => k21 a0 a1 hu)
    let p3 := fun hu => k184 p2 hu
    let p4 := of_not_ne (fun hu => k37 hu p1 p3)
    let p5 := fun hu => k242 p4 hu
    let p6 := fun hu => k340 hu
    let p7 := of_not_ne (fun hu => k85 p5 p6 hu)
    let p8 := fun hu => k211 hu p7
    let p9 := fun hu => k467 hu p8
    let p10 := of_not_ne (fun hu => k473 hu p9)
    let p11 := fun hu => k141 p10 hu
    let p12 := of_not_ne (fun hu => k82 hu p0 p11)
    let p13 := fun hu => k262 hu p12
    let p14 := of_not_ne (fun hu => k45 p13 hu a6)
    let p15 := fun hu => k216 hu p14
    let p16 := fun hu => k156 hu p4
    let p17 := of_not_ne (fun hu => k13 p16 a5 hu)
    let p18 := fun hu => k155 p17 hu
    let p19 := of_not_ne (fun hu => k28 hu p15 p18)
    let p20 := fun hu => k230 hu p4
    let p21 := of_not_ne (fun hu => k35 p20 hu a7)
    let p22 := fun hu => k236 p21 hu
    let p23 := fun hu => k479 hu a4 p22 a0 a9
    let p24 := fun hu => k268 a8 hu
    let p25 := of_not_ne (fun hu => k75 p23 p24 hu)
    let p26 := fun hu => k325 p25 hu
    let p27 := of_not_ne (fun hu => k475 p26 hu p4 a2 a4 a7 p24 a9)
    let p28 := fun hu => k144 hu p27
    let p29 := of_not_ne (fun hu => k12 p28 hu a3)
    let p30 := fun hu => k151 p29 hu
    let p31 := fun hu => k177 hu p27
    let p32 := fun hu => k175 hu a8
    let p33 := of_not_ne (fun hu => k19 p31 p32 hu)
    let p34 := fun hu => k182 p33 hu
    let p35 := of_not_ne (fun hu => k86 hu p30 p34)
    k218 p19 p35
  have k486 : c 48 = 1 → c 7 ≠ 2 → c 34 ≠ 2 → c 3 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k219 hu a0
    let p1 := of_not_ne (fun hu => k434 a3 hu p0 a1)
    let p2 := fun hu => k297 hu a0
    let p3 := of_not_ne (fun hu => k64 hu p2 a2)
    k244 p1 p3
  have k487 : c 48 = 2 → c 14 ≠ 0 → c 23 ≠ 2 → c 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k182 hu a0
    let p1 := of_not_ne (fun hu => k19 hu a3 p0)
    let p2 := fun hu => k171 p1 hu
    let p3 := fun hu => k220 hu a0
    let p4 := of_not_ne (fun hu => k28 a1 hu p3)
    let p5 := fun hu => k216 p4 hu
    k45 p2 p5 a2
  have k488 : c 46 = 2 → c 25 = 0 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k268 a2 hu
    let p1 := fun hu => k484 hu a0 a1 a2 a3
    let p2 := fun hu => k108 hu a3
    let p3 := of_not_ne (fun hu => k3 p1 hu p2)
    let p4 := fun hu => k104 p3 hu
    let p5 := fun hu => k170 hu a0
    let p6 := fun hu => k149 hu a0
    let p7 := fun hu => k120 hu a0
    let p8 := fun hu => k101 p3 hu
    let p9 := fun hu => k253 hu a1
    let p10 := fun hu => k251 hu a2
    let p11 := of_not_ne (fun hu => k40 p9 p10 hu)
    let p12 := fun hu => k249 p11 hu
    let p13 := fun hu => k234 hu p11
    let p14 := of_not_ne (fun hu => k485 hu p4 p5 p6 p7 p8 p12 p13 a2 p2)
    let p15 := fun hu => k183 p14 hu
    let p16 := fun hu => k461 hu
    let p17 := of_not_ne (fun hu => k37 p15 p16 hu)
    let p18 := fun hu => k158 hu p17
    let p19 := fun hu => k295 hu a0
    let p20 := fun hu => k483 hu a1 a2 a3
    let p21 := fun hu => k132 hu a3
    let p22 := of_not_ne (fun hu => k9 p20 hu p21)
    let p23 := fun hu => k486 hu p18 p19 p22
    let p24 := of_not_ne (fun hu => k13 hu p8 p18)
    let p25 := fun hu => k153 p24 hu
    let p26 := fun hu => k175 hu a2
    let p27 := fun hu => k487 hu p25 p12 p26
    let p28 := of_not_ne (fun hu => k86 hu p23 p27)
    let p29 := fun hu => k150 hu p28
    let p30 := of_not_ne (fun hu => k12 p29 hu p6)
    let p31 := fun hu => k145 p30 hu
    let p32 := fun hu => k188 p14 hu
    let p33 := fun hu => k404 hu p31 p5 p32
    let p34 := of_not_ne (fun hu => k75 hu p0 p33)
    let p35 := fun hu => k180 hu p28
    let p36 := of_not_ne (fun hu => k19 p35 p26 hu)
    let p37 := fun hu => k179 p36 hu
    let p38 := of_not_ne (fun hu => k79 hu p31 p37)
    k323 p34 p38
  have k489 : c 7 = 0 → c 43 ≠ 2 → c 48 ≠ 2 → c 46 ≠ 2 → c 3 ≠ 0 → c 49 ≠ 2 → c 21 ≠ 0 → c 12 ≠ 0 → c 42 ≠ 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k15 a0 hu
    let p1 := of_not_ne (fun hu => k381 a9 hu a4 p0)
    let p2 := fun hu => k104 p1 hu
    let p3 := fun hu => k156 a0 hu
    let p4 := fun hu => k461 hu
    let p5 := of_not_ne (fun hu => k37 p3 p4 hu)
    let p6 := fun hu => k184 hu p5
    let p7 := of_not_ne (fun hu => k21 hu p2 p6)
    let p8 := fun hu => k272 hu a9
    let p9 := fun hu => k54 hu a9
    let p10 := fun hu => k426 a4 p8 a6 hu p9 a2 p0
    let p11 := of_not_ne (fun hu => k84 hu p10 a3)
    let p12 := of_not_ne (fun hu => k408 p11 a7 hu a5)
    let p13 := fun hu => k222 p12 hu
    let p14 := fun hu => k168 hu p11
    let p15 := fun hu => k429 hu p14 a1 a8
    let p16 := fun hu => k118 hu p11
    k367 p7 p13 p15 p16
  have k490 : c 48 = 0 → c 48 ≠ 2 → c 25 = 0 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k180 hu a0
    let p2 := fun hu => k175 hu a3
    let p3 := of_not_ne (fun hu => k19 p1 p2 hu)
    let p4 := fun hu => k179 p3 hu
    let p5 := fun hu => k488 hu a2 a3 a4
    let p6 := fun hu => k483 hu a2 a3 a4
    let p7 := fun hu => k253 hu a2
    let p8 := fun hu => k251 hu a3
    let p9 := of_not_ne (fun hu => k40 p7 p8 hu)
    let p10 := fun hu => k234 hu p9
    let p11 := fun hu => k197 hu a2
    let p12 := fun hu => k477 hu p10 p11 p2 a4
    let p13 := fun hu => k256 hu a2
    let p14 := fun hu => k268 a3 hu
    let p15 := fun hu => k489 hu p4 a1 p5 p6 p12 p13 p11 p14 a4
    let p16 := fun hu => k132 hu a4
    let p17 := of_not_ne (fun hu => k9 p6 hu p16)
    let p18 := fun hu => k122 p17 hu
    let p19 := of_not_ne (fun hu => k13 p15 p18 hu)
    let p20 := fun hu => k158 p19 hu
    let p21 := of_not_ne (fun hu => k37 hu p0 p20)
    let p22 := fun hu => k242 p21 hu
    let p23 := fun hu => k340 hu
    let p24 := of_not_ne (fun hu => k85 p22 p23 hu)
    let p25 := fun hu => k211 hu p24
    let p26 := fun hu => k467 hu p25
    let p27 := of_not_ne (fun hu => k473 hu p26)
    let p28 := fun hu => k218 hu a0
    let p29 := fun hu => k155 p19 hu
    let p30 := of_not_ne (fun hu => k28 p28 hu p29)
    let p31 := fun hu => k216 p30 hu
    let p32 := fun hu => k173 p3 hu
    let p33 := of_not_ne (fun hu => k45 hu p31 p32)
    let p34 := fun hu => k262 p33 hu
    let p35 := fun hu => k339 hu
    let p36 := of_not_ne (fun hu => k82 p34 p35 hu)
    k141 p27 p36
  have k491 : c 43 ≠ 2 → c 14 ≠ 1 → c 48 ≠ 2 → c 46 ≠ 2 → c 3 ≠ 0 → c 49 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 21 ≠ 0 → c 12 ≠ 0 → c 42 ≠ 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k489 hu a0 a2 a3 a4 a5 a8 a9 a10 a11
    let p2 := fun hu => k132 hu a11
    let p3 := of_not_ne (fun hu => k9 a4 hu p2)
    let p4 := fun hu => k122 p3 hu
    let p5 := of_not_ne (fun hu => k13 p1 p4 hu)
    let p6 := fun hu => k158 p5 hu
    let p7 := of_not_ne (fun hu => k37 hu p0 p6)
    let p8 := fun hu => k155 p5 hu
    let p9 := of_not_ne (fun hu => k28 hu a1 p8)
    let p10 := fun hu => k212 p9 hu
    let p11 := fun hu => k468 p7 hu p8 a2 p10 a6 a7 a8 a9
    let p12 := of_not_ne (fun hu => k84 p11 hu a3)
    let p13 := fun hu => k225 hu p12
    let p14 := fun hu => k456 hu p13 a7 a9
    let p15 := fun hu => k169 hu p12
    let p16 := fun hu => k119 hu p12
    let p17 := fun hu => k108 hu a11
    k462 p7 a0 p14 p15 p16 a7 p17
  have k492 : c 48 ≠ 2 → c 25 = 0 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k490 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => k86 p0 hu a0)
    let p2 := fun hu => k151 hu p1
    let p3 := fun hu => k219 hu p1
    let p4 := fun hu => k488 hu a1 a2 a3
    let p5 := fun hu => k483 hu a1 a2 a3
    let p6 := fun hu => k253 hu a1
    let p7 := fun hu => k251 hu a2
    let p8 := of_not_ne (fun hu => k40 p6 p7 hu)
    let p9 := fun hu => k234 hu p8
    let p10 := fun hu => k197 hu a1
    let p11 := fun hu => k175 hu a2
    let p12 := fun hu => k477 hu p9 p10 p11 a3
    let p13 := fun hu => k249 p8 hu
    let p14 := fun hu => k256 hu a1
    let p15 := fun hu => k268 a2 hu
    let p16 := of_not_ne (fun hu => k491 hu p3 a0 p4 p5 p12 p13 p9 p14 p10 p15 a3)
    let p17 := fun hu => k146 hu p16
    let p18 := of_not_ne (fun hu => k12 hu p2 p17)
    let p19 := fun hu => k147 p18 hu
    let p20 := of_not_ne (fun hu => k84 p19 hu p4)
    let p21 := fun hu => k225 hu p20
    let p22 := fun hu => k456 hu p21 p9 p10
    let p23 := fun hu => k461 hu
    let p24 := fun hu => k132 hu a3
    let p25 := of_not_ne (fun hu => k9 p5 hu p24)
    let p26 := fun hu => k128 p25 hu
    let p27 := of_not_ne (fun hu => k42 p14 p26 hu)
    let p28 := of_not_ne (fun hu => k424 p27 p5 p20 a0 hu)
    let p29 := fun hu => k158 p28 hu
    let p30 := of_not_ne (fun hu => k37 hu p23 p29)
    let p31 := fun hu => k230 hu p30
    let p32 := of_not_ne (fun hu => k35 p31 hu p9)
    let p33 := fun hu => k236 p32 hu
    let p34 := fun hu => k183 hu p30
    let p35 := fun hu => k325 hu p16
    let p36 := of_not_ne (fun hu => k75 hu p15 p35)
    let p37 := fun hu => k109 hu p36
    let p38 := fun hu => k108 hu a3
    let p39 := of_not_ne (fun hu => k3 p37 hu p38)
    let p40 := fun hu => k104 p39 hu
    let p41 := fun hu => k167 hu p16
    let p42 := fun hu => k122 p25 hu
    let p43 := of_not_ne (fun hu => k485 p34 p40 p41 p17 hu p42 p13 p9 a2 p38)
    let p44 := fun hu => k114 p43 hu
    k61 p22 p33 p44
  have k493 : c 43 = 2 → c 33 ≠ 1 → c 12 ≠ 1 → c 11 ≠ 0 → c 46 ≠ 2 → c 49 ≠ 2 → c 42 ≠ 1 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k325 hu a0
    let p1 := of_not_ne (fun hu => k75 hu a6 p0)
    let p2 := fun hu => k320 hu p1
    let p3 := of_not_ne (fun hu => k479 p1 hu a1 a3 a7)
    let p4 := fun hu => k117 p3 hu
    let p5 := of_not_ne (fun hu => k71 p2 hu p4)
    let p6 := fun hu => k163 hu p5
    let p7 := fun hu => k167 hu a0
    let p8 := of_not_ne (fun hu => k17 hu p6 p7)
    let p9 := fun hu => k114 p3 hu
    let p10 := of_not_ne (fun hu => k61 hu a1 p9)
    let p11 := fun hu => k221 hu p10
    let p12 := fun hu => k419 hu a2 p11 a5
    let p13 := of_not_ne (fun hu => k84 hu p12 a4)
    k168 p8 p13
  have k494 : c 25 = 0 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k483 hu a0 a1 a2
    let p2 := fun hu => k132 hu a2
    let p3 := of_not_ne (fun hu => k9 p1 hu p2)
    let p4 := of_not_ne (fun hu => k492 hu a0 a1 a2)
    let p5 := fun hu => k253 hu a0
    let p6 := fun hu => k251 hu a1
    let p7 := of_not_ne (fun hu => k40 p5 p6 hu)
    let p8 := fun hu => k249 p7 hu
    let p9 := fun hu => k175 hu a1
    let p10 := of_not_ne (fun hu => k487 p4 hu p8 p9)
    let p11 := fun hu => k212 p10 hu
    let p12 := fun hu => k29 p10 hu
    let p13 := of_not_ne (fun hu => k434 p3 p11 p12 hu)
    let p14 := fun hu => k158 p13 hu
    let p15 := of_not_ne (fun hu => k37 hu p0 p14)
    let p16 := fun hu => k230 hu p15
    let p17 := fun hu => k234 hu p7
    let p18 := of_not_ne (fun hu => k35 p16 hu p17)
    let p19 := fun hu => k236 p18 hu
    let p20 := fun hu => k195 hu p18
    let p21 := fun hu => k183 hu p15
    let p22 := fun hu => k488 hu a0 a1 a2
    let p23 := fun hu => k197 hu a0
    let p24 := fun hu => k477 hu p17 p23 p9 a2
    let p25 := fun hu => k268 a1 hu
    let p26 := fun hu => k108 hu a2
    let p27 := fun hu => k493 hu p19 p20 p21 p22 p24 p25 p26
    let p28 := fun hu => k182 hu p4
    let p29 := of_not_ne (fun hu => k19 hu p9 p28)
    let p30 := fun hu => k177 p29 hu
    let p31 := of_not_ne (fun hu => k79 p30 hu p27)
    let p32 := fun hu => k145 hu p31
    let p33 := fun hu => k152 hu p4
    let p34 := of_not_ne (fun hu => k12 hu p32 p33)
    let p35 := fun hu => k147 p34 hu
    let p36 := of_not_ne (fun hu => k84 p35 hu p22)
    let p37 := fun hu => k225 hu p36
    let p38 := fun hu => k456 hu p37 p17 p23
    let p39 := fun hu => k166 hu p31
    let p40 := fun hu => k119 hu p36
    k462 p15 p27 p38 p39 p40 p17 p26
  have k495 : c 46 = 1 → c 17 ≠ 2 → c 12 ≠ 0 → c 43 ≠ 2 → c 18 = 0 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k225 hu a0
    let p1 := fun hu => k456 hu p0 a1 a2
    let p2 := fun hu => k169 hu a0
    let p3 := fun hu => k119 hu a0
    k462 a4 a3 p1 p2 p3 a1 a5
  have k496 : c 48 = 2 → c 6 ≠ 0 → c 43 ≠ 2 → c 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k182 hu a0
    let p1 := of_not_ne (fun hu => k19 hu a3 p0)
    let p2 := fun hu => k177 p1 hu
    let p3 := fun hu => k152 hu a0
    let p4 := of_not_ne (fun hu => k12 a1 hu p3)
    let p5 := fun hu => k145 p4 hu
    k79 p2 p5 a2
  have k497 : c 7 ≠ 2 → c 48 ≠ 2 → c 46 = 0 → c 7 ≠ 0 → c 21 ≠ 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k13 a3 hu a0)
    let p1 := fun hu => k101 hu p0
    let p2 := of_not_ne (fun hu => k381 a5 p1 hu a0)
    let p3 := fun hu => k127 p2 hu
    let p4 := of_not_ne (fun hu => k417 a2 hu p2 a1 a0)
    let p5 := fun hu => k96 p4 hu
    k42 p3 a4 p5
  have k498 : c 3 = 0 → c 14 ≠ 2 → c 48 ≠ 2 → c 46 = 0 → c 17 ≠ 2 → c 12 ≠ 0 → c 21 ≠ 1 → c 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k293 hu a3
    let p1 := fun hu => k127 a0 hu
    let p2 := of_not_ne (fun hu => k469 a3 a1 a2 a0 hu a4 p1 a5)
    let p3 := fun hu => k173 hu p2
    let p4 := of_not_ne (fun hu => k19 hu a7 p3)
    let p5 := fun hu => k180 p4 hu
    let p6 := of_not_ne (fun hu => k86 p5 hu a2)
    let p7 := fun hu => k297 hu p6
    let p8 := fun hu => k124 a0 hu
    let p9 := fun hu => k97 hu a3
    let p10 := of_not_ne (fun hu => k42 p1 a6 hu)
    let p11 := fun hu => k96 hu p10
    let p12 := of_not_ne (fun hu => k2 p9 hu p11)
    let p13 := fun hu => k92 p12 hu
    let p14 := of_not_ne (fun hu => k38 p8 p13 hu)
    let p15 := fun hu => k246 p14 hu
    k64 p0 p7 p15
  have k499 : c 48 = 1 → c 19 ≠ 1 → c 14 ≠ 2 → c 34 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k219 hu a0
    let p1 := of_not_ne (fun hu => k28 hu p0 a2)
    let p2 := fun hu => k212 p1 hu
    let p3 := fun hu => k297 hu a0
    let p4 := of_not_ne (fun hu => k64 a3 p3 hu)
    let p5 := fun hu => k246 hu p4
    k38 p2 a1 p5
  have k500 : c 12 ≠ 0 → c 43 ≠ 2 → c 18 = 0 → c 46 ≠ 2 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k242 a2 hu
    let p2 := fun hu => k340 hu
    let p3 := of_not_ne (fun hu => k85 p1 p2 hu)
    let p4 := fun hu => k211 hu p3
    let p5 := fun hu => k467 hu p4
    let p6 := of_not_ne (fun hu => k473 hu p5)
    let p7 := fun hu => k141 p6 hu
    let p8 := of_not_ne (fun hu => k82 hu p0 p7)
    let p9 := fun hu => k262 hu p8
    let p10 := fun hu => k494 hu a4 a5
    let p11 := fun hu => k272 hu a5
    let p12 := of_not_ne (fun hu => k51 p10 hu p11)
    let p13 := fun hu => k198 hu p12
    let p14 := of_not_ne (fun hu => k23 a0 p13 hu)
    let p15 := fun hu => k196 p14 hu
    let p16 := fun hu => k108 hu a5
    let p17 := fun hu => k495 hu p15 a0 a1 a2 p16
    let p18 := of_not_ne (fun hu => k84 hu p17 a3)
    let p19 := fun hu => k147 hu p18
    let p20 := fun hu => k175 hu a4
    let p21 := fun hu => k496 hu p19 a1 p20
    let p22 := fun hu => k156 hu a2
    let p23 := fun hu => k257 hu p12
    let p24 := of_not_ne (fun hu => k497 hu p21 p18 p22 p23 a5)
    let p25 := fun hu => k155 p24 hu
    let p26 := fun hu => k498 hu p25 p21 p18 p15 a0 p23 p20
    let p27 := fun hu => k132 hu a5
    let p28 := of_not_ne (fun hu => k9 p26 hu p27)
    let p29 := fun hu => k125 p28 hu
    let p30 := fun hu => k293 hu p18
    let p31 := fun hu => k499 hu p29 p25 p30
    let p32 := of_not_ne (fun hu => k86 hu p31 p21)
    let p33 := fun hu => k218 hu p32
    let p34 := of_not_ne (fun hu => k28 p33 hu p25)
    let p35 := fun hu => k216 p34 hu
    let p36 := fun hu => k180 hu p32
    let p37 := of_not_ne (fun hu => k19 p36 p20 hu)
    let p38 := fun hu => k173 p37 hu
    k45 p9 p35 p38
  have k501 : c 48 = 0 → c 14 ≠ 2 → c 23 ≠ 0 → c 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k218 hu a0
    let p1 := of_not_ne (fun hu => k28 p0 hu a1)
    let p2 := fun hu => k216 p1 hu
    let p3 := fun hu => k180 hu a0
    let p4 := of_not_ne (fun hu => k19 p3 a3 hu)
    let p5 := fun hu => k173 p4 hu
    k45 a2 p2 p5
  have k502 : c 46 = 0 → c 43 ≠ 2 → c 18 = 0 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k147 hu a0
    let p1 := fun hu => k175 hu a3
    let p2 := fun hu => k496 hu p0 a1 p1
    let p3 := fun hu => k156 hu a2
    let p4 := fun hu => k494 hu a3 a4
    let p5 := fun hu => k272 hu a4
    let p6 := of_not_ne (fun hu => k51 p4 hu p5)
    let p7 := fun hu => k257 hu p6
    let p8 := of_not_ne (fun hu => k497 hu p2 a0 p3 p7 a4)
    let p9 := fun hu => k155 p8 hu
    let p10 := fun hu => k339 hu
    let p11 := fun hu => k242 a2 hu
    let p12 := fun hu => k340 hu
    let p13 := of_not_ne (fun hu => k85 p11 p12 hu)
    let p14 := fun hu => k211 hu p13
    let p15 := fun hu => k467 hu p14
    let p16 := of_not_ne (fun hu => k473 hu p15)
    let p17 := fun hu => k141 p16 hu
    let p18 := of_not_ne (fun hu => k82 hu p10 p17)
    let p19 := fun hu => k262 hu p18
    let p20 := fun hu => k501 hu p9 p19 p1
    let p21 := of_not_ne (fun hu => k86 p20 hu p2)
    let p22 := fun hu => k293 hu a0
    let p23 := of_not_ne (fun hu => k499 p21 hu p9 p22)
    let p24 := fun hu => k125 hu p23
    let p25 := fun hu => k132 hu a4
    let p26 := of_not_ne (fun hu => k9 hu p24 p25)
    let p27 := fun hu => k127 p26 hu
    let p28 := fun hu => k97 hu a0
    let p29 := fun hu => k92 hu p23
    let p30 := of_not_ne (fun hu => k2 p28 p29 hu)
    let p31 := fun hu => k96 p30 hu
    k42 p27 p7 p31
  have k503 : c 43 ≠ 2 → c 18 = 0 → c 46 ≠ 2 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k494 hu a3 a4
    let p1 := fun hu => k272 hu a4
    let p2 := of_not_ne (fun hu => k51 p0 hu p1)
    let p3 := fun hu => k257 hu p2
    let p4 := fun hu => k502 hu a0 a1 a3 a4
    let p5 := of_not_ne (fun hu => k84 p4 hu a2)
    let p6 := of_not_ne (fun hu => k500 hu a0 a1 a2 a3 a4)
    let p7 := fun hu => k24 p6 hu
    let p8 := fun hu => k191 p6 hu
    let p9 := of_not_ne (fun hu => k419 p5 p7 p8 hu)
    let p10 := fun hu => k261 hu p9
    let p11 := of_not_ne (fun hu => k42 hu p3 p10)
    let p12 := fun hu => k127 hu p11
    let p13 := fun hu => k132 hu a4
    let p14 := of_not_ne (fun hu => k9 p12 hu p13)
    let p15 := fun hu => k125 p14 hu
    let p16 := fun hu => k94 hu p11
    let p17 := fun hu => k98 hu p5
    let p18 := of_not_ne (fun hu => k2 p16 p17 hu)
    let p19 := fun hu => k93 p18 hu
    let p20 := of_not_ne (fun hu => k38 hu p15 p19)
    let p21 := fun hu => k244 p20 hu
    let p22 := fun hu => k294 hu p5
    let p23 := of_not_ne (fun hu => k64 p21 p22 hu)
    let p24 := fun hu => k156 hu a1
    let p25 := fun hu => k122 p14 hu
    let p26 := of_not_ne (fun hu => k13 p24 p25 hu)
    let p27 := fun hu => k155 p26 hu
    let p28 := fun hu => k339 hu
    let p29 := fun hu => k242 a1 hu
    let p30 := fun hu => k340 hu
    let p31 := of_not_ne (fun hu => k85 p29 p30 hu)
    let p32 := fun hu => k211 hu p31
    let p33 := fun hu => k467 hu p32
    let p34 := of_not_ne (fun hu => k473 hu p33)
    let p35 := fun hu => k141 p34 hu
    let p36 := of_not_ne (fun hu => k82 hu p28 p35)
    let p37 := fun hu => k262 hu p36
    let p38 := fun hu => k175 hu a3
    let p39 := fun hu => k501 hu p27 p37 p38
    let p40 := fun hu => k499 hu p15 p27 p21
    let p41 := of_not_ne (fun hu => k86 p39 p40 hu)
    k298 p23 p41
  have k504 : c 3 = 0 → c 46 = 1 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k494 hu a2 a3
    let p1 := fun hu => k272 hu a3
    let p2 := of_not_ne (fun hu => k51 p0 hu p1)
    let p3 := fun hu => k198 hu p2
    let p4 := fun hu => k127 a0 hu
    let p5 := fun hu => k257 hu p2
    let p6 := of_not_ne (fun hu => k42 p4 p5 hu)
    let p7 := fun hu => k261 p6 hu
    let p8 := of_not_ne (fun hu => k419 a1 p3 hu p7)
    let p9 := fun hu => k191 hu p8
    let p10 := of_not_ne (fun hu => k23 p9 p3 hu)
    let p11 := fun hu => k268 a2 hu
    let p12 := of_not_ne (fun hu => k464 a1 a0 hu p9 p11 a3)
    k196 p10 p12
  have k505 : c 49 ≠ 2 → c 43 = 2 → c 17 ≠ 0 → c 11 ≠ 0 → c 46 ≠ 2 → c 12 ≠ 1 → c 42 ≠ 1 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k325 hu a1
    let p1 := of_not_ne (fun hu => k75 hu a6 p0)
    let p2 := fun hu => k320 hu p1
    let p3 := of_not_ne (fun hu => k493 a1 hu a5 a3 a4 a0 a6 a7)
    let p4 := fun hu => k186 hu p3
    let p5 := of_not_ne (fun hu => k21 a3 p4 hu)
    let p6 := fun hu => k190 p5 hu
    let p7 := of_not_ne (fun hu => k71 p2 hu p6)
    let p8 := fun hu => k163 hu p7
    let p9 := fun hu => k167 hu a1
    let p10 := of_not_ne (fun hu => k17 hu p8 p9)
    let p11 := fun hu => k236 hu p3
    let p12 := of_not_ne (fun hu => k35 a2 p11 hu)
    let p13 := fun hu => k196 hu p12
    let p14 := of_not_ne (fun hu => k23 hu a5 p13)
    let p15 := fun hu => k191 p14 hu
    let p16 := fun hu => k419 hu a5 p15 a0
    let p17 := of_not_ne (fun hu => k84 hu p16 a4)
    k168 p10 p17
  have k506 : c 18 = 0 → c 46 ≠ 2 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k494 hu a2 a3
    let p1 := fun hu => k272 hu a3
    let p2 := of_not_ne (fun hu => k51 p0 hu p1)
    let p3 := fun hu => k257 hu p2
    let p4 := of_not_ne (fun hu => k503 hu a0 a1 a2 a3)
    let p5 := fun hu => k230 hu a0
    let p6 := fun hu => k183 hu a0
    let p7 := fun hu => k198 hu p2
    let p8 := fun hu => k268 a2 hu
    let p9 := fun hu => k108 hu a3
    let p10 := of_not_ne (fun hu => k505 hu p4 p5 p6 a1 p7 p8 p9)
    let p11 := fun hu => k261 hu p10
    let p12 := of_not_ne (fun hu => k42 hu p3 p11)
    let p13 := fun hu => k127 hu p12
    let p14 := fun hu => k132 hu a3
    let p15 := of_not_ne (fun hu => k9 p13 hu p14)
    let p16 := fun hu => k125 p15 hu
    let p17 := fun hu => k94 hu p12
    let p18 := fun hu => k325 hu p4
    let p19 := of_not_ne (fun hu => k75 hu p8 p18)
    let p20 := fun hu => k320 hu p19
    let p21 := fun hu => k109 hu p19
    let p22 := of_not_ne (fun hu => k3 p21 hu p9)
    let p23 := fun hu => k104 p22 hu
    let p24 := of_not_ne (fun hu => k21 p6 p23 hu)
    let p25 := fun hu => k190 p24 hu
    let p26 := of_not_ne (fun hu => k71 p20 hu p25)
    let p27 := fun hu => k163 hu p26
    let p28 := fun hu => k167 hu p4
    let p29 := of_not_ne (fun hu => k17 hu p27 p28)
    let p30 := fun hu => k168 p29 hu
    let p31 := of_not_ne (fun hu => k84 p30 hu a1)
    let p32 := fun hu => k98 hu p31
    let p33 := of_not_ne (fun hu => k2 p17 p32 hu)
    let p34 := fun hu => k93 p33 hu
    let p35 := of_not_ne (fun hu => k38 hu p16 p34)
    let p36 := fun hu => k244 p35 hu
    let p37 := fun hu => k294 hu p31
    let p38 := of_not_ne (fun hu => k64 p36 p37 hu)
    let p39 := fun hu => k175 hu a2
    let p40 := fun hu => k179 hu p4
    let p41 := of_not_ne (fun hu => k19 hu p39 p40)
    let p42 := fun hu => k180 p41 hu
    let p43 := fun hu => k156 hu a0
    let p44 := fun hu => k101 p22 hu
    let p45 := of_not_ne (fun hu => k13 p43 p44 hu)
    let p46 := fun hu => k155 p45 hu
    let p47 := fun hu => k499 hu p16 p46 p36
    let p48 := of_not_ne (fun hu => k86 p42 p47 hu)
    k298 p38 p48
  have k507 : c 49 = 2 → c 33 ≠ 0 → c 15 ≠ 1 → c 18 = 2 → c 10 ≠ 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k272 hu a5
    let p1 := fun hu => k266 hu a5
    let p2 := fun hu => k132 hu a5
    let p3 := fun hu => k108 hu a5
    let p4 := fun hu => k376 hu p0 p1 p2 p3 a4 a0 a3
    let p5 := fun hu => k202 hu a0
    let p6 := fun hu => k374 hu a2 a1 p5
    let p7 := fun hu => k231 hu a3
    k35 p4 p6 p7
  have k508 : c 4 = 2 → c 40 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k338 hu
    let p1 := fun hu => k139 a0 hu
    let p2 := of_not_ne (fun hu => k68 hu p0 p1)
    let p3 := fun hu => k309 p2 hu
    let p4 := fun hu => k301 hu a1
    let p5 := fun hu => k336 hu
    let p6 := of_not_ne (fun hu => k66 p4 p5 hu)
    let p7 := fun hu => k304 p6 hu
    let p8 := of_not_ne (fun hu => k83 p3 hu p7)
    let p9 := fun hu => k278 hu p8
    let p10 := fun hu => k135 a0 hu
    let p11 := of_not_ne (fun hu => k56 hu p9 p10)
    let p12 := fun hu => k273 hu p11
    let p13 := fun hu => k333 hu
    let p14 := fun hu => k311 hu a1
    let p15 := fun hu => k315 hu p8
    let p16 := of_not_ne (fun hu => k69 p14 p15 hu)
    let p17 := fun hu => k277 hu p16
    k55 p12 p13 p17
  have k509 : c 46 = 1 → c 18 = 2 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k504 hu a0 a2 a3
    let p2 := fun hu => k272 hu a3
    let p3 := fun hu => k327 a0 hu
    let p4 := fun hu => k158 hu a1
    let p5 := of_not_ne (fun hu => k381 a3 hu p1 p4)
    let p6 := fun hu => k104 p5 hu
    let p7 := fun hu => k184 hu a1
    let p8 := of_not_ne (fun hu => k21 hu p6 p7)
    let p9 := fun hu => k185 p8 hu
    let p10 := fun hu => k225 hu a0
    let p11 := fun hu => k175 hu a2
    let p12 := fun hu => k507 hu p9 p10 a1 p11 a3
    let p13 := of_not_ne (fun hu => k89 hu p3 p12)
    let p14 := fun hu => k259 hu p13
    let p15 := fun hu => k54 hu a3
    let p16 := of_not_ne (fun hu => k426 p1 p2 p14 a0 p15 hu p4)
    let p17 := fun hu => k132 hu a3
    let p18 := of_not_ne (fun hu => k9 p1 hu p17)
    let p19 := fun hu => k122 p18 hu
    let p20 := of_not_ne (fun hu => k13 hu p19 p4)
    let p21 := fun hu => k153 p20 hu
    let p22 := of_not_ne (fun hu => k487 p16 p21 hu p11)
    let p23 := fun hu => k263 p22 hu
    let p24 := of_not_ne (fun hu => k82 hu p0 p23)
    let p25 := fun hu => k140 hu p24
    let p26 := fun hu => k330 hu
    let p27 := fun hu => k241 a1 hu
    let p28 := of_not_ne (fun hu => k57 p26 hu p27)
    let p29 := fun hu => k136 hu p28
    let p30 := of_not_ne (fun hu => k11 p25 p29 hu)
    let p31 := fun hu => k335 hu
    let p32 := fun hu => k340 hu
    let p33 := fun hu => k243 a1 hu
    let p34 := of_not_ne (fun hu => k85 hu p32 p33)
    let p35 := fun hu => k210 hu p34
    let p36 := fun hu => k329 hu
    let p37 := fun hu => k239 a1 hu
    let p38 := of_not_ne (fun hu => k44 p36 hu p37)
    let p39 := fun hu => k203 hu p38
    let p40 := of_not_ne (fun hu => k27 p35 p39 hu)
    let p41 := fun hu => k209 p40 hu
    let p42 := of_not_ne (fun hu => k65 hu p31 p41)
    let p43 := fun hu => k299 p42 hu
    let p44 := fun hu => k455 hu
    let p45 := of_not_ne (fun hu => k90 p43 hu p44)
    let p46 := fun hu => k318 hu p45
    let p47 := fun hu => k291 hu p45
    let p48 := fun hu => k207 p40 hu
    let p49 := of_not_ne (fun hu => k59 hu p47 p48)
    let p50 := fun hu => k287 hu p49
    let p51 := fun hu => k334 hu
    let p52 := of_not_ne (fun hu => k58 p50 p51 hu)
    let p53 := fun hu => k290 p52 hu
    let p54 := of_not_ne (fun hu => k70 hu p46 p53)
    k508 p30 p54
  have k510 : c 15 ≠ 1 → c 33 ≠ 0 → c 49 ≠ 2 → c 46 = 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k408 a3 hu a0 a2)
    let p1 := fun hu => k194 p0 hu
    let p2 := fun hu => k25 p0 hu
    let p3 := fun hu => k374 hu a0 a1 p2
    k35 p1 p3 a4
  have k511 : c 11 = 0 → c 49 ≠ 2 → c 46 = 0 → c 23 ≠ 2 → c 17 ≠ 2 → c 7 ≠ 2 → c 24 = 1 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k175 hu a6
    let p1 := fun hu => k185 a0 hu
    let p2 := of_not_ne (fun hu => k510 hu p1 a1 a2 a4)
    let p3 := fun hu => k222 p2 hu
    let p4 := fun hu => k118 hu a2
    let p5 := of_not_ne (fun hu => k367 a0 p3 hu p4)
    let p6 := fun hu => k168 hu a2
    let p7 := fun hu => k268 a6 hu
    let p8 := of_not_ne (fun hu => k429 p5 p6 hu p7)
    let p9 := fun hu => k179 hu p8
    let p10 := of_not_ne (fun hu => k19 hu p0 p9)
    let p11 := fun hu => k180 p10 hu
    let p12 := fun hu => k147 hu a2
    let p13 := fun hu => k146 hu p8
    let p14 := of_not_ne (fun hu => k12 p12 hu p13)
    let p15 := fun hu => k151 p14 hu
    let p16 := fun hu => k103 hu a0
    let p17 := of_not_ne (fun hu => k3 p16 hu a7)
    let p18 := fun hu => k101 p17 hu
    let p19 := of_not_ne (fun hu => k13 hu p18 a5)
    let p20 := fun hu => k153 p19 hu
    let p21 := fun hu => k487 hu p20 a3 p0
    k86 p11 p15 p21
  have k512 : c 49 ≠ 2 → c 46 ≠ 2 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k506 hu a1 a2 a3
    let p1 := fun hu => k461 hu
    let p2 := of_not_ne (fun hu => k37 p0 p1 hu)
    let p3 := fun hu => k509 hu p2 a2 a3
    let p4 := of_not_ne (fun hu => k84 hu p3 a1)
    let p5 := fun hu => k330 hu
    let p6 := fun hu => k241 p2 hu
    let p7 := of_not_ne (fun hu => k57 p5 hu p6)
    let p8 := fun hu => k136 hu p7
    let p9 := fun hu => k335 hu
    let p10 := fun hu => k340 hu
    let p11 := fun hu => k243 p2 hu
    let p12 := of_not_ne (fun hu => k85 hu p10 p11)
    let p13 := fun hu => k210 hu p12
    let p14 := fun hu => k329 hu
    let p15 := fun hu => k239 p2 hu
    let p16 := of_not_ne (fun hu => k44 p14 hu p15)
    let p17 := fun hu => k203 hu p16
    let p18 := of_not_ne (fun hu => k27 p13 p17 hu)
    let p19 := fun hu => k209 p18 hu
    let p20 := of_not_ne (fun hu => k65 hu p9 p19)
    let p21 := fun hu => k299 p20 hu
    let p22 := fun hu => k455 hu
    let p23 := of_not_ne (fun hu => k90 p21 hu p22)
    let p24 := fun hu => k318 hu p23
    let p25 := fun hu => k291 hu p23
    let p26 := fun hu => k207 p18 hu
    let p27 := of_not_ne (fun hu => k59 hu p25 p26)
    let p28 := fun hu => k287 hu p27
    let p29 := fun hu => k334 hu
    let p30 := of_not_ne (fun hu => k58 p28 p29 hu)
    let p31 := fun hu => k290 p30 hu
    let p32 := of_not_ne (fun hu => k70 hu p24 p31)
    let p33 := fun hu => k508 hu p32
    let p34 := of_not_ne (fun hu => k11 hu p8 p33)
    let p35 := fun hu => k140 p34 hu
    let p36 := fun hu => k339 hu
    let p37 := of_not_ne (fun hu => k82 p35 p36 hu)
    let p38 := fun hu => k263 hu p37
    let p39 := fun hu => k231 hu p2
    let p40 := fun hu => k158 hu p2
    let p41 := fun hu => k108 hu a3
    let p42 := fun hu => k511 hu a0 p4 p38 p39 p40 a2 p41
    let p43 := fun hu => k184 hu p2
    let p44 := of_not_ne (fun hu => k21 p42 hu p43)
    let p45 := fun hu => k104 hu p44
    let p46 := of_not_ne (fun hu => k3 hu p45 p41)
    let p47 := fun hu => k147 hu p4
    let p48 := fun hu => k186 p44 hu
    let p49 := fun hu => k494 hu a2 a3
    let p50 := fun hu => k272 hu a3
    let p51 := of_not_ne (fun hu => k51 p49 hu p50)
    let p52 := fun hu => k198 hu p51
    let p53 := fun hu => k268 a2 hu
    let p54 := fun hu => k493 hu p48 p52 p42 a1 a0 p53 p41
    let p55 := fun hu => k175 hu a2
    let p56 := fun hu => k496 hu p47 p54 p55
    let p57 := fun hu => k257 hu p51
    let p58 := of_not_ne (fun hu => k497 p40 p56 p4 hu p57 a3)
    k100 p46 p58
  have k513 : c 46 ≠ 2 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k330 hu
    let p1 := fun hu => k506 hu a0 a1 a2
    let p2 := fun hu => k461 hu
    let p3 := of_not_ne (fun hu => k37 p1 p2 hu)
    let p4 := fun hu => k241 p3 hu
    let p5 := of_not_ne (fun hu => k57 p0 hu p4)
    let p6 := fun hu => k136 hu p5
    let p7 := fun hu => k335 hu
    let p8 := fun hu => k340 hu
    let p9 := fun hu => k243 p3 hu
    let p10 := of_not_ne (fun hu => k85 hu p8 p9)
    let p11 := fun hu => k210 hu p10
    let p12 := fun hu => k329 hu
    let p13 := fun hu => k239 p3 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k203 hu p14
    let p16 := of_not_ne (fun hu => k27 p11 p15 hu)
    let p17 := fun hu => k209 p16 hu
    let p18 := of_not_ne (fun hu => k65 hu p7 p17)
    let p19 := fun hu => k299 p18 hu
    let p20 := fun hu => k455 hu
    let p21 := of_not_ne (fun hu => k90 p19 hu p20)
    let p22 := fun hu => k318 hu p21
    let p23 := fun hu => k291 hu p21
    let p24 := fun hu => k207 p16 hu
    let p25 := of_not_ne (fun hu => k59 hu p23 p24)
    let p26 := fun hu => k287 hu p25
    let p27 := fun hu => k334 hu
    let p28 := of_not_ne (fun hu => k58 p26 p27 hu)
    let p29 := fun hu => k290 p28 hu
    let p30 := of_not_ne (fun hu => k70 hu p22 p29)
    let p31 := fun hu => k508 hu p30
    let p32 := of_not_ne (fun hu => k11 hu p6 p31)
    let p33 := fun hu => k339 hu
    let p34 := fun hu => k175 hu a1
    let p35 := fun hu => k494 hu a1 a2
    let p36 := fun hu => k272 hu a2
    let p37 := of_not_ne (fun hu => k51 p35 hu p36)
    let p38 := fun hu => k257 hu p37
    let p39 := of_not_ne (fun hu => k512 hu a0 a1 a2)
    let p40 := fun hu => k261 hu p39
    let p41 := of_not_ne (fun hu => k42 hu p38 p40)
    let p42 := fun hu => k127 hu p41
    let p43 := fun hu => k158 hu p3
    let p44 := of_not_ne (fun hu => k381 a2 hu p42 p43)
    let p45 := fun hu => k104 p44 hu
    let p46 := fun hu => k184 hu p3
    let p47 := of_not_ne (fun hu => k21 hu p45 p46)
    let p48 := fun hu => k50 a1 hu
    let p49 := fun hu => k132 hu a2
    let p50 := fun hu => k108 hu a2
    let p51 := fun hu => k376 hu p36 p48 p49 p50 p34 p39 p3
    let p52 := fun hu => k231 hu p3
    let p53 := of_not_ne (fun hu => k35 p51 hu p52)
    let p54 := fun hu => k236 p53 hu
    let p55 := fun hu => k509 hu p3 a1 a2
    let p56 := of_not_ne (fun hu => k84 hu p55 a0)
    let p57 := fun hu => k118 hu p56
    let p58 := of_not_ne (fun hu => k367 p47 p54 hu p57)
    let p59 := fun hu => k168 hu p56
    let p60 := fun hu => k268 a1 hu
    let p61 := of_not_ne (fun hu => k429 p58 p59 hu p60)
    let p62 := fun hu => k179 hu p61
    let p63 := of_not_ne (fun hu => k19 hu p34 p62)
    let p64 := fun hu => k180 p63 hu
    let p65 := fun hu => k147 hu p56
    let p66 := fun hu => k146 hu p61
    let p67 := of_not_ne (fun hu => k12 p65 hu p66)
    let p68 := fun hu => k151 p67 hu
    let p69 := of_not_ne (fun hu => k86 p64 p68 hu)
    let p70 := fun hu => k101 p44 hu
    let p71 := of_not_ne (fun hu => k13 hu p70 p43)
    let p72 := fun hu => k153 p71 hu
    let p73 := of_not_ne (fun hu => k487 p69 p72 hu p34)
    let p74 := fun hu => k263 p73 hu
    let p75 := of_not_ne (fun hu => k82 hu p33 p74)
    k140 p32 p75
  have k514 : c 11 = 0 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k268 a1 hu
    let p1 := fun hu => k183 a0 hu
    let p2 := fun hu => k461 hu
    let p3 := of_not_ne (fun hu => k37 p1 p2 hu)
    let p4 := fun hu => k158 hu p3
    let p5 := of_not_ne (fun hu => k513 hu a1 a2)
    let p6 := fun hu => k295 hu p5
    let p7 := fun hu => k103 hu a0
    let p8 := fun hu => k108 hu a2
    let p9 := of_not_ne (fun hu => k3 p7 hu p8)
    let p10 := fun hu => k101 p9 hu
    let p11 := of_not_ne (fun hu => k13 hu p10 p4)
    let p12 := fun hu => k121 hu p11
    let p13 := fun hu => k132 hu a2
    let p14 := of_not_ne (fun hu => k9 p12 hu p13)
    let p15 := fun hu => k486 hu p4 p6 p14
    let p16 := fun hu => k153 p11 hu
    let p17 := fun hu => k330 hu
    let p18 := fun hu => k241 p3 hu
    let p19 := of_not_ne (fun hu => k57 p17 hu p18)
    let p20 := fun hu => k136 hu p19
    let p21 := fun hu => k335 hu
    let p22 := fun hu => k340 hu
    let p23 := fun hu => k243 p3 hu
    let p24 := of_not_ne (fun hu => k85 hu p22 p23)
    let p25 := fun hu => k210 hu p24
    let p26 := fun hu => k329 hu
    let p27 := fun hu => k239 p3 hu
    let p28 := of_not_ne (fun hu => k44 p26 hu p27)
    let p29 := fun hu => k203 hu p28
    let p30 := of_not_ne (fun hu => k27 p25 p29 hu)
    let p31 := fun hu => k209 p30 hu
    let p32 := of_not_ne (fun hu => k65 hu p21 p31)
    let p33 := fun hu => k299 p32 hu
    let p34 := fun hu => k455 hu
    let p35 := of_not_ne (fun hu => k90 p33 hu p34)
    let p36 := fun hu => k318 hu p35
    let p37 := fun hu => k291 hu p35
    let p38 := fun hu => k207 p30 hu
    let p39 := of_not_ne (fun hu => k59 hu p37 p38)
    let p40 := fun hu => k287 hu p39
    let p41 := fun hu => k334 hu
    let p42 := of_not_ne (fun hu => k58 p40 p41 hu)
    let p43 := fun hu => k290 p42 hu
    let p44 := of_not_ne (fun hu => k70 hu p36 p43)
    let p45 := fun hu => k508 hu p44
    let p46 := of_not_ne (fun hu => k11 hu p20 p45)
    let p47 := fun hu => k140 p46 hu
    let p48 := fun hu => k339 hu
    let p49 := of_not_ne (fun hu => k82 p47 p48 hu)
    let p50 := fun hu => k263 hu p49
    let p51 := fun hu => k175 hu a1
    let p52 := fun hu => k487 hu p16 p50 p51
    let p53 := of_not_ne (fun hu => k86 hu p15 p52)
    let p54 := fun hu => k150 hu p53
    let p55 := fun hu => k149 hu p5
    let p56 := of_not_ne (fun hu => k12 p54 hu p55)
    let p57 := fun hu => k145 p56 hu
    let p58 := fun hu => k170 hu p5
    let p59 := fun hu => k188 a0 hu
    let p60 := fun hu => k404 hu p57 p58 p59
    let p61 := of_not_ne (fun hu => k75 hu p0 p60)
    let p62 := fun hu => k180 hu p53
    let p63 := of_not_ne (fun hu => k19 p62 p51 hu)
    let p64 := fun hu => k179 p63 hu
    let p65 := of_not_ne (fun hu => k79 hu p57 p64)
    k323 p61 p65
  have k515 : c 7 = 0 → c 11 ≠ 0 → c 1 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k100 hu a0
    let p1 := of_not_ne (fun hu => k3 p0 hu a2)
    let p2 := fun hu => k104 p1 hu
    let p3 := fun hu => k156 a0 hu
    let p4 := fun hu => k461 hu
    let p5 := of_not_ne (fun hu => k37 p3 p4 hu)
    let p6 := fun hu => k184 hu p5
    k21 a1 p2 p6
  have k516 : c 7 ≠ 2 → c 48 ≠ 2 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k514 hu a2 a3
    let p1 := fun hu => k108 hu a3
    let p2 := fun hu => k515 hu p0 p1
    let p3 := of_not_ne (fun hu => k13 p2 hu a0)
    let p4 := fun hu => k101 hu p3
    let p5 := of_not_ne (fun hu => k381 a3 p4 hu a0)
    let p6 := fun hu => k418 hu p5 a1 a0
    let p7 := of_not_ne (fun hu => k513 hu a2 a3)
    let p8 := fun hu => k295 hu p7
    let p9 := of_not_ne (fun hu => k64 hu p6 p8)
    let p10 := fun hu => k296 p9 hu
    let p11 := of_not_ne (fun hu => k86 p10 hu a1)
    let p12 := fun hu => k151 hu p11
    let p13 := fun hu => k149 hu p7
    let p14 := of_not_ne (fun hu => k12 hu p12 p13)
    let p15 := fun hu => k144 p14 hu
    let p16 := of_not_ne (fun hu => k3 hu p4 p1)
    let p17 := fun hu => k109 p16 hu
    let p18 := fun hu => k268 a2 hu
    let p19 := of_not_ne (fun hu => k75 p17 p18 hu)
    let p20 := fun hu => k325 p19 hu
    let p21 := of_not_ne (fun hu => k79 p15 hu p20)
    let p22 := fun hu => k166 hu p21
    let p23 := fun hu => k170 hu p7
    let p24 := of_not_ne (fun hu => k17 hu p22 p23)
    let p25 := fun hu => k162 p24 hu
    let p26 := fun hu => k494 hu a2 a3
    let p27 := fun hu => k272 hu a3
    let p28 := of_not_ne (fun hu => k51 p26 hu p27)
    let p29 := fun hu => k198 hu p28
    let p30 := of_not_ne (fun hu => k471 a0 p7 a1 p5 hu p18 a3)
    let p31 := fun hu => k196 hu p30
    let p32 := of_not_ne (fun hu => k23 hu p29 p31)
    let p33 := fun hu => k191 p32 hu
    let p34 := fun hu => k226 hu p7
    let p35 := of_not_ne (fun hu => k31 p33 hu p34)
    let p36 := fun hu => k222 p35 hu
    let p37 := fun hu => k237 p30 hu
    let p38 := of_not_ne (fun hu => k61 hu p36 p37)
    let p39 := fun hu => k112 hu p38
    let p40 := fun hu => k120 hu p7
    let p41 := of_not_ne (fun hu => k7 p39 hu p40)
    let p42 := fun hu => k116 p41 hu
    let p43 := fun hu => k322 hu p19
    k71 p25 p42 p43
  have k517 : c 42 = 2 → c 43 ≠ 0 → c 18 = 0 → c 15 ≠ 2 → c 9 ≠ 2 → c 2 ≠ 2 → c 12 ≠ 1 → c 42 ≠ 1 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k325 a0 hu
    let p1 := of_not_ne (fun hu => k79 a1 hu p0)
    let p2 := fun hu => k166 hu p1
    let p3 := of_not_ne (fun hu => k17 hu p2 a4)
    let p4 := fun hu => k162 p3 hu
    let p5 := fun hu => k322 hu a0
    let p6 := of_not_ne (fun hu => k71 p4 hu p5)
    let p7 := fun hu => k116 hu p6
    let p8 := of_not_ne (fun hu => k7 hu p7 a5)
    let p9 := of_not_ne (fun hu => k475 p0 a1 a2 a4 a5 hu a7 a8)
    let p10 := fun hu => k196 hu p9
    let p11 := of_not_ne (fun hu => k23 hu a6 p10)
    let p12 := fun hu => k191 p11 hu
    let p13 := of_not_ne (fun hu => k31 p12 hu a3)
    let p14 := fun hu => k222 p13 hu
    let p15 := fun hu => k237 p9 hu
    let p16 := of_not_ne (fun hu => k61 hu p14 p15)
    k112 p8 p16
  have k518 : c 48 ≠ 2 → c 24 = 1 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k268 a1 hu
    let p1 := of_not_ne (fun hu => k516 hu a0 a1 a2)
    let p2 := fun hu => k155 p1 hu
    let p3 := fun hu => k339 hu
    let p4 := fun hu => k461 hu
    let p5 := fun hu => k158 p1 hu
    let p6 := of_not_ne (fun hu => k37 hu p4 p5)
    let p7 := fun hu => k242 p6 hu
    let p8 := fun hu => k340 hu
    let p9 := of_not_ne (fun hu => k85 p7 p8 hu)
    let p10 := fun hu => k211 hu p9
    let p11 := fun hu => k467 hu p10
    let p12 := of_not_ne (fun hu => k473 hu p11)
    let p13 := fun hu => k141 p12 hu
    let p14 := of_not_ne (fun hu => k82 hu p3 p13)
    let p15 := fun hu => k262 hu p14
    let p16 := fun hu => k175 hu a1
    let p17 := fun hu => k501 hu p2 p15 p16
    let p18 := of_not_ne (fun hu => k86 p17 hu a0)
    let p19 := fun hu => k151 hu p18
    let p20 := of_not_ne (fun hu => k513 hu a1 a2)
    let p21 := fun hu => k149 hu p20
    let p22 := of_not_ne (fun hu => k12 hu p19 p21)
    let p23 := fun hu => k144 p22 hu
    let p24 := fun hu => k226 hu p20
    let p25 := fun hu => k170 hu p20
    let p26 := fun hu => k120 hu p20
    let p27 := fun hu => k494 hu a1 a2
    let p28 := fun hu => k272 hu a2
    let p29 := of_not_ne (fun hu => k51 p27 hu p28)
    let p30 := fun hu => k198 hu p29
    let p31 := fun hu => k108 hu a2
    let p32 := fun hu => k517 hu p23 p6 p24 p25 p26 p30 p0 p31
    let p33 := of_not_ne (fun hu => k75 hu p0 p32)
    let p34 := fun hu => k514 hu a1 a2
    let p35 := of_not_ne (fun hu => k479 p33 p26 hu p34 p31)
    let p36 := fun hu => k222 hu p35
    let p37 := of_not_ne (fun hu => k31 hu p36 p24)
    let p38 := fun hu => k191 hu p37
    let p39 := fun hu => k230 hu p6
    let p40 := fun hu => k236 hu p35
    let p41 := of_not_ne (fun hu => k35 p39 p40 hu)
    let p42 := fun hu => k196 hu p41
    k23 p38 p30 p42
  have k519 : c 33 = 1 → c 11 ≠ 0 → c 15 ≠ 2 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k186 hu a0
    let p2 := of_not_ne (fun hu => k21 a1 p1 hu)
    let p3 := fun hu => k184 p2 hu
    let p4 := of_not_ne (fun hu => k37 hu p0 p3)
    let p5 := fun hu => k230 hu p4
    let p6 := fun hu => k236 hu a0
    let p7 := fun hu => k222 hu a0
    let p8 := of_not_ne (fun hu => k31 hu p7 a2)
    let p9 := fun hu => k191 hu p8
    let p10 := of_not_ne (fun hu => k23 p9 a3 hu)
    let p11 := fun hu => k196 p10 hu
    k35 p5 p6 p11
  have k520 : c 24 = 1 → c 26 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k514 hu a0 a1
    let p1 := fun hu => k108 hu a1
    let p2 := fun hu => k515 hu p0 p1
    let p3 := of_not_ne (fun hu => k513 hu a0 a1)
    let p4 := fun hu => k120 hu p3
    let p5 := fun hu => k226 hu p3
    let p6 := fun hu => k494 hu a0 a1
    let p7 := fun hu => k272 hu a1
    let p8 := of_not_ne (fun hu => k51 p6 hu p7)
    let p9 := fun hu => k198 hu p8
    let p10 := fun hu => k519 hu p0 p5 p9
    let p11 := fun hu => k479 hu p4 p10 p0 p1
    let p12 := fun hu => k268 a0 hu
    let p13 := of_not_ne (fun hu => k75 p11 p12 hu)
    let p14 := fun hu => k175 hu a0
    let p15 := of_not_ne (fun hu => k518 hu a0 a1)
    let p16 := fun hu => k182 hu p15
    let p17 := of_not_ne (fun hu => k19 hu p14 p16)
    let p18 := fun hu => k177 p17 hu
    let p19 := fun hu => k170 hu p3
    let p20 := fun hu => k517 p13 p18 hu p5 p19 p4 p9 p12 p1
    let p21 := fun hu => k461 hu
    let p22 := of_not_ne (fun hu => k37 p20 p21 hu)
    let p23 := fun hu => k158 hu p22
    let p24 := of_not_ne (fun hu => k13 p2 hu p23)
    let p25 := fun hu => k101 hu p24
    let p26 := of_not_ne (fun hu => k381 a1 p25 hu p23)
    let p27 := fun hu => k325 p13 hu
    let p28 := of_not_ne (fun hu => k79 p18 hu p27)
    let p29 := fun hu => k166 hu p28
    let p30 := of_not_ne (fun hu => k17 hu p29 p19)
    let p31 := fun hu => k162 p30 hu
    let p32 := fun hu => k54 hu a1
    k423 p26 p31 p29 p27 p32 p22
  have k521 : c 48 = 2 → c 14 ≠ 1 → c 23 ≠ 2 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k220 hu a0
    let p1 := of_not_ne (fun hu => k28 hu a1 p0)
    let p2 := fun hu => k215 p1 hu
    let p3 := fun hu => k182 hu a0
    let p4 := of_not_ne (fun hu => k19 a3 hu p3)
    let p5 := fun hu => k172 p4 hu
    k45 p2 p5 a2
  have k522 : c 11 ≠ 0 → c 18 = 2 → c 46 = 2 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k520 hu a3
    let p1 := fun hu => k108 hu a3
    let p2 := fun hu => k515 hu a0 p1
    let p3 := fun hu => k158 hu a1
    let p4 := of_not_ne (fun hu => k13 p2 hu p3)
    let p5 := fun hu => k154 p4 hu
    let p6 := fun hu => k330 hu
    let p7 := fun hu => k241 a1 hu
    let p8 := of_not_ne (fun hu => k57 p6 hu p7)
    let p9 := fun hu => k136 hu p8
    let p10 := fun hu => k335 hu
    let p11 := fun hu => k340 hu
    let p12 := fun hu => k243 a1 hu
    let p13 := of_not_ne (fun hu => k85 hu p11 p12)
    let p14 := fun hu => k210 hu p13
    let p15 := fun hu => k329 hu
    let p16 := fun hu => k239 a1 hu
    let p17 := of_not_ne (fun hu => k44 p15 hu p16)
    let p18 := fun hu => k203 hu p17
    let p19 := of_not_ne (fun hu => k27 p14 p18 hu)
    let p20 := fun hu => k209 p19 hu
    let p21 := of_not_ne (fun hu => k65 hu p10 p20)
    let p22 := fun hu => k299 p21 hu
    let p23 := fun hu => k455 hu
    let p24 := of_not_ne (fun hu => k90 p22 hu p23)
    let p25 := fun hu => k318 hu p24
    let p26 := fun hu => k291 hu p24
    let p27 := fun hu => k207 p19 hu
    let p28 := of_not_ne (fun hu => k59 hu p26 p27)
    let p29 := fun hu => k287 hu p28
    let p30 := fun hu => k334 hu
    let p31 := of_not_ne (fun hu => k58 p29 p30 hu)
    let p32 := fun hu => k290 p31 hu
    let p33 := of_not_ne (fun hu => k70 hu p25 p32)
    let p34 := fun hu => k508 hu p33
    let p35 := of_not_ne (fun hu => k11 hu p9 p34)
    let p36 := fun hu => k140 p35 hu
    let p37 := fun hu => k339 hu
    let p38 := of_not_ne (fun hu => k82 p36 p37 hu)
    let p39 := fun hu => k263 hu p38
    let p40 := fun hu => k266 hu a3
    let p41 := of_not_ne (fun hu => k48 hu p0 p40)
    let p42 := fun hu => k174 hu p41
    let p43 := fun hu => k521 hu p5 p39 p42
    let p44 := of_not_ne (fun hu => k415 a2 hu p0 p43 p42 a1)
    let p45 := fun hu => k101 hu p4
    let p46 := of_not_ne (fun hu => k381 a3 p45 hu p3)
    k418 p44 p46 p43 p3
  have k523 : c 18 = 2 → c 46 = 2 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k520 hu a2
    let p1 := fun hu => k266 hu a2
    let p2 := of_not_ne (fun hu => k48 hu p0 p1)
    let p3 := fun hu => k174 hu p2
    let p4 := fun hu => k267 p2 hu
    let p5 := of_not_ne (fun hu => k522 hu a0 a1 a2)
    let p6 := fun hu => k103 hu p5
    let p7 := fun hu => k108 hu a2
    let p8 := of_not_ne (fun hu => k3 p6 hu p7)
    let p9 := fun hu => k110 p8 hu
    let p10 := of_not_ne (fun hu => k75 p4 p9 hu)
    let p11 := fun hu => k170 hu a1
    let p12 := fun hu => k188 p5 hu
    let p13 := of_not_ne (fun hu => k404 p10 hu p11 p12)
    let p14 := fun hu => k178 hu p13
    let p15 := of_not_ne (fun hu => k19 p3 p14 hu)
    let p16 := fun hu => k145 hu p13
    let p17 := fun hu => k295 hu a1
    let p18 := fun hu => k149 hu a1
    let p19 := of_not_ne (fun hu => k397 p16 p17 p18 p12 p0 hu p3 a0)
    let p20 := fun hu => k101 p8 hu
    let p21 := fun hu => k158 hu a0
    let p22 := of_not_ne (fun hu => k13 hu p20 p21)
    let p23 := fun hu => k153 p22 hu
    let p24 := of_not_ne (fun hu => k487 p19 p23 hu p14)
    k173 p15 p24
  have k524 : c 20 = 1 → c 12 ≠ 1 → c 17 ≠ 0 → c 25 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k254 a0 hu
    let p1 := of_not_ne (fun hu => k51 hu p0 a3)
    let p2 := fun hu => k197 hu p1
    let p3 := fun hu => k233 hu a0
    let p4 := of_not_ne (fun hu => k35 a2 p3 hu)
    let p5 := fun hu => k196 hu p4
    k23 p2 a1 p5
  have k525 : c 43 ≠ 0 → c 20 = 2 → c 46 = 2 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k520 hu a3
    let p1 := fun hu => k252 a1 hu
    let p2 := of_not_ne (fun hu => k48 hu p0 p1)
    let p3 := fun hu => k339 hu
    let p4 := fun hu => k461 hu
    let p5 := fun hu => k523 hu a2 a3
    let p6 := of_not_ne (fun hu => k37 hu p4 p5)
    let p7 := fun hu => k242 p6 hu
    let p8 := fun hu => k340 hu
    let p9 := of_not_ne (fun hu => k85 p7 p8 hu)
    let p10 := fun hu => k211 hu p9
    let p11 := fun hu => k467 hu p10
    let p12 := of_not_ne (fun hu => k473 hu p11)
    let p13 := fun hu => k141 p12 hu
    let p14 := of_not_ne (fun hu => k82 hu p3 p13)
    let p15 := fun hu => k262 hu p14
    let p16 := fun hu => k249 a1 hu
    let p17 := of_not_ne (fun hu => k45 p15 hu p16)
    let p18 := fun hu => k172 hu p17
    let p19 := of_not_ne (fun hu => k373 p2 a0 hu p18)
    let p20 := fun hu => k226 hu a2
    let p21 := fun hu => k170 hu a2
    let p22 := fun hu => k120 hu a2
    let p23 := fun hu => k230 hu p6
    let p24 := fun hu => k234 hu a1
    let p25 := of_not_ne (fun hu => k35 p23 hu p24)
    let p26 := fun hu => k195 hu p25
    let p27 := fun hu => k108 hu a3
    let p28 := of_not_ne (fun hu => k517 p19 a0 p6 p20 p21 p22 p26 hu p27)
    k78 p28 p19
  have k526 : c 20 = 2 → c 46 = 2 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k525 hu a0 a1 a2)
    let p1 := fun hu => k144 hu p0
    let p2 := fun hu => k149 hu a1
    let p3 := of_not_ne (fun hu => k12 p1 hu p2)
    let p4 := fun hu => k151 p3 hu
    let p5 := fun hu => k80 p0 hu
    let p6 := fun hu => k339 hu
    let p7 := fun hu => k461 hu
    let p8 := fun hu => k523 hu a1 a2
    let p9 := of_not_ne (fun hu => k37 hu p7 p8)
    let p10 := fun hu => k242 p9 hu
    let p11 := fun hu => k340 hu
    let p12 := of_not_ne (fun hu => k85 p10 p11 hu)
    let p13 := fun hu => k211 hu p12
    let p14 := fun hu => k467 hu p13
    let p15 := of_not_ne (fun hu => k473 hu p14)
    let p16 := fun hu => k141 p15 hu
    let p17 := of_not_ne (fun hu => k82 hu p6 p16)
    let p18 := fun hu => k262 hu p17
    let p19 := fun hu => k249 a0 hu
    let p20 := of_not_ne (fun hu => k45 p18 hu p19)
    let p21 := fun hu => k172 hu p20
    let p22 := fun hu => k496 hu p1 p5 p21
    let p23 := of_not_ne (fun hu => k86 hu p4 p22)
    let p24 := fun hu => k296 hu p23
    let p25 := fun hu => k295 hu a1
    let p26 := of_not_ne (fun hu => k64 p24 hu p25)
    let p27 := fun hu => k245 hu p26
    let p28 := fun hu => k218 hu p23
    let p29 := of_not_ne (fun hu => k501 p23 hu p18 p21)
    let p30 := fun hu => k155 hu p29
    let p31 := fun hu => k398 hu p27 p28 p30
    let p32 := fun hu => k132 hu a2
    let p33 := of_not_ne (fun hu => k9 p31 hu p32)
    let p34 := fun hu => k156 hu p9
    let p35 := of_not_ne (fun hu => k13 p34 hu p30)
    k122 p33 p35
  have k527 : c 46 = 2 → c 26 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k520 hu a1
    let p1 := fun hu => k266 hu a1
    let p2 := of_not_ne (fun hu => k48 hu p0 p1)
    let p3 := fun hu => k250 hu p2
    let p4 := fun hu => k526 hu a0 a1
    let p5 := of_not_ne (fun hu => k40 p3 hu p4)
    let p6 := fun hu => k461 hu
    let p7 := fun hu => k523 hu a0 a1
    let p8 := of_not_ne (fun hu => k37 hu p6 p7)
    let p9 := fun hu => k230 hu p8
    let p10 := fun hu => k272 hu a1
    let p11 := of_not_ne (fun hu => k524 p5 hu p9 p10)
    let p12 := fun hu => k192 p11 hu
    let p13 := fun hu => k226 hu a0
    let p14 := of_not_ne (fun hu => k31 hu p12 p13)
    let p15 := fun hu => k221 p14 hu
    let p16 := fun hu => k233 hu p5
    let p17 := of_not_ne (fun hu => k35 p9 p16 hu)
    let p18 := fun hu => k237 p17 hu
    let p19 := of_not_ne (fun hu => k61 p15 hu p18)
    let p20 := fun hu => k113 hu p19
    let p21 := fun hu => k120 hu a0
    let p22 := of_not_ne (fun hu => k7 hu p20 p21)
    let p23 := fun hu => k115 p22 hu
    let p24 := fun hu => k183 hu p8
    let p25 := fun hu => k186 hu p19
    let p26 := of_not_ne (fun hu => k21 p24 p25 hu)
    let p27 := fun hu => k190 p26 hu
    let p28 := of_not_ne (fun hu => k71 p23 hu p27)
    let p29 := fun hu => k267 p2 hu
    let p30 := fun hu => k174 hu p2
    let p31 := fun hu => k339 hu
    let p32 := fun hu => k242 p8 hu
    let p33 := fun hu => k340 hu
    let p34 := of_not_ne (fun hu => k85 p32 p33 hu)
    let p35 := fun hu => k211 hu p34
    let p36 := fun hu => k467 hu p35
    let p37 := of_not_ne (fun hu => k473 hu p36)
    let p38 := fun hu => k141 p37 hu
    let p39 := of_not_ne (fun hu => k82 hu p31 p38)
    let p40 := fun hu => k262 hu p39
    let p41 := fun hu => k248 p5 hu
    let p42 := of_not_ne (fun hu => k45 p40 p41 hu)
    let p43 := fun hu => k173 hu p42
    let p44 := of_not_ne (fun hu => k19 p30 hu p43)
    let p45 := fun hu => k178 p44 hu
    let p46 := fun hu => k170 hu a0
    let p47 := fun hu => k404 hu p45 p46 p23
    let p48 := of_not_ne (fun hu => k75 p29 hu p47)
    k321 p28 p48
  have k528 : c 46 = 0 → c 15 ≠ 1 → c 14 ≠ 2 → c 48 ≠ 1 → c 25 = 0 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k256 hu a4
    let p1 := fun hu => k197 hu a4
    let p2 := of_not_ne (fun hu => k408 a0 p1 a1 hu)
    let p3 := fun hu => k261 hu p2
    let p4 := of_not_ne (fun hu => k42 p0 hu p3)
    let p5 := fun hu => k128 hu p4
    let p6 := of_not_ne (fun hu => k9 hu p5 a5)
    let p7 := fun hu => k124 p6 hu
    let p8 := fun hu => k97 hu a0
    let p9 := fun hu => k95 hu p4
    let p10 := of_not_ne (fun hu => k2 p8 p9 hu)
    let p11 := fun hu => k93 p10 hu
    let p12 := of_not_ne (fun hu => k38 p7 hu p11)
    let p13 := fun hu => k213 hu p12
    let p14 := of_not_ne (fun hu => k28 hu p13 a2)
    let p15 := fun hu => k218 p14 hu
    let p16 := fun hu => k293 hu a0
    let p17 := fun hu => k245 p12 hu
    let p18 := of_not_ne (fun hu => k64 p16 p17 hu)
    let p19 := fun hu => k298 p18 hu
    k86 p15 a3 p19
  have k529 : c 2 = 0 → c 41 ≠ 1 → c 33 ≠ 2 → c 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k112 a0 hu
    let p1 := of_not_ne (fun hu => k61 p0 hu a2)
    let p2 := fun hu => k186 hu p1
    let p3 := fun hu => k115 a0 hu
    let p4 := of_not_ne (fun hu => k71 p3 a1 hu)
    let p5 := fun hu => k190 hu p4
    k21 a3 p2 p5
  have k530 : c 19 = 0 → c 0 ≠ 1 → c 21 ≠ 0 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k124 hu a0
    let p1 := of_not_ne (fun hu => k9 p0 hu a3)
    let p2 := fun hu => k128 p1 hu
    let p3 := fun hu => k91 hu a0
    let p4 := of_not_ne (fun hu => k2 p3 a1 hu)
    let p5 := fun hu => k96 p4 hu
    k42 a2 p2 p5
  have k531 : c 43 = 2 → c 9 ≠ 1 → c 2 ≠ 1 → c 33 ≠ 2 → c 11 ≠ 0 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k325 hu a0
    let p1 := of_not_ne (fun hu => k75 a5 hu p0)
    let p2 := fun hu => k321 hu p1
    let p3 := fun hu => k529 hu p2 a3 a4
    let p4 := of_not_ne (fun hu => k7 p3 a2 hu)
    let p5 := fun hu => k167 hu a0
    let p6 := of_not_ne (fun hu => k17 hu a1 p5)
    let p7 := fun hu => k162 p6 hu
    let p8 := of_not_ne (fun hu => k71 p7 p2 hu)
    k117 p4 p8
  have k532 : c 18 = 0 → c 14 ≠ 2 → c 10 = 1 → c 20 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k230 hu a0
    let p1 := fun hu => k272 hu a4
    let p2 := of_not_ne (fun hu => k524 a3 hu p0 p1)
    let p3 := fun hu => k192 p2 hu
    let p4 := fun hu => k181 a2 hu
    let p5 := fun hu => k254 a3 hu
    let p6 := of_not_ne (fun hu => k51 hu p5 p1)
    let p7 := fun hu => k132 hu a4
    let p8 := fun hu => k528 hu p3 a1 p4 p6 p7
    let p9 := fun hu => k527 hu a4
    let p10 := of_not_ne (fun hu => k84 p8 hu p9)
    let p11 := fun hu => k98 hu p10
    let p12 := fun hu => k256 hu p6
    let p13 := fun hu => k530 hu p11 p12 p7
    let p14 := fun hu => k178 a2 hu
    let p15 := fun hu => k169 hu p10
    let p16 := fun hu => k119 hu p10
    let p17 := fun hu => k233 hu a3
    let p18 := of_not_ne (fun hu => k35 p0 p17 hu)
    let p19 := fun hu => k237 p18 hu
    let p20 := fun hu => k183 hu a0
    let p21 := fun hu => k175 a2 hu
    let p22 := fun hu => k266 hu a4
    let p23 := of_not_ne (fun hu => k48 hu p21 p22)
    let p24 := fun hu => k267 p23 hu
    let p25 := fun hu => k531 hu p15 p16 p19 p20 p24
    let p26 := of_not_ne (fun hu => k79 hu p14 p25)
    let p27 := fun hu => k144 hu p26
    let p28 := fun hu => k148 hu p10
    let p29 := of_not_ne (fun hu => k12 p27 p28 hu)
    let p30 := fun hu => k152 p29 hu
    let p31 := of_not_ne (fun hu => k86 hu p4 p30)
    let p32 := fun hu => k218 hu p31
    let p33 := of_not_ne (fun hu => k28 p32 hu a1)
    let p34 := fun hu => k213 p33 hu
    let p35 := fun hu => k296 hu p31
    let p36 := fun hu => k294 hu p10
    let p37 := of_not_ne (fun hu => k64 p35 p36 hu)
    let p38 := fun hu => k246 hu p37
    k38 p13 p34 p38
  have k533 : c 23 = 2 → c 10 = 1 → c 20 = 1 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k335 hu
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k217 hu a0
    let p3 := fun hu => k532 hu p2 a1 a2 a3
    let p4 := fun hu => k461 hu
    let p5 := of_not_ne (fun hu => k37 p3 p4 hu)
    let p6 := fun hu => k243 p5 hu
    let p7 := of_not_ne (fun hu => k85 hu p1 p6)
    let p8 := fun hu => k210 hu p7
    let p9 := fun hu => k329 hu
    let p10 := fun hu => k239 p5 hu
    let p11 := of_not_ne (fun hu => k44 p9 hu p10)
    let p12 := fun hu => k203 hu p11
    let p13 := of_not_ne (fun hu => k27 p8 p12 hu)
    let p14 := fun hu => k209 p13 hu
    let p15 := of_not_ne (fun hu => k65 hu p0 p14)
    let p16 := fun hu => k299 p15 hu
    let p17 := fun hu => k20 hu a1
    let p18 := fun hu => k441 p17 hu
    let p19 := of_not_ne (fun hu => k90 p16 hu p18)
    let p20 := fun hu => k291 hu p19
    let p21 := fun hu => k207 p13 hu
    let p22 := of_not_ne (fun hu => k59 hu p20 p21)
    let p23 := fun hu => k287 hu p22
    let p24 := fun hu => k334 hu
    let p25 := fun hu => k339 hu
    let p26 := fun hu => k263 a0 hu
    let p27 := of_not_ne (fun hu => k82 hu p25 p26)
    let p28 := fun hu => k140 hu p27
    let p29 := fun hu => k330 hu
    let p30 := fun hu => k241 p5 hu
    let p31 := of_not_ne (fun hu => k57 p29 hu p30)
    let p32 := fun hu => k136 hu p31
    let p33 := of_not_ne (fun hu => k11 p28 p32 hu)
    let p34 := fun hu => k508 p33 hu
    let p35 := fun hu => k318 hu p19
    let p36 := of_not_ne (fun hu => k70 p34 p35 hu)
    let p37 := fun hu => k290 hu p36
    k58 p23 p24 p37
  have k534 : c 14 = 1 → c 11 ≠ 2 → c 7 ≠ 2 → c 14 ≠ 0 → c 43 ≠ 1 → c 25 = 0 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k494 a5 hu a6
    let p1 := fun hu => k266 hu a6
    let p2 := of_not_ne (fun hu => k48 hu p0 p1)
    let p3 := fun hu => k267 p2 hu
    let p4 := fun hu => k213 a0 hu
    let p5 := fun hu => k398 hu p4 a3 a2
    let p6 := of_not_ne (fun hu => k381 a6 hu p5 a2)
    let p7 := fun hu => k110 p6 hu
    let p8 := of_not_ne (fun hu => k75 p3 p7 hu)
    let p9 := fun hu => k325 p8 hu
    let p10 := of_not_ne (fun hu => k79 hu a4 p9)
    let p11 := fun hu => k144 hu p10
    let p12 := fun hu => k154 hu a0
    let p13 := of_not_ne (fun hu => k13 hu p12 a2)
    let p14 := fun hu => k527 hu a6
    let p15 := fun hu => k256 hu a5
    let p16 := fun hu => k132 hu a6
    let p17 := of_not_ne (fun hu => k9 p5 hu p16)
    let p18 := fun hu => k128 p17 hu
    let p19 := of_not_ne (fun hu => k42 p15 p18 hu)
    let p20 := fun hu => k261 p19 hu
    let p21 := fun hu => k197 hu a5
    let p22 := of_not_ne (fun hu => k489 p13 p9 hu p14 p5 p20 p15 p21 p7 a6)
    let p23 := fun hu => k152 hu p22
    let p24 := of_not_ne (fun hu => k12 p11 hu p23)
    let p25 := fun hu => k148 p24 hu
    let p26 := of_not_ne (fun hu => k84 hu p25 p14)
    let p27 := of_not_ne (fun hu => k408 p26 p21 hu p20)
    let p28 := fun hu => k108 hu a6
    let p29 := of_not_ne (fun hu => k515 p13 hu p28)
    let p30 := fun hu => k322 hu p8
    let p31 := fun hu => k118 hu p26
    let p32 := of_not_ne (fun hu => k367 p29 hu p30 p31)
    k222 p27 p32
  have k535 : c 3 ≠ 0 → c 43 ≠ 2 → c 14 ≠ 1 → c 17 ≠ 2 → c 7 ≠ 2 → c 23 ≠ 2 → c 25 = 0 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k381 a7 hu a0 a4)
    let p1 := fun hu => k101 p0 hu
    let p2 := of_not_ne (fun hu => k13 hu p1 a4)
    let p3 := fun hu => k494 a6 hu a7
    let p4 := fun hu => k266 hu a7
    let p5 := of_not_ne (fun hu => k48 hu p3 p4)
    let p6 := fun hu => k174 hu p5
    let p7 := fun hu => k521 hu a2 a5 p6
    let p8 := fun hu => k527 hu a7
    let p9 := fun hu => k256 hu a6
    let p10 := fun hu => k132 hu a7
    let p11 := of_not_ne (fun hu => k9 a0 hu p10)
    let p12 := fun hu => k128 p11 hu
    let p13 := of_not_ne (fun hu => k42 p9 p12 hu)
    let p14 := fun hu => k261 p13 hu
    let p15 := fun hu => k197 hu a6
    let p16 := fun hu => k110 p0 hu
    k489 p2 a1 p7 p8 a0 p14 p9 p15 p16 a7
  have k536 : c 7 ≠ 0 → c 46 = 0 → c 48 ≠ 2 → c 17 = 0 → c 11 ≠ 2 → c 7 ≠ 2 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k13 a0 hu a5)
    let p1 := fun hu => k101 hu p0
    let p2 := fun hu => k108 hu a6
    let p3 := of_not_ne (fun hu => k3 hu p1 p2)
    let p4 := fun hu => k109 p3 hu
    let p5 := fun hu => k118 hu a1
    let p6 := fun hu => k361 hu p1 p4 p5 a4
    let p7 := fun hu => k224 hu a1
    let p8 := of_not_ne (fun hu => k362 a3 p6 p7 hu)
    let p9 := fun hu => k326 a1 hu
    let p10 := of_not_ne (fun hu => k497 a5 a2 a1 a0 hu a6)
    let p11 := fun hu => k260 p10 hu
    let p12 := of_not_ne (fun hu => k89 p9 p11 hu)
    k202 p8 p12
  have k537 : c 7 = 0 → c 14 ≠ 1 → c 17 ≠ 2 → c 7 ≠ 2 → c 23 ≠ 2 → c 25 = 0 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k494 a5 hu a6
    let p1 := fun hu => k266 hu a6
    let p2 := of_not_ne (fun hu => k48 hu p0 p1)
    let p3 := fun hu => k267 p2 hu
    let p4 := fun hu => k121 hu a0
    let p5 := of_not_ne (fun hu => k381 a6 hu p4 a3)
    let p6 := fun hu => k110 p5 hu
    let p7 := of_not_ne (fun hu => k535 p4 hu a1 a2 a3 a4 a5 a6)
    let p8 := fun hu => k325 hu p7
    k75 p3 p6 p8
  have k538 : c 10 = 1 → c 20 = 1 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k340 hu
    let p1 := fun hu => k172 a0 hu
    let p2 := fun hu => k533 hu a0 a1 a2
    let p3 := of_not_ne (fun hu => k45 hu p1 p2)
    let p4 := fun hu => k262 p3 hu
    let p5 := fun hu => k339 hu
    let p6 := of_not_ne (fun hu => k82 p4 p5 hu)
    let p7 := fun hu => k141 hu p6
    let p8 := of_not_ne (fun hu => k473 p7 hu)
    let p9 := of_not_ne (fun hu => k467 p8 hu)
    let p10 := fun hu => k211 p9 hu
    let p11 := of_not_ne (fun hu => k85 hu p0 p10)
    let p12 := fun hu => k242 hu p11
    let p13 := fun hu => k461 hu
    let p14 := of_not_ne (fun hu => k37 p12 p13 hu)
    let p15 := fun hu => k184 hu p14
    let p16 := fun hu => k158 hu p14
    let p17 := fun hu => k215 hu p3
    let p18 := fun hu => k178 a0 hu
    let p19 := fun hu => k254 a1 hu
    let p20 := fun hu => k272 hu a2
    let p21 := of_not_ne (fun hu => k51 hu p19 p20)
    let p22 := fun hu => k534 hu p15 p16 p17 p18 p21 a2
    let p23 := fun hu => k231 hu p14
    let p24 := fun hu => k537 hu p22 p23 p16 p2 p21 a2
    let p25 := of_not_ne (fun hu => k28 p17 p22 hu)
    let p26 := fun hu => k220 p25 hu
    let p27 := fun hu => k233 hu a1
    let p28 := of_not_ne (fun hu => k35 hu p27 p23)
    let p29 := fun hu => k536 p24 hu p26 p28 p15 p16 a2
    let p30 := fun hu => k527 hu a2
    let p31 := of_not_ne (fun hu => k84 p29 hu p30)
    let p32 := fun hu => k148 hu p31
    let p33 := fun hu => k20 hu a0
    let p34 := fun hu => k387 hu p32 p33 p26
    let p35 := fun hu => k235 p28 hu
    let p36 := fun hu => k169 hu p31
    let p37 := fun hu => k119 hu p31
    let p38 := of_not_ne (fun hu => k13 p24 hu p16)
    let p39 := fun hu => k101 hu p38
    let p40 := of_not_ne (fun hu => k381 a2 p39 hu p16)
    k463 p34 p35 p36 p37 p40 p23 a2
  have k539 : c 14 ≠ 1 → c 20 = 1 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k251 a1 hu
    let p1 := fun hu => k266 hu a2
    let p2 := of_not_ne (fun hu => k48 hu p0 p1)
    let p3 := fun hu => k174 hu p2
    let p4 := fun hu => k538 hu a1 a2
    let p5 := of_not_ne (fun hu => k19 p3 p4 hu)
    let p6 := fun hu => k179 p5 hu
    let p7 := fun hu => k233 hu a1
    let p8 := fun hu => k340 hu
    let p9 := fun hu => k248 a1 hu
    let p10 := fun hu => k173 p5 hu
    let p11 := of_not_ne (fun hu => k45 hu p9 p10)
    let p12 := fun hu => k262 p11 hu
    let p13 := fun hu => k339 hu
    let p14 := of_not_ne (fun hu => k82 p12 p13 hu)
    let p15 := fun hu => k141 hu p14
    let p16 := of_not_ne (fun hu => k473 p15 hu)
    let p17 := of_not_ne (fun hu => k467 p16 hu)
    let p18 := fun hu => k211 p17 hu
    let p19 := of_not_ne (fun hu => k85 hu p8 p18)
    let p20 := fun hu => k242 hu p19
    let p21 := fun hu => k461 hu
    let p22 := of_not_ne (fun hu => k37 p20 p21 hu)
    let p23 := fun hu => k231 hu p22
    let p24 := of_not_ne (fun hu => k35 hu p7 p23)
    let p25 := fun hu => k235 p24 hu
    let p26 := fun hu => k215 hu p11
    let p27 := of_not_ne (fun hu => k28 p26 a0 hu)
    let p28 := fun hu => k155 hu p27
    let p29 := fun hu => k254 a1 hu
    let p30 := fun hu => k272 hu a2
    let p31 := of_not_ne (fun hu => k51 hu p29 p30)
    let p32 := fun hu => k537 hu a0 p23 p28 p10 p31 a2
    let p33 := fun hu => k182 p5 hu
    let p34 := fun hu => k184 hu p22
    let p35 := fun hu => k536 p32 hu p33 p24 p34 p28 a2
    let p36 := fun hu => k527 hu a2
    let p37 := of_not_ne (fun hu => k84 p35 hu p36)
    let p38 := fun hu => k169 hu p37
    let p39 := fun hu => k119 hu p37
    let p40 := of_not_ne (fun hu => k535 hu p6 a0 p23 p28 p10 p31 a2)
    k463 p6 p25 p38 p39 p40 p23 a2
  have k540 : c 20 = 1 → c 26 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k539 hu a0 a1)
    let p1 := fun hu => k154 hu p0
    let p2 := fun hu => k340 hu
    let p3 := fun hu => k248 a0 hu
    let p4 := fun hu => k251 a0 hu
    let p5 := fun hu => k266 hu a1
    let p6 := of_not_ne (fun hu => k48 hu p4 p5)
    let p7 := fun hu => k174 hu p6
    let p8 := fun hu => k538 hu a0 a1
    let p9 := of_not_ne (fun hu => k19 p7 p8 hu)
    let p10 := fun hu => k173 p9 hu
    let p11 := of_not_ne (fun hu => k45 hu p3 p10)
    let p12 := fun hu => k262 p11 hu
    let p13 := fun hu => k339 hu
    let p14 := of_not_ne (fun hu => k82 p12 p13 hu)
    let p15 := fun hu => k141 hu p14
    let p16 := of_not_ne (fun hu => k473 p15 hu)
    let p17 := of_not_ne (fun hu => k467 p16 hu)
    let p18 := fun hu => k211 p17 hu
    let p19 := of_not_ne (fun hu => k85 hu p2 p18)
    let p20 := fun hu => k242 hu p19
    let p21 := fun hu => k461 hu
    let p22 := of_not_ne (fun hu => k37 p20 p21 hu)
    let p23 := fun hu => k158 hu p22
    let p24 := of_not_ne (fun hu => k13 hu p1 p23)
    let p25 := fun hu => k179 p9 hu
    let p26 := fun hu => k182 p9 hu
    let p27 := fun hu => k527 hu a1
    let p28 := fun hu => k213 p0 hu
    let p29 := fun hu => k29 hu p0
    let p30 := fun hu => k398 hu p28 p29 p23
    let p31 := fun hu => k231 hu p22
    let p32 := fun hu => k254 a0 hu
    let p33 := fun hu => k272 hu a1
    let p34 := of_not_ne (fun hu => k51 hu p32 p33)
    let p35 := fun hu => k197 hu p34
    let p36 := fun hu => k477 hu p31 p35 p8 a1
    let p37 := fun hu => k256 hu p34
    let p38 := fun hu => k184 hu p22
    let p39 := of_not_ne (fun hu => k534 p0 p38 p23 p29 hu p34 a1)
    let p40 := fun hu => k324 hu p39
    k489 p24 p25 p26 p27 p30 p36 p37 p35 p40 a1
  have k541 : c 25 = 0 → c 14 = 1 → c 48 ≠ 2 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k154 hu a1
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k216 a1 hu
    let p3 := fun hu => k253 hu a0
    let p4 := fun hu => k540 hu a3
    let p5 := of_not_ne (fun hu => k40 p3 p4 hu)
    let p6 := fun hu => k249 p5 hu
    let p7 := of_not_ne (fun hu => k45 hu p2 p6)
    let p8 := fun hu => k262 p7 hu
    let p9 := fun hu => k339 hu
    let p10 := of_not_ne (fun hu => k82 p8 p9 hu)
    let p11 := fun hu => k141 hu p10
    let p12 := of_not_ne (fun hu => k473 p11 hu)
    let p13 := of_not_ne (fun hu => k467 p12 hu)
    let p14 := fun hu => k211 p13 hu
    let p15 := of_not_ne (fun hu => k85 hu p1 p14)
    let p16 := fun hu => k242 hu p15
    let p17 := fun hu => k461 hu
    let p18 := of_not_ne (fun hu => k37 p16 p17 hu)
    let p19 := fun hu => k158 hu p18
    let p20 := of_not_ne (fun hu => k13 hu p0 p19)
    let p21 := fun hu => k184 hu p18
    let p22 := fun hu => k29 hu a1
    let p23 := of_not_ne (fun hu => k534 a1 p21 p19 p22 hu a0 a3)
    let p24 := fun hu => k81 p23 hu
    let p25 := fun hu => k527 hu a3
    let p26 := fun hu => k213 a1 hu
    let p27 := fun hu => k398 hu p26 p22 p19
    let p28 := fun hu => k234 hu p5
    let p29 := fun hu => k197 hu a0
    let p30 := fun hu => k178 hu p23
    let p31 := fun hu => k477 hu p28 p29 p30 a3
    let p32 := fun hu => k256 hu a0
    let p33 := fun hu => k324 hu p23
    k489 p20 p24 a2 p25 p27 p31 p32 p29 p33 a3
  have k542 : c 49 = 2 → c 12 ≠ 1 → c 18 = 2 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k202 hu a0
    let p1 := of_not_ne (fun hu => k23 hu a1 p0)
    let p2 := fun hu => k194 p1 hu
    let p3 := fun hu => k520 hu a3
    let p4 := fun hu => k266 hu a3
    let p5 := of_not_ne (fun hu => k48 hu p3 p4)
    let p6 := fun hu => k250 hu p5
    let p7 := fun hu => k174 hu p5
    let p8 := fun hu => k328 hu a0
    let p9 := fun hu => k261 hu a0
    let p10 := fun hu => k384 hu p6 p7 p8 p9 p0 a2
    let p11 := fun hu => k231 hu a2
    k35 p2 p10 p11
  have k543 : c 12 = 0 → c 14 = 1 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k194 a0 hu
    let p1 := fun hu => k520 hu a2
    let p2 := fun hu => k266 hu a2
    let p3 := of_not_ne (fun hu => k48 hu p1 p2)
    let p4 := fun hu => k250 hu p3
    let p5 := fun hu => k24 a0 hu
    let p6 := fun hu => k272 hu a2
    let p7 := fun hu => k524 hu p5 p0 p6
    let p8 := of_not_ne (fun hu => k40 p4 p7 hu)
    let p9 := fun hu => k234 hu p8
    let p10 := of_not_ne (fun hu => k35 p0 hu p9)
    let p11 := fun hu => k340 hu
    let p12 := fun hu => k216 a1 hu
    let p13 := fun hu => k249 p8 hu
    let p14 := of_not_ne (fun hu => k45 hu p12 p13)
    let p15 := fun hu => k262 p14 hu
    let p16 := fun hu => k339 hu
    let p17 := of_not_ne (fun hu => k82 p15 p16 hu)
    let p18 := fun hu => k141 hu p17
    let p19 := of_not_ne (fun hu => k473 p18 hu)
    let p20 := of_not_ne (fun hu => k467 p19 hu)
    let p21 := fun hu => k211 p20 hu
    let p22 := of_not_ne (fun hu => k85 hu p11 p21)
    let p23 := fun hu => k242 hu p22
    let p24 := fun hu => k461 hu
    let p25 := of_not_ne (fun hu => k37 p23 p24 hu)
    let p26 := fun hu => k174 hu p3
    let p27 := fun hu => k527 hu a2
    let p28 := fun hu => k25 a0 hu
    let p29 := of_not_ne (fun hu => k383 hu p10 p25 p4 p26 p27 p28)
    let p30 := fun hu => k213 a1 hu
    let p31 := fun hu => k29 hu a1
    let p32 := fun hu => k158 hu p25
    k398 p29 p30 p31 p32
  have k544 : c 14 = 1 → c 48 ≠ 2 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k154 hu a0
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k216 a0 hu
    let p3 := fun hu => k520 hu a2
    let p4 := fun hu => k266 hu a2
    let p5 := of_not_ne (fun hu => k48 hu p3 p4)
    let p6 := fun hu => k250 hu p5
    let p7 := fun hu => k540 hu a2
    let p8 := of_not_ne (fun hu => k40 p6 p7 hu)
    let p9 := fun hu => k249 p8 hu
    let p10 := of_not_ne (fun hu => k45 hu p2 p9)
    let p11 := fun hu => k262 p10 hu
    let p12 := fun hu => k339 hu
    let p13 := of_not_ne (fun hu => k82 p11 p12 hu)
    let p14 := fun hu => k141 hu p13
    let p15 := of_not_ne (fun hu => k473 p14 hu)
    let p16 := of_not_ne (fun hu => k467 p15 hu)
    let p17 := fun hu => k211 p16 hu
    let p18 := of_not_ne (fun hu => k85 hu p1 p17)
    let p19 := fun hu => k242 hu p18
    let p20 := fun hu => k461 hu
    let p21 := of_not_ne (fun hu => k37 p19 p20 hu)
    let p22 := fun hu => k158 hu p21
    let p23 := of_not_ne (fun hu => k13 hu p0 p22)
    let p24 := fun hu => k267 p5 hu
    let p25 := fun hu => k213 a0 hu
    let p26 := fun hu => k29 hu a0
    let p27 := fun hu => k398 hu p25 p26 p22
    let p28 := of_not_ne (fun hu => k381 a2 hu p27 p22)
    let p29 := fun hu => k110 p28 hu
    let p30 := of_not_ne (fun hu => k75 p24 p29 hu)
    let p31 := fun hu => k325 p30 hu
    let p32 := fun hu => k527 hu a2
    let p33 := fun hu => k543 hu a0 a2
    let p34 := fun hu => k541 hu a0 a1 a2
    let p35 := fun hu => k272 hu a2
    let p36 := of_not_ne (fun hu => k51 p34 hu p35)
    let p37 := fun hu => k198 hu p36
    let p38 := of_not_ne (fun hu => k23 p33 p37 hu)
    let p39 := fun hu => k202 p38 hu
    let p40 := of_not_ne (fun hu => k489 p23 p31 a1 p32 p27 p39 hu p33 p29 a2)
    let p41 := fun hu => k259 p40 hu
    let p42 := of_not_ne (fun hu => k89 p41 hu p39)
    let p43 := fun hu => k327 hu p42
    let p44 := of_not_ne (fun hu => k84 hu p43 p32)
    let p45 := of_not_ne (fun hu => k408 p44 p33 hu p39)
    let p46 := fun hu => k108 hu a2
    let p47 := of_not_ne (fun hu => k515 p23 hu p46)
    let p48 := fun hu => k322 hu p30
    let p49 := fun hu => k118 hu p44
    let p50 := of_not_ne (fun hu => k367 p47 hu p48 p49)
    k222 p45 p50
  have k545 : c 3 ≠ 0 → c 18 = 2 → c 12 ≠ 0 → c 48 ≠ 2 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k158 hu a1
    let p1 := of_not_ne (fun hu => k381 a4 hu a0 p0)
    let p2 := fun hu => k101 p1 hu
    let p3 := of_not_ne (fun hu => k13 hu p2 p0)
    let p4 := fun hu => k520 hu a4
    let p5 := fun hu => k266 hu a4
    let p6 := of_not_ne (fun hu => k48 hu p4 p5)
    let p7 := fun hu => k267 p6 hu
    let p8 := fun hu => k110 p1 hu
    let p9 := of_not_ne (fun hu => k75 p7 p8 hu)
    let p10 := fun hu => k325 p9 hu
    let p11 := fun hu => k527 hu a4
    let p12 := fun hu => k544 hu a3 a4
    let p13 := fun hu => k231 hu a1
    let p14 := fun hu => k250 hu p6
    let p15 := fun hu => k540 hu a4
    let p16 := of_not_ne (fun hu => k40 p14 p15 hu)
    let p17 := fun hu => k249 p16 hu
    let p18 := fun hu => k535 a0 p10 p12 p13 p0 p17 hu a4
    let p19 := fun hu => k272 hu a4
    let p20 := of_not_ne (fun hu => k51 p18 hu p19)
    let p21 := fun hu => k198 hu p20
    let p22 := fun hu => k542 hu p21 a1 a4
    let p23 := of_not_ne (fun hu => k489 p3 p10 a3 p11 a0 p22 hu a2 p8 a4)
    let p24 := fun hu => k259 p23 hu
    let p25 := of_not_ne (fun hu => k89 p24 hu p22)
    let p26 := fun hu => k327 hu p25
    let p27 := of_not_ne (fun hu => k84 hu p26 p11)
    let p28 := of_not_ne (fun hu => k408 p27 a2 hu p22)
    let p29 := fun hu => k104 p1 hu
    let p30 := fun hu => k184 hu a1
    let p31 := of_not_ne (fun hu => k21 hu p29 p30)
    let p32 := fun hu => k322 hu p9
    let p33 := fun hu => k118 hu p27
    let p34 := of_not_ne (fun hu => k367 p31 hu p32 p33)
    k222 p28 p34
  have k546 : c 46 = 1 → c 3 = 0 → c 12 ≠ 0 → c 48 ≠ 2 → c 26 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k148 hu a0
    let p1 := fun hu => k520 hu a4
    let p2 := fun hu => k266 hu a4
    let p3 := of_not_ne (fun hu => k48 hu p1 p2)
    let p4 := fun hu => k174 hu p3
    let p5 := fun hu => k387 hu p0 p4 a3
    let p6 := fun hu => k225 hu a0
    let p7 := fun hu => k250 hu p3
    let p8 := fun hu => k540 hu a4
    let p9 := of_not_ne (fun hu => k40 p7 p8 hu)
    let p10 := fun hu => k234 hu p9
    let p11 := fun hu => k456 hu p6 p10 a2
    let p12 := fun hu => k169 hu a0
    let p13 := fun hu => k119 hu a0
    k463 p5 p11 p12 p13 a1 p10 a4
  have k547 : c 18 = 2 → c 12 ≠ 0 → c 48 ≠ 2 → c 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k545 hu a0 a1 a2 a3)
    let p1 := fun hu => k546 hu p0 a1 a2 a3
    let p2 := fun hu => k527 hu a3
    let p3 := of_not_ne (fun hu => k84 hu p1 p2)
    let p4 := fun hu => k326 p3 hu
    let p5 := fun hu => k158 hu a0
    let p6 := fun hu => k121 p0 hu
    let p7 := of_not_ne (fun hu => k497 p5 a2 p3 p6 hu a3)
    let p8 := fun hu => k260 p7 hu
    let p9 := fun hu => k184 hu a0
    let p10 := fun hu => k536 p6 p3 a2 hu p9 p5 a3
    let p11 := fun hu => k231 hu a0
    let p12 := of_not_ne (fun hu => k35 p10 hu p11)
    let p13 := fun hu => k195 hu p12
    let p14 := fun hu => k542 hu p13 a0 a3
    k89 p4 p8 p14
  have k548 : c 12 ≠ 0 → c 48 ≠ 2 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k520 hu a2
    let p1 := fun hu => k266 hu a2
    let p2 := of_not_ne (fun hu => k48 hu p0 p1)
    let p3 := fun hu => k250 hu p2
    let p4 := fun hu => k540 hu a2
    let p5 := of_not_ne (fun hu => k40 p3 p4 hu)
    let p6 := fun hu => k234 hu p5
    let p7 := fun hu => k174 hu p2
    let p8 := fun hu => k339 hu
    let p9 := fun hu => k461 hu
    let p10 := fun hu => k547 hu a0 a1 a2
    let p11 := of_not_ne (fun hu => k37 hu p9 p10)
    let p12 := fun hu => k242 p11 hu
    let p13 := fun hu => k340 hu
    let p14 := of_not_ne (fun hu => k85 p12 p13 hu)
    let p15 := fun hu => k211 hu p14
    let p16 := fun hu => k467 hu p15
    let p17 := of_not_ne (fun hu => k473 hu p16)
    let p18 := fun hu => k141 p17 hu
    let p19 := of_not_ne (fun hu => k82 hu p8 p18)
    let p20 := fun hu => k262 hu p19
    let p21 := fun hu => k249 p5 hu
    let p22 := of_not_ne (fun hu => k45 p20 hu p21)
    let p23 := fun hu => k172 hu p22
    let p24 := of_not_ne (fun hu => k19 p7 p23 hu)
    let p25 := fun hu => k179 p24 hu
    let p26 := fun hu => k108 hu a2
    let p27 := fun hu => k495 hu p6 a0 p25 p11 p26
    let p28 := fun hu => k527 hu a2
    let p29 := of_not_ne (fun hu => k84 hu p27 p28)
    let p30 := fun hu => k156 hu p11
    let p31 := fun hu => k326 p29 hu
    let p32 := fun hu => k230 hu p11
    let p33 := of_not_ne (fun hu => k35 p32 hu p6)
    let p34 := fun hu => k195 hu p33
    let p35 := of_not_ne (fun hu => k23 a0 p34 hu)
    let p36 := fun hu => k202 p35 hu
    let p37 := of_not_ne (fun hu => k89 p31 hu p36)
    let p38 := fun hu => k260 hu p37
    let p39 := of_not_ne (fun hu => k497 hu a1 p29 p30 p38 a2)
    let p40 := fun hu => k155 p39 hu
    let p41 := fun hu => k501 hu p40 p20 p23
    let p42 := of_not_ne (fun hu => k86 p41 hu a1)
    let p43 := fun hu => k498 hu p40 a1 p29 p6 a0 p38 p23
    let p44 := fun hu => k132 hu a2
    let p45 := of_not_ne (fun hu => k9 p43 hu p44)
    let p46 := fun hu => k125 p45 hu
    let p47 := fun hu => k293 hu p29
    k499 p42 p46 p40 p47
  have k549 : c 3 = 1 → c 10 ≠ 1 → c 23 ≠ 0 → c 7 ≠ 0 → c 21 ≠ 1 → c 15 ≠ 0 → c 12 ≠ 1 → c 14 ≠ 1 → c 48 ≠ 2 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k122 a0 hu
    let p1 := of_not_ne (fun hu => k13 a3 p0 hu)
    let p2 := fun hu => k155 p1 hu
    let p3 := fun hu => k501 hu p2 a2 a1
    let p4 := of_not_ne (fun hu => k86 p3 hu a8)
    let p5 := fun hu => k125 a0 hu
    let p6 := of_not_ne (fun hu => k499 p4 p5 p2 hu)
    let p7 := fun hu => k293 p6 hu
    let p8 := of_not_ne (fun hu => k84 p7 hu a9)
    let p9 := fun hu => k98 hu p8
    let p10 := of_not_ne (fun hu => k28 hu a7 p2)
    let p11 := fun hu => k212 p10 hu
    let p12 := of_not_ne (fun hu => k38 p11 p5 hu)
    let p13 := fun hu => k93 hu p12
    let p14 := of_not_ne (fun hu => k2 hu p9 p13)
    let p15 := fun hu => k94 p14 hu
    let p16 := of_not_ne (fun hu => k419 p8 a6 a5 hu)
    let p17 := fun hu => k261 hu p16
    k42 p15 a4 p17
  have k550 : c 18 = 0 → c 48 ≠ 2 → c 26 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k548 hu a1 a2)
    let p1 := fun hu => k24 p0 hu
    let p2 := fun hu => k191 p0 hu
    let p3 := fun hu => k339 hu
    let p4 := fun hu => k242 a0 hu
    let p5 := fun hu => k340 hu
    let p6 := of_not_ne (fun hu => k85 p4 p5 hu)
    let p7 := fun hu => k211 hu p6
    let p8 := fun hu => k467 hu p7
    let p9 := of_not_ne (fun hu => k473 hu p8)
    let p10 := fun hu => k141 p9 hu
    let p11 := of_not_ne (fun hu => k82 hu p3 p10)
    let p12 := fun hu => k262 hu p11
    let p13 := fun hu => k520 hu a2
    let p14 := fun hu => k266 hu a2
    let p15 := of_not_ne (fun hu => k48 hu p13 p14)
    let p16 := fun hu => k250 hu p15
    let p17 := fun hu => k540 hu a2
    let p18 := of_not_ne (fun hu => k40 p16 p17 hu)
    let p19 := fun hu => k249 p18 hu
    let p20 := of_not_ne (fun hu => k45 p12 hu p19)
    let p21 := fun hu => k172 hu p20
    let p22 := fun hu => k156 hu a0
    let p23 := fun hu => k197 p0 hu
    let p24 := fun hu => k272 hu a2
    let p25 := of_not_ne (fun hu => k51 p23 hu p24)
    let p26 := fun hu => k257 hu p25
    let p27 := fun hu => k544 hu a1 a2
    let p28 := fun hu => k527 hu a2
    let p29 := fun hu => k549 hu p21 p12 p22 p26 p2 p1 p27 a1 p28
    let p30 := fun hu => k132 hu a2
    let p31 := of_not_ne (fun hu => k9 hu p29 p30)
    let p32 := fun hu => k127 p31 hu
    let p33 := of_not_ne (fun hu => k42 p32 p26 hu)
    let p34 := fun hu => k261 p33 hu
    let p35 := fun hu => k419 hu p1 p2 p34
    let p36 := of_not_ne (fun hu => k84 hu p35 p28)
    let p37 := fun hu => k96 hu p33
    let p38 := of_not_ne (fun hu => k417 p36 p37 p31 a1 hu)
    let p39 := fun hu => k155 p38 hu
    let p40 := fun hu => k501 hu p39 p12 p21
    let p41 := fun hu => k97 hu p36
    let p42 := of_not_ne (fun hu => k2 p41 hu p37)
    let p43 := fun hu => k92 p42 hu
    let p44 := fun hu => k293 hu p36
    let p45 := fun hu => k499 hu p43 p39 p44
    k86 p40 p45 a1
  have k551 : c 48 ≠ 2 → c 26 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k548 hu a0 a1)
    let p1 := fun hu => k200 p0 hu
    let p2 := fun hu => k24 p0 hu
    let p3 := fun hu => k550 hu a0 a1
    let p4 := fun hu => k461 hu
    let p5 := of_not_ne (fun hu => k37 p3 p4 hu)
    let p6 := fun hu => k542 hu p2 p5 a1
    let p7 := of_not_ne (fun hu => k89 p1 hu p6)
    let p8 := fun hu => k327 hu p7
    let p9 := fun hu => k527 hu a1
    let p10 := of_not_ne (fun hu => k84 hu p8 p9)
    let p11 := fun hu => k194 p0 hu
    let p12 := fun hu => k231 hu p5
    let p13 := of_not_ne (fun hu => k35 p11 hu p12)
    let p14 := fun hu => k520 hu a1
    let p15 := fun hu => k266 hu a1
    let p16 := of_not_ne (fun hu => k48 hu p14 p15)
    let p17 := fun hu => k250 hu p16
    let p18 := fun hu => k174 hu p16
    let p19 := fun hu => k25 p0 hu
    let p20 := of_not_ne (fun hu => k384 p13 p17 p18 p9 hu p19 p5)
    let p21 := fun hu => k96 hu p20
    let p22 := of_not_ne (fun hu => k383 hu p13 p5 p17 p18 p9 p19)
    let p23 := fun hu => k158 hu p5
    k417 p10 p21 p22 a0 p23
  have k552 : c 26 = 2 → False := fun a0 =>
    let p0 := fun hu => k520 hu a0
    let p1 := fun hu => k266 hu a0
    let p2 := of_not_ne (fun hu => k48 hu p0 p1)
    let p3 := fun hu => k174 hu p2
    let p4 := of_not_ne (fun hu => k551 hu a0)
    let p5 := fun hu => k182 hu p4
    let p6 := of_not_ne (fun hu => k19 p3 hu p5)
    let p7 := fun hu => k178 p6 hu
    let p8 := fun hu => k267 p2 hu
    let p9 := fun hu => k250 hu p2
    let p10 := fun hu => k540 hu a0
    let p11 := of_not_ne (fun hu => k40 p9 p10 hu)
    let p12 := fun hu => k249 p11 hu
    let p13 := fun hu => k340 hu
    let p14 := fun hu => k172 p6 hu
    let p15 := of_not_ne (fun hu => k45 hu p14 p12)
    let p16 := fun hu => k262 p15 hu
    let p17 := fun hu => k339 hu
    let p18 := of_not_ne (fun hu => k82 p16 p17 hu)
    let p19 := fun hu => k141 hu p18
    let p20 := of_not_ne (fun hu => k473 p19 hu)
    let p21 := of_not_ne (fun hu => k467 p20 hu)
    let p22 := fun hu => k211 p21 hu
    let p23 := of_not_ne (fun hu => k85 hu p13 p22)
    let p24 := fun hu => k242 hu p23
    let p25 := fun hu => k461 hu
    let p26 := of_not_ne (fun hu => k37 p24 p25 hu)
    let p27 := fun hu => k158 hu p26
    let p28 := fun hu => k343 a0 hu p12 p4 p27
    let p29 := of_not_ne (fun hu => k75 p8 p28 hu)
    let p30 := fun hu => k325 p29 hu
    let p31 := of_not_ne (fun hu => k79 hu p7 p30)
    let p32 := fun hu => k144 hu p31
    let p33 := fun hu => k152 hu p4
    let p34 := of_not_ne (fun hu => k12 p32 hu p33)
    let p35 := fun hu => k148 p34 hu
    let p36 := fun hu => k527 hu a0
    let p37 := of_not_ne (fun hu => k84 hu p35 p36)
    let p38 := of_not_ne (fun hu => k521 p4 hu p12 p3)
    let p39 := fun hu => k543 hu p38 a0
    let p40 := fun hu => k184 hu p26
    let p41 := fun hu => k29 hu p38
    let p42 := fun hu => k534 p38 p40 p27 p41 p7 hu a0
    let p43 := fun hu => k272 hu a0
    let p44 := of_not_ne (fun hu => k51 p42 hu p43)
    let p45 := fun hu => k198 hu p44
    let p46 := fun hu => k542 hu p45 p26 a0
    let p47 := of_not_ne (fun hu => k408 p37 p39 hu p46)
    let p48 := fun hu => k154 hu p38
    let p49 := of_not_ne (fun hu => k13 hu p48 p27)
    let p50 := fun hu => k108 hu a0
    let p51 := of_not_ne (fun hu => k515 p49 hu p50)
    let p52 := fun hu => k322 hu p29
    let p53 := fun hu => k118 hu p37
    let p54 := of_not_ne (fun hu => k367 p51 hu p52 p53)
    k222 p47 p54
  have k553 : c 7 = 0 → c 21 ≠ 1 → c 46 = 0 → c 48 = 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k552 hu
    let p1 := fun hu => k153 a0 hu
    let p2 := fun hu => k220 hu a3
    let p3 := of_not_ne (fun hu => k28 p1 hu p2)
    let p4 := fun hu => k216 p3 hu
    let p5 := fun hu => k330 hu
    let p6 := fun hu => k156 a0 hu
    let p7 := fun hu => k461 hu
    let p8 := of_not_ne (fun hu => k37 p6 p7 hu)
    let p9 := fun hu => k241 p8 hu
    let p10 := of_not_ne (fun hu => k57 p5 hu p9)
    let p11 := fun hu => k136 hu p10
    let p12 := fun hu => k335 hu
    let p13 := fun hu => k340 hu
    let p14 := fun hu => k243 p8 hu
    let p15 := of_not_ne (fun hu => k85 hu p13 p14)
    let p16 := fun hu => k210 hu p15
    let p17 := fun hu => k329 hu
    let p18 := fun hu => k239 p8 hu
    let p19 := of_not_ne (fun hu => k44 p17 hu p18)
    let p20 := fun hu => k203 hu p19
    let p21 := of_not_ne (fun hu => k27 p16 p20 hu)
    let p22 := fun hu => k209 p21 hu
    let p23 := of_not_ne (fun hu => k65 hu p12 p22)
    let p24 := fun hu => k299 p23 hu
    let p25 := fun hu => k451 a4 hu
    let p26 := of_not_ne (fun hu => k90 p24 hu p25)
    let p27 := fun hu => k318 hu p26
    let p28 := fun hu => k291 hu p26
    let p29 := fun hu => k207 p21 hu
    let p30 := of_not_ne (fun hu => k59 hu p28 p29)
    let p31 := fun hu => k287 hu p30
    let p32 := fun hu => k334 hu
    let p33 := of_not_ne (fun hu => k58 p31 p32 hu)
    let p34 := fun hu => k290 p33 hu
    let p35 := of_not_ne (fun hu => k70 hu p27 p34)
    let p36 := fun hu => k508 hu p35
    let p37 := of_not_ne (fun hu => k11 hu p11 p36)
    let p38 := fun hu => k140 p37 hu
    let p39 := fun hu => k339 hu
    let p40 := of_not_ne (fun hu => k82 p38 p39 hu)
    let p41 := fun hu => k263 hu p40
    let p42 := of_not_ne (fun hu => k45 hu p4 p41)
    let p43 := fun hu => k247 hu p42
    let p44 := of_not_ne (fun hu => k487 a3 p1 p41 hu)
    let p45 := fun hu => k175 p44 hu
    let p46 := fun hu => k400 hu p0 p43 p45
    let p47 := fun hu => k147 hu a2
    let p48 := fun hu => k152 hu a3
    let p49 := of_not_ne (fun hu => k12 p47 hu p48)
    let p50 := fun hu => k145 p49 hu
    let p51 := fun hu => k224 hu a2
    let p52 := fun hu => k168 hu a2
    let p53 := fun hu => k118 hu a2
    let p54 := fun hu => k182 hu a3
    let p55 := of_not_ne (fun hu => k359 p42 p0 p50 p51 p52 p53 p2 p54 hu p8)
    let p56 := fun hu => k199 p55 hu
    let p57 := of_not_ne (fun hu => k51 hu p46 p56)
    let p58 := fun hu => k256 hu p57
    let p59 := fun hu => k213 p3 hu
    let p60 := of_not_ne (fun hu => k403 p0 p56 p43 a4 p59 hu p45)
    let p61 := fun hu => k96 p60 hu
    k42 p58 a1 p61
  have k554 : c 7 = 1 → c 19 ≠ 1 → c 14 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k154 a0 hu
    let p1 := of_not_ne (fun hu => k28 hu p0 a2)
    let p2 := fun hu => k212 p1 hu
    let p3 := fun hu => k122 hu a0
    let p4 := of_not_ne (fun hu => k9 a3 p3 hu)
    let p5 := fun hu => k126 p4 hu
    k38 p2 a1 p5
  have k555 : c 49 ≠ 2 → c 46 = 0 → c 48 = 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k326 a1 hu
    let p1 := of_not_ne (fun hu => k89 p0 hu a0)
    let p2 := fun hu => k260 hu p1
    let p3 := fun hu => k553 hu p2 a1 a2 a3
    let p4 := fun hu => k293 hu a1
    let p5 := fun hu => k298 hu a2
    let p6 := of_not_ne (fun hu => k64 p4 hu p5)
    let p7 := fun hu => k245 hu p6
    let p8 := fun hu => k220 hu a2
    let p9 := fun hu => k554 hu p7 p8 a3
    let p10 := of_not_ne (fun hu => k13 p3 p9 hu)
    let p11 := fun hu => k123 hu p10
    let p12 := of_not_ne (fun hu => k9 a3 hu p11)
    let p13 := fun hu => k131 p12 hu
    let p14 := fun hu => k552 hu
    let p15 := of_not_ne (fun hu => k53 hu p13 p14)
    let p16 := fun hu => k264 hu p15
    let p17 := fun hu => k147 hu a1
    let p18 := fun hu => k461 hu
    let p19 := fun hu => k158 p10 hu
    let p20 := of_not_ne (fun hu => k37 hu p18 p19)
    let p21 := fun hu => k230 hu p20
    let p22 := fun hu => k183 hu p20
    let p23 := fun hu => k201 hu p1
    let p24 := fun hu => k106 hu p15
    let p25 := fun hu => k102 hu p10
    let p26 := of_not_ne (fun hu => k3 p24 hu p25)
    let p27 := fun hu => k110 p26 hu
    let p28 := fun hu => k505 a0 hu p21 p22 a4 p23 p27 p25
    let p29 := of_not_ne (fun hu => k496 a2 p17 p28 hu)
    let p30 := fun hu => k175 p29 hu
    let p31 := fun hu => k152 hu a2
    let p32 := of_not_ne (fun hu => k12 p17 hu p31)
    let p33 := fun hu => k145 p32 hu
    let p34 := of_not_ne (fun hu => k79 hu p33 p28)
    let p35 := fun hu => k323 hu p34
    let p36 := of_not_ne (fun hu => k75 p35 p27 hu)
    let p37 := fun hu => k269 hu p36
    k48 p16 p30 p37
  have k556 : c 42 = 0 → c 41 ≠ 2 → c 43 ≠ 1 → c 9 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k320 hu a0
    let p1 := of_not_ne (fun hu => k71 p0 hu a1)
    let p2 := fun hu => k163 hu p1
    let p3 := fun hu => k323 a0 hu
    let p4 := of_not_ne (fun hu => k79 p3 a2 hu)
    let p5 := fun hu => k167 hu p4
    k17 a3 p2 p5
  have k557 : c 7 = 2 → c 46 = 0 → c 48 = 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k147 hu a1
    let p1 := fun hu => k461 hu
    let p2 := fun hu => k158 a0 hu
    let p3 := of_not_ne (fun hu => k37 hu p1 p2)
    let p4 := fun hu => k183 hu p3
    let p5 := fun hu => k123 hu a0
    let p6 := of_not_ne (fun hu => k9 a3 hu p5)
    let p7 := fun hu => k131 p6 hu
    let p8 := fun hu => k552 hu
    let p9 := of_not_ne (fun hu => k53 hu p7 p8)
    let p10 := fun hu => k106 hu p9
    let p11 := fun hu => k102 hu a0
    let p12 := of_not_ne (fun hu => k3 p10 hu p11)
    let p13 := fun hu => k104 p12 hu
    let p14 := of_not_ne (fun hu => k21 p4 p13 hu)
    let p15 := fun hu => k190 p14 hu
    let p16 := fun hu => k152 hu a2
    let p17 := of_not_ne (fun hu => k12 p0 hu p16)
    let p18 := fun hu => k145 p17 hu
    let p19 := fun hu => k168 hu a1
    let p20 := fun hu => k556 hu p15 p18 p19
    let p21 := fun hu => k110 p12 hu
    let p22 := of_not_ne (fun hu => k75 p20 p21 hu)
    let p23 := fun hu => k325 p22 hu
    let p24 := of_not_ne (fun hu => k496 a2 p0 p23 hu)
    let p25 := fun hu => k264 hu p9
    let p26 := fun hu => k269 hu p22
    let p27 := of_not_ne (fun hu => k48 p25 hu p26)
    k175 p24 p27
  have k558 : c 46 = 0 → c 48 = 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k335 hu
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k293 hu a0
    let p3 := fun hu => k298 hu a1
    let p4 := of_not_ne (fun hu => k64 p2 hu p3)
    let p5 := fun hu => k245 hu p4
    let p6 := fun hu => k220 hu a1
    let p7 := fun hu => k554 hu p5 p6 a2
    let p8 := fun hu => k557 hu a0 a1 a2
    let p9 := of_not_ne (fun hu => k13 hu p7 p8)
    let p10 := fun hu => k156 p9 hu
    let p11 := fun hu => k461 hu
    let p12 := of_not_ne (fun hu => k37 p10 p11 hu)
    let p13 := fun hu => k243 p12 hu
    let p14 := of_not_ne (fun hu => k85 hu p1 p13)
    let p15 := fun hu => k210 hu p14
    let p16 := fun hu => k329 hu
    let p17 := fun hu => k239 p12 hu
    let p18 := of_not_ne (fun hu => k44 p16 hu p17)
    let p19 := fun hu => k203 hu p18
    let p20 := of_not_ne (fun hu => k27 p15 p19 hu)
    let p21 := fun hu => k209 p20 hu
    let p22 := of_not_ne (fun hu => k65 hu p0 p21)
    let p23 := fun hu => k299 p22 hu
    let p24 := fun hu => k451 a2 hu
    let p25 := of_not_ne (fun hu => k90 p23 hu p24)
    let p26 := fun hu => k291 hu p25
    let p27 := fun hu => k207 p20 hu
    let p28 := of_not_ne (fun hu => k59 hu p26 p27)
    let p29 := fun hu => k287 hu p28
    let p30 := fun hu => k334 hu
    let p31 := fun hu => k339 hu
    let p32 := fun hu => k552 hu
    let p33 := fun hu => k147 hu a0
    let p34 := fun hu => k152 hu a1
    let p35 := of_not_ne (fun hu => k12 p33 hu p34)
    let p36 := fun hu => k145 p35 hu
    let p37 := fun hu => k224 hu a0
    let p38 := fun hu => k168 hu a0
    let p39 := fun hu => k118 hu a0
    let p40 := fun hu => k182 hu a1
    let p41 := of_not_ne (fun hu => k555 hu a0 a1 a2 a3)
    let p42 := fun hu => k202 hu p41
    let p43 := fun hu => k359 hu p32 p36 p37 p38 p39 p6 p40 p42 p12
    let p44 := fun hu => k153 p9 hu
    let p45 := of_not_ne (fun hu => k28 p44 hu p6)
    let p46 := fun hu => k216 p45 hu
    let p47 := of_not_ne (fun hu => k45 p43 p46 hu)
    let p48 := fun hu => k263 p47 hu
    let p49 := of_not_ne (fun hu => k82 hu p31 p48)
    let p50 := fun hu => k140 hu p49
    let p51 := fun hu => k330 hu
    let p52 := fun hu => k241 p12 hu
    let p53 := of_not_ne (fun hu => k57 p51 hu p52)
    let p54 := fun hu => k136 hu p53
    let p55 := of_not_ne (fun hu => k11 p50 p54 hu)
    let p56 := fun hu => k508 p55 hu
    let p57 := fun hu => k318 hu p25
    let p58 := of_not_ne (fun hu => k70 p56 p57 hu)
    let p59 := fun hu => k290 hu p58
    k58 p29 p30 p59
  have k559 : c 7 = 0 → c 19 ≠ 0 → c 0 ≠ 1 → c 48 = 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k552 hu
    let p1 := fun hu => k153 a0 hu
    let p2 := fun hu => k220 hu a3
    let p3 := of_not_ne (fun hu => k28 p1 hu p2)
    let p4 := fun hu => k213 p3 hu
    let p5 := of_not_ne (fun hu => k38 a1 p4 hu)
    let p6 := fun hu => k93 hu p5
    let p7 := fun hu => k401 hu p0 a4 p4 p6
    let p8 := fun hu => k15 a0 hu
    let p9 := of_not_ne (fun hu => k345 p3 a1 a2 hu p8)
    let p10 := fun hu => k258 p9 hu
    let p11 := of_not_ne (fun hu => k51 p7 hu p10)
    let p12 := fun hu => k216 p3 hu
    let p13 := fun hu => k330 hu
    let p14 := fun hu => k156 a0 hu
    let p15 := fun hu => k461 hu
    let p16 := of_not_ne (fun hu => k37 p14 p15 hu)
    let p17 := fun hu => k241 p16 hu
    let p18 := of_not_ne (fun hu => k57 p13 hu p17)
    let p19 := fun hu => k136 hu p18
    let p20 := fun hu => k335 hu
    let p21 := fun hu => k340 hu
    let p22 := fun hu => k243 p16 hu
    let p23 := of_not_ne (fun hu => k85 hu p21 p22)
    let p24 := fun hu => k210 hu p23
    let p25 := fun hu => k329 hu
    let p26 := fun hu => k239 p16 hu
    let p27 := of_not_ne (fun hu => k44 p25 hu p26)
    let p28 := fun hu => k203 hu p27
    let p29 := of_not_ne (fun hu => k27 p24 p28 hu)
    let p30 := fun hu => k209 p29 hu
    let p31 := of_not_ne (fun hu => k65 hu p20 p30)
    let p32 := fun hu => k299 p31 hu
    let p33 := fun hu => k451 a4 hu
    let p34 := of_not_ne (fun hu => k90 p32 hu p33)
    let p35 := fun hu => k318 hu p34
    let p36 := fun hu => k291 hu p34
    let p37 := fun hu => k207 p29 hu
    let p38 := of_not_ne (fun hu => k59 hu p36 p37)
    let p39 := fun hu => k287 hu p38
    let p40 := fun hu => k334 hu
    let p41 := of_not_ne (fun hu => k58 p39 p40 hu)
    let p42 := fun hu => k290 p41 hu
    let p43 := of_not_ne (fun hu => k70 hu p35 p42)
    let p44 := fun hu => k508 hu p43
    let p45 := of_not_ne (fun hu => k11 hu p19 p44)
    let p46 := fun hu => k140 p45 hu
    let p47 := fun hu => k339 hu
    let p48 := of_not_ne (fun hu => k82 p46 p47 hu)
    let p49 := fun hu => k263 hu p48
    let p50 := of_not_ne (fun hu => k45 hu p12 p49)
    let p51 := fun hu => k247 hu p50
    let p52 := of_not_ne (fun hu => k487 a3 p1 p49 hu)
    let p53 := fun hu => k175 p52 hu
    k400 p11 p0 p51 p53
  have k560 : c 18 = 2 → c 7 ≠ 2 → c 43 = 2 → c 46 = 1 → c 48 = 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k327 a3 hu
    let p1 := fun hu => k330 hu
    let p2 := fun hu => k241 a0 hu
    let p3 := of_not_ne (fun hu => k57 p1 hu p2)
    let p4 := fun hu => k136 hu p3
    let p5 := fun hu => k335 hu
    let p6 := fun hu => k340 hu
    let p7 := fun hu => k243 a0 hu
    let p8 := of_not_ne (fun hu => k85 hu p6 p7)
    let p9 := fun hu => k210 hu p8
    let p10 := fun hu => k329 hu
    let p11 := fun hu => k239 a0 hu
    let p12 := of_not_ne (fun hu => k44 p10 hu p11)
    let p13 := fun hu => k203 hu p12
    let p14 := of_not_ne (fun hu => k27 p9 p13 hu)
    let p15 := fun hu => k209 p14 hu
    let p16 := of_not_ne (fun hu => k65 hu p5 p15)
    let p17 := fun hu => k299 p16 hu
    let p18 := fun hu => k451 a5 hu
    let p19 := of_not_ne (fun hu => k90 p17 hu p18)
    let p20 := fun hu => k318 hu p19
    let p21 := fun hu => k291 hu p19
    let p22 := fun hu => k207 p14 hu
    let p23 := of_not_ne (fun hu => k59 hu p21 p22)
    let p24 := fun hu => k287 hu p23
    let p25 := fun hu => k334 hu
    let p26 := of_not_ne (fun hu => k58 p24 p25 hu)
    let p27 := fun hu => k290 p26 hu
    let p28 := of_not_ne (fun hu => k70 hu p20 p27)
    let p29 := fun hu => k508 hu p28
    let p30 := of_not_ne (fun hu => k11 hu p4 p29)
    let p31 := fun hu => k140 p30 hu
    let p32 := fun hu => k339 hu
    let p33 := of_not_ne (fun hu => k82 p31 p32 hu)
    let p34 := fun hu => k263 hu p33
    let p35 := fun hu => k351 p34 a3 a4 hu a0
    let p36 := of_not_ne (fun hu => k89 hu p0 p35)
    let p37 := fun hu => k259 hu p36
    let p38 := fun hu => k294 hu a3
    let p39 := fun hu => k298 hu a4
    let p40 := of_not_ne (fun hu => k64 hu p38 p39)
    let p41 := fun hu => k244 hu p40
    let p42 := fun hu => k98 hu a3
    let p43 := fun hu => k559 hu p41 p42 a4 a5
    let p44 := of_not_ne (fun hu => k13 p43 hu a1)
    let p45 := fun hu => k122 hu p44
    let p46 := of_not_ne (fun hu => k9 a5 p45 hu)
    let p47 := fun hu => k129 p46 hu
    let p48 := of_not_ne (fun hu => k42 p37 hu p47)
    let p49 := fun hu => k257 p48 hu
    let p50 := fun hu => k552 hu
    let p51 := fun hu => k344 hu p50 p34 p41 a4 a1
    let p52 := fun hu => k154 p44 hu
    let p53 := fun hu => k220 hu a4
    let p54 := of_not_ne (fun hu => k28 hu p52 p53)
    let p55 := fun hu => k215 p54 hu
    let p56 := of_not_ne (fun hu => k45 p55 hu p34)
    let p57 := fun hu => k248 hu p56
    let p58 := fun hu => k101 hu p44
    let p59 := of_not_ne (fun hu => k349 a2 p51 p57 p34 p58 a3 a4 hu a0)
    let p60 := fun hu => k199 p59 hu
    let p61 := of_not_ne (fun hu => k51 hu p49 p60)
    let p62 := fun hu => k253 hu p61
    let p63 := fun hu => k200 hu p36
    let p64 := fun hu => k119 hu a3
    let p65 := fun hu => k435 p58 p63 p49 a5 p64 hu a0
    let p66 := of_not_ne (fun hu => k48 p51 p65 hu)
    let p67 := fun hu => k252 hu p66
    k40 p62 p57 p67
  have k561 : c 25 = 1 → c 23 = 1 → c 11 ≠ 0 → c 21 ≠ 2 → c 1 ≠ 1 → c 41 ≠ 0 → c 46 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k119 hu a6
    let p1 := fun hu => k271 a0 hu
    let p2 := fun hu => k552 hu
    let p3 := of_not_ne (fun hu => k53 hu p1 p2)
    let p4 := fun hu => k106 hu p3
    let p5 := of_not_ne (fun hu => k3 p4 a4 hu)
    let p6 := fun hu => k105 p5 hu
    let p7 := fun hu => k347 hu a5 p0 p6
    let p8 := of_not_ne (fun hu => k21 a2 hu p6)
    let p9 := fun hu => k186 p8 hu
    let p10 := fun hu => k264 hu p3
    let p11 := fun hu => k248 hu a1
    let p12 := fun hu => k257 hu a0
    let p13 := of_not_ne (fun hu => k42 hu p12 a3)
    let p14 := fun hu => k259 p13 hu
    let p15 := fun hu => k327 a6 hu
    let p16 := of_not_ne (fun hu => k89 p14 p15 hu)
    let p17 := fun hu => k202 hu p16
    let p18 := fun hu => k348 hu p2 p10 p11 p17
    let p19 := fun hu => k225 hu a6
    let p20 := fun hu => k374 hu p19 p7 p17
    let p21 := of_not_ne (fun hu => k35 p18 p20 hu)
    let p22 := fun hu => k237 p21 hu
    k61 p7 p9 p22
  have k562 : c 11 ≠ 2 → c 12 ≠ 2 → c 23 = 1 → c 11 ≠ 0 → c 41 ≠ 0 → c 46 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k21 a3 hu a0)
    let p1 := fun hu => k225 hu a5
    let p2 := fun hu => k169 hu a5
    let p3 := fun hu => k119 hu a5
    let p4 := fun hu => k347 hu a4 p3 a0
    let p5 := fun hu => k552 hu
    let p6 := fun hu => k186 p0 hu
    let p7 := of_not_ne (fun hu => k61 p4 p6 hu)
    let p8 := fun hu => k237 hu p7
    k372 p0 p1 p2 a4 p4 p5 a2 a1 p8
  have k563 : c 11 = 2 → c 11 ≠ 0 → c 1 ≠ 1 → c 43 = 2 → c 46 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k105 hu a0
    let p1 := of_not_ne (fun hu => k3 hu a2 p0)
    let p2 := fun hu => k169 hu a4
    let p3 := fun hu => k119 hu a4
    let p4 := fun hu => k187 a0 hu
    let p5 := of_not_ne (fun hu => k531 a3 p2 p3 p4 a1 hu)
    k109 p1 p5
  have k564 : c 23 = 1 → c 11 ≠ 2 → c 11 ≠ 0 → c 21 ≠ 2 → c 1 ≠ 1 → c 7 ≠ 2 → c 41 ≠ 0 → c 46 = 1 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k216 hu a0
    let p1 := fun hu => k47 a0 hu
    let p2 := of_not_ne (fun hu => k521 a8 p0 p1 hu)
    let p3 := fun hu => k174 p2 hu
    let p4 := fun hu => k561 hu a0 a2 a3 a4 a6 a7
    let p5 := of_not_ne (fun hu => k562 a1 hu a0 a2 a6 a7)
    let p6 := fun hu => k199 p5 hu
    let p7 := of_not_ne (fun hu => k51 hu p4 p6)
    let p8 := fun hu => k270 p7 hu
    let p9 := fun hu => k552 hu
    let p10 := of_not_ne (fun hu => k53 p8 hu p9)
    let p11 := fun hu => k265 hu p10
    let p12 := fun hu => k253 hu p7
    let p13 := fun hu => k248 hu a0
    let p14 := of_not_ne (fun hu => k40 p12 p13 hu)
    let p15 := fun hu => k252 p14 hu
    k48 p3 p11 p15
  have k565 : c 7 ≠ 2 → c 43 = 2 → c 46 = 1 → c 48 = 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k327 a2 hu
    let p1 := fun hu => k461 hu
    let p2 := fun hu => k560 hu a0 a1 a2 a3 a4
    let p3 := of_not_ne (fun hu => k37 hu p1 p2)
    let p4 := fun hu => k230 hu p3
    let p5 := fun hu => k169 hu a2
    let p6 := fun hu => k167 hu a1
    let p7 := of_not_ne (fun hu => k17 hu p5 p6)
    let p8 := fun hu => k162 p7 hu
    let p9 := fun hu => k119 hu a2
    let p10 := fun hu => k183 hu p3
    let p11 := fun hu => k156 hu p3
    let p12 := of_not_ne (fun hu => k13 p11 hu a0)
    let p13 := fun hu => k101 hu p12
    let p14 := fun hu => k563 hu p10 p13 a1 a2
    let p15 := fun hu => k347 hu p8 p9 p14
    let p16 := of_not_ne (fun hu => k21 p10 hu p14)
    let p17 := fun hu => k186 p16 hu
    let p18 := of_not_ne (fun hu => k61 p15 p17 hu)
    let p19 := fun hu => k237 hu p18
    let p20 := of_not_ne (fun hu => k35 p4 hu p19)
    let p21 := fun hu => k225 hu a2
    let p22 := of_not_ne (fun hu => k374 p20 p21 p15 hu)
    let p23 := fun hu => k202 p22 hu
    let p24 := of_not_ne (fun hu => k89 hu p0 p23)
    let p25 := fun hu => k259 hu p24
    let p26 := fun hu => k233 p20 hu
    let p27 := fun hu => k154 p12 hu
    let p28 := fun hu => k220 hu a3
    let p29 := of_not_ne (fun hu => k28 hu p27 p28)
    let p30 := fun hu => k215 p29 hu
    let p31 := fun hu => k122 hu p12
    let p32 := of_not_ne (fun hu => k9 a4 p31 hu)
    let p33 := fun hu => k129 p32 hu
    let p34 := fun hu => k564 hu p14 p10 p33 p13 a0 p8 a2 a3
    let p35 := of_not_ne (fun hu => k45 p30 p34 hu)
    let p36 := fun hu => k249 hu p35
    let p37 := of_not_ne (fun hu => k40 hu p26 p36)
    let p38 := fun hu => k253 p37 hu
    let p39 := fun hu => k199 p22 hu
    let p40 := of_not_ne (fun hu => k51 p38 hu p39)
    let p41 := fun hu => k257 hu p40
    k42 p25 p41 p33
  have k566 : c 43 = 2 → c 48 = 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k558 hu a1 a2 a3
    let p1 := of_not_ne (fun hu => k84 p0 hu a3)
    let p2 := fun hu => k98 hu p1
    let p3 := fun hu => k294 hu p1
    let p4 := fun hu => k298 hu a1
    let p5 := of_not_ne (fun hu => k64 hu p3 p4)
    let p6 := fun hu => k244 hu p5
    let p7 := of_not_ne (fun hu => k565 hu a0 p1 a1 a2)
    let p8 := fun hu => k123 hu p7
    let p9 := of_not_ne (fun hu => k9 a2 hu p8)
    let p10 := fun hu => k125 p9 hu
    let p11 := of_not_ne (fun hu => k38 p6 p10 hu)
    let p12 := fun hu => k93 hu p11
    let p13 := of_not_ne (fun hu => k2 hu p2 p12)
    let p14 := fun hu => k94 p13 hu
    let p15 := fun hu => k128 p9 hu
    let p16 := of_not_ne (fun hu => k42 p14 p15 hu)
    let p17 := fun hu => k261 p16 hu
    let p18 := fun hu => k461 hu
    let p19 := fun hu => k158 p7 hu
    let p20 := of_not_ne (fun hu => k37 hu p18 p19)
    let p21 := fun hu => k230 hu p20
    let p22 := fun hu => k183 hu p20
    let p23 := fun hu => k131 p9 hu
    let p24 := fun hu => k552 hu
    let p25 := of_not_ne (fun hu => k53 hu p23 p24)
    let p26 := fun hu => k106 hu p25
    let p27 := fun hu => k102 hu p7
    let p28 := of_not_ne (fun hu => k3 p26 hu p27)
    let p29 := fun hu => k110 p28 hu
    let p30 := of_not_ne (fun hu => k505 p17 a0 p21 p22 a3 hu p29 p27)
    let p31 := fun hu => k270 hu p25
    let p32 := fun hu => k258 p16 hu
    let p33 := of_not_ne (fun hu => k51 p31 hu p32)
    k198 p30 p33
  have k567 : c 1 = 1 → c 18 = 0 → c 43 ≠ 2 → c 7 ≠ 0 → c 19 ≠ 0 → c 46 = 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k327 a5 hu
    let p1 := fun hu => k98 hu a5
    let p2 := fun hu => k101 a0 hu
    let p3 := of_not_ne (fun hu => k13 a3 p2 hu)
    let p4 := fun hu => k123 hu p3
    let p5 := of_not_ne (fun hu => k9 a6 hu p4)
    let p6 := fun hu => k125 p5 hu
    let p7 := of_not_ne (fun hu => k38 a4 p6 hu)
    let p8 := fun hu => k93 hu p7
    let p9 := of_not_ne (fun hu => k2 hu p1 p8)
    let p10 := fun hu => k94 p9 hu
    let p11 := fun hu => k128 p5 hu
    let p12 := of_not_ne (fun hu => k42 p10 p11 hu)
    let p13 := fun hu => k261 p12 hu
    let p14 := of_not_ne (fun hu => k89 hu p0 p13)
    let p15 := fun hu => k200 hu p14
    let p16 := fun hu => k107 a0 hu
    let p17 := fun hu => k552 hu
    let p18 := of_not_ne (fun hu => k53 hu p16 p17)
    let p19 := fun hu => k270 hu p18
    let p20 := fun hu => k258 p12 hu
    let p21 := of_not_ne (fun hu => k51 p19 hu p20)
    let p22 := fun hu => k198 hu p21
    let p23 := of_not_ne (fun hu => k23 p15 p22 hu)
    let p24 := fun hu => k6 a0 hu
    let p25 := of_not_ne (fun hu => k495 a5 hu p15 a2 a1 p24)
    k196 p23 p25
  have k568 : c 3 = 1 → c 1 ≠ 1 → c 7 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k131 a0 hu
    let p1 := fun hu => k552 hu
    let p2 := of_not_ne (fun hu => k53 hu p0 p1)
    let p3 := fun hu => k106 hu p2
    let p4 := fun hu => k122 a0 hu
    let p5 := of_not_ne (fun hu => k13 a2 p4 hu)
    let p6 := fun hu => k102 hu p5
    k3 p3 a1 p6
  have k569 : c 26 = 0 → c 25 ≠ 2 → c 21 ≠ 2 → c 1 ≠ 1 → c 17 ≠ 0 → c 11 ≠ 0 → c 42 ≠ 1 → c 49 ≠ 1 → c 15 ≠ 1 → c 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k106 hu a0
    let p1 := of_not_ne (fun hu => k3 p0 a3 hu)
    let p2 := fun hu => k111 p1 hu
    let p3 := of_not_ne (fun hu => k75 hu a6 p2)
    let p4 := fun hu => k320 hu p3
    let p5 := fun hu => k105 p1 hu
    let p6 := fun hu => k347 hu p4 a9 p5
    let p7 := fun hu => k270 hu a0
    let p8 := of_not_ne (fun hu => k51 p7 hu a1)
    let p9 := fun hu => k257 hu p8
    let p10 := of_not_ne (fun hu => k42 hu p9 a2)
    let p11 := fun hu => k259 p10 hu
    let p12 := of_not_ne (fun hu => k89 p11 a7 hu)
    let p13 := fun hu => k202 hu p12
    let p14 := fun hu => k374 hu a8 p6 p13
    let p15 := of_not_ne (fun hu => k21 a5 hu p5)
    let p16 := fun hu => k186 p15 hu
    let p17 := of_not_ne (fun hu => k61 p6 p16 hu)
    let p18 := fun hu => k237 hu p17
    k35 a4 p14 p18
  have k570 : c 25 ≠ 2 → c 21 ≠ 2 → c 1 ≠ 1 → c 17 ≠ 0 → c 11 ≠ 0 → c 24 ≠ 0 → c 42 ≠ 1 → c 49 ≠ 1 → c 15 ≠ 1 → c 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k569 hu a0 a1 a2 a3 a4 a6 a7 a8 a9
    let p1 := fun hu => k552 hu
    let p2 := of_not_ne (fun hu => k53 p0 hu p1)
    let p3 := fun hu => k265 hu p2
    let p4 := of_not_ne (fun hu => k48 a5 p3 hu)
    let p5 := fun hu => k269 p4 hu
    let p6 := of_not_ne (fun hu => k75 hu a6 p5)
    let p7 := fun hu => k109 hu p6
    let p8 := of_not_ne (fun hu => k3 p7 a2 hu)
    let p9 := fun hu => k105 p8 hu
    let p10 := of_not_ne (fun hu => k21 a4 hu p9)
    let p11 := fun hu => k320 hu p6
    let p12 := fun hu => k347 hu p11 a9 p9
    let p13 := fun hu => k271 hu p2
    let p14 := of_not_ne (fun hu => k51 hu p13 a0)
    let p15 := fun hu => k253 hu p14
    let p16 := fun hu => k252 hu p4
    let p17 := of_not_ne (fun hu => k40 p15 hu p16)
    let p18 := fun hu => k233 hu p17
    let p19 := of_not_ne (fun hu => k35 a3 p18 hu)
    let p20 := fun hu => k237 p19 hu
    let p21 := of_not_ne (fun hu => k61 p12 hu p20)
    k186 p10 p21
  have k571 : c 42 = 0 → c 12 ≠ 2 → c 1 ≠ 1 → c 17 ≠ 0 → c 11 ≠ 0 → c 46 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k320 hu a0
    let p1 := fun hu => k119 hu a5
    let p2 := fun hu => k109 hu a0
    let p3 := of_not_ne (fun hu => k3 p2 a2 hu)
    let p4 := fun hu => k105 p3 hu
    let p5 := fun hu => k347 hu p0 p1 p4
    let p6 := of_not_ne (fun hu => k21 a4 hu p4)
    let p7 := fun hu => k186 p6 hu
    let p8 := fun hu => k225 hu a5
    let p9 := fun hu => k374 hu p8 p5 a1
    let p10 := of_not_ne (fun hu => k35 a3 p9 hu)
    let p11 := fun hu => k237 p10 hu
    k61 p5 p7 p11
  have k572 : c 18 = 0 → c 24 ≠ 0 → c 42 ≠ 1 → c 43 ≠ 2 → c 7 ≠ 0 → c 19 ≠ 0 → c 46 = 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k567 hu a0 a3 a4 a5 a6 a7
    let p1 := fun hu => k568 hu p0 a4
    let p2 := of_not_ne (fun hu => k9 a7 p1 hu)
    let p3 := fun hu => k129 p2 hu
    let p4 := fun hu => k230 hu a0
    let p5 := fun hu => k183 hu a0
    let p6 := fun hu => k327 a6 hu
    let p7 := fun hu => k225 hu a6
    let p8 := fun hu => k119 hu a6
    let p9 := of_not_ne (fun hu => k570 hu p3 p0 p4 p5 a1 a2 p6 p7 p8)
    let p10 := fun hu => k199 hu p9
    let p11 := fun hu => k571 hu p10 p0 p4 p5 a6
    let p12 := of_not_ne (fun hu => k75 p11 a2 hu)
    let p13 := fun hu => k111 hu p12
    let p14 := of_not_ne (fun hu => k3 hu p0 p13)
    let p15 := fun hu => k106 p14 hu
    let p16 := fun hu => k269 hu p12
    let p17 := of_not_ne (fun hu => k48 a1 hu p16)
    let p18 := fun hu => k265 p17 hu
    let p19 := fun hu => k552 hu
    k53 p15 p18 p19
  have k573 : c 48 = 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k558 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => k84 p0 hu a2)
    let p2 := fun hu => k327 p1 hu
    let p3 := fun hu => k330 hu
    let p4 := fun hu => k148 hu p1
    let p5 := fun hu => k152 hu a0
    let p6 := of_not_ne (fun hu => k12 hu p4 p5)
    let p7 := fun hu => k144 p6 hu
    let p8 := fun hu => k566 hu a0 a1 a2
    let p9 := of_not_ne (fun hu => k79 p7 hu p8)
    let p10 := fun hu => k178 hu p9
    let p11 := fun hu => k182 hu a0
    let p12 := of_not_ne (fun hu => k19 hu p10 p11)
    let p13 := fun hu => k174 p12 hu
    let p14 := fun hu => k324 hu p9
    let p15 := fun hu => k294 hu p1
    let p16 := fun hu => k298 hu a0
    let p17 := of_not_ne (fun hu => k64 hu p15 p16)
    let p18 := fun hu => k244 hu p17
    let p19 := fun hu => k98 hu p1
    let p20 := fun hu => k559 hu p18 p19 a0 a1
    let p21 := fun hu => k572 hu p13 p14 p8 p20 p18 p1 a1
    let p22 := fun hu => k461 hu
    let p23 := of_not_ne (fun hu => k37 p21 p22 hu)
    let p24 := fun hu => k241 p23 hu
    let p25 := of_not_ne (fun hu => k57 p3 hu p24)
    let p26 := fun hu => k136 hu p25
    let p27 := fun hu => k335 hu
    let p28 := fun hu => k340 hu
    let p29 := fun hu => k243 p23 hu
    let p30 := of_not_ne (fun hu => k85 hu p28 p29)
    let p31 := fun hu => k210 hu p30
    let p32 := fun hu => k329 hu
    let p33 := fun hu => k239 p23 hu
    let p34 := of_not_ne (fun hu => k44 p32 hu p33)
    let p35 := fun hu => k203 hu p34
    let p36 := of_not_ne (fun hu => k27 p31 p35 hu)
    let p37 := fun hu => k209 p36 hu
    let p38 := of_not_ne (fun hu => k65 hu p27 p37)
    let p39 := fun hu => k299 p38 hu
    let p40 := fun hu => k451 a1 hu
    let p41 := of_not_ne (fun hu => k90 p39 hu p40)
    let p42 := fun hu => k318 hu p41
    let p43 := fun hu => k291 hu p41
    let p44 := fun hu => k207 p36 hu
    let p45 := of_not_ne (fun hu => k59 hu p43 p44)
    let p46 := fun hu => k287 hu p45
    let p47 := fun hu => k334 hu
    let p48 := of_not_ne (fun hu => k58 p46 p47 hu)
    let p49 := fun hu => k290 p48 hu
    let p50 := of_not_ne (fun hu => k70 hu p42 p49)
    let p51 := fun hu => k508 hu p50
    let p52 := of_not_ne (fun hu => k11 hu p26 p51)
    let p53 := fun hu => k140 p52 hu
    let p54 := fun hu => k339 hu
    let p55 := of_not_ne (fun hu => k82 p53 p54 hu)
    let p56 := fun hu => k263 hu p55
    let p57 := fun hu => k351 p56 p1 a0 hu p23
    let p58 := of_not_ne (fun hu => k89 hu p2 p57)
    let p59 := fun hu => k259 hu p58
    let p60 := fun hu => k158 hu p23
    let p61 := of_not_ne (fun hu => k13 p20 hu p60)
    let p62 := fun hu => k122 hu p61
    let p63 := of_not_ne (fun hu => k9 a1 p62 hu)
    let p64 := fun hu => k129 p63 hu
    let p65 := of_not_ne (fun hu => k42 p59 hu p64)
    let p66 := fun hu => k257 p65 hu
    let p67 := fun hu => k552 hu
    let p68 := fun hu => k171 p12 hu
    let p69 := of_not_ne (fun hu => k45 p68 hu p56)
    let p70 := fun hu => k248 hu p69
    let p71 := fun hu => k101 hu p61
    let p72 := fun hu => k225 hu p1
    let p73 := fun hu => k119 hu p1
    let p74 := of_not_ne (fun hu => k350 p67 p14 p13 p70 p71 p72 p73 hu p23)
    let p75 := fun hu => k199 p74 hu
    let p76 := of_not_ne (fun hu => k51 hu p66 p75)
    let p77 := fun hu => k253 hu p76
    let p78 := fun hu => k200 hu p58
    let p79 := fun hu => k435 p71 p78 p66 a1 p73 hu p23
    let p80 := of_not_ne (fun hu => k48 p13 p79 hu)
    let p81 := fun hu => k252 hu p80
    k40 p77 p70 p81
  have k574 : c 24 = 2 → c 10 ≠ 1 → c 20 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k176 hu a0
    let p1 := of_not_ne (fun hu => k19 hu a1 p0)
    let p2 := fun hu => k171 p1 hu
    let p3 := fun hu => k252 hu a0
    let p4 := of_not_ne (fun hu => k40 a2 hu p3)
    let p5 := fun hu => k248 p4 hu
    k45 p2 p5 a3
  have k575 : c 24 = 0 → c 24 ≠ 1 → c 33 ≠ 0 → c 1 ≠ 1 → c 2 ≠ 1 → c 11 ≠ 2 → c 48 ≠ 2 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k267 a0 hu
    let p1 := fun hu => k388 hu a3 p0 a5
    let p2 := fun hu => k551 a6 hu
    let p3 := fun hu => k174 hu a0
    let p4 := fun hu => k389 hu a1 p2 p3 a6 a7 a5
    let p5 := fun hu => k357 hu p1 p4 a5
    let p6 := of_not_ne (fun hu => k7 p4 a4 hu)
    let p7 := fun hu => k114 p6 hu
    k61 a2 p5 p7
  have k576 : c 12 = 2 → c 42 ≠ 1 → c 25 ≠ 2 → c 1 ≠ 1 → c 46 = 1 → c 18 = 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k327 a4 hu
    let p2 := fun hu => k202 a0 hu
    let p3 := of_not_ne (fun hu => k89 hu p1 p2)
    let p4 := fun hu => k259 hu p3
    let p5 := fun hu => k573 hu a6 a7
    let p6 := fun hu => k158 hu a5
    let p7 := of_not_ne (fun hu => k426 a6 a2 p4 a4 hu p5 p6)
    let p8 := fun hu => k265 hu p7
    let p9 := fun hu => k225 hu a4
    let p10 := fun hu => k196 a0 hu
    let p11 := fun hu => k25 hu a0
    let p12 := fun hu => k456 hu p9 p10 p11
    let p13 := fun hu => k119 hu a4
    let p14 := fun hu => k184 hu a5
    let p15 := fun hu => k575 hu p8 p12 a3 p13 p14 p5 a7
    let p16 := of_not_ne (fun hu => k48 p15 p8 hu)
    let p17 := fun hu => k269 p16 hu
    let p18 := of_not_ne (fun hu => k75 hu a1 p17)
    let p19 := fun hu => k148 hu a4
    let p20 := of_not_ne (fun hu => k385 p18 p19 p8 hu p5)
    let p21 := fun hu => k20 p20 hu
    let p22 := fun hu => k424 hu a6 a4 p5 p6
    let p23 := of_not_ne (fun hu => k42 p4 hu p22)
    let p24 := fun hu => k257 p23 hu
    let p25 := of_not_ne (fun hu => k51 hu p24 a2)
    let p26 := fun hu => k253 hu p25
    let p27 := of_not_ne (fun hu => k574 p16 p21 p26 hu)
    let p28 := fun hu => k263 p27 hu
    let p29 := of_not_ne (fun hu => k82 hu p0 p28)
    let p30 := fun hu => k140 hu p29
    let p31 := fun hu => k330 hu
    let p32 := fun hu => k241 a5 hu
    let p33 := of_not_ne (fun hu => k57 p31 hu p32)
    let p34 := fun hu => k136 hu p33
    let p35 := fun hu => k335 hu
    let p36 := fun hu => k340 hu
    let p37 := fun hu => k243 a5 hu
    let p38 := of_not_ne (fun hu => k85 hu p36 p37)
    let p39 := fun hu => k210 hu p38
    let p40 := fun hu => k329 hu
    let p41 := fun hu => k239 a5 hu
    let p42 := of_not_ne (fun hu => k44 p40 hu p41)
    let p43 := fun hu => k203 hu p42
    let p44 := of_not_ne (fun hu => k27 p39 p43 hu)
    let p45 := fun hu => k209 p44 hu
    let p46 := of_not_ne (fun hu => k65 hu p35 p45)
    let p47 := fun hu => k299 p46 hu
    let p48 := fun hu => k451 a6 hu
    let p49 := of_not_ne (fun hu => k90 p47 hu p48)
    let p50 := fun hu => k318 hu p49
    let p51 := fun hu => k291 hu p49
    let p52 := fun hu => k207 p44 hu
    let p53 := of_not_ne (fun hu => k59 hu p51 p52)
    let p54 := fun hu => k287 hu p53
    let p55 := fun hu => k334 hu
    let p56 := of_not_ne (fun hu => k58 p54 p55 hu)
    let p57 := fun hu => k290 p56 hu
    let p58 := of_not_ne (fun hu => k70 hu p50 p57)
    let p59 := fun hu => k508 hu p58
    k11 p30 p34 p59
  have k577 : c 12 ≠ 2 → c 25 ≠ 2 → c 21 ≠ 2 → c 18 = 2 → c 48 ≠ 2 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k551 a4 hu
    let p1 := fun hu => k375 p0 hu a4 a5 a0 a3
    let p2 := fun hu => k330 hu
    let p3 := fun hu => k241 a3 hu
    let p4 := of_not_ne (fun hu => k57 p2 hu p3)
    let p5 := fun hu => k136 hu p4
    let p6 := fun hu => k335 hu
    let p7 := fun hu => k340 hu
    let p8 := fun hu => k243 a3 hu
    let p9 := of_not_ne (fun hu => k85 hu p7 p8)
    let p10 := fun hu => k210 hu p9
    let p11 := fun hu => k329 hu
    let p12 := fun hu => k239 a3 hu
    let p13 := of_not_ne (fun hu => k44 p11 hu p12)
    let p14 := fun hu => k203 hu p13
    let p15 := of_not_ne (fun hu => k27 p10 p14 hu)
    let p16 := fun hu => k209 p15 hu
    let p17 := of_not_ne (fun hu => k65 hu p6 p16)
    let p18 := fun hu => k299 p17 hu
    let p19 := fun hu => k455 hu
    let p20 := of_not_ne (fun hu => k90 p18 hu p19)
    let p21 := fun hu => k318 hu p20
    let p22 := fun hu => k291 hu p20
    let p23 := fun hu => k207 p15 hu
    let p24 := of_not_ne (fun hu => k59 hu p22 p23)
    let p25 := fun hu => k287 hu p24
    let p26 := fun hu => k334 hu
    let p27 := of_not_ne (fun hu => k58 p25 p26 hu)
    let p28 := fun hu => k290 p27 hu
    let p29 := of_not_ne (fun hu => k70 hu p21 p28)
    let p30 := fun hu => k508 hu p29
    let p31 := of_not_ne (fun hu => k11 hu p5 p30)
    let p32 := fun hu => k140 p31 hu
    let p33 := fun hu => k339 hu
    let p34 := of_not_ne (fun hu => k82 p32 p33 hu)
    let p35 := fun hu => k263 hu p34
    let p36 := of_not_ne (fun hu => k45 hu p1 p35)
    let p37 := fun hu => k247 hu p36
    let p38 := fun hu => k171 hu p36
    let p39 := fun hu => k384 hu p37 p38 a5 a2 a0 a3
    let p40 := fun hu => k231 hu a3
    let p41 := of_not_ne (fun hu => k35 hu p39 p40)
    let p42 := fun hu => k184 hu a3
    let p43 := of_not_ne (fun hu => k393 p0 hu p41 p38 a4 a5 a0 p42)
    let p44 := fun hu => k270 hu p43
    let p45 := fun hu => k194 hu p41
    let p46 := of_not_ne (fun hu => k23 p45 hu a0)
    let p47 := fun hu => k198 p46 hu
    k51 p44 p47 a1
  have k578 : c 25 ≠ 2 → c 43 ≠ 2 → c 1 ≠ 1 → c 46 = 1 → c 18 = 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k573 hu a5 a6
    let p1 := fun hu => k158 hu a4
    let p2 := fun hu => k424 hu a5 a3 p0 p1
    let p3 := of_not_ne (fun hu => k577 hu a0 p2 a4 p0 a6)
    let p4 := of_not_ne (fun hu => k576 p3 hu a0 a2 a3 a4 a5 a6)
    let p5 := fun hu => k321 hu p4
    let p6 := fun hu => k76 hu p4
    let p7 := fun hu => k169 hu a3
    let p8 := fun hu => k395 hu a1 p6 p7
    let p9 := of_not_ne (fun hu => k71 hu p5 p8)
    let p10 := fun hu => k115 hu p9
    let p11 := fun hu => k119 hu a3
    let p12 := of_not_ne (fun hu => k7 p10 p11 hu)
    let p13 := fun hu => k225 hu a3
    let p14 := fun hu => k231 hu a4
    let p15 := fun hu => k25 hu p3
    let p16 := fun hu => k456 hu p13 p14 p15
    let p17 := fun hu => k184 hu a4
    let p18 := fun hu => k357 hu p5 p10 p17
    let p19 := of_not_ne (fun hu => k61 p16 p18 hu)
    k114 p12 p19
  have k579 : c 25 = 2 → c 21 ≠ 2 → c 18 = 2 → c 48 ≠ 2 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k272 a0 hu
    let p1 := fun hu => k199 hu a0
    let p2 := fun hu => k375 p0 hu a3 a4 p1 a2
    let p3 := fun hu => k330 hu
    let p4 := fun hu => k241 a2 hu
    let p5 := of_not_ne (fun hu => k57 p3 hu p4)
    let p6 := fun hu => k136 hu p5
    let p7 := fun hu => k335 hu
    let p8 := fun hu => k340 hu
    let p9 := fun hu => k243 a2 hu
    let p10 := of_not_ne (fun hu => k85 hu p8 p9)
    let p11 := fun hu => k210 hu p10
    let p12 := fun hu => k329 hu
    let p13 := fun hu => k239 a2 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k203 hu p14
    let p16 := of_not_ne (fun hu => k27 p11 p15 hu)
    let p17 := fun hu => k209 p16 hu
    let p18 := of_not_ne (fun hu => k65 hu p7 p17)
    let p19 := fun hu => k299 p18 hu
    let p20 := fun hu => k452 a0 hu
    let p21 := of_not_ne (fun hu => k90 p19 hu p20)
    let p22 := fun hu => k318 hu p21
    let p23 := fun hu => k291 hu p21
    let p24 := fun hu => k207 p16 hu
    let p25 := of_not_ne (fun hu => k59 hu p23 p24)
    let p26 := fun hu => k287 hu p25
    let p27 := fun hu => k334 hu
    let p28 := of_not_ne (fun hu => k58 p26 p27 hu)
    let p29 := fun hu => k290 p28 hu
    let p30 := of_not_ne (fun hu => k70 hu p22 p29)
    let p31 := fun hu => k508 hu p30
    let p32 := of_not_ne (fun hu => k11 hu p6 p31)
    let p33 := fun hu => k140 p32 hu
    let p34 := fun hu => k339 hu
    let p35 := of_not_ne (fun hu => k82 p33 p34 hu)
    let p36 := fun hu => k263 hu p35
    let p37 := of_not_ne (fun hu => k45 hu p2 p36)
    let p38 := fun hu => k247 hu p37
    let p39 := fun hu => k171 hu p37
    let p40 := fun hu => k392 a0 hu p38 p39 a3 a4 p1 a2
    let p41 := fun hu => k384 hu p38 p39 a4 a1 p1 a2
    let p42 := fun hu => k231 hu a2
    k35 p40 p41 p42
  have k580 : c 46 = 1 → c 18 = 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k330 hu
    let p1 := fun hu => k241 a1 hu
    let p2 := of_not_ne (fun hu => k57 p0 hu p1)
    let p3 := fun hu => k136 hu p2
    let p4 := fun hu => k335 hu
    let p5 := fun hu => k340 hu
    let p6 := fun hu => k243 a1 hu
    let p7 := of_not_ne (fun hu => k85 hu p5 p6)
    let p8 := fun hu => k210 hu p7
    let p9 := fun hu => k329 hu
    let p10 := fun hu => k239 a1 hu
    let p11 := of_not_ne (fun hu => k44 p9 hu p10)
    let p12 := fun hu => k203 hu p11
    let p13 := of_not_ne (fun hu => k27 p8 p12 hu)
    let p14 := fun hu => k209 p13 hu
    let p15 := of_not_ne (fun hu => k65 hu p4 p14)
    let p16 := fun hu => k299 p15 hu
    let p17 := fun hu => k451 a2 hu
    let p18 := of_not_ne (fun hu => k90 p16 hu p17)
    let p19 := fun hu => k318 hu p18
    let p20 := fun hu => k291 hu p18
    let p21 := fun hu => k207 p13 hu
    let p22 := of_not_ne (fun hu => k59 hu p20 p21)
    let p23 := fun hu => k287 hu p22
    let p24 := fun hu => k334 hu
    let p25 := of_not_ne (fun hu => k58 p23 p24 hu)
    let p26 := fun hu => k290 p25 hu
    let p27 := of_not_ne (fun hu => k70 hu p19 p26)
    let p28 := fun hu => k508 hu p27
    let p29 := of_not_ne (fun hu => k11 hu p3 p28)
    let p30 := fun hu => k140 p29 hu
    let p31 := fun hu => k339 hu
    let p32 := fun hu => k573 hu a2 a3
    let p33 := fun hu => k158 hu a1
    let p34 := fun hu => k424 hu a2 a0 p32 p33
    let p35 := fun hu => k579 hu p34 a1 p32 a3
    let p36 := fun hu => k327 a0 hu
    let p37 := of_not_ne (fun hu => k577 hu p35 p34 a1 p32 a3)
    let p38 := fun hu => k202 p37 hu
    let p39 := of_not_ne (fun hu => k89 hu p36 p38)
    let p40 := fun hu => k259 hu p39
    let p41 := of_not_ne (fun hu => k426 a2 p35 p40 a0 hu p32 p33)
    let p42 := fun hu => k265 hu p41
    let p43 := fun hu => k225 hu a0
    let p44 := fun hu => k231 hu a1
    let p45 := fun hu => k25 hu p37
    let p46 := fun hu => k456 hu p43 p44 p45
    let p47 := fun hu => k107 hu p41
    let p48 := fun hu => k119 hu a0
    let p49 := fun hu => k184 hu a1
    let p50 := fun hu => k575 hu p42 p46 p47 p48 p49 p32 a3
    let p51 := of_not_ne (fun hu => k48 p50 p42 hu)
    let p52 := of_not_ne (fun hu => k578 p35 hu p47 a0 a1 a2 a3)
    let p53 := fun hu => k148 hu a0
    let p54 := of_not_ne (fun hu => k387 p52 p53 hu p32)
    let p55 := fun hu => k20 p54 hu
    let p56 := of_not_ne (fun hu => k42 p40 hu p34)
    let p57 := fun hu => k257 p56 hu
    let p58 := of_not_ne (fun hu => k51 hu p57 p35)
    let p59 := fun hu => k253 hu p58
    let p60 := of_not_ne (fun hu => k574 p51 p55 p59 hu)
    let p61 := fun hu => k263 p60 hu
    k82 p30 p31 p61
  have k581 : c 10 = 0 → c 46 = 0 → c 18 = 2 → c 48 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k174 a0 hu
    let p1 := fun hu => k118 hu a1
    let p2 := fun hu => k551 a3 hu
    let p3 := fun hu => k171 a0 hu
    let p4 := fun hu => k330 hu
    let p5 := fun hu => k241 a2 hu
    let p6 := of_not_ne (fun hu => k57 p4 hu p5)
    let p7 := fun hu => k136 hu p6
    let p8 := fun hu => k335 hu
    let p9 := fun hu => k340 hu
    let p10 := fun hu => k243 a2 hu
    let p11 := of_not_ne (fun hu => k85 hu p9 p10)
    let p12 := fun hu => k210 hu p11
    let p13 := fun hu => k329 hu
    let p14 := fun hu => k239 a2 hu
    let p15 := of_not_ne (fun hu => k44 p13 hu p14)
    let p16 := fun hu => k203 hu p15
    let p17 := of_not_ne (fun hu => k27 p12 p16 hu)
    let p18 := fun hu => k209 p17 hu
    let p19 := of_not_ne (fun hu => k65 hu p8 p18)
    let p20 := fun hu => k299 p19 hu
    let p21 := fun hu => k455 hu
    let p22 := of_not_ne (fun hu => k90 p20 hu p21)
    let p23 := fun hu => k318 hu p22
    let p24 := fun hu => k291 hu p22
    let p25 := fun hu => k207 p17 hu
    let p26 := of_not_ne (fun hu => k59 hu p24 p25)
    let p27 := fun hu => k287 hu p26
    let p28 := fun hu => k334 hu
    let p29 := of_not_ne (fun hu => k58 p27 p28 hu)
    let p30 := fun hu => k290 p29 hu
    let p31 := of_not_ne (fun hu => k70 hu p23 p30)
    let p32 := fun hu => k508 hu p31
    let p33 := of_not_ne (fun hu => k11 hu p7 p32)
    let p34 := fun hu => k140 p33 hu
    let p35 := fun hu => k339 hu
    let p36 := of_not_ne (fun hu => k82 p34 p35 hu)
    let p37 := fun hu => k263 hu p36
    let p38 := of_not_ne (fun hu => k45 p3 hu p37)
    let p39 := of_not_ne (fun hu => k369 a1 p1 p2 p38 a3 hu a2)
    let p40 := fun hu => k25 hu p39
    let p41 := fun hu => k377 p38 a3 hu a2
    let p42 := of_not_ne (fun hu => k408 a1 p40 hu p41)
    let p43 := fun hu => k222 p42 hu
    let p44 := fun hu => k168 hu a1
    let p45 := fun hu => k147 hu a1
    let p46 := fun hu => k180 a0 hu
    let p47 := of_not_ne (fun hu => k86 p46 hu a3)
    let p48 := fun hu => k151 hu p47
    let p49 := of_not_ne (fun hu => k12 p45 p48 hu)
    let p50 := fun hu => k146 p49 hu
    let p51 := fun hu => k177 a0 hu
    let p52 := of_not_ne (fun hu => k79 p51 hu p50)
    let p53 := fun hu => k324 hu p52
    let p54 := fun hu => k429 hu p44 p50 p53
    let p55 := fun hu => k367 hu p43 p54 p1
    let p56 := fun hu => k184 hu a2
    let p57 := of_not_ne (fun hu => k21 p55 hu p56)
    let p58 := fun hu => k189 p57 hu
    let p59 := of_not_ne (fun hu => k71 hu p58 p54)
    let p60 := fun hu => k320 p59 hu
    let p61 := of_not_ne (fun hu => k75 p60 p53 hu)
    let p62 := fun hu => k269 hu p61
    let p63 := of_not_ne (fun hu => k48 p0 hu p62)
    let p64 := of_not_ne (fun hu => k428 p59 hu p1 p53 p56)
    let p65 := fun hu => k106 p64 hu
    let p66 := of_not_ne (fun hu => k53 p65 hu p2)
    k265 p63 p66
  have k582 : c 24 = 1 → c 43 ≠ 2 → c 33 ≠ 1 → c 9 ≠ 0 → c 2 ≠ 0 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k268 a0 hu
    let p1 := fun hu => k429 hu a3 a1 p0
    let p2 := fun hu => k367 hu a2 p1 a4
    let p3 := of_not_ne (fun hu => k21 p2 hu a5)
    let p4 := fun hu => k265 a0 hu
    let p5 := fun hu => k520 a0 hu
    let p6 := of_not_ne (fun hu => k53 hu p4 p5)
    let p7 := fun hu => k106 hu p6
    let p8 := fun hu => k428 hu p7 a4 p0 a5
    let p9 := of_not_ne (fun hu => k71 p8 hu p1)
    k189 p3 p9
  have k583 : c 25 = 0 → c 21 ≠ 1 → c 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k270 a0 hu
    let p1 := fun hu => k552 hu
    let p2 := of_not_ne (fun hu => k53 p0 hu p1)
    let p3 := fun hu => k131 hu p2
    let p4 := fun hu => k256 hu a0
    let p5 := of_not_ne (fun hu => k42 p4 a1 hu)
    let p6 := fun hu => k129 hu p5
    k9 a2 p3 p6
  have k584 : c 24 ≠ 1 → c 25 = 1 → c 10 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k552 hu
    let p1 := fun hu => k406 hu a0 a2 a3
    k400 a1 p0 p1 a0
  have k585 : c 12 = 2 → c 10 ≠ 0 → c 46 = 0 → c 23 ≠ 2 → c 11 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k326 a2 hu
    let p1 := fun hu => k202 a0 hu
    let p2 := of_not_ne (fun hu => k89 p0 hu p1)
    let p3 := fun hu => k260 hu p2
    let p4 := fun hu => k583 hu p3 a5
    let p5 := fun hu => k199 a0 hu
    let p6 := of_not_ne (fun hu => k51 p4 hu p5)
    let p7 := of_not_ne (fun hu => k584 hu p6 a1 a3)
    let p8 := fun hu => k175 hu p7
    let p9 := of_not_ne (fun hu => k19 a1 p8 hu)
    let p10 := fun hu => k25 hu a0
    let p11 := of_not_ne (fun hu => k408 a2 p10 hu p1)
    let p12 := fun hu => k222 p11 hu
    let p13 := fun hu => k168 hu a2
    let p14 := fun hu => k118 hu a2
    let p15 := of_not_ne (fun hu => k582 p7 hu p12 p13 p14 a4)
    k179 p9 p15
  have k586 : c 18 = 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k580 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => k84 hu p0 a2)
    let p2 := fun hu => k118 hu p1
    let p3 := fun hu => k552 hu
    let p4 := fun hu => k573 hu a1 a2
    let p5 := fun hu => k581 hu p1 a0 p4
    let p6 := fun hu => k330 hu
    let p7 := fun hu => k241 a0 hu
    let p8 := of_not_ne (fun hu => k57 p6 hu p7)
    let p9 := fun hu => k136 hu p8
    let p10 := fun hu => k335 hu
    let p11 := fun hu => k340 hu
    let p12 := fun hu => k243 a0 hu
    let p13 := of_not_ne (fun hu => k85 hu p11 p12)
    let p14 := fun hu => k210 hu p13
    let p15 := fun hu => k329 hu
    let p16 := fun hu => k239 a0 hu
    let p17 := of_not_ne (fun hu => k44 p15 hu p16)
    let p18 := fun hu => k203 hu p17
    let p19 := of_not_ne (fun hu => k27 p14 p18 hu)
    let p20 := fun hu => k209 p19 hu
    let p21 := of_not_ne (fun hu => k65 hu p10 p20)
    let p22 := fun hu => k299 p21 hu
    let p23 := fun hu => k451 a1 hu
    let p24 := of_not_ne (fun hu => k90 p22 hu p23)
    let p25 := fun hu => k318 hu p24
    let p26 := fun hu => k291 hu p24
    let p27 := fun hu => k207 p19 hu
    let p28 := of_not_ne (fun hu => k59 hu p26 p27)
    let p29 := fun hu => k287 hu p28
    let p30 := fun hu => k334 hu
    let p31 := of_not_ne (fun hu => k58 p29 p30 hu)
    let p32 := fun hu => k290 p31 hu
    let p33 := of_not_ne (fun hu => k70 hu p25 p32)
    let p34 := fun hu => k508 hu p33
    let p35 := of_not_ne (fun hu => k11 hu p9 p34)
    let p36 := fun hu => k140 p35 hu
    let p37 := fun hu => k339 hu
    let p38 := of_not_ne (fun hu => k82 p36 p37 hu)
    let p39 := fun hu => k263 hu p38
    let p40 := fun hu => k184 hu a0
    let p41 := fun hu => k585 hu p5 p1 p39 p40 a1
    let p42 := fun hu => k369 p1 p2 p3 hu p4 p41 a0
    let p43 := of_not_ne (fun hu => k45 hu p42 p39)
    let p44 := fun hu => k247 hu p43
    let p45 := fun hu => k383 a1 hu a0 p44 p5 a2 p41
    let p46 := fun hu => k231 hu a0
    let p47 := of_not_ne (fun hu => k35 hu p45 p46)
    let p48 := fun hu => k194 hu p47
    let p49 := of_not_ne (fun hu => k23 p48 hu p41)
    let p50 := fun hu => k192 p49 hu
    let p51 := fun hu => k392 hu p47 p44 p5 p4 a2 p41 a0
    let p52 := of_not_ne (fun hu => k577 p41 p51 hu a0 p4 a2)
    let p53 := fun hu => k261 p52 hu
    k408 p1 p48 p50 p53
  have k587 : c 23 ≠ 2 → c 10 ≠ 0 → c 46 = 0 → c 33 ≠ 1 → c 11 ≠ 2 → c 25 = 1 → c 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k584 hu a5 a1 a0)
    let p1 := of_not_ne (fun hu => k45 a6 hu a0)
    let p2 := fun hu => k172 hu p1
    let p3 := of_not_ne (fun hu => k19 a1 p2 hu)
    let p4 := fun hu => k179 p3 hu
    let p5 := fun hu => k168 hu a2
    let p6 := fun hu => k118 hu a2
    k582 p0 p4 a3 p5 p6 a4
  have k588 : c 10 ≠ 0 → c 46 = 0 → c 14 ≠ 1 → c 33 ≠ 1 → c 11 ≠ 2 → c 25 = 1 → c 23 ≠ 0 → c 48 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k587 hu a0 a1 a3 a4 a5 a6)
    let p1 := fun hu => k217 hu p0
    let p2 := of_not_ne (fun hu => k28 hu a2 p1)
    let p3 := fun hu => k218 p2 hu
    let p4 := fun hu => k173 hu p0
    let p5 := of_not_ne (fun hu => k19 a0 hu p4)
    let p6 := fun hu => k181 p5 hu
    k86 p3 p6 a7
  have k589 : c 46 = 0 → c 14 ≠ 1 → c 41 ≠ 1 → c 33 ≠ 1 → c 11 ≠ 2 → c 25 = 1 → c 23 ≠ 0 → c 48 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k271 a5 hu
    let p1 := fun hu => k551 a7 hu
    let p2 := of_not_ne (fun hu => k53 hu p0 p1)
    let p3 := fun hu => k106 hu p2
    let p4 := fun hu => k118 hu a0
    let p5 := of_not_ne (fun hu => k588 hu a0 a1 a3 a4 a5 a6 a7)
    let p6 := fun hu => k177 p5 hu
    let p7 := fun hu => k147 hu a0
    let p8 := fun hu => k180 p5 hu
    let p9 := of_not_ne (fun hu => k86 p8 hu a7)
    let p10 := fun hu => k151 hu p9
    let p11 := of_not_ne (fun hu => k12 p7 p10 hu)
    let p12 := fun hu => k146 p11 hu
    let p13 := of_not_ne (fun hu => k79 p6 hu p12)
    let p14 := fun hu => k324 hu p13
    let p15 := fun hu => k428 hu p3 p4 p14 a4
    let p16 := fun hu => k168 hu a0
    let p17 := fun hu => k429 hu p16 p12 p14
    k71 p15 a2 p17
  have k590 : c 11 ≠ 2 → c 25 = 1 → c 25 ≠ 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k586 hu a3 a4
    let p2 := of_not_ne (fun hu => k37 hu p0 p1)
    let p3 := fun hu => k156 hu p2
    let p4 := fun hu => k271 a1 hu
    let p5 := fun hu => k552 hu
    let p6 := of_not_ne (fun hu => k53 hu p4 p5)
    let p7 := fun hu => k106 hu p6
    let p8 := fun hu => k183 hu p2
    let p9 := of_not_ne (fun hu => k21 p8 hu a0)
    let p10 := fun hu => k104 hu p9
    let p11 := of_not_ne (fun hu => k3 p7 p10 hu)
    let p12 := fun hu => k102 p11 hu
    let p13 := of_not_ne (fun hu => k13 p3 hu p12)
    let p14 := fun hu => k154 p13 hu
    let p15 := fun hu => k568 hu p10 p3
    let p16 := of_not_ne (fun hu => k9 a3 p15 hu)
    let p17 := fun hu => k129 p16 hu
    let p18 := fun hu => k230 hu p2
    let p19 := fun hu => k189 p9 hu
    let p20 := fun hu => k186 p9 hu
    let p21 := fun hu => k339 hu
    let p22 := fun hu => k242 p2 hu
    let p23 := fun hu => k340 hu
    let p24 := of_not_ne (fun hu => k85 p22 p23 hu)
    let p25 := fun hu => k211 hu p24
    let p26 := fun hu => k467 hu p25
    let p27 := of_not_ne (fun hu => k473 hu p26)
    let p28 := fun hu => k141 p27 hu
    let p29 := of_not_ne (fun hu => k82 hu p21 p28)
    let p30 := fun hu => k262 hu p29
    let p31 := fun hu => k573 hu a3 a4
    let p32 := fun hu => k589 hu p14 p19 p20 a0 a1 p30 p31
    let p33 := of_not_ne (fun hu => k84 p32 hu a4)
    let p34 := fun hu => k327 p33 hu
    let p35 := fun hu => k225 hu p33
    let p36 := fun hu => k119 hu p33
    let p37 := of_not_ne (fun hu => k569 p6 a2 p17 p10 p18 p8 hu p34 p35 p36)
    let p38 := fun hu => k268 hu p37
    let p39 := of_not_ne (fun hu => k400 a1 p5 hu p38)
    let p40 := fun hu => k324 p37 hu
    let p41 := fun hu => k169 hu p33
    let p42 := fun hu => k198 hu a1
    let p43 := fun hu => k257 hu a1
    let p44 := of_not_ne (fun hu => k42 hu p43 p17)
    let p45 := fun hu => k259 p44 hu
    let p46 := of_not_ne (fun hu => k89 p45 p34 hu)
    let p47 := fun hu => k202 hu p46
    let p48 := of_not_ne (fun hu => k23 hu p42 p47)
    let p49 := fun hu => k191 p48 hu
    let p50 := of_not_ne (fun hu => k31 p49 p35 hu)
    let p51 := fun hu => k223 p50 hu
    let p52 := fun hu => k76 hu p37
    let p53 := fun hu => k531 hu p41 p36 p51 p8 p52
    let p54 := of_not_ne (fun hu => k79 hu p40 p53)
    let p55 := fun hu => k177 hu p54
    let p56 := of_not_ne (fun hu => k406 p39 p38 p55 hu)
    let p57 := fun hu => k217 hu p56
    let p58 := of_not_ne (fun hu => k28 hu p14 p57)
    let p59 := fun hu => k264 hu p6
    let p60 := of_not_ne (fun hu => k48 p59 p38 hu)
    let p61 := fun hu => k176 hu p60
    let p62 := of_not_ne (fun hu => k19 p55 hu p61)
    let p63 := fun hu => k181 p62 hu
    let p64 := of_not_ne (fun hu => k86 hu p63 p31)
    k218 p58 p64
  have k591 : c 10 ≠ 0 → c 46 = 1 → c 1 = 1 → c 24 ≠ 0 → c 18 = 0 → c 48 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k148 hu a1
    let p1 := fun hu => k387 hu p0 a0 a5
    let p2 := fun hu => k156 hu a4
    let p3 := of_not_ne (fun hu => k567 a2 a4 p1 p2 hu a1 a6)
    let p4 := fun hu => k39 p3 hu
    let p5 := fun hu => k101 a2 hu
    let p6 := of_not_ne (fun hu => k13 p2 p5 hu)
    let p7 := fun hu => k155 p6 hu
    let p8 := fun hu => k244 p3 hu
    let p9 := fun hu => k499 hu p4 p7 p8
    let p10 := of_not_ne (fun hu => k86 hu p9 a5)
    let p11 := fun hu => k339 hu
    let p12 := fun hu => k242 a4 hu
    let p13 := fun hu => k340 hu
    let p14 := of_not_ne (fun hu => k85 p12 p13 hu)
    let p15 := fun hu => k211 hu p14
    let p16 := fun hu => k467 hu p15
    let p17 := of_not_ne (fun hu => k473 hu p16)
    let p18 := fun hu => k141 p17 hu
    let p19 := of_not_ne (fun hu => k82 hu p11 p18)
    let p20 := fun hu => k262 hu p19
    let p21 := of_not_ne (fun hu => k501 p10 p7 p20 hu)
    let p22 := fun hu => k175 p21 hu
    let p23 := of_not_ne (fun hu => k48 a3 p22 hu)
    let p24 := fun hu => k385 hu p0 p22 a0 a5
    let p25 := fun hu => k110 a2 hu
    let p26 := of_not_ne (fun hu => k75 p24 p25 hu)
    k269 p23 p26
  have k592 : c 15 = 0 → c 33 ≠ 2 → c 12 ≠ 1 → c 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k221 a0 hu
    let p1 := fun hu => k33 a0 hu
    let p2 := fun hu => k519 hu a3 p1 a2
    k61 p0 p2 a1
  have k593 : c 10 ≠ 1 → c 15 ≠ 0 → c 3 = 1 → c 14 ≠ 2 → c 21 ≠ 1 → c 12 ≠ 1 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k461 hu
    let p2 := fun hu => k586 hu a6 a7
    let p3 := of_not_ne (fun hu => k37 hu p1 p2)
    let p4 := fun hu => k242 p3 hu
    let p5 := fun hu => k340 hu
    let p6 := of_not_ne (fun hu => k85 p4 p5 hu)
    let p7 := fun hu => k211 hu p6
    let p8 := fun hu => k467 hu p7
    let p9 := of_not_ne (fun hu => k473 hu p8)
    let p10 := fun hu => k141 p9 hu
    let p11 := of_not_ne (fun hu => k82 hu p0 p10)
    let p12 := fun hu => k262 hu p11
    let p13 := fun hu => k156 hu p3
    let p14 := fun hu => k573 hu a6 a7
    let p15 := of_not_ne (fun hu => k549 a2 a0 p12 p13 a4 a1 a5 hu p14 a7)
    let p16 := fun hu => k501 hu a3 p12 a0
    let p17 := of_not_ne (fun hu => k86 p16 hu p14)
    k219 p15 p17
  have k594 : c 25 = 1 → c 25 ≠ 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k590 hu a0 a1 a2 a3)
    let p1 := fun hu => k190 p0 hu
    let p2 := fun hu => k187 p0 hu
    let p3 := fun hu => k198 hu a0
    let p4 := fun hu => k22 hu p0
    let p5 := fun hu => k592 hu p2 p3 p4
    let p6 := fun hu => k461 hu
    let p7 := fun hu => k586 hu a2 a3
    let p8 := of_not_ne (fun hu => k37 hu p6 p7)
    let p9 := fun hu => k156 hu p8
    let p10 := fun hu => k271 a0 hu
    let p11 := fun hu => k552 hu
    let p12 := of_not_ne (fun hu => k53 hu p10 p11)
    let p13 := fun hu => k106 hu p12
    let p14 := fun hu => k105 hu p0
    let p15 := of_not_ne (fun hu => k3 p13 hu p14)
    let p16 := fun hu => k101 p15 hu
    let p17 := of_not_ne (fun hu => k13 p9 p16 hu)
    let p18 := fun hu => k123 hu p17
    let p19 := of_not_ne (fun hu => k9 a2 hu p18)
    let p20 := fun hu => k155 p17 hu
    let p21 := fun hu => k257 hu a0
    let p22 := of_not_ne (fun hu => k593 hu p5 p19 p20 p21 p3 a2 a3)
    let p23 := fun hu => k178 p22 hu
    let p24 := fun hu => k20 hu p22
    let p25 := fun hu => k264 hu p12
    let p26 := fun hu => k573 hu a2 a3
    let p27 := fun hu => k591 p24 hu p15 p25 p8 p26 a2
    let p28 := of_not_ne (fun hu => k84 hu p27 a3)
    let p29 := fun hu => k168 hu p28
    let p30 := fun hu => k556 hu p1 p23 p29
    let p31 := fun hu => k110 p15 hu
    let p32 := fun hu => k175 p22 hu
    let p33 := of_not_ne (fun hu => k48 p25 p32 hu)
    let p34 := fun hu => k269 p33 hu
    k75 p30 p31 p34
  have k595 : c 10 = 1 → c 14 ≠ 1 → c 23 ≠ 0 → c 48 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k181 a0 hu
    let p1 := of_not_ne (fun hu => k86 hu p0 a3)
    let p2 := fun hu => k218 hu p1
    let p3 := fun hu => k172 a0 hu
    let p4 := of_not_ne (fun hu => k45 a2 p3 hu)
    let p5 := fun hu => k217 hu p4
    k28 p2 a1 p5
  have k596 : c 11 = 2 → c 42 ≠ 2 → c 43 ≠ 0 → c 6 ≠ 1 → c 1 ≠ 1 → c 11 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k105 hu a0
    let p1 := of_not_ne (fun hu => k3 hu a4 p0)
    let p2 := fun hu => k109 p1 hu
    let p3 := of_not_ne (fun hu => k75 p2 hu a1)
    let p4 := fun hu => k324 p3 hu
    let p5 := of_not_ne (fun hu => k79 a2 p4 hu)
    let p6 := fun hu => k146 hu p5
    let p7 := of_not_ne (fun hu => k12 hu a3 p6)
    let p8 := fun hu => k563 a0 a5 a4 p5 hu
    let p9 := of_not_ne (fun hu => k84 hu p8 a6)
    k147 p7 p9
  have k597 : c 46 = 0 → c 41 ≠ 1 → c 42 ≠ 2 → c 43 ≠ 0 → c 6 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k168 hu a0
    let p1 := fun hu => k147 hu a0
    let p2 := of_not_ne (fun hu => k12 p1 a4 hu)
    let p3 := fun hu => k146 p2 hu
    let p4 := of_not_ne (fun hu => k79 a3 hu p3)
    let p5 := fun hu => k324 hu p4
    let p6 := fun hu => k429 hu p0 p3 p5
    let p7 := of_not_ne (fun hu => k71 hu a1 p6)
    let p8 := of_not_ne (fun hu => k75 hu p5 a2)
    k320 p7 p8
  have k598 : c 23 = 2 → c 6 ≠ 1 → c 10 ≠ 1 → c 24 ≠ 1 → c 1 ≠ 1 → c 49 ≠ 1 → c 21 ≠ 2 → c 20 ≠ 0 → c 25 ≠ 2 → c 18 = 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k173 hu a0
    let p1 := of_not_ne (fun hu => k19 hu a2 p0)
    let p2 := fun hu => k177 p1 hu
    let p3 := fun hu => k230 hu a9
    let p4 := fun hu => k183 hu a9
    let p5 := fun hu => k174 p1 hu
    let p6 := fun hu => k249 hu a0
    let p7 := of_not_ne (fun hu => k40 a7 hu p6)
    let p8 := of_not_ne (fun hu => k524 p7 hu p3 a8)
    let p9 := fun hu => k192 p8 hu
    let p10 := of_not_ne (fun hu => k48 p5 a3 hu)
    let p11 := fun hu => k269 p10 hu
    let p12 := fun hu => k596 hu p11 p2 a1 a4 p4 a10
    let p13 := of_not_ne (fun hu => k21 p4 hu p12)
    let p14 := fun hu => k189 p13 hu
    let p15 := fun hu => k597 hu p14 p11 p2 a1
    let p16 := of_not_ne (fun hu => k84 p15 hu a10)
    let p17 := fun hu => k119 hu p16
    let p18 := of_not_ne (fun hu => k570 a8 a6 a4 p3 p4 p5 hu a5 p9 p17)
    let p19 := fun hu => k324 p18 hu
    let p20 := fun hu => k169 hu p16
    let p21 := fun hu => k233 hu p7
    let p22 := of_not_ne (fun hu => k35 p3 p21 hu)
    let p23 := fun hu => k237 p22 hu
    let p24 := fun hu => k26 p8 hu
    let p25 := fun hu => k571 hu p24 a4 p3 p4 p16
    let p26 := fun hu => k531 hu p20 p17 p23 p4 p25
    k79 p2 p19 p26
  have k599 : c 14 ≠ 2 → c 25 ≠ 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k586 hu a2 a3
    let p2 := of_not_ne (fun hu => k37 hu p0 p1)
    let p3 := fun hu => k156 hu p2
    let p4 := fun hu => k594 hu a1 a2 a3
    let p5 := of_not_ne (fun hu => k51 hu p4 a1)
    let p6 := of_not_ne (fun hu => k583 p5 hu a2)
    let p7 := fun hu => k128 hu p6
    let p8 := of_not_ne (fun hu => k9 a2 p7 hu)
    let p9 := fun hu => k123 p8 hu
    let p10 := of_not_ne (fun hu => k13 p3 hu p9)
    let p11 := fun hu => k154 p10 hu
    let p12 := of_not_ne (fun hu => k28 hu p11 a0)
    let p13 := fun hu => k218 p12 hu
    let p14 := fun hu => k573 hu a2 a3
    let p15 := of_not_ne (fun hu => k86 p13 hu p14)
    let p16 := fun hu => k151 hu p15
    let p17 := fun hu => k270 p5 hu
    let p18 := fun hu => k552 hu
    let p19 := of_not_ne (fun hu => k53 p17 hu p18)
    let p20 := fun hu => k265 hu p19
    let p21 := fun hu => k339 hu
    let p22 := fun hu => k242 p2 hu
    let p23 := fun hu => k340 hu
    let p24 := of_not_ne (fun hu => k85 p22 p23 hu)
    let p25 := fun hu => k211 hu p24
    let p26 := fun hu => k467 hu p25
    let p27 := of_not_ne (fun hu => k473 hu p26)
    let p28 := fun hu => k141 p27 hu
    let p29 := of_not_ne (fun hu => k82 hu p21 p28)
    let p30 := fun hu => k262 hu p29
    let p31 := fun hu => k595 hu p11 p30 p14
    let p32 := fun hu => k253 hu p5
    let p33 := fun hu => k107 hu p19
    let p34 := fun hu => k260 p6 hu
    let p35 := fun hu => k43 p6 hu
    let p36 := fun hu => k598 hu p16 p31 p20 p33 p34 p35 p32 a1 p2 a3
    let p37 := fun hu => k574 hu p31 p32 p36
    let p38 := of_not_ne (fun hu => k48 hu p20 p37)
    let p39 := fun hu => k174 hu p38
    let p40 := fun hu => k387 hu p16 p39 p14
    let p41 := of_not_ne (fun hu => k554 p10 hu a0 a2)
    let p42 := fun hu => k39 hu p41
    let p43 := of_not_ne (fun hu => k45 p30 hu p36)
    let p44 := fun hu => k248 hu p43
    let p45 := of_not_ne (fun hu => k40 p32 p44 hu)
    let p46 := fun hu => k234 hu p45
    let p47 := fun hu => k256 hu p5
    let p48 := fun hu => k197 hu p5
    let p49 := fun hu => k468 p2 hu a0 p14 p42 p36 p46 p47 p48
    let p50 := of_not_ne (fun hu => k84 p49 hu a3)
    let p51 := fun hu => k225 hu p50
    let p52 := fun hu => k456 hu p51 p46 p48
    let p53 := fun hu => k169 hu p50
    let p54 := fun hu => k119 hu p50
    let p55 := of_not_ne (fun hu => k462 p2 p40 p52 p53 p54 p46 hu)
    let p56 := of_not_ne (fun hu => k575 p38 p20 p52 p33 p54 hu p14 a3)
    k105 p55 p56
  have k600 : c 25 ≠ 2 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k586 hu a1 a2
    let p2 := of_not_ne (fun hu => k37 hu p0 p1)
    let p3 := fun hu => k594 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => k51 hu p3 a0)
    let p5 := fun hu => k270 p4 hu
    let p6 := fun hu => k552 hu
    let p7 := of_not_ne (fun hu => k53 p5 hu p6)
    let p8 := fun hu => k265 hu p7
    let p9 := of_not_ne (fun hu => k599 hu a0 a1 a2)
    let p10 := fun hu => k30 hu p9
    let p11 := fun hu => k339 hu
    let p12 := fun hu => k242 p2 hu
    let p13 := fun hu => k340 hu
    let p14 := of_not_ne (fun hu => k85 p12 p13 hu)
    let p15 := fun hu => k211 hu p14
    let p16 := fun hu => k467 hu p15
    let p17 := of_not_ne (fun hu => k473 hu p16)
    let p18 := fun hu => k141 p17 hu
    let p19 := of_not_ne (fun hu => k82 hu p11 p18)
    let p20 := fun hu => k262 hu p19
    let p21 := fun hu => k573 hu a1 a2
    let p22 := fun hu => k595 hu p10 p20 p21
    let p23 := fun hu => k253 hu p4
    let p24 := fun hu => k217 p9 hu
    let p25 := fun hu => k574 hu p22 p23 p24
    let p26 := of_not_ne (fun hu => k48 hu p8 p25)
    let p27 := fun hu => k174 hu p26
    let p28 := of_not_ne (fun hu => k19 p27 p22 hu)
    let p29 := fun hu => k179 p28 hu
    let p30 := of_not_ne (fun hu => k583 p4 hu a1)
    let p31 := fun hu => k260 p30 hu
    let p32 := fun hu => k230 hu p2
    let p33 := of_not_ne (fun hu => k45 p20 hu p24)
    let p34 := fun hu => k248 hu p33
    let p35 := of_not_ne (fun hu => k40 p23 p34 hu)
    let p36 := fun hu => k234 hu p35
    let p37 := of_not_ne (fun hu => k35 p32 hu p36)
    let p38 := of_not_ne (fun hu => k358 p37 p8 p23 p6 hu)
    let p39 := fun hu => k202 p38 hu
    let p40 := of_not_ne (fun hu => k89 hu p31 p39)
    let p41 := fun hu => k326 hu p40
    let p42 := of_not_ne (fun hu => k84 p41 hu a2)
    let p43 := fun hu => k225 hu p42
    let p44 := fun hu => k197 hu p4
    let p45 := fun hu => k456 hu p43 p36 p44
    let p46 := fun hu => k169 hu p42
    let p47 := fun hu => k119 hu p42
    let p48 := of_not_ne (fun hu => k462 p2 p29 p45 p46 p47 p36 hu)
    let p49 := fun hu => k156 hu p2
    let p50 := fun hu => k155 hu p9
    let p51 := of_not_ne (fun hu => k13 p49 hu p50)
    let p52 := fun hu => k101 hu p51
    let p53 := of_not_ne (fun hu => k575 p26 p8 p45 p52 p47 hu p21 a2)
    k105 p48 p53
  have k601 : c 11 ≠ 2 → c 24 ≠ 2 → c 10 ≠ 0 → c 46 = 1 → c 20 ≠ 2 → c 12 ≠ 2 → c 23 ≠ 0 → c 17 ≠ 0 → c 11 ≠ 0 → c 7 ≠ 0 → c 48 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => k148 hu a3
    let p1 := fun hu => k387 hu p0 a2 a10
    let p2 := of_not_ne (fun hu => k21 a8 hu a0)
    let p3 := fun hu => k186 p2 hu
    let p4 := fun hu => k189 p2 hu
    let p5 := fun hu => k104 hu p2
    let p6 := fun hu => k571 hu a5 p5 a7 a8 a3
    let p7 := fun hu => k169 hu a3
    let p8 := fun hu => k395 hu p1 p6 p7
    let p9 := of_not_ne (fun hu => k71 hu p4 p8)
    let p10 := fun hu => k162 hu p9
    let p11 := fun hu => k115 hu p9
    let p12 := fun hu => k582 hu p1 p3 p10 p11 a0
    let p13 := of_not_ne (fun hu => k48 hu p12 a1)
    let p14 := fun hu => k250 hu p13
    let p15 := of_not_ne (fun hu => k40 p14 hu a4)
    let p16 := fun hu => k568 hu p5 a9
    let p17 := of_not_ne (fun hu => k9 a11 p16 hu)
    let p18 := fun hu => k123 p17 hu
    let p19 := of_not_ne (fun hu => k13 a9 hu p18)
    let p20 := fun hu => k154 p19 hu
    let p21 := fun hu => k595 hu p20 a6 a10
    let p22 := of_not_ne (fun hu => k19 a2 p21 hu)
    let p23 := fun hu => k173 p22 hu
    let p24 := of_not_ne (fun hu => k45 a6 hu p23)
    k248 p15 p24
  have k602 : c 1 ≠ 1 → c 1 ≠ 2 → c 24 ≠ 2 → c 10 ≠ 0 → c 20 ≠ 2 → c 23 ≠ 0 → c 7 ≠ 0 → c 48 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k3 hu a0 a1)
    let p1 := fun hu => k106 p0 hu
    let p2 := fun hu => k551 a7 hu
    let p3 := of_not_ne (fun hu => k53 p1 hu p2)
    let p4 := fun hu => k265 hu p3
    let p5 := of_not_ne (fun hu => k48 hu p4 a2)
    let p6 := fun hu => k250 hu p5
    let p7 := of_not_ne (fun hu => k40 p6 hu a4)
    let p8 := fun hu => k248 p7 hu
    let p9 := fun hu => k568 hu a0 a6
    let p10 := of_not_ne (fun hu => k9 a8 p9 hu)
    let p11 := fun hu => k123 p10 hu
    let p12 := of_not_ne (fun hu => k13 a6 hu p11)
    let p13 := fun hu => k154 p12 hu
    let p14 := fun hu => k595 hu p13 a5 a7
    let p15 := of_not_ne (fun hu => k19 a3 p14 hu)
    let p16 := fun hu => k173 p15 hu
    k45 a5 p8 p16
  have k603 : c 1 = 1 → c 10 ≠ 0 → c 46 = 1 → c 18 = 0 → c 48 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k591 a1 a2 a0 hu a3 a4 a5)
    let p1 := fun hu => k107 a0 hu
    let p2 := fun hu => k551 a4 hu
    let p3 := of_not_ne (fun hu => k53 hu p1 p2)
    k264 p0 p3
  have k604 : c 10 ≠ 0 → c 46 = 1 → c 20 ≠ 2 → c 12 ≠ 2 → c 18 = 0 → c 48 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k603 hu a0 a1 a4 a5 a6
    let p1 := fun hu => k156 hu a4
    let p2 := fun hu => k568 hu p0 p1
    let p3 := of_not_ne (fun hu => k9 a6 p2 hu)
    let p4 := fun hu => k123 p3 hu
    let p5 := of_not_ne (fun hu => k13 p1 hu p4)
    let p6 := fun hu => k154 p5 hu
    let p7 := fun hu => k339 hu
    let p8 := fun hu => k242 a4 hu
    let p9 := fun hu => k340 hu
    let p10 := of_not_ne (fun hu => k85 p8 p9 hu)
    let p11 := fun hu => k211 hu p10
    let p12 := fun hu => k467 hu p11
    let p13 := of_not_ne (fun hu => k473 hu p12)
    let p14 := fun hu => k141 p13 hu
    let p15 := of_not_ne (fun hu => k82 hu p7 p14)
    let p16 := fun hu => k262 hu p15
    let p17 := fun hu => k595 hu p6 p16 a5
    let p18 := of_not_ne (fun hu => k19 a0 p17 hu)
    let p19 := fun hu => k176 p18 hu
    let p20 := of_not_ne (fun hu => k602 p0 hu p19 a0 a2 p16 p1 a5 a6)
    let p21 := fun hu => k230 hu a4
    let p22 := fun hu => k183 hu a4
    let p23 := of_not_ne (fun hu => k601 hu p19 a0 a1 a2 a3 p16 p21 p22 p1 a5 a6)
    k105 p20 p23
  have k605 : c 1 ≠ 1 → c 24 = 1 → c 46 = 1 → c 12 ≠ 2 → c 17 ≠ 0 → c 11 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k265 a1 hu
    let p1 := fun hu => k520 a1 hu
    let p2 := of_not_ne (fun hu => k53 hu p0 p1)
    let p3 := fun hu => k106 hu p2
    let p4 := fun hu => k571 hu a3 a0 a4 a5 a2
    let p5 := fun hu => k268 a1 hu
    let p6 := of_not_ne (fun hu => k75 p4 p5 hu)
    let p7 := fun hu => k111 hu p6
    k3 p3 a0 p7
  have k606 : c 7 = 2 → c 14 ≠ 1 → c 0 ≠ 1 → c 21 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k123 hu a0
    let p1 := of_not_ne (fun hu => k9 a4 hu p0)
    let p2 := fun hu => k128 p1 hu
    let p3 := of_not_ne (fun hu => k42 hu p2 a3)
    let p4 := fun hu => k94 hu p3
    let p5 := fun hu => k155 a0 hu
    let p6 := of_not_ne (fun hu => k28 hu a1 p5)
    let p7 := fun hu => k212 p6 hu
    let p8 := fun hu => k125 p1 hu
    let p9 := of_not_ne (fun hu => k38 p7 p8 hu)
    let p10 := fun hu => k93 hu p9
    k2 p4 a2 p10
  have k607 : c 46 = 1 → c 21 ≠ 2 → c 20 ≠ 2 → c 12 ≠ 2 → c 18 = 0 → c 48 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k230 hu a4
    let p1 := fun hu => k225 hu a0
    let p2 := of_not_ne (fun hu => k604 hu a0 a2 a3 a4 a5 a6)
    let p3 := fun hu => k177 p2 hu
    let p4 := fun hu => k156 hu a4
    let p5 := fun hu => k180 p2 hu
    let p6 := of_not_ne (fun hu => k86 p5 hu a5)
    let p7 := fun hu => k219 hu p6
    let p8 := fun hu => k98 hu a0
    let p9 := fun hu => k606 hu p7 p8 a1 a6
    let p10 := of_not_ne (fun hu => k13 p4 hu p9)
    let p11 := fun hu => k101 hu p10
    let p12 := fun hu => k183 hu a4
    let p13 := fun hu => k571 hu a3 p11 p0 p12 a0
    let p14 := fun hu => k174 p2 hu
    let p15 := fun hu => k605 p11 hu a0 a3 p0 p12
    let p16 := of_not_ne (fun hu => k48 p14 p15 hu)
    let p17 := fun hu => k269 p16 hu
    let p18 := of_not_ne (fun hu => k75 p13 hu p17)
    let p19 := fun hu => k324 p18 hu
    let p20 := of_not_ne (fun hu => k79 p3 p19 hu)
    let p21 := fun hu => k169 hu a0
    let p22 := fun hu => k119 hu a0
    let p23 := of_not_ne (fun hu => k531 p20 p21 p22 hu p12 p13)
    let p24 := fun hu => k62 hu p23
    let p25 := fun hu => k374 hu p1 p24 a3
    let p26 := fun hu => k237 hu p23
    k35 p0 p25 p26
  have k608 : c 24 = 2 → c 6 ≠ 1 → c 7 = 1 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k157 a2 hu
    let p1 := fun hu => k586 hu a3 a4
    let p2 := of_not_ne (fun hu => k37 hu p0 p1)
    let p3 := fun hu => k183 hu p2
    let p4 := fun hu => k269 a0 hu
    let p5 := fun hu => k154 a2 hu
    let p6 := fun hu => k339 hu
    let p7 := fun hu => k242 p2 hu
    let p8 := fun hu => k340 hu
    let p9 := of_not_ne (fun hu => k85 p7 p8 hu)
    let p10 := fun hu => k211 hu p9
    let p11 := fun hu => k467 hu p10
    let p12 := of_not_ne (fun hu => k473 hu p11)
    let p13 := fun hu => k141 p12 hu
    let p14 := of_not_ne (fun hu => k82 hu p6 p13)
    let p15 := fun hu => k262 hu p14
    let p16 := fun hu => k573 hu a3 a4
    let p17 := fun hu => k595 hu p5 p15 p16
    let p18 := fun hu => k176 hu a0
    let p19 := of_not_ne (fun hu => k19 hu p17 p18)
    let p20 := fun hu => k177 p19 hu
    let p21 := fun hu => k101 hu a2
    let p22 := fun hu => k596 hu p4 p20 a1 p21 p3 a4
    let p23 := of_not_ne (fun hu => k21 p3 hu p22)
    let p24 := fun hu => k122 hu a2
    let p25 := of_not_ne (fun hu => k9 a3 p24 hu)
    let p26 := fun hu => k129 p25 hu
    let p27 := fun hu => k252 hu a0
    let p28 := of_not_ne (fun hu => k600 hu a3 a4)
    let p29 := fun hu => k199 hu p28
    let p30 := fun hu => k607 hu p26 p27 p29 p2 p16 a3
    let p31 := of_not_ne (fun hu => k84 hu p30 a4)
    let p32 := of_not_ne (fun hu => k597 p31 hu p4 p20 a1)
    k189 p23 p32
  have k609 : c 43 ≠ 0 → c 42 ≠ 2 → c 6 ≠ 1 → c 1 ≠ 1 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k600 hu a4 a5)
    let p1 := fun hu => k258 hu p0
    let p2 := fun hu => k255 hu p0
    let p3 := fun hu => k199 hu p0
    let p4 := fun hu => k461 hu
    let p5 := fun hu => k586 hu a4 a5
    let p6 := of_not_ne (fun hu => k37 hu p4 p5)
    let p7 := fun hu => k573 hu a4 a5
    let p8 := fun hu => k607 hu p1 p2 p3 p6 p7 a4
    let p9 := of_not_ne (fun hu => k84 hu p8 a5)
    let p10 := fun hu => k183 hu p6
    let p11 := fun hu => k596 hu a1 a0 a2 a3 p10 a5
    let p12 := of_not_ne (fun hu => k21 p10 hu p11)
    let p13 := fun hu => k189 p12 hu
    k597 p9 p13 a1 a0 a2
  have k610 : c 42 ≠ 2 → c 6 ≠ 1 → c 7 = 1 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k101 hu a2
    let p1 := of_not_ne (fun hu => k609 hu a0 a1 p0 a3 a4)
    let p2 := fun hu => k177 hu p1
    let p3 := fun hu => k154 a2 hu
    let p4 := fun hu => k339 hu
    let p5 := fun hu => k157 a2 hu
    let p6 := fun hu => k586 hu a3 a4
    let p7 := of_not_ne (fun hu => k37 hu p5 p6)
    let p8 := fun hu => k242 p7 hu
    let p9 := fun hu => k340 hu
    let p10 := of_not_ne (fun hu => k85 p8 p9 hu)
    let p11 := fun hu => k211 hu p10
    let p12 := fun hu => k467 hu p11
    let p13 := of_not_ne (fun hu => k473 hu p12)
    let p14 := fun hu => k141 p13 hu
    let p15 := of_not_ne (fun hu => k82 hu p4 p14)
    let p16 := fun hu => k262 hu p15
    let p17 := fun hu => k573 hu a3 a4
    let p18 := fun hu => k595 hu p3 p16 p17
    let p19 := of_not_ne (fun hu => k19 p2 p18 hu)
    let p20 := fun hu => k323 hu p1
    let p21 := of_not_ne (fun hu => k75 p20 hu a0)
    let p22 := fun hu => k268 hu p21
    let p23 := fun hu => k608 hu a1 a2 a3 a4
    let p24 := of_not_ne (fun hu => k48 hu p22 p23)
    let p25 := fun hu => k250 hu p24
    let p26 := of_not_ne (fun hu => k600 hu a3 a4)
    let p27 := fun hu => k255 hu p26
    let p28 := of_not_ne (fun hu => k40 p25 hu p27)
    let p29 := fun hu => k248 p28 hu
    let p30 := of_not_ne (fun hu => k45 p16 p29 hu)
    k173 p19 p30
  have k611 : c 1 ≠ 2 → c 24 ≠ 2 → c 3 ≠ 0 → c 1 ≠ 1 → c 20 ≠ 2 → c 23 ≠ 0 → c 7 ≠ 0 → c 48 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k602 a3 a0 a1 hu a4 a5 a6 a7 a2)
    let p1 := fun hu => k174 p0 hu
    let p2 := of_not_ne (fun hu => k3 hu a3 a0)
    let p3 := fun hu => k106 p2 hu
    let p4 := fun hu => k551 a7 hu
    let p5 := of_not_ne (fun hu => k53 p3 hu p4)
    let p6 := fun hu => k265 hu p5
    k48 p1 p6 a1
  have k612 : c 6 ≠ 1 → c 7 = 1 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k157 a1 hu
    let p1 := fun hu => k586 hu a2 a3
    let p2 := of_not_ne (fun hu => k37 hu p0 p1)
    let p3 := fun hu => k242 p2 hu
    let p4 := fun hu => k340 hu
    let p5 := of_not_ne (fun hu => k85 p3 p4 hu)
    let p6 := fun hu => k211 hu p5
    let p7 := fun hu => k467 hu p6
    let p8 := of_not_ne (fun hu => k473 hu p7)
    let p9 := of_not_ne (fun hu => k610 hu a0 a1 a2 a3)
    let p10 := fun hu => k111 hu p9
    let p11 := fun hu => k608 hu a0 a1 a2 a3
    let p12 := fun hu => k101 hu a1
    let p13 := of_not_ne (fun hu => k600 hu a2 a3)
    let p14 := fun hu => k255 hu p13
    let p15 := fun hu => k14 hu a1
    let p16 := fun hu => k573 hu a2 a3
    let p17 := of_not_ne (fun hu => k611 p10 p11 a2 p12 p14 hu p15 p16)
    let p18 := fun hu => k262 p17 hu
    let p19 := fun hu => k339 hu
    let p20 := of_not_ne (fun hu => k82 p18 p19 hu)
    k141 p8 p20
  have k613 : c 7 = 1 → c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k157 a0 hu
    let p2 := fun hu => k586 hu a1 a2
    let p3 := of_not_ne (fun hu => k37 hu p1 p2)
    let p4 := fun hu => k242 p3 hu
    let p5 := fun hu => k340 hu
    let p6 := of_not_ne (fun hu => k85 p4 p5 hu)
    let p7 := fun hu => k211 hu p6
    let p8 := fun hu => k467 hu p7
    let p9 := of_not_ne (fun hu => k473 hu p8)
    let p10 := fun hu => k141 p9 hu
    let p11 := of_not_ne (fun hu => k82 hu p0 p10)
    let p12 := fun hu => k262 hu p11
    let p13 := of_not_ne (fun hu => k612 hu a0 a1 a2)
    let p14 := fun hu => k151 p13 hu
    let p15 := fun hu => k573 hu a1 a2
    let p16 := of_not_ne (fun hu => k86 hu p14 p15)
    let p17 := fun hu => k218 hu p16
    let p18 := fun hu => k154 a0 hu
    let p19 := of_not_ne (fun hu => k28 p17 p18 hu)
    let p20 := fun hu => k217 p19 hu
    let p21 := of_not_ne (fun hu => k45 p12 hu p20)
    let p22 := fun hu => k248 hu p21
    let p23 := of_not_ne (fun hu => k600 hu a1 a2)
    let p24 := fun hu => k255 hu p23
    let p25 := of_not_ne (fun hu => k40 hu p22 p24)
    let p26 := fun hu => k180 hu p16
    let p27 := of_not_ne (fun hu => k406 p25 hu p26 p20)
    let p28 := fun hu => k595 hu p18 p12 p15
    let p29 := of_not_ne (fun hu => k19 p26 p28 hu)
    let p30 := fun hu => k179 p29 hu
    let p31 := fun hu => k101 hu a0
    let p32 := fun hu => k145 p13 hu
    let p33 := of_not_ne (fun hu => k79 hu p32 p30)
    let p34 := fun hu => k323 hu p33
    let p35 := fun hu => k148 p13 hu
    let p36 := of_not_ne (fun hu => k84 hu p35 a2)
    let p37 := fun hu => k118 hu p36
    let p38 := fun hu => k176 p29 hu
    let p39 := fun hu => k14 hu a0
    let p40 := of_not_ne (fun hu => k611 hu p38 a1 p31 p24 p12 p39 p15)
    let p41 := fun hu => k105 p40 hu
    let p42 := fun hu => k361 hu p31 p34 p37 p41
    let p43 := fun hu => k168 hu p36
    k582 p27 p30 p42 p43 p37 p41
  have k614 : c 3 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k586 hu a0 a1
    let p2 := of_not_ne (fun hu => k37 hu p0 p1)
    let p3 := fun hu => k156 hu p2
    let p4 := fun hu => k613 hu a0 a1
    let p5 := of_not_ne (fun hu => k13 p3 p4 hu)
    let p6 := fun hu => k123 hu p5
    let p7 := of_not_ne (fun hu => k9 a0 hu p6)
    let p8 := fun hu => k131 p7 hu
    let p9 := fun hu => k552 hu
    let p10 := of_not_ne (fun hu => k53 hu p8 p9)
    let p11 := fun hu => k264 hu p10
    let p12 := fun hu => k125 p7 hu
    let p13 := fun hu => k155 p5 hu
    let p14 := of_not_ne (fun hu => k600 hu a0 a1)
    let p15 := fun hu => k258 hu p14
    let p16 := fun hu => k255 hu p14
    let p17 := fun hu => k199 hu p14
    let p18 := fun hu => k573 hu a0 a1
    let p19 := fun hu => k607 hu p15 p16 p17 p2 p18 a0
    let p20 := of_not_ne (fun hu => k84 hu p19 a1)
    let p21 := fun hu => k293 hu p20
    let p22 := fun hu => k499 hu p12 p13 p21
    let p23 := of_not_ne (fun hu => k86 hu p22 p18)
    let p24 := fun hu => k339 hu
    let p25 := fun hu => k242 p2 hu
    let p26 := fun hu => k340 hu
    let p27 := of_not_ne (fun hu => k85 p25 p26 hu)
    let p28 := fun hu => k211 hu p27
    let p29 := fun hu => k467 hu p28
    let p30 := of_not_ne (fun hu => k473 hu p29)
    let p31 := fun hu => k141 p30 hu
    let p32 := of_not_ne (fun hu => k82 hu p24 p31)
    let p33 := fun hu => k262 hu p32
    let p34 := of_not_ne (fun hu => k501 p23 p13 p33 hu)
    let p35 := fun hu => k175 p34 hu
    let p36 := of_not_ne (fun hu => k48 p11 p35 hu)
    let p37 := fun hu => k183 hu p2
    let p38 := of_not_ne (fun hu => k568 p7 hu p3)
    let p39 := fun hu => k104 p38 hu
    let p40 := of_not_ne (fun hu => k21 p37 p39 hu)
    let p41 := fun hu => k190 p40 hu
    let p42 := fun hu => k178 p34 hu
    let p43 := fun hu => k168 hu p20
    let p44 := fun hu => k556 hu p41 p42 p43
    let p45 := fun hu => k110 p38 hu
    let p46 := of_not_ne (fun hu => k75 p44 p45 hu)
    k269 p36 p46
  have k615 : c 48 = 0 → c 20 ≠ 2 → c 7 = 2 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k614 hu a3)
    let p1 := fun hu => k130 p0 hu
    let p2 := fun hu => k87 a0 hu
    let p3 := fun hu => k551 p2 hu
    let p4 := of_not_ne (fun hu => k53 p1 hu p3)
    let p5 := fun hu => k271 hu p4
    let p6 := fun hu => k127 p0 hu
    let p7 := fun hu => k296 hu a0
    let p8 := fun hu => k124 p0 hu
    let p9 := fun hu => k218 hu a0
    let p10 := fun hu => k155 a2 hu
    let p11 := of_not_ne (fun hu => k28 p9 hu p10)
    let p12 := fun hu => k213 p11 hu
    let p13 := of_not_ne (fun hu => k38 p8 p12 hu)
    let p14 := fun hu => k246 p13 hu
    let p15 := of_not_ne (fun hu => k64 p7 hu p14)
    let p16 := fun hu => k294 p15 hu
    let p17 := of_not_ne (fun hu => k84 hu p16 a3)
    let p18 := fun hu => k97 hu p17
    let p19 := fun hu => k93 hu p13
    let p20 := of_not_ne (fun hu => k2 p18 hu p19)
    let p21 := fun hu => k95 p20 hu
    let p22 := of_not_ne (fun hu => k42 p6 p21 hu)
    let p23 := fun hu => k258 p22 hu
    let p24 := of_not_ne (fun hu => k51 hu p5 p23)
    let p25 := fun hu => k253 hu p24
    let p26 := fun hu => k326 p17 hu
    let p27 := fun hu => k261 p22 hu
    let p28 := of_not_ne (fun hu => k89 p26 hu p27)
    let p29 := fun hu => k201 hu p28
    let p30 := fun hu => k461 hu
    let p31 := fun hu => k158 a2 hu
    let p32 := of_not_ne (fun hu => k37 hu p30 p31)
    let p33 := fun hu => k230 hu p32
    let p34 := fun hu => k524 hu p29 p33 p23
    k40 p25 p34 a1
  have k616 : c 48 = 1 → c 24 = 2 → c 20 ≠ 2 → c 7 = 2 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k158 a3 hu
    let p2 := of_not_ne (fun hu => k37 hu p0 p1)
    let p3 := fun hu => k230 hu p2
    let p4 := fun hu => k181 hu a0
    let p5 := fun hu => k176 hu a1
    let p6 := of_not_ne (fun hu => k19 hu p4 p5)
    let p7 := fun hu => k177 p6 hu
    let p8 := of_not_ne (fun hu => k614 hu a4)
    let p9 := fun hu => k130 p8 hu
    let p10 := fun hu => k266 a1 hu
    let p11 := of_not_ne (fun hu => k53 p9 hu p10)
    let p12 := fun hu => k107 hu p11
    let p13 := fun hu => k102 hu a3
    let p14 := of_not_ne (fun hu => k3 hu p12 p13)
    let p15 := fun hu => k109 p14 hu
    let p16 := fun hu => k269 a1 hu
    let p17 := of_not_ne (fun hu => k75 p15 hu p16)
    let p18 := fun hu => k324 p17 hu
    let p19 := of_not_ne (fun hu => k79 p7 p18 hu)
    let p20 := fun hu => k183 hu p2
    let p21 := fun hu => k151 hu a0
    let p22 := fun hu => k596 hu p16 p7 p21 p12 p20 a4
    let p23 := of_not_ne (fun hu => k21 p20 hu p22)
    let p24 := fun hu => k189 p23 hu
    let p25 := fun hu => k597 hu p24 p16 p7 p21
    let p26 := of_not_ne (fun hu => k84 p25 hu a4)
    let p27 := fun hu => k169 hu p26
    let p28 := fun hu => k119 hu p26
    let p29 := of_not_ne (fun hu => k531 p19 p27 p28 hu p20 p15)
    let p30 := fun hu => k237 hu p29
    let p31 := of_not_ne (fun hu => k35 p3 hu p30)
    let p32 := fun hu => k233 p31 hu
    let p33 := of_not_ne (fun hu => k40 hu p32 a2)
    let p34 := fun hu => k253 p33 hu
    let p35 := fun hu => k271 hu p11
    let p36 := fun hu => k225 hu p26
    let p37 := fun hu => k62 hu p29
    let p38 := of_not_ne (fun hu => k374 p31 p36 p37 hu)
    let p39 := fun hu => k199 p38 hu
    k51 p34 p35 p39
  have k617 : c 25 ≠ 2 → c 24 = 2 → c 20 ≠ 2 → c 7 = 2 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k600 a0 hu a4)
    let p1 := fun hu => k130 p0 hu
    let p2 := fun hu => k266 a1 hu
    let p3 := of_not_ne (fun hu => k53 p1 hu p2)
    let p4 := fun hu => k271 hu p3
    let p5 := of_not_ne (fun hu => k51 hu p4 a0)
    let p6 := fun hu => k253 hu p5
    let p7 := of_not_ne (fun hu => k40 p6 hu a2)
    let p8 := fun hu => k461 hu
    let p9 := fun hu => k158 a3 hu
    let p10 := of_not_ne (fun hu => k37 hu p8 p9)
    let p11 := fun hu => k230 hu p10
    let p12 := of_not_ne (fun hu => k524 p7 hu p11 a0)
    let p13 := fun hu => k192 p12 hu
    let p14 := fun hu => k155 a3 hu
    let p15 := fun hu => k616 hu a1 a2 a3 a4
    let p16 := fun hu => k123 hu a3
    let p17 := fun hu => k528 hu p13 p14 p15 p5 p16
    let p18 := of_not_ne (fun hu => k84 p17 hu a4)
    let p19 := fun hu => k148 hu p18
    let p20 := fun hu => k615 hu a2 a3 a4
    let p21 := of_not_ne (fun hu => k86 p20 p15 hu)
    let p22 := fun hu => k152 hu p21
    let p23 := of_not_ne (fun hu => k12 hu p19 p22)
    let p24 := fun hu => k107 hu p3
    let p25 := fun hu => k102 hu a3
    let p26 := of_not_ne (fun hu => k3 hu p24 p25)
    let p27 := fun hu => k109 p26 hu
    let p28 := fun hu => k269 a1 hu
    let p29 := of_not_ne (fun hu => k75 p27 hu p28)
    let p30 := fun hu => k324 p29 hu
    let p31 := fun hu => k169 hu p18
    let p32 := fun hu => k119 hu p18
    let p33 := fun hu => k233 hu p7
    let p34 := of_not_ne (fun hu => k35 p11 p33 hu)
    let p35 := fun hu => k237 p34 hu
    let p36 := fun hu => k183 hu p10
    let p37 := fun hu => k531 hu p31 p32 p35 p36 p27
    let p38 := of_not_ne (fun hu => k79 hu p30 p37)
    k144 p23 p38
  have k618 : c 46 = 1 → c 12 ≠ 2 → c 6 ≠ 2 → c 43 ≠ 1 → c 17 ≠ 0 → c 42 ≠ 0 → c 11 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k225 hu a0
    let p1 := fun hu => k148 hu a0
    let p2 := of_not_ne (fun hu => k12 hu p1 a2)
    let p3 := fun hu => k144 p2 hu
    let p4 := of_not_ne (fun hu => k79 p3 a3 hu)
    let p5 := fun hu => k169 hu a0
    let p6 := fun hu => k119 hu a0
    let p7 := of_not_ne (fun hu => k531 p4 p5 p6 hu a6 a5)
    let p8 := fun hu => k62 hu p7
    let p9 := fun hu => k374 hu p0 p8 a1
    let p10 := fun hu => k237 hu p7
    k35 a4 p9 p10
  have k619 : c 24 = 2 → c 20 ≠ 2 → c 7 = 2 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k614 hu a3)
    let p1 := fun hu => k124 p0 hu
    let p2 := of_not_ne (fun hu => k617 hu a0 a1 a2 a3)
    let p3 := fun hu => k199 hu p2
    let p4 := fun hu => k615 hu a1 a2 a3
    let p5 := fun hu => k616 hu a0 a1 a2 a3
    let p6 := of_not_ne (fun hu => k86 p4 p5 hu)
    let p7 := fun hu => k152 hu p6
    let p8 := fun hu => k130 p0 hu
    let p9 := fun hu => k266 a0 hu
    let p10 := of_not_ne (fun hu => k53 p8 hu p9)
    let p11 := fun hu => k107 hu p10
    let p12 := fun hu => k102 hu a2
    let p13 := of_not_ne (fun hu => k3 hu p11 p12)
    let p14 := fun hu => k109 p13 hu
    let p15 := fun hu => k269 a0 hu
    let p16 := of_not_ne (fun hu => k75 p14 hu p15)
    let p17 := fun hu => k324 p16 hu
    let p18 := fun hu => k461 hu
    let p19 := fun hu => k158 a2 hu
    let p20 := of_not_ne (fun hu => k37 hu p18 p19)
    let p21 := fun hu => k230 hu p20
    let p22 := fun hu => k183 hu p20
    let p23 := fun hu => k618 hu p3 p7 p17 p21 p14 p22
    let p24 := of_not_ne (fun hu => k84 hu p23 a3)
    let p25 := fun hu => k293 hu p24
    let p26 := fun hu => k298 hu p6
    let p27 := of_not_ne (fun hu => k64 p25 hu p26)
    let p28 := fun hu => k245 hu p27
    let p29 := fun hu => k97 hu p24
    let p30 := fun hu => k127 p0 hu
    let p31 := fun hu => k258 hu p2
    let p32 := of_not_ne (fun hu => k42 p30 hu p31)
    let p33 := fun hu => k95 hu p32
    let p34 := of_not_ne (fun hu => k2 p29 p33 hu)
    let p35 := fun hu => k93 p34 hu
    k38 p1 p28 p35
  have k620 : c 20 ≠ 2 → c 7 = 2 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k614 hu a2)
    let p1 := fun hu => k130 p0 hu
    let p2 := fun hu => k552 hu
    let p3 := of_not_ne (fun hu => k53 p1 hu p2)
    let p4 := fun hu => k265 hu p3
    let p5 := fun hu => k619 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => k48 hu p4 p5)
    let p7 := fun hu => k250 hu p6
    let p8 := of_not_ne (fun hu => k40 p7 hu a0)
    let p9 := fun hu => k461 hu
    let p10 := fun hu => k158 a1 hu
    let p11 := of_not_ne (fun hu => k37 hu p9 p10)
    let p12 := fun hu => k230 hu p11
    let p13 := fun hu => k127 p0 hu
    let p14 := fun hu => k233 hu p8
    let p15 := of_not_ne (fun hu => k35 p12 p14 hu)
    let p16 := fun hu => k196 hu p15
    let p17 := fun hu => k615 hu a0 a1 a2
    let p18 := fun hu => k174 hu p6
    let p19 := fun hu => k339 hu
    let p20 := fun hu => k242 p11 hu
    let p21 := fun hu => k340 hu
    let p22 := of_not_ne (fun hu => k85 p20 p21 hu)
    let p23 := fun hu => k211 hu p22
    let p24 := fun hu => k467 hu p23
    let p25 := of_not_ne (fun hu => k473 hu p24)
    let p26 := fun hu => k141 p25 hu
    let p27 := of_not_ne (fun hu => k82 hu p19 p26)
    let p28 := fun hu => k262 hu p27
    let p29 := fun hu => k248 p8 hu
    let p30 := of_not_ne (fun hu => k45 p28 p29 hu)
    let p31 := fun hu => k173 hu p30
    let p32 := of_not_ne (fun hu => k19 p18 hu p31)
    let p33 := fun hu => k181 p32 hu
    let p34 := of_not_ne (fun hu => k86 p17 p33 hu)
    let p35 := fun hu => k152 hu p34
    let p36 := fun hu => k178 p32 hu
    let p37 := fun hu => k107 hu p3
    let p38 := fun hu => k102 hu a1
    let p39 := of_not_ne (fun hu => k3 hu p37 p38)
    let p40 := fun hu => k109 p39 hu
    let p41 := fun hu => k183 hu p11
    let p42 := fun hu => k618 hu p16 p35 p36 p12 p40 p41
    let p43 := of_not_ne (fun hu => k84 hu p42 a2)
    let p44 := fun hu => k97 hu p43
    let p45 := fun hu => k124 p0 hu
    let p46 := fun hu => k293 hu p43
    let p47 := fun hu => k298 hu p34
    let p48 := of_not_ne (fun hu => k64 p46 hu p47)
    let p49 := fun hu => k245 hu p48
    let p50 := of_not_ne (fun hu => k38 p45 p49 hu)
    let p51 := fun hu => k93 hu p50
    let p52 := of_not_ne (fun hu => k2 p44 hu p51)
    let p53 := fun hu => k95 p52 hu
    let p54 := of_not_ne (fun hu => k42 p13 p53 hu)
    let p55 := fun hu => k258 p54 hu
    let p56 := of_not_ne (fun hu => k524 p8 hu p12 p55)
    let p57 := fun hu => k326 p43 hu
    let p58 := fun hu => k261 p54 hu
    let p59 := of_not_ne (fun hu => k89 p57 hu p58)
    k201 p56 p59
  have k621 : c 7 = 2 → c 46 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k158 a0 hu
    let p2 := of_not_ne (fun hu => k37 hu p0 p1)
    let p3 := fun hu => k155 a0 hu
    let p4 := fun hu => k339 hu
    let p5 := fun hu => k242 p2 hu
    let p6 := fun hu => k340 hu
    let p7 := of_not_ne (fun hu => k85 p5 p6 hu)
    let p8 := fun hu => k211 hu p7
    let p9 := fun hu => k467 hu p8
    let p10 := of_not_ne (fun hu => k473 hu p9)
    let p11 := fun hu => k141 p10 hu
    let p12 := of_not_ne (fun hu => k82 hu p4 p11)
    let p13 := fun hu => k262 hu p12
    let p14 := of_not_ne (fun hu => k620 hu a0 a1)
    let p15 := fun hu => k249 p14 hu
    let p16 := of_not_ne (fun hu => k45 p13 hu p15)
    let p17 := fun hu => k216 hu p16
    let p18 := of_not_ne (fun hu => k614 hu a1)
    let p19 := fun hu => k130 p18 hu
    let p20 := fun hu => k552 hu
    let p21 := of_not_ne (fun hu => k53 p19 hu p20)
    let p22 := fun hu => k265 hu p21
    let p23 := fun hu => k252 p14 hu
    let p24 := of_not_ne (fun hu => k48 hu p22 p23)
    let p25 := fun hu => k174 hu p24
    let p26 := fun hu => k521 hu p17 p15 p25
    let p27 := fun hu => k124 p18 hu
    let p28 := fun hu => k234 hu p14
    let p29 := fun hu => k127 p18 hu
    let p30 := fun hu => k230 hu p2
    let p31 := of_not_ne (fun hu => k35 p30 hu p28)
    let p32 := fun hu => k41 hu p14
    let p33 := of_not_ne (fun hu => k358 p31 p22 p32 p20 hu)
    let p34 := fun hu => k25 hu p33
    let p35 := fun hu => k468 p2 hu p3 p26 p27 p15 p28 p29 p34
    let p36 := fun hu => k172 hu p16
    let p37 := of_not_ne (fun hu => k19 p25 p36 hu)
    let p38 := fun hu => k179 p37 hu
    let p39 := fun hu => k102 hu a0
    let p40 := fun hu => k495 hu p28 p34 p38 p2 p39
    k84 p35 p40 a1
  have k622 : c 20 = 2 → c 48 ≠ 2 → c 46 = 1 → c 12 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k148 hu a2
    let p1 := fun hu => k255 a0 hu
    let p2 := of_not_ne (fun hu => k600 p1 hu a4)
    let p3 := fun hu => k130 p2 hu
    let p4 := fun hu => k551 a1 hu
    let p5 := of_not_ne (fun hu => k53 p3 hu p4)
    let p6 := fun hu => k265 hu p5
    let p7 := fun hu => k252 a0 hu
    let p8 := of_not_ne (fun hu => k48 hu p6 p7)
    let p9 := fun hu => k174 hu p8
    let p10 := fun hu => k387 hu p0 p9 a1
    let p11 := fun hu => k225 hu a2
    let p12 := fun hu => k234 hu a0
    let p13 := fun hu => k456 hu p11 p12 a3
    let p14 := fun hu => k169 hu a2
    let p15 := fun hu => k119 hu a2
    let p16 := fun hu => k121 p2 hu
    let p17 := fun hu => k621 hu a4
    let p18 := of_not_ne (fun hu => k13 p16 hu p17)
    let p19 := fun hu => k101 hu p18
    let p20 := of_not_ne (fun hu => k575 p8 p6 p13 p19 p15 hu a1 a4)
    let p21 := fun hu => k105 hu p20
    let p22 := fun hu => k462 hu p10 p13 p14 p15 p12 p21
    let p23 := fun hu => k461 hu
    let p24 := fun hu => k184 p20 hu
    k37 p22 p23 p24
  have k623 : c 17 ≠ 2 → c 24 = 0 → c 17 ≠ 1 → c 48 ≠ 2 → c 46 = 1 → c 12 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k49 a1 hu
    let p1 := of_not_ne (fun hu => k35 hu a2 a0)
    let p2 := fun hu => k235 p1 hu
    let p3 := fun hu => k264 a1 hu
    let p4 := fun hu => k551 a3 hu
    let p5 := of_not_ne (fun hu => k53 p3 hu p4)
    let p6 := fun hu => k107 hu p5
    let p7 := fun hu => k119 hu a4
    let p8 := fun hu => k230 p1 hu
    let p9 := fun hu => k461 hu
    let p10 := of_not_ne (fun hu => k37 p8 p9 hu)
    let p11 := fun hu => k184 hu p10
    k575 a1 p0 p2 p6 p7 p11 a3 a6
  have k624 : c 24 = 0 → c 23 ≠ 1 → c 17 ≠ 1 → c 48 ≠ 2 → c 46 = 1 → c 12 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k174 hu a0
    let p1 := of_not_ne (fun hu => k614 hu a6)
    let p2 := fun hu => k121 p1 hu
    let p3 := fun hu => k621 hu a6
    let p4 := of_not_ne (fun hu => k13 p2 hu p3)
    let p5 := fun hu => k154 p4 hu
    let p6 := fun hu => k339 hu
    let p7 := fun hu => k461 hu
    let p8 := of_not_ne (fun hu => k623 hu a0 a2 a3 a4 a5 a6)
    let p9 := fun hu => k231 p8 hu
    let p10 := of_not_ne (fun hu => k37 hu p7 p9)
    let p11 := fun hu => k242 p10 hu
    let p12 := fun hu => k340 hu
    let p13 := of_not_ne (fun hu => k85 p11 p12 hu)
    let p14 := fun hu => k211 hu p13
    let p15 := fun hu => k467 hu p14
    let p16 := of_not_ne (fun hu => k473 hu p15)
    let p17 := fun hu => k141 p16 hu
    let p18 := of_not_ne (fun hu => k82 hu p6 p17)
    let p19 := fun hu => k262 hu p18
    let p20 := fun hu => k595 hu p5 p19 a3
    let p21 := of_not_ne (fun hu => k19 p0 p20 hu)
    let p22 := of_not_ne (fun hu => k45 p19 a1 hu)
    k173 p21 p22
  have k625 : c 17 = 2 → c 42 ≠ 2 → c 10 ≠ 2 → c 48 ≠ 2 → c 46 = 1 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k196 hu a0
    let p1 := of_not_ne (fun hu => k614 hu a5)
    let p2 := fun hu => k121 p1 hu
    let p3 := fun hu => k621 hu a5
    let p4 := of_not_ne (fun hu => k13 p2 hu p3)
    let p5 := fun hu => k101 hu p4
    let p6 := fun hu => k36 hu a0
    let p7 := fun hu => k461 hu
    let p8 := fun hu => k231 a0 hu
    let p9 := of_not_ne (fun hu => k37 hu p7 p8)
    let p10 := fun hu => k183 hu p9
    let p11 := fun hu => k571 hu p0 p5 p6 p10 a4
    let p12 := of_not_ne (fun hu => k75 p11 hu a1)
    let p13 := fun hu => k324 p12 hu
    let p14 := fun hu => k169 hu a4
    let p15 := fun hu => k119 hu a4
    let p16 := fun hu => k237 a0 hu
    let p17 := fun hu => k531 hu p14 p15 p16 p10 p11
    let p18 := of_not_ne (fun hu => k79 hu p13 p17)
    let p19 := fun hu => k177 hu p18
    let p20 := fun hu => k154 p4 hu
    let p21 := fun hu => k339 hu
    let p22 := fun hu => k242 p9 hu
    let p23 := fun hu => k340 hu
    let p24 := of_not_ne (fun hu => k85 p22 p23 hu)
    let p25 := fun hu => k211 hu p24
    let p26 := fun hu => k467 hu p25
    let p27 := of_not_ne (fun hu => k473 hu p26)
    let p28 := fun hu => k141 p27 hu
    let p29 := of_not_ne (fun hu => k82 hu p21 p28)
    let p30 := fun hu => k262 hu p29
    let p31 := fun hu => k595 hu p20 p30 a3
    k19 p19 p31 a2
  have k626 : c 48 ≠ 2 → c 46 = 1 → c 25 = 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k253 hu a2
    let p1 := fun hu => k197 hu a2
    let p2 := fun hu => k622 hu a0 a1 p1 a3
    let p3 := of_not_ne (fun hu => k40 p0 hu p2)
    let p4 := fun hu => k251 p3 hu
    let p5 := fun hu => k551 a0 hu
    let p6 := fun hu => k248 p3 hu
    let p7 := fun hu => k233 hu p3
    let p8 := fun hu => k624 hu p6 p7 a0 a1 p1 a3
    let p9 := of_not_ne (fun hu => k48 p8 p4 hu)
    let p10 := fun hu => k330 hu
    let p11 := fun hu => k269 p9 hu
    let p12 := fun hu => k176 hu p9
    let p13 := fun hu => k625 hu p11 p12 a0 a1 a3
    let p14 := of_not_ne (fun hu => k35 hu p7 p13)
    let p15 := fun hu => k230 p14 hu
    let p16 := fun hu => k461 hu
    let p17 := of_not_ne (fun hu => k37 p15 p16 hu)
    let p18 := fun hu => k241 p17 hu
    let p19 := of_not_ne (fun hu => k57 p10 hu p18)
    let p20 := fun hu => k136 hu p19
    let p21 := fun hu => k335 hu
    let p22 := fun hu => k340 hu
    let p23 := fun hu => k243 p17 hu
    let p24 := of_not_ne (fun hu => k85 hu p22 p23)
    let p25 := fun hu => k210 hu p24
    let p26 := fun hu => k329 hu
    let p27 := fun hu => k239 p17 hu
    let p28 := of_not_ne (fun hu => k44 p26 hu p27)
    let p29 := fun hu => k203 hu p28
    let p30 := of_not_ne (fun hu => k27 p25 p29 hu)
    let p31 := fun hu => k209 p30 hu
    let p32 := of_not_ne (fun hu => k65 hu p21 p31)
    let p33 := fun hu => k299 p32 hu
    let p34 := fun hu => k455 hu
    let p35 := of_not_ne (fun hu => k90 p33 hu p34)
    let p36 := fun hu => k318 hu p35
    let p37 := fun hu => k291 hu p35
    let p38 := fun hu => k207 p30 hu
    let p39 := of_not_ne (fun hu => k59 hu p37 p38)
    let p40 := fun hu => k287 hu p39
    let p41 := fun hu => k334 hu
    let p42 := of_not_ne (fun hu => k58 p40 p41 hu)
    let p43 := fun hu => k290 p42 hu
    let p44 := of_not_ne (fun hu => k70 hu p36 p43)
    let p45 := fun hu => k508 hu p44
    let p46 := of_not_ne (fun hu => k11 hu p20 p45)
    let p47 := fun hu => k140 p46 hu
    let p48 := fun hu => k339 hu
    let p49 := of_not_ne (fun hu => k82 p47 p48 hu)
    let p50 := fun hu => k263 hu p49
    let p51 := of_not_ne (fun hu => k574 p9 hu p0 p50)
    let p52 := fun hu => k20 hu p51
    let p53 := fun hu => k184 hu p17
    let p54 := fun hu => k389 hu p4 p5 p52 a0 a3 p53
    let p55 := fun hu => k119 hu a1
    let p56 := of_not_ne (fun hu => k7 p54 p55 hu)
    let p57 := fun hu => k235 p14 hu
    let p58 := fun hu => k148 hu a1
    let p59 := fun hu => k391 p58 hu p54 p4 p5 p52 a0 p53
    let p60 := of_not_ne (fun hu => k61 p57 p59 hu)
    k114 p56 p60
  have k627 : c 18 = 2 → c 4 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k335 hu
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k243 a0 hu
    let p3 := of_not_ne (fun hu => k85 hu p1 p2)
    let p4 := fun hu => k210 hu p3
    let p5 := fun hu => k329 hu
    let p6 := fun hu => k239 a0 hu
    let p7 := of_not_ne (fun hu => k44 p5 hu p6)
    let p8 := fun hu => k203 hu p7
    let p9 := of_not_ne (fun hu => k27 p4 p8 hu)
    let p10 := fun hu => k209 p9 hu
    let p11 := of_not_ne (fun hu => k65 hu p0 p10)
    let p12 := fun hu => k299 p11 hu
    let p13 := fun hu => k455 hu
    let p14 := of_not_ne (fun hu => k90 p12 hu p13)
    let p15 := fun hu => k291 hu p14
    let p16 := fun hu => k207 p9 hu
    let p17 := of_not_ne (fun hu => k59 hu p15 p16)
    let p18 := fun hu => k287 hu p17
    let p19 := fun hu => k334 hu
    let p20 := fun hu => k330 hu
    let p21 := fun hu => k241 a0 hu
    let p22 := of_not_ne (fun hu => k57 p20 hu p21)
    let p23 := fun hu => k136 hu p22
    let p24 := of_not_ne (fun hu => k11 a1 p23 hu)
    let p25 := fun hu => k508 p24 hu
    let p26 := fun hu => k318 hu p14
    let p27 := of_not_ne (fun hu => k70 p25 p26 hu)
    let p28 := fun hu => k290 hu p27
    k58 p18 p19 p28
  have k628 : c 24 = 2 → c 23 ≠ 0 → c 6 ≠ 2 → c 46 = 1 → c 20 ≠ 0 → c 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k461 hu
    let p1 := fun hu => k339 hu
    let p2 := fun hu => k252 hu a0
    let p3 := of_not_ne (fun hu => k40 a4 hu p2)
    let p4 := fun hu => k248 p3 hu
    let p5 := of_not_ne (fun hu => k45 a1 p4 hu)
    let p6 := fun hu => k263 p5 hu
    let p7 := of_not_ne (fun hu => k82 hu p1 p6)
    let p8 := fun hu => k140 hu p7
    let p9 := fun hu => k627 hu p8
    let p10 := of_not_ne (fun hu => k37 hu p0 p9)
    let p11 := fun hu => k230 hu p10
    let p12 := fun hu => k233 hu p3
    let p13 := of_not_ne (fun hu => k35 p11 p12 hu)
    let p14 := fun hu => k196 hu p13
    let p15 := fun hu => k183 hu p10
    let p16 := fun hu => k571 hu p14 a5 p11 p15 a3
    let p17 := fun hu => k269 a0 hu
    let p18 := of_not_ne (fun hu => k75 p16 hu p17)
    let p19 := of_not_ne (fun hu => k618 a3 p14 a2 hu p11 p16 p15)
    k324 p18 p19
  have k629 : c 46 = 1 → c 25 = 0 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k253 hu a1
    let p1 := fun hu => k270 a1 hu
    let p2 := fun hu => k552 hu
    let p3 := of_not_ne (fun hu => k53 p1 hu p2)
    let p4 := fun hu => k265 hu p3
    let p5 := fun hu => k52 a1 hu
    let p6 := of_not_ne (fun hu => k600 p5 hu a2)
    let p7 := fun hu => k121 p6 hu
    let p8 := fun hu => k621 hu a2
    let p9 := of_not_ne (fun hu => k13 p7 hu p8)
    let p10 := fun hu => k154 p9 hu
    let p11 := of_not_ne (fun hu => k626 hu a0 a1 a2)
    let p12 := fun hu => k220 hu p11
    let p13 := of_not_ne (fun hu => k28 hu p10 p12)
    let p14 := fun hu => k215 p13 hu
    let p15 := fun hu => k152 hu p11
    let p16 := fun hu => k107 hu p3
    let p17 := fun hu => k628 hu p14 p15 a0 p0 p16
    let p18 := of_not_ne (fun hu => k48 hu p4 p17)
    let p19 := fun hu => k124 p6 hu
    let p20 := of_not_ne (fun hu => k344 p18 p2 hu p19 p11 p8)
    let p21 := fun hu => k249 hu p20
    let p22 := of_not_ne (fun hu => k40 p0 hu p21)
    let p23 := fun hu => k461 hu
    let p24 := fun hu => k339 hu
    let p25 := fun hu => k263 p20 hu
    let p26 := of_not_ne (fun hu => k82 hu p24 p25)
    let p27 := fun hu => k140 hu p26
    let p28 := fun hu => k627 hu p27
    let p29 := of_not_ne (fun hu => k37 hu p23 p28)
    let p30 := fun hu => k230 hu p29
    let p31 := of_not_ne (fun hu => k524 p22 hu p30 p5)
    let p32 := fun hu => k174 hu p18
    let p33 := fun hu => k182 hu p11
    let p34 := of_not_ne (fun hu => k19 p32 hu p33)
    let p35 := fun hu => k178 p34 hu
    let p36 := fun hu => k267 p18 hu
    let p37 := fun hu => k183 hu p29
    let p38 := of_not_ne (fun hu => k618 a0 hu p15 p35 p30 p36 p37)
    k26 p31 p38
  have k630 : c 48 = 2 → c 17 ≠ 0 → c 25 ≠ 2 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k552 hu
    let p1 := of_not_ne (fun hu => k600 a2 hu a3)
    let p2 := fun hu => k130 p1 hu
    let p3 := of_not_ne (fun hu => k53 p2 hu p0)
    let p4 := fun hu => k271 hu p3
    let p5 := of_not_ne (fun hu => k51 hu p4 a2)
    let p6 := fun hu => k253 hu p5
    let p7 := fun hu => k629 hu p5 a3
    let p8 := of_not_ne (fun hu => k84 hu p7 a3)
    let p9 := fun hu => k220 hu a0
    let p10 := fun hu => k88 hu a0
    let p11 := fun hu => k10 p1 hu
    let p12 := of_not_ne (fun hu => k528 p8 hu p9 p10 p5 p11)
    let p13 := fun hu => k192 hu p12
    let p14 := fun hu => k524 hu p13 a1 a2
    let p15 := of_not_ne (fun hu => k40 p6 p14 hu)
    let p16 := fun hu => k249 p15 hu
    let p17 := fun hu => k124 p1 hu
    let p18 := fun hu => k621 hu a3
    let p19 := fun hu => k344 hu p0 p16 p17 a0 p18
    let p20 := fun hu => k265 hu p3
    let p21 := fun hu => k252 p15 hu
    k48 p19 p20 p21
  have k631 : c 18 = 0 → c 25 ≠ 2 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k339 hu
    let p1 := fun hu => k242 a0 hu
    let p2 := fun hu => k340 hu
    let p3 := of_not_ne (fun hu => k85 p1 p2 hu)
    let p4 := fun hu => k211 hu p3
    let p5 := fun hu => k467 hu p4
    let p6 := of_not_ne (fun hu => k473 hu p5)
    let p7 := fun hu => k141 p6 hu
    let p8 := of_not_ne (fun hu => k82 hu p0 p7)
    let p9 := fun hu => k262 hu p8
    let p10 := of_not_ne (fun hu => k600 a1 hu a2)
    let p11 := fun hu => k130 p10 hu
    let p12 := fun hu => k552 hu
    let p13 := of_not_ne (fun hu => k53 p11 hu p12)
    let p14 := fun hu => k271 hu p13
    let p15 := of_not_ne (fun hu => k51 hu p14 a1)
    let p16 := fun hu => k253 hu p15
    let p17 := fun hu => k230 hu a0
    let p18 := fun hu => k265 hu p13
    let p19 := fun hu => k629 hu p15 a2
    let p20 := of_not_ne (fun hu => k84 hu p19 a2)
    let p21 := fun hu => k326 p20 hu
    let p22 := fun hu => k127 p10 hu
    let p23 := fun hu => k630 hu p17 a1 a2
    let p24 := fun hu => k621 hu a2
    let p25 := of_not_ne (fun hu => k417 p20 hu p10 p23 p24)
    let p26 := fun hu => k96 p25 hu
    let p27 := of_not_ne (fun hu => k42 p22 hu p26)
    let p28 := fun hu => k260 p27 hu
    let p29 := of_not_ne (fun hu => k89 p21 p28 hu)
    let p30 := fun hu => k202 hu p29
    let p31 := fun hu => k358 hu p18 p16 p12 p30
    let p32 := of_not_ne (fun hu => k35 p17 p31 hu)
    let p33 := fun hu => k234 p32 hu
    let p34 := of_not_ne (fun hu => k40 p16 hu p33)
    let p35 := fun hu => k248 p34 hu
    let p36 := of_not_ne (fun hu => k45 p9 p35 hu)
    let p37 := fun hu => k156 hu a0
    let p38 := of_not_ne (fun hu => k13 p37 hu p24)
    let p39 := fun hu => k154 p38 hu
    let p40 := fun hu => k595 hu p39 p9 p23
    let p41 := fun hu => k101 hu p38
    let p42 := of_not_ne (fun hu => k598 p36 hu p40 p18 p41 p28 p26 p16 a1 a0 a2)
    let p43 := fun hu => k197 hu p15
    let p44 := of_not_ne (fun hu => k23 p43 hu p30)
    let p45 := fun hu => k192 p44 hu
    let p46 := fun hu => k217 hu p36
    let p47 := fun hu => k10 p10 hu
    let p48 := of_not_ne (fun hu => k528 p20 p45 p46 hu p15 p47)
    k151 p42 p48
  have k632 : c 48 ≠ 2 → c 25 ≠ 2 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k600 a1 hu a2)
    let p1 := fun hu => k130 p0 hu
    let p2 := fun hu => k551 a0 hu
    let p3 := of_not_ne (fun hu => k53 p1 hu p2)
    let p4 := fun hu => k271 hu p3
    let p5 := of_not_ne (fun hu => k51 hu p4 a1)
    let p6 := fun hu => k629 hu p5 a2
    let p7 := of_not_ne (fun hu => k84 hu p6 a2)
    let p8 := fun hu => k326 p7 hu
    let p9 := fun hu => k127 p0 hu
    let p10 := fun hu => k621 hu a2
    let p11 := of_not_ne (fun hu => k417 p7 hu p0 a0 p10)
    let p12 := fun hu => k96 p11 hu
    let p13 := of_not_ne (fun hu => k42 p9 hu p12)
    let p14 := fun hu => k260 p13 hu
    let p15 := fun hu => k631 hu a1 a2
    let p16 := fun hu => k461 hu
    let p17 := of_not_ne (fun hu => k37 p15 p16 hu)
    let p18 := of_not_ne (fun hu => k577 hu a1 p12 p17 a0 a2)
    let p19 := fun hu => k202 p18 hu
    k89 p8 p14 p19
  have k633 : c 25 ≠ 2 → c 46 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k552 hu
    let p1 := fun hu => k631 hu a0 a1
    let p2 := fun hu => k461 hu
    let p3 := of_not_ne (fun hu => k37 p1 p2 hu)
    let p4 := of_not_ne (fun hu => k627 p3 hu)
    let p5 := fun hu => k140 p4 hu
    let p6 := fun hu => k339 hu
    let p7 := of_not_ne (fun hu => k82 p5 p6 hu)
    let p8 := fun hu => k263 hu p7
    let p9 := of_not_ne (fun hu => k600 a0 hu a1)
    let p10 := fun hu => k124 p9 hu
    let p11 := of_not_ne (fun hu => k632 hu a0 a1)
    let p12 := fun hu => k621 hu a1
    let p13 := fun hu => k344 hu p0 p8 p10 p11 p12
    let p14 := fun hu => k130 p9 hu
    let p15 := of_not_ne (fun hu => k53 p14 hu p0)
    let p16 := fun hu => k265 hu p15
    let p17 := of_not_ne (fun hu => k48 p13 p16 hu)
    let p18 := fun hu => k121 p9 hu
    let p19 := of_not_ne (fun hu => k13 p18 hu p12)
    let p20 := fun hu => k154 p19 hu
    let p21 := of_not_ne (fun hu => k521 p11 p20 p8 hu)
    let p22 := fun hu => k20 p21 hu
    let p23 := of_not_ne (fun hu => k630 p11 hu a0 a1)
    let p24 := fun hu => k232 p23 hu
    k574 p17 p22 p24 p8
  have k634 : c 18 ≠ 0 → c 18 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k37 a0 hu a1)
    k461 p0
  have k635 : c 26 ≠ 1 → c 26 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k53 a1 a0 hu)
    k552 p0
  have k636 : c 44 ≠ 0 → c 44 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k82 a0 hu a1)
    k339 p0
  have k637 : c 47 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k85 a0 hu a1)
    k340 p0
  have k638 : c 24 = 0 → c 48 = 2 → c 7 ≠ 2 → c 23 ≠ 2 → c 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k344 a0 hu a3 a4 a1 a2)
    k552 p0
  have k639 : c 20 ≠ 1 → c 17 = 0 → c 24 ≠ 0 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k348 a1 hu a2 a0 a3)
    k552 p0
  have k640 : c 17 = 1 → c 20 ≠ 0 → c 12 ≠ 2 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k358 a0 a3 a1 hu a2)
    k552 p0
  have k641 : c 12 ≠ 1 → c 17 ≠ 2 → c 20 ≠ 0 → c 12 ≠ 2 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k399 a3 a0 hu a2 a4 a1)
    k552 p0
  have k642 : c 46 = 0 → c 34 ≠ 2 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k97 hu a0
    let p1 := of_not_ne (fun hu => k614 hu a2)
    let p2 := fun hu => k127 p1 hu
    let p3 := of_not_ne (fun hu => k633 hu a2)
    let p4 := fun hu => k258 hu p3
    let p5 := of_not_ne (fun hu => k42 p2 hu p4)
    let p6 := fun hu => k95 hu p5
    let p7 := fun hu => k124 p1 hu
    let p8 := fun hu => k293 hu a0
    let p9 := of_not_ne (fun hu => k64 p8 hu a1)
    let p10 := fun hu => k245 hu p9
    let p11 := of_not_ne (fun hu => k38 p7 p10 hu)
    let p12 := fun hu => k93 hu p11
    k2 p0 p6 p12
  have k643 : c 18 = 2 → c 48 = 2 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k298 hu a1
    let p1 := fun hu => k642 hu p0 a2
    let p2 := of_not_ne (fun hu => k84 p1 hu a2)
    let p3 := fun hu => k327 p2 hu
    let p4 := of_not_ne (fun hu => k627 a0 hu)
    let p5 := fun hu => k140 p4 hu
    let p6 := of_not_ne (fun hu => k636 p5 hu)
    let p7 := fun hu => k263 hu p6
    let p8 := fun hu => k351 p7 p2 a1 hu a0
    let p9 := of_not_ne (fun hu => k89 hu p3 p8)
    let p10 := fun hu => k200 hu p9
    let p11 := of_not_ne (fun hu => k633 hu a2)
    let p12 := fun hu => k199 hu p11
    let p13 := of_not_ne (fun hu => k23 p10 hu p12)
    let p14 := of_not_ne (fun hu => k586 a0 hu a2)
    let p15 := fun hu => k124 p14 hu
    let p16 := fun hu => k98 hu p2
    let p17 := fun hu => k258 hu p11
    let p18 := fun hu => k158 hu a0
    let p19 := fun hu => k345 hu p15 p16 p17 p18
    let p20 := fun hu => k220 hu a1
    let p21 := of_not_ne (fun hu => k28 hu p19 p20)
    let p22 := fun hu => k215 p21 hu
    let p23 := of_not_ne (fun hu => k45 p22 hu p7)
    let p24 := fun hu => k248 hu p23
    let p25 := fun hu => k638 hu a1 p18 p7 p15
    let p26 := fun hu => k639 p24 hu p25 p12
    let p27 := fun hu => k231 hu a0
    let p28 := of_not_ne (fun hu => k35 p26 hu p27)
    k195 p13 p28
  have k644 : c 48 = 2 → c 46 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k298 hu a0
    let p1 := fun hu => k642 hu p0 a1
    let p2 := of_not_ne (fun hu => k84 p1 hu a1)
    let p3 := of_not_ne (fun hu => k633 hu a1)
    let p4 := fun hu => k199 hu p3
    let p5 := fun hu => k152 hu a0
    let p6 := fun hu => k643 hu a0 a1
    let p7 := of_not_ne (fun hu => k634 hu p6)
    let p8 := fun hu => k230 hu p7
    let p9 := of_not_ne (fun hu => k614 hu a1)
    let p10 := fun hu => k121 p9 hu
    let p11 := fun hu => k621 hu a1
    let p12 := of_not_ne (fun hu => k13 p10 hu p11)
    let p13 := fun hu => k101 hu p12
    let p14 := fun hu => k183 hu p7
    let p15 := fun hu => k571 hu p4 p13 p8 p14 p2
    let p16 := of_not_ne (fun hu => k618 p2 p4 p5 hu p8 p15 p14)
    let p17 := fun hu => k178 hu p16
    let p18 := fun hu => k182 hu a0
    let p19 := of_not_ne (fun hu => k19 hu p17 p18)
    let p20 := fun hu => k174 p19 hu
    let p21 := fun hu => k130 p9 hu
    let p22 := of_not_ne (fun hu => k635 hu p21)
    let p23 := fun hu => k265 hu p22
    let p24 := fun hu => k324 hu p16
    let p25 := of_not_ne (fun hu => k75 p15 p24 hu)
    let p26 := fun hu => k269 hu p25
    k48 p20 p23 p26
  have k645 : c 24 = 2 → c 46 = 1 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k614 hu a2)
    let p1 := fun hu => k124 p0 hu
    let p2 := fun hu => k98 hu a1
    let p3 := of_not_ne (fun hu => k633 hu a2)
    let p4 := fun hu => k258 hu p3
    let p5 := fun hu => k621 hu a2
    let p6 := fun hu => k345 hu p1 p2 p4 p5
    let p7 := fun hu => k644 hu a2
    let p8 := fun hu => k579 p3 p4 hu p7 a2
    let p9 := of_not_ne (fun hu => k634 hu p8)
    let p10 := fun hu => k230 hu p9
    let p11 := fun hu => k269 a0 hu
    let p12 := fun hu => k176 hu a0
    let p13 := fun hu => k625 hu p11 p12 p7 a1 a2
    let p14 := of_not_ne (fun hu => k35 p10 hu p13)
    let p15 := fun hu => k199 hu p3
    let p16 := fun hu => k50 hu a0
    let p17 := of_not_ne (fun hu => k640 p14 hu p15 p16)
    let p18 := fun hu => k247 p17 hu
    let p19 := fun hu => k595 hu p6 p18 p7
    let p20 := of_not_ne (fun hu => k19 hu p19 p12)
    let p21 := fun hu => k121 p0 hu
    let p22 := of_not_ne (fun hu => k13 p21 hu p5)
    let p23 := fun hu => k101 hu p22
    let p24 := fun hu => k183 hu p9
    let p25 := fun hu => k571 hu p15 p23 p10 p24 a1
    let p26 := of_not_ne (fun hu => k75 p25 hu p11)
    let p27 := fun hu => k324 p26 hu
    let p28 := of_not_ne (fun hu => k618 a1 p15 hu p27 p10 p25 p24)
    let p29 := fun hu => k146 p28 hu
    let p30 := of_not_ne (fun hu => k79 hu p27 p29)
    k177 p20 p30
  have k646 : c 24 = 0 → c 46 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k174 hu a0
    let p1 := of_not_ne (fun hu => k614 hu a1)
    let p2 := fun hu => k121 p1 hu
    let p3 := fun hu => k621 hu a1
    let p4 := of_not_ne (fun hu => k13 p2 hu p3)
    let p5 := fun hu => k154 p4 hu
    let p6 := of_not_ne (fun hu => k633 hu a1)
    let p7 := fun hu => k258 hu p6
    let p8 := fun hu => k644 hu a1
    let p9 := fun hu => k579 p6 p7 hu p8 a1
    let p10 := of_not_ne (fun hu => k634 hu p9)
    let p11 := fun hu => k242 p10 hu
    let p12 := of_not_ne (fun hu => k637 p11 hu)
    let p13 := fun hu => k211 hu p12
    let p14 := fun hu => k467 hu p13
    let p15 := of_not_ne (fun hu => k473 hu p14)
    let p16 := fun hu => k141 p15 hu
    let p17 := of_not_ne (fun hu => k636 hu p16)
    let p18 := fun hu => k262 hu p17
    let p19 := fun hu => k595 hu p5 p18 p8
    let p20 := of_not_ne (fun hu => k19 p0 p19 hu)
    let p21 := fun hu => k250 hu a0
    let p22 := fun hu => k255 hu p6
    let p23 := of_not_ne (fun hu => k40 p21 hu p22)
    let p24 := fun hu => k248 p23 hu
    let p25 := of_not_ne (fun hu => k45 p18 p24 hu)
    k173 p20 p25
  have k647 : c 46 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k633 hu a0)
    let p1 := fun hu => k258 hu p0
    let p2 := fun hu => k644 hu a0
    let p3 := fun hu => k579 p0 p1 hu p2 a0
    let p4 := of_not_ne (fun hu => k634 hu p3)
    let p5 := fun hu => k183 hu p4
    let p6 := fun hu => k646 hu a0
    let p7 := of_not_ne (fun hu => k614 hu a0)
    let p8 := fun hu => k130 p7 hu
    let p9 := of_not_ne (fun hu => k635 hu p8)
    let p10 := fun hu => k265 hu p9
    let p11 := of_not_ne (fun hu => k48 p6 p10 hu)
    let p12 := fun hu => k269 p11 hu
    let p13 := fun hu => k121 p7 hu
    let p14 := fun hu => k621 hu a0
    let p15 := of_not_ne (fun hu => k13 p13 hu p14)
    let p16 := fun hu => k154 p15 hu
    let p17 := fun hu => k242 p4 hu
    let p18 := of_not_ne (fun hu => k637 p17 hu)
    let p19 := fun hu => k211 hu p18
    let p20 := fun hu => k467 hu p19
    let p21 := of_not_ne (fun hu => k473 hu p20)
    let p22 := fun hu => k141 p21 hu
    let p23 := of_not_ne (fun hu => k636 hu p22)
    let p24 := fun hu => k262 hu p23
    let p25 := fun hu => k595 hu p16 p24 p2
    let p26 := fun hu => k176 hu p11
    let p27 := of_not_ne (fun hu => k19 hu p25 p26)
    let p28 := fun hu => k177 p27 hu
    let p29 := fun hu => k180 p27 hu
    let p30 := of_not_ne (fun hu => k86 p29 hu p2)
    let p31 := fun hu => k151 hu p30
    let p32 := fun hu => k101 hu p15
    let p33 := fun hu => k596 hu p12 p28 p31 p32 p5 a0
    let p34 := of_not_ne (fun hu => k21 p5 hu p33)
    let p35 := fun hu => k645 p11 hu a0
    let p36 := of_not_ne (fun hu => k84 hu p35 a0)
    let p37 := of_not_ne (fun hu => k597 p36 hu p12 p28 p31)
    k189 p34 p37
  have k648 : c 0 = 2 → False := fun a0 =>
    let p0 := fun hu => k99 a0 hu
    k647 p0
  have k649 : c 2 = 2 → False := fun a0 =>
    let p0 := fun hu => k120 a0 hu
    k647 p0
  have k650 : c 6 = 2 → False := fun a0 =>
    let p0 := fun hu => k149 a0 hu
    k647 p0
  have k651 : c 9 = 2 → False := fun a0 =>
    let p0 := fun hu => k170 a0 hu
    k647 p0
  have k652 : c 15 = 2 → False := fun a0 =>
    let p0 := fun hu => k226 a0 hu
    k647 p0
  have k653 : c 34 = 2 → False := fun a0 =>
    let p0 := fun hu => k295 a0 hu
    k647 p0
  have k654 : c 49 = 2 → False := fun a0 =>
    let p0 := fun hu => k328 hu a0
    k647 p0
  have k655 : c 15 ≠ 1 → c 33 ≠ 1 → c 12 ≠ 2 → c 17 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k652 hu
    let p1 := of_not_ne (fun hu => k31 hu a0 p0)
    let p2 := fun hu => k221 p1 hu
    let p3 := fun hu => k374 hu a0 p2 a2
    let p4 := of_not_ne (fun hu => k35 a3 p3 hu)
    let p5 := of_not_ne (fun hu => k61 p2 a1 hu)
    k237 p4 p5
  have k656 : c 1 ≠ 1 → c 7 ≠ 0 → c 19 ≠ 0 → c 11 ≠ 0 → c 1 ≠ 0 → c 12 ≠ 2 → c 20 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k253 a6 hu
    let p1 := fun hu => k568 hu a0 a1
    let p2 := of_not_ne (fun hu => k3 a4 a0 hu)
    let p3 := fun hu => k105 p2 hu
    let p4 := of_not_ne (fun hu => k21 a3 hu p3)
    let p5 := fun hu => k186 p4 hu
    let p6 := fun hu => k232 hu a6
    let p7 := of_not_ne (fun hu => k655 hu p5 a5 p6)
    let p8 := fun hu => k192 hu p7
    let p9 := of_not_ne (fun hu => k23 hu p8 a5)
    let p10 := fun hu => k200 p9 hu
    let p11 := fun hu => k654 hu
    let p12 := of_not_ne (fun hu => k89 p10 hu p11)
    let p13 := fun hu => k260 hu p12
    let p14 := fun hu => k648 hu
    let p15 := fun hu => k433 hu p13 a2 p14
    let p16 := of_not_ne (fun hu => k9 hu p1 p15)
    let p17 := fun hu => k130 p16 hu
    let p18 := of_not_ne (fun hu => k635 hu p17)
    let p19 := fun hu => k271 hu p18
    let p20 := fun hu => k127 p16 hu
    let p21 := of_not_ne (fun hu => k42 p20 p13 hu)
    let p22 := fun hu => k258 p21 hu
    k51 p0 p19 p22
  have k657 : c 7 ≠ 0 → c 19 ≠ 0 → c 11 ≠ 0 → c 42 = 0 → c 12 ≠ 2 → c 20 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k649 hu
    let p1 := fun hu => k109 hu a3
    let p2 := of_not_ne (fun hu => k656 hu a0 a1 a2 p1 a4 a5)
    let p3 := fun hu => k6 p2 hu
    let p4 := of_not_ne (fun hu => k479 a3 p0 hu a2 p3)
    let p5 := fun hu => k652 hu
    let p6 := of_not_ne (fun hu => k519 p4 a2 p5 hu)
    let p7 := fun hu => k201 p6 hu
    let p8 := fun hu => k654 hu
    let p9 := of_not_ne (fun hu => k89 hu p7 p8)
    let p10 := fun hu => k259 hu p9
    let p11 := fun hu => k107 p2 hu
    let p12 := of_not_ne (fun hu => k635 p11 hu)
    let p13 := fun hu => k130 hu p12
    let p14 := fun hu => k101 p2 hu
    let p15 := of_not_ne (fun hu => k13 a0 p14 hu)
    let p16 := fun hu => k123 hu p15
    let p17 := of_not_ne (fun hu => k9 p13 hu p16)
    let p18 := fun hu => k128 p17 hu
    let p19 := fun hu => k253 a5 hu
    let p20 := fun hu => k198 p6 hu
    let p21 := of_not_ne (fun hu => k51 p19 p20 hu)
    let p22 := fun hu => k258 hu p21
    k42 p10 p18 p22
  have k658 : c 3 = 0 → c 21 ≠ 1 → c 25 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k130 a0 hu
    let p1 := of_not_ne (fun hu => k635 hu p0)
    let p2 := fun hu => k271 hu p1
    let p3 := fun hu => k127 a0 hu
    let p4 := of_not_ne (fun hu => k42 p3 a1 hu)
    let p5 := fun hu => k258 p4 hu
    k51 a2 p2 p5
  have k659 : c 19 = 0 → c 23 ≠ 2 → c 48 ≠ 0 → c 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k244 a0 hu
    let p1 := fun hu => k653 hu
    let p2 := of_not_ne (fun hu => k64 p0 hu p1)
    let p3 := fun hu => k212 hu a0
    let p4 := fun hu => k487 hu p3 a1 a3
    let p5 := of_not_ne (fun hu => k86 a2 hu p4)
    k297 p2 p5
  have k660 : c 12 = 1 → c 12 ≠ 2 → c 20 = 0 → c 23 ≠ 2 → c 48 ≠ 0 → c 10 ≠ 1 → c 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k192 a0 hu
    let p1 := fun hu => k232 hu a2
    let p2 := of_not_ne (fun hu => k655 p0 hu a1 p1)
    let p3 := fun hu => k113 hu p2
    let p4 := fun hu => k649 hu
    let p5 := of_not_ne (fun hu => k7 hu p3 p4)
    let p6 := fun hu => k63 p2 hu
    let p7 := fun hu => k195 a0 hu
    let p8 := of_not_ne (fun hu => k35 p1 p7 hu)
    let p9 := fun hu => k231 p8 hu
    let p10 := of_not_ne (fun hu => k634 hu p9)
    let p11 := fun hu => k183 hu p10
    let p12 := of_not_ne (fun hu => k529 p5 hu p6 p11)
    let p13 := fun hu => k156 hu p10
    let p14 := fun hu => k659 hu a3 a4 a5
    let p15 := fun hu => k657 p13 p14 p11 hu a1 a2
    let p16 := of_not_ne (fun hu => k75 p15 hu a6)
    k321 p12 p16
  have k661 : c 12 ≠ 2 → c 14 ≠ 1 → c 20 = 0 → c 23 ≠ 2 → c 48 ≠ 0 → c 10 ≠ 1 → c 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k649 hu
    let p1 := fun hu => k660 hu a0 a2 a3 a4 a5 a6
    let p2 := of_not_ne (fun hu => k23 hu p1 a0)
    let p3 := fun hu => k191 p2 hu
    let p4 := fun hu => k652 hu
    let p5 := of_not_ne (fun hu => k31 p3 hu p4)
    let p6 := fun hu => k222 p5 hu
    let p7 := fun hu => k200 p2 hu
    let p8 := fun hu => k654 hu
    let p9 := of_not_ne (fun hu => k89 p7 hu p8)
    let p10 := fun hu => k260 hu p9
    let p11 := fun hu => k253 a2 hu
    let p12 := fun hu => k658 hu p10 p11
    let p13 := fun hu => k659 hu a3 a4 a5
    let p14 := fun hu => k648 hu
    let p15 := fun hu => k433 hu p10 p13 p14
    let p16 := of_not_ne (fun hu => k9 p12 hu p15)
    let p17 := of_not_ne (fun hu => k434 p16 p13 a1 hu)
    let p18 := fun hu => k158 p17 hu
    let p19 := of_not_ne (fun hu => k634 hu p18)
    let p20 := fun hu => k183 hu p19
    let p21 := fun hu => k102 hu p17
    let p22 := fun hu => k479 hu p0 p6 p20 p21
    let p23 := fun hu => k15 hu p17
    let p24 := of_not_ne (fun hu => k568 p16 hu p23)
    let p25 := fun hu => k110 p24 hu
    k75 p22 p25 a6
  have k662 : c 23 ≠ 2 → c 10 ≠ 1 → c 24 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k649 hu
    let p1 := of_not_ne (fun hu => k574 a2 a1 hu a0)
    let p2 := fun hu => k232 hu p1
    let p3 := fun hu => k176 hu a2
    let p4 := of_not_ne (fun hu => k19 hu a1 p3)
    let p5 := fun hu => k171 p4 hu
    let p6 := of_not_ne (fun hu => k45 p5 hu a0)
    let p7 := fun hu => k216 hu p6
    let p8 := fun hu => k180 p4 hu
    let p9 := fun hu => k269 a2 hu
    let p10 := of_not_ne (fun hu => k661 hu p7 p1 a0 p8 a1 p9)
    let p11 := fun hu => k196 p10 hu
    let p12 := of_not_ne (fun hu => k35 p2 hu p11)
    let p13 := fun hu => k236 p12 hu
    let p14 := fun hu => k253 p1 hu
    let p15 := fun hu => k199 p10 hu
    let p16 := of_not_ne (fun hu => k51 p14 hu p15)
    let p17 := fun hu => k257 hu p16
    let p18 := fun hu => k658 hu p17 p14
    let p19 := fun hu => k659 hu a0 p8 a1
    let p20 := fun hu => k648 hu
    let p21 := fun hu => k433 hu p17 p19 p20
    let p22 := of_not_ne (fun hu => k9 p18 hu p21)
    let p23 := of_not_ne (fun hu => k434 p22 p19 p7 hu)
    let p24 := fun hu => k158 p23 hu
    let p25 := of_not_ne (fun hu => k634 hu p24)
    let p26 := fun hu => k183 hu p25
    let p27 := fun hu => k102 hu p23
    let p28 := fun hu => k479 hu p0 p13 p26 p27
    let p29 := fun hu => k15 hu p23
    let p30 := of_not_ne (fun hu => k568 p22 hu p29)
    let p31 := fun hu => k110 p30 hu
    k75 p28 p31 p9
  have k663 : c 1 = 2 → c 3 ≠ 0 → c 21 ≠ 1 → c 23 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k6 hu a0
    let p1 := fun hu => k263 a3 hu
    let p2 := of_not_ne (fun hu => k636 hu p1)
    let p3 := fun hu => k140 hu p2
    let p4 := fun hu => k627 hu p3
    let p5 := of_not_ne (fun hu => k634 hu p4)
    let p6 := fun hu => k156 hu p5
    let p7 := fun hu => k568 hu p0 p6
    let p8 := of_not_ne (fun hu => k9 a1 p7 hu)
    let p9 := fun hu => k648 hu
    let p10 := of_not_ne (fun hu => k433 p8 a2 hu p9)
    let p11 := fun hu => k102 a0 hu
    let p12 := of_not_ne (fun hu => k13 p6 hu p11)
    let p13 := fun hu => k217 hu a3
    let p14 := of_not_ne (fun hu => k554 p12 hu p13 a1)
    k39 p10 p14
  have k664 : c 12 = 2 → c 25 ≠ 0 → c 23 = 2 → c 42 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k649 hu
    let p1 := fun hu => k263 a2 hu
    let p2 := of_not_ne (fun hu => k636 hu p1)
    let p3 := fun hu => k140 hu p2
    let p4 := fun hu => k627 hu p3
    let p5 := of_not_ne (fun hu => k634 hu p4)
    let p6 := fun hu => k183 hu p5
    let p7 := fun hu => k193 a0 hu
    let p8 := fun hu => k26 hu a0
    let p9 := fun hu => k519 hu p6 p7 p8
    let p10 := fun hu => k199 a0 hu
    let p11 := of_not_ne (fun hu => k51 a1 hu p10)
    let p12 := fun hu => k257 hu p11
    let p13 := fun hu => k658 hu p12 a1
    let p14 := fun hu => k663 hu p13 p12 a2
    let p15 := fun hu => k479 hu p0 p9 p6 p14
    let p16 := fun hu => k271 p11 hu
    let p17 := of_not_ne (fun hu => k635 p16 hu)
    let p18 := fun hu => k106 hu p17
    let p19 := of_not_ne (fun hu => k3 p18 hu p14)
    let p20 := fun hu => k110 p19 hu
    k75 p15 p20 a3
  have k665 : c 21 ≠ 1 → c 3 ≠ 1 → c 25 ≠ 0 → c 23 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k263 a3 hu
    let p1 := of_not_ne (fun hu => k636 hu p0)
    let p2 := fun hu => k140 hu p1
    let p3 := fun hu => k627 hu p2
    let p4 := of_not_ne (fun hu => k634 hu p3)
    let p5 := fun hu => k156 hu p4
    let p6 := fun hu => k658 hu a0 a2
    let p7 := of_not_ne (fun hu => k9 p6 a1 hu)
    let p8 := fun hu => k648 hu
    let p9 := of_not_ne (fun hu => k433 p7 a0 hu p8)
    let p10 := fun hu => k39 p9 hu
    let p11 := fun hu => k217 hu a3
    let p12 := fun hu => k554 hu p10 p11 p6
    let p13 := fun hu => k123 p7 hu
    k13 p5 p12 p13
  have k666 : c 42 = 1 → c 12 ≠ 2 → c 25 ≠ 0 → c 23 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k321 hu a0
    let p1 := fun hu => k110 hu a0
    let p2 := fun hu => k263 a3 hu
    let p3 := of_not_ne (fun hu => k636 hu p2)
    let p4 := fun hu => k140 hu p3
    let p5 := fun hu => k627 hu p4
    let p6 := of_not_ne (fun hu => k634 hu p5)
    let p7 := fun hu => k156 hu p6
    let p8 := fun hu => k568 hu p1 p7
    let p9 := of_not_ne (fun hu => k665 hu p8 a2 a3)
    let p10 := fun hu => k260 p9 hu
    let p11 := fun hu => k654 hu
    let p12 := of_not_ne (fun hu => k89 hu p10 p11)
    let p13 := fun hu => k200 hu p12
    let p14 := of_not_ne (fun hu => k23 p13 hu a1)
    let p15 := fun hu => k192 p14 hu
    let p16 := fun hu => k230 hu p6
    let p17 := of_not_ne (fun hu => k655 p15 hu a1 p16)
    let p18 := fun hu => k63 p17 hu
    let p19 := fun hu => k183 hu p6
    let p20 := fun hu => k529 hu p0 p18 p19
    let p21 := fun hu => k113 hu p17
    let p22 := fun hu => k649 hu
    k7 p20 p21 p22
  have k667 : c 20 = 0 → c 23 = 2 → c 42 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k253 a0 hu
    let p1 := fun hu => k664 hu p0 a1 a2
    let p2 := fun hu => k666 hu p1 p0 a1
    let p3 := of_not_ne (fun hu => k75 hu p2 a2)
    let p4 := fun hu => k649 hu
    let p5 := fun hu => k263 a1 hu
    let p6 := of_not_ne (fun hu => k636 hu p5)
    let p7 := fun hu => k140 hu p6
    let p8 := fun hu => k627 hu p7
    let p9 := of_not_ne (fun hu => k634 hu p8)
    let p10 := fun hu => k183 hu p9
    let p11 := fun hu => k156 hu p9
    let p12 := of_not_ne (fun hu => k657 p11 hu p10 p3 p1 a0)
    let p13 := fun hu => k124 hu p12
    let p14 := fun hu => k39 p12 hu
    let p15 := fun hu => k648 hu
    let p16 := fun hu => k402 hu p13 p14 p15
    let p17 := fun hu => k663 hu p13 p16 a1
    let p18 := of_not_ne (fun hu => k479 p3 p4 hu p10 p17)
    let p19 := fun hu => k652 hu
    let p20 := of_not_ne (fun hu => k519 p18 p10 p19 hu)
    let p21 := fun hu => k201 p20 hu
    let p22 := fun hu => k654 hu
    let p23 := of_not_ne (fun hu => k89 hu p21 p22)
    let p24 := fun hu => k259 hu p23
    let p25 := fun hu => k198 p20 hu
    let p26 := of_not_ne (fun hu => k51 p0 p25 hu)
    let p27 := fun hu => k258 hu p26
    k42 p24 p16 p27
  have k668 : c 25 ≠ 0 → c 21 ≠ 1 → c 12 ≠ 2 → c 25 ≠ 1 → c 23 = 2 → c 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k666 hu a2 a0 a4
    let p1 := of_not_ne (fun hu => k75 hu p0 a5)
    let p2 := fun hu => k649 hu
    let p3 := fun hu => k263 a4 hu
    let p4 := of_not_ne (fun hu => k636 hu p3)
    let p5 := fun hu => k140 hu p4
    let p6 := fun hu => k627 hu p5
    let p7 := of_not_ne (fun hu => k634 hu p6)
    let p8 := fun hu => k183 hu p7
    let p9 := fun hu => k658 hu a1 a0
    let p10 := fun hu => k663 hu p9 a1 a4
    let p11 := of_not_ne (fun hu => k479 p1 p2 hu p8 p10)
    let p12 := fun hu => k652 hu
    let p13 := of_not_ne (fun hu => k51 a0 a3 hu)
    let p14 := fun hu => k258 hu p13
    let p15 := of_not_ne (fun hu => k42 hu a1 p14)
    let p16 := fun hu => k259 p15 hu
    let p17 := fun hu => k654 hu
    let p18 := of_not_ne (fun hu => k89 p16 hu p17)
    let p19 := fun hu => k201 hu p18
    k519 p11 p8 p12 p19
  have k669 : c 25 = 0 → c 20 = 1 → c 17 ≠ 0 → c 11 ≠ 0 → c 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k270 a0 hu
    let p1 := of_not_ne (fun hu => k635 hu p0)
    let p2 := fun hu => k107 hu p1
    let p3 := fun hu => k52 a0 hu
    let p4 := of_not_ne (fun hu => k524 a1 hu a2 p3)
    let p5 := fun hu => k192 p4 hu
    let p6 := fun hu => k26 p4 hu
    let p7 := of_not_ne (fun hu => k655 p5 hu p6 a2)
    let p8 := fun hu => k186 hu p7
    let p9 := of_not_ne (fun hu => k21 a3 p8 hu)
    let p10 := fun hu => k105 hu p9
    let p11 := of_not_ne (fun hu => k3 hu p2 p10)
    let p12 := fun hu => k109 p11 hu
    let p13 := fun hu => k113 hu p7
    let p14 := fun hu => k649 hu
    let p15 := of_not_ne (fun hu => k7 hu p13 p14)
    let p16 := fun hu => k233 hu a1
    let p17 := of_not_ne (fun hu => k35 a2 p16 hu)
    let p18 := fun hu => k237 p17 hu
    let p19 := of_not_ne (fun hu => k529 p15 hu p18 a3)
    let p20 := fun hu => k321 p19 hu
    k75 p12 p20 a4
  have k670 : c 23 = 2 → c 42 ≠ 2 → c 20 ≠ 2 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k263 a0 hu
    let p1 := of_not_ne (fun hu => k636 hu p0)
    let p2 := fun hu => k140 hu p1
    let p3 := fun hu => k627 hu p2
    let p4 := of_not_ne (fun hu => k634 hu p3)
    let p5 := fun hu => k230 hu p4
    let p6 := fun hu => k667 hu a0 a1
    let p7 := of_not_ne (fun hu => k40 p6 hu a2)
    let p8 := fun hu => k233 hu p7
    let p9 := of_not_ne (fun hu => k35 p5 p8 hu)
    let p10 := fun hu => k196 hu p9
    let p11 := fun hu => k183 hu p4
    let p12 := fun hu => k669 hu p7 p5 p11 a1
    let p13 := fun hu => k666 hu p10 p12 a0
    let p14 := of_not_ne (fun hu => k75 hu p13 a1)
    let p15 := fun hu => k109 hu p14
    let p16 := fun hu => k254 p7 hu
    let p17 := of_not_ne (fun hu => k668 p12 hu p10 p16 a0 a1)
    let p18 := fun hu => k260 p17 hu
    let p19 := fun hu => k654 hu
    let p20 := of_not_ne (fun hu => k89 hu p18 p19)
    let p21 := fun hu => k200 hu p20
    let p22 := of_not_ne (fun hu => k23 p21 hu p10)
    let p23 := fun hu => k192 p22 hu
    let p24 := of_not_ne (fun hu => k655 p23 hu p10 p5)
    let p25 := fun hu => k186 hu p24
    let p26 := of_not_ne (fun hu => k21 p11 p25 hu)
    let p27 := fun hu => k105 hu p26
    let p28 := of_not_ne (fun hu => k3 p15 hu p27)
    let p29 := fun hu => k107 p28 hu
    let p30 := of_not_ne (fun hu => k635 p29 hu)
    let p31 := fun hu => k130 hu p30
    let p32 := fun hu => k128 hu p17
    let p33 := fun hu => k156 hu p4
    let p34 := fun hu => k101 p28 hu
    let p35 := of_not_ne (fun hu => k13 p33 p34 hu)
    let p36 := fun hu => k123 hu p35
    k9 p31 p32 p36
  have k671 : c 21 = 1 → c 18 = 2 → c 14 ≠ 0 → c 10 ≠ 0 → c 23 ≠ 2 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k95 hu a0
    let p1 := fun hu => k648 hu
    let p2 := of_not_ne (fun hu => k2 hu p0 p1)
    let p3 := fun hu => k91 p2 hu
    let p4 := fun hu => k43 a0 hu
    let p5 := fun hu => k158 hu a1
    let p6 := fun hu => k345 hu p3 p0 p4 p5
    let p7 := of_not_ne (fun hu => k28 a2 p6 hu)
    let p8 := fun hu => k214 p7 hu
    let p9 := of_not_ne (fun hu => k38 p3 hu p8)
    let p10 := of_not_ne (fun hu => k647 hu)
    let p11 := fun hu => k521 hu p6 a4 a3
    let p12 := of_not_ne (fun hu => k415 p10 hu a5 p11 a3 a1)
    k245 p9 p12
  have k672 : c 21 = 0 → c 17 ≠ 2 → c 20 ≠ 0 → c 25 ≠ 1 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k259 a0 hu
    let p1 := fun hu => k654 hu
    let p2 := of_not_ne (fun hu => k89 p0 hu p1)
    let p3 := fun hu => k201 hu p2
    let p4 := fun hu => k256 a0 hu
    let p5 := of_not_ne (fun hu => k51 p4 a3 hu)
    let p6 := fun hu => k199 hu p5
    k641 p3 a1 a2 p6 a4
  have k673 : c 24 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k647 hu)
    let p1 := of_not_ne (fun hu => k48 a1 a0 hu)
    let p2 := fun hu => k269 p1 hu
    let p3 := fun hu => k252 hu p1
    let p4 := fun hu => k670 hu p2 p3 a0
    let p5 := of_not_ne (fun hu => k662 p4 hu p1)
    let p6 := fun hu => k20 hu p5
    let p7 := fun hu => k584 a0 hu p6 p4
    let p8 := fun hu => k172 p5 hu
    let p9 := of_not_ne (fun hu => k45 hu p8 p4)
    let p10 := fun hu => k262 p9 hu
    let p11 := of_not_ne (fun hu => k636 p10 hu)
    let p12 := fun hu => k141 hu p11
    let p13 := of_not_ne (fun hu => k473 p12 hu)
    let p14 := of_not_ne (fun hu => k467 p13 hu)
    let p15 := fun hu => k211 p14 hu
    let p16 := of_not_ne (fun hu => k637 hu p15)
    let p17 := fun hu => k242 hu p16
    let p18 := of_not_ne (fun hu => k634 p17 hu)
    let p19 := fun hu => k231 hu p18
    let p20 := fun hu => k406 hu a0 p6 p4
    let p21 := fun hu => k672 hu p19 p20 p7 a0
    let p22 := fun hu => k215 hu p9
    let p23 := fun hu => k671 hu p18 p22 p6 p4 a0
    let p24 := of_not_ne (fun hu => k42 p21 p23 hu)
    let p25 := fun hu => k258 p24 hu
    let p26 := of_not_ne (fun hu => k51 hu p7 p25)
    let p27 := of_not_ne (fun hu => k583 p26 p23 hu)
    let p28 := fun hu => k158 hu p18
    let p29 := of_not_ne (fun hu => k398 p27 hu p22 p28)
    let p30 := fun hu => k245 p29 hu
    let p31 := of_not_ne (fun hu => k415 p0 p30 a0 hu p6 p18)
    let p32 := fun hu => k121 p27 hu
    let p33 := of_not_ne (fun hu => k13 p32 hu p28)
    let p34 := fun hu => k154 p33 hu
    k521 p31 p34 p4 p6
  have k674 : c 3 = 1 → c 18 = 2 → c 23 ≠ 2 → c 24 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k158 hu a1
    let p1 := fun hu => k653 hu
    let p2 := fun hu => k486 hu p0 p1 a0
    let p3 := fun hu => k122 a0 hu
    let p4 := of_not_ne (fun hu => k13 hu p3 p0)
    let p5 := fun hu => k153 p4 hu
    let p6 := fun hu => k175 hu a3
    let p7 := fun hu => k487 hu p5 a2 p6
    let p8 := of_not_ne (fun hu => k86 hu p2 p7)
    let p9 := fun hu => k150 hu p8
    let p10 := fun hu => k650 hu
    let p11 := of_not_ne (fun hu => k12 p9 hu p10)
    let p12 := fun hu => k145 p11 hu
    let p13 := fun hu => k180 hu p8
    let p14 := of_not_ne (fun hu => k19 p13 p6 hu)
    let p15 := fun hu => k179 p14 hu
    let p16 := of_not_ne (fun hu => k79 hu p12 p15)
    let p17 := fun hu => k323 hu p16
    let p18 := fun hu => k268 a3 hu
    let p19 := of_not_ne (fun hu => k75 p17 p18 hu)
    let p20 := fun hu => k651 hu
    let p21 := fun hu => k165 hu p16
    let p22 := fun hu => k429 hu p21 p15 p18
    let p23 := fun hu => k649 hu
    let p24 := fun hu => k131 a0 hu
    let p25 := of_not_ne (fun hu => k432 hu p22 p1 p20 p10 p23 p15 p18 p24 p7 a1)
    let p26 := fun hu => k115 p25 hu
    k404 p19 p12 p20 p26
  have k675 : c 18 = 2 → c 21 ≠ 1 → c 23 ≠ 2 → c 24 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k265 a3 hu
    let p1 := of_not_ne (fun hu => k635 p0 hu)
    let p2 := fun hu => k130 hu p1
    let p3 := fun hu => k674 hu a0 a2 a3
    let p4 := of_not_ne (fun hu => k9 p2 p3 hu)
    let p5 := fun hu => k648 hu
    let p6 := of_not_ne (fun hu => k433 p4 a1 hu p5)
    let p7 := fun hu => k175 hu a3
    let p8 := of_not_ne (fun hu => k659 p6 a2 hu p7)
    let p9 := fun hu => k150 hu p8
    let p10 := fun hu => k650 hu
    let p11 := of_not_ne (fun hu => k12 p9 hu p10)
    let p12 := fun hu => k145 p11 hu
    let p13 := fun hu => k180 hu p8
    let p14 := of_not_ne (fun hu => k19 p13 p7 hu)
    let p15 := fun hu => k179 p14 hu
    let p16 := of_not_ne (fun hu => k79 hu p12 p15)
    let p17 := fun hu => k323 hu p16
    let p18 := fun hu => k268 a3 hu
    let p19 := of_not_ne (fun hu => k75 p17 p18 hu)
    let p20 := fun hu => k651 hu
    let p21 := fun hu => k165 hu p16
    let p22 := fun hu => k429 hu p21 p15 p18
    let p23 := fun hu => k653 hu
    let p24 := fun hu => k649 hu
    let p25 := fun hu => k87 p8 hu
    let p26 := of_not_ne (fun hu => k432 hu p22 p23 p20 p10 p24 p15 p18 p0 p25 a0)
    let p27 := fun hu => k115 p26 hu
    k404 p19 p12 p20 p27
  have k676 : c 12 = 1 → c 21 ≠ 1 → c 25 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k201 a0 hu
    let p1 := fun hu => k654 hu
    let p2 := of_not_ne (fun hu => k89 hu p0 p1)
    let p3 := fun hu => k259 hu p2
    let p4 := fun hu => k198 a0 hu
    let p5 := of_not_ne (fun hu => k51 a2 p4 hu)
    let p6 := fun hu => k258 hu p5
    k42 p3 a1 p6
  have k677 : c 42 = 2 → c 48 ≠ 2 → c 12 ≠ 1 → c 18 = 0 → c 24 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k156 hu a3
    let p1 := fun hu => k265 a4 hu
    let p2 := of_not_ne (fun hu => k635 p1 hu)
    let p3 := fun hu => k106 hu p2
    let p4 := fun hu => k111 hu a0
    let p5 := of_not_ne (fun hu => k3 p3 hu p4)
    let p6 := fun hu => k101 p5 hu
    let p7 := of_not_ne (fun hu => k13 p0 p6 hu)
    let p8 := fun hu => k155 p7 hu
    let p9 := fun hu => k242 a3 hu
    let p10 := of_not_ne (fun hu => k637 p9 hu)
    let p11 := fun hu => k211 hu p10
    let p12 := fun hu => k467 hu p11
    let p13 := of_not_ne (fun hu => k473 hu p12)
    let p14 := fun hu => k141 p13 hu
    let p15 := of_not_ne (fun hu => k636 hu p14)
    let p16 := fun hu => k262 hu p15
    let p17 := fun hu => k175 hu a4
    let p18 := fun hu => k501 hu p8 p16 p17
    let p19 := fun hu => k652 hu
    let p20 := fun hu => k651 hu
    let p21 := fun hu => k649 hu
    let p22 := fun hu => k78 hu a0
    let p23 := of_not_ne (fun hu => k517 a0 hu a3 p19 p20 p21 a2 p22 p4)
    let p24 := fun hu => k144 hu p23
    let p25 := fun hu => k650 hu
    let p26 := of_not_ne (fun hu => k12 p24 hu p25)
    let p27 := fun hu => k151 p26 hu
    k86 p18 p27 a1
  have k678 : c 10 ≠ 0 → c 21 ≠ 1 → c 23 ≠ 2 → c 24 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k265 a3 hu
    let p1 := of_not_ne (fun hu => k635 p0 hu)
    let p2 := fun hu => k130 hu p1
    let p3 := fun hu => k268 a3 hu
    let p4 := fun hu => k175 hu a3
    let p5 := of_not_ne (fun hu => k19 a0 p4 hu)
    let p6 := fun hu => k182 p5 hu
    let p7 := fun hu => k270 hu p1
    let p8 := fun hu => k676 hu a1 p7
    let p9 := fun hu => k675 hu a1 a2 a3
    let p10 := of_not_ne (fun hu => k634 hu p9)
    let p11 := fun hu => k677 hu p6 p8 p10 a3
    let p12 := of_not_ne (fun hu => k75 hu p3 p11)
    let p13 := fun hu => k649 hu
    let p14 := fun hu => k183 hu p10
    let p15 := fun hu => k652 hu
    let p16 := fun hu => k519 hu p14 p15 p8
    let p17 := of_not_ne (fun hu => k479 p12 p13 p16 p14 hu)
    let p18 := fun hu => k6 hu p17
    let p19 := fun hu => k156 hu p10
    let p20 := fun hu => k568 hu p18 p19
    let p21 := of_not_ne (fun hu => k9 p2 p20 hu)
    let p22 := fun hu => k323 p12 hu
    let p23 := fun hu => k179 p5 hu
    let p24 := of_not_ne (fun hu => k79 p22 hu p23)
    let p25 := fun hu => k145 hu p24
    let p26 := fun hu => k650 hu
    let p27 := of_not_ne (fun hu => k12 hu p25 p26)
    let p28 := fun hu => k150 p27 hu
    let p29 := fun hu => k659 hu a2 p28 p4
    let p30 := fun hu => k648 hu
    k433 p21 a1 p29 p30
  have k679 : c 21 ≠ 1 → c 23 ≠ 2 → c 24 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k649 hu
    let p1 := fun hu => k675 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => k634 hu p1)
    let p3 := fun hu => k183 hu p2
    let p4 := fun hu => k652 hu
    let p5 := fun hu => k265 a2 hu
    let p6 := of_not_ne (fun hu => k635 p5 hu)
    let p7 := fun hu => k270 hu p6
    let p8 := fun hu => k676 hu a0 p7
    let p9 := fun hu => k519 hu p3 p4 p8
    let p10 := fun hu => k130 hu p6
    let p11 := of_not_ne (fun hu => k678 hu a0 a1 a2)
    let p12 := fun hu => k180 p11 hu
    let p13 := fun hu => k175 hu a2
    let p14 := fun hu => k659 hu a1 p12 p13
    let p15 := fun hu => k648 hu
    let p16 := fun hu => k433 hu a0 p14 p15
    let p17 := of_not_ne (fun hu => k9 p10 hu p16)
    let p18 := fun hu => k156 hu p2
    let p19 := of_not_ne (fun hu => k568 p17 hu p18)
    let p20 := fun hu => k6 p19 hu
    let p21 := fun hu => k479 hu p0 p9 p3 p20
    let p22 := fun hu => k268 a2 hu
    let p23 := fun hu => k177 p11 hu
    let p24 := fun hu => k651 hu
    let p25 := fun hu => k517 hu p23 p2 p4 p24 p0 p8 p22 p20
    k75 p21 p22 p25
  have k680 : c 23 ≠ 2 → c 24 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k673 hu a1)
    let p1 := fun hu => k251 hu p0
    let p2 := fun hu => k265 p0 hu
    let p3 := of_not_ne (fun hu => k635 p2 hu)
    let p4 := fun hu => k270 hu p3
    let p5 := of_not_ne (fun hu => k679 hu a0 p0)
    let p6 := fun hu => k257 p5 hu
    let p7 := of_not_ne (fun hu => k51 p4 p6 hu)
    let p8 := fun hu => k199 hu p7
    let p9 := fun hu => k639 p1 hu a1 p8
    let p10 := fun hu => k260 p5 hu
    let p11 := fun hu => k654 hu
    let p12 := of_not_ne (fun hu => k89 hu p10 p11)
    let p13 := fun hu => k200 hu p12
    let p14 := of_not_ne (fun hu => k23 p13 hu p8)
    let p15 := fun hu => k195 p14 hu
    let p16 := of_not_ne (fun hu => k35 p9 p15 hu)
    let p17 := fun hu => k231 p16 hu
    let p18 := of_not_ne (fun hu => k634 hu p17)
    let p19 := fun hu => k156 hu p18
    let p20 := fun hu => k106 hu p3
    let p21 := fun hu => k255 hu p7
    let p22 := of_not_ne (fun hu => k40 hu p1 p21)
    let p23 := fun hu => k130 hu p3
    let p24 := fun hu => k648 hu
    let p25 := of_not_ne (fun hu => k402 p5 p23 hu p24)
    let p26 := fun hu => k245 p25 hu
    let p27 := fun hu => k653 hu
    let p28 := of_not_ne (fun hu => k64 hu p26 p27)
    let p29 := fun hu => k296 p28 hu
    let p30 := fun hu => k175 hu p0
    let p31 := of_not_ne (fun hu => k660 p14 p8 p22 a0 p29 p30 hu)
    let p32 := fun hu => k111 hu p31
    let p33 := of_not_ne (fun hu => k3 p20 hu p32)
    let p34 := fun hu => k101 p33 hu
    let p35 := fun hu => k128 hu p5
    let p36 := of_not_ne (fun hu => k9 p23 p35 hu)
    let p37 := fun hu => k123 p36 hu
    k13 p19 p34 p37
  have k681 : c 24 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k673 hu a0)
    let p1 := fun hu => k265 p0 hu
    let p2 := of_not_ne (fun hu => k635 p1 hu)
    let p3 := fun hu => k130 hu p2
    let p4 := fun hu => k251 hu p0
    let p5 := of_not_ne (fun hu => k680 hu a0)
    let p6 := fun hu => k249 hu p5
    let p7 := of_not_ne (fun hu => k40 hu p4 p6)
    let p8 := of_not_ne (fun hu => k667 p7 p5 hu)
    let p9 := fun hu => k175 hu p0
    let p10 := fun hu => k173 hu p5
    let p11 := of_not_ne (fun hu => k19 hu p9 p10)
    let p12 := fun hu => k177 p11 hu
    let p13 := fun hu => k263 p5 hu
    let p14 := of_not_ne (fun hu => k636 hu p13)
    let p15 := fun hu => k140 hu p14
    let p16 := fun hu => k627 hu p15
    let p17 := of_not_ne (fun hu => k634 hu p16)
    let p18 := fun hu => k652 hu
    let p19 := fun hu => k651 hu
    let p20 := fun hu => k649 hu
    let p21 := fun hu => k268 p0 hu
    let p22 := fun hu => k111 hu p8
    let p23 := of_not_ne (fun hu => k517 p8 p12 p17 p18 p19 p20 hu p21 p22)
    let p24 := fun hu => k253 p7 hu
    let p25 := of_not_ne (fun hu => k676 p23 hu p24)
    let p26 := fun hu => k128 hu p25
    let p27 := of_not_ne (fun hu => k9 p3 p26 hu)
    let p28 := fun hu => k156 hu p17
    let p29 := fun hu => k106 hu p2
    let p30 := of_not_ne (fun hu => k3 p29 hu p22)
    let p31 := fun hu => k101 p30 hu
    let p32 := of_not_ne (fun hu => k13 p28 p31 hu)
    k123 p27 p32
  have k682 : c 24 = 1 → False := fun a0 =>
    let p0 := fun hu => k49 hu a0
    k681 p0
  have k683 : c 10 = 0 → False := fun a0 =>
    let p0 := fun hu => k174 a0 hu
    k681 p0
  have k684 : c 20 = 0 → False := fun a0 =>
    let p0 := fun hu => k250 a0 hu
    k681 p0
  have k685 : c 26 = 0 → False := fun a0 =>
    let p0 := fun hu => k264 hu a0
    k681 p0
  have k686 : c 25 = 1 → False := fun a0 =>
    let p0 := fun hu => k271 a0 hu
    let p1 := of_not_ne (fun hu => k635 p0 hu)
    k685 p1
  have k687 : c 1 = 1 → False := fun a0 =>
    let p0 := fun hu => k107 a0 hu
    let p1 := of_not_ne (fun hu => k635 p0 hu)
    k685 p1
  have k688 : c 3 = 1 → False := fun a0 =>
    let p0 := fun hu => k131 a0 hu
    let p1 := of_not_ne (fun hu => k635 p0 hu)
    k685 p1
  have k689 : c 12 = 1 → c 18 = 0 → c 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k683 hu
    let p1 := fun hu => k651 hu
    let p2 := fun hu => k192 a0 hu
    let p3 := fun hu => k26 a0 hu
    let p4 := fun hu => k230 hu a1
    let p5 := of_not_ne (fun hu => k655 p2 hu p3 p4)
    let p6 := fun hu => k113 hu p5
    let p7 := fun hu => k649 hu
    let p8 := of_not_ne (fun hu => k7 hu p6 p7)
    let p9 := fun hu => k115 p8 hu
    let p10 := of_not_ne (fun hu => k404 a2 hu p1 p9)
    let p11 := fun hu => k178 hu p10
    let p12 := of_not_ne (fun hu => k19 p0 p11 hu)
    let p13 := fun hu => k242 a1 hu
    let p14 := of_not_ne (fun hu => k637 p13 hu)
    let p15 := fun hu => k211 hu p14
    let p16 := fun hu => k467 hu p15
    let p17 := of_not_ne (fun hu => k473 hu p16)
    let p18 := fun hu => k141 p17 hu
    let p19 := of_not_ne (fun hu => k636 hu p18)
    let p20 := fun hu => k262 hu p19
    let p21 := fun hu => k684 hu
    let p22 := fun hu => k195 a0 hu
    let p23 := of_not_ne (fun hu => k35 p4 p22 hu)
    let p24 := fun hu => k234 p23 hu
    let p25 := of_not_ne (fun hu => k40 p21 hu p24)
    let p26 := fun hu => k248 p25 hu
    let p27 := of_not_ne (fun hu => k45 p20 p26 hu)
    k173 p12 p27
  have k690 : c 18 = 0 → c 21 = 1 → c 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k652 hu
    let p1 := fun hu => k651 hu
    let p2 := fun hu => k649 hu
    let p3 := fun hu => k689 hu a0 a2
    let p4 := fun hu => k78 hu a2
    let p5 := fun hu => k111 hu a2
    let p6 := of_not_ne (fun hu => k517 a2 hu a0 p0 p1 p2 p3 p4 p5)
    let p7 := fun hu => k144 hu p6
    let p8 := fun hu => k650 hu
    let p9 := of_not_ne (fun hu => k12 p7 hu p8)
    let p10 := fun hu => k151 p9 hu
    let p11 := fun hu => k325 a2 hu
    let p12 := fun hu => k242 a0 hu
    let p13 := of_not_ne (fun hu => k637 p12 hu)
    let p14 := fun hu => k211 hu p13
    let p15 := fun hu => k467 hu p14
    let p16 := of_not_ne (fun hu => k473 hu p15)
    let p17 := fun hu => k141 p16 hu
    let p18 := of_not_ne (fun hu => k636 hu p17)
    let p19 := fun hu => k262 hu p18
    let p20 := fun hu => k684 hu
    let p21 := fun hu => k230 hu a0
    let p22 := fun hu => k260 a1 hu
    let p23 := fun hu => k654 hu
    let p24 := of_not_ne (fun hu => k89 hu p22 p23)
    let p25 := fun hu => k200 hu p24
    let p26 := of_not_ne (fun hu => k23 p25 p3 hu)
    let p27 := fun hu => k199 p26 hu
    let p28 := fun hu => k524 hu p3 p21 p27
    let p29 := of_not_ne (fun hu => k40 p20 p28 hu)
    let p30 := fun hu => k249 p29 hu
    let p31 := of_not_ne (fun hu => k45 p19 hu p30)
    let p32 := fun hu => k172 hu p31
    let p33 := fun hu => k496 hu p7 p11 p32
    let p34 := of_not_ne (fun hu => k86 hu p10 p33)
    let p35 := fun hu => k296 hu p34
    let p36 := fun hu => k653 hu
    let p37 := of_not_ne (fun hu => k64 p35 hu p36)
    let p38 := fun hu => k245 hu p37
    let p39 := fun hu => k218 hu p34
    let p40 := of_not_ne (fun hu => k501 p34 hu p19 p32)
    let p41 := fun hu => k155 hu p40
    let p42 := fun hu => k398 hu p38 p39 p41
    let p43 := fun hu => k648 hu
    k402 a1 p42 p38 p43
  have k691 : c 21 = 1 → c 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k687 hu
    let p1 := fun hu => k77 hu a1
    let p2 := fun hu => k690 hu a0 a1
    let p3 := of_not_ne (fun hu => k634 p2 hu)
    let p4 := fun hu => k184 hu p3
    let p5 := fun hu => k388 hu p0 p1 p4
    let p6 := fun hu => k322 hu a1
    let p7 := of_not_ne (fun hu => k71 hu p5 p6)
    let p8 := fun hu => k162 hu p7
    let p9 := fun hu => k651 hu
    let p10 := of_not_ne (fun hu => k17 p8 hu p9)
    let p11 := fun hu => k166 p10 hu
    let p12 := fun hu => k325 a1 hu
    let p13 := of_not_ne (fun hu => k79 hu p11 p12)
    let p14 := fun hu => k144 hu p13
    let p15 := fun hu => k650 hu
    let p16 := of_not_ne (fun hu => k12 p14 hu p15)
    let p17 := fun hu => k683 hu
    let p18 := of_not_ne (fun hu => k627 p3 hu)
    let p19 := fun hu => k140 p18 hu
    let p20 := of_not_ne (fun hu => k636 p19 hu)
    let p21 := fun hu => k263 hu p20
    let p22 := fun hu => k682 hu
    let p23 := of_not_ne (fun hu => k671 a0 p3 hu p17 p21 p22)
    let p24 := fun hu => k218 p23 hu
    let p25 := fun hu => k95 hu a0
    let p26 := fun hu => k648 hu
    let p27 := of_not_ne (fun hu => k2 hu p25 p26)
    let p28 := fun hu => k91 p27 hu
    let p29 := fun hu => k43 a0 hu
    let p30 := fun hu => k158 hu p3
    let p31 := fun hu => k345 hu p28 p25 p29 p30
    let p32 := fun hu => k521 hu p31 p21 p17
    let p33 := of_not_ne (fun hu => k86 p24 hu p32)
    k151 p16 p33
  have k692 : c 18 = 2 → c 42 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k647 hu)
    let p1 := fun hu => k682 hu
    let p2 := fun hu => k687 hu
    let p3 := fun hu => k111 hu a1
    let p4 := of_not_ne (fun hu => k3 hu p2 p3)
    let p5 := fun hu => k100 p4 hu
    let p6 := fun hu => k158 hu a0
    let p7 := of_not_ne (fun hu => k13 p5 hu p6)
    let p8 := fun hu => k154 p7 hu
    let p9 := of_not_ne (fun hu => k627 a0 hu)
    let p10 := fun hu => k140 p9 hu
    let p11 := of_not_ne (fun hu => k636 p10 hu)
    let p12 := fun hu => k263 hu p11
    let p13 := fun hu => k683 hu
    let p14 := fun hu => k521 hu p8 p12 p13
    let p15 := of_not_ne (fun hu => k415 p0 hu p1 p14 p13 a0)
    let p16 := fun hu => k688 hu
    let p17 := fun hu => k231 hu a0
    let p18 := fun hu => k684 hu
    let p19 := fun hu => k686 hu
    let p20 := fun hu => k672 hu p17 p18 p19 p1
    let p21 := fun hu => k691 hu a1
    let p22 := of_not_ne (fun hu => k42 p20 p21 hu)
    let p23 := fun hu => k129 hu p22
    let p24 := of_not_ne (fun hu => k9 hu p16 p23)
    k418 p15 p24 p14 p6
  have k693 : c 23 = 1 → c 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k686 hu
    let p1 := fun hu => k684 hu
    let p2 := fun hu => k248 hu a0
    let p3 := of_not_ne (fun hu => k40 p1 p2 hu)
    let p4 := fun hu => k255 p3 hu
    let p5 := of_not_ne (fun hu => k51 hu p0 p4)
    let p6 := fun hu => k691 hu a1
    let p7 := of_not_ne (fun hu => k583 p5 p6 hu)
    let p8 := fun hu => k325 a1 hu
    let p9 := fun hu => k692 hu a1
    let p10 := of_not_ne (fun hu => k634 hu p9)
    let p11 := fun hu => k651 hu
    let p12 := fun hu => k649 hu
    let p13 := fun hu => k234 hu p3
    let p14 := fun hu => k78 hu a1
    let p15 := fun hu => k111 hu a1
    let p16 := of_not_ne (fun hu => k475 p8 hu p10 p11 p12 p13 p14 p15)
    let p17 := fun hu => k144 hu p16
    let p18 := fun hu => k650 hu
    let p19 := of_not_ne (fun hu => k12 p17 hu p18)
    let p20 := fun hu => k151 p19 hu
    let p21 := fun hu => k683 hu
    let p22 := fun hu => k172 hu a0
    let p23 := of_not_ne (fun hu => k19 p21 p22 hu)
    let p24 := fun hu => k182 p23 hu
    let p25 := of_not_ne (fun hu => k86 hu p20 p24)
    let p26 := fun hu => k296 hu p25
    let p27 := fun hu => k653 hu
    let p28 := of_not_ne (fun hu => k64 p26 hu p27)
    let p29 := fun hu => k245 hu p28
    let p30 := fun hu => k218 hu p25
    let p31 := fun hu => k46 hu a0
    let p32 := of_not_ne (fun hu => k501 p25 hu p31 p22)
    let p33 := fun hu => k155 hu p32
    k398 p7 p29 p30 p33
  have k694 : c 42 = 2 → False := fun a0 =>
    let p0 := fun hu => k684 hu
    let p1 := fun hu => k692 hu a0
    let p2 := of_not_ne (fun hu => k634 hu p1)
    let p3 := fun hu => k242 p2 hu
    let p4 := of_not_ne (fun hu => k637 p3 hu)
    let p5 := fun hu => k211 hu p4
    let p6 := fun hu => k467 hu p5
    let p7 := of_not_ne (fun hu => k473 hu p6)
    let p8 := fun hu => k141 p7 hu
    let p9 := of_not_ne (fun hu => k636 hu p8)
    let p10 := fun hu => k262 hu p9
    let p11 := fun hu => k693 hu a0
    let p12 := of_not_ne (fun hu => k45 p10 p11 hu)
    let p13 := fun hu => k249 hu p12
    let p14 := of_not_ne (fun hu => k40 p0 hu p13)
    let p15 := fun hu => k689 hu p2 a0
    let p16 := fun hu => k230 hu p2
    let p17 := fun hu => k691 hu a0
    let p18 := fun hu => k688 hu
    let p19 := of_not_ne (fun hu => k665 p17 p18 hu p12)
    let p20 := fun hu => k52 p19 hu
    k524 p14 p15 p16 p20
  have k695 : c 23 = 2 → False := fun a0 =>
    let p0 := fun hu => k694 hu
    let p1 := fun hu => k249 hu a0
    let p2 := fun hu => k682 hu
    k670 a0 p0 p1 p2
  have k696 : c 3 ≠ 0 → c 19 ≠ 1 → c 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k684 hu
    let p1 := fun hu => k583 hu a2 a0
    let p2 := fun hu => k686 hu
    let p3 := of_not_ne (fun hu => k51 p1 p2 hu)
    let p4 := fun hu => k255 hu p3
    let p5 := of_not_ne (fun hu => k40 p0 hu p4)
    let p6 := fun hu => k248 p5 hu
    let p7 := fun hu => k695 hu
    let p8 := of_not_ne (fun hu => k45 hu p6 p7)
    let p9 := fun hu => k262 p8 hu
    let p10 := of_not_ne (fun hu => k636 p9 hu)
    let p11 := fun hu => k141 hu p10
    let p12 := fun hu => k676 hu a2 p1
    let p13 := fun hu => k199 hu p3
    let p14 := fun hu => k682 hu
    let p15 := of_not_ne (fun hu => k641 p12 hu p0 p13 p14)
    let p16 := fun hu => k231 p15 hu
    let p17 := of_not_ne (fun hu => k634 hu p16)
    let p18 := fun hu => k242 p17 hu
    let p19 := of_not_ne (fun hu => k637 p18 hu)
    let p20 := fun hu => k211 hu p19
    let p21 := fun hu => k467 hu p20
    k473 p11 p21
  have k697 : c 48 ≠ 2 → c 3 = 0 → c 34 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k418 a2 a1 a0 hu)
    let p1 := fun hu => k158 p0 hu
    let p2 := of_not_ne (fun hu => k634 hu p1)
    let p3 := fun hu => k242 p2 hu
    let p4 := of_not_ne (fun hu => k637 p3 hu)
    let p5 := fun hu => k211 hu p4
    let p6 := fun hu => k467 hu p5
    let p7 := of_not_ne (fun hu => k473 hu p6)
    let p8 := fun hu => k297 a2 hu
    let p9 := of_not_ne (fun hu => k86 hu p8 a0)
    let p10 := fun hu => k218 hu p9
    let p11 := fun hu => k155 p0 hu
    let p12 := of_not_ne (fun hu => k28 p10 hu p11)
    let p13 := fun hu => k216 p12 hu
    let p14 := fun hu => k695 hu
    let p15 := of_not_ne (fun hu => k45 hu p13 p14)
    let p16 := fun hu => k262 p15 hu
    let p17 := of_not_ne (fun hu => k636 p16 hu)
    k141 p7 p17
  have k698 : c 34 = 1 → c 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k683 hu
    let p1 := fun hu => k245 hu a0
    let p2 := of_not_ne (fun hu => k696 hu p1 a1)
    let p3 := of_not_ne (fun hu => k697 hu p2 a0)
    let p4 := fun hu => k182 hu p3
    let p5 := of_not_ne (fun hu => k19 p0 hu p4)
    let p6 := fun hu => k172 p5 hu
    let p7 := fun hu => k695 hu
    let p8 := of_not_ne (fun hu => k45 hu p6 p7)
    let p9 := fun hu => k262 p8 hu
    let p10 := of_not_ne (fun hu => k636 p9 hu)
    let p11 := fun hu => k141 hu p10
    let p12 := of_not_ne (fun hu => k681 hu)
    let p13 := fun hu => k124 p2 hu
    let p14 := of_not_ne (fun hu => k638 p12 p3 hu p7 p13)
    let p15 := fun hu => k158 p14 hu
    let p16 := of_not_ne (fun hu => k634 hu p15)
    let p17 := fun hu => k242 p16 hu
    let p18 := of_not_ne (fun hu => k637 p17 hu)
    let p19 := fun hu => k211 hu p18
    let p20 := fun hu => k467 hu p19
    k473 p11 p20
  have k699 : c 48 = 2 → c 19 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k683 hu
    let p1 := fun hu => k182 hu a0
    let p2 := of_not_ne (fun hu => k19 p0 hu p1)
    let p3 := fun hu => k172 p2 hu
    let p4 := fun hu => k695 hu
    let p5 := of_not_ne (fun hu => k45 hu p3 p4)
    let p6 := fun hu => k262 p5 hu
    let p7 := of_not_ne (fun hu => k636 p6 hu)
    let p8 := fun hu => k141 hu p7
    let p9 := of_not_ne (fun hu => k473 p8 hu)
    let p10 := of_not_ne (fun hu => k681 hu)
    let p11 := of_not_ne (fun hu => k638 p10 a0 hu p4 a1)
    let p12 := fun hu => k158 p11 hu
    let p13 := of_not_ne (fun hu => k634 hu p12)
    let p14 := fun hu => k242 p13 hu
    let p15 := of_not_ne (fun hu => k637 p14 hu)
    let p16 := fun hu => k211 hu p15
    k467 p9 p16
  have k700 : c 48 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k681 hu)
    let p1 := fun hu => k151 hu a0
    let p2 := fun hu => k650 hu
    let p3 := of_not_ne (fun hu => k12 hu p1 p2)
    let p4 := fun hu => k144 p3 hu
    let p5 := fun hu => k694 hu
    let p6 := fun hu => k181 hu a0
    k373 p0 p4 p5 p6
  have k701 : c 48 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k700 hu
    let p1 := of_not_ne (fun hu => k86 hu p0 a0)
    let p2 := fun hu => k296 hu p1
    let p3 := fun hu => k653 hu
    let p4 := of_not_ne (fun hu => k64 p2 hu p3)
    let p5 := of_not_ne (fun hu => k698 p4 hu)
    let p6 := fun hu => k697 a0 hu p4
    let p7 := fun hu => k245 hu p4
    let p8 := fun hu => k648 hu
    k402 p5 p6 p7 p8
  have k702 : c 19 = 1 → False := fun a0 =>
    let p0 := fun hu => k39 hu a0
    let p1 := fun hu => k699 hu p0
    k701 p1
  have k703 : c 0 = 0 → False := fun a0 =>
    let p0 := fun hu => k91 a0 hu
    let p1 := fun hu => k699 hu p0
    k701 p1
  have k704 : c 3 = 0 → False := fun a0 =>
    let p0 := fun hu => k124 a0 hu
    let p1 := fun hu => k699 hu p0
    k701 p1
  have k705 : c 0 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k703 hu
    let p1 := fun hu => k648 hu
    k2 p0 a0 p1
  have k706 : c 21 = 1 → False := fun a0 =>
    let p0 := fun hu => k95 hu a0
    k705 p0
  have k707 : False := 
    let p0 := fun hu => k704 hu
    let p1 := fun hu => k702 hu
    let p2 := fun hu => k706 hu
    k696 p0 p1 p2
  exact k707
