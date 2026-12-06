import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27607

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

end PEqualNP.Outside.L_lib_27607

open PEqualNP.Outside.L_lib_27607 in
theorem PEqualNP.Outside.L_lib_27607 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 13), (0, 31), (0, 48), (1, 7), (1, 11), (1, 25), (1, 45), (2, 11), (2, 14), (2, 24), (2, 47), (3, 28), (3, 30), (3, 33), (3, 40), (4, 15), (4, 22), (4, 26), (4, 39), (5, 23), (5, 40), (5, 43), (5, 44), (6, 17), (6, 23), (6, 28), (6, 40), (7, 12), (7, 27), (7, 36), (8, 13), (8, 21), (8, 34), (8, 50), (9, 30), (9, 40), (9, 41), (9, 44), (10, 13), (10, 22), (10, 39), (11, 16), (11, 43), (12, 21), (12, 34), (12, 37), (13, 19), (13, 22), (14, 18), (14, 43), (14, 44), (15, 22), (15, 29), (15, 46), (16, 25), (16, 41), (16, 47), (17, 38), (17, 48), (18, 20), (18, 24), (18, 36), (19, 34), (19, 48), (20, 25), (20, 41), (20, 44), (21, 24), (21, 36), (22, 26), (22, 42), (23, 38), (23, 45), (24, 50), (25, 36), (26, 42), (27, 37), (27, 38), (27, 45), (28, 48), (29, 31), (29, 35), (29, 50), (30, 31), (30, 35), (31, 33), (32, 37), (32, 38), (32, 48), (33, 48), (34, 49), (35, 41), (35, 47), (37, 49), (39, 46), (42, 46), (43, 45), (47, 50), (48, 49)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 18) (col0 36) (col0 n)
  have h : ∀ e ∈ [(0, 13), (0, 31), (0, 48), (1, 7), (1, 11), (1, 25), (1, 45), (2, 11), (2, 14), (2, 24), (2, 47), (3, 28), (3, 30), (3, 33), (3, 40), (4, 15), (4, 22), (4, 26), (4, 39), (5, 23), (5, 40), (5, 43), (5, 44), (6, 17), (6, 23), (6, 28), (6, 40), (7, 12), (7, 27), (7, 36), (8, 13), (8, 21), (8, 34), (8, 50), (9, 30), (9, 40), (9, 41), (9, 44), (10, 13), (10, 22), (10, 39), (11, 16), (11, 43), (12, 21), (12, 34), (12, 37), (13, 19), (13, 22), (14, 18), (14, 43), (14, 44), (15, 22), (15, 29), (15, 46), (16, 25), (16, 41), (16, 47), (17, 38), (17, 48), (18, 20), (18, 24), (18, 36), (19, 34), (19, 48), (20, 25), (20, 41), (20, 44), (21, 24), (21, 36), (22, 26), (22, 42), (23, 38), (23, 45), (24, 50), (25, 36), (26, 42), (27, 37), (27, 38), (27, 45), (28, 48), (29, 31), (29, 35), (29, 50), (30, 31), (30, 35), (31, 33), (32, 37), (32, 38), (32, 48), (33, 48), (34, 49), (35, 41), (35, 47), (37, 49), (39, 46), (42, 46), (43, 45), (47, 50), (48, 49)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 18) (col0 36) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 18 = 0 := perm_left (col0 18) (col0 36)
  have cv0 : c 36 = 1 := perm_right (col0 18) (col0 36) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have k0 : c 18 ≠ 0 → False := fun h => h cu0
  have k1 : c 36 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 1 = 0 → c 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k6 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 3 = 1 → c 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k9 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k10 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k11 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k12 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k13 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k14 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k15 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k16 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k17 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k18 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k19 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k20 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k21 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k22 : c 13 = 0 → c 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k23 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k24 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k25 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k26 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k27 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k28 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k29 : c 16 = 0 → c 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k30 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k31 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k32 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k33 : c 19 = 0 → c 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k35 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k36 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k37 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k38 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k39 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k40 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k41 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k42 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k43 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k44 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k45 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k46 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k47 : c 29 = 0 → c 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k49 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k50 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k51 : c 30 = 1 → c 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k52 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k53 : c 31 = 0 → c 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k54 : c 31 = 0 → c 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k56 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k57 : c 32 = 0 → c 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k58 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k59 : c 32 = 1 → c 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k60 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k61 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k62 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k63 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k64 : c 34 = 1 → c 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k65 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k66 : c 35 = 1 → c 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k67 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k68 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k69 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k70 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k71 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k72 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k73 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k74 : c 41 = 1 → c 41 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k75 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k76 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k77 : c 43 = 0 → c 43 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k78 : c 43 = 0 → c 43 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k79 : c 43 = 1 → c 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k80 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k81 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k82 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k83 : c 45 = 0 → c 45 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k84 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k85 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k86 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k87 : c 47 = 1 → c 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k88 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k89 : c 48 = 0 → c 48 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k90 : c 48 = 1 → c 48 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k91 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k92 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k93 : c 9 = 0 → c 40 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k94 : c 9 = 1 → c 40 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k95 : c 9 = 2 → c 40 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k96 : c 9 = 0 → c 44 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k97 : c 9 = 1 → c 44 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k98 : c 9 = 2 → c 44 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k99 : c 25 = 1 → c 36 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k100 : c 35 = 0 → c 41 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k101 : c 35 = 1 → c 41 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k102 : c 35 = 2 → c 41 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k103 : c 1 = 0 → c 45 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k104 : c 1 = 1 → c 45 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k105 : c 1 = 2 → c 45 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k106 : c 42 = 0 → c 46 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k107 : c 42 = 1 → c 46 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k108 : c 42 = 2 → c 46 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k109 : c 7 = 0 → c 12 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k110 : c 7 = 2 → c 12 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k111 : c 10 = 0 → c 39 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k112 : c 10 = 1 → c 39 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k113 : c 10 = 2 → c 39 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k114 : c 10 = 0 → c 22 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k115 : c 10 = 1 → c 22 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k116 : c 10 = 2 → c 22 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k117 : c 7 = 0 → c 27 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k118 : c 7 = 2 → c 27 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k119 : c 24 = 1 → c 50 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k120 : c 24 = 2 → c 50 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k121 : c 30 = 0 → c 31 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k122 : c 30 = 1 → c 31 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k123 : c 30 = 2 → c 31 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k124 : c 8 = 0 → c 13 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k125 : c 8 = 1 → c 13 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k126 : c 8 = 2 → c 13 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k127 : c 1 = 0 → c 25 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k128 : c 1 = 2 → c 25 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k129 : c 12 = 0 → c 34 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k130 : c 12 = 1 → c 34 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k131 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k132 : c 0 = 0 → c 48 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k133 : c 0 = 1 → c 48 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k134 : c 0 = 2 → c 48 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k135 : c 1 = 0 → c 7 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k136 : c 1 = 2 → c 7 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k137 : c 37 = 0 → c 49 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k138 : c 37 = 1 → c 49 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k139 : c 37 = 2 → c 49 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k140 : c 18 = 0 → c 24 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k141 : c 3 = 0 → c 33 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k142 : c 3 = 1 → c 33 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k143 : c 3 = 2 → c 33 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k144 : c 9 = 0 → c 30 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k145 : c 9 = 1 → c 30 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k146 : c 9 = 2 → c 30 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k147 : c 16 = 0 → c 25 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k148 : c 16 = 2 → c 25 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k149 : c 8 = 0 → c 21 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k150 : c 8 = 2 → c 21 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k151 : c 6 = 0 → c 23 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k152 : c 6 = 1 → c 23 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k153 : c 6 = 2 → c 23 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k154 : c 5 = 0 → c 44 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k155 : c 5 = 1 → c 44 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k156 : c 5 = 2 → c 44 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k157 : c 4 = 0 → c 22 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k158 : c 4 = 1 → c 22 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k159 : c 4 = 2 → c 22 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k160 : c 4 = 0 → c 26 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k161 : c 4 = 1 → c 26 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k162 : c 4 = 2 → c 26 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k163 : c 10 = 0 → c 13 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k164 : c 10 = 1 → c 13 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k165 : c 10 = 2 → c 13 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k166 : c 2 = 1 → c 24 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k167 : c 2 = 2 → c 24 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k168 : c 22 = 0 → c 26 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k169 : c 22 = 1 → c 26 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k170 : c 22 = 2 → c 26 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k171 : c 15 = 0 → c 29 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k172 : c 15 = 1 → c 29 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k173 : c 15 = 2 → c 29 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k174 : c 3 = 0 → c 40 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k175 : c 3 = 1 → c 40 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k176 : c 3 = 2 → c 40 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k177 : c 12 = 0 → c 37 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k178 : c 12 = 1 → c 37 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k179 : c 12 = 2 → c 37 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k180 : c 2 = 1 → c 14 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k181 : c 2 = 2 → c 14 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k182 : c 13 = 0 → c 22 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k183 : c 13 = 1 → c 22 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k184 : c 13 = 2 → c 22 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k185 : c 20 = 1 → c 41 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k186 : c 20 = 2 → c 41 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k187 : c 18 = 0 → c 20 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k188 : c 39 = 0 → c 46 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k189 : c 39 = 1 → c 46 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k190 : c 39 = 2 → c 46 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k191 : c 47 = 0 → c 50 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k192 : c 47 = 1 → c 50 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k193 : c 47 = 2 → c 50 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k194 : c 27 = 0 → c 37 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k195 : c 27 = 1 → c 37 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k196 : c 27 = 2 → c 37 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k197 : c 32 = 0 → c 48 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k198 : c 32 = 1 → c 48 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k199 : c 32 = 2 → c 48 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k200 : c 8 = 0 → c 34 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k201 : c 8 = 1 → c 34 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k202 : c 8 = 2 → c 34 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k203 : c 17 = 0 → c 48 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k204 : c 17 = 1 → c 48 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k205 : c 17 = 2 → c 48 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k206 : c 16 = 0 → c 47 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k207 : c 16 = 1 → c 47 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k208 : c 16 = 2 → c 47 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k209 : c 20 = 2 → c 25 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k210 : c 12 = 0 → c 21 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k211 : c 12 = 2 → c 21 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k212 : c 26 = 0 → c 42 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k213 : c 26 = 1 → c 42 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k214 : c 26 = 2 → c 42 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k215 : c 14 = 1 → c 43 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k216 : c 14 = 2 → c 43 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k217 : c 21 = 2 → c 24 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k218 : c 33 = 0 → c 48 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k219 : c 33 = 1 → c 48 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k220 : c 33 = 2 → c 48 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k221 : c 16 = 0 → c 41 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k222 : c 16 = 1 → c 41 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k223 : c 16 = 2 → c 41 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k224 : c 29 = 0 → c 35 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k225 : c 29 = 1 → c 35 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k226 : c 29 = 2 → c 35 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k227 : c 31 = 0 → c 33 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k228 : c 31 = 1 → c 33 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k229 : c 31 = 2 → c 33 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k230 : c 43 = 0 → c 45 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k231 : c 43 = 1 → c 45 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k232 : c 43 = 2 → c 45 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k233 : c 17 = 0 → c 38 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k234 : c 17 = 1 → c 38 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k235 : c 17 = 2 → c 38 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k236 : c 32 = 0 → c 37 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k237 : c 32 = 1 → c 37 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k238 : c 32 = 2 → c 37 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k239 : c 23 = 0 → c 45 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k240 : c 23 = 1 → c 45 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k241 : c 23 = 2 → c 45 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k242 : c 35 = 0 → c 47 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k243 : c 35 = 1 → c 47 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k244 : c 35 = 2 → c 47 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k245 : c 48 = 0 → c 49 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k246 : c 48 = 1 → c 49 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k247 : c 48 = 2 → c 49 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k248 : c 14 = 0 → c 18 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k249 : c 14 = 1 → c 44 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k250 : c 14 = 2 → c 44 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k251 : c 1 = 0 → c 11 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k252 : c 1 = 1 → c 11 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k253 : c 1 = 2 → c 11 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k254 : c 15 = 0 → c 22 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k255 : c 15 = 1 → c 22 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k256 : c 15 = 2 → c 22 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k257 : c 8 = 0 → c 50 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k258 : c 8 = 1 → c 50 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k259 : c 8 = 2 → c 50 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k260 : c 3 = 0 → c 30 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k261 : c 3 = 1 → c 30 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k262 : c 3 = 2 → c 30 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k263 : c 6 = 0 → c 17 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k264 : c 6 = 1 → c 17 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k265 : c 6 = 2 → c 17 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k266 : c 29 = 0 → c 50 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k267 : c 29 = 1 → c 50 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k268 : c 29 = 2 → c 50 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k269 : c 34 = 0 → c 49 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k270 : c 34 = 1 → c 49 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k271 : c 34 = 2 → c 49 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k272 : c 4 = 0 → c 39 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k273 : c 4 = 1 → c 39 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k274 : c 4 = 2 → c 39 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k275 : c 0 = 0 → c 13 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k276 : c 0 = 1 → c 13 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k277 : c 0 = 2 → c 13 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k278 : c 20 = 1 → c 44 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k279 : c 20 = 2 → c 44 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k280 : c 3 = 0 → c 28 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k281 : c 3 = 1 → c 28 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k282 : c 3 = 2 → c 28 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k283 : c 21 = 1 → c 36 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k284 : c 32 = 0 → c 38 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k285 : c 32 = 1 → c 38 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k286 : c 32 = 2 → c 38 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k287 : c 9 = 0 → c 41 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k288 : c 9 = 1 → c 41 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k289 : c 9 = 2 → c 41 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k290 : c 27 = 0 → c 38 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k291 : c 27 = 1 → c 38 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k292 : c 27 = 2 → c 38 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k293 : c 5 = 0 → c 40 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k294 : c 5 = 1 → c 40 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k295 : c 5 = 2 → c 40 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k296 : c 6 = 0 → c 40 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k297 : c 6 = 1 → c 40 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k298 : c 6 = 2 → c 40 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k299 : c 7 = 1 → c 36 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k300 : c 11 = 0 → c 43 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k301 : c 11 = 1 → c 43 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k302 : c 11 = 2 → c 43 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k303 : c 5 = 0 → c 43 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k304 : c 5 = 1 → c 43 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k305 : c 5 = 2 → c 43 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k306 : c 19 = 0 → c 48 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k307 : c 19 = 1 → c 48 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k308 : c 19 = 2 → c 48 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k309 : c 2 = 0 → c 47 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k310 : c 2 = 1 → c 47 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k311 : c 2 = 2 → c 47 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k312 : c 5 = 0 → c 23 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k313 : c 5 = 1 → c 23 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k314 : c 5 = 2 → c 23 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k315 : c 23 = 0 → c 38 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k316 : c 23 = 1 → c 38 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k317 : c 23 = 2 → c 38 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k318 : c 4 = 0 → c 15 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k319 : c 4 = 1 → c 15 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k320 : c 4 = 2 → c 15 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k321 : c 30 = 0 → c 35 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k322 : c 30 = 1 → c 35 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k323 : c 30 = 2 → c 35 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k324 : c 13 = 0 → c 19 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k325 : c 13 = 1 → c 19 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k326 : c 13 = 2 → c 19 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k327 : c 6 = 0 → c 28 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k328 : c 6 = 1 → c 28 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k329 : c 6 = 2 → c 28 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k330 : c 22 = 0 → c 42 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k331 : c 22 = 1 → c 42 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k332 : c 22 = 2 → c 42 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k333 : c 15 = 0 → c 46 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k334 : c 15 = 1 → c 46 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k335 : c 15 = 2 → c 46 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k336 : c 27 = 0 → c 45 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k337 : c 27 = 1 → c 45 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k338 : c 27 = 2 → c 45 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k339 : c 11 = 0 → c 16 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k340 : c 11 = 1 → c 16 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k341 : c 11 = 2 → c 16 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k342 : c 19 = 0 → c 34 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k343 : c 19 = 1 → c 34 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k344 : c 19 = 2 → c 34 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k345 : c 29 = 0 → c 31 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k346 : c 29 = 1 → c 31 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k347 : c 29 = 2 → c 31 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k348 : c 0 = 0 → c 31 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k349 : c 0 = 1 → c 31 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k350 : c 0 = 2 → c 31 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k351 : c 2 = 0 → c 11 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k352 : c 2 = 1 → c 11 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k353 : c 2 = 2 → c 11 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k354 : c 28 = 0 → c 48 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k355 : c 28 = 1 → c 48 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k356 : c 28 = 2 → c 48 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k357:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k99 a0 p0
  have k358:c 24 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k140 p0 a0
  have k359:c 20 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k187 p0 a0
  have k360:c 14 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k248 a0 p0
  have k361:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k283 a0 p0
  have k362:c 7 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k299 a0 p0
  have k363:c 37 = 1 → c 12 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k195 hu a0
   let p1:=nn (fun hu=>k41 hu p0 a2)
   let p2:=fun hu=>k117 hu p1
   let p3:=fun hu=>k362 hu
   let p4:=fun hu=>k178 hu a0
   let p5:=nn (fun hu=>k20 a1 p4 hu)
   let p6:=fun hu=>k110 hu p5
   k15 p2 p3 p6
  have k364:c 37 = 0 → c 38 ≠ 0 → c 27 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k194 hu a0
   let p1:=nn (fun hu=>k41 p0 hu a2)
   let p2:=fun hu=>k291 p1 hu
   let p3:=fun hu=>k236 hu a0
   let p4:=nn (fun hu=>k56 p3 a3 hu)
   let p5:=fun hu=>k286 p4 hu
   k68 a1 p2 p5
  have k365:c 15 = 0 → c 22 ≠ 1 → c 13 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=nn (fun hu=>k36 p0 a1 hu)
   let p2:=fun hu=>k184 hu p1
   let p3:=nn (fun hu=>k21 a2 hu p2)
   let p4:=fun hu=>k164 hu p3
   let p5:=fun hu=>k116 hu p1
   let p6:=nn (fun hu=>k18 hu p4 p5)
   let p7:=fun hu=>k318 hu a0
   let p8:=fun hu=>k159 hu p1
   let p9:=nn (fun hu=>k9 p7 hu p8)
   let p10:=fun hu=>k273 p9 hu
   let p11:=nn (fun hu=>k71 hu p10 a3)
   k111 p6 p11
  have k366:c 16 = 2 → c 11 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k148 a0 hu
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k127 hu p2
   let p4:=fun hu=>k341 hu a0
   let p5:=nn (fun hu=>k19 a1 hu p4)
   let p6:=fun hu=>k252 hu p5
   k4 p3 p6 a2
  have k367:c 44 = 2 → c 45 = 2 → c 46 = 2 → c 47 = 1 → c 32 ≠ 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k243 hu a3
   let p1:=fun hu=>k207 hu a3
   let p2:=fun hu=>k360 hu
   let p3:=fun hu=>k250 hu a0
   let p4:=nn (fun hu=>k23 p2 hu p3)
   let p5:=fun hu=>k215 p4 hu
   let p6:=fun hu=>k232 hu a1
   let p7:=nn (fun hu=>k76 hu p5 p6)
   let p8:=fun hu=>k300 hu p7
   let p9:=fun hu=>k105 hu a1
   let p10:=fun hu=>k366 hu p8 p9
   let p11:=nn (fun hu=>k28 hu p1 p10)
   let p12:=fun hu=>k221 p11 hu
   let p13:=fun hu=>k359 hu
   let p14:=fun hu=>k279 hu a0
   let p15:=nn (fun hu=>k34 p13 hu p14)
   let p16:=fun hu=>k185 p15 hu
   let p17:=nn (fun hu=>k73 p12 p16 hu)
   let p18:=fun hu=>k102 hu p17
   let p19:=nn (fun hu=>k65 hu p0 p18)
   let p20:=fun hu=>k224 hu p19
   let p21:=fun hu=>k268 hu a6
   let p22:=nn (fun hu=>k45 p20 hu p21)
   let p23:=fun hu=>k172 hu p22
   let p24:=fun hu=>k335 hu a2
   let p25:=nn (fun hu=>k24 hu p23 p24)
   let p26:=fun hu=>k303 hu p7
   let p27:=fun hu=>k156 hu a0
   let p28:=nn (fun hu=>k10 p26 hu p27)
   let p29:=fun hu=>k313 p28 hu
   let p30:=fun hu=>k241 hu a1
   let p31:=nn (fun hu=>k37 hu p29 p30)
   let p32:=fun hu=>k315 p31 hu
   let p33:=fun hu=>k338 hu a1
   let p34:=fun hu=>k364 hu p32 p33 a4
   let p35:=fun hu=>k139 hu a5
   let p36:=nn (fun hu=>k67 p34 hu p35)
   let p37:=nn (fun hu=>k363 p36 hu p33)
   let p38:=fun hu=>k129 p37 hu
   let p39:=fun hu=>k271 hu a5
   let p40:=nn (fun hu=>k63 p38 hu p39)
   let p41:=fun hu=>k201 hu p40
   let p42:=fun hu=>k259 hu a6
   let p43:=nn (fun hu=>k16 hu p41 p42)
   let p44:=fun hu=>k124 p43 hu
   let p45:=fun hu=>k190 hu a2
   let p46:=nn (fun hu=>k365 p25 hu p44 p45)
   let p47:=fun hu=>k331 p46 hu
   let p48:=fun hu=>k108 hu a2
   let p49:=nn (fun hu=>k75 hu p47 p48)
   let p50:=fun hu=>k212 hu p49
   let p51:=fun hu=>k169 p46 hu
   let p52:=fun hu=>k318 hu p25
   let p53:=fun hu=>k158 hu p46
   let p54:=nn (fun hu=>k9 p52 p53 hu)
   let p55:=fun hu=>k162 p54 hu
   k40 p50 p51 p55
  have k368:c 22 = 1 → c 26 ≠ 0 → c 4 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k158 hu a0
   let p1:=nn (fun hu=>k9 a2 p0 hu)
   let p2:=fun hu=>k169 a0 hu
   let p3:=nn (fun hu=>k40 a1 p2 hu)
   k162 p1 p3
  have k369:c 26 ≠ 0 → c 15 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k318 hu a1
   let p1:=fun hu=>k254 a1 hu
   let p2:=fun hu=>k368 hu a0 p0
   let p3:=nn (fun hu=>k36 p1 p2 hu)
   let p4:=fun hu=>k159 hu p3
   let p5:=nn (fun hu=>k9 p0 hu p4)
   let p6:=fun hu=>k170 p3 hu
   let p7:=nn (fun hu=>k40 a0 hu p6)
   k161 p5 p7
  have k370:c 43 = 0 → c 45 = 2 → c 46 = 2 → c 47 = 1 → c 48 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k243 hu a3
   let p1:=fun hu=>k207 hu a3
   let p2:=fun hu=>k300 hu a0
   let p3:=fun hu=>k105 hu a1
   let p4:=fun hu=>k366 hu p2 p3
   let p5:=nn (fun hu=>k28 hu p1 p4)
   let p6:=fun hu=>k221 p5 hu
   let p7:=fun hu=>k359 hu
   let p8:=fun hu=>k147 p5 hu
   let p9:=fun hu=>k357 hu
   let p10:=nn (fun hu=>k39 p8 p9 hu)
   let p11:=fun hu=>k209 hu p10
   let p12:=nn (fun hu=>k34 p7 hu p11)
   let p13:=fun hu=>k185 p12 hu
   let p14:=nn (fun hu=>k73 p6 p13 hu)
   let p15:=fun hu=>k102 hu p14
   let p16:=nn (fun hu=>k65 hu p0 p15)
   let p17:=fun hu=>k224 hu p16
   let p18:=fun hu=>k268 hu a6
   let p19:=nn (fun hu=>k45 p17 hu p18)
   let p20:=fun hu=>k172 hu p19
   let p21:=fun hu=>k335 hu a2
   let p22:=nn (fun hu=>k24 hu p20 p21)
   let p23:=nn (fun hu=>k369 hu p22)
   let p24:=fun hu=>k212 p23 hu
   let p25:=fun hu=>k108 hu a2
   let p26:=nn (fun hu=>k75 p24 hu p25)
   let p27:=fun hu=>k331 hu p26
   let p28:=fun hu=>k190 hu a2
   let p29:=nn (fun hu=>k365 p22 p27 hu p28)
   let p30:=fun hu=>k124 hu p29
   let p31:=fun hu=>k259 hu a6
   let p32:=nn (fun hu=>k16 p30 hu p31)
   let p33:=fun hu=>k201 p32 hu
   let p34:=fun hu=>k271 hu a5
   let p35:=nn (fun hu=>k63 hu p33 p34)
   let p36:=fun hu=>k129 hu p35
   let p37:=fun hu=>k338 hu a1
   let p38:=fun hu=>k363 hu p36 p37
   let p39:=fun hu=>k139 hu a5
   let p40:=nn (fun hu=>k67 hu p38 p39)
   let p41:=fun hu=>k198 hu a4
   let p42:=nn (fun hu=>k364 p40 hu p37 p41)
   let p43:=fun hu=>k315 hu p42
   let p44:=fun hu=>k241 hu a1
   let p45:=nn (fun hu=>k37 p43 hu p44)
   let p46:=fun hu=>k152 hu p45
   let p47:=fun hu=>k233 hu p42
   let p48:=fun hu=>k204 hu a4
   let p49:=nn (fun hu=>k30 p47 p48 hu)
   let p50:=fun hu=>k265 hu p49
   let p51:=nn (fun hu=>k13 hu p46 p50)
   let p52:=fun hu=>k296 p51 hu
   let p53:=fun hu=>k278 p12 hu
   let p54:=fun hu=>k367 hu a1 a2 a3 p41 a5 a6
   let p55:=nn (fun hu=>k80 hu p53 p54)
   let p56:=fun hu=>k96 hu p55
   let p57:=fun hu=>k289 hu p14
   let p58:=nn (fun hu=>k17 p56 hu p57)
   let p59:=fun hu=>k94 p58 hu
   let p60:=fun hu=>k303 hu a0
   let p61:=fun hu=>k313 hu p45
   let p62:=nn (fun hu=>k10 p60 p61 hu)
   let p63:=fun hu=>k295 p62 hu
   k72 p52 p59 p63
  have k371:c 45 = 2 → c 46 = 2 → c 47 = 1 → c 48 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k207 hu a2
   let p2:=fun hu=>k310 hu a2
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k370 hu a0 a1 a2 a3 a4 a5
   let p5:=fun hu=>k232 hu a0
   let p6:=nn (fun hu=>k76 p4 hu p5)
   let p7:=fun hu=>k215 hu p6
   let p8:=nn (fun hu=>k23 p3 p7 hu)
   let p9:=fun hu=>k181 hu p8
   let p10:=nn (fun hu=>k6 hu p2 p9)
   let p11:=fun hu=>k351 p10 hu
   let p12:=fun hu=>k105 hu a0
   let p13:=fun hu=>k366 hu p11 p12
   let p14:=nn (fun hu=>k28 hu p1 p13)
   let p15:=fun hu=>k147 p14 hu
   let p16:=fun hu=>k357 hu
   let p17:=nn (fun hu=>k39 p15 p16 hu)
   let p18:=fun hu=>k209 hu p17
   let p19:=nn (fun hu=>k34 p0 hu p18)
   let p20:=fun hu=>k278 p19 hu
   let p21:=fun hu=>k198 hu a3
   let p22:=fun hu=>k367 hu a0 a1 a2 p21 a4 a5
   let p23:=nn (fun hu=>k80 hu p20 p22)
   let p24:=fun hu=>k96 hu p23
   let p25:=fun hu=>k221 p14 hu
   let p26:=fun hu=>k185 p19 hu
   let p27:=nn (fun hu=>k73 p25 p26 hu)
   let p28:=fun hu=>k289 hu p27
   let p29:=nn (fun hu=>k17 p24 hu p28)
   let p30:=fun hu=>k94 p29 hu
   let p31:=fun hu=>k154 hu p23
   let p32:=fun hu=>k304 hu p6
   let p33:=nn (fun hu=>k10 p31 p32 hu)
   let p34:=fun hu=>k295 p33 hu
   let p35:=nn (fun hu=>k72 hu p30 p34)
   let p36:=fun hu=>k296 hu p35
   let p37:=fun hu=>k243 hu a2
   let p38:=fun hu=>k102 hu p27
   let p39:=nn (fun hu=>k65 hu p37 p38)
   let p40:=fun hu=>k224 hu p39
   let p41:=fun hu=>k268 hu a5
   let p42:=nn (fun hu=>k45 p40 hu p41)
   let p43:=fun hu=>k172 hu p42
   let p44:=fun hu=>k335 hu a1
   let p45:=nn (fun hu=>k24 hu p43 p44)
   let p46:=nn (fun hu=>k369 hu p45)
   let p47:=fun hu=>k212 p46 hu
   let p48:=fun hu=>k108 hu a1
   let p49:=nn (fun hu=>k75 p47 hu p48)
   let p50:=fun hu=>k331 hu p49
   let p51:=fun hu=>k190 hu a1
   let p52:=nn (fun hu=>k365 p45 p50 hu p51)
   let p53:=fun hu=>k124 hu p52
   let p54:=fun hu=>k259 hu a5
   let p55:=nn (fun hu=>k16 p53 hu p54)
   let p56:=fun hu=>k201 p55 hu
   let p57:=fun hu=>k271 hu a4
   let p58:=nn (fun hu=>k63 hu p56 p57)
   let p59:=fun hu=>k129 hu p58
   let p60:=fun hu=>k338 hu a0
   let p61:=fun hu=>k363 hu p59 p60
   let p62:=fun hu=>k139 hu a4
   let p63:=nn (fun hu=>k67 hu p61 p62)
   let p64:=nn (fun hu=>k364 p63 hu p60 p21)
   let p65:=fun hu=>k315 hu p64
   let p66:=fun hu=>k241 hu a0
   let p67:=nn (fun hu=>k37 p65 hu p66)
   let p68:=fun hu=>k152 hu p67
   let p69:=fun hu=>k233 hu p64
   let p70:=fun hu=>k204 hu a3
   let p71:=nn (fun hu=>k30 p69 p70 hu)
   let p72:=fun hu=>k265 hu p71
   k13 p36 p68 p72
  have k372:c 27 ≠ 2 → c 37 = 0 → c 16 = 0 → c 43 ≠ 0 → c 45 ≠ 2 → c 48 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k147 a2 hu
   let p2:=fun hu=>k357 hu
   let p3:=nn (fun hu=>k39 p1 p2 hu)
   let p4:=fun hu=>k209 hu p3
   let p5:=nn (fun hu=>k34 p0 hu p4)
   let p6:=fun hu=>k278 p5 hu
   let p7:=fun hu=>k360 hu
   let p8:=fun hu=>k339 hu a2
   let p9:=fun hu=>k194 hu a1
   let p10:=nn (fun hu=>k41 p9 hu a0)
   let p11:=fun hu=>k337 p10 hu
   let p12:=nn (fun hu=>k81 hu p11 a4)
   let p13:=fun hu=>k103 hu p12
   let p14:=fun hu=>k128 hu p3
   let p15:=nn (fun hu=>k4 p13 hu p14)
   let p16:=fun hu=>k252 p15 hu
   let p17:=nn (fun hu=>k19 p8 p16 hu)
   let p18:=fun hu=>k302 p17 hu
   let p19:=nn (fun hu=>k76 a3 hu p18)
   let p20:=fun hu=>k215 hu p19
   let p21:=nn (fun hu=>k23 p7 p20 hu)
   let p22:=fun hu=>k250 p21 hu
   let p23:=nn (fun hu=>k80 hu p6 p22)
   let p24:=fun hu=>k96 hu p23
   let p25:=fun hu=>k221 a2 hu
   let p26:=fun hu=>k185 p5 hu
   let p27:=nn (fun hu=>k73 p25 p26 hu)
   let p28:=fun hu=>k289 hu p27
   let p29:=nn (fun hu=>k17 p24 hu p28)
   let p30:=fun hu=>k94 p29 hu
   let p31:=fun hu=>k154 hu p23
   let p32:=fun hu=>k304 hu p19
   let p33:=nn (fun hu=>k10 p31 p32 hu)
   let p34:=fun hu=>k295 p33 hu
   let p35:=nn (fun hu=>k72 hu p30 p34)
   let p36:=fun hu=>k296 hu p35
   let p37:=fun hu=>k198 hu a5
   let p38:=nn (fun hu=>k364 a1 hu a0 p37)
   let p39:=fun hu=>k315 hu p38
   let p40:=fun hu=>k314 p33 hu
   let p41:=nn (fun hu=>k37 p39 hu p40)
   let p42:=fun hu=>k152 hu p41
   let p43:=fun hu=>k233 hu p38
   let p44:=fun hu=>k204 hu a5
   let p45:=nn (fun hu=>k30 p43 p44 hu)
   let p46:=fun hu=>k265 hu p45
   k13 p36 p42 p46
  have k373:c 37 = 0 → c 16 = 0 → c 43 ≠ 0 → c 45 ≠ 2 → c 48 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k362 hu
   let p1:=nn (fun hu=>k372 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k118 hu p1
   let p3:=nn (fun hu=>k15 hu p0 p2)
   let p4:=fun hu=>k135 hu p3
   let p5:=fun hu=>k147 a1 hu
   let p6:=fun hu=>k357 hu
   let p7:=nn (fun hu=>k39 p5 p6 hu)
   let p8:=fun hu=>k128 hu p7
   let p9:=nn (fun hu=>k4 p4 hu p8)
   let p10:=fun hu=>k104 p9 hu
   let p11:=nn (fun hu=>k81 hu p10 a3)
   let p12:=fun hu=>k239 hu p11
   let p13:=fun hu=>k359 hu
   let p14:=fun hu=>k209 hu p7
   let p15:=nn (fun hu=>k34 p13 hu p14)
   let p16:=fun hu=>k278 p15 hu
   let p17:=fun hu=>k360 hu
   let p18:=fun hu=>k339 hu a1
   let p19:=fun hu=>k252 p9 hu
   let p20:=nn (fun hu=>k19 p18 p19 hu)
   let p21:=fun hu=>k302 p20 hu
   let p22:=nn (fun hu=>k76 a2 hu p21)
   let p23:=fun hu=>k215 hu p22
   let p24:=nn (fun hu=>k23 p17 p23 hu)
   let p25:=fun hu=>k250 p24 hu
   let p26:=nn (fun hu=>k80 hu p16 p25)
   let p27:=fun hu=>k154 hu p26
   let p28:=fun hu=>k304 hu p22
   let p29:=nn (fun hu=>k10 p27 p28 hu)
   let p30:=fun hu=>k314 p29 hu
   let p31:=nn (fun hu=>k37 p12 hu p30)
   let p32:=fun hu=>k316 p31 hu
   let p33:=fun hu=>k236 hu a0
   let p34:=fun hu=>k198 hu a4
   let p35:=nn (fun hu=>k56 p33 p34 hu)
   let p36:=fun hu=>k286 p35 hu
   let p37:=nn (fun hu=>k68 hu p32 p36)
   let p38:=fun hu=>k233 hu p37
   let p39:=fun hu=>k204 hu a4
   let p40:=fun hu=>k96 hu p26
   let p41:=fun hu=>k221 a1 hu
   let p42:=fun hu=>k185 p15 hu
   let p43:=nn (fun hu=>k73 p41 p42 hu)
   let p44:=fun hu=>k289 hu p43
   let p45:=nn (fun hu=>k17 p40 hu p44)
   let p46:=fun hu=>k94 p45 hu
   let p47:=fun hu=>k295 p29 hu
   let p48:=nn (fun hu=>k72 hu p46 p47)
   let p49:=fun hu=>k296 hu p48
   let p50:=fun hu=>k152 hu p31
   let p51:=nn (fun hu=>k13 p49 p50 hu)
   let p52:=fun hu=>k265 p51 hu
   k30 p38 p39 p52
  have k374:c 16 = 0 → c 43 ≠ 0 → c 12 ≠ 0 → c 45 ≠ 2 → c 48 = 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k373 hu a0 a1 a3 a4
   let p2:=nn (fun hu=>k67 p1 hu a5)
   let p3:=fun hu=>k178 hu p2
   let p4:=nn (fun hu=>k20 a2 p3 hu)
   let p5:=fun hu=>k110 hu p4
   let p6:=nn (fun hu=>k15 hu p0 p5)
   let p7:=fun hu=>k135 hu p6
   let p8:=fun hu=>k147 a0 hu
   let p9:=fun hu=>k357 hu
   let p10:=nn (fun hu=>k39 p8 p9 hu)
   let p11:=fun hu=>k128 hu p10
   let p12:=nn (fun hu=>k4 p7 hu p11)
   let p13:=fun hu=>k104 p12 hu
   let p14:=nn (fun hu=>k81 hu p13 a3)
   let p15:=fun hu=>k239 hu p14
   let p16:=fun hu=>k359 hu
   let p17:=fun hu=>k209 hu p10
   let p18:=nn (fun hu=>k34 p16 hu p17)
   let p19:=fun hu=>k278 p18 hu
   let p20:=fun hu=>k360 hu
   let p21:=fun hu=>k339 hu a0
   let p22:=fun hu=>k252 p12 hu
   let p23:=nn (fun hu=>k19 p21 p22 hu)
   let p24:=fun hu=>k302 p23 hu
   let p25:=nn (fun hu=>k76 a1 hu p24)
   let p26:=fun hu=>k215 hu p25
   let p27:=nn (fun hu=>k23 p20 p26 hu)
   let p28:=fun hu=>k250 p27 hu
   let p29:=nn (fun hu=>k80 hu p19 p28)
   let p30:=fun hu=>k154 hu p29
   let p31:=fun hu=>k304 hu p25
   let p32:=nn (fun hu=>k10 p30 p31 hu)
   let p33:=fun hu=>k314 p32 hu
   let p34:=nn (fun hu=>k37 p15 hu p33)
   let p35:=fun hu=>k316 p34 hu
   let p36:=nn (fun hu=>k363 p2 a2 hu)
   let p37:=fun hu=>k292 p36 hu
   let p38:=nn (fun hu=>k68 hu p35 p37)
   let p39:=fun hu=>k233 hu p38
   let p40:=fun hu=>k204 hu a4
   let p41:=fun hu=>k96 hu p29
   let p42:=fun hu=>k221 a0 hu
   let p43:=fun hu=>k185 p18 hu
   let p44:=nn (fun hu=>k73 p42 p43 hu)
   let p45:=fun hu=>k289 hu p44
   let p46:=nn (fun hu=>k17 p41 hu p45)
   let p47:=fun hu=>k94 p46 hu
   let p48:=fun hu=>k295 p32 hu
   let p49:=nn (fun hu=>k72 hu p47 p48)
   let p50:=fun hu=>k296 hu p49
   let p51:=fun hu=>k152 hu p34
   let p52:=nn (fun hu=>k13 p50 p51 hu)
   let p53:=fun hu=>k265 p52 hu
   k30 p39 p40 p53
  have k375:c 30 = 2 → c 9 ≠ 0 → c 41 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k323 a0 hu
   let p1:=nn (fun hu=>k65 hu a3 p0)
   let p2:=fun hu=>k100 p1 hu
   let p3:=fun hu=>k146 hu a0
   let p4:=nn (fun hu=>k17 a1 hu p3)
   let p5:=fun hu=>k288 p4 hu
   k73 p2 p5 a2
  have k376:c 44 = 0 → c 5 ≠ 2 → c 41 ≠ 2 → c 3 ≠ 2 → c 30 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k96 hu a0
   let p1:=fun hu=>k375 hu p0 a2 a5
   let p2:=nn (fun hu=>k49 a4 hu p1)
   let p3:=fun hu=>k261 hu p2
   let p4:=nn (fun hu=>k7 hu p3 a3)
   let p5:=fun hu=>k174 p4 hu
   let p6:=fun hu=>k154 hu a0
   let p7:=nn (fun hu=>k10 p6 hu a1)
   let p8:=fun hu=>k294 p7 hu
   let p9:=fun hu=>k145 hu p2
   let p10:=nn (fun hu=>k17 p0 p9 hu)
   let p11:=fun hu=>k95 p10 hu
   k72 p5 p8 p11
  have k377:c 44 = 2 → c 41 ≠ 2 → c 30 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k279 hu a0
   let p2:=nn (fun hu=>k34 p0 hu p1)
   let p3:=fun hu=>k185 p2 hu
   let p4:=nn (fun hu=>k73 hu p3 a1)
   let p5:=fun hu=>k287 hu p4
   let p6:=fun hu=>k98 hu a0
   let p7:=nn (fun hu=>k17 p5 hu p6)
   let p8:=fun hu=>k375 hu p5 a1 a3
   let p9:=nn (fun hu=>k49 a2 hu p8)
   k145 p7 p9
  have k378:c 14 = 2 → c 11 ≠ 2 → c 43 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k181 hu a0
   let p1:=nn (fun hu=>k6 hu a3 p0)
   let p2:=fun hu=>k351 p1 hu
   let p3:=fun hu=>k216 a0 hu
   let p4:=nn (fun hu=>k76 a2 hu p3)
   let p5:=fun hu=>k301 hu p4
   k19 p2 p5 a1
  have k379:c 43 ≠ 0 → c 3 ≠ 2 → c 30 ≠ 0 → c 12 ≠ 0 → c 45 ≠ 2 → c 47 = 1 → c 48 = 1 → c 37 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k374 hu a0 a3 a4 a6 a7
   let p2:=fun hu=>k207 hu a5
   let p3:=nn (fun hu=>k28 p1 p2 hu)
   let p4:=fun hu=>k341 hu p3
   let p5:=fun hu=>k378 hu p4 a0 a8
   let p6:=nn (fun hu=>k23 p0 hu p5)
   let p7:=fun hu=>k249 p6 hu
   let p8:=fun hu=>k223 p3 hu
   let p9:=fun hu=>k243 hu a5
   let p10:=fun hu=>k377 hu p8 a2 p9
   let p11:=nn (fun hu=>k80 hu p7 p10)
   let p12:=fun hu=>k215 p6 hu
   let p13:=nn (fun hu=>k76 a0 p12 hu)
   let p14:=fun hu=>k305 hu p13
   k376 p11 p14 p8 a1 a2 p9
  have k380:c 44 = 0 → c 41 ≠ 2 → c 23 ≠ 1 → c 3 ≠ 2 → c 30 ≠ 0 → c 35 ≠ 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k376 a0 hu a1 a3 a4 a5)
   let p1:=fun hu=>k314 p0 hu
   let p2:=nn (fun hu=>k37 hu a2 p1)
   let p3:=fun hu=>k151 hu p2
   let p4:=fun hu=>k96 hu a0
   let p5:=fun hu=>k375 hu p4 a1 a5
   let p6:=nn (fun hu=>k49 a4 hu p5)
   let p7:=fun hu=>k261 hu p6
   let p8:=nn (fun hu=>k7 hu p7 a3)
   let p9:=fun hu=>k174 p8 hu
   let p10:=fun hu=>k295 p0 hu
   let p11:=nn (fun hu=>k72 p9 hu p10)
   let p12:=fun hu=>k297 hu p11
   let p13:=fun hu=>k280 p8 hu
   let p14:=nn (fun hu=>k43 p13 a6 hu)
   let p15:=fun hu=>k329 hu p14
   k13 p3 p12 p15
  have k381:c 3 = 0 → c 6 ≠ 0 → c 40 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a2)
   let p2:=fun hu=>k297 hu p1
   let p3:=fun hu=>k280 a0 hu
   let p4:=nn (fun hu=>k43 p3 a3 hu)
   let p5:=fun hu=>k329 hu p4
   k13 a1 p2 p5
  have k382:c 41 ≠ 2 → c 23 ≠ 1 → c 5 ≠ 0 → c 3 ≠ 2 → c 30 ≠ 0 → c 35 ≠ 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k380 hu a0 a1 a3 a4 a5 a6
   let p1:=fun hu=>k377 hu a0 a4 a5
   let p2:=nn (fun hu=>k80 p0 hu p1)
   let p3:=fun hu=>k155 hu p2
   let p4:=nn (fun hu=>k10 a2 p3 hu)
   let p5:=fun hu=>k314 p4 hu
   let p6:=nn (fun hu=>k37 hu a1 p5)
   let p7:=fun hu=>k151 hu p6
   let p8:=fun hu=>k295 p4 hu
   let p9:=fun hu=>k381 hu p7 p8 a6
   let p10:=nn (fun hu=>k7 p9 hu a3)
   let p11:=fun hu=>k261 p10 hu
   let p12:=nn (fun hu=>k49 a4 p11 hu)
   let p13:=fun hu=>k175 p10 hu
   let p14:=nn (fun hu=>k72 hu p13 p8)
   let p15:=fun hu=>k93 hu p14
   k375 p12 p15 a0 a5
  have k383:c 15 = 0 → c 22 ≠ 1 → c 46 = 2 → c 47 = 1 → c 48 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k171 a0 hu
   let p1:=fun hu=>k268 hu a6
   let p2:=nn (fun hu=>k45 p0 hu p1)
   let p3:=fun hu=>k346 p2 hu
   let p4:=fun hu=>k190 hu a2
   let p5:=nn (fun hu=>k365 a0 a1 hu p4)
   let p6:=fun hu=>k275 hu p5
   let p7:=fun hu=>k133 hu a4
   let p8:=nn (fun hu=>k2 p6 p7 hu)
   let p9:=fun hu=>k350 p8 hu
   let p10:=nn (fun hu=>k52 hu p3 p9)
   let p11:=fun hu=>k227 p10 hu
   let p12:=fun hu=>k219 hu a4
   let p13:=nn (fun hu=>k60 p11 p12 hu)
   let p14:=fun hu=>k143 hu p13
   let p15:=fun hu=>k121 hu p10
   let p16:=fun hu=>k124 hu p5
   let p17:=fun hu=>k259 hu a6
   let p18:=nn (fun hu=>k16 p16 hu p17)
   let p19:=fun hu=>k201 p18 hu
   let p20:=fun hu=>k271 hu a5
   let p21:=nn (fun hu=>k63 hu p19 p20)
   let p22:=fun hu=>k129 hu p21
   let p23:=fun hu=>k371 hu a2 a3 a4 a5 a6
   let p24:=fun hu=>k139 hu a5
   let p25:=fun hu=>k310 hu a3
   let p26:=nn (fun hu=>k379 hu p14 p15 p22 p23 a3 a4 p24 p25)
   let p27:=fun hu=>k230 p26 hu
   let p28:=nn (fun hu=>k81 p27 hu p23)
   let p29:=fun hu=>k337 hu p28
   let p30:=fun hu=>k104 hu p28
   let p31:=fun hu=>k207 hu a3
   let p32:=fun hu=>k240 hu p28
   let p33:=fun hu=>k303 hu p26
   let p34:=fun hu=>k243 hu a3
   let p35:=fun hu=>k355 hu a4
   let p36:=nn (fun hu=>k382 hu p32 p33 p14 p15 p34 p35)
   let p37:=fun hu=>k223 hu p36
   let p38:=nn (fun hu=>k28 hu p31 p37)
   let p39:=fun hu=>k147 p38 hu
   let p40:=fun hu=>k357 hu
   let p41:=nn (fun hu=>k39 p39 p40 hu)
   let p42:=fun hu=>k128 hu p41
   let p43:=nn (fun hu=>k4 hu p30 p42)
   let p44:=fun hu=>k135 p43 hu
   let p45:=fun hu=>k362 hu
   let p46:=nn (fun hu=>k15 p44 p45 hu)
   let p47:=fun hu=>k118 p46 hu
   let p48:=nn (fun hu=>k41 hu p29 p47)
   let p49:=fun hu=>k363 hu p22 p47
   let p50:=nn (fun hu=>k67 hu p49 p24)
   k194 p48 p50
  have k384:c 16 = 0 → c 41 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k221 a0 hu
   let p2:=nn (fun hu=>k73 p1 hu a1)
   let p3:=fun hu=>k185 hu p2
   let p4:=fun hu=>k147 a0 hu
   let p5:=fun hu=>k357 hu
   let p6:=nn (fun hu=>k39 p4 p5 hu)
   let p7:=fun hu=>k209 hu p6
   k34 p0 p3 p7
  have k385:c 30 = 1 → c 3 ≠ 2 → c 31 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k261 hu a0
   let p1:=nn (fun hu=>k7 hu p0 a1)
   let p2:=fun hu=>k141 p1 hu
   let p3:=fun hu=>k122 a0 hu
   let p4:=nn (fun hu=>k52 a2 p3 hu)
   let p5:=fun hu=>k229 p4 hu
   k60 p2 a3 p5
  have k386:c 34 = 0 → c 13 ≠ 0 → c 19 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k16 p0 hu a3)
   let p2:=fun hu=>k125 p1 hu
   let p3:=fun hu=>k342 hu a0
   let p4:=nn (fun hu=>k32 p3 a2 hu)
   let p5:=fun hu=>k326 hu p4
   k21 a1 p2 p5
  have k387:c 12 = 0 → c 1 ≠ 0 → c 45 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k177 a0 hu
   let p1:=nn (fun hu=>k67 p0 hu a3)
   let p2:=fun hu=>k195 hu p1
   let p3:=fun hu=>k109 hu a0
   let p4:=fun hu=>k362 hu
   let p5:=nn (fun hu=>k15 p3 p4 hu)
   let p6:=fun hu=>k118 p5 hu
   let p7:=nn (fun hu=>k41 hu p2 p6)
   let p8:=fun hu=>k336 p7 hu
   let p9:=fun hu=>k136 hu p5
   let p10:=nn (fun hu=>k4 a1 hu p9)
   let p11:=fun hu=>k104 p10 hu
   k81 p8 p11 a2
  have k388:c 13 = 0 → c 4 ≠ 1 → c 22 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=nn (fun hu=>k36 p0 a2 hu)
   let p2:=fun hu=>k159 hu p1
   let p3:=nn (fun hu=>k9 hu a1 p2)
   let p4:=fun hu=>k272 p3 hu
   let p5:=fun hu=>k163 hu a0
   let p6:=fun hu=>k116 hu p1
   let p7:=nn (fun hu=>k18 p5 hu p6)
   let p8:=fun hu=>k112 p7 hu
   k71 p4 p8 a3
  have k389:c 22 ≠ 1 → c 46 = 2 → c 47 = 1 → c 48 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k383 hu a0 a1 a2 a3 a4 a5
   let p2:=fun hu=>k335 hu a1
   let p3:=nn (fun hu=>k24 p1 hu p2)
   let p4:=fun hu=>k172 p3 hu
   let p5:=fun hu=>k268 hu a5
   let p6:=nn (fun hu=>k45 hu p4 p5)
   let p7:=fun hu=>k224 p6 hu
   let p8:=fun hu=>k243 hu a2
   let p9:=nn (fun hu=>k65 p7 p8 hu)
   let p10:=fun hu=>k102 p9 hu
   let p11:=fun hu=>k384 hu p10
   let p12:=fun hu=>k207 hu a2
   let p13:=nn (fun hu=>k28 p11 p12 hu)
   let p14:=fun hu=>k148 p13 hu
   let p15:=nn (fun hu=>k39 hu p0 p14)
   let p16:=fun hu=>k127 hu p15
   let p17:=fun hu=>k371 hu a1 a2 a3 a4 a5
   let p18:=fun hu=>k139 hu a4
   let p19:=fun hu=>k387 hu p16 p17 p18
   let p20:=fun hu=>k319 hu p3
   let p21:=fun hu=>k190 hu a1
   let p22:=fun hu=>k388 hu p20 a0 p21
   let p23:=fun hu=>k307 hu a3
   let p24:=fun hu=>k259 hu a5
   let p25:=fun hu=>k386 hu p22 p23 p24
   let p26:=fun hu=>k271 hu a4
   let p27:=nn (fun hu=>k63 p25 hu p26)
   let p28:=fun hu=>k130 hu p27
   let p29:=fun hu=>k201 hu p27
   let p30:=nn (fun hu=>k16 hu p29 p24)
   let p31:=fun hu=>k149 p30 hu
   let p32:=fun hu=>k361 hu
   let p33:=nn (fun hu=>k35 p31 p32 hu)
   let p34:=fun hu=>k211 hu p33
   k20 p19 p28 p34
  have k390:c 46 = 2 → c 47 = 1 → c 48 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k389 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k331 p0 hu
   let p2:=fun hu=>k108 hu a0
   let p3:=nn (fun hu=>k75 hu p1 p2)
   let p4:=fun hu=>k212 hu p3
   let p5:=fun hu=>k255 hu p0
   let p6:=fun hu=>k335 hu a0
   let p7:=nn (fun hu=>k24 hu p5 p6)
   let p8:=fun hu=>k318 hu p7
   k368 p0 p4 p8
  have k391:c 45 ≠ 2 → c 41 ≠ 2 → c 3 ≠ 2 → c 30 ≠ 0 → c 12 ≠ 0 → c 47 = 1 → c 48 = 1 → c 37 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k379 hu a2 a3 a4 a0 a5 a6 a7 a8)
   let p1:=fun hu=>k303 hu p0
   let p2:=fun hu=>k243 hu a5
   let p3:=fun hu=>k355 hu a6
   let p4:=nn (fun hu=>k382 a1 hu p1 a2 a3 p2 p3)
   let p5:=fun hu=>k230 p0 hu
   let p6:=nn (fun hu=>k81 p5 hu a0)
   k240 p4 p6
  have k392:c 16 = 2 → c 3 ≠ 2 → c 30 ≠ 0 → c 12 ≠ 0 → c 47 = 1 → c 48 = 1 → c 37 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k341 hu a0
   let p2:=fun hu=>k223 a0 hu
   let p3:=nn (fun hu=>k391 hu p2 a1 a2 a3 a4 a5 a6 a7)
   let p4:=fun hu=>k105 hu p3
   let p5:=nn (fun hu=>k366 a0 hu p4)
   let p6:=fun hu=>k300 p5 hu
   let p7:=fun hu=>k378 hu p1 p6 a7
   let p8:=nn (fun hu=>k23 p0 hu p7)
   let p9:=fun hu=>k232 hu p3
   let p10:=nn (fun hu=>k76 p6 hu p9)
   k215 p8 p10
  have k393:c 44 = 0 → c 40 ≠ 0 → c 5 ≠ 1 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k96 hu a0
   let p1:=nn (fun hu=>k17 p0 hu a3)
   let p2:=fun hu=>k94 p1 hu
   let p3:=fun hu=>k154 hu a0
   let p4:=nn (fun hu=>k10 p3 a2 hu)
   let p5:=fun hu=>k295 p4 hu
   k72 a1 p2 p5
  have k394:c 45 = 2 → c 44 ≠ 1 → c 9 ≠ 2 → c 12 ≠ 0 → c 48 = 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k338 hu a0
   let p1:=fun hu=>k363 hu a3 p0
   let p2:=nn (fun hu=>k67 hu p1 a5)
   let p3:=fun hu=>k198 hu a4
   let p4:=nn (fun hu=>k364 p2 hu p0 p3)
   let p5:=fun hu=>k315 hu p4
   let p6:=fun hu=>k241 hu a0
   let p7:=nn (fun hu=>k37 p5 hu p6)
   let p8:=fun hu=>k313 hu p7
   let p9:=fun hu=>k152 hu p7
   let p10:=fun hu=>k233 hu p4
   let p11:=fun hu=>k204 hu a4
   let p12:=nn (fun hu=>k30 p10 p11 hu)
   let p13:=fun hu=>k265 hu p12
   let p14:=nn (fun hu=>k13 hu p9 p13)
   let p15:=fun hu=>k296 p14 hu
   let p16:=fun hu=>k393 hu p15 p8 a2
   let p17:=nn (fun hu=>k80 p16 a1 hu)
   let p18:=fun hu=>k156 hu p17
   let p19:=nn (fun hu=>k10 hu p8 p18)
   let p20:=fun hu=>k303 p19 hu
   let p21:=fun hu=>k360 hu
   let p22:=fun hu=>k250 hu p17
   let p23:=nn (fun hu=>k23 p21 hu p22)
   let p24:=fun hu=>k215 p23 hu
   let p25:=fun hu=>k232 hu a0
   k76 p20 p24 p25
  have k395:c 15 = 0 → c 22 = 1 → c 47 = 1 → c 48 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k207 hu a2
   let p1:=fun hu=>k171 a0 hu
   let p2:=fun hu=>k268 hu a5
   let p3:=nn (fun hu=>k45 p1 hu p2)
   let p4:=fun hu=>k346 p3 hu
   let p5:=fun hu=>k183 hu a1
   let p6:=fun hu=>k333 a0 hu
   let p7:=fun hu=>k390 hu a2 a3 a4 a5
   let p8:=nn (fun hu=>k85 p6 hu p7)
   let p9:=fun hu=>k189 hu p8
   let p10:=fun hu=>k318 hu a0
   let p11:=fun hu=>k158 hu a1
   let p12:=nn (fun hu=>k9 p10 p11 hu)
   let p13:=fun hu=>k274 p12 hu
   let p14:=nn (fun hu=>k71 hu p9 p13)
   let p15:=fun hu=>k111 hu p14
   let p16:=fun hu=>k115 hu a1
   let p17:=nn (fun hu=>k18 p15 p16 hu)
   let p18:=fun hu=>k165 p17 hu
   let p19:=nn (fun hu=>k21 hu p5 p18)
   let p20:=fun hu=>k275 hu p19
   let p21:=fun hu=>k133 hu a3
   let p22:=nn (fun hu=>k2 p20 p21 hu)
   let p23:=fun hu=>k350 p22 hu
   let p24:=nn (fun hu=>k52 hu p4 p23)
   let p25:=fun hu=>k227 p24 hu
   let p26:=fun hu=>k219 hu a3
   let p27:=nn (fun hu=>k60 p25 p26 hu)
   let p28:=fun hu=>k143 hu p27
   let p29:=fun hu=>k121 hu p24
   let p30:=fun hu=>k124 hu p19
   let p31:=fun hu=>k259 hu a5
   let p32:=nn (fun hu=>k16 p30 hu p31)
   let p33:=fun hu=>k201 p32 hu
   let p34:=fun hu=>k271 hu a4
   let p35:=nn (fun hu=>k63 hu p33 p34)
   let p36:=fun hu=>k129 hu p35
   let p37:=fun hu=>k139 hu a4
   let p38:=fun hu=>k310 hu a2
   let p39:=fun hu=>k392 hu p28 p29 p36 a2 a3 p37 p38
   let p40:=nn (fun hu=>k28 hu p0 p39)
   let p41:=fun hu=>k359 hu
   let p42:=nn (fun hu=>k384 p40 hu)
   let p43:=fun hu=>k186 hu p42
   let p44:=nn (fun hu=>k34 p41 hu p43)
   let p45:=fun hu=>k278 p44 hu
   let p46:=fun hu=>k289 hu p42
   let p47:=fun hu=>k394 hu p45 p46 p36 a3 p37
   let p48:=nn (fun hu=>k374 p40 hu p36 p47 a3 p37)
   let p49:=fun hu=>k230 p48 hu
   let p50:=nn (fun hu=>k81 p49 hu p47)
   let p51:=fun hu=>k337 hu p50
   let p52:=fun hu=>k104 hu p50
   let p53:=fun hu=>k147 p40 hu
   let p54:=fun hu=>k357 hu
   let p55:=nn (fun hu=>k39 p53 p54 hu)
   let p56:=fun hu=>k128 hu p55
   let p57:=nn (fun hu=>k4 hu p52 p56)
   let p58:=fun hu=>k135 p57 hu
   let p59:=fun hu=>k362 hu
   let p60:=nn (fun hu=>k15 p58 p59 hu)
   let p61:=fun hu=>k118 p60 hu
   let p62:=nn (fun hu=>k41 hu p51 p61)
   let p63:=fun hu=>k363 hu p36 p61
   let p64:=nn (fun hu=>k67 hu p63 p37)
   k194 p62 p64
  have k396:c 41 = 2 → c 45 ≠ 0 → c 31 ≠ 0 → c 35 ≠ 1 → c 48 = 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k102 hu a0
   let p1:=nn (fun hu=>k65 hu a3 p0)
   let p2:=fun hu=>k321 hu p1
   let p3:=fun hu=>k224 hu p1
   let p4:=nn (fun hu=>k45 p3 hu a5)
   let p5:=fun hu=>k346 p4 hu
   let p6:=nn (fun hu=>k52 a2 p5 hu)
   let p7:=fun hu=>k123 hu p6
   let p8:=nn (fun hu=>k49 p2 hu p7)
   let p9:=fun hu=>k145 hu p8
   let p10:=fun hu=>k289 hu a0
   let p11:=nn (fun hu=>k17 hu p9 p10)
   let p12:=fun hu=>k93 p11 hu
   let p13:=fun hu=>k219 hu a4
   let p14:=nn (fun hu=>k385 p8 hu a2 p13)
   let p15:=fun hu=>k176 p14 hu
   let p16:=nn (fun hu=>k72 p12 hu p15)
   let p17:=fun hu=>k294 hu p16
   let p18:=fun hu=>k96 p11 hu
   let p19:=fun hu=>k359 hu
   let p20:=fun hu=>k186 hu a0
   let p21:=nn (fun hu=>k34 p19 hu p20)
   let p22:=fun hu=>k278 p21 hu
   let p23:=nn (fun hu=>k80 p18 p22 hu)
   let p24:=fun hu=>k156 hu p23
   let p25:=nn (fun hu=>k10 hu p17 p24)
   let p26:=fun hu=>k312 p25 hu
   let p27:=fun hu=>k355 hu a4
   let p28:=fun hu=>k282 p14 hu
   let p29:=nn (fun hu=>k43 hu p27 p28)
   let p30:=fun hu=>k327 hu p29
   let p31:=fun hu=>k297 hu p16
   let p32:=nn (fun hu=>k13 p30 p31 hu)
   let p33:=fun hu=>k153 p32 hu
   let p34:=nn (fun hu=>k37 p26 hu p33)
   let p35:=fun hu=>k240 p34 hu
   let p36:=fun hu=>k303 p25 hu
   let p37:=fun hu=>k360 hu
   let p38:=fun hu=>k250 hu p23
   let p39:=nn (fun hu=>k23 p37 hu p38)
   let p40:=fun hu=>k215 p39 hu
   let p41:=nn (fun hu=>k76 p36 p40 hu)
   let p42:=fun hu=>k232 p41 hu
   k81 a1 p35 p42
  have k397:c 22 = 1 → c 47 = 1 → c 48 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k115 hu a0
   let p1:=fun hu=>k158 hu a0
   let p2:=fun hu=>k395 hu a0 a1 a2 a3 a4
   let p3:=fun hu=>k255 hu a0
   let p4:=nn (fun hu=>k24 p2 p3 hu)
   let p5:=fun hu=>k320 hu p4
   let p6:=nn (fun hu=>k9 hu p1 p5)
   let p7:=fun hu=>k272 p6 hu
   let p8:=fun hu=>k331 a0 hu
   let p9:=fun hu=>k160 p6 hu
   let p10:=fun hu=>k169 a0 hu
   let p11:=nn (fun hu=>k40 p9 p10 hu)
   let p12:=fun hu=>k214 p11 hu
   let p13:=nn (fun hu=>k75 hu p8 p12)
   let p14:=fun hu=>k106 p13 hu
   let p15:=fun hu=>k390 hu a1 a2 a3 a4
   let p16:=nn (fun hu=>k85 p14 hu p15)
   let p17:=fun hu=>k189 hu p16
   let p18:=nn (fun hu=>k71 p7 p17 hu)
   let p19:=fun hu=>k113 hu p18
   let p20:=nn (fun hu=>k18 hu p0 p19)
   let p21:=fun hu=>k163 p20 hu
   let p22:=fun hu=>k307 hu a2
   let p23:=fun hu=>k259 hu a4
   let p24:=fun hu=>k386 hu p21 p22 p23
   let p25:=fun hu=>k271 hu a3
   let p26:=nn (fun hu=>k63 p24 hu p25)
   let p27:=fun hu=>k130 hu p26
   let p28:=fun hu=>k201 hu p26
   let p29:=nn (fun hu=>k16 hu p28 p23)
   let p30:=fun hu=>k149 p29 hu
   let p31:=fun hu=>k361 hu
   let p32:=nn (fun hu=>k35 p30 p31 hu)
   let p33:=fun hu=>k211 hu p32
   let p34:=nn (fun hu=>k20 hu p27 p33)
   let p35:=fun hu=>k177 p34 hu
   let p36:=fun hu=>k139 hu a3
   let p37:=nn (fun hu=>k67 p35 hu p36)
   let p38:=fun hu=>k195 hu p37
   let p39:=fun hu=>k109 hu p34
   let p40:=fun hu=>k362 hu
   let p41:=nn (fun hu=>k15 p39 p40 hu)
   let p42:=fun hu=>k118 p41 hu
   let p43:=nn (fun hu=>k41 hu p38 p42)
   let p44:=fun hu=>k336 p43 hu
   let p45:=fun hu=>k133 hu a2
   let p46:=fun hu=>k183 hu a0
   let p47:=nn (fun hu=>k21 p21 p46 hu)
   let p48:=fun hu=>k277 hu p47
   let p49:=nn (fun hu=>k2 hu p45 p48)
   let p50:=fun hu=>k348 p49 hu
   let p51:=fun hu=>k243 hu a1
   let p52:=fun hu=>k268 hu a4
   let p53:=fun hu=>k396 hu p44 p50 p51 a2 p52
   let p54:=fun hu=>k384 hu p53
   let p55:=fun hu=>k207 hu a1
   let p56:=nn (fun hu=>k28 p54 p55 hu)
   let p57:=fun hu=>k136 hu p41
   let p58:=nn (fun hu=>k366 p56 hu p57)
   let p59:=fun hu=>k300 p58 hu
   let p60:=fun hu=>k360 hu
   let p61:=fun hu=>k341 hu p56
   let p62:=fun hu=>k310 hu a1
   let p63:=fun hu=>k378 hu p61 p59 p62
   let p64:=nn (fun hu=>k23 p60 hu p63)
   let p65:=fun hu=>k215 p64 hu
   let p66:=fun hu=>k357 hu
   let p67:=fun hu=>k148 p56 hu
   let p68:=nn (fun hu=>k39 hu p66 p67)
   let p69:=fun hu=>k127 hu p68
   let p70:=nn (fun hu=>k387 p34 p69 hu p36)
   let p71:=fun hu=>k232 hu p70
   k76 p59 p65 p71
  have k398:c 45 = 2 → c 16 = 2 → c 2 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k341 hu a1
   let p2:=fun hu=>k105 hu a0
   let p3:=nn (fun hu=>k366 a1 hu p2)
   let p4:=fun hu=>k300 p3 hu
   let p5:=fun hu=>k378 hu p1 p4 a2
   let p6:=nn (fun hu=>k23 p0 hu p5)
   let p7:=fun hu=>k232 hu a0
   let p8:=nn (fun hu=>k76 p4 hu p7)
   k215 p6 p8
  have k399:c 34 = 1 → c 12 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k201 hu a0
   let p1:=nn (fun hu=>k16 hu p0 a2)
   let p2:=fun hu=>k149 p1 hu
   let p3:=fun hu=>k361 hu
   let p4:=fun hu=>k130 hu a0
   let p5:=nn (fun hu=>k20 a1 p4 hu)
   let p6:=fun hu=>k211 p5 hu
   k35 p2 p3 p6
  have k400:c 15 = 1 → c 22 = 2 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k319 hu a0
   let p1:=fun hu=>k159 hu a1
   let p2:=nn (fun hu=>k9 hu p0 p1)
   let p3:=fun hu=>k160 p2 hu
   let p4:=fun hu=>k170 a1 hu
   let p5:=nn (fun hu=>k40 p3 hu p4)
   let p6:=fun hu=>k334 a0 hu
   let p7:=nn (fun hu=>k85 hu p6 a2)
   let p8:=fun hu=>k106 hu p7
   let p9:=fun hu=>k332 a1 hu
   let p10:=nn (fun hu=>k75 p8 hu p9)
   k213 p5 p10
  have k401:c 22 = 2 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k400 hu a0 a1
   let p1:=fun hu=>k256 hu a0
   let p2:=nn (fun hu=>k24 hu p0 p1)
   let p3:=nn (fun hu=>k369 hu p2)
   let p4:=fun hu=>k212 p3 hu
   let p5:=fun hu=>k333 p2 hu
   let p6:=nn (fun hu=>k85 p5 hu a1)
   let p7:=fun hu=>k107 hu p6
   let p8:=fun hu=>k332 a0 hu
   k75 p4 p7 p8
  have k402:c 46 = 1 → c 22 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k157 hu a1
   let p1:=fun hu=>k254 hu a1
   let p2:=fun hu=>k334 hu a0
   let p3:=nn (fun hu=>k24 p1 p2 hu)
   let p4:=fun hu=>k320 hu p3
   let p5:=nn (fun hu=>k9 p0 hu p4)
   let p6:=fun hu=>k168 a1 hu
   let p7:=fun hu=>k330 a1 hu
   let p8:=fun hu=>k107 hu a0
   let p9:=nn (fun hu=>k75 p7 p8 hu)
   let p10:=fun hu=>k214 hu p9
   let p11:=nn (fun hu=>k40 p6 hu p10)
   k161 p5 p11
  have k403:c 16 = 2 → c 12 = 0 → c 37 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k148 a0 hu
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k127 hu p2
   let p4:=fun hu=>k398 hu a0 a3
   k387 a1 p3 p4 a2
  have k404:c 47 = 1 → c 48 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k397 hu a0 a1 a2 a3
   let p1:=fun hu=>k390 hu a0 a1 a2 a3
   let p2:=fun hu=>k401 hu p1
   let p3:=nn (fun hu=>k36 hu p0 p2)
   let p4:=fun hu=>k114 hu p3
   let p5:=fun hu=>k182 hu p3
   let p6:=fun hu=>k207 hu a0
   let p7:=fun hu=>k307 hu a1
   let p8:=fun hu=>k259 hu a3
   let p9:=fun hu=>k386 hu p5 p7 p8
   let p10:=fun hu=>k271 hu a2
   let p11:=nn (fun hu=>k63 p9 hu p10)
   let p12:=nn (fun hu=>k399 p11 hu p8)
   let p13:=fun hu=>k139 hu a2
   let p14:=fun hu=>k310 hu a0
   let p15:=fun hu=>k403 hu p12 p13 p14
   let p16:=nn (fun hu=>k28 hu p6 p15)
   let p17:=nn (fun hu=>k384 p16 hu)
   let p18:=fun hu=>k177 p12 hu
   let p19:=nn (fun hu=>k67 p18 hu p13)
   let p20:=fun hu=>k195 hu p19
   let p21:=fun hu=>k109 hu p12
   let p22:=fun hu=>k362 hu
   let p23:=nn (fun hu=>k15 p21 p22 hu)
   let p24:=fun hu=>k118 p23 hu
   let p25:=nn (fun hu=>k41 hu p20 p24)
   let p26:=fun hu=>k336 p25 hu
   let p27:=fun hu=>k243 hu a0
   let p28:=fun hu=>k268 hu a3
   let p29:=nn (fun hu=>k396 p17 p26 hu p27 a1 p28)
   let p30:=fun hu=>k348 hu p29
   let p31:=fun hu=>k133 hu a1
   let p32:=nn (fun hu=>k2 p30 p31 hu)
   let p33:=fun hu=>k277 p32 hu
   let p34:=nn (fun hu=>k21 p5 hu p33)
   let p35:=fun hu=>k164 hu p34
   let p36:=nn (fun hu=>k18 p4 p35 hu)
   let p37:=fun hu=>k402 hu p3
   let p38:=nn (fun hu=>k85 hu p37 p1)
   let p39:=fun hu=>k188 hu p38
   let p40:=fun hu=>k157 hu p3
   let p41:=fun hu=>k254 hu p3
   let p42:=fun hu=>k102 hu p17
   let p43:=nn (fun hu=>k65 hu p27 p42)
   let p44:=fun hu=>k224 hu p43
   let p45:=nn (fun hu=>k45 p44 hu p28)
   let p46:=fun hu=>k172 hu p45
   let p47:=nn (fun hu=>k24 p41 p46 hu)
   let p48:=fun hu=>k320 hu p47
   let p49:=nn (fun hu=>k9 p40 hu p48)
   let p50:=fun hu=>k273 p49 hu
   let p51:=nn (fun hu=>k71 p39 p50 hu)
   k113 p36 p51
  have k405:c 12 = 0 → c 47 = 0 → c 37 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k206 hu a1
   let p1:=fun hu=>k403 hu a0 a2 a3
   let p2:=nn (fun hu=>k28 p0 hu p1)
   let p3:=fun hu=>k340 hu p2
   let p4:=fun hu=>k309 hu a1
   let p5:=nn (fun hu=>k6 p4 a3 hu)
   let p6:=fun hu=>k353 p5 hu
   let p7:=nn (fun hu=>k19 hu p3 p6)
   let p8:=fun hu=>k300 p7 hu
   let p9:=fun hu=>k360 hu
   let p10:=fun hu=>k181 p5 hu
   let p11:=nn (fun hu=>k23 p9 hu p10)
   let p12:=fun hu=>k215 p11 hu
   let p13:=nn (fun hu=>k76 p8 p12 hu)
   let p14:=fun hu=>k251 hu p7
   let p15:=nn (fun hu=>k387 a0 p14 hu a2)
   k232 p13 p15
  have k406:c 29 = 1 → c 5 ≠ 2 → c 31 ≠ 2 → c 44 ≠ 1 → c 35 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k225 a0 hu
   let p1:=nn (fun hu=>k65 a4 p0 hu)
   let p2:=fun hu=>k102 p1 hu
   let p3:=fun hu=>k346 a0 hu
   let p4:=nn (fun hu=>k52 hu p3 a2)
   let p5:=fun hu=>k121 hu p4
   let p6:=fun hu=>k377 hu p2 p5 p0
   let p7:=nn (fun hu=>k80 hu a3 p6)
   let p8:=fun hu=>k227 p4 hu
   let p9:=nn (fun hu=>k60 p8 a5 hu)
   let p10:=fun hu=>k143 hu p9
   k376 p7 a1 p2 p10 p5 p0
  have k407:c 22 ≠ 1 → c 15 ≠ 0 → c 13 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k182 a2 hu
   let p1:=nn (fun hu=>k36 p0 a0 hu)
   let p2:=fun hu=>k256 hu p1
   let p3:=nn (fun hu=>k24 a1 hu p2)
   let p4:=fun hu=>k319 hu p3
   let p5:=nn (fun hu=>k401 p1 hu)
   let p6:=fun hu=>k190 hu p5
   k388 a2 p4 a0 p6
  have k408:c 15 ≠ 0 → c 13 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k407 hu a0 a1)
   let p1:=fun hu=>k331 p0 hu
   let p2:=fun hu=>k158 hu p0
   let p3:=fun hu=>k255 hu p0
   let p4:=nn (fun hu=>k24 a0 p3 hu)
   let p5:=fun hu=>k320 hu p4
   let p6:=nn (fun hu=>k9 hu p2 p5)
   let p7:=fun hu=>k160 p6 hu
   let p8:=fun hu=>k169 p0 hu
   let p9:=nn (fun hu=>k40 p7 p8 hu)
   let p10:=fun hu=>k214 p9 hu
   let p11:=nn (fun hu=>k75 hu p1 p10)
   let p12:=fun hu=>k272 p6 hu
   let p13:=fun hu=>k163 hu a1
   let p14:=fun hu=>k115 hu p0
   let p15:=nn (fun hu=>k18 p13 p14 hu)
   let p16:=fun hu=>k113 p15 hu
   let p17:=nn (fun hu=>k71 p12 hu p16)
   let p18:=fun hu=>k189 p17 hu
   let p19:=fun hu=>k335 p4 hu
   let p20:=nn (fun hu=>k85 hu p18 p19)
   k106 p11 p20
  have k409:c 48 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k404 hu a0 a1 a2
   let p1:=fun hu=>k193 hu a2
   let p2:=nn (fun hu=>k86 hu p0 p1)
   let p3:=fun hu=>k206 hu p2
   let p4:=fun hu=>k360 hu
   let p5:=fun hu=>k309 hu p2
   let p6:=fun hu=>k358 hu
   let p7:=fun hu=>k120 hu a2
   let p8:=nn (fun hu=>k38 p6 hu p7)
   let p9:=fun hu=>k166 hu p8
   let p10:=nn (fun hu=>k6 p5 p9 hu)
   let p11:=fun hu=>k181 p10 hu
   let p12:=nn (fun hu=>k23 p4 hu p11)
   let p13:=fun hu=>k215 p12 hu
   let p14:=fun hu=>k139 hu a1
   let p15:=fun hu=>k405 hu p2 p14 p9
   let p16:=fun hu=>k259 hu a2
   let p17:=fun hu=>k399 hu p15 p16
   let p18:=fun hu=>k271 hu a1
   let p19:=nn (fun hu=>k63 hu p17 p18)
   let p20:=fun hu=>k307 hu a0
   let p21:=nn (fun hu=>k386 p19 hu p20 p16)
   let p22:=nn (fun hu=>k408 hu p21)
   let p23:=fun hu=>k171 p22 hu
   let p24:=fun hu=>k268 hu a2
   let p25:=nn (fun hu=>k45 p23 hu p24)
   let p26:=fun hu=>k275 hu p21
   let p27:=fun hu=>k133 hu a0
   let p28:=nn (fun hu=>k2 p26 p27 hu)
   let p29:=fun hu=>k350 p28 hu
   let p30:=fun hu=>k249 p12 hu
   let p31:=fun hu=>k242 hu p2
   let p32:=fun hu=>k219 hu a0
   let p33:=nn (fun hu=>k406 p25 hu p29 p30 p31 p32)
   let p34:=fun hu=>k305 p33 hu
   let p35:=nn (fun hu=>k76 hu p13 p34)
   let p36:=fun hu=>k300 hu p35
   let p37:=fun hu=>k353 p10 hu
   let p38:=nn (fun hu=>k19 p36 hu p37)
   let p39:=fun hu=>k340 p38 hu
   let p40:=nn (fun hu=>k28 p3 p39 hu)
   let p41:=fun hu=>k230 p35 hu
   let p42:=fun hu=>k156 p33 hu
   let p43:=nn (fun hu=>k80 hu p30 p42)
   let p44:=fun hu=>k225 p25 hu
   let p45:=nn (fun hu=>k65 p31 p44 hu)
   let p46:=fun hu=>k102 p45 hu
   let p47:=fun hu=>k346 p25 hu
   let p48:=nn (fun hu=>k52 hu p47 p29)
   let p49:=fun hu=>k227 p48 hu
   let p50:=nn (fun hu=>k60 p49 p32 hu)
   let p51:=fun hu=>k143 hu p50
   let p52:=fun hu=>k121 hu p48
   let p53:=fun hu=>k355 hu a0
   let p54:=nn (fun hu=>k380 p43 p46 hu p51 p52 p44 p53)
   let p55:=fun hu=>k240 p54 hu
   let p56:=nn (fun hu=>k81 p41 p55 hu)
   let p57:=fun hu=>k105 hu p56
   k366 p40 p36 p57
  have k410:c 3 ≠ 2 → c 44 = 0 → c 30 ≠ 0 → c 38 ≠ 2 → c 23 ≠ 1 → c 5 ≠ 0 → c 41 ≠ 2 → c 35 ≠ 1 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k376 a1 hu a6 a0 a2 a7)
   let p1:=fun hu=>k314 p0 hu
   let p2:=nn (fun hu=>k37 hu a4 p1)
   let p3:=fun hu=>k315 p2 hu
   let p4:=nn (fun hu=>k68 p3 hu a3)
   let p5:=fun hu=>k234 hu p4
   let p6:=fun hu=>k151 hu p2
   let p7:=nn (fun hu=>k380 a1 a6 a4 a0 a2 a7 hu)
   let p8:=fun hu=>k328 hu p7
   let p9:=nn (fun hu=>k13 p6 p8 hu)
   let p10:=fun hu=>k265 p9 hu
   k30 a8 p5 p10
  have k411:c 23 = 0 → c 6 ≠ 1 → c 38 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k315 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a2)
   let p2:=fun hu=>k234 hu p1
   let p3:=fun hu=>k151 hu a0
   let p4:=nn (fun hu=>k13 p3 a1 hu)
   let p5:=fun hu=>k265 p4 hu
   k30 a3 p2 p5
  have k412:c 30 ≠ 0 → c 38 ≠ 2 → c 23 ≠ 1 → c 5 ≠ 0 → c 44 ≠ 1 → c 30 ≠ 2 → c 41 ≠ 2 → c 35 ≠ 1 → c 48 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k354 hu a8
   let p1:=fun hu=>k377 hu a6 a0 a7
   let p2:=nn (fun hu=>k80 hu a4 p1)
   let p3:=fun hu=>k203 hu a8
   let p4:=nn (fun hu=>k410 hu p2 a0 a1 a2 a3 a6 a7 p3)
   let p5:=fun hu=>k282 p4 hu
   let p6:=nn (fun hu=>k43 p0 hu p5)
   let p7:=fun hu=>k328 hu p6
   let p8:=fun hu=>k411 hu p7 a1 p3
   let p9:=nn (fun hu=>k37 p8 a2 hu)
   let p10:=fun hu=>k153 hu p9
   let p11:=nn (fun hu=>k13 hu p7 p10)
   let p12:=fun hu=>k296 p11 hu
   let p13:=fun hu=>k314 hu p9
   let p14:=nn (fun hu=>k10 a3 hu p13)
   let p15:=fun hu=>k294 p14 hu
   let p16:=fun hu=>k96 hu p2
   let p17:=nn (fun hu=>k49 a0 hu a5)
   let p18:=fun hu=>k145 hu p17
   let p19:=nn (fun hu=>k17 p16 p18 hu)
   let p20:=fun hu=>k95 p19 hu
   k72 p12 p15 p20
  have k413:c 47 = 0 → c 43 ≠ 2 → c 29 = 1 → c 48 = 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k354 hu a3
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k206 hu a0
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k309 hu a0
   let p5:=nn (fun hu=>k6 p4 a4 hu)
   let p6:=fun hu=>k181 p5 hu
   let p7:=nn (fun hu=>k23 p3 hu p6)
   let p8:=fun hu=>k215 p7 hu
   let p9:=nn (fun hu=>k76 hu p8 a1)
   let p10:=fun hu=>k300 hu p9
   let p11:=fun hu=>k353 p5 hu
   let p12:=nn (fun hu=>k19 p10 hu p11)
   let p13:=fun hu=>k340 p12 hu
   let p14:=nn (fun hu=>k28 p2 p13 hu)
   let p15:=nn (fun hu=>k366 p14 p10 hu)
   let p16:=fun hu=>k136 p15 hu
   let p17:=nn (fun hu=>k15 hu p1 p16)
   let p18:=fun hu=>k117 p17 hu
   let p19:=fun hu=>k230 p9 hu
   let p20:=fun hu=>k398 hu p14 a4
   let p21:=nn (fun hu=>k81 p19 hu p20)
   let p22:=fun hu=>k337 hu p21
   let p23:=nn (fun hu=>k41 p18 p22 hu)
   let p24:=fun hu=>k292 p23 hu
   let p25:=fun hu=>k240 hu p21
   let p26:=fun hu=>k303 hu p9
   let p27:=fun hu=>k249 p7 hu
   let p28:=fun hu=>k242 hu a0
   let p29:=fun hu=>k225 a2 hu
   let p30:=nn (fun hu=>k65 p28 p29 hu)
   let p31:=fun hu=>k323 hu p30
   let p32:=fun hu=>k102 p30 hu
   let p33:=nn (fun hu=>k412 hu p24 p25 p26 p27 p31 p32 p29 a3)
   let p34:=fun hu=>k260 hu p33
   let p35:=fun hu=>k218 hu a3
   let p36:=fun hu=>k121 p33 hu
   let p37:=fun hu=>k346 a2 hu
   let p38:=nn (fun hu=>k52 p36 p37 hu)
   let p39:=fun hu=>k229 p38 hu
   let p40:=nn (fun hu=>k60 p35 hu p39)
   let p41:=fun hu=>k142 hu p40
   let p42:=nn (fun hu=>k7 p34 p41 hu)
   let p43:=fun hu=>k282 p42 hu
   let p44:=nn (fun hu=>k43 p0 hu p43)
   let p45:=fun hu=>k328 hu p44
   let p46:=fun hu=>k203 hu a3
   let p47:=fun hu=>k411 hu p45 p24 p46
   let p48:=nn (fun hu=>k37 p47 p25 hu)
   let p49:=fun hu=>k153 hu p48
   let p50:=nn (fun hu=>k13 hu p45 p49)
   let p51:=fun hu=>k296 p50 hu
   let p52:=fun hu=>k314 hu p48
   let p53:=nn (fun hu=>k10 p26 hu p52)
   let p54:=fun hu=>k294 p53 hu
   let p55:=fun hu=>k176 p42 hu
   k72 p51 p54 p55
  have k414:c 43 ≠ 0 → c 11 ≠ 2 → c 43 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k360 hu
   let p1:=nn (fun hu=>k76 a0 hu a2)
   let p2:=fun hu=>k215 hu p1
   let p3:=fun hu=>k378 hu a1 a0 a3
   k23 p0 p2 p3
  have k415:c 41 ≠ 2 → c 40 ≠ 0 → c 5 ≠ 2 → c 3 ≠ 1 → c 16 ≠ 1 → c 43 ≠ 2 → c 35 ≠ 1 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k384 hu a0
   let p1:=nn (fun hu=>k28 p0 a4 hu)
   let p2:=fun hu=>k341 hu p1
   let p3:=nn (fun hu=>k414 hu p2 a5 a7)
   let p4:=fun hu=>k303 hu p3
   let p5:=nn (fun hu=>k10 p4 hu a2)
   let p6:=fun hu=>k294 p5 hu
   let p7:=nn (fun hu=>k72 a1 p6 hu)
   let p8:=fun hu=>k176 hu p7
   let p9:=nn (fun hu=>k7 hu a3 p8)
   let p10:=fun hu=>k260 p9 hu
   let p11:=fun hu=>k376 hu a2 a0 p8 p10 a6
   let p12:=fun hu=>k155 p5 hu
   let p13:=fun hu=>k377 hu a0 p10 a6
   k80 p11 p12 p13
  have k416:c 27 = 2 → c 28 = 1 → c 23 ≠ 1 → c 16 ≠ 1 → c 43 ≠ 2 → c 35 ≠ 1 → c 17 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k118 hu a0
   let p3:=nn (fun hu=>k15 hu p1 p2)
   let p4:=fun hu=>k135 hu p3
   let p5:=fun hu=>k328 hu a1
   let p6:=fun hu=>k292 a0 hu
   let p7:=fun hu=>k411 hu p5 p6 a6
   let p8:=nn (fun hu=>k37 p7 a2 hu)
   let p9:=fun hu=>k153 hu p8
   let p10:=nn (fun hu=>k13 hu p5 p9)
   let p11:=fun hu=>k296 p10 hu
   let p12:=fun hu=>k314 hu p8
   let p13:=fun hu=>k281 hu a1
   let p14:=nn (fun hu=>k415 hu p11 p12 p13 a3 a4 a5 a7)
   let p15:=fun hu=>k223 hu p14
   let p16:=nn (fun hu=>k28 hu a3 p15)
   let p17:=fun hu=>k147 p16 hu
   let p18:=fun hu=>k357 hu
   let p19:=nn (fun hu=>k39 p17 p18 hu)
   let p20:=fun hu=>k128 hu p19
   let p21:=nn (fun hu=>k4 p4 hu p20)
   let p22:=fun hu=>k104 p21 hu
   let p23:=fun hu=>k338 a0 hu
   let p24:=nn (fun hu=>k81 hu p22 p23)
   let p25:=fun hu=>k230 hu p24
   let p26:=nn (fun hu=>k76 p25 hu a4)
   let p27:=fun hu=>k215 hu p26
   let p28:=nn (fun hu=>k23 p0 p27 hu)
   let p29:=fun hu=>k304 hu p26
   let p30:=fun hu=>k289 hu p14
   let p31:=fun hu=>k393 hu p11 p29 p30
   let p32:=fun hu=>k359 hu
   let p33:=fun hu=>k186 hu p14
   let p34:=nn (fun hu=>k34 p32 hu p33)
   let p35:=fun hu=>k278 p34 hu
   let p36:=nn (fun hu=>k80 p31 p35 hu)
   k250 p28 p36
  have k417:c 43 ≠ 0 → c 3 ≠ 1 → c 16 ≠ 1 → c 43 ≠ 2 → c 35 ≠ 1 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k359 hu
   let p1:=nn (fun hu=>k414 a0 hu a3 a5)
   let p2:=fun hu=>k341 p1 hu
   let p3:=nn (fun hu=>k28 hu a2 p2)
   let p4:=nn (fun hu=>k384 p3 hu)
   let p5:=fun hu=>k186 hu p4
   let p6:=nn (fun hu=>k34 p0 hu p5)
   let p7:=fun hu=>k278 p6 hu
   let p8:=fun hu=>k360 hu
   let p9:=nn (fun hu=>k76 a0 hu a3)
   let p10:=fun hu=>k215 hu p9
   let p11:=nn (fun hu=>k23 p8 p10 hu)
   let p12:=fun hu=>k250 p11 hu
   let p13:=nn (fun hu=>k80 hu p7 p12)
   let p14:=fun hu=>k304 hu p9
   let p15:=fun hu=>k289 hu p4
   let p16:=nn (fun hu=>k393 p13 hu p14 p15)
   let p17:=fun hu=>k174 hu p16
   let p18:=nn (fun hu=>k7 p17 a1 hu)
   let p19:=fun hu=>k102 hu p4
   let p20:=nn (fun hu=>k65 hu a4 p19)
   let p21:=fun hu=>k321 hu p20
   let p22:=fun hu=>k96 hu p13
   let p23:=nn (fun hu=>k17 p22 hu p15)
   let p24:=fun hu=>k145 p23 hu
   let p25:=nn (fun hu=>k49 p21 p24 hu)
   k262 p18 p25
  have k418:c 40 = 0 → c 30 ≠ 0 → c 9 ≠ 2 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k93 hu a0
   let p1:=nn (fun hu=>k17 p0 hu a2)
   let p2:=fun hu=>k145 p1 hu
   let p3:=fun hu=>k174 hu a0
   let p4:=nn (fun hu=>k7 p3 a3 hu)
   let p5:=fun hu=>k262 p4 hu
   k49 a1 p2 p5
  have k419:c 28 = 1 → c 23 ≠ 1 → c 16 ≠ 1 → c 43 ≠ 2 → c 12 ≠ 0 → c 35 ≠ 1 → c 17 ≠ 0 → c 37 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k281 hu a0
   let p1:=nn (fun hu=>k417 hu p0 a2 a3 a5 a8)
   let p2:=fun hu=>k303 hu p1
   let p3:=fun hu=>k300 hu p1
   let p4:=fun hu=>k230 p1 hu
   let p5:=fun hu=>k416 hu a0 a1 a2 a3 a5 a6 a8
   let p6:=fun hu=>k363 hu a4 p5
   let p7:=nn (fun hu=>k67 hu p6 a7)
   let p8:=fun hu=>k194 hu p7
   let p9:=nn (fun hu=>k41 p8 hu p5)
   let p10:=fun hu=>k337 p9 hu
   let p11:=nn (fun hu=>k81 p4 p10 hu)
   let p12:=fun hu=>k105 hu p11
   let p13:=fun hu=>k366 hu p3 p12
   let p14:=nn (fun hu=>k28 hu a2 p13)
   let p15:=nn (fun hu=>k384 p14 hu)
   let p16:=fun hu=>k102 hu p15
   let p17:=nn (fun hu=>k65 hu a5 p16)
   let p18:=fun hu=>k321 hu p17
   let p19:=fun hu=>k289 hu p15
   let p20:=fun hu=>k418 hu p18 p19 p0
   let p21:=fun hu=>k241 hu p11
   let p22:=nn (fun hu=>k37 hu a1 p21)
   let p23:=fun hu=>k151 hu p22
   let p24:=fun hu=>k328 hu a0
   let p25:=nn (fun hu=>k13 p23 p24 hu)
   let p26:=fun hu=>k298 p25 hu
   let p27:=nn (fun hu=>k72 p20 hu p26)
   let p28:=fun hu=>k294 hu p27
   let p29:=nn (fun hu=>k10 p2 p28 hu)
   let p30:=fun hu=>k393 hu p20 p28 p19
   let p31:=fun hu=>k359 hu
   let p32:=fun hu=>k186 hu p15
   let p33:=nn (fun hu=>k34 p31 hu p32)
   let p34:=fun hu=>k278 p33 hu
   let p35:=nn (fun hu=>k80 p30 p34 hu)
   k156 p29 p35
  have k420:c 5 ≠ 1 → c 5 ≠ 0 → c 40 ≠ 0 → c 41 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k186 hu a3
   let p2:=nn (fun hu=>k34 p0 hu p1)
   let p3:=fun hu=>k289 hu a3
   let p4:=fun hu=>k393 hu a2 a0 p3
   let p5:=nn (fun hu=>k10 a1 a0 hu)
   let p6:=fun hu=>k156 p5 hu
   let p7:=nn (fun hu=>k80 p4 hu p6)
   k278 p2 p7
  have k421:c 27 ≠ 2 → c 32 ≠ 1 → c 38 ≠ 0 → c 12 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k364 hu a2 a0 a1
   let p1:=fun hu=>k363 hu a3 a0
   k67 p0 p1 a4
  have k422:c 27 = 2 → c 45 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k118 hu a0
   let p2:=nn (fun hu=>k15 hu p0 p1)
   let p3:=fun hu=>k135 hu p2
   let p4:=fun hu=>k338 a0 hu
   let p5:=nn (fun hu=>k81 a1 hu p4)
   let p6:=fun hu=>k104 hu p5
   k4 p3 p6 a2
  have k423:c 45 ≠ 0 → c 1 ≠ 2 → c 6 ≠ 2 → c 23 ≠ 1 → c 12 ≠ 0 → c 17 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k422 hu a0 a1
   let p1:=fun hu=>k363 hu a4 p0
   let p2:=nn (fun hu=>k67 hu p1 a6)
   let p3:=fun hu=>k194 hu p2
   let p4:=nn (fun hu=>k41 p3 hu p0)
   let p5:=fun hu=>k337 p4 hu
   let p6:=nn (fun hu=>k81 a0 p5 hu)
   let p7:=fun hu=>k241 hu p6
   let p8:=nn (fun hu=>k37 hu a3 p7)
   let p9:=fun hu=>k151 hu p8
   let p10:=nn (fun hu=>k13 p9 hu a2)
   let p11:=fun hu=>k264 p10 hu
   let p12:=fun hu=>k315 p8 hu
   let p13:=fun hu=>k291 p4 hu
   let p14:=nn (fun hu=>k68 p12 p13 hu)
   let p15:=fun hu=>k235 hu p14
   k30 a5 p11 p15
  have k424:c 41 = 2 → c 6 ≠ 2 → c 23 ≠ 1 → c 16 ≠ 1 → c 43 ≠ 2 → c 12 ≠ 0 → c 17 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k223 hu a0
   let p1:=nn (fun hu=>k28 hu a3 p0)
   let p2:=fun hu=>k147 p1 hu
   let p3:=fun hu=>k357 hu
   let p4:=nn (fun hu=>k39 p2 p3 hu)
   let p5:=fun hu=>k128 hu p4
   let p6:=nn (fun hu=>k423 hu p5 a1 a2 a5 a6 a7)
   let p7:=fun hu=>k230 hu p6
   let p8:=nn (fun hu=>k76 p7 hu a4)
   let p9:=fun hu=>k304 hu p8
   let p10:=fun hu=>k239 hu p6
   let p11:=nn (fun hu=>k37 p10 a2 hu)
   let p12:=fun hu=>k314 hu p11
   let p13:=nn (fun hu=>k10 hu p9 p12)
   let p14:=fun hu=>k154 p13 hu
   let p15:=fun hu=>k359 hu
   let p16:=fun hu=>k186 hu a0
   let p17:=nn (fun hu=>k34 p15 hu p16)
   let p18:=fun hu=>k278 p17 hu
   let p19:=fun hu=>k360 hu
   let p20:=fun hu=>k215 hu p8
   let p21:=nn (fun hu=>k23 p19 p20 hu)
   let p22:=fun hu=>k250 p21 hu
   k80 p14 p18 p22
  have k425:c 23 ≠ 1 → c 16 ≠ 1 → c 43 ≠ 2 → c 12 ≠ 0 → c 29 = 1 → c 28 ≠ 0 → c 33 ≠ 0 → c 17 ≠ 0 → c 37 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k225 a4 hu
   let p1:=fun hu=>k419 hu a0 a1 a2 a3 p0 a7 a8 a9
   let p2:=nn (fun hu=>k43 a5 p1 hu)
   let p3:=fun hu=>k329 hu p2
   let p4:=fun hu=>k424 hu p3 a0 a1 a2 a3 a7 a8
   let p5:=fun hu=>k384 hu p4
   let p6:=nn (fun hu=>k28 p5 a1 hu)
   let p7:=fun hu=>k341 hu p6
   let p8:=nn (fun hu=>k414 hu p7 a2 a9)
   let p9:=fun hu=>k303 hu p8
   let p10:=fun hu=>k282 hu p2
   let p11:=nn (fun hu=>k382 p4 a0 p9 p10 hu p0 p1)
   let p12:=fun hu=>k260 hu p11
   let p13:=nn (fun hu=>k7 p12 hu p10)
   let p14:=fun hu=>k142 p13 hu
   let p15:=fun hu=>k121 p11 hu
   let p16:=fun hu=>k346 a4 hu
   let p17:=nn (fun hu=>k52 p15 p16 hu)
   let p18:=fun hu=>k229 p17 hu
   k60 a6 p14 p18
  have k426:c 43 = 0 → c 5 ≠ 1 → c 45 ≠ 1 → c 6 ≠ 1 → c 16 ≠ 1 → c 35 ≠ 1 → c 28 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k303 hu a0
   let p1:=fun hu=>k300 hu a0
   let p2:=fun hu=>k230 a0 hu
   let p3:=nn (fun hu=>k81 p2 a2 hu)
   let p4:=fun hu=>k105 hu p3
   let p5:=fun hu=>k366 hu p1 p4
   let p6:=nn (fun hu=>k28 hu a4 p5)
   let p7:=nn (fun hu=>k384 p6 hu)
   let p8:=nn (fun hu=>k420 a1 p0 hu p7)
   let p9:=fun hu=>k102 hu p7
   let p10:=nn (fun hu=>k65 hu a5 p9)
   let p11:=fun hu=>k321 hu p10
   let p12:=fun hu=>k289 hu p7
   let p13:=nn (fun hu=>k418 p8 p11 p12 hu)
   let p14:=fun hu=>k296 hu p8
   let p15:=nn (fun hu=>k13 p14 a3 hu)
   let p16:=fun hu=>k329 p15 hu
   let p17:=nn (fun hu=>k43 a6 hu p16)
   k281 p13 p17
  have k427:c 43 ≠ 2 → c 12 ≠ 0 → c 29 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k409 hu a3 a4
   let p2:=fun hu=>k247 hu a3
   let p3:=nn (fun hu=>k88 hu p1 p2)
   let p4:=fun hu=>k358 hu
   let p5:=fun hu=>k120 hu a4
   let p6:=nn (fun hu=>k38 p4 hu p5)
   let p7:=fun hu=>k166 hu p6
   let p8:=fun hu=>k413 hu a0 a2 p3 p7
   let p9:=fun hu=>k193 hu a4
   let p10:=nn (fun hu=>k86 p8 hu p9)
   let p11:=fun hu=>k207 hu p10
   let p12:=fun hu=>k354 hu p3
   let p13:=fun hu=>k218 hu p3
   let p14:=fun hu=>k203 hu p3
   let p15:=fun hu=>k139 hu a3
   let p16:=nn (fun hu=>k425 hu p11 a0 a1 a2 p12 p13 p14 p15 p7)
   let p17:=fun hu=>k313 hu p16
   let p18:=fun hu=>k240 p16 hu
   let p19:=fun hu=>k152 hu p16
   let p20:=fun hu=>k225 a2 hu
   let p21:=fun hu=>k426 hu p17 p18 p19 p11 p20 p12 p7
   let p22:=nn (fun hu=>k414 p21 hu a0 p7)
   let p23:=fun hu=>k341 p22 hu
   let p24:=nn (fun hu=>k28 hu p11 p23)
   let p25:=nn (fun hu=>k384 p24 hu)
   let p26:=fun hu=>k186 hu p25
   let p27:=nn (fun hu=>k34 p0 hu p26)
   let p28:=nn (fun hu=>k417 p21 hu p11 a0 p20 p7)
   let p29:=fun hu=>k281 p28 hu
   let p30:=nn (fun hu=>k43 p12 p29 hu)
   let p31:=fun hu=>k329 hu p30
   let p32:=nn (fun hu=>k13 hu p19 p31)
   let p33:=fun hu=>k296 p32 hu
   let p34:=fun hu=>k289 hu p25
   let p35:=fun hu=>k393 hu p33 p17 p34
   let p36:=fun hu=>k360 hu
   let p37:=nn (fun hu=>k76 p21 hu a0)
   let p38:=fun hu=>k215 hu p37
   let p39:=nn (fun hu=>k23 p36 p38 hu)
   let p40:=fun hu=>k250 p39 hu
   let p41:=nn (fun hu=>k80 p35 hu p40)
   k278 p27 p41
  have k428:c 16 = 0 → c 1 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k339 hu a0
   let p1:=nn (fun hu=>k19 p0 hu a2)
   let p2:=fun hu=>k252 hu p1
   let p3:=fun hu=>k147 a0 hu
   let p4:=fun hu=>k357 hu
   let p5:=nn (fun hu=>k39 p3 p4 hu)
   let p6:=fun hu=>k128 hu p5
   k4 a1 p2 p6
  have k429:c 30 = 0 → c 3 ≠ 2 → c 31 ≠ 1 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k260 hu a0
   let p1:=nn (fun hu=>k7 p0 hu a1)
   let p2:=fun hu=>k142 p1 hu
   let p3:=fun hu=>k121 a0 hu
   let p4:=nn (fun hu=>k52 p3 a2 hu)
   let p5:=fun hu=>k229 p4 hu
   k60 a3 p2 p5
  have k430:c 41 = 2 → c 16 ≠ 0 → c 35 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k102 hu a0
   let p1:=nn (fun hu=>k65 hu a2 p0)
   let p2:=fun hu=>k242 p1 hu
   let p3:=fun hu=>k223 hu a0
   let p4:=nn (fun hu=>k28 a1 hu p3)
   let p5:=fun hu=>k207 p4 hu
   k86 p2 p5 a3
  have k431:c 23 = 1 → c 43 = 2 → c 29 = 1 → c 33 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k313 hu a0
   let p1:=fun hu=>k305 hu a1
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k154 p2 hu
   let p4:=fun hu=>k360 hu
   let p5:=fun hu=>k216 hu a1
   let p6:=nn (fun hu=>k23 p4 hu p5)
   let p7:=fun hu=>k249 p6 hu
   let p8:=nn (fun hu=>k80 p3 p7 hu)
   let p9:=fun hu=>k240 a0 hu
   let p10:=fun hu=>k232 a1 hu
   let p11:=nn (fun hu=>k81 hu p9 p10)
   let p12:=fun hu=>k103 hu p11
   let p13:=fun hu=>k302 hu a1
   let p14:=fun hu=>k428 hu p12 p13
   let p15:=fun hu=>k225 a2 hu
   let p16:=fun hu=>k430 hu p14 p15 a4
   let p17:=nn (fun hu=>k377 p8 p16 hu p15)
   let p18:=fun hu=>k144 hu p17
   let p19:=fun hu=>k98 hu p8
   let p20:=nn (fun hu=>k17 p18 hu p19)
   let p21:=fun hu=>k293 p2 hu
   let p22:=fun hu=>k346 a2 hu
   let p23:=nn (fun hu=>k429 p17 hu p22 a3)
   let p24:=fun hu=>k176 p23 hu
   let p25:=nn (fun hu=>k72 p21 hu p24)
   k94 p20 p25
  have k432:c 44 = 2 → c 41 ≠ 2 → c 23 ≠ 1 → c 45 ≠ 2 → c 12 ≠ 0 → c 29 = 1 → c 28 ≠ 0 → c 33 ≠ 0 → c 17 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k225 a5 hu
   let p1:=nn (fun hu=>k377 a0 a1 hu p0)
   let p2:=fun hu=>k144 hu p1
   let p3:=fun hu=>k98 hu a0
   let p4:=nn (fun hu=>k17 p2 hu p3)
   let p5:=fun hu=>k94 p4 hu
   let p6:=fun hu=>k346 a5 hu
   let p7:=nn (fun hu=>k429 p1 hu p6 a7)
   let p8:=fun hu=>k176 p7 hu
   let p9:=nn (fun hu=>k72 hu p5 p8)
   let p10:=fun hu=>k296 hu p9
   let p11:=fun hu=>k282 p7 hu
   let p12:=nn (fun hu=>k43 a6 hu p11)
   let p13:=fun hu=>k328 hu p12
   let p14:=nn (fun hu=>k13 p10 p13 hu)
   let p15:=fun hu=>k153 p14 hu
   let p16:=nn (fun hu=>k37 hu a2 p15)
   let p17:=fun hu=>k239 p16 hu
   let p18:=nn (fun hu=>k81 p17 hu a3)
   let p19:=fun hu=>k337 hu p18
   let p20:=nn (fun hu=>k411 p16 p13 hu a8)
   let p21:=fun hu=>k292 hu p20
   let p22:=nn (fun hu=>k41 hu p19 p21)
   let p23:=fun hu=>k363 hu a4 p21
   let p24:=nn (fun hu=>k67 hu p23 a9)
   k194 p22 p24
  have k433:c 3 = 2 → c 40 ≠ 1 → c 23 ≠ 1 → c 45 ≠ 2 → c 12 ≠ 0 → c 28 ≠ 0 → c 17 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k176 a0 hu
   let p1:=nn (fun hu=>k72 hu a1 p0)
   let p2:=fun hu=>k296 hu p1
   let p3:=fun hu=>k282 a0 hu
   let p4:=nn (fun hu=>k43 a5 hu p3)
   let p5:=fun hu=>k328 hu p4
   let p6:=nn (fun hu=>k13 p2 p5 hu)
   let p7:=fun hu=>k153 p6 hu
   let p8:=nn (fun hu=>k37 hu a2 p7)
   let p9:=fun hu=>k239 p8 hu
   let p10:=nn (fun hu=>k81 p9 hu a3)
   let p11:=fun hu=>k337 hu p10
   let p12:=nn (fun hu=>k411 p8 p5 hu a6)
   let p13:=fun hu=>k292 hu p12
   let p14:=nn (fun hu=>k41 hu p11 p13)
   let p15:=fun hu=>k363 hu a4 p13
   let p16:=nn (fun hu=>k67 hu p15 a7)
   k194 p14 p16
  have k434:c 41 ≠ 2 → c 23 ≠ 1 → c 44 ≠ 1 → c 5 ≠ 2 → c 45 ≠ 2 → c 12 ≠ 0 → c 29 = 1 → c 28 ≠ 0 → c 33 ≠ 0 → c 17 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k432 hu a0 a1 a4 a5 a6 a7 a8 a9 a10
   let p1:=nn (fun hu=>k80 hu a2 p0)
   let p2:=fun hu=>k154 hu p1
   let p3:=nn (fun hu=>k10 p2 hu a3)
   let p4:=fun hu=>k294 p3 hu
   let p5:=fun hu=>k433 hu p4 a1 a4 a5 a7 a9 a10
   let p6:=fun hu=>k225 a6 hu
   let p7:=nn (fun hu=>k376 p1 a3 a0 p5 hu p6)
   let p8:=fun hu=>k346 a6 hu
   k429 p7 p5 p8 a8
  have k435:c 12 ≠ 0 → c 29 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k427 hu a0 a1 a2 a3)
   let p1:=fun hu=>k409 hu a2 a3
   let p2:=fun hu=>k247 hu a2
   let p3:=nn (fun hu=>k88 hu p1 p2)
   let p4:=fun hu=>k218 hu p3
   let p5:=fun hu=>k193 hu a3
   let p6:=fun hu=>k431 hu p0 a1 p4 p5
   let p7:=fun hu=>k360 hu
   let p8:=fun hu=>k216 hu p0
   let p9:=nn (fun hu=>k23 p7 hu p8)
   let p10:=fun hu=>k249 p9 hu
   let p11:=fun hu=>k305 hu p0
   let p12:=fun hu=>k232 p0 hu
   let p13:=fun hu=>k354 hu p3
   let p14:=fun hu=>k203 hu p3
   let p15:=fun hu=>k139 hu a2
   let p16:=nn (fun hu=>k434 hu p6 p10 p11 p12 a0 a1 p13 p4 p14 p15)
   let p17:=fun hu=>k225 a1 hu
   let p18:=nn (fun hu=>k430 p16 hu p17 p5)
   let p19:=fun hu=>k302 hu p0
   let p20:=nn (fun hu=>k428 p18 hu p19)
   let p21:=fun hu=>k103 p20 hu
   let p22:=nn (fun hu=>k81 p21 hu p12)
   let p23:=fun hu=>k337 hu p22
   let p24:=fun hu=>k5 p20 hu
   let p25:=fun hu=>k422 hu p21 p24
   let p26:=nn (fun hu=>k41 hu p23 p25)
   let p27:=fun hu=>k363 hu a0 p25
   let p28:=nn (fun hu=>k67 hu p27 p15)
   k194 p26 p28
  have k436:c 15 = 0 → c 22 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=nn (fun hu=>k36 p0 a1 hu)
   let p2:=nn (fun hu=>k365 a0 a1 a2 hu)
   let p3:=fun hu=>k190 p2 hu
   k401 p1 p3
  have k437:c 29 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k435 hu a0 a1 a2)
   let p1:=fun hu=>k129 p0 hu
   let p2:=fun hu=>k271 hu a1
   let p3:=nn (fun hu=>k63 p1 hu p2)
   let p4:=fun hu=>k201 hu p3
   let p5:=fun hu=>k259 hu a2
   let p6:=nn (fun hu=>k16 hu p4 p5)
   let p7:=fun hu=>k124 p6 hu
   let p8:=fun hu=>k409 hu a1 a2
   let p9:=fun hu=>k247 hu a1
   let p10:=nn (fun hu=>k88 hu p8 p9)
   let p11:=fun hu=>k306 hu p10
   let p12:=fun hu=>k343 hu p3
   let p13:=nn (fun hu=>k32 p11 p12 hu)
   let p14:=fun hu=>k326 hu p13
   let p15:=nn (fun hu=>k21 p7 hu p14)
   let p16:=fun hu=>k183 p15 hu
   let p17:=fun hu=>k436 hu p16 p7
   let p18:=fun hu=>k172 hu a0
   let p19:=nn (fun hu=>k24 p17 p18 hu)
   let p20:=fun hu=>k256 p19 hu
   let p21:=nn (fun hu=>k36 hu p16 p20)
   let p22:=fun hu=>k402 hu p21
   let p23:=fun hu=>k335 p19 hu
   let p24:=nn (fun hu=>k85 hu p22 p23)
   let p25:=fun hu=>k188 hu p24
   let p26:=fun hu=>k157 hu p21
   let p27:=fun hu=>k320 hu p19
   let p28:=nn (fun hu=>k9 p26 hu p27)
   let p29:=fun hu=>k273 p28 hu
   let p30:=fun hu=>k114 hu p21
   let p31:=fun hu=>k164 hu p15
   let p32:=nn (fun hu=>k18 p30 p31 hu)
   let p33:=fun hu=>k113 p32 hu
   k71 p25 p29 p33
  have k438:c 12 = 0 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k139 hu a1
   let p1:=fun hu=>k358 hu
   let p2:=fun hu=>k120 hu a2
   let p3:=nn (fun hu=>k38 p1 hu p2)
   let p4:=fun hu=>k166 hu p3
   let p5:=fun hu=>k405 a0 hu p0 p4
   let p6:=fun hu=>k193 hu a2
   let p7:=nn (fun hu=>k86 p5 hu p6)
   let p8:=fun hu=>k207 hu p7
   let p9:=fun hu=>k403 hu a0 p0 p4
   let p10:=nn (fun hu=>k28 hu p8 p9)
   let p11:=fun hu=>k437 hu a1 a2
   let p12:=fun hu=>k268 hu a2
   let p13:=nn (fun hu=>k45 hu p11 p12)
   let p14:=fun hu=>k224 p13 hu
   let p15:=fun hu=>k243 hu p7
   let p16:=nn (fun hu=>k65 p14 p15 hu)
   let p17:=fun hu=>k102 p16 hu
   k384 p10 p17
  have k439:c 41 = 2 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k437 hu a1 a2
   let p1:=fun hu=>k268 hu a2
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k224 p2 hu
   let p4:=fun hu=>k102 hu a0
   let p5:=nn (fun hu=>k65 p3 hu p4)
   let p6:=fun hu=>k322 hu p5
   let p7:=fun hu=>k345 p2 hu
   let p8:=fun hu=>k409 hu a1 a2
   let p9:=fun hu=>k247 hu a1
   let p10:=nn (fun hu=>k88 hu p8 p9)
   let p11:=fun hu=>k132 hu p10
   let p12:=fun hu=>k171 hu p2
   let p13:=fun hu=>k408 p12 hu
   let p14:=fun hu=>k438 hu a1 a2
   let p15:=fun hu=>k259 hu a2
   let p16:=fun hu=>k399 hu p14 p15
   let p17:=fun hu=>k271 hu a1
   let p18:=nn (fun hu=>k63 hu p16 p17)
   let p19:=fun hu=>k200 hu p18
   let p20:=nn (fun hu=>k16 p19 hu p15)
   let p21:=fun hu=>k125 p20 hu
   let p22:=nn (fun hu=>k21 p13 p21 hu)
   let p23:=fun hu=>k277 hu p22
   let p24:=nn (fun hu=>k2 p11 hu p23)
   let p25:=fun hu=>k349 p24 hu
   let p26:=nn (fun hu=>k52 p7 p25 hu)
   let p27:=fun hu=>k123 hu p26
   let p28:=nn (fun hu=>k49 hu p6 p27)
   let p29:=fun hu=>k144 hu p28
   let p30:=fun hu=>k289 hu a0
   let p31:=nn (fun hu=>k17 p29 hu p30)
   let p32:=fun hu=>k94 p31 hu
   let p33:=fun hu=>k218 hu p10
   let p34:=nn (fun hu=>k429 p28 hu p25 p33)
   let p35:=fun hu=>k176 p34 hu
   let p36:=nn (fun hu=>k72 hu p32 p35)
   let p37:=fun hu=>k293 hu p36
   let p38:=fun hu=>k243 p5 hu
   let p39:=fun hu=>k193 hu a2
   let p40:=nn (fun hu=>k86 hu p38 p39)
   let p41:=fun hu=>k206 hu p40
   let p42:=fun hu=>k223 hu a0
   let p43:=nn (fun hu=>k28 p41 hu p42)
   let p44:=fun hu=>k340 hu p43
   let p45:=fun hu=>k309 hu p40
   let p46:=fun hu=>k358 hu
   let p47:=fun hu=>k120 hu a2
   let p48:=nn (fun hu=>k38 p46 hu p47)
   let p49:=fun hu=>k166 hu p48
   let p50:=nn (fun hu=>k6 p45 p49 hu)
   let p51:=fun hu=>k353 p50 hu
   let p52:=nn (fun hu=>k19 hu p44 p51)
   let p53:=fun hu=>k300 p52 hu
   let p54:=nn (fun hu=>k414 p53 p51 hu p49)
   let p55:=fun hu=>k232 p54 hu
   let p56:=fun hu=>k354 hu p10
   let p57:=fun hu=>k203 hu p10
   let p58:=fun hu=>k139 hu a1
   let p59:=nn (fun hu=>k433 p34 p32 hu p55 p14 p56 p57 p58)
   let p60:=fun hu=>k313 hu p59
   let p61:=fun hu=>k305 hu p54
   k10 p37 p60 p61
  have k440:c 5 = 0 → c 44 ≠ 1 → c 40 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a2)
   let p2:=fun hu=>k94 hu p1
   let p3:=fun hu=>k154 a0 hu
   let p4:=nn (fun hu=>k80 p3 a1 hu)
   let p5:=fun hu=>k98 hu p4
   k17 a3 p2 p5
  have k441:c 43 = 2 → c 5 ≠ 0 → c 3 = 2 → c 12 ≠ 0 → c 28 ≠ 0 → c 17 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k10 a1 hu p0)
   let p2:=fun hu=>k294 p1 hu
   let p3:=fun hu=>k313 p1 hu
   let p4:=fun hu=>k232 a0 hu
   k433 a2 p2 p3 p4 a3 a4 a5 a6
  have k442:c 35 = 1 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k409 hu a1 a2
   let p1:=fun hu=>k247 hu a1
   let p2:=nn (fun hu=>k88 hu p0 p1)
   let p3:=fun hu=>k354 hu p2
   let p4:=fun hu=>k322 hu a0
   let p5:=fun hu=>k225 hu a0
   let p6:=fun hu=>k268 hu a2
   let p7:=nn (fun hu=>k45 hu p5 p6)
   let p8:=fun hu=>k345 p7 hu
   let p9:=fun hu=>k132 hu p2
   let p10:=fun hu=>k171 hu p7
   let p11:=fun hu=>k408 p10 hu
   let p12:=fun hu=>k438 hu a1 a2
   let p13:=fun hu=>k259 hu a2
   let p14:=fun hu=>k399 hu p12 p13
   let p15:=fun hu=>k271 hu a1
   let p16:=nn (fun hu=>k63 hu p14 p15)
   let p17:=fun hu=>k200 hu p16
   let p18:=nn (fun hu=>k16 p17 hu p13)
   let p19:=fun hu=>k125 p18 hu
   let p20:=nn (fun hu=>k21 p11 p19 hu)
   let p21:=fun hu=>k277 hu p20
   let p22:=nn (fun hu=>k2 p9 hu p21)
   let p23:=fun hu=>k349 p22 hu
   let p24:=nn (fun hu=>k52 p8 p23 hu)
   let p25:=fun hu=>k123 hu p24
   let p26:=nn (fun hu=>k49 hu p4 p25)
   let p27:=fun hu=>k218 hu p2
   let p28:=nn (fun hu=>k429 p26 hu p23 p27)
   let p29:=fun hu=>k282 p28 hu
   let p30:=nn (fun hu=>k43 p3 hu p29)
   let p31:=fun hu=>k328 hu p30
   let p32:=fun hu=>k362 hu
   let p33:=fun hu=>k243 a0 hu
   let p34:=fun hu=>k193 hu a2
   let p35:=nn (fun hu=>k86 hu p33 p34)
   let p36:=fun hu=>k206 hu p35
   let p37:=fun hu=>k360 hu
   let p38:=fun hu=>k309 hu p35
   let p39:=fun hu=>k358 hu
   let p40:=fun hu=>k120 hu a2
   let p41:=nn (fun hu=>k38 p39 hu p40)
   let p42:=fun hu=>k166 hu p41
   let p43:=nn (fun hu=>k6 p38 p42 hu)
   let p44:=fun hu=>k181 p43 hu
   let p45:=nn (fun hu=>k23 p37 hu p44)
   let p46:=fun hu=>k215 p45 hu
   let p47:=fun hu=>k249 p45 hu
   let p48:=fun hu=>k176 p28 hu
   let p49:=fun hu=>k101 a0 hu
   let p50:=fun hu=>k439 hu a1 a2
   let p51:=nn (fun hu=>k73 hu p49 p50)
   let p52:=fun hu=>k287 hu p51
   let p53:=fun hu=>k440 hu p47 p48 p52
   let p54:=fun hu=>k203 hu p2
   let p55:=fun hu=>k139 hu a1
   let p56:=fun hu=>k441 hu p53 p28 p12 p3 p54 p55
   let p57:=nn (fun hu=>k76 hu p46 p56)
   let p58:=fun hu=>k300 hu p57
   let p59:=fun hu=>k353 p43 hu
   let p60:=nn (fun hu=>k19 p58 hu p59)
   let p61:=fun hu=>k340 p60 hu
   let p62:=nn (fun hu=>k28 p36 p61 hu)
   let p63:=nn (fun hu=>k366 p62 p58 hu)
   let p64:=fun hu=>k136 p63 hu
   let p65:=nn (fun hu=>k15 hu p32 p64)
   let p66:=fun hu=>k117 p65 hu
   let p67:=fun hu=>k230 p57 hu
   let p68:=fun hu=>k398 hu p62 p42
   let p69:=nn (fun hu=>k81 p67 hu p68)
   let p70:=fun hu=>k337 hu p69
   let p71:=nn (fun hu=>k41 p66 p70 hu)
   let p72:=fun hu=>k292 p71 hu
   let p73:=fun hu=>k411 hu p31 p72 p54
   let p74:=fun hu=>k240 hu p69
   let p75:=nn (fun hu=>k433 p28 hu p74 p68 p12 p3 p54 p55)
   let p76:=fun hu=>k294 hu p75
   let p77:=nn (fun hu=>k10 p53 p76 hu)
   let p78:=fun hu=>k314 p77 hu
   k37 p73 p74 p78
  have k443:c 16 = 1 → c 43 ≠ 2 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k340 hu a0
   let p1:=fun hu=>k207 a0 hu
   let p2:=fun hu=>k193 hu a2
   let p3:=nn (fun hu=>k86 hu p1 p2)
   let p4:=fun hu=>k309 hu p3
   let p5:=fun hu=>k358 hu
   let p6:=fun hu=>k120 hu a2
   let p7:=nn (fun hu=>k38 p5 hu p6)
   let p8:=fun hu=>k166 hu p7
   let p9:=nn (fun hu=>k6 p4 p8 hu)
   let p10:=fun hu=>k353 p9 hu
   let p11:=nn (fun hu=>k19 hu p0 p10)
   let p12:=nn (fun hu=>k414 hu p10 a1 p8)
   k300 p11 p12
  have k444:c 28 = 1 → c 43 = 0 → c 16 ≠ 1 → c 43 ≠ 2 → c 5 ≠ 1 → c 35 ≠ 1 → c 12 ≠ 0 → c 28 ≠ 0 → c 17 ≠ 0 → c 37 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k419 a0 hu a2 a3 a6 a5 a8 a9 a10)
   let p1:=fun hu=>k328 hu a0
   let p2:=nn (fun hu=>k426 a1 a4 hu p1 a2 a5 a7 a10)
   k240 p0 p2
  have k445:c 5 = 2 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k409 hu a1 a2
   let p1:=fun hu=>k247 hu a1
   let p2:=nn (fun hu=>k88 hu p0 p1)
   let p3:=fun hu=>k132 hu p2
   let p4:=fun hu=>k437 hu a1 a2
   let p5:=fun hu=>k268 hu a2
   let p6:=nn (fun hu=>k45 hu p4 p5)
   let p7:=fun hu=>k171 hu p6
   let p8:=fun hu=>k408 p7 hu
   let p9:=fun hu=>k438 hu a1 a2
   let p10:=fun hu=>k259 hu a2
   let p11:=fun hu=>k399 hu p9 p10
   let p12:=fun hu=>k271 hu a1
   let p13:=nn (fun hu=>k63 hu p11 p12)
   let p14:=fun hu=>k200 hu p13
   let p15:=nn (fun hu=>k16 p14 hu p10)
   let p16:=fun hu=>k125 p15 hu
   let p17:=nn (fun hu=>k21 p8 p16 hu)
   let p18:=fun hu=>k277 hu p17
   let p19:=nn (fun hu=>k2 p3 hu p18)
   let p20:=fun hu=>k439 hu a1 a2
   let p21:=fun hu=>k384 hu p20
   let p22:=fun hu=>k305 a0 hu
   let p23:=fun hu=>k443 hu p22 a2
   let p24:=nn (fun hu=>k28 p21 p23 hu)
   let p25:=fun hu=>k341 hu p24
   let p26:=fun hu=>k358 hu
   let p27:=fun hu=>k120 hu a2
   let p28:=nn (fun hu=>k38 p26 hu p27)
   let p29:=fun hu=>k166 hu p28
   let p30:=nn (fun hu=>k414 hu p25 p22 p29)
   let p31:=fun hu=>k230 p30 hu
   let p32:=fun hu=>k398 hu p24 p29
   let p33:=nn (fun hu=>k81 p31 hu p32)
   let p34:=fun hu=>k240 hu p33
   let p35:=fun hu=>k11 hu a0
   let p36:=fun hu=>k354 hu p2
   let p37:=fun hu=>k12 hu a0
   let p38:=fun hu=>k442 hu a1 a2
   let p39:=fun hu=>k203 hu p2
   let p40:=fun hu=>k139 hu a1
   let p41:=fun hu=>k444 hu p30 p23 p22 p37 p38 p9 p36 p39 p40 p29
   let p42:=nn (fun hu=>k43 p36 p41 hu)
   let p43:=fun hu=>k282 hu p42
   let p44:=nn (fun hu=>k382 p20 p34 p35 p43 hu p38 p41)
   let p45:=fun hu=>k218 hu p2
   let p46:=nn (fun hu=>k429 p44 p43 hu p45)
   k349 p19 p46
  have k446:c 43 ≠ 2 → c 49 = 2 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k439 hu a1 a2
   let p1:=fun hu=>k384 hu p0
   let p2:=fun hu=>k443 hu a0 a2
   let p3:=nn (fun hu=>k28 p1 p2 hu)
   let p4:=fun hu=>k341 hu p3
   let p5:=fun hu=>k358 hu
   let p6:=fun hu=>k120 hu a2
   let p7:=nn (fun hu=>k38 p5 hu p6)
   let p8:=fun hu=>k166 hu p7
   let p9:=nn (fun hu=>k414 hu p4 a0 p8)
   let p10:=fun hu=>k230 p9 hu
   let p11:=fun hu=>k398 hu p3 p8
   let p12:=nn (fun hu=>k81 p10 hu p11)
   let p13:=fun hu=>k240 hu p12
   let p14:=fun hu=>k303 hu p9
   let p15:=fun hu=>k445 hu a1 a2
   let p16:=nn (fun hu=>k10 p14 hu p15)
   let p17:=fun hu=>k294 p16 hu
   let p18:=fun hu=>k438 hu a1 a2
   let p19:=fun hu=>k409 hu a1 a2
   let p20:=fun hu=>k247 hu a1
   let p21:=nn (fun hu=>k88 hu p19 p20)
   let p22:=fun hu=>k354 hu p21
   let p23:=fun hu=>k203 hu p21
   let p24:=fun hu=>k139 hu a1
   let p25:=fun hu=>k433 hu p17 p13 p11 p18 p22 p23 p24
   let p26:=fun hu=>k442 hu a1 a2
   let p27:=fun hu=>k419 hu p13 p2 a0 p18 p26 p23 p24 p8
   let p28:=nn (fun hu=>k382 p0 p13 p14 p25 hu p26 p27)
   let p29:=fun hu=>k132 hu p21
   let p30:=fun hu=>k437 hu a1 a2
   let p31:=fun hu=>k268 hu a2
   let p32:=nn (fun hu=>k45 hu p30 p31)
   let p33:=fun hu=>k171 hu p32
   let p34:=fun hu=>k408 p33 hu
   let p35:=fun hu=>k259 hu a2
   let p36:=fun hu=>k399 hu p18 p35
   let p37:=fun hu=>k271 hu a1
   let p38:=nn (fun hu=>k63 hu p36 p37)
   let p39:=fun hu=>k200 hu p38
   let p40:=nn (fun hu=>k16 p39 hu p35)
   let p41:=fun hu=>k125 p40 hu
   let p42:=nn (fun hu=>k21 p34 p41 hu)
   let p43:=fun hu=>k277 hu p42
   let p44:=nn (fun hu=>k2 p29 hu p43)
   let p45:=fun hu=>k349 p44 hu
   let p46:=fun hu=>k218 hu p21
   k429 p28 p25 p45 p46
  have k447:c 3 = 2 → c 43 = 2 → c 35 ≠ 1 → c 41 ≠ 2 → c 12 ≠ 0 → c 28 ≠ 0 → c 17 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k441 a1 hu a0 a4 a5 a6 a7)
   let p1:=fun hu=>k154 p0 hu
   let p2:=fun hu=>k360 hu
   let p3:=fun hu=>k216 hu a1
   let p4:=nn (fun hu=>k23 p2 hu p3)
   let p5:=fun hu=>k249 p4 hu
   let p6:=nn (fun hu=>k80 p1 p5 hu)
   let p7:=fun hu=>k176 a0 hu
   let p8:=nn (fun hu=>k440 p0 p5 p7 hu)
   let p9:=fun hu=>k144 p8 hu
   k377 p6 a3 p9 a2
  have k448:c 49 = 2 → c 50 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k445 hu a0 a1
   let p1:=fun hu=>k439 hu a0 a1
   let p2:=nn (fun hu=>k446 hu a0 a1)
   let p3:=fun hu=>k442 hu a0 a1
   let p4:=fun hu=>k438 hu a0 a1
   let p5:=fun hu=>k409 hu a0 a1
   let p6:=fun hu=>k247 hu a0
   let p7:=nn (fun hu=>k88 hu p5 p6)
   let p8:=fun hu=>k354 hu p7
   let p9:=fun hu=>k203 hu p7
   let p10:=fun hu=>k139 hu a0
   let p11:=fun hu=>k447 hu p2 p3 p1 p4 p8 p9 p10
   let p12:=fun hu=>k132 hu p7
   let p13:=fun hu=>k437 hu a0 a1
   let p14:=fun hu=>k268 hu a1
   let p15:=nn (fun hu=>k45 hu p13 p14)
   let p16:=fun hu=>k171 hu p15
   let p17:=fun hu=>k408 p16 hu
   let p18:=fun hu=>k259 hu a1
   let p19:=fun hu=>k399 hu p4 p18
   let p20:=fun hu=>k271 hu a0
   let p21:=nn (fun hu=>k63 hu p19 p20)
   let p22:=fun hu=>k200 hu p21
   let p23:=nn (fun hu=>k16 p22 hu p18)
   let p24:=fun hu=>k125 p23 hu
   let p25:=nn (fun hu=>k21 p17 p24 hu)
   let p26:=fun hu=>k277 hu p25
   let p27:=nn (fun hu=>k2 p12 hu p26)
   let p28:=fun hu=>k349 p27 hu
   let p29:=fun hu=>k218 hu p7
   let p30:=fun hu=>k429 hu p11 p28 p29
   let p31:=fun hu=>k376 hu p0 p1 p11 p30 p3
   let p32:=fun hu=>k360 hu
   let p33:=fun hu=>k216 hu p2
   let p34:=nn (fun hu=>k23 p32 hu p33)
   let p35:=fun hu=>k249 p34 hu
   let p36:=fun hu=>k377 hu p1 p30 p3
   k80 p31 p35 p36
  have k449:c 30 ≠ 0 → c 41 ≠ 2 → c 3 ≠ 2 → c 35 ≠ 1 → c 43 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k216 hu a4
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k305 hu a4
   let p4:=fun hu=>k376 hu p3 a1 a2 a0 a3
   let p5:=fun hu=>k377 hu a1 a0 a3
   let p6:=nn (fun hu=>k80 p4 hu p5)
   k249 p2 p6
  have k450:c 49 = 0 → c 37 ≠ 2 → c 34 ≠ 1 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k137 hu a0
   let p1:=nn (fun hu=>k67 p0 hu a1)
   let p2:=fun hu=>k178 hu p1
   let p3:=fun hu=>k269 hu a0
   let p4:=nn (fun hu=>k63 p3 a2 hu)
   let p5:=fun hu=>k131 hu p4
   k20 a3 p2 p5
  have k451:c 41 ≠ 2 → c 3 ≠ 2 → c 28 ≠ 0 → c 35 ≠ 1 → c 17 ≠ 0 → c 43 = 2 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k259 hu a8
   let p1:=fun hu=>k399 hu a7 p0
   let p2:=fun hu=>k450 hu a6 p1 a7
   let p3:=fun hu=>k448 hu a8
   let p4:=nn (fun hu=>k91 p2 hu p3)
   let p5:=fun hu=>k246 hu p4
   let p6:=nn (fun hu=>k449 hu a0 a1 a3 a5)
   let p7:=fun hu=>k260 hu p6
   let p8:=nn (fun hu=>k7 p7 hu a1)
   let p9:=fun hu=>k281 p8 hu
   let p10:=nn (fun hu=>k43 a2 p9 hu)
   let p11:=fun hu=>k356 p10 hu
   let p12:=nn (fun hu=>k88 hu p5 p11)
   let p13:=fun hu=>k306 hu p12
   let p14:=fun hu=>k218 hu p12
   let p15:=nn (fun hu=>k429 p6 a1 hu p14)
   let p16:=fun hu=>k346 hu p15
   let p17:=fun hu=>k268 hu a8
   let p18:=nn (fun hu=>k45 hu p16 p17)
   let p19:=fun hu=>k171 hu p18
   let p20:=fun hu=>k408 p19 hu
   let p21:=fun hu=>k132 hu p12
   let p22:=fun hu=>k349 hu p15
   let p23:=nn (fun hu=>k2 p21 p22 hu)
   let p24:=fun hu=>k277 p23 hu
   let p25:=nn (fun hu=>k21 p20 hu p24)
   let p26:=fun hu=>k325 p25 hu
   let p27:=nn (fun hu=>k32 p13 p26 hu)
   let p28:=fun hu=>k386 hu p20 p26 p0
   let p29:=nn (fun hu=>k63 p28 p1 hu)
   k344 p27 p29
  have k452:c 1 = 0 → c 45 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k103 a0 hu
   let p1:=fun hu=>k5 a0 hu
   let p2:=fun hu=>k422 hu p0 p1
   let p3:=nn (fun hu=>k41 a2 hu p2)
   let p4:=nn (fun hu=>k81 p0 hu a1)
   k337 p3 p4
  have k453:c 28 ≠ 0 → c 35 ≠ 1 → c 17 ≠ 0 → c 43 = 2 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k232 a3 hu
   let p1:=fun hu=>k259 hu a6
   let p2:=fun hu=>k399 hu a5 p1
   let p3:=fun hu=>k450 hu a4 p2 a5
   let p4:=fun hu=>k448 hu a6
   let p5:=nn (fun hu=>k91 p3 hu p4)
   let p6:=fun hu=>k138 hu p5
   let p7:=nn (fun hu=>k67 hu p6 a4)
   let p8:=fun hu=>k194 hu p7
   let p9:=fun hu=>k452 hu p0 p8
   let p10:=fun hu=>k302 hu a3
   let p11:=fun hu=>k428 hu p9 p10
   let p12:=fun hu=>k193 hu a6
   let p13:=fun hu=>k430 hu p11 a1 p12
   let p14:=fun hu=>k447 hu a3 a1 p13 a5 a0 a2 a4
   k451 p13 p14 a0 a1 a2 a3 a4 a5 a6
  have k454:c 23 = 0 → c 6 ≠ 1 → c 17 ≠ 0 → c 45 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k239 a0 hu
   let p1:=nn (fun hu=>k81 p0 hu a3)
   let p2:=fun hu=>k337 hu p1
   let p3:=nn (fun hu=>k411 a0 a1 hu a2)
   let p4:=fun hu=>k292 hu p3
   k41 a4 p2 p4
  have k455:c 35 ≠ 1 → c 17 ≠ 0 → c 43 = 2 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k453 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k354 p0 hu
   let p2:=fun hu=>k259 hu a5
   let p3:=fun hu=>k399 hu a4 p2
   let p4:=fun hu=>k450 hu a3 p3 a4
   let p5:=fun hu=>k448 hu a5
   let p6:=nn (fun hu=>k91 p4 hu p5)
   let p7:=fun hu=>k246 hu p6
   let p8:=nn (fun hu=>k88 p1 p7 hu)
   let p9:=fun hu=>k205 hu p8
   let p10:=nn (fun hu=>k30 a1 hu p9)
   let p11:=fun hu=>k264 hu p10
   let p12:=fun hu=>k232 a2 hu
   let p13:=fun hu=>k138 hu p6
   let p14:=nn (fun hu=>k67 hu p13 a3)
   let p15:=fun hu=>k194 hu p14
   let p16:=fun hu=>k454 hu p11 a1 p12 p15
   let p17:=fun hu=>k327 hu p0
   let p18:=nn (fun hu=>k13 p17 p11 hu)
   let p19:=fun hu=>k153 p18 hu
   let p20:=nn (fun hu=>k37 p16 hu p19)
   let p21:=fun hu=>k313 hu p20
   let p22:=fun hu=>k305 hu a2
   let p23:=nn (fun hu=>k10 hu p21 p22)
   let p24:=fun hu=>k154 p23 hu
   let p25:=fun hu=>k360 hu
   let p26:=fun hu=>k216 hu a2
   let p27:=nn (fun hu=>k23 p25 hu p26)
   let p28:=fun hu=>k249 p27 hu
   let p29:=nn (fun hu=>k80 p24 p28 hu)
   let p30:=fun hu=>k452 hu p12 p15
   let p31:=fun hu=>k302 hu a2
   let p32:=fun hu=>k428 hu p30 p31
   let p33:=fun hu=>k193 hu a5
   let p34:=fun hu=>k430 hu p32 a0 p33
   let p35:=fun hu=>k298 p18 hu
   let p36:=nn (fun hu=>k440 p23 p28 p35 hu)
   let p37:=fun hu=>k144 p36 hu
   k377 p29 p34 p37 a0
  have k456:c 48 = 2 → c 33 ≠ 1 → c 28 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k60 hu a1 p0)
   let p2:=fun hu=>k141 hu p1
   let p3:=fun hu=>k356 hu a0
   let p4:=nn (fun hu=>k43 a2 hu p3)
   let p5:=fun hu=>k281 hu p4
   k7 p2 p5 a3
  have k457:c 31 = 1 → c 28 ≠ 0 → c 3 ≠ 2 → c 13 ≠ 0 → c 48 ≠ 1 → c 34 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k228 a0 hu
   let p1:=fun hu=>k456 hu p0 a1 a2
   let p2:=nn (fun hu=>k88 hu a4 p1)
   let p3:=fun hu=>k306 hu p2
   let p4:=fun hu=>k132 hu p2
   let p5:=fun hu=>k349 hu a0
   let p6:=nn (fun hu=>k2 p4 p5 hu)
   let p7:=fun hu=>k277 p6 hu
   let p8:=nn (fun hu=>k21 a3 hu p7)
   let p9:=fun hu=>k325 p8 hu
   let p10:=nn (fun hu=>k32 p3 p9 hu)
   let p11:=fun hu=>k386 hu a3 p9 a6
   let p12:=nn (fun hu=>k63 p11 a5 hu)
   k344 p10 p12
  have k458:c 40 = 2 → c 6 ≠ 1 → c 13 ≠ 0 → c 31 ≠ 0 → c 30 ≠ 1 → c 48 ≠ 1 → c 34 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k298 hu a0
   let p1:=nn (fun hu=>k13 hu a1 p0)
   let p2:=fun hu=>k327 p1 hu
   let p3:=fun hu=>k176 hu a0
   let p4:=fun hu=>k457 hu p2 p3 a2 a5 a6 a7
   let p5:=nn (fun hu=>k52 a3 p4 hu)
   let p6:=fun hu=>k123 hu p5
   let p7:=nn (fun hu=>k49 hu a4 p6)
   let p8:=nn (fun hu=>k429 p7 p3 p4 hu)
   let p9:=fun hu=>k218 p8 hu
   let p10:=fun hu=>k61 p8 hu
   let p11:=fun hu=>k456 hu p10 p2 p3
   k88 p9 a5 p11
  have k459:c 23 = 1 → c 13 ≠ 0 → c 31 ≠ 0 → c 30 ≠ 1 → c 43 = 2 → c 48 ≠ 1 → c 34 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k313 hu a0
   let p1:=fun hu=>k305 hu a4
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k216 hu a4
   let p5:=nn (fun hu=>k23 p3 hu p4)
   let p6:=fun hu=>k249 p5 hu
   let p7:=fun hu=>k152 hu a0
   let p8:=fun hu=>k458 hu p7 a1 a2 a3 a5 a6 a7
   let p9:=nn (fun hu=>k440 p2 p6 p8 hu)
   let p10:=fun hu=>k144 p9 hu
   let p11:=nn (fun hu=>k49 p10 a3 hu)
   let p12:=fun hu=>k123 p11 hu
   let p13:=nn (fun hu=>k52 a2 hu p12)
   let p14:=fun hu=>k293 p2 hu
   let p15:=nn (fun hu=>k72 p14 hu p8)
   let p16:=fun hu=>k175 hu p15
   let p17:=fun hu=>k262 hu p11
   let p18:=nn (fun hu=>k7 hu p16 p17)
   let p19:=fun hu=>k280 p18 hu
   k457 p13 p19 p17 a1 a5 a6 a7
  have k460:c 28 = 0 → c 23 ≠ 1 → c 17 ≠ 0 → c 45 ≠ 2 → c 27 ≠ 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k327 hu a0
   let p1:=fun hu=>k354 a0 hu
   let p2:=nn (fun hu=>k88 p1 a5 hu)
   let p3:=fun hu=>k205 hu p2
   let p4:=nn (fun hu=>k30 a2 hu p3)
   let p5:=fun hu=>k264 hu p4
   let p6:=nn (fun hu=>k13 p0 p5 hu)
   let p7:=fun hu=>k454 hu p5 a2 a3 a4
   let p8:=nn (fun hu=>k37 p7 a1 hu)
   k153 p6 p8
  have k461:c 30 = 2 → c 28 ≠ 0 → c 13 ≠ 0 → c 31 ≠ 0 → c 48 ≠ 1 → c 34 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k262 hu a0
   let p1:=fun hu=>k457 hu a1 p0 a2 a4 a5 a6
   let p2:=fun hu=>k123 a0 hu
   k52 a3 p1 p2
  have k462:c 3 ≠ 2 → c 30 = 0 → c 28 ≠ 0 → c 13 ≠ 0 → c 48 ≠ 1 → c 34 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k457 hu a2 a0 a3 a4 a5 a6
   let p1:=nn (fun hu=>k429 a1 a0 p0 hu)
   let p2:=fun hu=>k260 hu a1
   let p3:=nn (fun hu=>k7 p2 hu a0)
   let p4:=fun hu=>k142 p3 hu
   let p5:=fun hu=>k456 hu p4 a2 a0
   let p6:=nn (fun hu=>k88 hu a4 p5)
   k218 p1 p6
  have k463:c 17 ≠ 0 → c 43 = 2 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k216 hu a1
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k249 p2 hu
   let p4:=nn (fun hu=>k455 hu a0 a1 a2 a3 a4)
   let p5:=fun hu=>k322 hu p4
   let p6:=fun hu=>k225 hu p4
   let p7:=fun hu=>k268 hu a4
   let p8:=nn (fun hu=>k45 hu p6 p7)
   let p9:=fun hu=>k171 hu p8
   let p10:=fun hu=>k408 p9 hu
   let p11:=fun hu=>k345 p8 hu
   let p12:=fun hu=>k259 hu a4
   let p13:=fun hu=>k399 hu a3 p12
   let p14:=fun hu=>k450 hu a2 p13 a3
   let p15:=fun hu=>k448 hu a4
   let p16:=nn (fun hu=>k91 p14 hu p15)
   let p17:=fun hu=>k246 hu p16
   let p18:=fun hu=>k459 hu p10 p11 p5 a1 p17 p13 p12
   let p19:=fun hu=>k232 a1 hu
   let p20:=fun hu=>k138 hu p16
   let p21:=nn (fun hu=>k67 hu p20 a2)
   let p22:=fun hu=>k194 hu p21
   let p23:=fun hu=>k460 hu p18 a0 p19 p22 p17
   let p24:=fun hu=>k461 hu p23 p10 p11 p17 p13 p12
   let p25:=nn (fun hu=>k49 hu p5 p24)
   let p26:=nn (fun hu=>k462 hu p25 p23 p10 p17 p13 p12)
   let p27:=fun hu=>k176 p26 hu
   let p28:=fun hu=>k144 hu p25
   let p29:=fun hu=>k440 hu p3 p27 p28
   k441 a1 p29 p26 a3 p23 a0 a2
  have k464:c 43 = 2 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k259 hu a3
   let p1:=fun hu=>k399 hu a2 p0
   let p2:=fun hu=>k450 hu a1 p1 a2
   let p3:=fun hu=>k448 hu a3
   let p4:=nn (fun hu=>k91 p2 hu p3)
   let p5:=fun hu=>k138 hu p4
   let p6:=nn (fun hu=>k67 hu p5 a1)
   let p7:=fun hu=>k194 hu p6
   let p8:=nn (fun hu=>k463 hu a0 a1 a2 a3)
   let p9:=fun hu=>k233 p8 hu
   let p10:=fun hu=>k236 hu p6
   let p11:=fun hu=>k203 p8 hu
   let p12:=fun hu=>k246 hu p4
   let p13:=nn (fun hu=>k88 p11 p12 hu)
   let p14:=fun hu=>k199 hu p13
   let p15:=nn (fun hu=>k56 p10 hu p14)
   let p16:=fun hu=>k285 p15 hu
   let p17:=nn (fun hu=>k68 p9 p16 hu)
   let p18:=fun hu=>k292 hu p17
   let p19:=nn (fun hu=>k41 p7 hu p18)
   let p20:=fun hu=>k337 p19 hu
   let p21:=fun hu=>k232 a0 hu
   let p22:=nn (fun hu=>k81 hu p20 p21)
   let p23:=fun hu=>k239 hu p22
   let p24:=fun hu=>k317 hu p17
   let p25:=nn (fun hu=>k37 p23 hu p24)
   let p26:=fun hu=>k313 hu p25
   let p27:=fun hu=>k305 hu a0
   let p28:=nn (fun hu=>k10 hu p26 p27)
   let p29:=fun hu=>k360 hu
   let p30:=fun hu=>k216 hu a0
   let p31:=nn (fun hu=>k23 p29 hu p30)
   let p32:=fun hu=>k249 p31 hu
   let p33:=fun hu=>k263 hu p8
   let p34:=fun hu=>k152 hu p25
   let p35:=nn (fun hu=>k13 p33 p34 hu)
   let p36:=fun hu=>k298 p35 hu
   let p37:=nn (fun hu=>k440 p28 p32 p36 hu)
   let p38:=fun hu=>k287 p37 hu
   let p39:=fun hu=>k359 hu
   let p40:=fun hu=>k154 p28 hu
   let p41:=nn (fun hu=>k80 p40 p32 hu)
   let p42:=fun hu=>k279 hu p41
   let p43:=nn (fun hu=>k34 p39 hu p42)
   let p44:=fun hu=>k185 p43 hu
   let p45:=nn (fun hu=>k73 p38 p44 hu)
   let p46:=fun hu=>k452 hu p21 p7
   let p47:=fun hu=>k302 hu a0
   let p48:=fun hu=>k428 hu p46 p47
   let p49:=fun hu=>k193 hu a3
   let p50:=nn (fun hu=>k430 p45 p48 hu p49)
   let p51:=fun hu=>k225 hu p50
   let p52:=fun hu=>k268 hu a3
   let p53:=nn (fun hu=>k45 hu p51 p52)
   let p54:=fun hu=>k171 hu p53
   let p55:=fun hu=>k408 p54 hu
   let p56:=fun hu=>k345 p53 hu
   let p57:=fun hu=>k322 hu p50
   k459 p25 p55 p56 p57 a0 p12 p1 p0
  have k465:c 43 ≠ 0 → c 33 ≠ 2 → c 30 ≠ 1 → c 43 ≠ 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k443 hu a3 a4
   let p1:=fun hu=>k358 hu
   let p2:=fun hu=>k120 hu a4
   let p3:=nn (fun hu=>k38 p1 hu p2)
   let p4:=fun hu=>k166 hu p3
   let p5:=fun hu=>k360 hu
   let p6:=nn (fun hu=>k76 a0 hu a3)
   let p7:=fun hu=>k215 hu p6
   let p8:=nn (fun hu=>k23 p5 p7 hu)
   let p9:=fun hu=>k181 hu p8
   let p10:=nn (fun hu=>k6 hu p4 p9)
   let p11:=fun hu=>k309 p10 hu
   let p12:=fun hu=>k193 hu a4
   let p13:=nn (fun hu=>k86 p11 hu p12)
   let p14:=fun hu=>k243 hu p13
   let p15:=nn (fun hu=>k417 a0 hu p0 a3 p14 p4)
   let p16:=fun hu=>k142 p15 hu
   let p17:=nn (fun hu=>k60 hu p16 a1)
   let p18:=fun hu=>k227 hu p17
   let p19:=nn (fun hu=>k378 p8 hu a0 p4)
   let p20:=fun hu=>k341 p19 hu
   let p21:=nn (fun hu=>k28 hu p0 p20)
   let p22:=nn (fun hu=>k384 p21 hu)
   let p23:=fun hu=>k102 hu p22
   let p24:=nn (fun hu=>k65 hu p14 p23)
   let p25:=fun hu=>k224 hu p24
   let p26:=fun hu=>k268 hu a4
   let p27:=nn (fun hu=>k45 p25 hu p26)
   let p28:=fun hu=>k346 p27 hu
   let p29:=fun hu=>k321 hu p24
   let p30:=nn (fun hu=>k49 p29 a2 hu)
   let p31:=fun hu=>k123 p30 hu
   k52 p18 p28 p31
  have k466:c 33 ≠ 2 → c 30 ≠ 1 → c 23 = 1 → c 43 ≠ 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k443 hu a3 a4
   let p1:=nn (fun hu=>k465 hu a0 a1 a3 a4)
   let p2:=fun hu=>k300 hu p1
   let p3:=fun hu=>k230 p1 hu
   let p4:=fun hu=>k240 a2 hu
   let p5:=nn (fun hu=>k81 p3 p4 hu)
   let p6:=fun hu=>k105 hu p5
   let p7:=fun hu=>k366 hu p2 p6
   let p8:=nn (fun hu=>k28 hu p0 p7)
   let p9:=fun hu=>k206 p8 hu
   let p10:=fun hu=>k193 hu a4
   let p11:=nn (fun hu=>k86 p9 hu p10)
   let p12:=fun hu=>k243 hu p11
   let p13:=nn (fun hu=>k384 p8 hu)
   let p14:=fun hu=>k102 hu p13
   let p15:=nn (fun hu=>k65 hu p12 p14)
   let p16:=fun hu=>k224 hu p15
   let p17:=fun hu=>k268 hu a4
   let p18:=nn (fun hu=>k45 p16 hu p17)
   let p19:=fun hu=>k346 p18 hu
   let p20:=fun hu=>k321 hu p15
   let p21:=nn (fun hu=>k49 p20 a1 hu)
   let p22:=fun hu=>k123 p21 hu
   let p23:=nn (fun hu=>k52 hu p19 p22)
   let p24:=fun hu=>k313 hu a2
   let p25:=fun hu=>k303 hu p1
   let p26:=nn (fun hu=>k420 p24 p25 hu p13)
   let p27:=fun hu=>k289 hu p13
   let p28:=nn (fun hu=>k418 p26 p20 p27 hu)
   let p29:=fun hu=>k142 p28 hu
   let p30:=nn (fun hu=>k60 hu p29 a0)
   k227 p23 p30
  have k467:c 30 ≠ 1 → c 23 = 1 → c 13 ≠ 0 → c 43 ≠ 2 → c 48 ≠ 1 → c 34 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k443 hu a3 a6
   let p2:=fun hu=>k313 hu a1
   let p3:=fun hu=>k240 a1 hu
   let p4:=fun hu=>k152 hu a1
   let p5:=nn (fun hu=>k466 hu a0 a1 a3 a6)
   let p6:=fun hu=>k220 p5 hu
   let p7:=nn (fun hu=>k88 hu a4 p6)
   let p8:=fun hu=>k354 hu p7
   let p9:=fun hu=>k143 hu p5
   let p10:=fun hu=>k259 hu a6
   let p11:=fun hu=>k457 hu p8 p9 a2 a4 a5 p10
   let p12:=fun hu=>k229 hu p5
   let p13:=nn (fun hu=>k52 hu p11 p12)
   let p14:=fun hu=>k345 hu p13
   let p15:=fun hu=>k268 hu a6
   let p16:=nn (fun hu=>k45 p14 hu p15)
   let p17:=fun hu=>k225 p16 hu
   let p18:=fun hu=>k358 hu
   let p19:=fun hu=>k120 hu a6
   let p20:=nn (fun hu=>k38 p18 hu p19)
   let p21:=fun hu=>k166 hu p20
   let p22:=fun hu=>k426 hu p2 p3 p4 p1 p17 p8 p21
   let p23:=nn (fun hu=>k414 p22 hu a3 p21)
   let p24:=fun hu=>k341 p23 hu
   let p25:=nn (fun hu=>k28 hu p1 p24)
   let p26:=nn (fun hu=>k384 p25 hu)
   let p27:=fun hu=>k186 hu p26
   let p28:=nn (fun hu=>k34 p0 hu p27)
   let p29:=nn (fun hu=>k417 p22 hu p1 a3 p17 p21)
   let p30:=fun hu=>k281 p29 hu
   let p31:=nn (fun hu=>k43 p8 p30 hu)
   let p32:=fun hu=>k329 hu p31
   let p33:=nn (fun hu=>k13 hu p4 p32)
   let p34:=fun hu=>k296 p33 hu
   let p35:=fun hu=>k462 p9 hu p8 a2 a4 a5 p10
   let p36:=nn (fun hu=>k49 p35 a0 hu)
   let p37:=fun hu=>k146 hu p36
   let p38:=fun hu=>k393 hu p34 p2 p37
   let p39:=fun hu=>k360 hu
   let p40:=nn (fun hu=>k76 p22 hu a3)
   let p41:=fun hu=>k215 hu p40
   let p42:=nn (fun hu=>k23 p39 p41 hu)
   let p43:=fun hu=>k250 p42 hu
   let p44:=nn (fun hu=>k80 p38 hu p43)
   k278 p28 p44
  have k468:c 23 = 1 → c 13 ≠ 0 → c 43 ≠ 2 → c 48 ≠ 1 → c 34 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k313 hu a0
   let p1:=nn (fun hu=>k467 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k261 hu p1
   let p3:=fun hu=>k443 hu a2 a5
   let p4:=fun hu=>k322 p1 hu
   let p5:=fun hu=>k358 hu
   let p6:=fun hu=>k120 hu a5
   let p7:=nn (fun hu=>k38 p5 hu p6)
   let p8:=fun hu=>k166 hu p7
   let p9:=nn (fun hu=>k417 hu p2 p3 a2 p4 p8)
   let p10:=fun hu=>k303 hu p9
   let p11:=fun hu=>k300 hu p9
   let p12:=fun hu=>k230 p9 hu
   let p13:=fun hu=>k240 a0 hu
   let p14:=nn (fun hu=>k81 p12 p13 hu)
   let p15:=fun hu=>k105 hu p14
   let p16:=fun hu=>k366 hu p11 p15
   let p17:=nn (fun hu=>k28 hu p3 p16)
   let p18:=nn (fun hu=>k384 p17 hu)
   let p19:=nn (fun hu=>k420 p0 p10 hu p18)
   let p20:=fun hu=>k50 hu p1
   let p21:=fun hu=>k289 hu p18
   k418 p19 p20 p21 p2
  have k469:c 41 = 2 → c 5 ≠ 0 → c 45 ≠ 0 → c 35 ≠ 1 → c 3 ≠ 1 → c 30 ≠ 0 → c 23 ≠ 1 → c 48 ≠ 1 → c 37 ≠ 2 → c 12 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k289 hu a0
   let p1:=fun hu=>k418 hu a5 p0 a4
   let p2:=nn (fun hu=>k420 hu a1 p1 a0)
   let p3:=fun hu=>k294 p2 hu
   let p4:=nn (fun hu=>k72 p1 p3 hu)
   let p5:=fun hu=>k176 hu p4
   let p6:=nn (fun hu=>k7 hu a4 p5)
   let p7:=fun hu=>k280 p6 hu
   let p8:=nn (fun hu=>k430 a0 hu a3 a10)
   let p9:=fun hu=>k147 p8 hu
   let p10:=fun hu=>k357 hu
   let p11:=nn (fun hu=>k39 p9 p10 hu)
   let p12:=fun hu=>k128 hu p11
   let p13:=fun hu=>k298 hu p4
   let p14:=nn (fun hu=>k423 a2 p12 p13 a6 a9 hu a8)
   let p15:=fun hu=>k263 hu p14
   let p16:=nn (fun hu=>k13 p15 hu p13)
   let p17:=fun hu=>k328 p16 hu
   let p18:=fun hu=>k203 p14 hu
   let p19:=nn (fun hu=>k88 p18 a7 hu)
   let p20:=fun hu=>k356 hu p19
   k43 p7 p17 p20
  have k470:c 5 = 1 → c 38 ≠ 2 → c 45 ≠ 2 → c 41 ≠ 2 → c 5 ≠ 0 → c 35 ≠ 1 → c 30 ≠ 2 → c 30 ≠ 0 → c 23 ≠ 1 → c 32 ≠ 0 → c 27 ≠ 0 → c 48 ≠ 1 → c 37 ≠ 2 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=fun hu=>k155 a0 hu
   let p1:=fun hu=>k377 hu a3 a7 a5
   let p2:=nn (fun hu=>k80 hu p0 p1)
   let p3:=fun hu=>k12 a0 hu
   let p4:=nn (fun hu=>k376 p2 p3 a3 hu a7 a5)
   let p5:=fun hu=>k294 a0 hu
   let p6:=fun hu=>k412 a7 a1 a8 a4 p0 a6 a3 a5 hu
   let p7:=nn (fun hu=>k88 p6 a11 hu)
   let p8:=fun hu=>k199 hu p7
   let p9:=nn (fun hu=>k56 a9 hu p8)
   let p10:=fun hu=>k285 p9 hu
   let p11:=nn (fun hu=>k68 hu p10 a1)
   let p12:=fun hu=>k233 hu p11
   let p13:=nn (fun hu=>k433 p4 p5 a8 a2 a13 hu p12 a12)
   k460 p13 a8 p12 a2 a10 a11
  have k471:c 30 = 1 → c 23 ≠ 1 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k261 hu a0
   let p1:=fun hu=>k464 hu a2 a3 a4
   let p2:=fun hu=>k443 hu p1 a4
   let p3:=fun hu=>k322 a0 hu
   let p4:=fun hu=>k358 hu
   let p5:=fun hu=>k120 hu a4
   let p6:=nn (fun hu=>k38 p4 hu p5)
   let p7:=fun hu=>k166 hu p6
   let p8:=nn (fun hu=>k417 hu p0 p2 p1 p3 p7)
   let p9:=fun hu=>k303 hu p8
   let p10:=fun hu=>k230 p8 hu
   let p11:=fun hu=>k50 hu a0
   let p12:=fun hu=>k259 hu a4
   let p13:=fun hu=>k399 hu a3 p12
   let p14:=fun hu=>k450 hu a2 p13 a3
   let p15:=fun hu=>k448 hu a4
   let p16:=nn (fun hu=>k91 p14 hu p15)
   let p17:=fun hu=>k246 hu p16
   let p18:=fun hu=>k193 hu a4
   let p19:=fun hu=>k469 hu p9 p10 p3 p0 p11 a1 p17 a2 a3 p18
   let p20:=fun hu=>k138 hu p16
   let p21:=nn (fun hu=>k67 hu p20 a2)
   let p22:=fun hu=>k236 hu p21
   let p23:=fun hu=>k194 hu p21
   let p24:=fun hu=>k384 hu p19
   let p25:=nn (fun hu=>k28 p24 p2 hu)
   let p26:=fun hu=>k398 hu p25 p7
   let p27:=nn (fun hu=>k81 p10 hu p26)
   let p28:=fun hu=>k337 hu p27
   let p29:=nn (fun hu=>k41 p23 p28 hu)
   let p30:=fun hu=>k292 p29 hu
   let p31:=fun hu=>k51 a0 hu
   let p32:=fun hu=>k470 hu p30 p26 p19 p9 p3 p31 p11 a1 p22 p23 p17 a2 a3
   let p33:=nn (fun hu=>k10 p9 p32 hu)
   let p34:=fun hu=>k314 p33 hu
   let p35:=nn (fun hu=>k37 hu a1 p34)
   let p36:=fun hu=>k315 p35 hu
   let p37:=nn (fun hu=>k68 p36 hu p30)
   let p38:=fun hu=>k285 hu p37
   let p39:=nn (fun hu=>k56 p22 p38 hu)
   let p40:=fun hu=>k199 p39 hu
   let p41:=nn (fun hu=>k88 hu p17 p40)
   let p42:=fun hu=>k354 hu p41
   let p43:=fun hu=>k203 hu p41
   let p44:=fun hu=>k416 p29 hu a1 p2 p1 p3 p43 p7
   let p45:=nn (fun hu=>k43 p42 p44 hu)
   let p46:=fun hu=>k282 hu p45
   k382 p19 a1 p9 p46 p11 p3 p44
  have k472:c 17 = 0 → c 38 ≠ 2 → c 32 ≠ 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k233 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a1)
   let p2:=fun hu=>k285 hu p1
   let p3:=fun hu=>k203 a0 hu
   let p4:=nn (fun hu=>k88 p3 a3 hu)
   let p5:=fun hu=>k199 hu p4
   k56 a2 p2 p5
  have k473:c 41 ≠ 2 → c 35 ≠ 1 → c 13 ≠ 0 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k464 hu a3 a4 a5
   let p1:=fun hu=>k259 hu a5
   let p2:=fun hu=>k399 hu a4 p1
   let p3:=fun hu=>k450 hu a3 p2 a4
   let p4:=fun hu=>k448 hu a5
   let p5:=nn (fun hu=>k91 p3 hu p4)
   let p6:=fun hu=>k246 hu p5
   let p7:=fun hu=>k468 hu a2 p0 p6 p2 a5
   let p8:=fun hu=>k138 hu p5
   let p9:=nn (fun hu=>k67 hu p8 a3)
   let p10:=fun hu=>k194 hu p9
   let p11:=fun hu=>k384 hu a0
   let p12:=fun hu=>k443 hu p0 a5
   let p13:=nn (fun hu=>k28 p11 p12 hu)
   let p14:=fun hu=>k341 hu p13
   let p15:=fun hu=>k358 hu
   let p16:=fun hu=>k120 hu a5
   let p17:=nn (fun hu=>k38 p15 hu p16)
   let p18:=fun hu=>k166 hu p17
   let p19:=nn (fun hu=>k414 hu p14 p0 p18)
   let p20:=fun hu=>k230 p19 hu
   let p21:=fun hu=>k398 hu p13 p18
   let p22:=nn (fun hu=>k81 p20 hu p21)
   let p23:=fun hu=>k337 hu p22
   let p24:=nn (fun hu=>k41 p10 p23 hu)
   let p25:=fun hu=>k292 p24 hu
   let p26:=fun hu=>k236 hu p9
   let p27:=fun hu=>k472 hu p25 p26 p6
   let p28:=fun hu=>k460 hu p7 p27 p21 p10 p6
   let p29:=fun hu=>k416 p24 hu p7 p12 p0 a1 p27 p18
   let p30:=nn (fun hu=>k43 p28 p29 hu)
   let p31:=fun hu=>k282 hu p30
   let p32:=fun hu=>k303 hu p19
   let p33:=nn (fun hu=>k382 a0 p7 p32 p31 hu a1 p29)
   k462 p31 p33 p28 a2 p6 p2 p1
  have k474:c 28 = 0 → c 33 ≠ 0 → c 3 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k280 hu a0
   let p1:=nn (fun hu=>k7 p0 hu a2)
   let p2:=fun hu=>k142 p1 hu
   let p3:=fun hu=>k354 a0 hu
   let p4:=nn (fun hu=>k88 p3 a3 hu)
   let p5:=fun hu=>k220 hu p4
   k60 a1 p2 p5
  have k475:c 35 ≠ 1 → c 13 ≠ 0 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k473 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k464 hu a2 a3 a4
   let p2:=fun hu=>k259 hu a4
   let p3:=fun hu=>k399 hu a3 p2
   let p4:=fun hu=>k450 hu a2 p3 a3
   let p5:=fun hu=>k448 hu a4
   let p6:=nn (fun hu=>k91 p4 hu p5)
   let p7:=fun hu=>k246 hu p6
   let p8:=fun hu=>k468 hu a1 p1 p7 p3 a4
   let p9:=fun hu=>k443 hu p1 a4
   let p10:=fun hu=>k102 hu p0
   let p11:=nn (fun hu=>k65 hu a0 p10)
   let p12:=fun hu=>k224 hu p11
   let p13:=fun hu=>k268 hu a4
   let p14:=nn (fun hu=>k45 p12 hu p13)
   let p15:=fun hu=>k346 p14 hu
   let p16:=fun hu=>k321 hu p11
   let p17:=fun hu=>k471 hu p8 a2 a3 a4
   let p18:=nn (fun hu=>k49 p16 p17 hu)
   let p19:=fun hu=>k123 p18 hu
   let p20:=nn (fun hu=>k52 hu p15 p19)
   let p21:=fun hu=>k227 p20 hu
   let p22:=fun hu=>k262 hu p18
   let p23:=fun hu=>k474 hu p21 p22 p7
   let p24:=fun hu=>k358 hu
   let p25:=fun hu=>k120 hu a4
   let p26:=nn (fun hu=>k38 p24 hu p25)
   let p27:=fun hu=>k166 hu p26
   let p28:=nn (fun hu=>k425 p8 p9 p1 a3 p14 p23 p21 hu a2 p27)
   let p29:=fun hu=>k138 hu p6
   let p30:=nn (fun hu=>k67 hu p29 a2)
   let p31:=fun hu=>k236 hu p30
   let p32:=nn (fun hu=>k472 p28 hu p31 p7)
   let p33:=fun hu=>k317 hu p32
   let p34:=nn (fun hu=>k37 hu p8 p33)
   let p35:=fun hu=>k312 hu p34
   let p36:=fun hu=>k239 p34 hu
   let p37:=fun hu=>k193 hu a4
   let p38:=nn (fun hu=>k469 p0 p35 p36 a0 hu p16 p8 p7 a2 a3 p37)
   let p39:=fun hu=>k203 p28 hu
   let p40:=nn (fun hu=>k88 p39 p7 hu)
   let p41:=nn (fun hu=>k456 p40 hu p23 p22)
   k142 p38 p41
  have k476:c 13 ≠ 0 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k475 hu a0 a1 a2 a3)
   let p1:=fun hu=>k243 p0 hu
   let p2:=fun hu=>k193 hu a3
   let p3:=nn (fun hu=>k86 hu p1 p2)
   let p4:=fun hu=>k206 hu p3
   let p5:=fun hu=>k464 hu a1 a2 a3
   let p6:=fun hu=>k443 hu p5 a3
   let p7:=nn (fun hu=>k28 p4 p6 hu)
   let p8:=fun hu=>k341 hu p7
   let p9:=fun hu=>k358 hu
   let p10:=fun hu=>k120 hu a3
   let p11:=nn (fun hu=>k38 p9 hu p10)
   let p12:=fun hu=>k166 hu p11
   let p13:=nn (fun hu=>k414 hu p8 p5 p12)
   let p14:=fun hu=>k303 hu p13
   let p15:=fun hu=>k322 hu p0
   let p16:=fun hu=>k259 hu a3
   let p17:=fun hu=>k399 hu a2 p16
   let p18:=fun hu=>k450 hu a1 p17 a2
   let p19:=fun hu=>k448 hu a3
   let p20:=nn (fun hu=>k91 p18 hu p19)
   let p21:=fun hu=>k246 hu p20
   let p22:=fun hu=>k468 hu a0 p5 p21 p17 a3
   let p23:=fun hu=>k138 hu p20
   let p24:=nn (fun hu=>k67 hu p23 a1)
   let p25:=fun hu=>k194 hu p24
   let p26:=fun hu=>k230 p13 hu
   let p27:=fun hu=>k398 hu p7 p12
   let p28:=nn (fun hu=>k81 p26 hu p27)
   let p29:=fun hu=>k337 hu p28
   let p30:=nn (fun hu=>k41 p25 p29 hu)
   let p31:=fun hu=>k292 p30 hu
   let p32:=fun hu=>k236 hu p24
   let p33:=fun hu=>k472 hu p31 p32 p21
   let p34:=fun hu=>k460 hu p22 p33 p27 p25 p21
   let p35:=fun hu=>k225 hu p0
   let p36:=fun hu=>k268 hu a3
   let p37:=nn (fun hu=>k45 hu p35 p36)
   let p38:=fun hu=>k345 p37 hu
   let p39:=fun hu=>k461 hu p34 a0 p38 p21 p17 p16
   let p40:=nn (fun hu=>k49 hu p15 p39)
   let p41:=nn (fun hu=>k462 hu p40 p34 a0 p21 p17 p16)
   let p42:=nn (fun hu=>k433 p41 hu p22 p27 a2 p34 p33 a1)
   let p43:=fun hu=>k294 hu p42
   let p44:=nn (fun hu=>k10 p14 p43 hu)
   let p45:=fun hu=>k297 hu p42
   let p46:=fun hu=>k411 hu p45 p31 p33
   let p47:=nn (fun hu=>k37 p46 p22 hu)
   k314 p44 p47
  have k477:c 28 ≠ 0 → c 17 ≠ 0 → c 23 ≠ 1 → c 29 = 1 → c 16 ≠ 1 → c 43 ≠ 2 → c 48 ≠ 1 → c 37 ≠ 2 → c 12 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k425 a2 a4 a5 a8 a3 a0 hu a1 a7 a9)
   let p1:=fun hu=>k218 p0 hu
   let p2:=fun hu=>k225 a3 hu
   let p3:=fun hu=>k419 hu a2 a4 a5 a8 p2 a1 a7 a9
   let p4:=nn (fun hu=>k43 a0 p3 hu)
   let p5:=fun hu=>k356 p4 hu
   k88 p1 a6 p5
  have k478:c 17 ≠ 0 → c 30 ≠ 1 → c 23 ≠ 1 → c 29 = 1 → c 16 ≠ 1 → c 43 ≠ 2 → c 27 ≠ 0 → c 48 ≠ 1 → c 37 ≠ 2 → c 12 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k346 a3 hu
   let p1:=fun hu=>k225 a3 hu
   let p2:=nn (fun hu=>k477 hu a0 a2 a3 a4 a5 a7 a8 a9 a10)
   let p3:=nn (fun hu=>k460 p2 a2 a0 hu a6 a7)
   let p4:=fun hu=>k398 p3 hu a10
   let p5:=nn (fun hu=>k28 hu a4 p4)
   let p6:=nn (fun hu=>k384 p5 hu)
   let p7:=fun hu=>k102 hu p6
   let p8:=nn (fun hu=>k65 hu p1 p7)
   let p9:=fun hu=>k321 hu p8
   let p10:=nn (fun hu=>k49 p9 a1 hu)
   let p11:=fun hu=>k123 p10 hu
   let p12:=nn (fun hu=>k52 hu p0 p11)
   let p13:=fun hu=>k262 hu p10
   let p14:=nn (fun hu=>k474 p2 hu p13 a7)
   k227 p12 p14
  have k479:c 23 ≠ 1 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k476 hu a1 a2 a3)
   let p1:=nn (fun hu=>k408 hu p0)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k268 hu a3
   let p4:=nn (fun hu=>k45 p2 hu p3)
   let p5:=fun hu=>k346 p4 hu
   let p6:=fun hu=>k225 p4 hu
   let p7:=fun hu=>k464 hu a1 a2 a3
   let p8:=fun hu=>k443 hu p7 a3
   let p9:=fun hu=>k471 hu a0 a1 a2 a3
   let p10:=fun hu=>k259 hu a3
   let p11:=fun hu=>k399 hu a2 p10
   let p12:=fun hu=>k450 hu a1 p11 a2
   let p13:=fun hu=>k448 hu a3
   let p14:=nn (fun hu=>k91 p12 hu p13)
   let p15:=fun hu=>k138 hu p14
   let p16:=nn (fun hu=>k67 hu p15 a1)
   let p17:=fun hu=>k194 hu p16
   let p18:=fun hu=>k246 hu p14
   let p19:=fun hu=>k358 hu
   let p20:=fun hu=>k120 hu a3
   let p21:=nn (fun hu=>k38 p19 hu p20)
   let p22:=fun hu=>k166 hu p21
   let p23:=nn (fun hu=>k478 hu p9 a0 p4 p8 p7 p17 p18 a1 a2 p22)
   let p24:=fun hu=>k203 p23 hu
   let p25:=nn (fun hu=>k88 p24 p18 hu)
   let p26:=fun hu=>k220 hu p25
   let p27:=nn (fun hu=>k465 hu p26 p9 p7 a3)
   let p28:=fun hu=>k300 hu p27
   let p29:=fun hu=>k230 p27 hu
   let p30:=fun hu=>k236 hu p16
   let p31:=nn (fun hu=>k472 p23 hu p30 p18)
   let p32:=fun hu=>k292 hu p31
   let p33:=nn (fun hu=>k41 p17 hu p32)
   let p34:=fun hu=>k337 p33 hu
   let p35:=nn (fun hu=>k81 p29 p34 hu)
   let p36:=fun hu=>k105 hu p35
   let p37:=fun hu=>k366 hu p28 p36
   let p38:=nn (fun hu=>k28 hu p8 p37)
   let p39:=nn (fun hu=>k384 p38 hu)
   let p40:=fun hu=>k102 hu p39
   let p41:=nn (fun hu=>k65 hu p6 p40)
   let p42:=fun hu=>k321 hu p41
   let p43:=nn (fun hu=>k49 p42 p9 hu)
   let p44:=fun hu=>k123 p43 hu
   let p45:=nn (fun hu=>k52 hu p5 p44)
   let p46:=fun hu=>k303 hu p27
   let p47:=fun hu=>k193 hu a3
   let p48:=nn (fun hu=>k469 p39 p46 p29 p6 hu p42 a0 p18 a1 a2 p47)
   let p49:=fun hu=>k142 p48 hu
   let p50:=fun hu=>k8 p48 hu
   let p51:=nn (fun hu=>k456 p25 p49 hu p50)
   let p52:=nn (fun hu=>k474 p51 hu p50 p18)
   k227 p45 p52
  have k480:c 30 = 1 → c 5 ≠ 1 → c 45 ≠ 1 → c 35 ≠ 1 → c 16 ≠ 1 → c 43 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k261 hu a0
   let p1:=nn (fun hu=>k417 hu p0 a4 a5 a3 a6)
   let p2:=fun hu=>k303 hu p1
   let p3:=fun hu=>k300 hu p1
   let p4:=fun hu=>k230 p1 hu
   let p5:=nn (fun hu=>k81 p4 a2 hu)
   let p6:=fun hu=>k105 hu p5
   let p7:=fun hu=>k366 hu p3 p6
   let p8:=nn (fun hu=>k28 hu a4 p7)
   let p9:=nn (fun hu=>k384 p8 hu)
   let p10:=nn (fun hu=>k420 a1 p2 hu p9)
   let p11:=fun hu=>k50 hu a0
   let p12:=fun hu=>k289 hu p9
   k418 p10 p11 p12 p0
  have k481:c 37 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k464 hu a0 a1 a2
   let p2:=fun hu=>k443 hu p1 a2
   let p3:=nn (fun hu=>k479 hu a0 a1 a2)
   let p4:=fun hu=>k313 hu p3
   let p5:=fun hu=>k240 p3 hu
   let p6:=fun hu=>k152 hu p3
   let p7:=nn (fun hu=>k476 hu a0 a1 a2)
   let p8:=nn (fun hu=>k408 hu p7)
   let p9:=fun hu=>k171 p8 hu
   let p10:=fun hu=>k268 hu a2
   let p11:=nn (fun hu=>k45 p9 hu p10)
   let p12:=fun hu=>k225 p11 hu
   let p13:=fun hu=>k358 hu
   let p14:=fun hu=>k120 hu a2
   let p15:=nn (fun hu=>k38 p13 hu p14)
   let p16:=fun hu=>k166 hu p15
   let p17:=fun hu=>k480 hu p4 p5 p12 p2 p1 p16
   let p18:=nn (fun hu=>k466 hu p17 p3 p1 a2)
   let p19:=fun hu=>k62 hu p18
   let p20:=fun hu=>k143 hu p18
   let p21:=fun hu=>k259 hu a2
   let p22:=fun hu=>k399 hu a1 p21
   let p23:=fun hu=>k450 hu a0 p22 a1
   let p24:=fun hu=>k448 hu a2
   let p25:=nn (fun hu=>k91 p23 hu p24)
   let p26:=fun hu=>k246 hu p25
   let p27:=fun hu=>k474 hu p19 p20 p26
   let p28:=fun hu=>k426 hu p4 p5 p6 p2 p12 p27 p16
   let p29:=nn (fun hu=>k414 p28 hu p1 p16)
   let p30:=fun hu=>k341 p29 hu
   let p31:=nn (fun hu=>k28 hu p2 p30)
   let p32:=nn (fun hu=>k384 p31 hu)
   let p33:=fun hu=>k186 hu p32
   let p34:=nn (fun hu=>k34 p0 hu p33)
   let p35:=nn (fun hu=>k417 p28 hu p2 p1 p12 p16)
   let p36:=fun hu=>k281 p35 hu
   let p37:=nn (fun hu=>k43 p27 p36 hu)
   let p38:=fun hu=>k329 hu p37
   let p39:=nn (fun hu=>k13 hu p6 p38)
   let p40:=fun hu=>k296 p39 hu
   let p41:=fun hu=>k346 p11 hu
   let p42:=fun hu=>k429 hu p20 p41 p19
   let p43:=nn (fun hu=>k49 p42 p17 hu)
   let p44:=fun hu=>k146 hu p43
   let p45:=fun hu=>k393 hu p40 p4 p44
   let p46:=fun hu=>k360 hu
   let p47:=nn (fun hu=>k76 p28 hu p1)
   let p48:=fun hu=>k215 hu p47
   let p49:=nn (fun hu=>k23 p46 p48 hu)
   let p50:=fun hu=>k250 p49 hu
   let p51:=nn (fun hu=>k80 p45 hu p50)
   k278 p34 p51
  have k482:c 48 = 1 → c 0 ≠ 0 → c 15 ≠ 1 → c 34 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k307 hu a0
   let p1:=fun hu=>k246 a0 hu
   let p2:=nn (fun hu=>k91 hu p1 a4)
   let p3:=fun hu=>k269 hu p2
   let p4:=nn (fun hu=>k63 p3 a3 hu)
   let p5:=fun hu=>k344 hu p4
   let p6:=nn (fun hu=>k32 hu p0 p5)
   let p7:=fun hu=>k324 hu p6
   let p8:=fun hu=>k133 hu a0
   let p9:=nn (fun hu=>k2 a1 p8 hu)
   let p10:=fun hu=>k277 p9 hu
   let p11:=nn (fun hu=>k21 p7 hu p10)
   let p12:=fun hu=>k183 p11 hu
   let p13:=fun hu=>k436 hu p12 p7
   let p14:=nn (fun hu=>k24 p13 a2 hu)
   let p15:=fun hu=>k256 p14 hu
   let p16:=nn (fun hu=>k36 hu p12 p15)
   let p17:=fun hu=>k402 hu p16
   let p18:=fun hu=>k335 p14 hu
   let p19:=nn (fun hu=>k85 hu p17 p18)
   let p20:=fun hu=>k188 hu p19
   let p21:=fun hu=>k157 hu p16
   let p22:=fun hu=>k320 hu p14
   let p23:=nn (fun hu=>k9 p21 hu p22)
   let p24:=fun hu=>k273 p23 hu
   let p25:=fun hu=>k114 hu p16
   let p26:=fun hu=>k164 hu p11
   let p27:=nn (fun hu=>k18 p25 p26 hu)
   let p28:=fun hu=>k113 p27 hu
   k71 p20 p24 p28
  have k483:c 29 = 1 → c 23 = 1 → c 43 ≠ 2 → c 34 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k443 hu a2 a4
   let p2:=fun hu=>k313 hu a1
   let p3:=fun hu=>k240 a1 hu
   let p4:=fun hu=>k152 hu a1
   let p5:=fun hu=>k225 a0 hu
   let p6:=fun hu=>k346 a0 hu
   let p7:=fun hu=>k358 hu
   let p8:=fun hu=>k120 hu a4
   let p9:=nn (fun hu=>k38 p7 hu p8)
   let p10:=fun hu=>k166 hu p9
   let p11:=fun hu=>k480 hu p2 p3 p5 p1 a2 p10
   let p12:=nn (fun hu=>k466 hu p11 a1 a2 a4)
   let p13:=fun hu=>k229 hu p12
   let p14:=nn (fun hu=>k52 hu p6 p13)
   let p15:=fun hu=>k348 hu p14
   let p16:=fun hu=>k172 hu a0
   let p17:=fun hu=>k448 hu a4
   let p18:=fun hu=>k482 hu p15 p16 a3 p17
   let p19:=fun hu=>k220 p12 hu
   let p20:=nn (fun hu=>k88 hu p18 p19)
   let p21:=fun hu=>k354 hu p20
   let p22:=fun hu=>k426 hu p2 p3 p4 p1 p5 p21 p10
   let p23:=nn (fun hu=>k414 p22 hu a2 p10)
   let p24:=fun hu=>k341 p23 hu
   let p25:=nn (fun hu=>k28 hu p1 p24)
   let p26:=nn (fun hu=>k384 p25 hu)
   let p27:=fun hu=>k186 hu p26
   let p28:=nn (fun hu=>k34 p0 hu p27)
   let p29:=nn (fun hu=>k417 p22 hu p1 a2 p5 p10)
   let p30:=fun hu=>k281 p29 hu
   let p31:=nn (fun hu=>k43 p21 p30 hu)
   let p32:=fun hu=>k329 hu p31
   let p33:=nn (fun hu=>k13 hu p4 p32)
   let p34:=fun hu=>k296 p33 hu
   let p35:=fun hu=>k143 hu p12
   let p36:=fun hu=>k62 hu p12
   let p37:=fun hu=>k429 hu p35 p6 p36
   let p38:=nn (fun hu=>k49 p37 p11 hu)
   let p39:=fun hu=>k146 hu p38
   let p40:=fun hu=>k393 hu p34 p2 p39
   let p41:=fun hu=>k360 hu
   let p42:=nn (fun hu=>k76 p22 hu a2)
   let p43:=fun hu=>k215 hu p42
   let p44:=nn (fun hu=>k23 p41 p43 hu)
   let p45:=fun hu=>k250 p44 hu
   let p46:=nn (fun hu=>k80 p40 hu p45)
   k278 p28 p46
  have k484:c 16 = 2 → c 45 ≠ 1 → c 43 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k341 hu a0
   let p1:=nn (fun hu=>k414 hu p0 a2 a3)
   let p2:=fun hu=>k398 hu a0 a3
   let p3:=nn (fun hu=>k81 hu a1 p2)
   k230 p1 p3
  have k485:c 23 = 1 → c 43 ≠ 2 → c 34 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k483 hu a0 a1 a2 a3
   let p1:=fun hu=>k268 hu a3
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k224 p2 hu
   let p4:=fun hu=>k443 hu a1 a3
   let p5:=fun hu=>k240 a0 hu
   let p6:=fun hu=>k358 hu
   let p7:=fun hu=>k120 hu a3
   let p8:=nn (fun hu=>k38 p6 hu p7)
   let p9:=fun hu=>k166 hu p8
   let p10:=fun hu=>k484 hu p5 a1 p9
   let p11:=nn (fun hu=>k28 hu p4 p10)
   let p12:=fun hu=>k206 p11 hu
   let p13:=fun hu=>k193 hu a3
   let p14:=nn (fun hu=>k86 p12 hu p13)
   let p15:=fun hu=>k243 hu p14
   let p16:=nn (fun hu=>k384 p11 hu)
   let p17:=fun hu=>k102 hu p16
   k65 p3 p15 p17
  have k486:c 48 = 1 → c 45 ≠ 0 → c 16 = 0 → c 34 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k384 a2 hu)
   let p1:=fun hu=>k206 a2 hu
   let p2:=fun hu=>k193 hu a4
   let p3:=nn (fun hu=>k86 p1 hu p2)
   let p4:=fun hu=>k243 hu p3
   let p5:=fun hu=>k268 hu a4
   let p6:=nn (fun hu=>k396 p0 a1 hu p4 a0 p5)
   let p7:=fun hu=>k348 hu p6
   let p8:=fun hu=>k409 a0 hu a4
   let p9:=nn (fun hu=>k482 a0 p7 hu a3 p8)
   let p10:=fun hu=>k102 hu p0
   let p11:=nn (fun hu=>k65 hu p4 p10)
   let p12:=fun hu=>k224 hu p11
   let p13:=nn (fun hu=>k45 p12 hu p5)
   k172 p9 p13
  have k487:c 3 = 2 → c 5 ≠ 0 → c 30 ≠ 0 → c 41 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k289 hu a3
   let p1:=fun hu=>k8 hu a0
   let p2:=fun hu=>k418 hu a2 p0 p1
   let p3:=nn (fun hu=>k420 hu a1 p2 a3)
   let p4:=fun hu=>k176 a0 hu
   let p5:=nn (fun hu=>k72 p2 hu p4)
   k294 p3 p5
  have k488:c 6 = 1 → c 28 ≠ 0 → c 48 ≠ 1 → c 38 ≠ 0 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k328 a0 hu
   let p1:=nn (fun hu=>k43 a1 p0 hu)
   let p2:=fun hu=>k356 p1 hu
   let p3:=nn (fun hu=>k88 hu a2 p2)
   let p4:=fun hu=>k197 hu p3
   let p5:=nn (fun hu=>k56 p4 hu a4)
   let p6:=fun hu=>k285 p5 hu
   let p7:=fun hu=>k203 hu p3
   let p8:=fun hu=>k264 a0 hu
   let p9:=nn (fun hu=>k30 p7 p8 hu)
   let p10:=fun hu=>k235 p9 hu
   k68 a3 p6 p10
  have k489:c 28 ≠ 0 → c 48 ≠ 1 → c 38 ≠ 0 → c 6 ≠ 0 → c 43 = 0 → c 45 ≠ 1 → c 30 ≠ 0 → c 35 ≠ 1 → c 9 ≠ 2 → c 16 ≠ 1 → c 32 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k488 hu a0 a1 a2 a10
   let p1:=nn (fun hu=>k13 a3 p0 hu)
   let p2:=fun hu=>k329 p1 hu
   let p3:=nn (fun hu=>k43 a0 hu p2)
   let p4:=fun hu=>k281 hu p3
   let p5:=fun hu=>k418 hu a6 a8 p4
   let p6:=nn (fun hu=>k426 a4 hu a5 p0 a9 a7 a0 a11)
   let p7:=fun hu=>k294 p6 hu
   let p8:=fun hu=>k298 p1 hu
   k72 p5 p7 p8
  have k490:c 43 = 0 → c 45 ≠ 1 → c 16 = 0 → c 43 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k206 a2 hu
   let p1:=fun hu=>k193 hu a5
   let p2:=nn (fun hu=>k86 p0 hu p1)
   let p3:=fun hu=>k243 hu p2
   let p4:=nn (fun hu=>k384 a2 hu)
   let p5:=fun hu=>k102 hu p4
   let p6:=nn (fun hu=>k65 hu p3 p5)
   let p7:=fun hu=>k321 hu p6
   let p8:=fun hu=>k230 a0 hu
   let p9:=fun hu=>k259 hu a5
   let p10:=fun hu=>k399 hu a4 p9
   let p11:=fun hu=>k486 hu p8 a2 p10 a5
   let p12:=fun hu=>k485 hu a3 p10 a5
   let p13:=nn (fun hu=>k81 p8 a1 hu)
   let p14:=fun hu=>k241 hu p13
   let p15:=nn (fun hu=>k37 hu p12 p14)
   let p16:=fun hu=>k315 p15 hu
   let p17:=fun hu=>k151 hu p15
   let p18:=fun hu=>k289 hu p4
   let p19:=fun hu=>k29 a2 hu
   let p20:=nn (fun hu=>k481 hu a4 a5)
   let p21:=fun hu=>k238 hu p20
   let p22:=fun hu=>k358 hu
   let p23:=fun hu=>k120 hu a5
   let p24:=nn (fun hu=>k38 p22 hu p23)
   let p25:=fun hu=>k166 hu p24
   let p26:=nn (fun hu=>k489 hu p11 p16 p17 a0 a1 p7 p3 p18 p19 p21 p25)
   let p27:=fun hu=>k280 hu p26
   let p28:=fun hu=>k303 hu a0
   let p29:=fun hu=>k487 hu p28 p7 p4
   let p30:=nn (fun hu=>k7 p27 hu p29)
   let p31:=fun hu=>k261 p30 hu
   let p32:=nn (fun hu=>k49 p7 p31 hu)
   let p33:=nn (fun hu=>k474 p26 hu p29 p11)
   let p34:=fun hu=>k227 hu p33
   let p35:=fun hu=>k224 hu p6
   let p36:=fun hu=>k268 hu a5
   let p37:=nn (fun hu=>k45 p35 hu p36)
   let p38:=fun hu=>k346 p37 hu
   let p39:=nn (fun hu=>k52 p34 p38 hu)
   k123 p32 p39
  have k491:c 43 ≠ 0 → c 16 = 0 → c 43 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k359 hu
   let p1:=nn (fun hu=>k384 a1 hu)
   let p2:=fun hu=>k186 hu p1
   let p3:=nn (fun hu=>k34 p0 hu p2)
   let p4:=fun hu=>k278 p3 hu
   let p5:=fun hu=>k360 hu
   let p6:=nn (fun hu=>k76 a0 hu a2)
   let p7:=fun hu=>k215 hu p6
   let p8:=nn (fun hu=>k23 p5 p7 hu)
   let p9:=fun hu=>k250 p8 hu
   let p10:=nn (fun hu=>k80 hu p4 p9)
   let p11:=fun hu=>k304 hu p6
   let p12:=fun hu=>k289 hu p1
   let p13:=nn (fun hu=>k393 p10 hu p11 p12)
   let p14:=fun hu=>k296 hu p13
   let p15:=fun hu=>k206 a1 hu
   let p16:=fun hu=>k193 hu a4
   let p17:=nn (fun hu=>k86 p15 hu p16)
   let p18:=fun hu=>k243 hu p17
   let p19:=fun hu=>k102 hu p1
   let p20:=nn (fun hu=>k65 hu p18 p19)
   let p21:=fun hu=>k224 hu p20
   let p22:=fun hu=>k268 hu a4
   let p23:=nn (fun hu=>k45 p21 hu p22)
   let p24:=fun hu=>k346 p23 hu
   let p25:=fun hu=>k321 hu p20
   let p26:=fun hu=>k231 p6 hu
   let p27:=fun hu=>k29 a1 hu
   let p28:=fun hu=>k358 hu
   let p29:=fun hu=>k120 hu a4
   let p30:=nn (fun hu=>k38 p28 hu p29)
   let p31:=fun hu=>k166 hu p30
   let p32:=fun hu=>k480 hu p11 p26 p18 p27 a2 p31
   let p33:=nn (fun hu=>k49 p25 p32 hu)
   let p34:=fun hu=>k123 p33 hu
   let p35:=nn (fun hu=>k52 hu p24 p34)
   let p36:=fun hu=>k348 hu p35
   let p37:=fun hu=>k172 hu p23
   let p38:=fun hu=>k259 hu a4
   let p39:=fun hu=>k399 hu a3 p38
   let p40:=fun hu=>k448 hu a4
   let p41:=fun hu=>k482 hu p36 p37 p39 p40
   let p42:=nn (fun hu=>k465 a0 hu p32 a2 a4)
   let p43:=fun hu=>k220 p42 hu
   let p44:=nn (fun hu=>k88 hu p41 p43)
   let p45:=fun hu=>k354 hu p44
   let p46:=fun hu=>k485 hu a2 p39 a4
   let p47:=fun hu=>k154 hu p10
   let p48:=nn (fun hu=>k10 p47 p11 hu)
   let p49:=fun hu=>k314 p48 hu
   let p50:=nn (fun hu=>k37 hu p46 p49)
   let p51:=fun hu=>k315 p50 hu
   let p52:=nn (fun hu=>k481 hu a3 a4)
   let p53:=fun hu=>k238 hu p52
   let p54:=fun hu=>k488 hu p45 p41 p51 p53
   let p55:=nn (fun hu=>k13 p14 p54 hu)
   let p56:=nn (fun hu=>k417 a0 hu p27 a2 p18 p31)
   let p57:=fun hu=>k281 p56 hu
   let p58:=nn (fun hu=>k43 p45 p57 hu)
   k329 p55 p58
  have k492:c 6 = 2 → c 28 ≠ 0 → c 5 ≠ 0 → c 30 ≠ 0 → c 41 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k289 hu a4
   let p1:=fun hu=>k329 a0 hu
   let p2:=nn (fun hu=>k43 a1 hu p1)
   let p3:=fun hu=>k281 hu p2
   let p4:=fun hu=>k418 hu a3 p0 p3
   let p5:=nn (fun hu=>k420 hu a2 p4 a4)
   let p6:=fun hu=>k298 a0 hu
   let p7:=nn (fun hu=>k72 p4 hu p6)
   k294 p5 p7
  have k493:c 6 = 0 → c 38 ≠ 0 → c 48 ≠ 1 → c 23 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=nn (fun hu=>k37 p0 a3 hu)
   let p2:=fun hu=>k317 p1 hu
   let p3:=nn (fun hu=>k68 a1 hu p2)
   let p4:=fun hu=>k285 hu p3
   let p5:=nn (fun hu=>k56 hu p4 a4)
   let p6:=fun hu=>k197 p5 hu
   let p7:=fun hu=>k263 a0 hu
   let p8:=fun hu=>k234 hu p3
   let p9:=nn (fun hu=>k30 p7 p8 hu)
   let p10:=fun hu=>k205 p9 hu
   k88 p6 a2 p10
  have k494:c 28 = 0 → c 3 ≠ 2 → c 48 ≠ 1 → c 31 ≠ 1 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k280 hu a0
   let p1:=nn (fun hu=>k7 p0 hu a1)
   let p2:=fun hu=>k261 p1 hu
   let p3:=nn (fun hu=>k49 a4 p2 hu)
   let p4:=nn (fun hu=>k474 a0 hu a1 a2)
   let p5:=fun hu=>k227 hu p4
   let p6:=nn (fun hu=>k52 p5 a3 hu)
   k123 p3 p6
  have k495:c 16 = 0 → c 43 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k491 hu a0 a1 a2 a3)
   let p1:=nn (fun hu=>k490 p0 hu a0 a1 a2 a3)
   let p2:=fun hu=>k337 hu p1
   let p3:=nn (fun hu=>k481 hu a2 a3)
   let p4:=fun hu=>k196 hu p3
   let p5:=nn (fun hu=>k41 hu p2 p4)
   let p6:=fun hu=>k290 p5 hu
   let p7:=fun hu=>k230 p0 hu
   let p8:=fun hu=>k259 hu a3
   let p9:=fun hu=>k399 hu a2 p8
   let p10:=fun hu=>k486 hu p7 a0 p9 a3
   let p11:=fun hu=>k485 hu a1 p9 a3
   let p12:=fun hu=>k238 hu p3
   let p13:=fun hu=>k493 hu p6 p10 p11 p12
   let p14:=fun hu=>k303 hu p0
   let p15:=fun hu=>k206 a0 hu
   let p16:=fun hu=>k193 hu a3
   let p17:=nn (fun hu=>k86 p15 hu p16)
   let p18:=fun hu=>k243 hu p17
   let p19:=nn (fun hu=>k384 a0 hu)
   let p20:=fun hu=>k102 hu p19
   let p21:=nn (fun hu=>k65 hu p18 p20)
   let p22:=fun hu=>k321 hu p21
   let p23:=fun hu=>k487 hu p14 p22 p19
   let p24:=fun hu=>k224 hu p21
   let p25:=fun hu=>k268 hu a3
   let p26:=nn (fun hu=>k45 p24 hu p25)
   let p27:=fun hu=>k346 p26 hu
   let p28:=fun hu=>k494 hu p23 p10 p27 p22
   let p29:=fun hu=>k488 hu p28 p10 p6 p12
   let p30:=fun hu=>k492 hu p28 p14 p22 p19
   k13 p13 p29 p30
  have k496:c 43 ≠ 2 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k495 hu a0 a1 a2
   let p1:=fun hu=>k443 hu a0 a2
   let p2:=nn (fun hu=>k28 p0 p1 hu)
   let p3:=fun hu=>k358 hu
   let p4:=fun hu=>k120 hu a2
   let p5:=nn (fun hu=>k38 p3 hu p4)
   let p6:=fun hu=>k166 hu p5
   let p7:=nn (fun hu=>k484 p2 hu a0 p6)
   let p8:=fun hu=>k337 hu p7
   let p9:=nn (fun hu=>k481 hu a1 a2)
   let p10:=fun hu=>k196 hu p9
   let p11:=nn (fun hu=>k41 hu p8 p10)
   let p12:=fun hu=>k117 hu p11
   let p13:=fun hu=>k362 hu
   let p14:=fun hu=>k341 hu p2
   let p15:=nn (fun hu=>k414 hu p14 a0 p6)
   let p16:=fun hu=>k300 hu p15
   let p17:=nn (fun hu=>k366 p2 p16 hu)
   let p18:=fun hu=>k136 p17 hu
   k15 p12 p13 p18
  have k497:c 27 = 0 → c 16 ≠ 0 → c 43 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k336 a0 hu
   let p1:=fun hu=>k232 a2 hu
   let p2:=nn (fun hu=>k81 p0 hu p1)
   let p3:=fun hu=>k104 hu p2
   let p4:=fun hu=>k117 hu a0
   let p5:=fun hu=>k362 hu
   let p6:=nn (fun hu=>k15 p4 p5 hu)
   let p7:=fun hu=>k136 hu p6
   let p8:=nn (fun hu=>k4 hu p3 p7)
   let p9:=fun hu=>k251 p8 hu
   let p10:=fun hu=>k302 hu a2
   let p11:=nn (fun hu=>k19 p9 hu p10)
   let p12:=fun hu=>k366 hu p9 p7
   let p13:=nn (fun hu=>k28 a1 hu p12)
   k340 p11 p13
  have k498:c 30 ≠ 0 → c 41 ≠ 2 → c 3 ≠ 2 → c 28 ≠ 0 → c 48 ≠ 1 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k496 hu a5 a6)
   let p1:=nn (fun hu=>k449 a0 a1 a2 hu p0)
   let p2:=fun hu=>k322 hu p1
   let p3:=nn (fun hu=>k49 a0 p2 hu)
   let p4:=fun hu=>k225 hu p1
   let p5:=fun hu=>k268 hu a6
   let p6:=nn (fun hu=>k45 hu p4 p5)
   let p7:=fun hu=>k171 hu p6
   let p8:=fun hu=>k408 p7 hu
   let p9:=fun hu=>k345 p6 hu
   let p10:=fun hu=>k259 hu a6
   let p11:=fun hu=>k399 hu a5 p10
   k461 p3 a3 p8 p9 a4 p11 p10
  have k499:c 30 = 0 → c 3 ≠ 2 → c 28 ≠ 0 → c 48 ≠ 1 → c 34 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k259 hu a5
   let p1:=nn (fun hu=>k462 a1 a0 a2 hu a3 a4 p0)
   let p2:=nn (fun hu=>k408 hu p1)
   let p3:=fun hu=>k171 p2 hu
   let p4:=fun hu=>k268 hu a5
   let p5:=nn (fun hu=>k45 p3 hu p4)
   let p6:=fun hu=>k260 hu a0
   let p7:=nn (fun hu=>k7 p6 hu a1)
   let p8:=fun hu=>k142 p7 hu
   let p9:=fun hu=>k456 hu p8 a2 a1
   let p10:=nn (fun hu=>k88 hu a3 p9)
   let p11:=fun hu=>k218 hu p10
   let p12:=nn (fun hu=>k429 a0 a1 hu p11)
   k346 p5 p12
  have k500:c 3 ≠ 2 → c 28 ≠ 0 → c 48 ≠ 1 → c 16 ≠ 0 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k259 hu a5
   let p1:=fun hu=>k399 hu a4 p0
   let p2:=fun hu=>k499 hu a0 a1 a2 p1 a5
   let p3:=nn (fun hu=>k498 p2 hu a0 a1 a2 a4 a5)
   let p4:=fun hu=>k193 hu a5
   let p5:=nn (fun hu=>k430 p3 a3 hu p4)
   let p6:=fun hu=>k322 hu p5
   let p7:=nn (fun hu=>k49 p2 p6 hu)
   let p8:=fun hu=>k225 hu p5
   let p9:=fun hu=>k268 hu a5
   let p10:=nn (fun hu=>k45 hu p8 p9)
   let p11:=fun hu=>k171 hu p10
   let p12:=fun hu=>k408 p11 hu
   let p13:=fun hu=>k345 p10 hu
   k461 p7 a1 p12 p13 a2 p1 p0
  have k501:c 28 ≠ 0 → c 6 ≠ 2 → c 48 ≠ 1 → c 41 ≠ 1 → c 16 ≠ 0 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k500 hu a0 a2 a4 a5 a6)
   let p1:=fun hu=>k282 p0 hu
   let p2:=nn (fun hu=>k43 a0 hu p1)
   let p3:=fun hu=>k328 hu p2
   let p4:=nn (fun hu=>k13 hu p3 a1)
   let p5:=fun hu=>k296 p4 hu
   let p6:=fun hu=>k176 p0 hu
   let p7:=nn (fun hu=>k72 p5 hu p6)
   let p8:=fun hu=>k294 hu p7
   let p9:=nn (fun hu=>k496 hu a5 a6)
   let p10:=fun hu=>k305 hu p9
   let p11:=nn (fun hu=>k10 hu p8 p10)
   let p12:=fun hu=>k360 hu
   let p13:=fun hu=>k216 hu p9
   let p14:=nn (fun hu=>k23 p12 hu p13)
   let p15:=fun hu=>k249 p14 hu
   let p16:=nn (fun hu=>k440 p11 p15 p6 hu)
   let p17:=fun hu=>k287 p16 hu
   let p18:=nn (fun hu=>k73 p17 a3 hu)
   let p19:=fun hu=>k144 p16 hu
   let p20:=fun hu=>k262 p0 hu
   let p21:=nn (fun hu=>k49 p19 hu p20)
   let p22:=fun hu=>k322 p21 hu
   let p23:=fun hu=>k193 hu a6
   k430 p18 a4 p22 p23
  have k502:c 6 ≠ 2 → c 48 ≠ 1 → c 41 ≠ 1 → c 16 ≠ 0 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k496 hu a4 a5)
   let p1:=fun hu=>k497 hu a3 p0
   let p2:=nn (fun hu=>k481 hu a4 a5)
   let p3:=fun hu=>k196 hu p2
   let p4:=nn (fun hu=>k41 p1 hu p3)
   let p5:=fun hu=>k337 p4 hu
   let p6:=fun hu=>k232 p0 hu
   let p7:=nn (fun hu=>k81 hu p5 p6)
   let p8:=fun hu=>k239 hu p7
   let p9:=nn (fun hu=>k501 hu a0 a1 a2 a3 a4 a5)
   let p10:=fun hu=>k327 hu p9
   let p11:=nn (fun hu=>k13 p10 hu a0)
   let p12:=fun hu=>k152 p11 hu
   let p13:=nn (fun hu=>k37 p8 p12 hu)
   let p14:=nn (fun hu=>k460 p9 p12 hu p6 p1 a1)
   let p15:=fun hu=>k233 p14 hu
   let p16:=fun hu=>k291 p4 hu
   let p17:=nn (fun hu=>k68 p15 p16 hu)
   k317 p13 p17
  have k503:c 48 ≠ 1 → c 41 ≠ 1 → c 16 ≠ 0 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k496 hu a3 a4)
   let p1:=fun hu=>k497 hu a2 p0
   let p2:=nn (fun hu=>k481 hu a3 a4)
   let p3:=fun hu=>k196 hu p2
   let p4:=nn (fun hu=>k41 p1 hu p3)
   let p5:=fun hu=>k337 p4 hu
   let p6:=fun hu=>k232 p0 hu
   let p7:=nn (fun hu=>k81 hu p5 p6)
   let p8:=fun hu=>k239 hu p7
   let p9:=nn (fun hu=>k502 hu a0 a1 a2 a3 a4)
   let p10:=fun hu=>k153 p9 hu
   let p11:=nn (fun hu=>k37 p8 hu p10)
   let p12:=fun hu=>k313 hu p11
   let p13:=fun hu=>k305 hu p0
   let p14:=nn (fun hu=>k10 hu p12 p13)
   let p15:=fun hu=>k360 hu
   let p16:=fun hu=>k216 hu p0
   let p17:=nn (fun hu=>k23 p15 hu p16)
   let p18:=fun hu=>k249 p17 hu
   let p19:=fun hu=>k298 p9 hu
   let p20:=nn (fun hu=>k440 p14 p18 p19 hu)
   let p21:=fun hu=>k287 p20 hu
   let p22:=nn (fun hu=>k73 p21 a1 hu)
   let p23:=fun hu=>k193 hu a4
   let p24:=nn (fun hu=>k430 p22 a2 hu p23)
   let p25:=fun hu=>k225 hu p24
   let p26:=fun hu=>k268 hu a4
   let p27:=nn (fun hu=>k45 hu p25 p26)
   let p28:=fun hu=>k171 hu p27
   let p29:=fun hu=>k408 p28 hu
   let p30:=fun hu=>k345 p27 hu
   let p31:=fun hu=>k322 hu p24
   let p32:=fun hu=>k259 hu a4
   let p33:=fun hu=>k399 hu a3 p32
   k459 p11 p29 p30 p31 p0 a0 p33 p32
  have k504:c 41 ≠ 1 → c 16 ≠ 0 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k496 hu a2 a3)
   let p1:=fun hu=>k497 hu a1 p0
   let p2:=nn (fun hu=>k481 hu a2 a3)
   let p3:=fun hu=>k196 hu p2
   let p4:=nn (fun hu=>k41 p1 hu p3)
   let p5:=fun hu=>k337 p4 hu
   let p6:=fun hu=>k232 p0 hu
   let p7:=nn (fun hu=>k81 hu p5 p6)
   let p8:=fun hu=>k239 hu p7
   let p9:=nn (fun hu=>k503 hu a0 a1 a2 a3)
   let p10:=fun hu=>k198 hu p9
   let p11:=fun hu=>k238 hu p2
   let p12:=nn (fun hu=>k56 hu p10 p11)
   let p13:=fun hu=>k284 p12 hu
   let p14:=fun hu=>k291 p4 hu
   let p15:=nn (fun hu=>k68 p13 p14 hu)
   let p16:=fun hu=>k317 hu p15
   let p17:=nn (fun hu=>k37 p8 hu p16)
   let p18:=fun hu=>k313 hu p17
   let p19:=fun hu=>k305 hu p0
   let p20:=nn (fun hu=>k10 hu p18 p19)
   let p21:=fun hu=>k360 hu
   let p22:=fun hu=>k216 hu p0
   let p23:=nn (fun hu=>k23 p21 hu p22)
   let p24:=fun hu=>k249 p23 hu
   let p25:=fun hu=>k204 hu p9
   let p26:=fun hu=>k235 hu p15
   let p27:=nn (fun hu=>k30 hu p25 p26)
   let p28:=fun hu=>k263 hu p27
   let p29:=fun hu=>k152 hu p17
   let p30:=nn (fun hu=>k13 p28 p29 hu)
   let p31:=fun hu=>k298 p30 hu
   let p32:=nn (fun hu=>k440 p20 p24 p31 hu)
   let p33:=fun hu=>k144 p32 hu
   let p34:=fun hu=>k355 hu p9
   let p35:=fun hu=>k381 hu p28 p31 p34
   let p36:=fun hu=>k293 p20 hu
   let p37:=nn (fun hu=>k72 p36 hu p31)
   let p38:=fun hu=>k175 hu p37
   let p39:=nn (fun hu=>k7 p35 p38 hu)
   let p40:=fun hu=>k262 p39 hu
   let p41:=nn (fun hu=>k49 p33 hu p40)
   let p42:=fun hu=>k287 p32 hu
   let p43:=nn (fun hu=>k73 p42 a0 hu)
   let p44:=fun hu=>k193 hu a3
   let p45:=nn (fun hu=>k430 p43 a1 hu p44)
   k322 p41 p45
  have k505:c 16 ≠ 0 → c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 hu
   let p1:=nn (fun hu=>k496 hu a1 a2)
   let p2:=fun hu=>k216 hu p1
   let p3:=nn (fun hu=>k23 p0 hu p2)
   let p4:=fun hu=>k249 p3 hu
   let p5:=fun hu=>k359 hu
   let p6:=nn (fun hu=>k504 hu a0 a1 a2)
   let p7:=fun hu=>k185 hu p6
   let p8:=nn (fun hu=>k34 p5 p7 hu)
   let p9:=fun hu=>k279 p8 hu
   let p10:=nn (fun hu=>k80 hu p4 p9)
   let p11:=fun hu=>k154 hu p10
   let p12:=fun hu=>k305 hu p1
   let p13:=nn (fun hu=>k10 p11 hu p12)
   let p14:=fun hu=>k313 p13 hu
   let p15:=fun hu=>k497 hu a0 p1
   let p16:=nn (fun hu=>k481 hu a1 a2)
   let p17:=fun hu=>k196 hu p16
   let p18:=nn (fun hu=>k41 p15 hu p17)
   let p19:=fun hu=>k291 p18 hu
   let p20:=fun hu=>k337 p18 hu
   let p21:=fun hu=>k232 p1 hu
   let p22:=nn (fun hu=>k81 hu p20 p21)
   let p23:=fun hu=>k239 hu p22
   let p24:=nn (fun hu=>k37 p23 p14 hu)
   let p25:=fun hu=>k317 p24 hu
   let p26:=nn (fun hu=>k68 hu p19 p25)
   let p27:=fun hu=>k233 hu p26
   let p28:=fun hu=>k284 hu p26
   let p29:=fun hu=>k238 hu p16
   let p30:=nn (fun hu=>k56 p28 hu p29)
   let p31:=fun hu=>k198 p30 hu
   let p32:=fun hu=>k460 hu p14 p27 p21 p15 p31
   let p33:=nn (fun hu=>k500 hu p32 p31 a0 a1 a2)
   let p34:=fun hu=>k294 p13 hu
   let p35:=fun hu=>k96 hu p10
   let p36:=fun hu=>k288 hu p6
   let p37:=nn (fun hu=>k17 p35 p36 hu)
   let p38:=fun hu=>k95 p37 hu
   let p39:=nn (fun hu=>k72 hu p34 p38)
   let p40:=fun hu=>k296 hu p39
   let p41:=fun hu=>k153 hu p24
   let p42:=nn (fun hu=>k13 p40 hu p41)
   let p43:=fun hu=>k328 p42 hu
   let p44:=nn (fun hu=>k43 p32 p43 hu)
   k282 p33 p44
  have k506:c 6 = 1 → c 31 ≠ 1 → c 30 ≠ 0 → c 38 ≠ 0 → c 48 ≠ 1 → c 9 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k488 a0 hu a4 a3 a6)
   let p1:=nn (fun hu=>k494 p0 hu a4 a1 a2)
   let p2:=fun hu=>k8 hu p1
   let p3:=fun hu=>k418 hu a2 a5 p2
   let p4:=fun hu=>k297 a0 hu
   let p5:=fun hu=>k176 p1 hu
   k72 p3 p4 p5
  have k507:c 12 ≠ 0 → c 50 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k505 hu a0 a1)
   let p1:=nn (fun hu=>k496 hu a0 a1)
   let p2:=fun hu=>k302 hu p1
   let p3:=nn (fun hu=>k428 p0 hu p2)
   let p4:=fun hu=>k232 p1 hu
   let p5:=nn (fun hu=>k452 p3 p4 hu)
   let p6:=fun hu=>k290 p5 hu
   let p7:=fun hu=>k103 p3 hu
   let p8:=fun hu=>k259 hu a1
   let p9:=fun hu=>k399 hu a0 p8
   let p10:=fun hu=>k486 hu p7 p0 p9 a1
   let p11:=nn (fun hu=>k81 p7 hu p4)
   let p12:=fun hu=>k240 hu p11
   let p13:=nn (fun hu=>k481 hu a0 a1)
   let p14:=fun hu=>k238 hu p13
   let p15:=fun hu=>k493 hu p6 p10 p12 p14
   let p16:=fun hu=>k206 p0 hu
   let p17:=fun hu=>k193 hu a1
   let p18:=nn (fun hu=>k86 p16 hu p17)
   let p19:=fun hu=>k243 hu p18
   let p20:=nn (fun hu=>k384 p0 hu)
   let p21:=fun hu=>k102 hu p20
   let p22:=nn (fun hu=>k65 hu p19 p21)
   let p23:=fun hu=>k224 hu p22
   let p24:=fun hu=>k268 hu a1
   let p25:=nn (fun hu=>k45 p23 hu p24)
   let p26:=fun hu=>k346 p25 hu
   let p27:=fun hu=>k321 hu p22
   let p28:=fun hu=>k289 hu p20
   let p29:=fun hu=>k506 hu p26 p27 p6 p10 p28 p14
   let p30:=nn (fun hu=>k13 p15 p29 hu)
   let p31:=fun hu=>k153 p30 hu
   let p32:=nn (fun hu=>k37 hu p12 p31)
   let p33:=fun hu=>k312 hu p32
   let p34:=nn (fun hu=>k492 p30 hu p33 p27 p20)
   let p35:=fun hu=>k487 hu p33 p27 p20
   k494 p34 p35 p10 p26 p27
  have k508:c 3 ≠ 2 → c 6 = 2 → c 16 = 0 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k206 a2 hu
   let p1:=fun hu=>k193 hu a4
   let p2:=nn (fun hu=>k86 p0 hu p1)
   let p3:=fun hu=>k243 hu p2
   let p4:=nn (fun hu=>k384 a2 hu)
   let p5:=fun hu=>k102 hu p4
   let p6:=nn (fun hu=>k65 hu p3 p5)
   let p7:=fun hu=>k224 hu p6
   let p8:=fun hu=>k268 hu a4
   let p9:=nn (fun hu=>k45 p7 hu p8)
   let p10:=fun hu=>k346 p9 hu
   let p11:=fun hu=>k321 hu p6
   let p12:=fun hu=>k494 hu a0 a3 p10 p11
   let p13:=nn (fun hu=>k492 a1 p12 hu p11 p4)
   let p14:=fun hu=>k312 p13 hu
   let p15:=fun hu=>k303 p13 hu
   let p16:=fun hu=>k329 a1 hu
   let p17:=nn (fun hu=>k43 p12 hu p16)
   let p18:=fun hu=>k281 hu p17
   let p19:=fun hu=>k29 a2 hu
   let p20:=fun hu=>k358 hu
   let p21:=fun hu=>k120 hu a4
   let p22:=nn (fun hu=>k38 p20 hu p21)
   let p23:=fun hu=>k166 hu p22
   let p24:=nn (fun hu=>k417 p15 p18 p19 hu p3 p23)
   let p25:=nn (fun hu=>k7 hu p18 a0)
   let p26:=fun hu=>k141 p25 hu
   let p27:=fun hu=>k431 hu p24 p9 p26 p1
   let p28:=fun hu=>k153 a1 hu
   k37 p14 p27 p28
  have k509:c 6 = 2 → c 16 = 0 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k508 hu a0 a1 a2 a3)
   let p1:=fun hu=>k206 a1 hu
   let p2:=fun hu=>k193 hu a3
   let p3:=nn (fun hu=>k86 p1 hu p2)
   let p4:=fun hu=>k243 hu p3
   let p5:=nn (fun hu=>k384 a1 hu)
   let p6:=fun hu=>k102 hu p5
   let p7:=nn (fun hu=>k65 hu p4 p6)
   let p8:=fun hu=>k321 hu p7
   let p9:=nn (fun hu=>k487 p0 hu p8 p5)
   let p10:=fun hu=>k303 p9 hu
   let p11:=fun hu=>k8 hu p0
   let p12:=fun hu=>k29 a1 hu
   let p13:=fun hu=>k358 hu
   let p14:=fun hu=>k120 hu a3
   let p15:=nn (fun hu=>k38 p13 hu p14)
   let p16:=fun hu=>k166 hu p15
   let p17:=nn (fun hu=>k417 p10 p11 p12 hu p4 p16)
   let p18:=fun hu=>k302 hu p17
   let p19:=nn (fun hu=>k428 a1 hu p18)
   let p20:=fun hu=>k312 p9 hu
   let p21:=fun hu=>k153 a0 hu
   let p22:=nn (fun hu=>k37 p20 hu p21)
   let p23:=fun hu=>k240 p22 hu
   let p24:=fun hu=>k232 p17 hu
   let p25:=nn (fun hu=>k81 hu p23 p24)
   k103 p19 p25
  have k510:c 32 = 2 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=nn (fun hu=>k481 p0 hu a2)
   let p2:=fun hu=>k177 p1 hu
   let p3:=nn (fun hu=>k67 p2 hu p0)
   let p4:=fun hu=>k199 a0 hu
   let p5:=nn (fun hu=>k88 hu a1 p4)
   let p6:=fun hu=>k245 p5 hu
   let p7:=fun hu=>k448 hu a2
   let p8:=nn (fun hu=>k91 p6 hu p7)
   k138 p3 p8
  have k511:c 6 = 0 → c 23 ≠ 1 → c 16 = 0 → c 32 ≠ 2 → c 48 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k151 a0 hu
   let p2:=nn (fun hu=>k37 p1 a1 hu)
   let p3:=fun hu=>k241 p2 hu
   let p4:=nn (fun hu=>k493 a0 hu a4 a1 a3)
   let p5:=fun hu=>k290 hu p4
   let p6:=fun hu=>k452 hu p3 p5
   let p7:=fun hu=>k147 a2 hu
   let p8:=fun hu=>k357 hu
   let p9:=nn (fun hu=>k39 p7 p8 hu)
   let p10:=fun hu=>k128 hu p9
   let p11:=nn (fun hu=>k4 p6 hu p10)
   let p12:=fun hu=>k104 p11 hu
   let p13:=nn (fun hu=>k81 hu p12 p3)
   let p14:=fun hu=>k230 hu p13
   let p15:=nn (fun hu=>k428 a2 p6 hu)
   let p16:=fun hu=>k302 p15 hu
   let p17:=nn (fun hu=>k76 p14 hu p16)
   let p18:=fun hu=>k215 hu p17
   let p19:=nn (fun hu=>k23 p0 p18 hu)
   let p20:=fun hu=>k296 a0 hu
   let p21:=fun hu=>k304 hu p17
   let p22:=nn (fun hu=>k384 a2 hu)
   let p23:=fun hu=>k289 hu p22
   let p24:=fun hu=>k393 hu p20 p21 p23
   let p25:=fun hu=>k359 hu
   let p26:=fun hu=>k186 hu p22
   let p27:=nn (fun hu=>k34 p25 hu p26)
   let p28:=fun hu=>k278 p27 hu
   let p29:=nn (fun hu=>k80 p24 p28 hu)
   k250 p19 p29
  have k512:c 23 ≠ 1 → c 6 ≠ 2 → c 31 ≠ 1 → c 30 ≠ 0 → c 16 = 0 → c 32 ≠ 2 → c 48 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k511 hu a0 a4 a5 a6 a7
   let p1:=nn (fun hu=>k13 p0 hu a1)
   let p2:=nn (fun hu=>k384 a4 hu)
   let p3:=fun hu=>k289 hu p2
   let p4:=nn (fun hu=>k506 p1 a2 a3 hu a6 p3 a5)
   let p5:=fun hu=>k290 hu p4
   let p6:=nn (fun hu=>k41 p5 hu a7)
   let p7:=fun hu=>k337 p6 hu
   let p8:=fun hu=>k315 hu p4
   let p9:=nn (fun hu=>k37 p8 a0 hu)
   let p10:=fun hu=>k241 p9 hu
   let p11:=nn (fun hu=>k81 hu p7 p10)
   let p12:=fun hu=>k230 hu p11
   let p13:=fun hu=>k452 hu p10 p5
   let p14:=nn (fun hu=>k428 a4 p13 hu)
   let p15:=fun hu=>k302 p14 hu
   let p16:=nn (fun hu=>k76 p12 hu p15)
   let p17:=fun hu=>k304 hu p16
   let p18:=fun hu=>k314 hu p9
   let p19:=nn (fun hu=>k10 hu p17 p18)
   let p20:=fun hu=>k154 p19 hu
   let p21:=fun hu=>k359 hu
   let p22:=fun hu=>k186 hu p2
   let p23:=nn (fun hu=>k34 p21 hu p22)
   let p24:=fun hu=>k278 p23 hu
   let p25:=fun hu=>k360 hu
   let p26:=fun hu=>k215 hu p16
   let p27:=nn (fun hu=>k23 p25 p26 hu)
   let p28:=fun hu=>k250 p27 hu
   k80 p20 p24 p28
  have k513:c 16 = 0 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k509 hu a0 a1 a2
   let p1:=fun hu=>k206 a0 hu
   let p2:=fun hu=>k193 hu a2
   let p3:=nn (fun hu=>k86 p1 hu p2)
   let p4:=fun hu=>k243 hu p3
   let p5:=nn (fun hu=>k384 a0 hu)
   let p6:=fun hu=>k102 hu p5
   let p7:=nn (fun hu=>k65 hu p4 p6)
   let p8:=fun hu=>k224 hu p7
   let p9:=fun hu=>k268 hu a2
   let p10:=nn (fun hu=>k45 p8 hu p9)
   let p11:=fun hu=>k346 p10 hu
   let p12:=fun hu=>k321 hu p7
   let p13:=fun hu=>k510 hu a1 a2
   let p14:=nn (fun hu=>k507 hu a2)
   let p15:=fun hu=>k109 hu p14
   let p16:=fun hu=>k362 hu
   let p17:=nn (fun hu=>k15 p15 p16 hu)
   let p18:=fun hu=>k118 p17 hu
   let p19:=nn (fun hu=>k512 hu p0 p11 p12 a0 p13 a1 p18)
   let p20:=fun hu=>k313 hu p19
   let p21:=fun hu=>k240 p19 hu
   let p22:=fun hu=>k152 hu p19
   let p23:=fun hu=>k29 a0 hu
   let p24:=nn (fun hu=>k13 hu p22 p0)
   let p25:=fun hu=>k327 p24 hu
   let p26:=fun hu=>k358 hu
   let p27:=fun hu=>k120 hu a2
   let p28:=nn (fun hu=>k38 p26 hu p27)
   let p29:=fun hu=>k166 hu p28
   let p30:=fun hu=>k426 hu p20 p21 p22 p23 p4 p25 p29
   let p31:=fun hu=>k360 hu
   let p32:=fun hu=>k296 p24 hu
   let p33:=fun hu=>k289 hu p5
   let p34:=fun hu=>k393 hu p32 p20 p33
   let p35:=fun hu=>k359 hu
   let p36:=fun hu=>k186 hu p5
   let p37:=nn (fun hu=>k34 p35 hu p36)
   let p38:=fun hu=>k278 p37 hu
   let p39:=nn (fun hu=>k80 p34 p38 hu)
   let p40:=fun hu=>k250 hu p39
   let p41:=nn (fun hu=>k23 p31 hu p40)
   let p42:=fun hu=>k215 p41 hu
   let p43:=nn (fun hu=>k76 p30 p42 hu)
   let p44:=fun hu=>k302 hu p43
   let p45:=nn (fun hu=>k428 a0 hu p44)
   let p46:=fun hu=>k232 p43 hu
   let p47:=nn (fun hu=>k81 hu p21 p46)
   k103 p45 p47
  have k514:c 35 ≠ 1 → c 30 ≠ 0 → c 44 = 2 → c 16 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k377 a2 hu a1 a0)
   k430 p0 a3 a0 a4
  have k515:c 30 ≠ 0 → c 43 = 2 → c 28 ≠ 0 → c 23 = 1 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k313 hu a3
   let p1:=fun hu=>k305 hu a1
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k154 p2 hu
   let p4:=fun hu=>k360 hu
   let p5:=fun hu=>k216 hu a1
   let p6:=nn (fun hu=>k23 p4 hu p5)
   let p7:=fun hu=>k249 p6 hu
   let p8:=nn (fun hu=>k80 p3 p7 hu)
   let p9:=fun hu=>k513 hu a4 a5
   let p10:=fun hu=>k193 hu a5
   let p11:=nn (fun hu=>k514 hu a0 p8 p9 p10)
   let p12:=fun hu=>k225 hu p11
   let p13:=fun hu=>k268 hu a5
   let p14:=nn (fun hu=>k45 hu p12 p13)
   let p15:=fun hu=>k345 p14 hu
   let p16:=fun hu=>k322 hu p11
   let p17:=nn (fun hu=>k49 a0 p16 hu)
   let p18:=fun hu=>k123 p17 hu
   let p19:=nn (fun hu=>k52 p15 hu p18)
   let p20:=fun hu=>k228 p19 hu
   let p21:=fun hu=>k262 hu p17
   let p22:=fun hu=>k456 hu p20 a2 p21
   let p23:=nn (fun hu=>k88 hu a4 p22)
   let p24:=fun hu=>k171 hu p14
   let p25:=fun hu=>k408 p24 hu
   let p26:=fun hu=>k259 hu a5
   let p27:=nn (fun hu=>k459 a3 p25 p15 p16 a1 a4 hu p26)
   let p28:=fun hu=>k270 p27 hu
   let p29:=fun hu=>k448 hu a5
   let p30:=nn (fun hu=>k91 hu p28 p29)
   k245 p23 p30
  have k516:c 43 = 2 → c 28 ≠ 0 → c 23 = 1 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k515 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k260 hu p0
   let p2:=fun hu=>k313 hu a2
   let p3:=fun hu=>k305 hu a0
   let p4:=nn (fun hu=>k10 hu p2 p3)
   let p5:=fun hu=>k360 hu
   let p6:=fun hu=>k216 hu a0
   let p7:=nn (fun hu=>k23 p5 hu p6)
   let p8:=fun hu=>k249 p7 hu
   let p9:=fun hu=>k144 hu p0
   let p10:=nn (fun hu=>k440 p4 p8 hu p9)
   let p11:=fun hu=>k176 hu p10
   let p12:=nn (fun hu=>k7 p1 hu p11)
   let p13:=fun hu=>k142 p12 hu
   let p14:=fun hu=>k456 hu p13 a1 p11
   let p15:=nn (fun hu=>k88 hu a3 p14)
   let p16:=nn (fun hu=>k499 p0 p11 a1 a3 hu a4)
   let p17:=fun hu=>k270 p16 hu
   let p18:=fun hu=>k448 hu a4
   let p19:=nn (fun hu=>k91 hu p17 p18)
   k245 p15 p19
  have k517:c 43 ≠ 2 → c 45 ≠ 1 → c 16 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k443 hu a0 a3
   let p1:=nn (fun hu=>k28 a2 p0 hu)
   let p2:=fun hu=>k358 hu
   let p3:=fun hu=>k120 hu a3
   let p4:=nn (fun hu=>k38 p2 hu p3)
   let p5:=fun hu=>k166 hu p4
   k484 p1 a1 a0 p5
  have k518:c 23 = 1 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k313 hu a0
   let p1:=fun hu=>k240 a0 hu
   let p2:=fun hu=>k513 hu a1 a2
   let p3:=nn (fun hu=>k517 hu p1 p2 a2)
   let p4:=fun hu=>k305 hu p3
   let p5:=nn (fun hu=>k10 hu p0 p4)
   let p6:=fun hu=>k360 hu
   let p7:=fun hu=>k216 hu p3
   let p8:=nn (fun hu=>k23 p6 hu p7)
   let p9:=fun hu=>k249 p8 hu
   let p10:=nn (fun hu=>k516 p3 hu a0 a1 a2)
   let p11:=fun hu=>k327 hu p10
   let p12:=fun hu=>k152 hu a0
   let p13:=nn (fun hu=>k13 p11 p12 hu)
   let p14:=fun hu=>k298 p13 hu
   let p15:=nn (fun hu=>k440 p5 p9 p14 hu)
   let p16:=fun hu=>k144 p15 hu
   let p17:=fun hu=>k154 p5 hu
   let p18:=nn (fun hu=>k80 p17 p9 hu)
   let p19:=fun hu=>k193 hu a2
   let p20:=nn (fun hu=>k514 hu p16 p18 p2 p19)
   let p21:=fun hu=>k322 hu p20
   let p22:=fun hu=>k280 hu p10
   let p23:=fun hu=>k293 p5 hu
   let p24:=nn (fun hu=>k72 p23 hu p14)
   let p25:=fun hu=>k175 hu p24
   let p26:=nn (fun hu=>k7 p22 p25 hu)
   let p27:=fun hu=>k262 p26 hu
   k49 p16 p21 p27
  have k519:c 35 = 1 → c 34 ≠ 1 → c 30 ≠ 0 → c 28 ≠ 0 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k322 hu a0
   let p1:=nn (fun hu=>k49 a2 p0 hu)
   let p2:=fun hu=>k225 hu a0
   let p3:=fun hu=>k268 hu a5
   let p4:=nn (fun hu=>k45 hu p2 p3)
   let p5:=fun hu=>k171 hu p4
   let p6:=fun hu=>k408 p5 hu
   let p7:=fun hu=>k345 p4 hu
   let p8:=fun hu=>k259 hu a5
   k461 p1 a3 p6 p7 a4 a1 p8
  have k520:c 6 = 1 → c 30 ≠ 0 → c 43 = 2 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k513 hu a3 a4
   let p1:=fun hu=>k497 hu p0 a2
   let p2:=nn (fun hu=>k507 hu a4)
   let p3:=fun hu=>k109 hu p2
   let p4:=fun hu=>k362 hu
   let p5:=nn (fun hu=>k15 p3 p4 hu)
   let p6:=fun hu=>k118 p5 hu
   let p7:=nn (fun hu=>k41 p1 hu p6)
   let p8:=fun hu=>k291 p7 hu
   let p9:=fun hu=>k232 a2 hu
   let p10:=fun hu=>k452 hu p9 p1
   let p11:=fun hu=>k136 hu p5
   let p12:=nn (fun hu=>k4 p10 hu p11)
   let p13:=fun hu=>k104 p12 hu
   let p14:=nn (fun hu=>k81 hu p13 p9)
   let p15:=fun hu=>k239 hu p14
   let p16:=fun hu=>k152 a0 hu
   let p17:=nn (fun hu=>k37 p15 p16 hu)
   let p18:=fun hu=>k317 p17 hu
   let p19:=nn (fun hu=>k68 hu p8 p18)
   let p20:=fun hu=>k233 hu p19
   let p21:=fun hu=>k264 a0 hu
   let p22:=nn (fun hu=>k30 p20 p21 hu)
   let p23:=fun hu=>k205 p22 hu
   let p24:=nn (fun hu=>k88 hu a3 p23)
   let p25:=fun hu=>k245 p24 hu
   let p26:=fun hu=>k448 hu a4
   let p27:=nn (fun hu=>k91 p25 hu p26)
   let p28:=fun hu=>k270 hu p27
   let p29:=fun hu=>k460 hu p16 p20 p9 p1 a3
   let p30:=fun hu=>k519 hu p28 a1 p29 a3 a4
   let p31:=fun hu=>k193 hu a4
   let p32:=fun hu=>k430 hu p0 p30 p31
   let p33:=fun hu=>k328 a0 hu
   let p34:=nn (fun hu=>k43 p29 p33 hu)
   let p35:=fun hu=>k282 hu p34
   k449 a1 p32 p35 p30 a2
  have k521:c 35 ≠ 1 → c 40 ≠ 0 → c 30 ≠ 0 → c 43 = 2 → c 16 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k216 hu a3
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k249 p2 hu
   let p4:=fun hu=>k514 a0 a2 hu a4 a5
   let p5:=nn (fun hu=>k80 hu p3 p4)
   let p6:=fun hu=>k154 hu p5
   let p7:=fun hu=>k430 hu a4 a0 a5
   let p8:=nn (fun hu=>k449 a2 p7 hu a0 a3)
   let p9:=fun hu=>k176 p8 hu
   let p10:=nn (fun hu=>k72 a1 hu p9)
   let p11:=fun hu=>k294 hu p10
   let p12:=fun hu=>k305 hu a3
   k10 p6 p11 p12
  have k522:c 30 ≠ 0 → c 43 = 2 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k520 hu a0 a1 a2 a3
   let p1:=fun hu=>k232 a1 hu
   let p2:=fun hu=>k513 hu a2 a3
   let p3:=fun hu=>k497 hu p2 a1
   let p4:=fun hu=>k452 hu p1 p3
   let p5:=nn (fun hu=>k507 hu a3)
   let p6:=fun hu=>k109 hu p5
   let p7:=fun hu=>k362 hu
   let p8:=nn (fun hu=>k15 p6 p7 hu)
   let p9:=fun hu=>k136 hu p8
   let p10:=nn (fun hu=>k4 p4 hu p9)
   let p11:=fun hu=>k104 p10 hu
   let p12:=nn (fun hu=>k81 hu p11 p1)
   let p13:=fun hu=>k239 hu p12
   let p14:=fun hu=>k518 hu a2 a3
   let p15:=nn (fun hu=>k37 p13 p14 hu)
   let p16:=fun hu=>k153 hu p15
   let p17:=nn (fun hu=>k13 hu p0 p16)
   let p18:=fun hu=>k296 p17 hu
   let p19:=fun hu=>k193 hu a3
   let p20:=nn (fun hu=>k521 hu p18 a0 a1 p2 p19)
   let p21:=fun hu=>k327 p17 hu
   let p22:=nn (fun hu=>k519 p20 hu a0 p21 a2 a3)
   let p23:=fun hu=>k270 p22 hu
   let p24:=fun hu=>k448 hu a3
   let p25:=nn (fun hu=>k91 hu p23 p24)
   let p26:=fun hu=>k245 hu p25
   let p27:=fun hu=>k225 hu p20
   let p28:=fun hu=>k268 hu a3
   let p29:=nn (fun hu=>k45 hu p27 p28)
   let p30:=fun hu=>k345 p29 hu
   let p31:=fun hu=>k322 hu p20
   let p32:=nn (fun hu=>k49 a0 p31 hu)
   let p33:=fun hu=>k123 p32 hu
   let p34:=nn (fun hu=>k52 p30 hu p33)
   let p35:=fun hu=>k228 p34 hu
   let p36:=fun hu=>k262 hu p32
   let p37:=fun hu=>k456 hu p35 p21 p36
   k88 p26 a2 p37
  have k523:c 3 ≠ 2 → c 43 = 2 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k518 hu a2 a3
   let p1:=fun hu=>k513 hu a2 a3
   let p2:=fun hu=>k497 hu p1 a1
   let p3:=nn (fun hu=>k507 hu a3)
   let p4:=fun hu=>k109 hu p3
   let p5:=fun hu=>k362 hu
   let p6:=nn (fun hu=>k15 p4 p5 hu)
   let p7:=fun hu=>k118 p6 hu
   let p8:=nn (fun hu=>k41 p2 hu p7)
   let p9:=fun hu=>k291 p8 hu
   let p10:=fun hu=>k232 a1 hu
   let p11:=fun hu=>k452 hu p10 p2
   let p12:=fun hu=>k136 hu p6
   let p13:=nn (fun hu=>k4 p11 hu p12)
   let p14:=fun hu=>k104 p13 hu
   let p15:=nn (fun hu=>k81 hu p14 p10)
   let p16:=fun hu=>k239 hu p15
   let p17:=nn (fun hu=>k37 p16 p0 hu)
   let p18:=fun hu=>k317 p17 hu
   let p19:=nn (fun hu=>k68 hu p9 p18)
   let p20:=fun hu=>k233 hu p19
   let p21:=fun hu=>k460 hu p0 p20 p10 p2 a2
   let p22:=nn (fun hu=>k522 hu a1 a2 a3)
   let p23:=fun hu=>k260 hu p22
   let p24:=nn (fun hu=>k7 p23 hu a0)
   let p25:=fun hu=>k281 p24 hu
   let p26:=nn (fun hu=>k43 p21 p25 hu)
   let p27:=fun hu=>k356 p26 hu
   let p28:=nn (fun hu=>k88 hu a2 p27)
   let p29:=nn (fun hu=>k499 p22 a0 p21 a2 hu a3)
   let p30:=fun hu=>k270 p29 hu
   let p31:=fun hu=>k448 hu a3
   let p32:=nn (fun hu=>k91 hu p30 p31)
   k245 p28 p32
  have k524:c 43 = 2 → c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k518 hu a1 a2
   let p1:=fun hu=>k513 hu a1 a2
   let p2:=fun hu=>k497 hu p1 a0
   let p3:=nn (fun hu=>k507 hu a2)
   let p4:=fun hu=>k109 hu p3
   let p5:=fun hu=>k362 hu
   let p6:=nn (fun hu=>k15 p4 p5 hu)
   let p7:=fun hu=>k118 p6 hu
   let p8:=nn (fun hu=>k41 p2 hu p7)
   let p9:=fun hu=>k291 p8 hu
   let p10:=fun hu=>k232 a0 hu
   let p11:=fun hu=>k452 hu p10 p2
   let p12:=fun hu=>k136 hu p6
   let p13:=nn (fun hu=>k4 p11 hu p12)
   let p14:=fun hu=>k104 p13 hu
   let p15:=nn (fun hu=>k81 hu p14 p10)
   let p16:=fun hu=>k239 hu p15
   let p17:=nn (fun hu=>k37 p16 p0 hu)
   let p18:=fun hu=>k317 p17 hu
   let p19:=nn (fun hu=>k68 hu p9 p18)
   let p20:=fun hu=>k233 hu p19
   let p21:=fun hu=>k460 hu p0 p20 p10 p2 a1
   let p22:=fun hu=>k360 hu
   let p23:=fun hu=>k216 hu a0
   let p24:=nn (fun hu=>k23 p22 hu p23)
   let p25:=fun hu=>k249 p24 hu
   let p26:=nn (fun hu=>k523 hu a0 a1 a2)
   let p27:=fun hu=>k176 p26 hu
   let p28:=nn (fun hu=>k522 hu a0 a1 a2)
   let p29:=fun hu=>k144 hu p28
   let p30:=fun hu=>k440 hu p25 p27 p29
   let p31:=fun hu=>k305 hu a0
   let p32:=nn (fun hu=>k10 p30 hu p31)
   let p33:=fun hu=>k294 p32 hu
   let p34:=nn (fun hu=>k72 hu p33 p27)
   let p35:=fun hu=>k296 hu p34
   let p36:=fun hu=>k153 hu p17
   let p37:=nn (fun hu=>k13 p35 hu p36)
   let p38:=fun hu=>k328 p37 hu
   let p39:=fun hu=>k282 p26 hu
   k43 p21 p38 p39
  have k525:c 48 ≠ 1 → c 50 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k524 hu a0 a1
   let p1:=fun hu=>k513 hu a0 a1
   let p2:=nn (fun hu=>k517 p0 hu p1 a1)
   let p3:=fun hu=>k104 hu p2
   let p4:=nn (fun hu=>k507 hu a1)
   let p5:=fun hu=>k109 hu p4
   let p6:=fun hu=>k362 hu
   let p7:=nn (fun hu=>k15 p5 p6 hu)
   let p8:=fun hu=>k136 hu p7
   let p9:=nn (fun hu=>k4 hu p3 p8)
   let p10:=fun hu=>k357 hu
   let p11:=fun hu=>k443 hu p0 a1
   let p12:=nn (fun hu=>k28 p1 p11 hu)
   let p13:=fun hu=>k148 p12 hu
   let p14:=nn (fun hu=>k39 hu p10 p13)
   k127 p9 p14
  have k526:c 16 ≠ 0 → c 43 ≠ 2 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k443 hu a1 a2
   let p1:=nn (fun hu=>k28 a0 p0 hu)
   let p2:=fun hu=>k341 hu p1
   let p3:=fun hu=>k358 hu
   let p4:=fun hu=>k120 hu a2
   let p5:=nn (fun hu=>k38 p3 hu p4)
   let p6:=fun hu=>k166 hu p5
   let p7:=nn (fun hu=>k414 hu p2 a1 p6)
   let p8:=fun hu=>k300 hu p7
   let p9:=nn (fun hu=>k507 hu a2)
   let p10:=fun hu=>k109 hu p9
   let p11:=fun hu=>k362 hu
   let p12:=nn (fun hu=>k15 p10 p11 hu)
   let p13:=fun hu=>k136 hu p12
   k366 p1 p8 p13
  have k527:c 45 ≠ 0 → c 16 = 0 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k525 hu a2)
   let p1:=nn (fun hu=>k486 p0 a0 a1 hu a2)
   let p2:=fun hu=>k201 hu p1
   let p3:=fun hu=>k259 hu a2
   let p4:=nn (fun hu=>k16 hu p2 p3)
   let p5:=fun hu=>k124 p4 hu
   let p6:=nn (fun hu=>k384 a1 hu)
   let p7:=fun hu=>k206 a1 hu
   let p8:=fun hu=>k193 hu a2
   let p9:=nn (fun hu=>k86 p7 hu p8)
   let p10:=fun hu=>k243 hu p9
   let p11:=fun hu=>k268 hu a2
   let p12:=nn (fun hu=>k396 p6 a0 hu p10 p0 p11)
   let p13:=fun hu=>k348 hu p12
   let p14:=fun hu=>k133 hu p0
   let p15:=nn (fun hu=>k2 p13 p14 hu)
   let p16:=fun hu=>k277 p15 hu
   let p17:=nn (fun hu=>k21 p5 hu p16)
   let p18:=fun hu=>k183 p17 hu
   let p19:=fun hu=>k436 hu p18 p5
   let p20:=fun hu=>k102 hu p6
   let p21:=nn (fun hu=>k65 hu p10 p20)
   let p22:=fun hu=>k224 hu p21
   let p23:=nn (fun hu=>k45 p22 hu p11)
   let p24:=fun hu=>k172 hu p23
   let p25:=nn (fun hu=>k24 p19 p24 hu)
   let p26:=fun hu=>k256 p25 hu
   let p27:=nn (fun hu=>k36 hu p18 p26)
   let p28:=fun hu=>k402 hu p27
   let p29:=fun hu=>k335 p25 hu
   let p30:=nn (fun hu=>k85 hu p28 p29)
   let p31:=fun hu=>k188 hu p30
   let p32:=fun hu=>k157 hu p27
   let p33:=fun hu=>k320 hu p25
   let p34:=nn (fun hu=>k9 p32 hu p33)
   let p35:=fun hu=>k273 p34 hu
   let p36:=fun hu=>k114 hu p27
   let p37:=fun hu=>k164 hu p17
   let p38:=nn (fun hu=>k18 p36 p37 hu)
   let p39:=fun hu=>k113 p38 hu
   k71 p31 p35 p39
  have k528:c 43 ≠ 2 → c 50 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k525 hu a1)
   let p1:=nn (fun hu=>k526 hu a0 a1)
   let p2:=fun hu=>k206 p1 hu
   let p3:=fun hu=>k193 hu a1
   let p4:=nn (fun hu=>k86 p2 hu p3)
   let p5:=fun hu=>k243 hu p4
   let p6:=nn (fun hu=>k384 p1 hu)
   let p7:=fun hu=>k102 hu p6
   let p8:=nn (fun hu=>k65 hu p5 p7)
   let p9:=fun hu=>k224 hu p8
   let p10:=fun hu=>k268 hu a1
   let p11:=nn (fun hu=>k45 p9 hu p10)
   let p12:=fun hu=>k346 p11 hu
   let p13:=fun hu=>k321 hu p8
   let p14:=nn (fun hu=>k527 hu p1 a1)
   let p15:=fun hu=>k230 hu p14
   let p16:=nn (fun hu=>k76 p15 hu a0)
   let p17:=fun hu=>k304 hu p16
   let p18:=fun hu=>k82 p14 hu
   let p19:=fun hu=>k443 hu a0 a1
   let p20:=fun hu=>k358 hu
   let p21:=fun hu=>k120 hu a1
   let p22:=nn (fun hu=>k38 p20 hu p21)
   let p23:=fun hu=>k166 hu p22
   let p24:=fun hu=>k480 hu p17 p18 p5 p19 a0 p23
   let p25:=nn (fun hu=>k49 p13 p24 hu)
   let p26:=fun hu=>k123 p25 hu
   let p27:=nn (fun hu=>k52 hu p12 p26)
   let p28:=fun hu=>k348 hu p27
   let p29:=fun hu=>k172 hu p11
   let p30:=fun hu=>k448 hu a1
   let p31:=nn (fun hu=>k482 p0 p28 p29 hu p30)
   let p32:=fun hu=>k201 hu p31
   let p33:=fun hu=>k259 hu a1
   let p34:=nn (fun hu=>k16 hu p32 p33)
   let p35:=fun hu=>k124 p34 hu
   let p36:=fun hu=>k133 hu p0
   let p37:=nn (fun hu=>k2 p28 p36 hu)
   let p38:=fun hu=>k277 p37 hu
   let p39:=nn (fun hu=>k21 p35 hu p38)
   let p40:=fun hu=>k183 p39 hu
   let p41:=fun hu=>k436 hu p40 p35
   let p42:=nn (fun hu=>k24 p41 p29 hu)
   let p43:=fun hu=>k256 p42 hu
   let p44:=nn (fun hu=>k36 hu p40 p43)
   let p45:=fun hu=>k402 hu p44
   let p46:=fun hu=>k335 p42 hu
   let p47:=nn (fun hu=>k85 hu p45 p46)
   let p48:=fun hu=>k188 hu p47
   let p49:=fun hu=>k157 hu p44
   let p50:=fun hu=>k320 hu p42
   let p51:=nn (fun hu=>k9 p49 hu p50)
   let p52:=fun hu=>k273 p51 hu
   let p53:=fun hu=>k114 hu p44
   let p54:=fun hu=>k164 hu p39
   let p55:=nn (fun hu=>k18 p53 p54 hu)
   let p56:=fun hu=>k113 p55 hu
   k71 p48 p52 p56
  have k529:c 16 = 0 → c 50 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k527 hu a0 a1)
   let p1:=fun hu=>k103 hu p0
   let p2:=nn (fun hu=>k528 hu a1)
   let p3:=fun hu=>k302 hu p2
   k428 a0 p1 p3
  have k530:c 50 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k528 hu a0)
   let p1:=fun hu=>k232 p0 hu
   let p2:=fun hu=>k529 hu a0
   let p3:=fun hu=>k497 hu p2 p0
   let p4:=fun hu=>k452 hu p1 p3
   let p5:=nn (fun hu=>k507 hu a0)
   let p6:=fun hu=>k109 hu p5
   let p7:=fun hu=>k362 hu
   let p8:=nn (fun hu=>k15 p6 p7 hu)
   let p9:=fun hu=>k136 hu p8
   let p10:=nn (fun hu=>k4 p4 hu p9)
   let p11:=fun hu=>k104 p10 hu
   let p12:=nn (fun hu=>k81 hu p11 p1)
   let p13:=fun hu=>k239 hu p12
   let p14:=nn (fun hu=>k525 hu a0)
   let p15:=fun hu=>k198 hu p14
   let p16:=nn (fun hu=>k387 p5 p4 p1 hu)
   let p17:=fun hu=>k238 hu p16
   let p18:=nn (fun hu=>k56 hu p15 p17)
   let p19:=fun hu=>k284 p18 hu
   let p20:=fun hu=>k118 p8 hu
   let p21:=nn (fun hu=>k41 p3 hu p20)
   let p22:=fun hu=>k291 p21 hu
   let p23:=nn (fun hu=>k68 p19 p22 hu)
   let p24:=fun hu=>k317 hu p23
   let p25:=nn (fun hu=>k37 p13 hu p24)
   let p26:=fun hu=>k313 hu p25
   let p27:=fun hu=>k305 hu p0
   let p28:=nn (fun hu=>k10 hu p26 p27)
   let p29:=fun hu=>k360 hu
   let p30:=fun hu=>k216 hu p0
   let p31:=nn (fun hu=>k23 p29 hu p30)
   let p32:=fun hu=>k249 p31 hu
   let p33:=fun hu=>k204 hu p14
   let p34:=fun hu=>k235 hu p23
   let p35:=nn (fun hu=>k30 hu p33 p34)
   let p36:=fun hu=>k263 hu p35
   let p37:=fun hu=>k152 hu p25
   let p38:=nn (fun hu=>k13 p36 p37 hu)
   let p39:=fun hu=>k298 p38 hu
   let p40:=nn (fun hu=>k440 p28 p32 p39 hu)
   let p41:=fun hu=>k144 p40 hu
   let p42:=fun hu=>k154 p28 hu
   let p43:=nn (fun hu=>k80 p42 p32 hu)
   let p44:=fun hu=>k193 hu a0
   let p45:=nn (fun hu=>k514 hu p41 p43 p2 p44)
   let p46:=fun hu=>k322 hu p45
   let p47:=fun hu=>k355 hu p14
   let p48:=fun hu=>k381 hu p36 p39 p47
   let p49:=fun hu=>k293 p28 hu
   let p50:=nn (fun hu=>k72 p49 hu p39)
   let p51:=fun hu=>k175 hu p50
   let p52:=nn (fun hu=>k7 p48 p51 hu)
   let p53:=fun hu=>k262 p52 hu
   k49 p41 p46 p53
  have k531:c 2 = 0 → c 47 ≠ 1 → c 11 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k351 a0 hu
   let p1:=nn (fun hu=>k19 p0 hu a2)
   let p2:=fun hu=>k340 p1 hu
   let p3:=fun hu=>k309 a0 hu
   let p4:=nn (fun hu=>k86 p3 a1 hu)
   let p5:=fun hu=>k208 hu p4
   k28 a3 p2 p5
  have k532:c 47 ≠ 1 → c 2 ≠ 1 → c 11 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k531 hu a0 a2 a3
   let p1:=nn (fun hu=>k6 p0 a1 hu)
   let p2:=fun hu=>k311 p1 hu
   let p3:=nn (fun hu=>k86 hu a0 p2)
   let p4:=fun hu=>k191 p3 hu
   let p5:=fun hu=>k358 hu
   let p6:=fun hu=>k167 p1 hu
   let p7:=nn (fun hu=>k38 p5 hu p6)
   let p8:=fun hu=>k119 p7 hu
   let p9:=fun hu=>k530 hu
   k92 p4 p8 p9
  have k533:c 13 ≠ 0 → c 15 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k21 a0 hu a2)
   let p1:=fun hu=>k183 p0 hu
   let p2:=fun hu=>k436 hu p1 a0
   let p3:=nn (fun hu=>k24 p2 a1 hu)
   let p4:=fun hu=>k256 p3 hu
   let p5:=nn (fun hu=>k36 hu p1 p4)
   let p6:=fun hu=>k402 hu p5
   let p7:=fun hu=>k335 p3 hu
   let p8:=nn (fun hu=>k85 hu p6 p7)
   let p9:=fun hu=>k188 hu p8
   let p10:=fun hu=>k157 hu p5
   let p11:=fun hu=>k320 hu p3
   let p12:=nn (fun hu=>k9 p10 hu p11)
   let p13:=fun hu=>k273 p12 hu
   let p14:=fun hu=>k114 hu p5
   let p15:=fun hu=>k164 hu p0
   let p16:=nn (fun hu=>k18 p14 p15 hu)
   let p17:=fun hu=>k113 p16 hu
   k71 p9 p13 p17
  have k534:c 31 = 0 → c 34 = 1 → c 48 = 1 → c 16 = 2 → c 47 = 1 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k223 a3 hu
   let p1:=fun hu=>k121 hu a0
   let p2:=fun hu=>k227 a0 hu
   let p3:=fun hu=>k219 hu a2
   let p4:=nn (fun hu=>k60 p2 p3 hu)
   let p5:=fun hu=>k143 hu p4
   let p6:=fun hu=>k243 hu a4
   let p7:=fun hu=>k449 p1 p0 p5 p6 hu
   let p8:=nn (fun hu=>k484 a3 hu p7 a5)
   let p9:=fun hu=>k240 hu p8
   let p10:=fun hu=>k355 hu a2
   let p11:=nn (fun hu=>k382 p0 p9 hu p5 p1 p6 p10)
   let p12:=fun hu=>k341 hu a3
   let p13:=nn (fun hu=>k414 hu p12 p7 a5)
   k303 p11 p13
  have k535:c 31 = 2 → c 13 ≠ 2 → c 0 ≠ 1 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k350 hu a0
   let p1:=nn (fun hu=>k2 hu a2 p0)
   let p2:=fun hu=>k275 p1 hu
   let p3:=fun hu=>k347 hu a0
   let p4:=nn (fun hu=>k45 a3 hu p3)
   let p5:=fun hu=>k172 hu p4
   k533 p2 p5 a1
  have k536:c 34 = 1 → c 48 = 1 → c 16 = 2 → c 47 = 1 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k398 hu a2 a4
   let p1:=fun hu=>k223 a2 hu
   let p2:=fun hu=>k243 hu a3
   let p3:=fun hu=>k192 a3 hu
   let p4:=fun hu=>k530 hu
   let p5:=nn (fun hu=>k92 hu p3 p4)
   let p6:=fun hu=>k266 hu p5
   let p7:=fun hu=>k534 hu a0 a1 a2 a3 a4
   let p8:=fun hu=>k257 hu p5
   let p9:=fun hu=>k201 hu a0
   let p10:=nn (fun hu=>k16 p8 p9 hu)
   let p11:=fun hu=>k126 p10 hu
   let p12:=fun hu=>k133 hu a1
   let p13:=fun hu=>k535 hu p11 p12 p6
   let p14:=nn (fun hu=>k52 p7 hu p13)
   let p15:=fun hu=>k346 hu p14
   let p16:=nn (fun hu=>k45 p6 p15 hu)
   let p17:=fun hu=>k226 p16 hu
   let p18:=nn (fun hu=>k65 hu p2 p17)
   let p19:=fun hu=>k321 hu p18
   let p20:=fun hu=>k361 hu
   let p21:=fun hu=>k150 p10 hu
   let p22:=nn (fun hu=>k35 hu p20 p21)
   let p23:=fun hu=>k210 hu p22
   let p24:=fun hu=>k130 hu a0
   let p25:=nn (fun hu=>k20 p23 p24 hu)
   let p26:=fun hu=>k179 p25 hu
   let p27:=nn (fun hu=>k391 p0 p1 hu p19 p23 a3 a1 p26 a4)
   let p28:=fun hu=>k122 hu p14
   let p29:=nn (fun hu=>k49 p19 p28 hu)
   k262 p27 p29
  have k537:c 31 = 1 → c 29 ≠ 0 → c 41 ≠ 2 → c 35 ≠ 1 → c 43 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k346 hu a0
   let p1:=nn (fun hu=>k45 a1 p0 hu)
   let p2:=fun hu=>k226 p1 hu
   let p3:=nn (fun hu=>k65 hu a3 p2)
   let p4:=fun hu=>k321 hu p3
   let p5:=nn (fun hu=>k449 p4 a2 hu a3 a4)
   let p6:=fun hu=>k122 hu a0
   let p7:=nn (fun hu=>k49 p4 p6 hu)
   k262 p5 p7
  have k538:c 37 ≠ 2 → c 49 = 0 → c 34 ≠ 1 → c 16 = 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k403 a3 hu a0 a4
   k450 a1 a0 a2 p0
  have k539:c 38 = 2 → c 17 ≠ 1 → c 35 ≠ 1 → c 47 ≠ 2 → c 43 = 2 → c 23 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k317 hu a0
   let p1:=nn (fun hu=>k37 a5 hu p0)
   let p2:=fun hu=>k313 hu p1
   let p3:=fun hu=>k305 hu a4
   let p4:=nn (fun hu=>k10 hu p2 p3)
   let p5:=fun hu=>k360 hu
   let p6:=fun hu=>k216 hu a4
   let p7:=nn (fun hu=>k23 p5 hu p6)
   let p8:=fun hu=>k249 p7 hu
   let p9:=fun hu=>k235 hu a0
   let p10:=nn (fun hu=>k30 hu a1 p9)
   let p11:=fun hu=>k263 hu p10
   let p12:=fun hu=>k152 hu p1
   let p13:=nn (fun hu=>k13 p11 p12 hu)
   let p14:=fun hu=>k298 p13 hu
   let p15:=nn (fun hu=>k440 p4 p8 p14 hu)
   let p16:=fun hu=>k293 p4 hu
   let p17:=nn (fun hu=>k521 a2 p16 hu a4 a6 a3)
   k144 p15 p17
  have k540:c 37 = 2 → c 38 ≠ 2 → c 32 ≠ 1 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 hu a0
   let p1:=nn (fun hu=>k56 hu a2 p0)
   let p2:=fun hu=>k284 p1 hu
   let p3:=fun hu=>k196 hu a0
   let p4:=nn (fun hu=>k41 a3 hu p3)
   let p5:=fun hu=>k291 p4 hu
   k68 p2 p5 a1
  have k541:c 48 = 1 → c 47 = 1 → c 43 = 2 → c 45 = 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k78 hu a2
   let p1:=fun hu=>k192 a1 hu
   let p2:=fun hu=>k530 hu
   let p3:=nn (fun hu=>k92 hu p1 p2)
   let p4:=fun hu=>k266 hu p3
   let p5:=fun hu=>k243 hu a1
   let p6:=fun hu=>k87 a1 hu
   let p7:=fun hu=>k430 hu a4 p5 p6
   let p8:=fun hu=>k537 hu p4 p7 p5 a2
   let p9:=fun hu=>k207 hu a1
   let p10:=nn (fun hu=>k28 a4 p9 hu)
   let p11:=fun hu=>k310 hu a1
   let p12:=fun hu=>k536 hu a0 p10 a1 p11
   let p13:=fun hu=>k204 hu a0
   let p14:=fun hu=>k239 hu a3
   let p15:=fun hu=>k539 hu p13 p5 p6 a2 p14 a4
   let p16:=fun hu=>k198 hu a0
   let p17:=fun hu=>k336 hu a3
   let p18:=fun hu=>k540 hu p15 p16 p17
   let p19:=fun hu=>k538 p18 hu p12 p10 p11
   let p20:=fun hu=>k246 a0 hu
   let p21:=nn (fun hu=>k91 p19 p20 hu)
   let p22:=fun hu=>k271 hu p21
   let p23:=nn (fun hu=>k63 hu p12 p22)
   let p24:=fun hu=>k342 hu p23
   let p25:=fun hu=>k307 hu a0
   let p26:=nn (fun hu=>k32 p24 p25 hu)
   let p27:=fun hu=>k326 hu p26
   let p28:=fun hu=>k133 hu a0
   let p29:=fun hu=>k535 hu p27 p28 p4
   let p30:=nn (fun hu=>k52 hu p8 p29)
   let p31:=fun hu=>k121 hu p30
   let p32:=fun hu=>k103 hu a3
   let p33:=fun hu=>k83 a3 hu
   let p34:=fun hu=>k387 hu p32 p33 p18
   let p35:=nn (fun hu=>k379 p0 hu p31 p34 p33 a1 a0 p18 p11)
   let p36:=fun hu=>k227 p30 hu
   let p37:=fun hu=>k219 hu a0
   let p38:=nn (fun hu=>k60 p36 p37 hu)
   k143 p35 p38
  have k542:c 30 ≠ 0 → c 49 ≠ 0 → c 12 ≠ 0 → c 37 ≠ 2 → c 38 ≠ 2 → c 48 ≠ 1 → c 35 ≠ 1 → c 47 ≠ 2 → c 43 = 2 → c 45 = 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k521 a6 hu a0 a8 a10 a7)
   let p1:=fun hu=>k293 hu p0
   let p2:=fun hu=>k305 hu a8
   let p3:=nn (fun hu=>k10 p1 hu p2)
   let p4:=fun hu=>k83 a9 hu
   let p5:=fun hu=>k430 hu a10 a6 a7
   let p6:=nn (fun hu=>k449 a0 p5 hu a6 a8)
   let p7:=fun hu=>k262 p6 hu
   let p8:=fun hu=>k313 p3 hu
   let p9:=fun hu=>k336 hu a9
   let p10:=nn (fun hu=>k470 p3 a4 p4 p5 p1 a6 p7 a0 p8 hu p9 a5 a3 a2)
   let p11:=fun hu=>k236 p10 hu
   let p12:=nn (fun hu=>k67 p11 hu a3)
   let p13:=fun hu=>k360 hu
   let p14:=fun hu=>k216 hu a8
   let p15:=nn (fun hu=>k23 p13 hu p14)
   let p16:=fun hu=>k249 p15 hu
   let p17:=fun hu=>k412 a0 a4 p8 p1 p16 p7 p5 a6 hu
   let p18:=nn (fun hu=>k88 p17 a5 hu)
   let p19:=fun hu=>k247 p18 hu
   let p20:=nn (fun hu=>k91 a1 hu p19)
   k138 p12 p20
  have k543:c 32 = 0 → c 49 ≠ 0 → c 37 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=nn (fun hu=>k67 p0 hu a2)
   let p2:=fun hu=>k138 p1 hu
   let p3:=fun hu=>k197 a0 hu
   let p4:=nn (fun hu=>k88 p3 a3 hu)
   let p5:=fun hu=>k247 p4 hu
   k91 a1 p2 p5
  have k544:c 37 ≠ 2 → c 34 ≠ 1 → c 17 ≠ 1 → c 38 ≠ 2 → c 48 ≠ 1 → c 29 ≠ 0 → c 16 = 2 → c 35 ≠ 1 → c 47 ≠ 2 → c 43 = 2 → c 45 = 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k223 a6 hu
   let p1:=fun hu=>k103 hu a10
   let p2:=fun hu=>k83 a10 hu
   let p3:=fun hu=>k387 hu p1 p2 a0
   let p4:=fun hu=>k450 hu a0 a1 p3
   let p5:=nn (fun hu=>k542 hu p4 p3 a0 a3 a4 a7 a8 a9 a10 a11)
   let p6:=fun hu=>k321 p5 hu
   let p7:=nn (fun hu=>k65 p6 a7 hu)
   let p8:=fun hu=>k226 hu p7
   let p9:=nn (fun hu=>k45 a5 hu p8)
   let p10:=fun hu=>k543 hu p4 a0 a4
   let p11:=fun hu=>k472 hu a3 p10 a4
   let p12:=nn (fun hu=>k30 p11 a2 hu)
   let p13:=fun hu=>k205 p12 hu
   let p14:=nn (fun hu=>k88 hu a4 p13)
   let p15:=fun hu=>k218 hu p14
   let p16:=fun hu=>k431 hu a9 p9 p15 a8
   let p17:=fun hu=>k360 hu
   let p18:=fun hu=>k216 hu a9
   let p19:=nn (fun hu=>k23 p17 hu p18)
   let p20:=fun hu=>k249 p19 hu
   let p21:=fun hu=>k305 hu a9
   let p22:=fun hu=>k354 hu p14
   k434 p0 p16 p20 p21 p2 p3 p9 p22 p15 p11 a0
  have k545:c 30 = 0 → c 28 ≠ 0 → c 33 ≠ 0 → c 6 ≠ 2 → c 31 ≠ 1 → c 44 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k429 a0 hu a4 a2)
   let p1:=fun hu=>k282 p0 hu
   let p2:=nn (fun hu=>k43 a1 hu p1)
   let p3:=fun hu=>k328 hu p2
   let p4:=nn (fun hu=>k13 hu p3 a3)
   let p5:=fun hu=>k176 p0 hu
   let p6:=fun hu=>k144 hu a0
   let p7:=fun hu=>k440 hu a5 p5 p6
   let p8:=nn (fun hu=>k10 p7 hu a6)
   let p9:=fun hu=>k294 p8 hu
   let p10:=nn (fun hu=>k72 hu p9 p5)
   k296 p4 p10
  have k546:c 17 = 2 → c 38 ≠ 2 → c 48 ≠ 1 → c 31 ≠ 1 → c 35 ≠ 1 → c 47 ≠ 2 → c 43 = 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=nn (fun hu=>k88 hu a2 p0)
   let p2:=fun hu=>k354 hu p1
   let p3:=fun hu=>k218 hu p1
   let p4:=fun hu=>k265 hu a0
   let p5:=fun hu=>k360 hu
   let p6:=fun hu=>k216 hu a6
   let p7:=nn (fun hu=>k23 p5 hu p6)
   let p8:=fun hu=>k249 p7 hu
   let p9:=fun hu=>k305 hu a6
   let p10:=fun hu=>k545 hu p2 p3 p4 a3 p8 p9
   let p11:=nn (fun hu=>k521 a4 hu p10 a6 a7 a5)
   let p12:=fun hu=>k296 hu p11
   let p13:=nn (fun hu=>k13 p12 hu p4)
   let p14:=fun hu=>k430 hu a7 a4 a5
   let p15:=fun hu=>k377 hu p14 p10 a4
   let p16:=nn (fun hu=>k80 hu p8 p15)
   let p17:=fun hu=>k154 hu p16
   let p18:=nn (fun hu=>k449 p10 p14 hu a4 a6)
   let p19:=fun hu=>k262 p18 hu
   let p20:=nn (fun hu=>k412 p10 a1 hu p17 p8 p19 p14 a4 p1)
   k152 p13 p20
  have k547:c 17 ≠ 1 → c 38 ≠ 2 → c 48 ≠ 1 → c 29 ≠ 0 → c 16 = 2 → c 35 ≠ 1 → c 47 ≠ 2 → c 43 = 2 → c 45 = 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k223 a4 hu
   let p1:=fun hu=>k537 hu a3 p0 a5 a7
   let p2:=fun hu=>k546 hu a1 a2 p1 a5 a6 a7 a9
   let p3:=nn (fun hu=>k30 hu a0 p2)
   let p4:=nn (fun hu=>k472 p3 a1 hu a2)
   let p5:=fun hu=>k57 p4 hu
   let p6:=fun hu=>k336 hu a8
   let p7:=fun hu=>k540 hu a1 p5 p6
   let p8:=nn (fun hu=>k544 p7 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
   let p9:=fun hu=>k343 hu p8
   let p10:=fun hu=>k203 p3 hu
   let p11:=nn (fun hu=>k88 p10 a2 hu)
   let p12:=fun hu=>k308 hu p11
   let p13:=nn (fun hu=>k32 hu p9 p12)
   let p14:=fun hu=>k324 hu p13
   let p15:=fun hu=>k103 hu a8
   let p16:=fun hu=>k83 a8 hu
   let p17:=fun hu=>k387 hu p15 p16 p7
   let p18:=nn (fun hu=>k399 p8 p17 hu)
   let p19:=fun hu=>k126 p18 hu
   let p20:=nn (fun hu=>k21 p14 hu p19)
   let p21:=fun hu=>k276 hu p20
   let p22:=fun hu=>k134 hu p11
   let p23:=nn (fun hu=>k2 hu p21 p22)
   let p24:=fun hu=>k535 hu p19 p21 a3
   let p25:=nn (fun hu=>k52 hu p1 p24)
   k348 p23 p25
  have k548:c 28 = 0 → c 9 ≠ 0 → c 17 = 1 → c 48 ≠ 1 → c 44 ≠ 1 → c 5 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k327 hu a0
   let p1:=fun hu=>k264 hu a2
   let p2:=nn (fun hu=>k13 p0 p1 hu)
   let p3:=fun hu=>k298 p2 hu
   let p4:=fun hu=>k440 hu a4 p3 a1
   let p5:=fun hu=>k31 hu a2
   let p6:=fun hu=>k83 a6 hu
   let p7:=fun hu=>k336 hu a6
   let p8:=nn (fun hu=>k460 a0 hu p5 p6 p7 a3)
   let p9:=fun hu=>k313 hu p8
   k10 p4 p9 a5
  have k549:c 30 = 0 → c 3 ≠ 1 → c 6 ≠ 1 → c 43 = 2 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k216 hu a3
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k249 p2 hu
   let p4:=fun hu=>k260 hu a0
   let p5:=nn (fun hu=>k7 p4 a1 hu)
   let p6:=fun hu=>k176 p5 hu
   let p7:=fun hu=>k144 hu a0
   let p8:=fun hu=>k440 hu p3 p6 p7
   let p9:=fun hu=>k305 hu a3
   let p10:=nn (fun hu=>k10 p8 hu p9)
   let p11:=fun hu=>k294 p10 hu
   let p12:=nn (fun hu=>k72 hu p11 p6)
   let p13:=fun hu=>k296 hu p12
   let p14:=fun hu=>k313 p10 hu
   let p15:=nn (fun hu=>k37 a4 p14 hu)
   let p16:=fun hu=>k153 hu p15
   k13 p13 a2 p16
  have k550:c 40 = 0 → c 6 ≠ 1 → c 5 ≠ 2 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a2)
   let p2:=fun hu=>k313 p1 hu
   let p3:=fun hu=>k296 hu a0
   let p4:=nn (fun hu=>k13 p3 a1 hu)
   let p5:=fun hu=>k153 p4 hu
   k37 a3 p2 p5
  have k551:c 17 = 1 → c 48 ≠ 1 → c 31 ≠ 1 → c 35 ≠ 1 → c 47 ≠ 2 → c 43 = 2 → c 45 = 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k264 hu a0
   let p1:=fun hu=>k305 hu a5
   let p2:=fun hu=>k239 hu a6
   let p3:=fun hu=>k550 hu p0 p1 p2
   let p4:=nn (fun hu=>k521 a3 p3 hu a5 a7 a4)
   let p5:=nn (fun hu=>k549 p4 hu p0 a5 p2)
   let p6:=fun hu=>k8 p5 hu
   let p7:=nn (fun hu=>k429 p4 p6 a2 hu)
   let p8:=fun hu=>k218 p7 hu
   let p9:=fun hu=>k144 hu p4
   let p10:=fun hu=>k360 hu
   let p11:=fun hu=>k216 hu a5
   let p12:=nn (fun hu=>k23 p10 hu p11)
   let p13:=fun hu=>k249 p12 hu
   let p14:=fun hu=>k548 hu p9 a0 a1 p13 p1 a6
   let p15:=fun hu=>k281 p5 hu
   let p16:=nn (fun hu=>k43 p14 p15 hu)
   let p17:=fun hu=>k356 p16 hu
   k88 p8 a1 p17
  have k552:c 43 = 2 → c 11 ≠ 2 → c 45 = 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k216 hu a0
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k180 hu p2
   let p4:=nn (fun hu=>k532 hu p3 a1 a3)
   let p5:=fun hu=>k541 hu p4 a0 a2 a3
   let p6:=fun hu=>k192 p4 hu
   let p7:=fun hu=>k530 hu
   let p8:=nn (fun hu=>k92 hu p6 p7)
   let p9:=fun hu=>k266 hu p8
   let p10:=fun hu=>k243 hu p4
   let p11:=fun hu=>k87 p4 hu
   let p12:=fun hu=>k430 hu a3 p10 p11
   let p13:=fun hu=>k537 hu p9 p12 p10 a0
   let p14:=fun hu=>k551 hu p5 p13 p10 p11 a0 a2 a3
   let p15:=fun hu=>k239 hu a2
   let p16:=fun hu=>k539 hu p14 p10 p11 a0 p15 a3
   let p17:=fun hu=>k207 hu p4
   let p18:=nn (fun hu=>k28 a3 p17 hu)
   k547 p14 p16 p5 p9 p18 p10 p11 a0 a2 a3
  have k553:c 31 ≠ 1 → c 38 ≠ 2 → c 48 ≠ 1 → c 0 ≠ 1 → c 31 ≠ 0 → c 17 ≠ 1 → c 43 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k304 hu a6
   let p1:=nn (fun hu=>k52 a4 a0 hu)
   let p2:=fun hu=>k350 hu p1
   let p3:=nn (fun hu=>k2 hu a3 p2)
   let p4:=fun hu=>k132 p3 hu
   let p5:=nn (fun hu=>k88 p4 a2 hu)
   let p6:=fun hu=>k205 hu p5
   let p7:=nn (fun hu=>k30 hu a5 p6)
   let p8:=fun hu=>k233 p7 hu
   let p9:=nn (fun hu=>k68 p8 hu a1)
   let p10:=fun hu=>k316 hu p9
   let p11:=nn (fun hu=>k37 a7 p10 hu)
   let p12:=fun hu=>k314 hu p11
   let p13:=nn (fun hu=>k10 hu p0 p12)
   let p14:=fun hu=>k154 p13 hu
   let p15:=fun hu=>k360 hu
   let p16:=fun hu=>k215 hu a6
   let p17:=nn (fun hu=>k23 p15 p16 hu)
   let p18:=fun hu=>k250 p17 hu
   let p19:=nn (fun hu=>k80 p14 hu p18)
   let p20:=fun hu=>k97 hu p19
   let p21:=fun hu=>k293 p13 hu
   let p22:=fun hu=>k263 hu p7
   let p23:=fun hu=>k153 hu p11
   let p24:=nn (fun hu=>k13 p22 hu p23)
   let p25:=fun hu=>k297 p24 hu
   let p26:=nn (fun hu=>k72 p21 p25 hu)
   let p27:=fun hu=>k95 hu p26
   let p28:=nn (fun hu=>k17 hu p20 p27)
   let p29:=fun hu=>k199 hu p5
   let p30:=nn (fun hu=>k488 p24 hu a2 p8 p29)
   let p31:=fun hu=>k176 hu p26
   let p32:=nn (fun hu=>k494 p30 p31 a2 a0 hu)
   k144 p28 p32
  have k554:c 40 = 1 → c 3 ≠ 0 → c 33 ≠ 1 → c 38 ≠ 2 → c 48 ≠ 1 → c 17 ≠ 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k175 hu a0
   let p1:=nn (fun hu=>k7 a1 p0 hu)
   let p2:=fun hu=>k143 p1 hu
   let p3:=nn (fun hu=>k60 hu a2 p2)
   let p4:=fun hu=>k218 p3 hu
   let p5:=nn (fun hu=>k88 p4 a4 hu)
   let p6:=fun hu=>k205 hu p5
   let p7:=nn (fun hu=>k30 hu a5 p6)
   let p8:=fun hu=>k233 p7 hu
   let p9:=nn (fun hu=>k68 p8 hu a3)
   let p10:=fun hu=>k316 hu p9
   let p11:=fun hu=>k263 hu p7
   let p12:=fun hu=>k297 hu a0
   let p13:=nn (fun hu=>k13 p11 p12 hu)
   let p14:=fun hu=>k153 p13 hu
   k37 a6 p10 p14
  have k555:c 40 ≠ 0 → c 40 ≠ 1 → c 9 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k304 hu a3
   let p1:=nn (fun hu=>k72 a0 a1 hu)
   let p2:=fun hu=>k95 hu p1
   let p3:=fun hu=>k393 hu a0 p0 p2
   let p4:=nn (fun hu=>k17 a2 hu p2)
   let p5:=fun hu=>k97 p4 hu
   let p6:=fun hu=>k360 hu
   let p7:=fun hu=>k215 hu a3
   let p8:=nn (fun hu=>k23 p6 p7 hu)
   let p9:=fun hu=>k250 p8 hu
   k80 p3 p5 p9
  have k556:c 6 ≠ 1 → c 40 = 0 → c 38 ≠ 2 → c 17 ≠ 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k296 hu a1
   let p1:=nn (fun hu=>k13 p0 a0 hu)
   let p2:=fun hu=>k265 p1 hu
   let p3:=nn (fun hu=>k30 hu a3 p2)
   let p4:=fun hu=>k233 p3 hu
   let p5:=fun hu=>k153 p1 hu
   let p6:=nn (fun hu=>k37 a4 hu p5)
   let p7:=fun hu=>k316 p6 hu
   k68 p4 p7 a2
  have k557:c 38 ≠ 2 → c 48 ≠ 1 → c 0 ≠ 1 → c 31 ≠ 0 → c 30 ≠ 2 → c 17 ≠ 1 → c 43 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k553 hu a0 a1 a2 a3 a5 a6 a7)
   let p1:=fun hu=>k122 hu p0
   let p2:=nn (fun hu=>k49 hu p1 a4)
   let p3:=fun hu=>k260 hu p2
   let p4:=fun hu=>k228 p0 hu
   let p5:=fun hu=>k554 hu p3 p4 a0 a1 a5 a7
   let p6:=fun hu=>k144 hu p2
   let p7:=nn (fun hu=>k555 hu p5 p6 a6)
   let p8:=fun hu=>k293 hu p7
   let p9:=fun hu=>k304 hu a6
   let p10:=nn (fun hu=>k10 p8 p9 hu)
   let p11:=nn (fun hu=>k556 hu p7 a0 a5 a7)
   let p12:=fun hu=>k152 p11 hu
   let p13:=nn (fun hu=>k37 a7 p12 hu)
   k314 p10 p13
  have k558:c 48 ≠ 1 → c 19 ≠ 1 → c 0 ≠ 1 → c 31 ≠ 0 → c 34 ≠ 2 → c 30 ≠ 2 → c 17 ≠ 1 → c 12 ≠ 0 → c 43 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k557 hu a0 a2 a3 a5 a6 a8 a9)
   let p1:=fun hu=>k235 hu p0
   let p2:=nn (fun hu=>k30 hu a6 p1)
   let p3:=fun hu=>k203 p2 hu
   let p4:=nn (fun hu=>k88 p3 a0 hu)
   let p5:=fun hu=>k308 hu p4
   let p6:=nn (fun hu=>k32 hu a1 p5)
   let p7:=fun hu=>k342 p6 hu
   let p8:=nn (fun hu=>k63 p7 hu a4)
   let p9:=fun hu=>k270 p8 hu
   let p10:=fun hu=>k247 p4 hu
   let p11:=nn (fun hu=>k91 hu p9 p10)
   let p12:=fun hu=>k137 hu p11
   let p13:=fun hu=>k292 hu p0
   let p14:=fun hu=>k363 hu a7 p13
   let p15:=fun hu=>k130 hu p8
   let p16:=nn (fun hu=>k20 a7 p15 hu)
   let p17:=fun hu=>k179 p16 hu
   k67 p12 p14 p17
  have k559:c 37 = 2 → c 49 ≠ 1 → c 34 ≠ 2 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=nn (fun hu=>k91 hu a1 p0)
   let p2:=fun hu=>k269 hu p1
   let p3:=fun hu=>k179 hu a0
   let p4:=nn (fun hu=>k20 a3 hu p3)
   let p5:=fun hu=>k130 p4 hu
   k63 p2 p5 a2
  have k560:c 40 ≠ 1 → c 40 ≠ 0 → c 33 ≠ 1 → c 31 ≠ 0 → c 30 ≠ 2 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k555 a1 a0 hu a5)
   let p1:=nn (fun hu=>k72 a1 a0 hu)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k385 hu p2 a3 a2
   let p4:=nn (fun hu=>k49 hu p3 a4)
   k144 p0 p4
  have k561:c 23 = 2 → c 28 ≠ 1 → c 33 ≠ 1 → c 31 ≠ 0 → c 30 ≠ 2 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k304 hu a5
   let p1:=fun hu=>k314 hu a0
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k293 p2 hu
   let p4:=nn (fun hu=>k560 hu p3 a2 a3 a4 a5)
   let p5:=fun hu=>k175 hu p4
   let p6:=fun hu=>k297 hu p4
   let p7:=fun hu=>k153 hu a0
   let p8:=nn (fun hu=>k13 hu p6 p7)
   let p9:=fun hu=>k327 p8 hu
   let p10:=nn (fun hu=>k43 p9 a1 hu)
   let p11:=fun hu=>k282 hu p10
   let p12:=nn (fun hu=>k7 hu p5 p11)
   let p13:=fun hu=>k385 hu p11 a3 a2
   let p14:=nn (fun hu=>k49 hu p13 a4)
   k260 p12 p14
  have k562:c 38 ≠ 2 → c 28 ≠ 1 → c 33 ≠ 1 → c 31 ≠ 0 → c 30 ≠ 2 → c 17 ≠ 1 → c 43 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k561 hu a1 a2 a3 a4 a6
   let p1:=nn (fun hu=>k37 a7 hu p0)
   let p2:=fun hu=>k152 hu p1
   let p3:=fun hu=>k556 p2 hu a0 a5 a7
   let p4:=nn (fun hu=>k560 hu p3 a2 a3 a4 a6)
   let p5:=fun hu=>k175 hu p4
   let p6:=fun hu=>k316 p1 hu
   let p7:=nn (fun hu=>k68 hu p6 a0)
   let p8:=fun hu=>k233 hu p7
   let p9:=nn (fun hu=>k30 p8 a5 hu)
   let p10:=fun hu=>k265 hu p9
   let p11:=nn (fun hu=>k13 hu p2 p10)
   let p12:=fun hu=>k327 p11 hu
   let p13:=nn (fun hu=>k43 p12 a1 hu)
   let p14:=fun hu=>k282 hu p13
   let p15:=nn (fun hu=>k7 hu p5 p14)
   let p16:=fun hu=>k385 hu p14 a3 a2
   let p17:=nn (fun hu=>k49 hu p16 a4)
   k260 p15 p17
  have k563:c 19 ≠ 1 → c 0 ≠ 1 → c 23 ≠ 0 → c 31 ≠ 0 → c 34 ≠ 2 → c 30 ≠ 2 → c 17 ≠ 1 → c 12 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k558 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
   let p1:=fun hu=>k355 hu p0
   let p2:=fun hu=>k219 hu p0
   let p3:=nn (fun hu=>k562 hu p1 p2 a3 a5 a6 a8 a2)
   let p4:=fun hu=>k292 hu p3
   let p5:=fun hu=>k198 hu p0
   let p6:=fun hu=>k70 hu p3
   let p7:=fun hu=>k246 p0 hu
   let p8:=fun hu=>k559 hu p7 a4 a7
   k421 p4 p5 p6 a7 p8
  have k564:c 47 = 0 → c 35 ≠ 1 → c 17 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → c 43 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=fun hu=>k507 a3 hu
   let p2:=nn (fun hu=>k92 p0 hu p1)
   let p3:=fun hu=>k267 hu p2
   let p4:=fun hu=>k242 hu a0
   let p5:=nn (fun hu=>k65 p4 a1 hu)
   let p6:=fun hu=>k226 hu p5
   let p7:=nn (fun hu=>k45 hu p3 p6)
   let p8:=fun hu=>k171 hu p7
   let p9:=fun hu=>k408 p8 hu
   let p10:=fun hu=>k258 hu p2
   let p11:=nn (fun hu=>k16 a4 p10 hu)
   let p12:=fun hu=>k126 p11 hu
   let p13:=nn (fun hu=>k21 p9 hu p12)
   let p14:=fun hu=>k325 p13 hu
   let p15:=fun hu=>k276 hu p13
   let p16:=fun hu=>k345 p7 hu
   let p17:=fun hu=>k202 p11 hu
   let p18:=fun hu=>k323 hu p5
   k563 p14 p15 a6 p16 p17 p18 a2 a3 a5
  have k565:c 48 = 1 → c 34 ≠ 2 → c 38 = 2 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 hu a2
   let p1:=fun hu=>k198 hu a0
   let p2:=fun hu=>k70 hu a2
   let p3:=nn (fun hu=>k421 p0 p1 p2 a3 hu)
   let p4:=fun hu=>k246 a0 hu
   k559 p3 p4 a1 a3
  have k566:c 49 ≠ 1 → c 49 ≠ 2 → c 34 ≠ 2 → c 37 ≠ 1 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k91 hu a0 a1)
   let p1:=fun hu=>k137 hu p0
   let p2:=fun hu=>k559 hu a0 a2 a4
   k67 p1 a3 p2
  have k567:c 15 = 1 → c 13 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k255 a0 hu
   let p1:=fun hu=>k184 a1 hu
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k330 p2 hu
   let p4:=fun hu=>k168 p2 hu
   let p5:=fun hu=>k157 hu p2
   let p6:=fun hu=>k319 hu a0
   let p7:=nn (fun hu=>k9 p5 p6 hu)
   let p8:=fun hu=>k162 p7 hu
   let p9:=nn (fun hu=>k40 p4 hu p8)
   let p10:=fun hu=>k213 p9 hu
   let p11:=nn (fun hu=>k75 p3 p10 hu)
   let p12:=fun hu=>k114 hu p2
   let p13:=fun hu=>k165 hu a1
   let p14:=nn (fun hu=>k18 p12 hu p13)
   let p15:=fun hu=>k112 p14 hu
   let p16:=fun hu=>k274 p7 hu
   let p17:=nn (fun hu=>k71 hu p15 p16)
   let p18:=fun hu=>k188 p17 hu
   let p19:=fun hu=>k334 a0 hu
   let p20:=nn (fun hu=>k85 p18 p19 hu)
   k108 p11 p20
  have k568:c 34 ≠ 2 → c 15 ≠ 2 → c 0 ≠ 1 → c 48 ≠ 0 → c 38 = 2 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k565 hu a0 a4 a5
   let p1:=nn (fun hu=>k88 a3 p0 hu)
   let p2:=fun hu=>k134 hu p1
   let p3:=nn (fun hu=>k2 hu a2 p2)
   let p4:=fun hu=>k275 p3 hu
   let p5:=fun hu=>k247 p1 hu
   let p6:=fun hu=>k292 hu a4
   let p7:=fun hu=>k363 hu a5 p6
   let p8:=nn (fun hu=>k566 hu p5 a0 p7 a5)
   let p9:=fun hu=>k270 hu p8
   let p10:=nn (fun hu=>k63 hu p9 a0)
   let p11:=fun hu=>k342 hu p10
   let p12:=fun hu=>k308 hu p1
   let p13:=nn (fun hu=>k32 p11 hu p12)
   let p14:=fun hu=>k325 hu p13
   let p15:=nn (fun hu=>k21 p4 p14 hu)
   let p16:=fun hu=>k567 hu p15
   let p17:=nn (fun hu=>k24 hu p16 a1)
   let p18:=nn (fun hu=>k436 p17 hu p4)
   let p19:=fun hu=>k115 hu p18
   let p20:=fun hu=>k165 hu p15
   let p21:=nn (fun hu=>k18 hu p19 p20)
   let p22:=fun hu=>k111 p21 hu
   let p23:=fun hu=>k318 hu p17
   let p24:=fun hu=>k158 hu p18
   let p25:=nn (fun hu=>k9 p23 p24 hu)
   let p26:=fun hu=>k274 p25 hu
   let p27:=nn (fun hu=>k71 p22 hu p26)
   let p28:=fun hu=>k333 p17 hu
   let p29:=nn (fun hu=>k369 hu p17)
   let p30:=fun hu=>k212 p29 hu
   let p31:=fun hu=>k331 p18 hu
   let p32:=nn (fun hu=>k75 p30 p31 hu)
   let p33:=fun hu=>k108 p32 hu
   let p34:=nn (fun hu=>k85 p28 hu p33)
   k189 p27 p34
  have k569:c 13 = 2 → c 15 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k567 hu a0
   let p1:=nn (fun hu=>k24 hu p0 a1)
   let p2:=fun hu=>k22 hu a0
   let p3:=nn (fun hu=>k436 p1 hu p2)
   let p4:=fun hu=>k115 hu p3
   let p5:=fun hu=>k165 hu a0
   let p6:=nn (fun hu=>k18 hu p4 p5)
   let p7:=fun hu=>k111 p6 hu
   let p8:=fun hu=>k318 hu p1
   let p9:=fun hu=>k158 hu p3
   let p10:=nn (fun hu=>k9 p8 p9 hu)
   let p11:=fun hu=>k274 p10 hu
   let p12:=nn (fun hu=>k71 p7 hu p11)
   let p13:=fun hu=>k333 p1 hu
   let p14:=nn (fun hu=>k369 hu p1)
   let p15:=fun hu=>k212 p14 hu
   let p16:=fun hu=>k331 p3 hu
   let p17:=nn (fun hu=>k75 p15 p16 hu)
   let p18:=fun hu=>k108 p17 hu
   let p19:=nn (fun hu=>k85 p13 hu p18)
   k189 p12 p19
  have k570:c 31 = 1 → c 48 ≠ 0 → c 38 = 2 → c 29 ≠ 0 → c 21 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k149 hu a4
   let p1:=fun hu=>k346 hu a0
   let p2:=nn (fun hu=>k45 a3 p1 hu)
   let p3:=fun hu=>k173 hu p2
   let p4:=fun hu=>k349 hu a0
   let p5:=fun hu=>k210 hu a4
   let p6:=nn (fun hu=>k568 hu p3 p4 a1 a2 p5)
   let p7:=fun hu=>k202 hu p6
   let p8:=nn (fun hu=>k16 p0 hu p7)
   let p9:=fun hu=>k125 p8 hu
   let p10:=fun hu=>k569 hu p3
   let p11:=nn (fun hu=>k21 hu p9 p10)
   let p12:=fun hu=>k324 p11 hu
   let p13:=fun hu=>k344 hu p6
   let p14:=nn (fun hu=>k32 p12 hu p13)
   let p15:=fun hu=>k307 p14 hu
   let p16:=fun hu=>k275 hu p11
   let p17:=nn (fun hu=>k2 p16 p4 hu)
   let p18:=fun hu=>k134 p17 hu
   k88 a1 p15 p18
  have k571:c 35 ≠ 1 → c 17 ≠ 1 → c 21 = 0 → c 47 ≠ 1 → c 43 = 1 → c 23 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k210 hu a2
   let p2:=fun hu=>k149 hu a2
   let p3:=fun hu=>k564 hu a0 a1 p1 p2 a4 a5
   let p4:=nn (fun hu=>k86 p3 a3 hu)
   let p5:=fun hu=>k244 hu p4
   let p6:=nn (fun hu=>k65 hu a0 p5)
   let p7:=fun hu=>k100 p6 hu
   let p8:=fun hu=>k208 hu p4
   let p9:=nn (fun hu=>k28 a6 hu p8)
   let p10:=fun hu=>k222 p9 hu
   let p11:=nn (fun hu=>k73 p7 p10 hu)
   let p12:=fun hu=>k186 hu p11
   let p13:=nn (fun hu=>k34 p0 hu p12)
   let p14:=fun hu=>k278 p13 hu
   let p15:=fun hu=>k360 hu
   let p16:=fun hu=>k215 hu a4
   let p17:=nn (fun hu=>k23 p15 p16 hu)
   let p18:=fun hu=>k250 p17 hu
   let p19:=nn (fun hu=>k80 hu p14 p18)
   let p20:=fun hu=>k304 hu a4
   let p21:=fun hu=>k289 hu p11
   let p22:=nn (fun hu=>k393 p19 hu p20 p21)
   let p23:=fun hu=>k296 hu p22
   let p24:=fun hu=>k154 hu p19
   let p25:=nn (fun hu=>k10 p24 p20 hu)
   let p26:=fun hu=>k314 p25 hu
   let p27:=nn (fun hu=>k37 a5 hu p26)
   let p28:=fun hu=>k152 hu p27
   let p29:=nn (fun hu=>k13 p23 p28 hu)
   let p30:=fun hu=>k321 hu p6
   let p31:=nn (fun hu=>k492 p29 hu p24 p30 p11)
   let p32:=nn (fun hu=>k556 p28 p22 hu a1 a5)
   let p33:=fun hu=>k235 hu p32
   let p34:=nn (fun hu=>k30 hu a1 p33)
   let p35:=fun hu=>k203 p34 hu
   let p36:=fun hu=>k224 hu p6
   let p37:=fun hu=>k570 hu p35 p32 p36 a2
   let p38:=fun hu=>k96 hu p19
   let p39:=nn (fun hu=>k17 p38 hu p21)
   let p40:=fun hu=>k145 p39 hu
   let p41:=nn (fun hu=>k49 p30 p40 hu)
   let p42:=fun hu=>k123 p41 hu
   let p43:=nn (fun hu=>k52 hu p37 p42)
   let p44:=fun hu=>k227 p43 hu
   let p45:=fun hu=>k487 hu p24 p30 p11
   let p46:=nn (fun hu=>k474 p31 p44 p45 hu)
   let p47:=fun hu=>k307 hu p46
   let p48:=nn (fun hu=>k565 p46 hu p32 p1)
   let p49:=fun hu=>k344 hu p48
   let p50:=nn (fun hu=>k32 hu p47 p49)
   let p51:=fun hu=>k324 hu p50
   let p52:=fun hu=>k202 hu p48
   let p53:=nn (fun hu=>k16 p2 hu p52)
   let p54:=fun hu=>k125 p53 hu
   let p55:=fun hu=>k348 hu p43
   let p56:=fun hu=>k64 hu p48
   let p57:=fun hu=>k271 p48 hu
   let p58:=nn (fun hu=>k482 p46 p55 hu p56 p57)
   let p59:=fun hu=>k567 p58 hu
   k21 p51 p54 p59
  have k572:c 40 = 0 → c 38 ≠ 2 → c 17 ≠ 1 → c 5 ≠ 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k556 hu a0 a1 a2 a4)
   let p1:=fun hu=>k152 p0 hu
   let p2:=fun hu=>k293 hu a0
   let p3:=nn (fun hu=>k10 p2 a3 hu)
   let p4:=fun hu=>k314 p3 hu
   k37 a4 p1 p4
  have k573:c 9 = 0 → c 41 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k96 a0 hu
   let p2:=nn (fun hu=>k80 p1 hu a2)
   let p3:=fun hu=>k278 hu p2
   let p4:=fun hu=>k287 a0 hu
   let p5:=nn (fun hu=>k73 p4 a1 hu)
   let p6:=fun hu=>k186 hu p5
   k34 p0 p3 p6
  have k574:c 30 ≠ 2 → c 34 ≠ 2 → c 19 ≠ 1 → c 0 ≠ 1 → c 30 ≠ 1 → c 17 ≠ 1 → c 12 ≠ 0 → c 43 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k49 hu a4 a0)
   let p1:=fun hu=>k121 p0 hu
   k563 a2 a3 a8 p1 a1 a0 a5 a6 a7
  have k575:c 13 ≠ 0 → c 13 ≠ 2 → c 9 ≠ 0 → c 30 ≠ 1 → c 17 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → c 43 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k21 a0 hu a1)
   let p1:=fun hu=>k125 hu p0
   let p2:=nn (fun hu=>k16 a6 p1 hu)
   let p3:=fun hu=>k202 p2 hu
   let p4:=fun hu=>k325 p0 hu
   let p5:=fun hu=>k276 hu p0
   let p6:=nn (fun hu=>k574 hu p3 p4 p5 a3 a4 a5 a7 a8)
   let p7:=fun hu=>k146 hu p6
   let p8:=nn (fun hu=>k17 a2 hu p7)
   let p9:=fun hu=>k94 p8 hu
   let p10:=nn (fun hu=>k555 hu p9 a2 a7)
   let p11:=fun hu=>k304 hu a7
   let p12:=nn (fun hu=>k572 p10 hu a4 p11 a8)
   let p13:=fun hu=>k235 hu p12
   let p14:=nn (fun hu=>k30 hu a4 p13)
   let p15:=nn (fun hu=>k533 a0 hu a1)
   let p16:=fun hu=>k27 p15 hu
   let p17:=nn (fun hu=>k568 p3 p16 p5 hu p12 a5)
   k203 p14 p17
  have k576:c 38 = 2 → c 0 ≠ 1 → c 34 ≠ 2 → c 15 ≠ 2 → c 17 ≠ 1 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k235 hu a0
   let p1:=nn (fun hu=>k30 hu a4 p0)
   let p2:=nn (fun hu=>k568 a2 a3 a1 hu a0 a5)
   k203 p1 p2
  have k577:c 0 ≠ 1 → c 34 ≠ 2 → c 15 ≠ 2 → c 9 ≠ 0 → c 30 ≠ 1 → c 17 ≠ 1 → c 12 ≠ 0 → c 43 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k576 hu a0 a1 a2 a5 a6
   let p1:=fun hu=>k304 hu a7
   let p2:=fun hu=>k572 hu p0 a5 p1 a8
   let p3:=nn (fun hu=>k555 p2 hu a3 a7)
   let p4:=fun hu=>k94 hu p3
   let p5:=nn (fun hu=>k17 a3 p4 hu)
   let p6:=fun hu=>k146 p5 hu
   let p7:=nn (fun hu=>k574 p6 a1 hu a0 a4 a5 a6 a7 a8)
   let p8:=fun hu=>k307 p7 hu
   let p9:=nn (fun hu=>k49 hu a4 p6)
   let p10:=fun hu=>k121 p9 hu
   k557 p0 p8 a0 p10 p6 a5 a7 a8
  have k578:c 0 = 1 → c 31 ≠ 2 → c 9 ≠ 0 → c 30 ≠ 1 → c 17 ≠ 1 → c 43 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k349 a0 hu
   let p1:=nn (fun hu=>k52 hu p0 a1)
   let p2:=fun hu=>k227 p1 hu
   let p3:=fun hu=>k121 hu p1
   let p4:=nn (fun hu=>k49 p3 a3 hu)
   let p5:=fun hu=>k262 hu p4
   let p6:=fun hu=>k133 a0 hu
   let p7:=fun hu=>k474 hu p2 p5 p6
   let p8:=fun hu=>k146 hu p4
   let p9:=nn (fun hu=>k17 a2 hu p8)
   let p10:=fun hu=>k94 p9 hu
   let p11:=nn (fun hu=>k555 hu p10 a2 a5)
   let p12:=nn (fun hu=>k418 p11 p3 p8 hu)
   let p13:=fun hu=>k281 p12 hu
   let p14:=fun hu=>k296 hu p11
   let p15:=fun hu=>k304 hu a5
   let p16:=nn (fun hu=>k572 p11 hu a4 p15 a6)
   let p17:=fun hu=>k70 hu p16
   let p18:=fun hu=>k286 hu p16
   let p19:=fun hu=>k488 hu p7 p6 p17 p18
   let p20:=nn (fun hu=>k13 p14 p19 hu)
   let p21:=fun hu=>k329 p20 hu
   k43 p7 p13 p21
  have k579:c 13 = 0 → c 9 ≠ 0 → c 30 ≠ 1 → c 29 ≠ 1 → c 17 ≠ 1 → c 12 ≠ 0 → c 43 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k275 hu a0
   let p1:=nn (fun hu=>k408 hu a0)
   let p2:=fun hu=>k25 p1 hu
   let p3:=fun hu=>k171 p1 hu
   let p4:=nn (fun hu=>k45 p3 a3 hu)
   let p5:=fun hu=>k347 p4 hu
   let p6:=fun hu=>k578 hu p5 a1 a2 a4 a6 a7
   let p7:=fun hu=>k26 p1 hu
   let p8:=nn (fun hu=>k577 p6 hu p7 a1 a2 a4 a5 a6 a7)
   let p9:=fun hu=>k64 hu p8
   let p10:=fun hu=>k271 p8 hu
   let p11:=fun hu=>k482 hu p0 p2 p9 p10
   let p12:=nn (fun hu=>k2 p0 p6 hu)
   let p13:=fun hu=>k134 p12 hu
   let p14:=nn (fun hu=>k88 hu p11 p13)
   let p15:=fun hu=>k203 hu p14
   let p16:=nn (fun hu=>k30 p15 a4 hu)
   let p17:=fun hu=>k235 p16 hu
   let p18:=fun hu=>k304 hu a6
   let p19:=fun hu=>k572 hu p17 a4 p18 a7
   let p20:=nn (fun hu=>k555 p19 hu a1 a6)
   let p21:=fun hu=>k94 hu p20
   let p22:=nn (fun hu=>k17 a1 p21 hu)
   let p23:=fun hu=>k146 p22 hu
   let p24:=nn (fun hu=>k49 hu a2 p23)
   let p25:=nn (fun hu=>k557 p17 p11 p6 hu p23 a4 a6 a7)
   k121 p24 p25
  have k580:c 17 ≠ 1 → c 21 = 0 → c 47 ≠ 1 → c 43 = 1 → c 23 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k571 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k225 hu p0
   let p2:=fun hu=>k101 p0 hu
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k215 hu a3
   let p5:=nn (fun hu=>k23 p3 p4 hu)
   let p6:=fun hu=>k250 p5 hu
   let p7:=fun hu=>k573 hu p2 p6
   let p8:=fun hu=>k322 hu p0
   let p9:=fun hu=>k210 hu a1
   let p10:=fun hu=>k579 hu p7 p8 p1 a0 p9 a3 a4
   let p11:=fun hu=>k149 hu a1
   let p12:=nn (fun hu=>k575 p10 hu p7 p8 a0 p9 p11 a3 a4)
   let p13:=nn (fun hu=>k569 p12 hu)
   let p14:=fun hu=>k173 p13 hu
   let p15:=nn (fun hu=>k45 hu p1 p14)
   let p16:=fun hu=>k126 hu p12
   let p17:=nn (fun hu=>k16 p11 hu p16)
   let p18:=fun hu=>k258 p17 hu
   let p19:=fun hu=>k507 p9 hu
   let p20:=nn (fun hu=>k92 hu p18 p19)
   k266 p15 p20
  have k581:c 15 = 2 → c 6 ≠ 1 → c 48 ≠ 1 → c 8 ≠ 0 → c 47 ≠ 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k26 hu a0
   let p1:=fun hu=>k408 p0 hu
   let p2:=fun hu=>k27 hu a0
   let p3:=nn (fun hu=>k533 p1 p2 hu)
   let p4:=fun hu=>k126 hu p3
   let p5:=nn (fun hu=>k16 a3 hu p4)
   let p6:=fun hu=>k258 p5 hu
   let p7:=fun hu=>k525 a2 hu
   let p8:=nn (fun hu=>k92 hu p6 p7)
   let p9:=fun hu=>k191 hu p8
   let p10:=nn (fun hu=>k86 p9 a4 hu)
   let p11:=fun hu=>k208 hu p10
   let p12:=nn (fun hu=>k28 a6 hu p11)
   let p13:=fun hu=>k222 p12 hu
   let p14:=fun hu=>k360 hu
   let p15:=fun hu=>k215 hu a5
   let p16:=nn (fun hu=>k23 p14 p15 hu)
   let p17:=fun hu=>k250 p16 hu
   let p18:=fun hu=>k573 hu p13 p17
   let p19:=fun hu=>k266 hu p8
   let p20:=fun hu=>k173 a0 hu
   let p21:=nn (fun hu=>k45 p19 hu p20)
   let p22:=fun hu=>k225 p21 hu
   let p23:=fun hu=>k244 hu p10
   let p24:=nn (fun hu=>k65 hu p22 p23)
   let p25:=fun hu=>k100 p24 hu
   let p26:=nn (fun hu=>k73 p25 p13 hu)
   let p27:=fun hu=>k289 hu p26
   let p28:=nn (fun hu=>k17 p18 hu p27)
   let p29:=fun hu=>k94 p28 hu
   let p30:=nn (fun hu=>k555 hu p29 p18 a5)
   let p31:=fun hu=>k296 hu p30
   let p32:=nn (fun hu=>k13 p31 a1 hu)
   let p33:=fun hu=>k321 hu p24
   let p34:=fun hu=>k145 p28 hu
   let p35:=nn (fun hu=>k49 p33 p34 hu)
   let p36:=fun hu=>k262 hu p35
   let p37:=fun hu=>k346 p21 hu
   let p38:=fun hu=>k494 hu p36 a2 p37 p33
   let p39:=fun hu=>k97 p28 hu
   let p40:=nn (fun hu=>k80 hu p39 p17)
   let p41:=fun hu=>k154 hu p40
   k492 p32 p38 p41 p33 p26
  have k582:c 48 ≠ 0 → c 34 ≠ 2 → c 19 ≠ 1 → c 0 ≠ 1 → c 15 ≠ 2 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k88 a0 a6 hu)
   let p1:=fun hu=>k308 hu p0
   let p2:=nn (fun hu=>k32 hu a2 p1)
   let p3:=fun hu=>k342 p2 hu
   let p4:=nn (fun hu=>k63 p3 hu a1)
   let p5:=fun hu=>k270 p4 hu
   let p6:=fun hu=>k247 p0 hu
   let p7:=fun hu=>k568 a1 a4 a3 a0 hu a7
   let p8:=nn (fun hu=>k68 hu a5 p7)
   let p9:=fun hu=>k284 hu p8
   let p10:=fun hu=>k199 hu p0
   let p11:=nn (fun hu=>k56 p9 hu p10)
   let p12:=fun hu=>k237 p11 hu
   k566 p5 p6 a1 p12 a7
  have k583:c 13 ≠ 0 → c 29 ≠ 2 → c 9 ≠ 0 → c 30 ≠ 1 → c 35 ≠ 1 → c 15 ≠ 2 → c 6 ≠ 1 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k569 hu a5
   let p1:=nn (fun hu=>k533 a0 hu p0)
   let p2:=fun hu=>k172 p1 hu
   let p3:=nn (fun hu=>k45 hu p2 a1)
   let p4:=fun hu=>k224 p3 hu
   let p5:=nn (fun hu=>k65 p4 a4 hu)
   let p6:=fun hu=>k323 hu p5
   let p7:=nn (fun hu=>k49 hu a3 p6)
   let p8:=fun hu=>k260 hu p7
   let p9:=nn (fun hu=>k21 a0 hu p0)
   let p10:=fun hu=>k125 hu p9
   let p11:=nn (fun hu=>k16 a10 p10 hu)
   let p12:=fun hu=>k202 p11 hu
   let p13:=fun hu=>k325 p9 hu
   let p14:=fun hu=>k276 hu p9
   let p15:=nn (fun hu=>k582 hu p12 p13 p14 a5 a7 a8 a9)
   let p16:=fun hu=>k218 hu p15
   let p17:=fun hu=>k345 p3 hu
   let p18:=fun hu=>k132 hu p15
   let p19:=nn (fun hu=>k2 p18 p14 hu)
   let p20:=fun hu=>k350 p19 hu
   let p21:=nn (fun hu=>k52 p17 hu p20)
   let p22:=fun hu=>k228 p21 hu
   let p23:=nn (fun hu=>k60 p16 p22 hu)
   let p24:=fun hu=>k143 hu p23
   let p25:=nn (fun hu=>k7 p8 hu p24)
   let p26:=fun hu=>k175 p25 hu
   let p27:=nn (fun hu=>k555 hu p26 a2 a11)
   let p28:=fun hu=>k296 hu p27
   let p29:=fun hu=>k354 hu p15
   let p30:=fun hu=>k281 p25 hu
   let p31:=nn (fun hu=>k43 p29 p30 hu)
   let p32:=fun hu=>k329 hu p31
   k13 p28 a6 p32
  have k584:c 29 = 1 → c 41 ≠ 1 → c 9 ≠ 0 → c 30 ≠ 1 → c 35 ≠ 1 → c 6 ≠ 1 → c 48 ≠ 1 → c 47 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=fun hu=>k525 a6 hu
   let p2:=nn (fun hu=>k92 hu p0 p1)
   let p3:=fun hu=>k191 hu p2
   let p4:=nn (fun hu=>k86 p3 a7 hu)
   let p5:=fun hu=>k244 hu p4
   let p6:=nn (fun hu=>k65 hu a4 p5)
   let p7:=fun hu=>k321 hu p6
   let p8:=nn (fun hu=>k49 p7 a3 hu)
   let p9:=fun hu=>k146 hu p8
   let p10:=nn (fun hu=>k17 a2 hu p9)
   let p11:=fun hu=>k94 p10 hu
   let p12:=nn (fun hu=>k555 hu p11 a2 a8)
   let p13:=fun hu=>k296 hu p12
   let p14:=fun hu=>k262 hu p8
   let p15:=fun hu=>k346 a0 hu
   let p16:=fun hu=>k494 hu p14 a6 p15 p7
   let p17:=fun hu=>k97 p10 hu
   let p18:=fun hu=>k360 hu
   let p19:=fun hu=>k215 hu a8
   let p20:=nn (fun hu=>k23 p18 p19 hu)
   let p21:=fun hu=>k250 p20 hu
   let p22:=nn (fun hu=>k80 hu p17 p21)
   let p23:=fun hu=>k154 hu p22
   let p24:=fun hu=>k100 p6 hu
   let p25:=nn (fun hu=>k73 p24 a1 hu)
   let p26:=fun hu=>k492 hu p16 p23 p7 p25
   k13 p13 a5 p26
  have k585:c 29 ≠ 2 → c 29 ≠ 1 → c 9 ≠ 0 → c 30 ≠ 1 → c 35 ≠ 1 → c 15 ≠ 2 → c 6 ≠ 1 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k45 hu a1 a0)
   let p1:=fun hu=>k171 hu p0
   let p2:=fun hu=>k408 p1 hu
   k583 p2 a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  have k586:c 41 ≠ 1 → c 9 ≠ 0 → c 30 ≠ 1 → c 35 ≠ 1 → c 15 ≠ 2 → c 6 ≠ 1 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → c 47 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k584 hu a0 a1 a2 a3 a5 a7 a10 a11
   let p1:=nn (fun hu=>k585 hu p0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a11)
   let p2:=fun hu=>k226 p1 hu
   let p3:=nn (fun hu=>k65 hu a3 p2)
   let p4:=fun hu=>k321 hu p3
   let p5:=nn (fun hu=>k49 p4 a2 hu)
   let p6:=fun hu=>k146 hu p5
   let p7:=nn (fun hu=>k17 a1 hu p6)
   let p8:=fun hu=>k94 p7 hu
   let p9:=nn (fun hu=>k555 hu p8 a1 a11)
   let p10:=fun hu=>k296 hu p9
   let p11:=nn (fun hu=>k13 p10 a5 hu)
   let p12:=fun hu=>k97 p7 hu
   let p13:=fun hu=>k360 hu
   let p14:=fun hu=>k215 hu a11
   let p15:=nn (fun hu=>k23 p13 p14 hu)
   let p16:=fun hu=>k250 p15 hu
   let p17:=nn (fun hu=>k80 hu p12 p16)
   let p18:=fun hu=>k154 hu p17
   let p19:=fun hu=>k100 p3 hu
   let p20:=nn (fun hu=>k73 p19 a0 hu)
   let p21:=nn (fun hu=>k492 p11 hu p18 p4 p20)
   let p22:=fun hu=>k262 hu p5
   let p23:=nn (fun hu=>k494 p21 p22 a7 hu p4)
   let p24:=fun hu=>k349 hu p23
   let p25:=fun hu=>k354 p21 hu
   let p26:=nn (fun hu=>k88 p25 a7 hu)
   let p27:=fun hu=>k134 hu p26
   let p28:=nn (fun hu=>k2 hu p24 p27)
   let p29:=fun hu=>k275 p28 hu
   let p30:=fun hu=>k569 hu a4
   let p31:=nn (fun hu=>k21 p29 hu p30)
   let p32:=fun hu=>k125 hu p31
   let p33:=nn (fun hu=>k16 a9 p32 hu)
   let p34:=fun hu=>k325 p31 hu
   let p35:=nn (fun hu=>k582 p25 hu p34 p24 a4 a6 a7 a8)
   k202 p33 p35
  have k587:c 9 ≠ 0 → c 30 ≠ 1 → c 35 ≠ 1 → c 6 ≠ 1 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → c 47 ≠ 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k581 hu a3 a5 a7 a8 a9 a10
   let p1:=nn (fun hu=>k586 hu a0 a1 a2 p0 a3 a4 a5 a6 a7 a8 a9)
   let p2:=fun hu=>k74 p1 hu
   let p3:=fun hu=>k375 hu a0 p2 a2
   let p4:=nn (fun hu=>k49 hu a1 p3)
   let p5:=fun hu=>k321 p4 hu
   let p6:=nn (fun hu=>k65 p5 a2 hu)
   let p7:=fun hu=>k226 hu p6
   let p8:=nn (fun hu=>k585 p7 hu a0 a1 a2 p0 a3 a4 a5 a6 a7 a9)
   let p9:=fun hu=>k222 hu p1
   let p10:=nn (fun hu=>k28 a10 p9 hu)
   let p11:=fun hu=>k208 p10 hu
   let p12:=nn (fun hu=>k86 hu a8 p11)
   let p13:=fun hu=>k191 p12 hu
   let p14:=fun hu=>k507 a6 hu
   let p15:=nn (fun hu=>k92 p13 hu p14)
   k267 p8 p15
  have k588:c 30 ≠ 1 → c 35 ≠ 1 → c 6 ≠ 1 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → c 47 ≠ 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k587 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
   let p1:=fun hu=>k144 p0 hu
   let p2:=nn (fun hu=>k49 p1 a0 hu)
   let p3:=fun hu=>k323 p2 hu
   let p4:=nn (fun hu=>k65 hu a1 p3)
   let p5:=fun hu=>k242 p4 hu
   let p6:=fun hu=>k360 hu
   let p7:=fun hu=>k215 hu a8
   let p8:=nn (fun hu=>k23 p6 p7 hu)
   let p9:=fun hu=>k250 p8 hu
   let p10:=nn (fun hu=>k573 p0 hu p9)
   let p11:=fun hu=>k222 hu p10
   let p12:=nn (fun hu=>k28 a9 p11 hu)
   let p13:=fun hu=>k208 p12 hu
   k86 p5 a7 p13
  have k589:c 47 = 0 → c 31 ≠ 1 → c 35 ≠ 1 → c 15 ≠ 2 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=fun hu=>k507 a6 hu
   let p2:=nn (fun hu=>k92 p0 hu p1)
   let p3:=fun hu=>k267 hu p2
   let p4:=fun hu=>k242 hu a0
   let p5:=nn (fun hu=>k65 p4 a2 hu)
   let p6:=fun hu=>k226 hu p5
   let p7:=nn (fun hu=>k45 hu p3 p6)
   let p8:=fun hu=>k171 hu p7
   let p9:=fun hu=>k408 p8 hu
   let p10:=fun hu=>k569 hu a3
   let p11:=nn (fun hu=>k21 p9 hu p10)
   let p12:=fun hu=>k276 hu p11
   let p13:=fun hu=>k345 p7 hu
   let p14:=nn (fun hu=>k52 p13 a1 hu)
   let p15:=fun hu=>k350 hu p14
   let p16:=nn (fun hu=>k2 hu p12 p15)
   let p17:=fun hu=>k258 hu p2
   let p18:=nn (fun hu=>k16 a7 p17 hu)
   let p19:=fun hu=>k202 p18 hu
   let p20:=fun hu=>k325 p11 hu
   let p21:=nn (fun hu=>k582 hu p19 p20 p12 a3 a4 a5 a6)
   k132 p16 p21
  have k590:c 35 ≠ 1 → c 6 ≠ 1 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → c 47 ≠ 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k588 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k122 p0 hu
   let p2:=fun hu=>k581 hu a1 a3 a5 a6 a7 a8
   let p3:=fun hu=>k589 hu p1 a0 p2 a2 a3 a4 a5
   let p4:=nn (fun hu=>k86 p3 a6 hu)
   let p5:=fun hu=>k208 hu p4
   let p6:=nn (fun hu=>k28 a8 hu p5)
   let p7:=fun hu=>k222 p6 hu
   let p8:=fun hu=>k360 hu
   let p9:=fun hu=>k215 hu a7
   let p10:=nn (fun hu=>k23 p8 p9 hu)
   let p11:=fun hu=>k250 p10 hu
   let p12:=fun hu=>k573 hu p7 p11
   let p13:=fun hu=>k145 hu p0
   let p14:=nn (fun hu=>k17 p12 p13 hu)
   let p15:=fun hu=>k244 hu p4
   let p16:=nn (fun hu=>k65 hu a0 p15)
   let p17:=fun hu=>k100 p16 hu
   let p18:=nn (fun hu=>k73 p17 p7 hu)
   k289 p14 p18
  have k591:c 29 = 0 → c 31 ≠ 1 → c 15 ≠ 2 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k171 hu a0
   let p1:=fun hu=>k408 p0 hu
   let p2:=fun hu=>k569 hu a2
   let p3:=nn (fun hu=>k21 p1 hu p2)
   let p4:=fun hu=>k276 hu p3
   let p5:=fun hu=>k345 a0 hu
   let p6:=nn (fun hu=>k52 p5 a1 hu)
   let p7:=fun hu=>k350 hu p6
   let p8:=nn (fun hu=>k2 hu p4 p7)
   let p9:=fun hu=>k132 p8 hu
   let p10:=fun hu=>k125 hu p3
   let p11:=nn (fun hu=>k16 a6 p10 hu)
   let p12:=fun hu=>k202 p11 hu
   let p13:=fun hu=>k325 p3 hu
   k582 p9 p12 p13 p4 a2 a3 a4 a5
  have k592:c 31 ≠ 1 → c 9 ≠ 0 → c 30 ≠ 1 → c 29 ≠ 1 → c 15 ≠ 2 → c 6 ≠ 1 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k591 hu a0 a4 a6 a7 a8 a9
   let p1:=nn (fun hu=>k45 p0 a3 hu)
   let p2:=fun hu=>k347 p1 hu
   let p3:=nn (fun hu=>k52 hu a0 p2)
   let p4:=fun hu=>k227 p3 hu
   let p5:=fun hu=>k121 hu p3
   let p6:=nn (fun hu=>k49 p5 a2 hu)
   let p7:=fun hu=>k262 hu p6
   let p8:=fun hu=>k474 hu p4 p7 a7
   let p9:=fun hu=>k146 hu p6
   let p10:=nn (fun hu=>k17 a1 hu p9)
   let p11:=fun hu=>k94 p10 hu
   let p12:=nn (fun hu=>k555 hu p11 a1 a10)
   let p13:=nn (fun hu=>k418 p12 p5 p9 hu)
   let p14:=fun hu=>k281 p13 hu
   let p15:=fun hu=>k296 hu p12
   let p16:=nn (fun hu=>k13 p15 a5 hu)
   let p17:=fun hu=>k329 p16 hu
   k43 p8 p14 p17
  have k593:c 48 ≠ 0 → c 0 ≠ 1 → c 15 ≠ 2 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k88 a0 a4 hu)
   let p1:=fun hu=>k134 hu p0
   let p2:=nn (fun hu=>k2 hu a1 p1)
   let p3:=fun hu=>k275 p2 hu
   let p4:=fun hu=>k569 hu a2
   let p5:=nn (fun hu=>k21 p3 hu p4)
   let p6:=fun hu=>k125 hu p5
   let p7:=nn (fun hu=>k16 a6 p6 hu)
   let p8:=fun hu=>k325 p5 hu
   let p9:=nn (fun hu=>k582 a0 hu p8 a1 a2 a3 a4 a5)
   k202 p7 p9
  have k594:c 40 = 0 → c 3 ≠ 2 → c 28 ≠ 0 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k7 p0 hu a1)
   let p2:=fun hu=>k281 p1 hu
   let p3:=fun hu=>k296 hu a0
   let p4:=nn (fun hu=>k13 p3 a3 hu)
   let p5:=fun hu=>k329 p4 hu
   k43 a2 p2 p5
  have k595:c 9 ≠ 0 → c 43 = 1 → c 30 ≠ 1 → c 29 ≠ 1 → c 15 ≠ 2 → c 6 ≠ 1 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k592 hu a0 a2 a3 a4 a5 a6 a7 a8 a9 a1)
   let p1:=fun hu=>k349 hu p0
   let p2:=nn (fun hu=>k593 hu p1 a4 a6 a7 a8 a9)
   let p3:=fun hu=>k218 hu p2
   let p4:=fun hu=>k228 p0 hu
   let p5:=nn (fun hu=>k60 p3 p4 hu)
   let p6:=fun hu=>k143 hu p5
   let p7:=fun hu=>k354 hu p2
   let p8:=fun hu=>k594 hu p6 p7 a5
   let p9:=nn (fun hu=>k555 p8 hu a0 a1)
   let p10:=fun hu=>k175 hu p9
   let p11:=nn (fun hu=>k7 hu p10 p6)
   let p12:=fun hu=>k260 p11 hu
   let p13:=fun hu=>k94 hu p9
   let p14:=nn (fun hu=>k17 a0 p13 hu)
   let p15:=fun hu=>k146 p14 hu
   k49 p12 a2 p15
  have k596:c 11 ≠ 2 → c 45 = 0 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k358 hu
   let p2:=fun hu=>k230 hu a1
   let p3:=fun hu=>k552 hu a0 a1 a2
   let p4:=nn (fun hu=>k414 p2 a0 p3 hu)
   let p5:=fun hu=>k166 p4 hu
   let p6:=nn (fun hu=>k38 p1 p5 hu)
   let p7:=fun hu=>k217 hu p6
   let p8:=nn (fun hu=>k35 hu p0 p7)
   let p9:=fun hu=>k310 p4 hu
   let p10:=nn (fun hu=>k76 p2 hu p3)
   let p11:=fun hu=>k239 hu a1
   let p12:=nn (fun hu=>k580 hu p8 p9 p10 p11 a2)
   let p13:=fun hu=>k264 hu p12
   let p14:=fun hu=>k234 p12 hu
   let p15:=fun hu=>k204 p12 hu
   let p16:=fun hu=>k210 hu p8
   let p17:=fun hu=>k149 hu p8
   let p18:=nn (fun hu=>k590 hu p13 p14 p15 p16 p17 p9 p10 a2)
   let p19:=fun hu=>k101 p18 hu
   let p20:=fun hu=>k360 hu
   let p21:=fun hu=>k215 hu p10
   let p22:=nn (fun hu=>k23 p20 p21 hu)
   let p23:=fun hu=>k250 p22 hu
   let p24:=fun hu=>k573 hu p19 p23
   let p25:=fun hu=>k322 hu p18
   let p26:=fun hu=>k225 hu p18
   let p27:=fun hu=>k581 hu p13 p15 p17 p9 p10 a2
   k595 p24 p10 p25 p26 p27 p13 p14 p15 p16 p17
  have k597:c 38 ≠ 1 → c 12 ≠ 0 → c 8 ≠ 0 → c 48 ≠ 1 → c 6 ≠ 1 → c 45 = 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k596 hu a5 a6)
   let p1:=fun hu=>k341 p0 hu
   let p2:=nn (fun hu=>k28 a6 hu p1)
   let p3:=fun hu=>k222 p2 hu
   let p4:=fun hu=>k360 hu
   let p5:=fun hu=>k230 hu a5
   let p6:=fun hu=>k302 p0 hu
   let p7:=nn (fun hu=>k76 p5 hu p6)
   let p8:=fun hu=>k215 hu p7
   let p9:=nn (fun hu=>k23 p4 p8 hu)
   let p10:=fun hu=>k250 p9 hu
   let p11:=fun hu=>k573 hu p3 p10
   let p12:=fun hu=>k207 p2 hu
   let p13:=nn (fun hu=>k590 hu a4 a0 a3 a1 a2 p12 p7 a6)
   let p14:=fun hu=>k322 hu p13
   let p15:=fun hu=>k225 hu p13
   let p16:=fun hu=>k581 hu a4 a3 a2 p12 p7 a6
   k595 p11 p7 p14 p15 p16 a4 a0 a3 a1 a2
  have k598:c 12 ≠ 0 → c 8 ≠ 0 → c 48 ≠ 1 → c 6 ≠ 1 → c 45 = 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k597 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k234 hu p0
   let p2:=nn (fun hu=>k596 hu a4 a5)
   let p3:=fun hu=>k341 p2 hu
   let p4:=nn (fun hu=>k28 a5 hu p3)
   let p5:=fun hu=>k207 p4 hu
   let p6:=fun hu=>k230 hu a4
   let p7:=fun hu=>k302 p2 hu
   let p8:=nn (fun hu=>k76 p6 hu p7)
   let p9:=fun hu=>k239 hu a4
   let p10:=fun hu=>k580 p1 hu p5 p8 p9 a5
   let p11:=fun hu=>k361 hu
   let p12:=nn (fun hu=>k35 p10 p11 hu)
   let p13:=fun hu=>k150 hu p12
   let p14:=nn (fun hu=>k16 a1 hu p13)
   let p15:=fun hu=>k125 p14 hu
   let p16:=fun hu=>k581 hu a3 a2 a1 p5 p8 a5
   let p17:=fun hu=>k569 hu p16
   let p18:=nn (fun hu=>k21 hu p15 p17)
   let p19:=fun hu=>k222 p4 hu
   let p20:=fun hu=>k360 hu
   let p21:=fun hu=>k215 hu p8
   let p22:=nn (fun hu=>k23 p20 p21 hu)
   let p23:=fun hu=>k250 p22 hu
   let p24:=fun hu=>k573 hu p19 p23
   let p25:=fun hu=>k359 hu
   let p26:=fun hu=>k304 hu p8
   let p27:=fun hu=>k316 hu p0
   let p28:=nn (fun hu=>k37 p9 p27 hu)
   let p29:=fun hu=>k314 hu p28
   let p30:=nn (fun hu=>k10 hu p26 p29)
   let p31:=fun hu=>k154 p30 hu
   let p32:=nn (fun hu=>k80 p31 hu p23)
   let p33:=fun hu=>k278 hu p32
   let p34:=nn (fun hu=>k34 p25 p33 hu)
   let p35:=fun hu=>k186 p34 hu
   let p36:=nn (fun hu=>k73 hu p19 p35)
   let p37:=fun hu=>k100 hu p36
   let p38:=fun hu=>k358 hu
   let p39:=fun hu=>k217 p12 hu
   let p40:=nn (fun hu=>k38 p38 hu p39)
   let p41:=fun hu=>k119 p40 hu
   let p42:=fun hu=>k507 a0 hu
   let p43:=nn (fun hu=>k92 hu p41 p42)
   let p44:=fun hu=>k191 hu p43
   let p45:=nn (fun hu=>k86 p44 p5 hu)
   let p46:=fun hu=>k244 hu p45
   let p47:=nn (fun hu=>k65 p37 hu p46)
   let p48:=fun hu=>k322 hu p47
   let p49:=fun hu=>k225 hu p47
   k579 p18 p24 p48 p49 p1 a0 p8 p9
  have k599:c 40 = 1 → c 30 ≠ 1 → c 31 ≠ 2 → c 0 ≠ 0 → c 48 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k94 hu a0
   let p1:=nn (fun hu=>k17 a5 p0 hu)
   let p2:=fun hu=>k146 p1 hu
   let p3:=nn (fun hu=>k49 hu a1 p2)
   let p4:=fun hu=>k121 p3 hu
   let p5:=nn (fun hu=>k52 p4 hu a2)
   let p6:=fun hu=>k228 p5 hu
   let p7:=fun hu=>k260 hu p3
   let p8:=fun hu=>k175 hu a0
   let p9:=nn (fun hu=>k7 p7 p8 hu)
   let p10:=fun hu=>k143 p9 hu
   let p11:=nn (fun hu=>k60 hu p6 p10)
   let p12:=fun hu=>k218 p11 hu
   let p13:=fun hu=>k349 hu p5
   let p14:=nn (fun hu=>k2 a3 p13 hu)
   let p15:=fun hu=>k134 p14 hu
   k88 p12 a4 p15
  have k600:c 31 = 1 → c 40 = 0 → c 0 ≠ 0 → c 48 ≠ 1 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k349 hu a0
   let p1:=nn (fun hu=>k2 a2 p0 hu)
   let p2:=fun hu=>k134 p1 hu
   let p3:=nn (fun hu=>k88 hu a3 p2)
   let p4:=fun hu=>k354 hu p3
   let p5:=nn (fun hu=>k594 a1 hu p4 a4)
   let p6:=fun hu=>k218 hu p3
   let p7:=fun hu=>k228 a0 hu
   let p8:=nn (fun hu=>k60 p6 p7 hu)
   k143 p5 p8
  have k601:c 30 ≠ 1 → c 31 ≠ 2 → c 0 ≠ 0 → c 48 ≠ 1 → c 6 ≠ 1 → c 9 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k599 hu a0 a1 a2 a3 a5
   let p1:=nn (fun hu=>k555 hu p0 a5 a6)
   let p2:=fun hu=>k600 hu p1 a2 a3 a4
   let p3:=nn (fun hu=>k52 hu p2 a1)
   let p4:=fun hu=>k121 hu p3
   let p5:=nn (fun hu=>k49 p4 a0 hu)
   let p6:=fun hu=>k262 hu p5
   let p7:=fun hu=>k227 p3 hu
   let p8:=fun hu=>k474 hu p7 p6 a3
   k594 p1 p6 p8 a4
  have k602:c 31 ≠ 2 → c 35 ≠ 2 → c 0 ≠ 0 → c 48 ≠ 1 → c 6 ≠ 1 → c 41 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k215 hu a6
   let p2:=nn (fun hu=>k23 p0 p1 hu)
   let p3:=fun hu=>k250 p2 hu
   let p4:=fun hu=>k573 hu a5 p3
   let p5:=nn (fun hu=>k601 hu a0 a2 a3 a4 p4 a6)
   let p6:=fun hu=>k322 p5 hu
   let p7:=nn (fun hu=>k65 hu p6 a1)
   let p8:=fun hu=>k100 p7 hu
   let p9:=fun hu=>k145 hu p5
   let p10:=nn (fun hu=>k17 p4 p9 hu)
   let p11:=fun hu=>k289 p10 hu
   k73 p8 a5 p11
  have k603:c 8 ≠ 0 → c 48 ≠ 1 → c 6 ≠ 1 → c 45 = 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k596 hu a3 a4)
   let p1:=fun hu=>k341 p0 hu
   let p2:=nn (fun hu=>k28 a4 hu p1)
   let p3:=fun hu=>k222 p2 hu
   let p4:=fun hu=>k360 hu
   let p5:=fun hu=>k230 hu a3
   let p6:=fun hu=>k302 p0 hu
   let p7:=nn (fun hu=>k76 p5 hu p6)
   let p8:=fun hu=>k215 hu p7
   let p9:=nn (fun hu=>k23 p4 p8 hu)
   let p10:=fun hu=>k250 p9 hu
   let p11:=fun hu=>k573 hu p3 p10
   let p12:=fun hu=>k358 hu
   let p13:=nn (fun hu=>k598 hu a0 a1 a2 a3 a4)
   let p14:=fun hu=>k210 p13 hu
   let p15:=fun hu=>k361 hu
   let p16:=nn (fun hu=>k35 p14 p15 hu)
   let p17:=fun hu=>k217 p16 hu
   let p18:=nn (fun hu=>k38 p12 hu p17)
   let p19:=fun hu=>k119 p18 hu
   let p20:=fun hu=>k525 a1 hu
   let p21:=nn (fun hu=>k92 hu p19 p20)
   let p22:=fun hu=>k266 hu p21
   let p23:=fun hu=>k191 hu p21
   let p24:=fun hu=>k207 p2 hu
   let p25:=nn (fun hu=>k86 p23 p24 hu)
   let p26:=fun hu=>k244 hu p25
   let p27:=fun hu=>k150 hu p16
   let p28:=nn (fun hu=>k16 a0 hu p27)
   let p29:=fun hu=>k125 p28 hu
   let p30:=fun hu=>k581 hu a2 a1 a0 p24 p7 a4
   let p31:=fun hu=>k569 hu p30
   let p32:=nn (fun hu=>k21 hu p29 p31)
   let p33:=fun hu=>k275 hu p32
   let p34:=nn (fun hu=>k602 hu p26 p33 a1 a2 p3 p7)
   let p35:=fun hu=>k347 hu p34
   let p36:=nn (fun hu=>k45 p22 hu p35)
   let p37:=fun hu=>k225 p36 hu
   let p38:=nn (fun hu=>k584 p36 p3 p11 hu p37 a2 a1 p24 p7)
   let p39:=fun hu=>k145 hu p38
   let p40:=nn (fun hu=>k17 p11 p39 hu)
   let p41:=nn (fun hu=>k65 hu p37 p26)
   let p42:=fun hu=>k100 p41 hu
   let p43:=nn (fun hu=>k73 p42 p3 hu)
   k289 p40 p43
  have k604:c 8 = 0 → False :=fun a0=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k257 a0 hu
   let p2:=fun hu=>k530 hu
   let p3:=nn (fun hu=>k92 p1 hu p2)
   let p4:=fun hu=>k119 hu p3
   let p5:=fun hu=>k149 a0 hu
   let p6:=fun hu=>k361 hu
   let p7:=nn (fun hu=>k35 p5 p6 hu)
   let p8:=fun hu=>k217 p7 hu
   k38 p0 p4 p8
  have k605:c 6 = 1 → c 9 ≠ 0 → c 43 = 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k152 a0 hu
   let p1:=nn (fun hu=>k37 a3 p0 hu)
   let p2:=fun hu=>k297 a0 hu
   let p3:=nn (fun hu=>k555 hu p2 a1 a2)
   let p4:=fun hu=>k264 a0 hu
   let p5:=fun hu=>k304 hu a2
   let p6:=nn (fun hu=>k572 p3 hu p4 p5 a3)
   k317 p1 p6
  have k606:c 40 = 0 → c 35 ≠ 2 → c 29 ≠ 0 → c 34 ≠ 1 → c 13 ≠ 1 → c 19 ≠ 1 → c 49 ≠ 1 → c 33 ≠ 1 → c 17 ≠ 1 → c 32 ≠ 1 → c 0 ≠ 1 → c 41 ≠ 1 → c 5 ≠ 1 → c 27 ≠ 0 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
   let p0:=nn (fun hu=>k572 a0 hu a8 a12 a14)
   let p1:=fun hu=>k70 hu p0
   let p2:=fun hu=>k292 hu p0
   let p3:=fun hu=>k364 hu p1 p2 a9
   let p4:=nn (fun hu=>k41 a13 hu p2)
   let p5:=fun hu=>k195 p4 hu
   let p6:=nn (fun hu=>k67 p3 p5 hu)
   let p7:=fun hu=>k139 p6 hu
   let p8:=nn (fun hu=>k91 hu a6 p7)
   let p9:=fun hu=>k269 hu p8
   let p10:=nn (fun hu=>k63 p9 a3 hu)
   let p11:=fun hu=>k344 hu p10
   let p12:=nn (fun hu=>k32 hu a5 p11)
   let p13:=fun hu=>k324 hu p12
   let p14:=nn (fun hu=>k21 p13 a4 hu)
   let p15:=nn (fun hu=>k569 p14 hu)
   let p16:=fun hu=>k173 p15 hu
   let p17:=nn (fun hu=>k45 a2 hu p16)
   let p18:=fun hu=>k225 p17 hu
   let p19:=nn (fun hu=>k65 hu p18 a1)
   let p20:=fun hu=>k321 hu p19
   let p21:=fun hu=>k100 p19 hu
   let p22:=nn (fun hu=>k73 p21 a11 hu)
   let p23:=fun hu=>k289 hu p22
   let p24:=fun hu=>k277 hu p14
   let p25:=nn (fun hu=>k2 hu a10 p24)
   let p26:=fun hu=>k348 p25 hu
   let p27:=fun hu=>k346 p17 hu
   let p28:=nn (fun hu=>k52 p26 p27 hu)
   let p29:=fun hu=>k123 hu p28
   let p30:=nn (fun hu=>k49 p20 hu p29)
   let p31:=fun hu=>k261 hu p30
   k418 a0 p20 p23 p31
  have k607:c 45 = 0 → c 16 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k604 hu
   let p1:=nn (fun hu=>k596 hu a0 a1)
   let p2:=fun hu=>k341 p1 hu
   let p3:=nn (fun hu=>k28 a1 hu p2)
   let p4:=fun hu=>k222 p3 hu
   let p5:=fun hu=>k360 hu
   let p6:=fun hu=>k230 hu a0
   let p7:=fun hu=>k302 p1 hu
   let p8:=nn (fun hu=>k76 p6 hu p7)
   let p9:=fun hu=>k215 hu p8
   let p10:=nn (fun hu=>k23 p5 p9 hu)
   let p11:=fun hu=>k250 p10 hu
   let p12:=fun hu=>k573 hu p4 p11
   let p13:=fun hu=>k239 hu a0
   let p14:=fun hu=>k605 hu p12 p8 p13
   let p15:=nn (fun hu=>k603 p0 hu p14 a0 a1)
   let p16:=fun hu=>k204 hu p15
   let p17:=fun hu=>k207 p3 hu
   let p18:=fun hu=>k580 p16 hu p17 p8 p13 a1
   let p19:=fun hu=>k361 hu
   let p20:=nn (fun hu=>k35 p18 p19 hu)
   let p21:=fun hu=>k150 hu p20
   let p22:=nn (fun hu=>k16 p0 hu p21)
   let p23:=fun hu=>k125 p22 hu
   let p24:=fun hu=>k358 hu
   let p25:=fun hu=>k217 p20 hu
   let p26:=nn (fun hu=>k38 p24 hu p25)
   let p27:=fun hu=>k119 p26 hu
   let p28:=fun hu=>k530 hu
   let p29:=nn (fun hu=>k92 hu p27 p28)
   let p30:=fun hu=>k266 hu p29
   let p31:=fun hu=>k191 hu p29
   let p32:=nn (fun hu=>k86 p31 p17 hu)
   let p33:=fun hu=>k244 hu p32
   let p34:=fun hu=>k201 p22 hu
   let p35:=fun hu=>k307 hu p15
   let p36:=fun hu=>k246 p15 hu
   let p37:=fun hu=>k219 hu p15
   let p38:=fun hu=>k198 hu p15
   let p39:=fun hu=>k133 hu p15
   let p40:=fun hu=>k304 hu p8
   let p41:=fun hu=>k336 hu a0
   let p42:=fun hu=>k606 hu p33 p30 p34 p23 p35 p36 p37 p16 p38 p39 p4 p40 p41 p13
   let p43:=nn (fun hu=>k555 p42 hu p12 p8)
   let p44:=fun hu=>k94 hu p43
   let p45:=nn (fun hu=>k17 p12 p44 hu)
   let p46:=fun hu=>k289 p45 hu
   let p47:=nn (fun hu=>k73 hu p4 p46)
   let p48:=fun hu=>k100 hu p47
   let p49:=nn (fun hu=>k65 p48 hu p33)
   let p50:=fun hu=>k225 hu p49
   let p51:=nn (fun hu=>k45 p30 p50 hu)
   let p52:=fun hu=>k173 hu p51
   let p53:=fun hu=>k569 hu p52
   let p54:=nn (fun hu=>k21 hu p23 p53)
   let p55:=fun hu=>k322 hu p49
   let p56:=nn (fun hu=>k579 p54 p12 p55 p50 p16 hu p8 p13)
   let p57:=fun hu=>k129 p56 hu
   let p58:=fun hu=>k324 p54 hu
   let p59:=nn (fun hu=>k32 p58 p35 hu)
   let p60:=fun hu=>k344 p59 hu
   k63 p57 p34 p60
  have k608:c 12 = 0 → c 34 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k604 hu
   let p1:=fun hu=>k129 a0 hu
   let p2:=nn (fun hu=>k63 p1 hu a1)
   let p3:=fun hu=>k201 hu p2
   let p4:=fun hu=>k210 a0 hu
   let p5:=fun hu=>k361 hu
   let p6:=nn (fun hu=>k35 p4 p5 hu)
   let p7:=fun hu=>k150 hu p6
   k16 p0 p3 p7
  have k609:c 13 = 0 → c 23 ≠ 0 → c 35 ≠ 0 → c 9 ≠ 0 → c 48 = 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k77 hu a5
   let p1:=fun hu=>k133 hu a4
   let p2:=fun hu=>k324 a0 hu
   let p3:=fun hu=>k307 hu a4
   let p4:=nn (fun hu=>k32 p2 p3 hu)
   let p5:=fun hu=>k344 p4 hu
   let p6:=nn (fun hu=>k408 hu a0)
   let p7:=fun hu=>k26 p6 hu
   let p8:=fun hu=>k204 hu a4
   let p9:=fun hu=>k608 hu p5
   let p10:=nn (fun hu=>k577 p1 p5 p7 a3 hu p8 p9 a5 a1)
   let p11:=fun hu=>k261 hu p10
   let p12:=fun hu=>k322 p10 hu
   let p13:=fun hu=>k124 hu a0
   let p14:=fun hu=>k564 hu p12 p8 p9 p13 a5 a1
   let p15:=nn (fun hu=>k65 a2 p12 hu)
   let p16:=fun hu=>k244 p15 hu
   let p17:=nn (fun hu=>k86 p14 hu p16)
   let p18:=fun hu=>k207 hu p17
   let p19:=fun hu=>k79 a5 hu
   let p20:=fun hu=>k310 hu p17
   k417 p0 p11 p18 p19 p12 p20
  have k610:c 13 ≠ 2 → c 29 ≠ 2 → c 13 ≠ 0 → c 23 ≠ 0 → c 30 ≠ 2 → c 48 = 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k307 hu a5
   let p1:=fun hu=>k133 hu a5
   let p2:=nn (fun hu=>k533 a2 hu a0)
   let p3:=fun hu=>k172 p2 hu
   let p4:=nn (fun hu=>k45 hu p3 a1)
   let p5:=fun hu=>k345 p4 hu
   let p6:=fun hu=>k604 hu
   let p7:=nn (fun hu=>k21 a2 hu a0)
   let p8:=fun hu=>k125 hu p7
   let p9:=nn (fun hu=>k16 p6 p8 hu)
   let p10:=fun hu=>k202 p9 hu
   let p11:=fun hu=>k204 hu a5
   let p12:=fun hu=>k608 hu p10
   k563 p0 p1 a3 p5 p10 a4 p11 p12 a6
  have k611:c 35 = 2 → c 13 ≠ 0 → c 23 ≠ 0 → c 30 ≠ 2 → c 3 ≠ 1 → c 48 = 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k77 hu a6
   let p1:=fun hu=>k604 hu
   let p2:=fun hu=>k226 hu a0
   let p3:=nn (fun hu=>k610 hu p2 a1 a2 a3 a5 a6)
   let p4:=fun hu=>k126 hu p3
   let p5:=nn (fun hu=>k16 p1 hu p4)
   let p6:=fun hu=>k258 p5 hu
   let p7:=fun hu=>k79 a6 hu
   let p8:=fun hu=>k528 p7 hu
   let p9:=nn (fun hu=>k92 hu p6 p8)
   let p10:=fun hu=>k191 hu p9
   let p11:=fun hu=>k244 a0 hu
   let p12:=nn (fun hu=>k86 p10 hu p11)
   let p13:=fun hu=>k207 hu p12
   let p14:=fun hu=>k66 hu a0
   let p15:=fun hu=>k310 hu p12
   k417 p0 a4 p13 p7 p14 p15
  have k612:c 23 ≠ 0 → c 35 ≠ 0 → c 30 ≠ 2 → c 3 ≠ 1 → c 9 ≠ 0 → c 48 = 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k609 hu a0 a1 a4 a5 a6
   let p1:=fun hu=>k604 hu
   let p2:=fun hu=>k204 hu a5
   let p3:=fun hu=>k611 hu p0 a0 a2 a3 a5 a6
   let p4:=nn (fun hu=>k65 a1 hu p3)
   let p5:=fun hu=>k243 p4 hu
   let p6:=fun hu=>k580 p2 hu p5 a6 a0 a7
   let p7:=fun hu=>k361 hu
   let p8:=nn (fun hu=>k35 p6 p7 hu)
   let p9:=fun hu=>k150 hu p8
   let p10:=nn (fun hu=>k16 p1 hu p9)
   let p11:=fun hu=>k125 p10 hu
   let p12:=nn (fun hu=>k21 p0 p11 hu)
   let p13:=nn (fun hu=>k569 p12 hu)
   let p14:=fun hu=>k358 hu
   let p15:=fun hu=>k217 p8 hu
   let p16:=nn (fun hu=>k38 p14 hu p15)
   let p17:=fun hu=>k119 p16 hu
   let p18:=fun hu=>k79 a6 hu
   let p19:=fun hu=>k528 p18 hu
   let p20:=nn (fun hu=>k92 hu p17 p19)
   let p21:=fun hu=>k266 hu p20
   let p22:=fun hu=>k225 hu p4
   let p23:=nn (fun hu=>k45 p21 p22 hu)
   k173 p13 p23
  have k613:c 8 = 1 → c 29 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k125 a0 hu
   let p1:=nn (fun hu=>k21 a2 p0 hu)
   let p2:=nn (fun hu=>k569 p1 hu)
   let p3:=fun hu=>k258 a0 hu
   let p4:=fun hu=>k530 hu
   let p5:=nn (fun hu=>k92 hu p3 p4)
   let p6:=fun hu=>k266 hu p5
   let p7:=nn (fun hu=>k45 p6 a1 hu)
   k173 p2 p7
  have k614:c 34 ≠ 2 → c 38 ≠ 0 → c 48 = 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 hu a2
   let p1:=fun hu=>k608 hu a0
   let p2:=nn (fun hu=>k421 a3 p0 a1 p1 hu)
   let p3:=fun hu=>k246 a2 hu
   k559 p2 p3 a0 p1
  have k615:c 35 ≠ 1 → c 47 ≠ 0 → c 35 ≠ 0 → c 3 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k77 hu a4
   let p1:=nn (fun hu=>k65 a2 a0 hu)
   let p2:=fun hu=>k244 p1 hu
   let p3:=nn (fun hu=>k86 a1 hu p2)
   let p4:=fun hu=>k207 hu p3
   let p5:=fun hu=>k79 a4 hu
   let p6:=fun hu=>k310 hu p3
   k417 p0 a3 p4 p5 a0 p6
  have k616:c 40 = 1 → c 41 ≠ 1 → c 48 = 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k604 hu
   let p1:=fun hu=>k360 hu
   let p2:=fun hu=>k215 hu a3
   let p3:=nn (fun hu=>k23 p1 p2 hu)
   let p4:=fun hu=>k250 p3 hu
   let p5:=fun hu=>k573 hu a1 p4
   let p6:=fun hu=>k94 hu a0
   let p7:=nn (fun hu=>k17 p5 p6 hu)
   let p8:=fun hu=>k289 p7 hu
   let p9:=nn (fun hu=>k73 hu a1 p8)
   let p10:=fun hu=>k100 hu p9
   let p11:=fun hu=>k146 p7 hu
   let p12:=fun hu=>k175 hu a0
   let p13:=nn (fun hu=>k612 hu p10 p11 p12 p5 a2 a3 a4)
   let p14:=fun hu=>k315 p13 hu
   let p15:=fun hu=>k607 hu a4
   let p16:=fun hu=>k231 a3 hu
   let p17:=nn (fun hu=>k81 p15 p16 hu)
   let p18:=fun hu=>k338 hu p17
   let p19:=nn (fun hu=>k614 hu p14 a2 p18)
   let p20:=fun hu=>k202 hu p19
   let p21:=nn (fun hu=>k16 p0 hu p20)
   let p22:=fun hu=>k307 hu a2
   let p23:=fun hu=>k344 hu p19
   let p24:=nn (fun hu=>k32 hu p22 p23)
   let p25:=fun hu=>k324 hu p24
   let p26:=nn (fun hu=>k613 p21 hu p25)
   let p27:=fun hu=>k225 p26 hu
   let p28:=fun hu=>k258 p21 hu
   let p29:=fun hu=>k79 a3 hu
   let p30:=fun hu=>k528 p29 hu
   let p31:=nn (fun hu=>k92 hu p28 p30)
   let p32:=fun hu=>k191 hu p31
   k615 p27 p32 p10 p12 a3
  have k617:c 34 = 2 → c 29 ≠ 1 → c 19 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k604 hu
   let p1:=fun hu=>k202 hu a0
   let p2:=nn (fun hu=>k16 p0 hu p1)
   let p3:=fun hu=>k344 hu a0
   let p4:=nn (fun hu=>k32 hu a2 p3)
   let p5:=fun hu=>k324 hu p4
   k613 p2 a1 p5
  have k618:c 34 ≠ 2 → c 40 = 0 → c 48 = 1 → c 27 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k614 a0 hu a2 a3)
   let p1:=fun hu=>k70 p0 hu
   let p2:=fun hu=>k204 hu a2
   let p3:=fun hu=>k315 hu p0
   k572 a1 p1 p2 a4 p3
  have k619:c 47 = 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k207 hu a0
   let p1:=fun hu=>k231 a1 hu
   let p2:=fun hu=>k79 a1 hu
   let p3:=fun hu=>k310 hu a0
   let p4:=fun hu=>k484 hu p1 p2 p3
   k28 a2 p0 p4
  have k620:c 47 = 2 → c 48 = 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 hu a0
   let p1:=nn (fun hu=>k28 a3 hu p0)
   let p2:=fun hu=>k222 p1 hu
   let p3:=fun hu=>k616 hu p2 a1 a2 a3
   let p4:=fun hu=>k360 hu
   let p5:=fun hu=>k215 hu a2
   let p6:=nn (fun hu=>k23 p4 p5 hu)
   let p7:=fun hu=>k250 p6 hu
   let p8:=fun hu=>k573 hu p2 p7
   let p9:=nn (fun hu=>k555 hu p3 p8 a2)
   let p10:=fun hu=>k607 hu a3
   let p11:=fun hu=>k231 a2 hu
   let p12:=nn (fun hu=>k81 p10 p11 hu)
   let p13:=fun hu=>k338 hu p12
   let p14:=fun hu=>k304 hu a2
   let p15:=nn (fun hu=>k618 hu p9 a1 p13 p14)
   let p16:=fun hu=>k307 hu a1
   let p17:=nn (fun hu=>k617 p15 hu p16)
   let p18:=fun hu=>k225 p17 hu
   let p19:=fun hu=>k244 hu a0
   let p20:=nn (fun hu=>k65 hu p18 p19)
   let p21:=fun hu=>k100 p20 hu
   let p22:=fun hu=>k172 hu p17
   let p23:=fun hu=>k64 hu p15
   let p24:=fun hu=>k271 p15 hu
   let p25:=nn (fun hu=>k482 a1 hu p22 p23 p24)
   let p26:=fun hu=>k348 p25 hu
   let p27:=fun hu=>k48 p17 hu
   let p28:=fun hu=>k396 hu p10 p26 p18 a1 p27
   k73 p21 p2 p28
  have k621:c 48 = 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k204 hu a0
   let p1:=fun hu=>k361 hu
   let p2:=fun hu=>k604 hu
   let p3:=fun hu=>k619 hu a1 a2
   let p4:=fun hu=>k620 hu a0 a1 a2
   let p5:=nn (fun hu=>k86 hu p3 p4)
   let p6:=fun hu=>k191 p5 hu
   let p7:=fun hu=>k79 a1 hu
   let p8:=fun hu=>k528 p7 hu
   let p9:=nn (fun hu=>k92 p6 hu p8)
   let p10:=fun hu=>k258 hu p9
   let p11:=nn (fun hu=>k16 p2 p10 hu)
   let p12:=fun hu=>k150 p11 hu
   let p13:=nn (fun hu=>k35 hu p1 p12)
   let p14:=fun hu=>k267 hu p9
   let p15:=fun hu=>k307 hu a0
   let p16:=fun hu=>k617 hu p14 p15
   let p17:=fun hu=>k607 hu a2
   let p18:=fun hu=>k231 a1 hu
   let p19:=nn (fun hu=>k81 p17 p18 hu)
   let p20:=fun hu=>k338 hu p19
   let p21:=nn (fun hu=>k614 p16 hu a0 p20)
   let p22:=fun hu=>k315 hu p21
   k580 p0 p13 p3 a1 p22 a2
  have k622:c 38 = 0 → c 50 = 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k315 hu a0
   let p1:=fun hu=>k607 hu a3
   let p2:=fun hu=>k231 a2 hu
   let p3:=nn (fun hu=>k81 p1 p2 hu)
   let p4:=fun hu=>k241 hu p3
   let p5:=nn (fun hu=>k37 p0 hu p4)
   let p6:=fun hu=>k152 hu p5
   let p7:=fun hu=>k69 a0 hu
   let p8:=fun hu=>k621 hu a2 a3
   let p9:=fun hu=>k604 hu
   let p10:=fun hu=>k258 hu a1
   let p11:=nn (fun hu=>k16 p9 p10 hu)
   let p12:=fun hu=>k202 p11 hu
   let p13:=fun hu=>k608 hu p12
   let p14:=fun hu=>k192 hu a1
   let p15:=nn (fun hu=>k590 hu p6 p7 p8 p13 p9 p14 a2 a3)
   let p16:=fun hu=>k101 p15 hu
   let p17:=fun hu=>k360 hu
   let p18:=fun hu=>k215 hu a2
   let p19:=nn (fun hu=>k23 p17 p18 hu)
   let p20:=fun hu=>k250 p19 hu
   let p21:=fun hu=>k573 hu p16 p20
   let p22:=fun hu=>k322 hu p15
   let p23:=fun hu=>k267 hu a1
   let p24:=fun hu=>k581 hu p6 p8 p9 p14 a2 a3
   k595 p21 a2 p22 p23 p24 p6 p7 p8 p13 p9
  have k623:c 37 = 2 → c 6 = 1 → c 19 ≠ 1 → c 38 ≠ 0 → c 34 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k608 hu a4
   let p1:=fun hu=>k179 hu a0
   let p2:=nn (fun hu=>k20 p0 hu p1)
   let p3:=fun hu=>k130 p2 hu
   let p4:=nn (fun hu=>k63 hu p3 a4)
   let p5:=fun hu=>k342 hu p4
   let p6:=fun hu=>k238 hu a0
   let p7:=nn (fun hu=>k488 a1 hu a5 a3 p6)
   let p8:=fun hu=>k354 p7 hu
   let p9:=nn (fun hu=>k88 p8 a5 hu)
   let p10:=fun hu=>k308 hu p9
   k32 p5 a2 p10
  have k624:c 15 = 2 → c 13 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k26 hu a0
   let p1:=fun hu=>k408 p0 hu
   let p2:=fun hu=>k27 hu a0
   k533 p1 p2 a1
  have k625:c 32 ≠ 1 → c 19 ≠ 1 → c 38 ≠ 0 → c 34 ≠ 2 → c 48 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k608 hu a3
   let p1:=nn (fun hu=>k421 a5 a0 a2 p0 hu)
   let p2:=nn (fun hu=>k559 p1 hu a3 p0)
   let p3:=fun hu=>k270 hu p2
   let p4:=nn (fun hu=>k63 hu p3 a3)
   let p5:=fun hu=>k342 hu p4
   let p6:=nn (fun hu=>k32 p5 a1 hu)
   let p7:=fun hu=>k238 hu p1
   let p8:=nn (fun hu=>k56 hu a0 p7)
   let p9:=fun hu=>k197 p8 hu
   let p10:=nn (fun hu=>k88 p9 a4 hu)
   k308 p6 p10
  have k626:c 19 = 0 → c 38 ≠ 1 → c 8 = 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 a0 hu
   let p1:=fun hu=>k202 a2 hu
   let p2:=fun hu=>k33 a0 hu
   let p3:=fun hu=>k324 hu a0
   let p4:=fun hu=>k126 a2 hu
   let p5:=nn (fun hu=>k21 p3 hu p4)
   let p6:=fun hu=>k276 hu p5
   let p7:=fun hu=>k624 hu p4
   let p8:=fun hu=>k608 hu p1
   k582 p0 p1 p2 p6 p7 a1 a3 p8
  have k627:c 19 ≠ 1 → c 50 = 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k621 hu a2 a3
   let p1:=fun hu=>k622 hu a1 a2 a3
   let p2:=fun hu=>k267 hu a1
   let p3:=fun hu=>k617 hu p2 a0
   let p4:=fun hu=>k607 hu a3
   let p5:=fun hu=>k231 a2 hu
   let p6:=nn (fun hu=>k81 p4 p5 hu)
   let p7:=fun hu=>k338 hu p6
   let p8:=nn (fun hu=>k625 hu a0 p1 p3 p0 p7)
   let p9:=fun hu=>k285 p8 hu
   let p10:=fun hu=>k604 hu
   let p11:=fun hu=>k258 hu a1
   let p12:=nn (fun hu=>k16 p10 p11 hu)
   let p13:=fun hu=>k626 hu p9 p12 p0
   let p14:=nn (fun hu=>k32 p13 a0 hu)
   let p15:=fun hu=>k308 p14 hu
   let p16:=nn (fun hu=>k88 hu p0 p15)
   let p17:=fun hu=>k354 hu p16
   let p18:=fun hu=>k59 p8 hu
   let p19:=fun hu=>k488 hu p17 p0 p1 p18
   let p20:=fun hu=>k608 hu p3
   let p21:=fun hu=>k192 hu a1
   let p22:=nn (fun hu=>k590 hu p19 p9 p0 p20 p10 p21 a2 a3)
   let p23:=fun hu=>k101 p22 hu
   let p24:=fun hu=>k360 hu
   let p25:=fun hu=>k215 hu a2
   let p26:=nn (fun hu=>k23 p24 p25 hu)
   let p27:=fun hu=>k250 p26 hu
   let p28:=fun hu=>k573 hu p23 p27
   let p29:=fun hu=>k322 hu p22
   let p30:=fun hu=>k126 p12 hu
   let p31:=fun hu=>k624 hu p30
   k595 p28 a2 p29 p2 p31 p19 p9 p0 p20 p10
  have k628:c 32 = 1 → c 6 = 1 → c 30 ≠ 1 → c 31 ≠ 2 → c 29 ≠ 0 → c 38 ≠ 0 → c 21 = 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k59 a0 hu
   let p1:=nn (fun hu=>k488 a1 hu a7 a5 p0)
   let p2:=fun hu=>k354 p1 hu
   let p3:=fun hu=>k285 a0 hu
   let p4:=nn (fun hu=>k68 a5 p3 hu)
   let p5:=fun hu=>k570 hu p2 p4 a4 a6
   let p6:=nn (fun hu=>k52 hu p5 a3)
   let p7:=fun hu=>k121 hu p6
   let p8:=nn (fun hu=>k506 a1 p5 p7 a5 a7 hu p0)
   let p9:=nn (fun hu=>k49 p7 a2 hu)
   k146 p8 p9
  have k629:c 47 = 0 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k242 hu a0
   let p1:=fun hu=>k191 a0 hu
   let p2:=fun hu=>k79 a1 hu
   let p3:=fun hu=>k528 p2 hu
   let p4:=nn (fun hu=>k92 p1 hu p3)
   let p5:=nn (fun hu=>k627 hu p4 a1 a2)
   let p6:=fun hu=>k325 hu p5
   let p7:=fun hu=>k604 hu
   let p8:=fun hu=>k258 hu p4
   let p9:=nn (fun hu=>k16 p7 p8 hu)
   let p10:=fun hu=>k126 p9 hu
   let p11:=nn (fun hu=>k21 hu p6 p10)
   let p12:=nn (fun hu=>k408 hu p11)
   let p13:=fun hu=>k171 p12 hu
   let p14:=fun hu=>k267 hu p4
   let p15:=nn (fun hu=>k45 p13 p14 hu)
   let p16:=fun hu=>k226 p15 hu
   let p17:=nn (fun hu=>k65 p0 hu p16)
   let p18:=fun hu=>k322 hu p17
   let p19:=fun hu=>k347 p15 hu
   let p20:=fun hu=>k275 hu p11
   let p21:=fun hu=>k621 hu a1 a2
   let p22:=fun hu=>k101 p17 hu
   let p23:=fun hu=>k360 hu
   let p24:=fun hu=>k215 hu a1
   let p25:=nn (fun hu=>k23 p23 p24 hu)
   let p26:=fun hu=>k250 p25 hu
   let p27:=fun hu=>k573 hu p22 p26
   let p28:=nn (fun hu=>k601 p18 p19 p20 p21 hu p27 a1)
   let p29:=fun hu=>k622 hu p4 a1 a2
   let p30:=fun hu=>k361 hu
   let p31:=fun hu=>k150 p9 hu
   let p32:=nn (fun hu=>k35 hu p30 p31)
   let p33:=fun hu=>k628 hu p28 p18 p19 p13 p29 p32 p21
   let p34:=fun hu=>k607 hu a2
   let p35:=fun hu=>k231 a1 hu
   let p36:=nn (fun hu=>k81 p34 p35 hu)
   let p37:=fun hu=>k338 hu p36
   let p38:=fun hu=>k202 p9 hu
   let p39:=fun hu=>k608 hu p38
   let p40:=nn (fun hu=>k421 p37 p33 p29 p39 hu)
   let p41:=fun hu=>k238 hu p40
   let p42:=nn (fun hu=>k56 hu p33 p41)
   let p43:=fun hu=>k197 p42 hu
   let p44:=nn (fun hu=>k88 p43 p21 hu)
   let p45:=fun hu=>k134 hu p44
   let p46:=nn (fun hu=>k2 p20 hu p45)
   let p47:=fun hu=>k349 p46 hu
   let p48:=nn (fun hu=>k52 hu p47 p19)
   let p49:=fun hu=>k121 hu p48
   let p50:=nn (fun hu=>k506 p28 p47 p49 p29 p21 hu p41)
   let p51:=nn (fun hu=>k49 p49 p18 hu)
   k146 p50 p51
  have k630:c 50 = 1 → c 38 ≠ 0 → c 32 ≠ 2 → c 0 ≠ 2 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k627 hu a0 a4 a5)
   let p1:=fun hu=>k325 hu p0
   let p2:=fun hu=>k604 hu
   let p3:=fun hu=>k258 hu a0
   let p4:=nn (fun hu=>k16 p2 p3 hu)
   let p5:=fun hu=>k126 p4 hu
   let p6:=nn (fun hu=>k21 hu p1 p5)
   let p7:=fun hu=>k275 hu p6
   let p8:=nn (fun hu=>k2 p7 hu a3)
   let p9:=fun hu=>k349 p8 hu
   let p10:=nn (fun hu=>k408 hu p6)
   let p11:=fun hu=>k171 p10 hu
   let p12:=fun hu=>k267 hu a0
   let p13:=nn (fun hu=>k45 p11 p12 hu)
   let p14:=fun hu=>k347 p13 hu
   let p15:=nn (fun hu=>k52 hu p9 p14)
   let p16:=fun hu=>k121 hu p15
   let p17:=fun hu=>k629 hu a4 a5
   let p18:=fun hu=>k192 hu a0
   let p19:=nn (fun hu=>k86 p17 p18 hu)
   let p20:=fun hu=>k244 hu p19
   let p21:=fun hu=>k621 hu a4 a5
   let p22:=fun hu=>k208 hu p19
   let p23:=nn (fun hu=>k28 a5 hu p22)
   let p24:=fun hu=>k222 p23 hu
   let p25:=nn (fun hu=>k602 p14 p20 p7 p21 hu p24 a4)
   let p26:=nn (fun hu=>k506 p25 p9 p16 a1 p21 hu a2)
   let p27:=fun hu=>k146 p26 hu
   let p28:=nn (fun hu=>k49 p16 hu p27)
   let p29:=fun hu=>k322 p28 hu
   let p30:=fun hu=>k289 p26 hu
   let p31:=nn (fun hu=>k73 hu p24 p30)
   let p32:=fun hu=>k100 hu p31
   let p33:=nn (fun hu=>k488 p25 hu p21 a1 a2)
   let p34:=nn (fun hu=>k494 p33 hu p21 p9 p16)
   let p35:=fun hu=>k8 hu p34
   k615 p29 p17 p32 p35 a4
  have k631:c 30 = 1 → c 9 ≠ 0 → c 41 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k322 a0 hu
   let p1:=nn (fun hu=>k65 hu p0 a3)
   let p2:=fun hu=>k100 p1 hu
   let p3:=fun hu=>k145 hu a0
   let p4:=nn (fun hu=>k17 a1 p3 hu)
   let p5:=fun hu=>k289 p4 hu
   k73 p2 a2 p5
  have k632:c 31 = 1 → c 29 ≠ 0 → c 38 ≠ 0 → c 0 ≠ 2 → c 32 ≠ 1 → c 48 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k349 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a3)
   let p2:=fun hu=>k275 p1 hu
   let p3:=fun hu=>k346 hu a0
   let p4:=nn (fun hu=>k45 a1 p3 hu)
   let p5:=fun hu=>k173 hu p4
   let p6:=fun hu=>k569 hu p5
   let p7:=nn (fun hu=>k21 p2 hu p6)
   let p8:=fun hu=>k325 p7 hu
   let p9:=fun hu=>k604 hu
   let p10:=fun hu=>k613 hu p3 p2
   let p11:=nn (fun hu=>k16 p9 p10 hu)
   let p12:=fun hu=>k202 p11 hu
   k625 a4 p8 a2 p12 a5 a6
  have k633:c 31 ≠ 2 → c 31 ≠ 1 → c 38 ≠ 0 → c 32 ≠ 2 → c 41 ≠ 1 → c 35 ≠ 2 → c 48 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k52 hu a1 a0)
   let p1:=fun hu=>k348 hu p0
   let p2:=nn (fun hu=>k602 a0 a5 p1 a6 hu a4 a7)
   let p3:=fun hu=>k121 hu p0
   let p4:=nn (fun hu=>k506 p2 a1 p3 a2 a6 hu a3)
   let p5:=fun hu=>k360 hu
   let p6:=fun hu=>k215 hu a7
   let p7:=nn (fun hu=>k23 p5 p6 hu)
   let p8:=fun hu=>k250 p7 hu
   let p9:=fun hu=>k573 hu a4 p8
   let p10:=fun hu=>k631 hu p9 a4 a5
   let p11:=nn (fun hu=>k49 p3 p10 hu)
   k146 p4 p11
  have k634:c 48 = 2 → c 32 ≠ 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k629 hu a2 a3
   let p1:=fun hu=>k619 hu a2 a3
   let p2:=nn (fun hu=>k86 p0 p1 hu)
   let p3:=fun hu=>k208 hu p2
   let p4:=nn (fun hu=>k28 a3 hu p3)
   let p5:=fun hu=>k222 p4 hu
   let p6:=fun hu=>k360 hu
   let p7:=fun hu=>k215 hu a2
   let p8:=nn (fun hu=>k23 p6 p7 hu)
   let p9:=fun hu=>k250 p8 hu
   let p10:=fun hu=>k573 hu p5 p9
   let p11:=fun hu=>k244 hu p2
   let p12:=fun hu=>k631 hu p10 p5 p11
   let p13:=fun hu=>k199 hu a0
   let p14:=nn (fun hu=>k56 hu a1 p13)
   let p15:=fun hu=>k284 p14 hu
   let p16:=fun hu=>k134 hu a0
   let p17:=fun hu=>k630 hu p15 p13 p16 a2 a3
   let p18:=fun hu=>k90 hu a0
   let p19:=fun hu=>k525 p18 hu
   let p20:=nn (fun hu=>k92 hu p17 p19)
   let p21:=fun hu=>k266 hu p20
   let p22:=fun hu=>k607 hu a3
   let p23:=fun hu=>k231 a2 hu
   let p24:=nn (fun hu=>k81 p22 p23 hu)
   let p25:=fun hu=>k338 hu p24
   let p26:=fun hu=>k632 hu p21 p15 p16 a1 p18 p25
   let p27:=nn (fun hu=>k633 hu p26 p15 p13 p5 p11 p18 a2)
   let p28:=fun hu=>k123 hu p27
   let p29:=nn (fun hu=>k49 hu p12 p28)
   let p30:=fun hu=>k321 p29 hu
   let p31:=fun hu=>k347 hu p27
   let p32:=nn (fun hu=>k45 p21 hu p31)
   let p33:=fun hu=>k225 p32 hu
   k65 p30 p33 p11
  have k635:c 38 ≠ 0 → c 37 ≠ 2 → c 49 ≠ 0 → c 32 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k364 hu a0 a4 a3
   let p1:=nn (fun hu=>k67 p0 hu a1)
   let p2:=fun hu=>k138 p1 hu
   let p3:=nn (fun hu=>k421 a4 a3 a0 hu a1)
   let p4:=nn (fun hu=>k608 p3 hu)
   let p5:=fun hu=>k271 p4 hu
   k91 a2 p2 p5
  have k636:c 32 ≠ 1 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k629 hu a1 a2
   let p1:=fun hu=>k619 hu a1 a2
   let p2:=nn (fun hu=>k86 p0 p1 hu)
   let p3:=fun hu=>k208 hu p2
   let p4:=nn (fun hu=>k28 a2 hu p3)
   let p5:=fun hu=>k222 p4 hu
   let p6:=fun hu=>k360 hu
   let p7:=fun hu=>k215 hu a1
   let p8:=nn (fun hu=>k23 p6 p7 hu)
   let p9:=fun hu=>k250 p8 hu
   let p10:=fun hu=>k573 hu p5 p9
   let p11:=fun hu=>k244 hu p2
   let p12:=fun hu=>k631 hu p10 p5 p11
   let p13:=fun hu=>k621 hu a1 a2
   let p14:=fun hu=>k634 hu a0 a1 a2
   let p15:=nn (fun hu=>k88 hu p13 p14)
   let p16:=fun hu=>k197 hu p15
   let p17:=nn (fun hu=>k56 p16 a0 hu)
   let p18:=fun hu=>k238 p17 hu
   let p19:=fun hu=>k245 p15 hu
   let p20:=fun hu=>k607 hu a2
   let p21:=fun hu=>k231 a1 hu
   let p22:=nn (fun hu=>k81 p20 p21 hu)
   let p23:=fun hu=>k338 hu p22
   let p24:=nn (fun hu=>k635 hu p18 p19 a0 p23)
   let p25:=fun hu=>k315 hu p24
   let p26:=fun hu=>k605 hu p10 a1 p25
   let p27:=fun hu=>k604 hu
   let p28:=fun hu=>k581 hu p26 p13 p27 p1 a1 a2
   let p29:=fun hu=>k69 p24 hu
   let p30:=fun hu=>k290 hu p24
   let p31:=nn (fun hu=>k41 p30 hu p23)
   let p32:=fun hu=>k195 p31 hu
   let p33:=nn (fun hu=>k67 hu p32 p18)
   let p34:=fun hu=>k177 hu p33
   let p35:=nn (fun hu=>k595 p10 a1 p12 hu p28 p26 p29 p13 p34 p27)
   let p36:=nn (fun hu=>k586 p5 p10 p12 hu p28 p26 p29 p13 p34 p27 p1 a1)
   k225 p35 p36
  have k637:c 29 = 1 → c 6 ≠ 1 → c 30 ≠ 1 → c 41 ≠ 1 → c 48 ≠ 1 → c 47 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k225 a0 hu
   let p1:=nn (fun hu=>k584 a0 a3 hu a2 p0 a1 a4 a5 a6)
   let p2:=fun hu=>k360 hu
   let p3:=fun hu=>k215 hu a6
   let p4:=nn (fun hu=>k23 p2 p3 hu)
   let p5:=fun hu=>k250 p4 hu
   k573 p1 a3 p5
  have k638:c 38 = 0 → c 43 = 1 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k604 hu
   let p1:=fun hu=>k315 hu a0
   let p2:=fun hu=>k607 hu a2
   let p3:=fun hu=>k231 a1 hu
   let p4:=nn (fun hu=>k81 p2 p3 hu)
   let p5:=fun hu=>k241 hu p4
   let p6:=nn (fun hu=>k37 p1 hu p5)
   let p7:=fun hu=>k152 hu p6
   let p8:=fun hu=>k629 hu a1 a2
   let p9:=fun hu=>k619 hu a1 a2
   let p10:=nn (fun hu=>k86 p8 p9 hu)
   let p11:=fun hu=>k208 hu p10
   let p12:=nn (fun hu=>k28 a2 hu p11)
   let p13:=fun hu=>k222 p12 hu
   let p14:=fun hu=>k360 hu
   let p15:=fun hu=>k215 hu a1
   let p16:=nn (fun hu=>k23 p14 p15 hu)
   let p17:=fun hu=>k250 p16 hu
   let p18:=fun hu=>k573 hu p13 p17
   let p19:=fun hu=>k244 hu p10
   let p20:=fun hu=>k631 hu p18 p13 p19
   let p21:=fun hu=>k621 hu a1 a2
   let p22:=fun hu=>k637 hu p7 p20 p13 p21 p9 a1
   let p23:=fun hu=>k622 a0 hu a1 a2
   let p24:=fun hu=>k79 a1 hu
   let p25:=fun hu=>k528 p24 hu
   let p26:=nn (fun hu=>k92 hu p23 p25)
   let p27:=fun hu=>k266 hu p26
   let p28:=nn (fun hu=>k45 p27 p22 hu)
   let p29:=fun hu=>k347 p28 hu
   let p30:=nn (fun hu=>k601 p20 p29 hu p21 p7 p18 a1)
   let p31:=fun hu=>k275 p30 hu
   let p32:=fun hu=>k613 hu p22 p31
   let p33:=fun hu=>k581 hu p7 p21 p0 p9 a1 a2
   let p34:=fun hu=>k69 a0 hu
   let p35:=nn (fun hu=>k595 p18 a1 p20 p22 p33 p7 p34 p21 hu p0)
   let p36:=nn (fun hu=>k608 p35 hu)
   let p37:=fun hu=>k202 hu p36
   k16 p0 p32 p37
  have k639:c 6 ≠ 1 → c 29 = 2 → c 38 ≠ 1 → c 41 ≠ 1 → c 35 ≠ 2 → c 48 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k604 hu
   let p1:=fun hu=>k48 hu a1
   let p2:=fun hu=>k347 a1 hu
   let p3:=nn (fun hu=>k602 p2 a4 hu a5 a0 a3 a6)
   let p4:=fun hu=>k275 p3 hu
   let p5:=fun hu=>k613 hu p1 p4
   let p6:=nn (fun hu=>k16 p0 p5 hu)
   let p7:=fun hu=>k132 p3 hu
   let p8:=fun hu=>k3 p3 hu
   let p9:=fun hu=>k173 hu a1
   let p10:=nn (fun hu=>k593 p7 p8 p9 a2 a5 hu p0)
   let p11:=nn (fun hu=>k608 p10 hu)
   k202 p6 p11
  have k640:c 29 = 2 → c 38 ≠ 0 → c 32 = 1 → c 41 ≠ 1 → c 35 ≠ 2 → c 48 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k347 a0 hu
   let p1:=fun hu=>k59 a2 hu
   let p2:=nn (fun hu=>k633 p0 hu a1 p1 a3 a4 a5 a6)
   let p3:=fun hu=>k349 hu p2
   let p4:=fun hu=>k285 a2 hu
   let p5:=nn (fun hu=>k639 hu a0 p4 a3 a4 a5 a6)
   let p6:=fun hu=>k264 p5 hu
   let p7:=nn (fun hu=>k68 a1 p4 hu)
   let p8:=fun hu=>k235 hu p7
   let p9:=nn (fun hu=>k30 hu p6 p8)
   let p10:=fun hu=>k203 p9 hu
   let p11:=nn (fun hu=>k88 p10 a5 hu)
   let p12:=fun hu=>k134 hu p11
   let p13:=nn (fun hu=>k2 hu p3 p12)
   let p14:=fun hu=>k604 hu
   let p15:=fun hu=>k122 hu p2
   let p16:=fun hu=>k47 hu a0
   let p17:=fun hu=>k628 a2 p5 p15 p0 p16 a1 hu a5
   let p18:=fun hu=>k361 hu
   let p19:=nn (fun hu=>k35 p17 p18 hu)
   let p20:=fun hu=>k150 hu p19
   let p21:=nn (fun hu=>k16 p14 hu p20)
   let p22:=fun hu=>k48 hu a0
   let p23:=nn (fun hu=>k613 p21 p22 hu)
   k275 p13 p23
  have k641:c 7 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k15 a0 hu a1)
   k362 p0
  have k642:c 8 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k16 hu a1 a0)
   k604 p0
  have k643:c 14 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k23 hu a0 a1)
   k360 p0
  have k644:c 20 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k34 hu a0 a1)
   k359 p0
  have k645:c 21 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k35 a1 hu a0)
   k361 p0
  have k646:c 24 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k38 hu a0 a1)
   k358 p0
  have k647:c 25 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k39 a0 hu a1)
   k357 p0
  have k648:c 50 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k92 a0 a1 hu)
   k530 p0
  have k649:c 35 ≠ 1 → c 38 ≠ 1 → c 12 ≠ 0 → c 15 ≠ 2 → c 31 ≠ 1 → c 48 ≠ 1 → c 47 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k589 a6 a4 a0 a3 a1 a5 a2 hu)
   k604 p0
  have k650:c 29 = 0 → c 31 ≠ 1 → c 15 ≠ 2 → c 38 ≠ 1 → c 48 ≠ 1 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k591 a0 a1 a2 a3 a4 a5 hu)
   k604 p0
  have k651:c 12 ≠ 0 → c 6 ≠ 1 → c 43 = 1 → c 15 ≠ 2 → c 38 ≠ 1 → c 9 ≠ 0 → c 30 ≠ 1 → c 48 ≠ 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k595 a5 a2 a6 a8 a3 a1 a4 a7 a0 hu)
   k604 p0
  have k652:c 12 ≠ 0 → c 48 ≠ 0 → c 15 ≠ 2 → c 0 ≠ 1 → c 48 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k593 a1 a3 a2 a5 a4 a0 hu)
   k604 p0
  have k653:c 29 = 0 → c 16 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k171 hu a0
   let p1:=fun hu=>k408 p0 hu
   let p2:=fun hu=>k46 a0 hu
   let p3:=fun hu=>k613 hu p2 p1
   let p4:=nn (fun hu=>k642 hu p3)
   let p5:=fun hu=>k126 p4 hu
   let p6:=nn (fun hu=>k21 p1 hu p5)
   let p7:=fun hu=>k266 a0 hu
   let p8:=nn (fun hu=>k648 p7 hu)
   let p9:=nn (fun hu=>k627 hu p8 a2 a1)
   k325 p6 p9
  have k654:c 16 ≠ 0 → c 48 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k653 hu a0 a2
   let p1:=fun hu=>k638 hu a2 a0
   let p2:=nn (fun hu=>k636 hu a2 a0)
   let p3:=fun hu=>k629 hu a2 a0
   let p4:=fun hu=>k619 hu a2 a0
   let p5:=nn (fun hu=>k86 p3 p4 hu)
   let p6:=fun hu=>k208 hu p5
   let p7:=nn (fun hu=>k28 a0 hu p6)
   let p8:=fun hu=>k222 p7 hu
   let p9:=fun hu=>k244 hu p5
   let p10:=fun hu=>k640 hu p1 p2 p8 p9 a1 a2
   let p11:=nn (fun hu=>k45 p0 hu p10)
   let p12:=fun hu=>k225 p11 hu
   let p13:=nn (fun hu=>k65 hu p12 p9)
   let p14:=fun hu=>k321 hu p13
   let p15:=fun hu=>k215 hu a2
   let p16:=nn (fun hu=>k643 p15 hu)
   let p17:=fun hu=>k250 p16 hu
   let p18:=fun hu=>k573 hu p8 p17
   let p19:=fun hu=>k631 hu p18 p8 p9
   let p20:=fun hu=>k346 p11 hu
   let p21:=fun hu=>k59 p2 hu
   let p22:=nn (fun hu=>k633 hu p20 p1 p21 p8 p9 a1 a2)
   let p23:=fun hu=>k123 hu p22
   k49 p14 p19 p23
  have k655:c 29 = 1 → c 48 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k654 hu a1 a2)
   let p1:=nn (fun hu=>k384 p0 hu)
   let p2:=fun hu=>k74 hu p1
   let p3:=fun hu=>k215 hu a2
   let p4:=nn (fun hu=>k643 p3 hu)
   let p5:=fun hu=>k250 p4 hu
   let p6:=fun hu=>k573 hu p2 p5
   let p7:=fun hu=>k289 hu p1
   let p8:=nn (fun hu=>k17 p6 hu p7)
   let p9:=fun hu=>k94 p8 hu
   let p10:=nn (fun hu=>k555 hu p9 p6 a2)
   let p11:=fun hu=>k225 a0 hu
   let p12:=fun hu=>k102 hu p1
   let p13:=nn (fun hu=>k65 hu p11 p12)
   let p14:=fun hu=>k321 hu p13
   let p15:=fun hu=>k631 hu p6 p2 p12
   let p16:=nn (fun hu=>k49 p14 p15 hu)
   let p17:=fun hu=>k262 hu p16
   let p18:=fun hu=>k346 a0 hu
   let p19:=fun hu=>k494 hu p17 a1 p18 p14
   let p20:=nn (fun hu=>k594 p10 p17 p19 hu)
   let p21:=nn (fun hu=>k605 p20 p6 a2 hu)
   let p22:=fun hu=>k315 p21 hu
   let p23:=nn (fun hu=>k488 p20 p19 a1 p22 hu)
   let p24:=fun hu=>k238 p23 hu
   let p25:=nn (fun hu=>k418 p10 p14 p7 hu)
   let p26:=fun hu=>k142 p25 hu
   let p27:=fun hu=>k456 hu p26 p19 p17
   let p28:=nn (fun hu=>k88 hu a1 p27)
   let p29:=fun hu=>k245 p28 hu
   let p30:=fun hu=>k59 hu p23
   let p31:=fun hu=>k239 p21 hu
   let p32:=fun hu=>k147 p0 hu
   let p33:=nn (fun hu=>k647 p32 hu)
   let p34:=fun hu=>k128 hu p33
   let p35:=fun hu=>k422 hu p31 p34
   k635 p22 p24 p29 p30 p35
  have k656:c 32 = 2 → c 38 ≠ 0 → c 13 ≠ 0 → c 48 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k59 hu a0
   let p1:=nn (fun hu=>k636 p0 a4 hu)
   let p2:=nn (fun hu=>k384 p1 hu)
   let p3:=fun hu=>k286 a0 hu
   let p4:=fun hu=>k58 hu a0
   let p5:=fun hu=>k472 hu p3 p4 a3
   let p6:=nn (fun hu=>k68 a1 hu p3)
   let p7:=fun hu=>k234 hu p6
   let p8:=nn (fun hu=>k30 p5 p7 hu)
   let p9:=fun hu=>k265 hu p8
   let p10:=fun hu=>k316 hu p6
   let p11:=fun hu=>k29 p1 hu
   let p12:=fun hu=>k79 a4 hu
   let p13:=fun hu=>k238 a0 hu
   let p14:=nn (fun hu=>k424 p2 p9 p10 p11 p12 hu p5 p13)
   let p15:=fun hu=>k655 hu a3 a4
   let p16:=fun hu=>k613 hu p15 a2
   let p17:=nn (fun hu=>k642 hu p16)
   let p18:=fun hu=>k202 p17 hu
   k608 p14 p18
  have k657:c 27 = 2 → c 38 ≠ 0 → c 23 ≠ 2 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k422 a0 hu a3)
   let p1:=fun hu=>k239 hu p0
   let p2:=fun hu=>k292 a0 hu
   let p3:=nn (fun hu=>k68 a1 hu p2)
   let p4:=fun hu=>k316 hu p3
   k37 p1 p4 a2
  have k658:c 38 ≠ 0 → c 13 ≠ 0 → c 48 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k655 hu a2 a3
   let p1:=fun hu=>k613 hu p0 a1
   let p2:=nn (fun hu=>k642 hu p1)
   let p3:=fun hu=>k202 p2 hu
   let p4:=fun hu=>k608 hu p3
   let p5:=fun hu=>k126 p2 hu
   let p6:=fun hu=>k624 hu p5
   let p7:=nn (fun hu=>k21 a1 hu p5)
   let p8:=fun hu=>k325 p7 hu
   let p9:=nn (fun hu=>k654 hu a2 a3)
   let p10:=nn (fun hu=>k384 p9 hu)
   let p11:=fun hu=>k74 hu p10
   let p12:=fun hu=>k215 hu a3
   let p13:=nn (fun hu=>k643 p12 hu)
   let p14:=fun hu=>k250 p13 hu
   let p15:=fun hu=>k573 hu p11 p14
   let p16:=fun hu=>k289 hu p10
   let p17:=nn (fun hu=>k17 p15 hu p16)
   let p18:=fun hu=>k97 p17 hu
   let p19:=nn (fun hu=>k80 hu p18 p14)
   let p20:=fun hu=>k154 hu p19
   let p21:=fun hu=>k304 hu a3
   let p22:=nn (fun hu=>k10 p20 p21 hu)
   let p23:=fun hu=>k314 p22 hu
   let p24:=fun hu=>k147 p9 hu
   let p25:=nn (fun hu=>k647 p24 hu)
   let p26:=fun hu=>k128 hu p25
   let p27:=fun hu=>k657 hu a0 p23 p26
   let p28:=nn (fun hu=>k625 hu p8 a0 p3 a2 p27)
   let p29:=fun hu=>k285 p28 hu
   let p30:=fun hu=>k102 hu p10
   let p31:=fun hu=>k631 hu p15 p11 p30
   let p32:=nn (fun hu=>k651 p4 hu a3 p6 p29 p15 p31 a2 p0)
   let p33:=fun hu=>k276 hu p7
   let p34:=nn (fun hu=>k582 hu p3 p8 p33 p6 p29 a2 p4)
   let p35:=fun hu=>k354 hu p34
   let p36:=fun hu=>k656 hu a0 a1 a2 a3
   k488 p32 p35 a2 a0 p36
  have k659:c 13 ≠ 0 → c 48 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k655 hu a1 a2
   let p1:=fun hu=>k613 hu p0 a0
   let p2:=nn (fun hu=>k642 hu p1)
   let p3:=fun hu=>k202 p2 hu
   let p4:=fun hu=>k608 hu p3
   let p5:=nn (fun hu=>k654 hu a1 a2)
   let p6:=nn (fun hu=>k384 p5 hu)
   let p7:=fun hu=>k74 hu p6
   let p8:=fun hu=>k215 hu a2
   let p9:=nn (fun hu=>k643 p8 hu)
   let p10:=fun hu=>k250 p9 hu
   let p11:=fun hu=>k573 hu p7 p10
   let p12:=nn (fun hu=>k658 hu a0 a1 a2)
   let p13:=fun hu=>k315 hu p12
   let p14:=fun hu=>k605 hu p11 a2 p13
   let p15:=fun hu=>k126 p2 hu
   let p16:=fun hu=>k624 hu p15
   let p17:=fun hu=>k69 p12 hu
   let p18:=fun hu=>k102 hu p6
   let p19:=fun hu=>k631 hu p11 p7 p18
   k651 p4 p14 a2 p16 p17 p11 p19 a1 p0
  have k660:c 32 ≠ 2 → c 48 ≠ 1 → c 43 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k659 hu a1 a2)
   let p1:=nn (fun hu=>k408 hu p0)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k655 hu a1 a2
   let p4:=nn (fun hu=>k45 p2 p3 hu)
   let p5:=fun hu=>k347 p4 hu
   let p6:=nn (fun hu=>k654 hu a1 a2)
   let p7:=nn (fun hu=>k384 p6 hu)
   let p8:=fun hu=>k74 hu p7
   let p9:=fun hu=>k215 hu a2
   let p10:=nn (fun hu=>k643 p9 hu)
   let p11:=fun hu=>k250 p10 hu
   let p12:=fun hu=>k573 hu p8 p11
   let p13:=fun hu=>k102 hu p7
   let p14:=fun hu=>k631 hu p12 p8 p13
   let p15:=fun hu=>k275 hu p0
   let p16:=nn (fun hu=>k601 p14 p5 p15 a1 hu p12 a2)
   let p17:=nn (fun hu=>k605 p16 p12 a2 hu)
   let p18:=fun hu=>k315 p17 hu
   let p19:=nn (fun hu=>k633 p5 hu p18 a0 p8 p13 a1 a2)
   let p20:=fun hu=>k640 p4 p18 hu p8 p13 a1 a2
   let p21:=fun hu=>k239 p17 hu
   let p22:=fun hu=>k147 p6 hu
   let p23:=nn (fun hu=>k647 p22 hu)
   let p24:=fun hu=>k128 hu p23
   let p25:=fun hu=>k422 hu p21 p24
   let p26:=nn (fun hu=>k632 p19 p2 p18 hu p20 a1 p25)
   let p27:=nn (fun hu=>k56 hu p20 a0)
   let p28:=fun hu=>k197 p27 hu
   let p29:=nn (fun hu=>k88 p28 a1 hu)
   k134 p26 p29
  have k661:c 48 ≠ 1 → c 43 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k654 hu a0 a1)
   let p1:=nn (fun hu=>k384 p0 hu)
   let p2:=fun hu=>k74 hu p1
   let p3:=fun hu=>k215 hu a1
   let p4:=nn (fun hu=>k643 p3 hu)
   let p5:=fun hu=>k250 p4 hu
   let p6:=fun hu=>k573 hu p2 p5
   let p7:=fun hu=>k102 hu p1
   let p8:=fun hu=>k631 hu p6 p2 p7
   let p9:=nn (fun hu=>k659 hu a0 a1)
   let p10:=nn (fun hu=>k408 hu p9)
   let p11:=fun hu=>k171 p10 hu
   let p12:=fun hu=>k655 hu a0 a1
   let p13:=nn (fun hu=>k45 p11 p12 hu)
   let p14:=fun hu=>k347 p13 hu
   let p15:=fun hu=>k275 hu p9
   let p16:=nn (fun hu=>k601 p8 p14 p15 a0 hu p6 a1)
   let p17:=nn (fun hu=>k605 p16 p6 a1 hu)
   let p18:=fun hu=>k315 p17 hu
   let p19:=nn (fun hu=>k660 hu a0 a1)
   let p20:=fun hu=>k238 p19 hu
   let p21:=fun hu=>k199 p19 hu
   let p22:=nn (fun hu=>k88 hu a0 p21)
   let p23:=fun hu=>k245 p22 hu
   let p24:=fun hu=>k59 hu p19
   let p25:=fun hu=>k239 p17 hu
   let p26:=fun hu=>k147 p0 hu
   let p27:=nn (fun hu=>k647 p26 hu)
   let p28:=fun hu=>k128 hu p27
   let p29:=fun hu=>k422 hu p25 p28
   k635 p18 p20 p23 p24 p29
  have k662:c 34 = 2 → c 43 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k661 hu a1)
   let p1:=nn (fun hu=>k621 p0 a1 hu)
   let p2:=nn (fun hu=>k384 p1 hu)
   let p3:=fun hu=>k74 hu p2
   let p4:=fun hu=>k215 hu a1
   let p5:=nn (fun hu=>k643 p4 hu)
   let p6:=fun hu=>k250 p5 hu
   let p7:=fun hu=>k573 hu p3 p6
   let p8:=fun hu=>k289 hu p2
   let p9:=nn (fun hu=>k17 p7 hu p8)
   let p10:=fun hu=>k94 p9 hu
   let p11:=nn (fun hu=>k555 hu p10 p7 a1)
   let p12:=fun hu=>k102 hu p2
   let p13:=fun hu=>k307 hu p0
   let p14:=nn (fun hu=>k617 a0 hu p13)
   let p15:=fun hu=>k46 hu p14
   let p16:=fun hu=>k64 hu a0
   let p17:=fun hu=>k202 hu a0
   let p18:=nn (fun hu=>k642 p17 hu)
   let p19:=fun hu=>k125 p18 hu
   let p20:=fun hu=>k246 p0 hu
   let p21:=fun hu=>k219 hu p0
   let p22:=fun hu=>k204 hu p0
   let p23:=fun hu=>k198 hu p0
   let p24:=fun hu=>k133 hu p0
   let p25:=fun hu=>k304 hu a1
   let p26:=fun hu=>k172 hu p14
   let p27:=fun hu=>k271 a0 hu
   let p28:=nn (fun hu=>k482 p0 hu p26 p16 p27)
   let p29:=fun hu=>k348 p28 hu
   let p30:=fun hu=>k225 p14 hu
   let p31:=fun hu=>k48 p14 hu
   let p32:=nn (fun hu=>k396 p2 hu p29 p30 p0 p31)
   let p33:=fun hu=>k336 hu p32
   let p34:=fun hu=>k239 hu p32
   k606 p11 p12 p15 p16 p19 p13 p20 p21 p22 p23 p24 p3 p25 p33 p34
  have k663:c 43 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k661 hu a0)
   let p1:=nn (fun hu=>k621 p0 a0 hu)
   let p2:=nn (fun hu=>k384 p1 hu)
   let p3:=fun hu=>k74 hu p2
   let p4:=fun hu=>k215 hu a0
   let p5:=nn (fun hu=>k643 p4 hu)
   let p6:=fun hu=>k250 p5 hu
   let p7:=fun hu=>k573 hu p3 p6
   let p8:=fun hu=>k289 hu p2
   let p9:=nn (fun hu=>k17 p7 hu p8)
   let p10:=fun hu=>k77 hu a0
   let p11:=fun hu=>k662 hu a0
   let p12:=fun hu=>k608 hu p11
   let p13:=fun hu=>k246 p0 hu
   let p14:=fun hu=>k559 hu p13 p11 p12
   let p15:=nn (fun hu=>k374 p1 p10 p12 hu p0 p14)
   let p16:=nn (fun hu=>k394 p15 hu p8 p12 p0 p14)
   k97 p9 p16
  have k664:c 16 ≠ 0 → c 11 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k532 a2 hu a1 a0)
   let p1:=fun hu=>k352 p0 hu
   let p2:=nn (fun hu=>k19 hu p1 a1)
   let p3:=fun hu=>k300 p2 hu
   let p4:=fun hu=>k663 hu
   let p5:=fun hu=>k180 p0 hu
   let p6:=nn (fun hu=>k643 p5 hu)
   let p7:=fun hu=>k216 p6 hu
   k76 p3 p4 p7
  have k665:c 11 = 2 → c 27 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k663 hu
   let p1:=fun hu=>k302 a0 hu
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k253 hu a0
   let p4:=nn (fun hu=>k422 a1 hu p3)
   k230 p2 p4
  have k666:c 30 = 0 → c 31 ≠ 2 → c 29 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=nn (fun hu=>k52 p0 hu a1)
   let p2:=fun hu=>k346 hu p1
   let p3:=fun hu=>k321 a0 hu
   let p4:=nn (fun hu=>k65 p3 a3 hu)
   let p5:=fun hu=>k226 hu p4
   k45 a2 p2 p5
  have k667:c 27 = 2 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k219 hu a1
   let p1:=fun hu=>k338 a0 hu
   let p2:=fun hu=>k42 hu a0
   let p3:=fun hu=>k452 hu p1 p2
   let p4:=fun hu=>k665 hu a0
   let p5:=fun hu=>k428 hu p3 p4
   let p6:=nn (fun hu=>k664 p5 p4 hu)
   let p7:=fun hu=>k243 hu p6
   let p8:=fun hu=>k87 p6 hu
   let p9:=fun hu=>k430 hu p5 p7 p8
   let p10:=fun hu=>k207 hu p6
   let p11:=nn (fun hu=>k28 p5 p10 hu)
   let p12:=fun hu=>k310 hu p6
   let p13:=fun hu=>k536 hu a1 p11 p6 p12
   let p14:=fun hu=>k196 a0 hu
   let p15:=fun hu=>k538 p14 hu p13 p11 p12
   let p16:=fun hu=>k246 a1 hu
   let p17:=nn (fun hu=>k91 p15 p16 hu)
   let p18:=fun hu=>k271 hu p17
   let p19:=nn (fun hu=>k63 hu p13 p18)
   let p20:=fun hu=>k342 hu p19
   let p21:=fun hu=>k307 hu a1
   let p22:=nn (fun hu=>k32 p20 p21 hu)
   let p23:=fun hu=>k326 hu p22
   let p24:=fun hu=>k133 hu a1
   let p25:=fun hu=>k192 p6 hu
   let p26:=nn (fun hu=>k648 hu p25)
   let p27:=fun hu=>k266 hu p26
   let p28:=fun hu=>k535 hu p23 p24 p27
   let p29:=fun hu=>k666 hu p28 p27 p7
   let p30:=fun hu=>k118 hu a0
   let p31:=nn (fun hu=>k641 hu p30)
   let p32:=fun hu=>k109 p31 hu
   let p33:=nn (fun hu=>k391 p1 p9 hu p29 p32 p6 a1 p14 p12)
   let p34:=fun hu=>k143 p33 hu
   let p35:=nn (fun hu=>k60 hu p0 p34)
   let p36:=fun hu=>k227 hu p35
   let p37:=fun hu=>k262 p33 hu
   let p38:=nn (fun hu=>k49 p29 hu p37)
   let p39:=fun hu=>k122 p38 hu
   k52 p36 p39 p28
  have k668:c 47 = 1 → c 31 = 1 → c 30 ≠ 0 → c 48 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k346 hu a1
   let p1:=fun hu=>k307 hu a3
   let p2:=fun hu=>k617 hu p0 p1
   let p3:=fun hu=>k608 hu p2
   let p4:=fun hu=>k667 hu a3
   let p5:=fun hu=>k363 hu p3 p4
   let p6:=nn (fun hu=>k614 p2 hu a3 p4)
   let p7:=fun hu=>k70 p6 hu
   let p8:=fun hu=>k198 hu a3
   let p9:=fun hu=>k290 hu p6
   let p10:=fun hu=>k540 hu p7 p8 p9
   let p11:=nn (fun hu=>k67 hu p5 p10)
   let p12:=fun hu=>k207 hu a0
   let p13:=fun hu=>k122 hu a1
   let p14:=nn (fun hu=>k49 a2 p13 hu)
   let p15:=fun hu=>k262 hu p14
   let p16:=fun hu=>k310 hu a0
   let p17:=fun hu=>k392 hu p15 a2 p3 a0 a3 p10 p16
   let p18:=nn (fun hu=>k28 hu p12 p17)
   let p19:=nn (fun hu=>k41 p9 hu p4)
   let p20:=fun hu=>k337 p19 hu
   let p21:=nn (fun hu=>k384 p18 hu)
   let p22:=fun hu=>k186 hu p21
   let p23:=nn (fun hu=>k644 hu p22)
   let p24:=fun hu=>k278 p23 hu
   let p25:=fun hu=>k146 hu p14
   let p26:=fun hu=>k394 hu p24 p25 p3 a3 p10
   let p27:=nn (fun hu=>k81 hu p20 p26)
   let p28:=fun hu=>k230 hu p27
   k373 p11 p18 p28 p26 a3
  have k669:c 16 = 0 → c 45 ≠ 1 → c 37 ≠ 2 → c 12 ≠ 0 → c 9 ≠ 2 → c 48 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k667 hu a5
   let p1:=fun hu=>k363 hu a3 p0
   let p2:=nn (fun hu=>k67 hu p1 a2)
   let p3:=nn (fun hu=>k384 a0 hu)
   let p4:=fun hu=>k186 hu p3
   let p5:=nn (fun hu=>k644 hu p4)
   let p6:=fun hu=>k278 p5 hu
   let p7:=fun hu=>k394 hu p6 a4 a3 a5 a2
   let p8:=nn (fun hu=>k81 hu a1 p7)
   let p9:=fun hu=>k230 hu p8
   k373 p2 a0 p9 p7 a5
  have k670:c 31 = 1 → c 30 ≠ 0 → c 35 ≠ 1 → c 48 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k122 hu a0
   let p1:=nn (fun hu=>k49 a1 p0 hu)
   let p2:=fun hu=>k323 p1 hu
   let p3:=nn (fun hu=>k65 hu a2 p2)
   let p4:=fun hu=>k100 p3 hu
   let p5:=fun hu=>k346 hu a0
   let p6:=fun hu=>k307 hu a3
   let p7:=fun hu=>k617 hu p5 p6
   let p8:=fun hu=>k667 hu a3
   let p9:=nn (fun hu=>k614 p7 hu a3 p8)
   let p10:=fun hu=>k290 hu p9
   let p11:=nn (fun hu=>k41 p10 hu p8)
   let p12:=fun hu=>k337 p11 hu
   let p13:=fun hu=>k70 p9 hu
   let p14:=fun hu=>k198 hu a3
   let p15:=fun hu=>k540 hu p13 p14 p10
   let p16:=fun hu=>k608 hu p7
   let p17:=fun hu=>k146 hu p1
   let p18:=fun hu=>k669 hu p12 p15 p16 p17 a3
   let p19:=fun hu=>k242 p3 hu
   let p20:=fun hu=>k668 hu a0 a1 a3
   let p21:=nn (fun hu=>k86 p19 p20 hu)
   let p22:=fun hu=>k208 hu p21
   let p23:=nn (fun hu=>k28 p18 hu p22)
   let p24:=fun hu=>k222 p23 hu
   let p25:=nn (fun hu=>k73 p4 p24 hu)
   let p26:=fun hu=>k186 hu p25
   let p27:=nn (fun hu=>k644 hu p26)
   let p28:=fun hu=>k607 hu p18
   let p29:=nn (fun hu=>k81 p28 p12 hu)
   let p30:=nn (fun hu=>k394 p29 hu p17 p16 a3 p15)
   k278 p27 p30
  have k671:c 35 = 2 → c 47 ≠ 1 → c 29 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k244 a0 hu
   let p1:=nn (fun hu=>k86 hu a1 p0)
   let p2:=fun hu=>k191 p1 hu
   let p3:=fun hu=>k226 hu a0
   let p4:=nn (fun hu=>k45 a2 hu p3)
   let p5:=fun hu=>k267 p4 hu
   k648 p2 p5
  have k672:c 34 = 2 → c 0 ≠ 0 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k64 hu a0
   let p1:=fun hu=>k271 a0 hu
   let p2:=nn (fun hu=>k482 a2 a1 hu p0 p1)
   let p3:=fun hu=>k307 hu a2
   let p4:=nn (fun hu=>k617 a0 hu p3)
   k172 p2 p4
  have k673:c 45 = 2 → c 16 ≠ 0 → c 29 ≠ 0 → c 34 ≠ 2 → c 35 ≠ 1 → c 48 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k621 a5 hu a1
   let p1:=fun hu=>k232 hu a0
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k300 hu p2
   let p4:=fun hu=>k105 hu a0
   let p5:=fun hu=>k366 hu p3 p4
   let p6:=nn (fun hu=>k28 a1 hu p5)
   let p7:=fun hu=>k207 p6 hu
   let p8:=fun hu=>k671 hu p7 a2
   let p9:=nn (fun hu=>k65 hu a4 p8)
   let p10:=fun hu=>k100 p9 hu
   let p11:=fun hu=>k222 p6 hu
   let p12:=fun hu=>k338 hu a0
   let p13:=nn (fun hu=>k614 a3 hu a5 p12)
   let p14:=fun hu=>k315 hu p13
   let p15:=fun hu=>k241 hu a0
   let p16:=nn (fun hu=>k37 p14 hu p15)
   let p17:=fun hu=>k313 hu p16
   let p18:=fun hu=>k303 hu p2
   let p19:=fun hu=>k152 hu p16
   let p20:=fun hu=>k70 p13 hu
   let p21:=fun hu=>k204 hu a5
   let p22:=fun hu=>k556 p19 hu p20 p21 p14
   let p23:=fun hu=>k420 p17 p18 p22 hu
   k73 p10 p11 p23
  have k674:c 16 ≠ 0 → c 29 ≠ 0 → c 34 ≠ 2 → c 35 ≠ 1 → c 48 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k607 hu a0
   let p1:=fun hu=>k673 hu a0 a1 a2 a3 a4
   let p2:=nn (fun hu=>k81 p0 hu p1)
   let p3:=fun hu=>k337 hu p2
   let p4:=fun hu=>k667 hu a4
   let p5:=nn (fun hu=>k41 hu p3 p4)
   let p6:=fun hu=>k608 hu a2
   let p7:=fun hu=>k363 hu p6 p4
   let p8:=fun hu=>k246 a4 hu
   let p9:=fun hu=>k559 hu p8 a2 p6
   let p10:=nn (fun hu=>k67 hu p7 p9)
   k194 p5 p10
  have k675:c 16 = 0 → c 34 ≠ 2 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k246 a2 hu
   let p1:=fun hu=>k608 hu a1
   let p2:=fun hu=>k559 hu p0 a1 p1
   let p3:=nn (fun hu=>k384 a0 hu)
   let p4:=fun hu=>k289 hu p3
   let p5:=nn (fun hu=>k669 a0 hu p2 p1 p4 a2)
   let p6:=fun hu=>k84 p5 hu
   let p7:=fun hu=>k667 hu a2
   let p8:=fun hu=>k363 hu p1 p7
   let p9:=nn (fun hu=>k67 hu p8 p2)
   let p10:=fun hu=>k194 hu p9
   let p11:=fun hu=>k452 hu p6 p10
   let p12:=fun hu=>k104 hu p5
   let p13:=fun hu=>k147 a0 hu
   let p14:=nn (fun hu=>k647 p13 hu)
   let p15:=fun hu=>k128 hu p14
   k4 p11 p12 p15
  have k676:c 31 = 0 → c 35 ≠ 1 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k345 hu a0
   let p1:=fun hu=>k348 hu a0
   let p2:=fun hu=>k672 hu p1 a2
   let p3:=nn (fun hu=>k674 hu p0 p2 a1 a2)
   k675 p3 p2 a2
  have k677:c 31 ≠ 2 → c 35 ≠ 1 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k676 hu a1 a2
   let p1:=nn (fun hu=>k52 p0 hu a0)
   let p2:=nn (fun hu=>k670 p1 hu a1 a2)
   let p3:=fun hu=>k260 hu p2
   let p4:=fun hu=>k346 hu p1
   let p5:=fun hu=>k307 hu a2
   let p6:=fun hu=>k617 hu p4 p5
   let p7:=fun hu=>k675 hu p6 a2
   let p8:=fun hu=>k607 hu p7
   let p9:=fun hu=>k667 hu a2
   let p10:=nn (fun hu=>k614 p6 hu a2 p9)
   let p11:=fun hu=>k290 hu p10
   let p12:=nn (fun hu=>k41 p11 hu p9)
   let p13:=fun hu=>k337 p12 hu
   let p14:=nn (fun hu=>k81 p8 p13 hu)
   let p15:=fun hu=>k105 hu p14
   let p16:=fun hu=>k233 hu p10
   let p17:=fun hu=>k204 hu a2
   let p18:=nn (fun hu=>k30 p16 p17 hu)
   let p19:=fun hu=>k265 hu p18
   let p20:=fun hu=>k608 hu p6
   let p21:=fun hu=>k70 p10 hu
   let p22:=fun hu=>k198 hu a2
   let p23:=fun hu=>k540 hu p21 p22 p11
   let p24:=nn (fun hu=>k423 p8 p15 p19 hu p20 p16 p23)
   let p25:=fun hu=>k152 hu p24
   let p26:=fun hu=>k315 hu p10
   let p27:=fun hu=>k556 p25 hu p21 p17 p26
   let p28:=fun hu=>k663 hu
   let p29:=fun hu=>k232 hu p14
   let p30:=nn (fun hu=>k76 hu p28 p29)
   let p31:=fun hu=>k303 hu p30
   let p32:=fun hu=>k313 hu p24
   let p33:=nn (fun hu=>k10 p31 p32 hu)
   let p34:=fun hu=>k295 p33 hu
   let p35:=nn (fun hu=>k72 p27 hu p34)
   let p36:=fun hu=>k175 hu p35
   let p37:=nn (fun hu=>k13 hu p25 p19)
   let p38:=fun hu=>k327 p37 hu
   let p39:=fun hu=>k355 hu a2
   let p40:=nn (fun hu=>k43 p38 p39 hu)
   let p41:=fun hu=>k282 hu p40
   k7 p3 p36 p41
  have k678:c 34 ≠ 2 → c 3 ≠ 0 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k675 hu a0 a2
   let p1:=fun hu=>k607 hu p0
   let p2:=fun hu=>k608 hu a0
   let p3:=fun hu=>k667 hu a2
   let p4:=fun hu=>k363 hu p2 p3
   let p5:=fun hu=>k246 a2 hu
   let p6:=fun hu=>k559 hu p5 a0 p2
   let p7:=nn (fun hu=>k67 hu p4 p6)
   let p8:=fun hu=>k194 hu p7
   let p9:=nn (fun hu=>k41 p8 hu p3)
   let p10:=fun hu=>k337 p9 hu
   let p11:=nn (fun hu=>k81 p1 p10 hu)
   let p12:=fun hu=>k105 hu p11
   let p13:=nn (fun hu=>k614 a0 hu a2 p3)
   let p14:=fun hu=>k233 hu p13
   let p15:=fun hu=>k204 hu a2
   let p16:=nn (fun hu=>k30 p14 p15 hu)
   let p17:=fun hu=>k265 hu p16
   let p18:=nn (fun hu=>k423 p1 p12 p17 hu p2 p14 p6)
   let p19:=fun hu=>k152 hu p18
   let p20:=fun hu=>k565 a2 a0 hu p2
   let p21:=fun hu=>k315 hu p13
   let p22:=fun hu=>k556 p19 hu p20 p15 p21
   let p23:=fun hu=>k663 hu
   let p24:=fun hu=>k232 hu p11
   let p25:=nn (fun hu=>k76 hu p23 p24)
   let p26:=fun hu=>k303 hu p25
   let p27:=fun hu=>k313 hu p18
   let p28:=nn (fun hu=>k10 p26 p27 hu)
   let p29:=fun hu=>k295 p28 hu
   let p30:=nn (fun hu=>k72 p22 hu p29)
   let p31:=fun hu=>k175 hu p30
   let p32:=nn (fun hu=>k13 hu p19 p17)
   let p33:=fun hu=>k327 p32 hu
   let p34:=fun hu=>k355 hu a2
   let p35:=nn (fun hu=>k43 p33 p34 hu)
   let p36:=fun hu=>k282 hu p35
   k7 a1 p31 p36
  have k679:c 16 = 1 → c 41 ≠ 2 → c 29 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=fun hu=>k671 hu p0 a2
   let p2:=nn (fun hu=>k65 hu a3 p1)
   let p3:=fun hu=>k222 a0 hu
   let p4:=nn (fun hu=>k73 hu p3 a1)
   k100 p2 p4
  have k680:c 1 = 2 → c 45 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k136 a0 hu
   let p1:=nn (fun hu=>k641 hu p0)
   let p2:=fun hu=>k117 p1 hu
   let p3:=fun hu=>k105 a0 hu
   let p4:=nn (fun hu=>k81 a1 hu p3)
   let p5:=fun hu=>k337 hu p4
   k41 p2 p5 a2
  have k681:c 16 ≠ 0 → c 35 ≠ 1 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k607 hu a0
   let p1:=fun hu=>k676 hu a1 a2
   let p2:=nn (fun hu=>k677 hu a1 a2)
   let p3:=fun hu=>k347 hu p2
   let p4:=fun hu=>k396 hu p0 p1 a1 a2 p3
   let p5:=fun hu=>k219 hu a2
   let p6:=fun hu=>k229 p2 hu
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k141 hu p7
   let p9:=nn (fun hu=>k678 hu p8 a2)
   let p10:=fun hu=>k307 hu a2
   let p11:=nn (fun hu=>k617 p9 hu p10)
   let p12:=fun hu=>k46 hu p11
   let p13:=fun hu=>k679 hu p4 p12 a1
   let p14:=nn (fun hu=>k28 a0 p13 hu)
   let p15:=fun hu=>k148 p14 hu
   let p16:=nn (fun hu=>k647 hu p15)
   let p17:=fun hu=>k127 hu p16
   let p18:=fun hu=>k667 hu a2
   let p19:=fun hu=>k680 hu p0 p18
   let p20:=nn (fun hu=>k4 p17 hu p19)
   let p21:=fun hu=>k341 hu p14
   let p22:=nn (fun hu=>k664 a0 p21 hu)
   let p23:=fun hu=>k310 hu p22
   let p24:=fun hu=>k398 hu p14 p23
   let p25:=nn (fun hu=>k81 p0 hu p24)
   k104 p20 p25
  have k682:c 35 ≠ 1 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k681 hu a0 a1)
   let p1:=nn (fun hu=>k384 p0 hu)
   let p2:=fun hu=>k676 hu a0 a1
   let p3:=nn (fun hu=>k677 hu a0 a1)
   let p4:=fun hu=>k347 hu p3
   let p5:=nn (fun hu=>k396 p1 hu p2 a0 a1 p4)
   let p6:=fun hu=>k103 hu p5
   let p7:=nn (fun hu=>k428 p0 p6 hu)
   let p8:=fun hu=>k230 hu p5
   let p9:=fun hu=>k663 hu
   let p10:=nn (fun hu=>k76 p8 p9 hu)
   k302 p7 p10
  have k683:c 48 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k682 hu a0)
   let p1:=fun hu=>k101 p0 hu
   let p2:=fun hu=>k225 hu p0
   let p3:=fun hu=>k307 hu a0
   let p4:=fun hu=>k617 hu p2 p3
   let p5:=fun hu=>k675 hu p4 a0
   let p6:=fun hu=>k607 hu p5
   let p7:=fun hu=>k667 hu a0
   let p8:=fun hu=>k680 hu p6 p7
   let p9:=nn (fun hu=>k678 p4 hu a0)
   let p10:=fun hu=>k280 p9 hu
   let p11:=fun hu=>k355 hu a0
   let p12:=nn (fun hu=>k43 p10 p11 hu)
   let p13:=fun hu=>k329 hu p12
   let p14:=fun hu=>k608 hu p4
   let p15:=nn (fun hu=>k614 p4 hu a0 p7)
   let p16:=fun hu=>k233 hu p15
   let p17:=fun hu=>k70 p15 hu
   let p18:=fun hu=>k198 hu a0
   let p19:=fun hu=>k290 hu p15
   let p20:=fun hu=>k540 hu p17 p18 p19
   let p21:=nn (fun hu=>k423 p6 p8 p13 hu p14 p16 p20)
   let p22:=fun hu=>k313 hu p21
   let p23:=fun hu=>k663 hu
   let p24:=fun hu=>k243 p0 hu
   let p25:=nn (fun hu=>k664 p5 hu p24)
   let p26:=fun hu=>k302 p25 hu
   let p27:=nn (fun hu=>k76 hu p23 p26)
   let p28:=fun hu=>k303 hu p27
   let p29:=fun hu=>k174 p9 hu
   let p30:=fun hu=>k420 p22 p28 p29 hu
   let p31:=nn (fun hu=>k73 hu p1 p30)
   let p32:=fun hu=>k287 hu p31
   let p33:=nn (fun hu=>k41 p19 hu p7)
   let p34:=fun hu=>k337 p33 hu
   let p35:=nn (fun hu=>k81 p6 p34 hu)
   let p36:=fun hu=>k260 p9 hu
   let p37:=fun hu=>k322 hu p0
   let p38:=nn (fun hu=>k49 p36 p37 hu)
   let p39:=fun hu=>k146 hu p38
   let p40:=nn (fun hu=>k394 p35 hu p39 p14 a0 p20)
   let p41:=fun hu=>k97 hu p40
   k17 p32 p41 p39
  have k684:c 23 = 1 → c 40 ≠ 1 → c 0 ≠ 0 → c 31 = 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k683 hu
   let p1:=fun hu=>k152 hu a0
   let p2:=fun hu=>k600 a3 hu a2 p0 p1
   let p3:=fun hu=>k313 hu a0
   let p4:=nn (fun hu=>k10 a4 p3 hu)
   let p5:=fun hu=>k295 p4 hu
   k72 p2 a1 p5
  have k685:c 6 = 2 → c 40 ≠ 1 → c 0 ≠ 0 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k298 a0 hu
   let p1:=nn (fun hu=>k72 hu a1 p0)
   let p2:=fun hu=>k683 hu
   let p3:=fun hu=>k14 hu a0
   k600 a3 p1 a2 p2 p3
  have k686:c 48 = 0 → c 31 = 1 → c 31 ≠ 2 → c 23 ≠ 2 → c 19 ≠ 1 → c 34 ≠ 2 → c 9 ≠ 0 → c 5 ≠ 0 → c 1 ≠ 2 → c 30 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k132 hu a0
   let p1:=fun hu=>k89 a0 hu
   let p2:=fun hu=>k599 hu a9 a2 p0 p1 a6
   let p3:=fun hu=>k684 hu p2 p0 a1 a7
   let p4:=nn (fun hu=>k37 hu p3 a3)
   let p5:=fun hu=>k151 hu p4
   let p6:=fun hu=>k685 hu p2 p0 a1
   let p7:=fun hu=>k608 hu a5
   let p8:=fun hu=>k203 hu a0
   let p9:=nn (fun hu=>k423 a10 a8 p6 p3 p7 p8 hu)
   let p10:=fun hu=>k315 p4 hu
   let p11:=fun hu=>k623 p9 hu a4 p10 a5 p1
   k13 p5 p11 p6
  have k687:c 38 = 1 → c 19 ≠ 1 → c 34 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k285 hu a0
   let p1:=fun hu=>k69 hu a0
   let p2:=fun hu=>k614 a2 p1 hu a3
   k625 p0 a1 p1 a2 p2 a3
  have k688:c 29 = 0 → c 9 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 2 → c 1 ≠ 2 → c 30 ≠ 1 → c 29 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k171 hu a0
   let p1:=fun hu=>k408 p0 hu
   let p2:=fun hu=>k613 hu a6 p1
   let p3:=nn (fun hu=>k642 hu p2)
   let p4:=fun hu=>k202 p3 hu
   let p5:=fun hu=>k126 p3 hu
   let p6:=nn (fun hu=>k21 p1 hu p5)
   let p7:=fun hu=>k325 p6 hu
   let p8:=fun hu=>k276 hu p6
   let p9:=fun hu=>k624 hu p5
   let p10:=fun hu=>k687 hu p7 p4 a3
   let p11:=fun hu=>k683 hu
   let p12:=fun hu=>k608 hu p4
   let p13:=nn (fun hu=>k582 hu p4 p7 p8 p9 p10 p11 p12)
   let p14:=nn (fun hu=>k650 a0 hu p9 p10 p11 p12)
   let p15:=fun hu=>k55 p14 hu
   let p16:=nn (fun hu=>k686 p13 p14 p15 hu p7 p4 a1 a2 a4 a5 a7)
   let p17:=fun hu=>k241 p16 hu
   let p18:=fun hu=>k317 p16 hu
   let p19:=nn (fun hu=>k68 hu p10 p18)
   let p20:=fun hu=>k290 hu p19
   let p21:=fun hu=>k452 hu p17 p20
   let p22:=nn (fun hu=>k81 a7 hu p17)
   let p23:=fun hu=>k104 hu p22
   k4 p21 p23 a4
  have k689:c 38 = 0 → c 23 ≠ 1 → c 27 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k290 hu a0
   let p1:=nn (fun hu=>k41 p0 hu a2)
   let p2:=fun hu=>k337 p1 hu
   let p3:=fun hu=>k315 hu a0
   let p4:=nn (fun hu=>k37 p3 a1 hu)
   let p5:=fun hu=>k241 p4 hu
   k81 a3 p2 p5
  have k690:c 32 ≠ 2 → c 38 ≠ 0 → c 6 ≠ 2 → c 23 ≠ 1 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k683 hu
   let p1:=fun hu=>k493 hu a1 p0 a3 a0
   let p2:=fun hu=>k488 hu a4 p0 a1 a0
   k13 p1 p2 a2
  have k691:c 48 = 0 → c 31 = 1 → c 31 ≠ 2 → c 9 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 2 → c 30 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k132 hu a0
   let p1:=fun hu=>k89 a0 hu
   let p2:=fun hu=>k599 hu a6 a2 p0 p1 a3
   let p3:=fun hu=>k684 hu p2 p0 a1 a4
   let p4:=fun hu=>k689 hu p3 a5 a7
   let p5:=fun hu=>k685 hu p2 p0 a1
   let p6:=fun hu=>k354 hu a0
   let p7:=nn (fun hu=>k690 hu p4 p5 p3 p6)
   let p8:=fun hu=>k238 p7 hu
   let p9:=fun hu=>k245 a0 hu
   let p10:=fun hu=>k59 hu p7
   k635 p4 p8 p9 p10 a5
  have k692:c 9 ≠ 0 → c 31 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 2 → c 1 ≠ 2 → c 30 ≠ 1 → c 29 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k688 hu a0 a2 a3 a4 a5 a6 a7
   let p1:=nn (fun hu=>k45 p0 a6 hu)
   let p2:=fun hu=>k347 p1 hu
   let p3:=nn (fun hu=>k52 a1 hu p2)
   let p4:=fun hu=>k349 hu p3
   let p5:=fun hu=>k691 hu p3 p2 a0 a2 a3 a5 a7
   let p6:=fun hu=>k683 hu
   let p7:=nn (fun hu=>k88 p5 p6 hu)
   let p8:=fun hu=>k134 hu p7
   let p9:=nn (fun hu=>k2 hu p4 p8)
   let p10:=fun hu=>k275 p9 hu
   let p11:=fun hu=>k613 hu a6 p10
   let p12:=nn (fun hu=>k642 hu p11)
   let p13:=fun hu=>k202 p12 hu
   let p14:=fun hu=>k608 hu p13
   let p15:=fun hu=>k173 hu p1
   let p16:=nn (fun hu=>k652 p14 p5 p15 p4 p6 hu)
   let p17:=fun hu=>k569 hu p15
   let p18:=nn (fun hu=>k21 p10 hu p17)
   let p19:=fun hu=>k325 p18 hu
   k687 p16 p19 p13 a3
  have k693:c 0 = 0 → c 0 ≠ 1 → c 27 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=fun hu=>k613 hu a3 p0
   let p2:=nn (fun hu=>k642 hu p1)
   let p3:=fun hu=>k126 p2 hu
   let p4:=nn (fun hu=>k21 p0 hu p3)
   let p5:=fun hu=>k202 p2 hu
   let p6:=fun hu=>k608 hu p5
   let p7:=fun hu=>k132 a0 hu
   let p8:=fun hu=>k624 hu p3
   let p9:=fun hu=>k683 hu
   let p10:=nn (fun hu=>k652 p6 p7 p8 a1 p9 hu)
   let p11:=nn (fun hu=>k687 p10 hu p5 a2)
   k325 p4 p11
  have k694:c 31 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 2 → c 1 ≠ 2 → c 30 ≠ 1 → c 29 ≠ 1 → c 41 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k692 hu a0 a1 a2 a3 a4 a5 a7)
   let p1:=fun hu=>k93 p0 hu
   let p2:=fun hu=>k287 p0 hu
   let p3:=nn (fun hu=>k73 p2 a6 hu)
   let p4:=nn (fun hu=>k420 hu a1 p1 p3)
   let p5:=fun hu=>k313 p4 hu
   let p6:=fun hu=>k689 hu p5 a2 a7
   let p7:=fun hu=>k294 p4 hu
   let p8:=nn (fun hu=>k72 p1 p7 hu)
   let p9:=fun hu=>k298 hu p8
   let p10:=fun hu=>k683 hu
   let p11:=fun hu=>k144 p0 hu
   let p12:=nn (fun hu=>k49 p11 a4 hu)
   let p13:=fun hu=>k123 p12 hu
   let p14:=nn (fun hu=>k52 a0 hu p13)
   let p15:=fun hu=>k349 hu p14
   let p16:=fun hu=>k693 hu p15 a2 a5
   let p17:=nn (fun hu=>k2 p16 p15 hu)
   let p18:=fun hu=>k134 p17 hu
   let p19:=nn (fun hu=>k88 hu p10 p18)
   let p20:=fun hu=>k354 hu p19
   let p21:=nn (fun hu=>k690 hu p6 p9 p5 p20)
   let p22:=fun hu=>k238 p21 hu
   let p23:=fun hu=>k245 p19 hu
   let p24:=fun hu=>k59 hu p21
   k635 p6 p22 p23 p24 a2
  have k695:c 9 = 0 → c 49 ≠ 0 → c 28 ≠ 0 → c 30 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 2 → c 41 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k93 a0 hu
   let p1:=fun hu=>k287 a0 hu
   let p2:=nn (fun hu=>k73 p1 a6 hu)
   let p3:=nn (fun hu=>k420 hu a4 p0 p2)
   let p4:=fun hu=>k313 p3 hu
   let p5:=fun hu=>k689 hu p4 a5 a7
   let p6:=fun hu=>k492 hu a2 a4 a3 p2
   let p7:=nn (fun hu=>k690 hu p5 p6 p4 a2)
   let p8:=fun hu=>k238 p7 hu
   let p9:=fun hu=>k59 hu p7
   k635 p5 p8 a1 p9 a5
  have k696:c 32 = 2 → c 38 ≠ 0 → c 49 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=fun hu=>k59 hu a0
   k635 a1 p0 a2 p1 a3
  have k697:c 38 ≠ 0 → c 41 = 2 → c 49 ≠ 0 → c 3 ≠ 2 → c 9 ≠ 2 → c 30 ≠ 0 → c 31 ≠ 1 → c 5 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k683 hu
   let p1:=fun hu=>k494 hu a3 p0 a6 a5
   let p2:=fun hu=>k696 hu a0 a2 a8
   let p3:=fun hu=>k506 hu a6 a5 a0 p0 a4 p2
   let p4:=fun hu=>k594 hu a3 p1 p3
   let p5:=nn (fun hu=>k420 hu a7 p4 a1)
   let p6:=fun hu=>k492 hu p1 a7 a5 a1
   let p7:=nn (fun hu=>k690 p2 a0 p6 hu p1)
   k313 p5 p7
  have k698:c 41 = 2 → c 49 ≠ 0 → c 3 ≠ 2 → c 9 ≠ 2 → c 30 ≠ 0 → c 31 ≠ 1 → c 5 ≠ 0 → c 27 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k697 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p1:=nn (fun hu=>k689 p0 hu a7 a8)
   let p2:=fun hu=>k313 hu p1
   let p3:=nn (fun hu=>k420 p2 a6 hu a0)
   let p4:=fun hu=>k683 hu
   let p5:=fun hu=>k494 hu a2 p4 a5 a4
   let p6:=fun hu=>k152 hu p1
   k594 p3 a2 p5 p6
  have k699:c 23 = 1 → c 40 ≠ 1 → c 28 ≠ 0 → c 3 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k313 hu a0
   let p1:=nn (fun hu=>k10 a4 p0 hu)
   let p2:=fun hu=>k152 hu a0
   let p3:=fun hu=>k594 hu a3 a2 p2
   let p4:=nn (fun hu=>k72 p3 a1 hu)
   k295 p1 p4
  have k700:c 49 ≠ 0 → c 0 ≠ 0 → c 30 ≠ 0 → c 31 ≠ 2 → c 31 ≠ 1 → c 5 ≠ 0 → c 27 ≠ 2 → c 30 ≠ 1 → c 41 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k683 hu
   let p1:=nn (fun hu=>k49 a2 a7 hu)
   let p2:=fun hu=>k262 hu p1
   let p3:=fun hu=>k146 hu p1
   let p4:=fun hu=>k698 hu a0 p2 p3 a2 a4 a5 a6 a9
   let p5:=nn (fun hu=>k73 hu a8 p4)
   let p6:=fun hu=>k287 hu p5
   let p7:=fun hu=>k599 hu a7 a3 a1 p0 p6
   let p8:=nn (fun hu=>k52 hu a4 a3)
   let p9:=fun hu=>k227 p8 hu
   let p10:=fun hu=>k474 hu p9 p2 p0
   let p11:=fun hu=>k699 hu p7 p10 p2 a5
   let p12:=fun hu=>k689 hu p11 a6 a9
   let p13:=fun hu=>k696 hu p12 a0 a6
   let p14:=nn (fun hu=>k690 p13 p12 hu p11 p10)
   let p15:=fun hu=>k488 hu p10 p0 p12 p13
   let p16:=fun hu=>k594 hu p2 p10 p15
   let p17:=nn (fun hu=>k72 p16 p7 hu)
   k298 p14 p17
  have k701:c 6 = 2 → c 40 ≠ 0 → c 28 ≠ 0 → c 0 ≠ 0 → c 30 ≠ 0 → c 31 ≠ 2 → c 5 ≠ 0 → c 30 ≠ 1 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k298 a0 hu
   let p1:=nn (fun hu=>k72 a1 hu p0)
   let p2:=fun hu=>k683 hu
   let p3:=fun hu=>k492 a0 a2 a6 a4 hu
   let p4:=nn (fun hu=>k73 hu a8 p3)
   let p5:=fun hu=>k287 hu p4
   k599 p1 a7 a5 a3 p2 p5
  have k702:c 23 = 1 → c 40 ≠ 0 → c 28 ≠ 0 → c 3 ≠ 2 → c 0 ≠ 0 → c 31 ≠ 2 → c 5 ≠ 0 → c 30 ≠ 1 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k699 a0 hu a2 a3 a6)
   let p1:=fun hu=>k683 hu
   let p2:=fun hu=>k313 hu a0
   let p3:=fun hu=>k420 p2 a6 a1 hu
   let p4:=nn (fun hu=>k73 hu a8 p3)
   let p5:=fun hu=>k287 hu p4
   k599 p0 a7 a5 a4 p1 p5
  have k703:c 5 ≠ 0 → c 27 ≠ 2 → c 45 ≠ 0 → c 1 ≠ 2 → c 30 ≠ 1 → c 29 ≠ 1 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k694 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k227 p0 hu
   let p2:=fun hu=>k121 hu p0
   let p3:=nn (fun hu=>k49 p2 a4 hu)
   let p4:=fun hu=>k262 hu p3
   let p5:=fun hu=>k683 hu
   let p6:=fun hu=>k474 hu p1 p4 p5
   let p7:=fun hu=>k348 hu p0
   let p8:=fun hu=>k54 p0 hu
   let p9:=fun hu=>k53 p0 hu
   let p10:=nn (fun hu=>k700 hu p7 p2 p8 p9 a0 a1 a4 a6 a2)
   let p11:=fun hu=>k245 hu p10
   let p12:=nn (fun hu=>k88 p11 p5 hu)
   let p13:=fun hu=>k356 hu p12
   let p14:=nn (fun hu=>k43 p6 hu p13)
   let p15:=fun hu=>k328 hu p14
   let p16:=fun hu=>k146 hu p3
   let p17:=nn (fun hu=>k456 p12 hu p6 p4)
   let p18:=fun hu=>k142 hu p17
   let p19:=fun hu=>k418 hu p2 p16 p18
   let p20:=fun hu=>k701 hu p19 p6 p7 p2 p8 a0 a4 a6
   let p21:=nn (fun hu=>k13 hu p15 p20)
   let p22:=fun hu=>k702 hu p19 p6 p4 p7 p8 a0 a4 a6
   let p23:=fun hu=>k199 hu p12
   let p24:=nn (fun hu=>k493 p21 hu p5 p22 p23)
   k689 p24 p22 a1 a2
  have k704:c 35 = 1 → c 16 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k664 a1 hu p0)
   let p2:=fun hu=>k665 p1 hu
   let p3:=fun hu=>k607 hu a1
   let p4:=fun hu=>k680 hu p3 p2
   let p5:=fun hu=>k322 hu a0
   let p6:=fun hu=>k225 hu a0
   let p7:=fun hu=>k101 a0 hu
   let p8:=nn (fun hu=>k703 hu p2 p3 p4 p5 p6 p7)
   let p9:=fun hu=>k303 p8 hu
   let p10:=fun hu=>k663 hu
   let p11:=fun hu=>k302 p1 hu
   k76 p9 p10 p11
  have k705:c 16 = 1 → c 27 ≠ 2 → c 41 ≠ 1 → c 30 ≠ 1 → c 5 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k704 hu a5
   let p1:=fun hu=>k207 a0 hu
   let p2:=fun hu=>k607 hu a5
   let p3:=fun hu=>k680 hu p2 a1
   let p4:=nn (fun hu=>k703 a4 a1 p2 p3 a3 hu a2)
   let p5:=fun hu=>k46 hu p4
   let p6:=fun hu=>k671 hu p1 p5
   let p7:=nn (fun hu=>k65 hu p0 p6)
   let p8:=fun hu=>k321 hu p7
   let p9:=nn (fun hu=>k679 a0 hu p5 p0)
   let p10:=fun hu=>k487 hu a4 p8 p9
   let p11:=fun hu=>k683 hu
   let p12:=fun hu=>k346 p4 hu
   let p13:=fun hu=>k494 hu p10 p11 p12 p8
   let p14:=fun hu=>k289 hu p9
   let p15:=nn (fun hu=>k698 p9 hu p10 p14 p8 p12 a4 a1 p2)
   let p16:=fun hu=>k245 hu p15
   let p17:=nn (fun hu=>k88 p16 p11 hu)
   let p18:=fun hu=>k356 hu p17
   let p19:=nn (fun hu=>k43 p13 hu p18)
   let p20:=fun hu=>k328 hu p19
   let p21:=fun hu=>k492 hu p13 a4 p8 p9
   let p22:=nn (fun hu=>k13 hu p20 p21)
   let p23:=nn (fun hu=>k456 p17 hu p13 p10)
   let p24:=fun hu=>k142 hu p23
   let p25:=fun hu=>k418 hu p8 p14 p24
   let p26:=nn (fun hu=>k49 p8 a3 hu)
   let p27:=fun hu=>k123 p26 hu
   let p28:=nn (fun hu=>k52 hu p12 p27)
   let p29:=fun hu=>k348 hu p28
   let p30:=fun hu=>k702 hu p25 p13 p10 p29 p27 a4 a3 a2
   let p31:=fun hu=>k199 hu p17
   let p32:=nn (fun hu=>k493 p22 hu p11 p30 p31)
   k689 p32 p30 a1 p2
  have k706:c 27 ≠ 2 → c 41 ≠ 1 → c 30 ≠ 1 → c 5 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k705 hu a0 a1 a2 a3 a4
   let p1:=nn (fun hu=>k28 a4 p0 hu)
   let p2:=fun hu=>k148 p1 hu
   let p3:=nn (fun hu=>k647 hu p2)
   let p4:=fun hu=>k127 hu p3
   let p5:=fun hu=>k607 hu a4
   let p6:=fun hu=>k680 hu p5 a0
   let p7:=nn (fun hu=>k4 p4 hu p6)
   let p8:=fun hu=>k341 hu p1
   let p9:=nn (fun hu=>k664 a4 p8 hu)
   let p10:=fun hu=>k310 hu p9
   let p11:=fun hu=>k398 hu p1 p10
   let p12:=nn (fun hu=>k81 p5 hu p11)
   k104 p7 p12
  have k707:c 38 = 1 → c 17 ≠ 2 → c 43 = 2 → c 29 = 1 → c 41 ≠ 2 → c 47 ≠ 2 → c 12 ≠ 0 → c 45 ≠ 2 → c 38 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k234 hu a0
   let p1:=nn (fun hu=>k30 hu p0 a1)
   let p2:=fun hu=>k285 hu a0
   let p3:=fun hu=>k69 hu a0
   let p4:=nn (fun hu=>k421 hu p2 p3 a6 a9)
   let p5:=fun hu=>k667 p4 hu
   let p6:=nn (fun hu=>k472 p1 a8 hu p5)
   let p7:=nn (fun hu=>k543 p6 hu a9 p5)
   let p8:=nn (fun hu=>k450 p7 a9 hu a6)
   let p9:=fun hu=>k343 hu p8
   let p10:=fun hu=>k203 p1 hu
   let p11:=nn (fun hu=>k88 p10 p5 hu)
   let p12:=fun hu=>k308 hu p11
   let p13:=nn (fun hu=>k32 hu p9 p12)
   let p14:=fun hu=>k324 hu p13
   let p15:=fun hu=>k172 hu a3
   let p16:=nn (fun hu=>k399 p8 a6 hu)
   let p17:=fun hu=>k126 p16 hu
   k533 p14 p15 p17
  have k708:c 43 ≠ 0 → c 29 = 1 → c 12 ≠ 0 → c 11 ≠ 2 → c 45 ≠ 2 → c 38 ≠ 2 → c 37 ≠ 2 → c 27 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k225 a1 hu
   let p1:=nn (fun hu=>k664 a8 a3 hu)
   let p2:=fun hu=>k87 p1 hu
   let p3:=fun hu=>k430 hu a8 p0 p2
   let p4:=fun hu=>k607 hu a8
   let p5:=nn (fun hu=>k81 p4 hu a4)
   let p6:=fun hu=>k240 hu p5
   let p7:=fun hu=>k663 hu
   let p8:=nn (fun hu=>k76 a0 p7 hu)
   let p9:=fun hu=>k216 hu p8
   let p10:=nn (fun hu=>k643 hu p9)
   let p11:=fun hu=>k249 p10 hu
   let p12:=fun hu=>k305 hu p8
   let p13:=fun hu=>k681 a8 p0 hu
   let p14:=fun hu=>k346 a1 hu
   let p15:=fun hu=>k546 hu a5 p13 p14 p0 p2 p8 a8
   let p16:=fun hu=>k707 hu p15 p8 a1 p3 p2 a2 a4 a5 a6
   let p17:=nn (fun hu=>k68 hu p16 a5)
   let p18:=fun hu=>k233 hu p17
   let p19:=fun hu=>k460 hu p6 p18 a4 a7 p13
   let p20:=nn (fun hu=>k434 p3 p6 p11 p12 a4 a2 a1 p19 hu p18 a6)
   let p21:=fun hu=>k218 p20 hu
   let p22:=fun hu=>k61 p20 hu
   let p23:=fun hu=>k447 hu p8 p0 p3 a2 p19 p18 a6
   let p24:=fun hu=>k456 hu p22 p19 p23
   k88 p21 p13 p24
  have k709:c 41 ≠ 1 → c 30 ≠ 1 → c 5 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k607 hu a3
   let p1:=nn (fun hu=>k706 hu a0 a1 a2 a3)
   let p2:=fun hu=>k338 p1 hu
   let p3:=nn (fun hu=>k81 p0 hu p2)
   let p4:=fun hu=>k240 hu p3
   let p5:=fun hu=>k665 hu p1
   let p6:=nn (fun hu=>k664 a3 p5 hu)
   let p7:=fun hu=>k192 p6 hu
   let p8:=nn (fun hu=>k648 hu p7)
   let p9:=fun hu=>k266 hu p8
   let p10:=fun hu=>k704 hu a3
   let p11:=fun hu=>k87 p6 hu
   let p12:=fun hu=>k430 hu a3 p10 p11
   let p13:=nn (fun hu=>k73 hu a0 p12)
   let p14:=fun hu=>k100 hu p13
   let p15:=nn (fun hu=>k65 p14 p10 hu)
   let p16:=fun hu=>k226 hu p15
   let p17:=nn (fun hu=>k45 p9 hu p16)
   let p18:=fun hu=>k207 hu p6
   let p19:=fun hu=>k118 hu p1
   let p20:=nn (fun hu=>k641 hu p19)
   let p21:=fun hu=>k109 p20 hu
   let p22:=fun hu=>k292 p1 hu
   let p23:=fun hu=>k196 p1 hu
   let p24:=fun hu=>k42 hu p1
   let p25:=nn (fun hu=>k708 hu p17 p21 p5 p2 p22 p23 p24 a3)
   let p26:=fun hu=>k78 p25 hu
   let p27:=fun hu=>k683 hu
   let p28:=fun hu=>k310 hu p6
   let p29:=nn (fun hu=>k478 hu a1 p4 p17 p18 p26 p24 p27 p23 p21 p28)
   let p30:=nn (fun hu=>k472 p29 p22 hu p27)
   let p31:=nn (fun hu=>k543 p30 hu p23 p27)
   let p32:=nn (fun hu=>k450 p31 p23 hu p21)
   let p33:=fun hu=>k343 hu p32
   let p34:=fun hu=>k203 p29 hu
   let p35:=nn (fun hu=>k88 p34 p27 hu)
   let p36:=fun hu=>k308 hu p35
   let p37:=nn (fun hu=>k32 hu p33 p36)
   let p38:=fun hu=>k324 hu p37
   let p39:=fun hu=>k172 hu p17
   let p40:=nn (fun hu=>k399 p32 p21 hu)
   let p41:=fun hu=>k126 p40 hu
   k533 p38 p39 p41
  have k710:c 29 = 1 → c 12 ≠ 0 → c 38 ≠ 2 → c 37 ≠ 2 → c 27 ≠ 0 → c 16 ≠ 1 → c 30 ≠ 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k607 hu a7
   let p1:=nn (fun hu=>k28 a7 a5 hu)
   let p2:=fun hu=>k341 hu p1
   let p3:=nn (fun hu=>k664 a7 p2 hu)
   let p4:=fun hu=>k310 hu p3
   let p5:=fun hu=>k398 hu p1 p4
   let p6:=nn (fun hu=>k81 p0 hu p5)
   let p7:=fun hu=>k240 hu p6
   let p8:=nn (fun hu=>k708 hu a0 a1 p2 p5 a2 a3 a4 a7)
   let p9:=fun hu=>k78 p8 hu
   let p10:=fun hu=>k225 a0 hu
   let p11:=fun hu=>k681 a7 p10 hu
   let p12:=nn (fun hu=>k478 hu a6 p7 a0 a5 p9 a4 p11 a3 a1 p4)
   let p13:=nn (fun hu=>k472 p12 a2 hu p11)
   let p14:=nn (fun hu=>k543 p13 hu a3 p11)
   let p15:=nn (fun hu=>k450 p14 a3 hu a1)
   let p16:=fun hu=>k343 hu p15
   let p17:=fun hu=>k203 p12 hu
   let p18:=nn (fun hu=>k88 p17 p11 hu)
   let p19:=fun hu=>k308 hu p18
   let p20:=nn (fun hu=>k32 hu p16 p19)
   let p21:=fun hu=>k324 hu p20
   let p22:=fun hu=>k172 hu a0
   let p23:=nn (fun hu=>k399 p15 a1 hu)
   let p24:=fun hu=>k126 p23 hu
   k533 p21 p22 p24
  have k711:c 30 ≠ 1 → c 5 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k709 hu a0 a1 a2)
   let p1:=fun hu=>k222 hu p0
   let p2:=nn (fun hu=>k28 a2 p1 hu)
   let p3:=fun hu=>k148 p2 hu
   let p4:=nn (fun hu=>k647 hu p3)
   let p5:=fun hu=>k127 hu p4
   let p6:=fun hu=>k607 hu a2
   let p7:=fun hu=>k341 hu p2
   let p8:=nn (fun hu=>k664 a2 p7 hu)
   let p9:=fun hu=>k310 hu p8
   let p10:=fun hu=>k398 hu p2 p9
   let p11:=nn (fun hu=>k81 p6 hu p10)
   let p12:=fun hu=>k104 hu p11
   let p13:=nn (fun hu=>k4 p5 p12 hu)
   let p14:=nn (fun hu=>k680 p13 p6 hu)
   let p15:=fun hu=>k74 p0 hu
   let p16:=fun hu=>k240 hu p11
   let p17:=fun hu=>k192 p8 hu
   let p18:=nn (fun hu=>k648 hu p17)
   let p19:=fun hu=>k266 hu p18
   let p20:=fun hu=>k136 p13 hu
   let p21:=nn (fun hu=>k641 hu p20)
   let p22:=fun hu=>k109 p21 hu
   let p23:=fun hu=>k292 p14 hu
   let p24:=fun hu=>k196 p14 hu
   let p25:=fun hu=>k42 hu p14
   let p26:=fun hu=>k710 hu p22 p23 p24 p25 p1 a0 a2
   let p27:=nn (fun hu=>k45 p19 p26 hu)
   let p28:=fun hu=>k347 p27 hu
   let p29:=fun hu=>k704 hu a2
   let p30:=fun hu=>k666 hu p28 p19 p29
   let p31:=nn (fun hu=>k49 p30 a0 hu)
   let p32:=fun hu=>k262 hu p31
   let p33:=nn (fun hu=>k382 p15 p16 a1 p32 p30 p29 hu)
   let p34:=fun hu=>k449 p30 p15 p32 p29 hu
   let p35:=nn (fun hu=>k416 p14 p33 p16 p1 p34 p29 hu p9)
   let p36:=fun hu=>k683 hu
   let p37:=nn (fun hu=>k472 p35 p23 hu p36)
   let p38:=fun hu=>k197 p37 hu
   let p39:=nn (fun hu=>k88 p38 p36 hu)
   let p40:=fun hu=>k44 hu p33
   let p41:=nn (fun hu=>k456 p39 hu p40 p32)
   let p42:=fun hu=>k228 hu p41
   let p43:=nn (fun hu=>k52 hu p42 p28)
   let p44:=fun hu=>k348 hu p43
   let p45:=nn (fun hu=>k543 p37 hu p24 p36)
   let p46:=nn (fun hu=>k450 p45 p24 hu p22)
   let p47:=fun hu=>k343 hu p46
   let p48:=fun hu=>k308 hu p39
   let p49:=nn (fun hu=>k32 hu p47 p48)
   let p50:=fun hu=>k324 hu p49
   let p51:=fun hu=>k173 hu p27
   let p52:=fun hu=>k569 hu p51
   let p53:=nn (fun hu=>k21 p50 hu p52)
   let p54:=fun hu=>k276 hu p53
   let p55:=fun hu=>k134 hu p39
   k2 p44 p54 p55
  have k712:c 48 = 2 → c 0 ≠ 0 → c 13 ≠ 2 → c 16 = 2 → c 41 ≠ 2 → c 2 ≠ 1 → c 16 ≠ 1 → c 23 ≠ 1 → c 27 = 2 → c 30 ≠ 2 → c 30 ≠ 0 → c 5 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k196 a8 hu
   let p1:=fun hu=>k134 hu a0
   let p2:=nn (fun hu=>k2 a1 hu p1)
   let p3:=fun hu=>k276 p2 hu
   let p4:=nn (fun hu=>k21 hu p3 a2)
   let p5:=fun hu=>k324 p4 hu
   let p6:=fun hu=>k308 hu a0
   let p7:=nn (fun hu=>k32 p5 hu p6)
   let p8:=fun hu=>k343 p7 hu
   let p9:=fun hu=>k403 a3 hu p0 a5
   let p10:=fun hu=>k450 hu p0 p8 p9
   let p11:=fun hu=>k90 hu a0
   let p12:=fun hu=>k543 hu p10 p0 p11
   let p13:=fun hu=>k199 hu a0
   let p14:=nn (fun hu=>k56 p12 hu p13)
   let p15:=fun hu=>k285 p14 hu
   let p16:=fun hu=>k292 a8 hu
   let p17:=nn (fun hu=>k68 hu p15 p16)
   let p18:=fun hu=>k315 hu p17
   let p19:=fun hu=>k338 a8 hu
   let p20:=fun hu=>k42 hu a8
   let p21:=fun hu=>k470 hu p16 p19 a4 a11 a12 a9 a10 a7 p12 p20 p11 p0 p9
   let p22:=nn (fun hu=>k10 a11 p21 hu)
   let p23:=fun hu=>k314 p22 hu
   k37 p18 a7 p23
  have k713:c 48 = 0 → c 41 ≠ 2 → c 2 ≠ 1 → c 16 ≠ 1 → c 23 ≠ 1 → c 12 ≠ 0 → c 45 ≠ 2 → c 38 ≠ 2 → c 37 ≠ 2 → c 27 ≠ 0 → c 30 ≠ 2 → c 30 ≠ 0 → c 5 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=fun hu=>k354 hu a0
   let p1:=fun hu=>k197 hu a0
   let p2:=fun hu=>k89 a0 hu
   let p3:=fun hu=>k470 hu a7 a6 a1 a12 a13 a10 a11 a4 p1 a9 p2 a8 a5
   let p4:=nn (fun hu=>k10 a12 p3 hu)
   let p5:=fun hu=>k305 p4 hu
   let p6:=fun hu=>k203 hu a0
   let p7:=fun hu=>k419 hu a4 a3 p5 a5 a13 p6 a8 a2
   let p8:=nn (fun hu=>k43 p0 p7 hu)
   let p9:=fun hu=>k282 hu p8
   k382 a1 a4 a12 p9 a11 a13 p7
  have k714:c 17 ≠ 0 → c 43 ≠ 2 → c 28 ≠ 2 → c 2 ≠ 1 → c 16 ≠ 1 → c 23 ≠ 1 → c 12 ≠ 0 → c 45 ≠ 2 → c 37 ≠ 2 → c 27 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k419 hu a5 a4 a1 a6 a10 a0 a8 a3
   let p1:=nn (fun hu=>k43 hu p0 a2)
   let p2:=fun hu=>k682 a10 hu
   k460 p1 a5 a0 a7 a9 p2
  have k715:c 13 ≠ 2 → c 29 ≠ 0 → c 16 = 2 → c 41 ≠ 2 → c 2 ≠ 1 → c 16 ≠ 1 → c 23 ≠ 1 → c 27 = 2 → c 31 ≠ 1 → c 30 ≠ 2 → c 30 ≠ 0 → c 5 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k196 a7 hu
   let p1:=fun hu=>k403 a2 hu p0 a4
   let p2:=fun hu=>k338 a7 hu
   let p3:=fun hu=>k292 a7 hu
   let p4:=fun hu=>k42 hu a7
   let p5:=fun hu=>k713 hu a3 a4 a5 a6 p1 p2 p3 p0 p4 a9 a10 a11 a12
   let p6:=fun hu=>k667 a7 hu
   let p7:=nn (fun hu=>k88 p5 p6 hu)
   let p8:=nn (fun hu=>k712 p7 hu a0 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12)
   let p9:=fun hu=>k348 p8 hu
   let p10:=fun hu=>k3 p8 hu
   let p11:=fun hu=>k535 hu a0 p10 a1
   k52 p9 a8 p11
  have k716:c 27 = 2 → c 5 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k665 hu a0
   let p1:=nn (fun hu=>k664 a2 p0 hu)
   let p2:=fun hu=>k192 p1 hu
   let p3:=nn (fun hu=>k648 hu p2)
   let p4:=fun hu=>k266 hu p3
   let p5:=fun hu=>k207 hu p1
   let p6:=nn (fun hu=>k28 a2 p5 hu)
   let p7:=fun hu=>k704 hu a2
   let p8:=fun hu=>k87 p1 hu
   let p9:=fun hu=>k430 hu a2 p7 p8
   let p10:=fun hu=>k310 hu p1
   let p11:=fun hu=>k607 hu a2
   let p12:=fun hu=>k338 a0 hu
   let p13:=nn (fun hu=>k81 p11 hu p12)
   let p14:=fun hu=>k240 hu p13
   let p15:=nn (fun hu=>k711 hu a1 a2)
   let p16:=fun hu=>k122 p15 hu
   let p17:=fun hu=>k51 p15 hu
   let p18:=fun hu=>k50 hu p15
   let p19:=nn (fun hu=>k715 hu p4 p6 p9 p10 p5 p14 a0 p16 p17 p18 a1 p7)
   let p20:=fun hu=>k126 hu p19
   let p21:=nn (fun hu=>k642 p20 hu)
   let p22:=fun hu=>k22 hu p19
   let p23:=nn (fun hu=>k613 p21 hu p22)
   let p24:=fun hu=>k118 hu a0
   let p25:=nn (fun hu=>k641 hu p24)
   let p26:=fun hu=>k109 p25 hu
   let p27:=fun hu=>k292 a0 hu
   let p28:=fun hu=>k196 a0 hu
   let p29:=fun hu=>k42 hu a0
   let p30:=nn (fun hu=>k708 hu p23 p26 p0 p12 p27 p28 p29 a2)
   let p31:=fun hu=>k399 hu p26 p20
   let p32:=fun hu=>k450 hu p28 p31 p26
   let p33:=fun hu=>k667 a0 hu
   let p34:=fun hu=>k543 hu p32 p28 p33
   let p35:=fun hu=>k472 hu p27 p34 p33
   let p36:=fun hu=>k713 hu p9 p10 p5 p14 p26 p12 p27 p28 p29 p17 p18 a1 p7
   let p37:=nn (fun hu=>k88 p36 p33 hu)
   let p38:=fun hu=>k356 hu p37
   let p39:=nn (fun hu=>k714 p35 hu p38 p10 p5 p14 p26 p12 p28 p29 p7)
   k78 p30 p39
  have k717:c 41 = 2 → c 32 ≠ 2 → c 27 ≠ 2 → c 3 ≠ 1 → c 31 ≠ 1 → c 30 ≠ 0 → c 5 ≠ 0 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k289 hu a0
   let p1:=fun hu=>k418 hu a5 p0 a3
   let p2:=nn (fun hu=>k420 hu a6 p1 a0)
   let p3:=fun hu=>k313 p2 hu
   let p4:=fun hu=>k689 hu p3 a2 a7
   let p5:=fun hu=>k487 hu a6 a5 a0
   let p6:=nn (fun hu=>k7 hu a3 p5)
   let p7:=fun hu=>k280 p6 hu
   let p8:=fun hu=>k492 hu p7 a6 a5 a0
   k690 a1 p4 p8 p3 p7
  have k718:c 12 = 0 → c 41 ≠ 2 → c 1 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=nn (fun hu=>k645 hu p0)
   let p2:=fun hu=>k217 p1 hu
   let p3:=nn (fun hu=>k646 hu p2)
   let p4:=fun hu=>k119 p3 hu
   let p5:=nn (fun hu=>k648 hu p4)
   let p6:=fun hu=>k266 hu p5
   let p7:=fun hu=>k704 hu a3
   let p8:=fun hu=>k679 hu a1 p6 p7
   let p9:=nn (fun hu=>k28 a3 p8 hu)
   let p10:=fun hu=>k148 p9 hu
   let p11:=nn (fun hu=>k647 hu p10)
   let p12:=fun hu=>k127 hu p11
   let p13:=fun hu=>k607 hu a3
   let p14:=fun hu=>k166 hu p3
   let p15:=fun hu=>k398 hu p9 p14
   let p16:=nn (fun hu=>k81 p13 hu p15)
   let p17:=fun hu=>k104 hu p16
   k4 p12 p17 a2
  have k719:c 16 = 2 → c 1 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k148 a0 hu
   let p1:=nn (fun hu=>k647 hu p0)
   let p2:=fun hu=>k127 hu p1
   let p3:=nn (fun hu=>k4 p2 hu a1)
   let p4:=fun hu=>k607 hu a2
   let p5:=fun hu=>k341 hu a0
   let p6:=nn (fun hu=>k664 a2 p5 hu)
   let p7:=fun hu=>k310 hu p6
   let p8:=fun hu=>k398 hu a0 p7
   let p9:=nn (fun hu=>k81 p4 hu p8)
   k104 p3 p9
  have k720:c 41 ≠ 2 → c 5 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k711 hu a1 a2)
   let p1:=fun hu=>k607 hu a2
   let p2:=fun hu=>k716 hu a1 a2
   let p3:=fun hu=>k680 hu p1 p2
   let p4:=fun hu=>k719 hu p3 a2
   let p5:=nn (fun hu=>k28 a2 hu p4)
   let p6:=fun hu=>k222 p5 hu
   let p7:=fun hu=>k50 hu p0
   let p8:=fun hu=>k704 hu a2
   let p9:=fun hu=>k377 hu a0 p7 p8
   let p10:=fun hu=>k573 hu p6 p9
   let p11:=nn (fun hu=>k631 p0 p10 p6 hu)
   let p12:=fun hu=>k207 p5 hu
   let p13:=nn (fun hu=>k671 p11 p12 hu)
   let p14:=fun hu=>k171 hu p13
   let p15:=fun hu=>k408 p14 hu
   let p16:=fun hu=>k46 p13 hu
   let p17:=fun hu=>k613 hu p16 p15
   let p18:=nn (fun hu=>k642 hu p17)
   let p19:=fun hu=>k126 p18 hu
   let p20:=nn (fun hu=>k21 p15 hu p19)
   let p21:=fun hu=>k718 hu a0 p3 a2
   let p22:=fun hu=>k624 hu p19
   let p23:=fun hu=>k122 p0 hu
   let p24:=fun hu=>k683 hu
   let p25:=fun hu=>k244 p11 hu
   let p26:=nn (fun hu=>k86 hu p12 p25)
   let p27:=nn (fun hu=>k649 p8 hu p21 p22 p23 p24 p26)
   let p28:=fun hu=>k202 p18 hu
   let p29:=nn (fun hu=>k687 p27 hu p28 p2)
   k325 p20 p29
  have k721:c 5 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k711 hu a0 a1)
   let p1:=nn (fun hu=>k720 hu a0 a1)
   let p2:=fun hu=>k74 hu p1
   let p3:=fun hu=>k102 hu p1
   let p4:=nn (fun hu=>k631 p0 hu p2 p3)
   let p5:=fun hu=>k50 hu p0
   let p6:=fun hu=>k487 hu a0 p5 p1
   let p7:=fun hu=>k683 hu
   let p8:=fun hu=>k122 p0 hu
   let p9:=fun hu=>k494 hu p6 p7 p8 p5
   let p10:=fun hu=>k716 hu a0 a1
   let p11:=fun hu=>k607 hu a1
   let p12:=nn (fun hu=>k695 p4 hu p9 p5 a0 p10 p2 p11)
   let p13:=fun hu=>k245 hu p12
   let p14:=fun hu=>k261 hu p0
   let p15:=nn (fun hu=>k717 p1 hu p10 p14 p8 p5 a0 p11)
   let p16:=fun hu=>k199 p15 hu
   k88 p13 p7 p16
  have k722:c 16 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k721 hu a0)
   let p1:=fun hu=>k303 p0 hu
   let p2:=fun hu=>k663 hu
   let p3:=nn (fun hu=>k76 p1 p2 hu)
   let p4:=fun hu=>k302 hu p3
   let p5:=nn (fun hu=>k664 a0 p4 hu)
   let p6:=fun hu=>k192 p5 hu
   let p7:=nn (fun hu=>k648 hu p6)
   let p8:=fun hu=>k266 hu p7
   let p9:=fun hu=>k232 p3 hu
   let p10:=fun hu=>k497 hu a0 p3
   let p11:=fun hu=>k452 hu p9 p10
   let p12:=fun hu=>k607 hu a0
   let p13:=nn (fun hu=>k81 p12 hu p9)
   let p14:=fun hu=>k337 hu p13
   let p15:=nn (fun hu=>k41 p10 p14 hu)
   let p16:=fun hu=>k196 p15 hu
   let p17:=fun hu=>k387 hu p11 p9 p16
   let p18:=fun hu=>k292 p15 hu
   let p19:=fun hu=>k708 p1 hu p17 p4 p9 p18 p16 p10 a0
   let p20:=nn (fun hu=>k45 p8 p19 hu)
   let p21:=fun hu=>k704 hu a0
   let p22:=fun hu=>k293 p0 hu
   let p23:=fun hu=>k87 p5 hu
   let p24:=nn (fun hu=>k521 p21 p22 hu p3 a0 p23)
   let p25:=fun hu=>k321 p24 hu
   let p26:=nn (fun hu=>k65 p25 p21 hu)
   k226 p20 p26
  have k723:c 11 = 0 → False :=fun a0=>
   let p0:=fun hu=>k339 a0 hu
   k722 p0
  have k724:c 41 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k384 hu a0
   k722 p0
  have k725:c 41 = 1 → False :=fun a0=>
   let p0:=fun hu=>k74 a0 hu
   let p1:=fun hu=>k384 hu p0
   k722 p1
  have k726:c 35 = 2 → False :=fun a0=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=fun hu=>k384 hu p0
   k722 p1
  have k727:c 9 = 2 → False :=fun a0=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=fun hu=>k384 hu p0
   k722 p1
  have k728:c 1 = 2 → False :=fun a0=>
   let p0:=fun hu=>k5 hu a0
   let p1:=fun hu=>k253 a0 hu
   let p2:=fun hu=>k428 hu p0 p1
   k722 p2
  have k729:c 27 = 2 → False :=fun a0=>
   let p0:=fun hu=>k338 a0 hu
   let p1:=fun hu=>k42 hu a0
   let p2:=fun hu=>k452 hu p0 p1
   let p3:=fun hu=>k728 hu
   let p4:=nn (fun hu=>k4 p2 hu p3)
   let p5:=fun hu=>k723 hu
   let p6:=fun hu=>k665 hu a0
   let p7:=nn (fun hu=>k19 p5 hu p6)
   k252 p4 p7
  have k730:c 45 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k607 a0 hu)
   let p1:=fun hu=>k103 hu a0
   let p2:=fun hu=>k230 hu a0
   let p3:=fun hu=>k663 hu
   let p4:=nn (fun hu=>k76 p2 p3 hu)
   let p5:=fun hu=>k302 hu p4
   k428 p0 p1 p5
  have k731:c 30 = 0 → c 31 ≠ 1 → c 5 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k321 a0 hu
   let p1:=fun hu=>k726 hu
   let p2:=nn (fun hu=>k65 p0 hu p1)
   let p3:=fun hu=>k225 hu p2
   let p4:=fun hu=>k121 a0 hu
   let p5:=nn (fun hu=>k52 p4 a1 hu)
   let p6:=fun hu=>k347 hu p5
   let p7:=nn (fun hu=>k45 hu p3 p6)
   let p8:=fun hu=>k171 hu p7
   let p9:=fun hu=>k408 p8 hu
   let p10:=fun hu=>k613 hu p3 p9
   let p11:=nn (fun hu=>k642 hu p10)
   let p12:=fun hu=>k126 p11 hu
   let p13:=nn (fun hu=>k21 p9 hu p12)
   let p14:=fun hu=>k624 hu p12
   let p15:=fun hu=>k683 hu
   let p16:=fun hu=>k202 p11 hu
   let p17:=fun hu=>k608 hu p16
   let p18:=nn (fun hu=>k650 p7 a1 p14 hu p15 p17)
   let p19:=fun hu=>k729 hu
   let p20:=nn (fun hu=>k687 p18 hu p16 p19)
   k325 p13 p20
  have k732:c 32 = 2 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=fun hu=>k683 hu
   let p2:=fun hu=>k199 a0 hu
   let p3:=nn (fun hu=>k88 hu p1 p2)
   let p4:=fun hu=>k245 p3 hu
   let p5:=fun hu=>k59 hu a0
   let p6:=fun hu=>k729 hu
   k635 a1 p0 p4 p5 p6
  have k733:c 31 ≠ 1 → c 5 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k730 hu
   let p1:=fun hu=>k303 a1 hu
   let p2:=fun hu=>k663 hu
   let p3:=nn (fun hu=>k76 p1 p2 hu)
   let p4:=fun hu=>k232 p3 hu
   let p5:=nn (fun hu=>k81 p0 hu p4)
   let p6:=fun hu=>k240 hu p5
   let p7:=fun hu=>k312 a1 hu
   let p8:=nn (fun hu=>k37 p7 p6 hu)
   let p9:=fun hu=>k153 hu p8
   let p10:=fun hu=>k731 hu a0 a1
   let p11:=nn (fun hu=>k722 hu)
   let p12:=fun hu=>k302 hu p3
   let p13:=nn (fun hu=>k428 p11 hu p12)
   let p14:=nn (fun hu=>k452 p13 p4 hu)
   let p15:=fun hu=>k290 p14 hu
   let p16:=fun hu=>k732 hu p15
   let p17:=fun hu=>k683 hu
   let p18:=fun hu=>k729 hu
   k512 p6 p9 a0 p10 p11 p16 p17 p18
  have k734:c 5 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k722 hu)
   let p1:=fun hu=>k303 a0 hu
   let p2:=fun hu=>k663 hu
   let p3:=nn (fun hu=>k76 p1 p2 hu)
   let p4:=fun hu=>k302 hu p3
   let p5:=nn (fun hu=>k428 p0 hu p4)
   let p6:=fun hu=>k232 p3 hu
   let p7:=nn (fun hu=>k452 p5 p6 hu)
   let p8:=fun hu=>k290 p7 hu
   let p9:=fun hu=>k732 hu p8
   let p10:=fun hu=>k312 a0 hu
   let p11:=fun hu=>k730 hu
   let p12:=nn (fun hu=>k81 p11 hu p6)
   let p13:=fun hu=>k240 hu p12
   let p14:=nn (fun hu=>k37 p10 p13 hu)
   let p15:=fun hu=>k153 hu p14
   let p16:=fun hu=>k683 hu
   let p17:=nn (fun hu=>k733 hu a0)
   let p18:=fun hu=>k349 hu p17
   let p19:=fun hu=>k729 hu
   let p20:=fun hu=>k346 hu p17
   let p21:=fun hu=>k693 hu p18 p19 p20
   let p22:=nn (fun hu=>k2 p21 p18 hu)
   let p23:=fun hu=>k134 p22 hu
   let p24:=nn (fun hu=>k88 hu p16 p23)
   let p25:=fun hu=>k354 hu p24
   k690 p9 p8 p15 p13 p25
  have k735:c 31 = 1 → False :=fun a0=>
   let p0:=fun hu=>k734 hu
   let p1:=fun hu=>k729 hu
   let p2:=fun hu=>k730 hu
   let p3:=fun hu=>k728 hu
   let p4:=fun hu=>k122 hu a0
   let p5:=fun hu=>k346 hu a0
   let p6:=fun hu=>k725 hu
   k703 p0 p1 p2 p3 p4 p5 p6
  have k736:c 30 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k724 hu)
   let p1:=fun hu=>k727 hu
   let p2:=fun hu=>k735 hu
   let p3:=fun hu=>k734 hu
   let p4:=fun hu=>k729 hu
   let p5:=fun hu=>k730 hu
   let p6:=nn (fun hu=>k698 p0 hu a1 p1 a0 p2 p3 p4 p5)
   let p7:=fun hu=>k245 hu p6
   let p8:=fun hu=>k683 hu
   let p9:=nn (fun hu=>k88 p7 p8 hu)
   let p10:=fun hu=>k199 hu p9
   let p11:=nn (fun hu=>k717 p0 p10 p4 hu p2 a0 p3 p5)
   let p12:=fun hu=>k494 hu a1 p8 p2 a0
   let p13:=nn (fun hu=>k456 p9 hu p12 a1)
   k142 p11 p13
  have k737:c 30 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k736 a0 hu)
   let p1:=fun hu=>k734 hu
   let p2:=nn (fun hu=>k724 hu)
   k487 p0 p1 a0 p2
  have k738:c 30 = 1 → False :=fun a0=>
   let p0:=fun hu=>k50 hu a0
   k737 p0
  have k739:c 31 = 0 → False :=fun a0=>
   let p0:=fun hu=>k121 hu a0
   k737 p0
  have k740:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k144 a0 hu
   k737 p0
  have k741:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k321 hu a0
   k737 p0
  have k742:c 29 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k740 hu
   let p1:=fun hu=>k739 hu
   let p2:=fun hu=>k734 hu
   let p3:=fun hu=>k729 hu
   let p4:=fun hu=>k728 hu
   let p5:=fun hu=>k738 hu
   let p6:=fun hu=>k730 hu
   k692 p0 p1 p2 p3 p4 p5 a0 p6
  have k743:c 35 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k741 hu
   let p1:=fun hu=>k726 hu
   k65 p0 a0 p1
  have k744:False :=
   let p0:=nn (fun hu=>k742 hu)
   let p1:=nn (fun hu=>k743 hu)
   k225 p0 p1
  exact k744
