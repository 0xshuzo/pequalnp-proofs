import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27806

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

end PEqualNP.Outside.L_lib_27806

open PEqualNP.Outside.L_lib_27806 in
theorem PEqualNP.Outside.L_lib_27806 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 12), (0, 17), (0, 22), (0, 34), (1, 10), (1, 26), (1, 28), (2, 17), (2, 33), (2, 39), (2, 43), (3, 5), (3, 7), (3, 13), (3, 31), (4, 13), (4, 21), (5, 14), (5, 19), (5, 30), (6, 16), (6, 26), (6, 28), (6, 33), (7, 8), (7, 30), (7, 41), (8, 9), (8, 31), (8, 35), (9, 10), (9, 25), (10, 12), (10, 13), (10, 21), (10, 22), (10, 23), (10, 31), (10, 36), (10, 38), (10, 51), (10, 52), (10, 54), (11, 29), (11, 47), (11, 49), (11, 53), (12, 24), (13, 14), (14, 38), (14, 40), (15, 16), (15, 27), (15, 28), (15, 48), (16, 49), (16, 53), (17, 18), (17, 37), (18, 22), (18, 43), (18, 52), (19, 40), (19, 42), (19, 48), (20, 32), (20, 35), (20, 48), (21, 29), (21, 47), (23, 25), (23, 26), (24, 34), (24, 44), (24, 54), (25, 35), (25, 46), (26, 46), (27, 34), (27, 36), (27, 50), (27, 51), (28, 36), (29, 38), (29, 40), (30, 32), (30, 42), (32, 34), (32, 41), (32, 44), (33, 46), (33, 53), (34, 37), (35, 39), (35, 41), (37, 39), (37, 41), (39, 46), (40, 49), (42, 44), (42, 50), (43, 47), (43, 53), (44, 45), (45, 50), (45, 51), (45, 54), (47, 52), (48, 49), (48, 50)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 10) (col0 13) (col0 n)
  have h : ∀ e ∈ [(0, 12), (0, 17), (0, 22), (0, 34), (1, 10), (1, 26), (1, 28), (2, 17), (2, 33), (2, 39), (2, 43), (3, 5), (3, 7), (3, 13), (3, 31), (4, 13), (4, 21), (5, 14), (5, 19), (5, 30), (6, 16), (6, 26), (6, 28), (6, 33), (7, 8), (7, 30), (7, 41), (8, 9), (8, 31), (8, 35), (9, 10), (9, 25), (10, 12), (10, 13), (10, 21), (10, 22), (10, 23), (10, 31), (10, 36), (10, 38), (10, 51), (10, 52), (10, 54), (11, 29), (11, 47), (11, 49), (11, 53), (12, 24), (13, 14), (14, 38), (14, 40), (15, 16), (15, 27), (15, 28), (15, 48), (16, 49), (16, 53), (17, 18), (17, 37), (18, 22), (18, 43), (18, 52), (19, 40), (19, 42), (19, 48), (20, 32), (20, 35), (20, 48), (21, 29), (21, 47), (23, 25), (23, 26), (24, 34), (24, 44), (24, 54), (25, 35), (25, 46), (26, 46), (27, 34), (27, 36), (27, 50), (27, 51), (28, 36), (29, 38), (29, 40), (30, 32), (30, 42), (32, 34), (32, 41), (32, 44), (33, 46), (33, 53), (34, 37), (35, 39), (35, 41), (37, 39), (37, 41), (39, 46), (40, 49), (42, 44), (42, 50), (43, 47), (43, 53), (44, 45), (45, 50), (45, 51), (45, 54), (47, 52), (48, 49), (48, 50)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 10) (col0 13) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 10 = 0 := perm_left (col0 10) (col0 13)
  have cv0 : c 13 = 1 := perm_right (col0 10) (col0 13) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨e90, h⟩ := peel h
  have ⟨e91, h⟩ := peel h
  have ⟨e92, h⟩ := peel h
  have ⟨e93, h⟩ := peel h
  have ⟨e94, h⟩ := peel h
  have ⟨e95, h⟩ := peel h
  have ⟨e96, h⟩ := peel h
  have ⟨e97, h⟩ := peel h
  have ⟨e98, h⟩ := peel h
  have ⟨e99, h⟩ := peel h
  have ⟨e100, h⟩ := peel h
  have ⟨e101, h⟩ := peel h
  have ⟨e102, h⟩ := peel h
  have ⟨e103, h⟩ := peel h
  have ⟨e104, h⟩ := peel h
  have ⟨e105, h⟩ := peel h
  have ⟨e106, h⟩ := peel h
  have ⟨e107, h⟩ := peel h
  have ⟨e108, h⟩ := peel h
  have e109 := (peel h).1
  have k0 : c 10 ≠ 0 → False := fun h => h cu0
  have k1 : c 13 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k9 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k10 : c 6 = 0 → c 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k11 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k12 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k13 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k14 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k15 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k16 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k17 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k18 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k19 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k20 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k21 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k22 : c 16 = 1 → c 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k23 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k24 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k26 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k27 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k28 : c 19 = 0 → c 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k29 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k30 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k31 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k32 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k33 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k34 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k35 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k36 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k37 : c 27 = 1 → c 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k38 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k39 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k40 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k41 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k42 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k43 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k44 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k45 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k46 : c 32 = 0 → c 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k47 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 32 = 1 → c 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k49 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k50 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k51 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k54 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k55 : c 34 = 0 → c 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k56 : c 34 = 1 → c 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k58 : c 35 = 0 → c 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k59 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k60 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k61 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k62 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k63 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k64 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k65 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k66 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k67 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k68 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k69 : c 41 = 0 → c 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k70 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k71 : c 41 = 1 → c 41 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k73 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k74 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k75 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k76 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k77 : c 43 = 0 → c 43 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k78 : c 43 = 1 → c 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k79 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k80 : c 44 = 0 → c 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k81 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k82 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k83 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k84 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k85 : c 47 = 1 → c 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k86 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k87 : c 48 = 1 → c 48 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k88 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k89 : c 49 = 0 → c 49 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k90 : c 49 = 0 → c 49 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k91 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k92 : c 50 = 0 → c 50 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k93 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k94 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k95 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k96 : c 53 = 0 → c 53 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k97 : c 53 = 0 → c 53 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k98 : c 53 = 1 → c 53 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k99 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k100 : c 0 = 1 → c 12 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k101 : c 0 = 2 → c 12 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k102 : c 0 = 0 → c 17 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k103 : c 0 = 1 → c 17 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k104 : c 0 = 2 → c 17 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k105 : c 0 = 1 → c 22 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k106 : c 0 = 2 → c 22 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k107 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k108 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k109 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k110 : c 1 = 0 → c 10 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k111 : c 1 = 1 → c 26 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k112 : c 1 = 2 → c 26 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k113 : c 1 = 1 → c 28 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k114 : c 1 = 2 → c 28 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k115 : c 2 = 0 → c 17 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k116 : c 2 = 1 → c 17 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k117 : c 2 = 2 → c 17 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k118 : c 2 = 0 → c 33 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k119 : c 2 = 1 → c 33 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k120 : c 2 = 2 → c 33 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k121 : c 2 = 0 → c 39 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k122 : c 2 = 1 → c 39 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k123 : c 2 = 2 → c 39 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k124 : c 2 = 0 → c 43 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k125 : c 2 = 1 → c 43 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k126 : c 2 = 2 → c 43 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k127 : c 3 = 0 → c 5 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k128 : c 3 = 2 → c 5 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k129 : c 3 = 0 → c 7 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k130 : c 3 = 2 → c 7 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k131 : c 3 = 1 → c 13 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k132 : c 3 = 2 → c 31 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k133 : c 5 = 0 → c 14 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k134 : c 5 = 2 → c 14 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k135 : c 5 = 0 → c 19 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k136 : c 5 = 1 → c 19 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k137 : c 5 = 2 → c 19 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k138 : c 5 = 0 → c 30 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k139 : c 5 = 1 → c 30 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k140 : c 5 = 2 → c 30 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k141 : c 6 = 0 → c 16 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k142 : c 6 = 1 → c 16 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k143 : c 6 = 2 → c 16 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k144 : c 6 = 0 → c 26 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k145 : c 6 = 1 → c 26 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k146 : c 6 = 2 → c 26 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k147 : c 6 = 0 → c 28 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k148 : c 6 = 1 → c 28 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k149 : c 6 = 2 → c 28 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k150 : c 6 = 0 → c 33 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k151 : c 6 = 1 → c 33 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k152 : c 6 = 2 → c 33 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k153 : c 7 = 0 → c 8 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k154 : c 7 = 1 → c 8 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k155 : c 7 = 2 → c 8 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k156 : c 7 = 0 → c 30 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k157 : c 7 = 1 → c 30 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k158 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k159 : c 7 = 0 → c 41 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k160 : c 7 = 1 → c 41 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k161 : c 7 = 2 → c 41 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k162 : c 8 = 1 → c 9 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k163 : c 8 = 2 → c 9 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k164 : c 8 = 1 → c 31 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k165 : c 8 = 0 → c 35 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k166 : c 8 = 2 → c 35 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k167 : c 9 = 0 → c 10 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k168 : c 9 = 1 → c 25 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k169 : c 9 = 2 → c 25 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k170 : c 10 = 0 → c 12 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k171 : c 10 = 0 → c 21 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k172 : c 10 = 0 → c 22 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k173 : c 10 = 0 → c 23 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k174 : c 10 = 0 → c 31 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k175 : c 10 = 0 → c 36 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k176 : c 10 = 0 → c 38 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k177 : c 10 = 0 → c 51 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k178 : c 10 = 0 → c 52 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k179 : c 10 = 0 → c 54 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k180 : c 11 = 0 → c 29 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k181 : c 11 = 1 → c 29 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k182 : c 11 = 2 → c 29 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k183 : c 11 = 0 → c 47 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k184 : c 11 = 1 → c 47 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k185 : c 11 = 2 → c 47 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k186 : c 11 = 0 → c 49 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k187 : c 11 = 1 → c 49 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k188 : c 11 = 2 → c 49 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k189 : c 11 = 0 → c 53 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k190 : c 11 = 1 → c 53 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k191 : c 11 = 2 → c 53 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k192 : c 12 = 1 → c 24 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k193 : c 12 = 2 → c 24 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k194 : c 13 = 1 → c 14 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k195 : c 14 = 2 → c 38 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k196 : c 14 = 0 → c 40 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k197 : c 14 = 2 → c 40 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k198 : c 15 = 0 → c 16 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k199 : c 15 = 1 → c 16 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k200 : c 15 = 2 → c 16 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k201 : c 15 = 0 → c 27 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k202 : c 15 = 1 → c 27 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k203 : c 15 = 2 → c 27 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k204 : c 15 = 0 → c 28 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k205 : c 15 = 1 → c 28 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k206 : c 15 = 2 → c 28 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k207 : c 15 = 0 → c 48 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k208 : c 15 = 1 → c 48 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k209 : c 15 = 2 → c 48 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k210 : c 16 = 0 → c 49 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k211 : c 16 = 1 → c 49 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k212 : c 16 = 2 → c 49 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k213 : c 16 = 0 → c 53 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k214 : c 16 = 1 → c 53 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k215 : c 16 = 2 → c 53 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k216 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k217 : c 17 = 1 → c 18 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k218 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k219 : c 17 = 0 → c 37 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k220 : c 17 = 1 → c 37 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k221 : c 17 = 2 → c 37 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k222 : c 18 = 1 → c 22 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k223 : c 18 = 2 → c 22 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k224 : c 18 = 0 → c 43 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k225 : c 18 = 1 → c 43 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k226 : c 18 = 2 → c 43 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k227 : c 18 = 1 → c 52 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k228 : c 18 = 2 → c 52 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k229 : c 19 = 0 → c 40 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k230 : c 19 = 1 → c 40 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k231 : c 19 = 2 → c 40 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k232 : c 19 = 0 → c 42 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k233 : c 19 = 1 → c 42 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k234 : c 19 = 2 → c 42 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k235 : c 19 = 0 → c 48 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k236 : c 19 = 1 → c 48 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k237 : c 19 = 2 → c 48 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k238 : c 20 = 0 → c 32 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k239 : c 20 = 1 → c 32 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k240 : c 20 = 2 → c 32 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k241 : c 20 = 0 → c 35 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k242 : c 20 = 1 → c 35 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k243 : c 20 = 2 → c 35 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k244 : c 20 = 0 → c 48 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k245 : c 20 = 1 → c 48 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k246 : c 20 = 2 → c 48 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k247 : c 21 = 1 → c 29 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k248 : c 21 = 2 → c 29 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k249 : c 21 = 1 → c 47 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k250 : c 21 = 2 → c 47 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k251 : c 23 = 1 → c 25 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k252 : c 23 = 2 → c 25 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k253 : c 23 = 1 → c 26 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k254 : c 23 = 2 → c 26 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k255 : c 24 = 0 → c 34 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k256 : c 24 = 1 → c 34 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k257 : c 24 = 2 → c 34 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k258 : c 24 = 0 → c 44 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k259 : c 24 = 1 → c 44 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k260 : c 24 = 2 → c 44 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k261 : c 24 = 1 → c 54 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k262 : c 24 = 2 → c 54 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k263 : c 25 = 0 → c 35 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k264 : c 25 = 1 → c 35 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k265 : c 25 = 2 → c 35 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k266 : c 25 = 0 → c 46 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k267 : c 25 = 1 → c 46 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k268 : c 25 = 2 → c 46 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k269 : c 26 = 0 → c 46 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k270 : c 26 = 1 → c 46 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k271 : c 26 = 2 → c 46 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k272 : c 27 = 0 → c 34 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k273 : c 27 = 1 → c 34 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k274 : c 27 = 2 → c 34 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k275 : c 27 = 1 → c 36 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k276 : c 27 = 2 → c 36 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k277 : c 27 = 0 → c 50 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k278 : c 27 = 1 → c 50 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k279 : c 27 = 2 → c 50 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k280 : c 27 = 1 → c 51 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k281 : c 27 = 2 → c 51 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k282 : c 28 = 1 → c 36 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k283 : c 28 = 2 → c 36 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k284 : c 29 = 1 → c 38 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k285 : c 29 = 0 → c 40 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k286 : c 29 = 1 → c 40 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k287 : c 29 = 2 → c 40 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k288 : c 30 = 0 → c 32 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k289 : c 30 = 1 → c 32 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k290 : c 30 = 2 → c 32 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k291 : c 30 = 0 → c 42 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k292 : c 30 = 1 → c 42 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k293 : c 30 = 2 → c 42 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k294 : c 32 = 0 → c 34 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k295 : c 32 = 1 → c 34 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k296 : c 32 = 2 → c 34 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k297 : c 32 = 0 → c 41 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k298 : c 32 = 1 → c 41 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k299 : c 32 = 2 → c 41 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k300 : c 32 = 0 → c 44 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k301 : c 32 = 1 → c 44 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k302 : c 32 = 2 → c 44 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k303 : c 33 = 0 → c 46 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k304 : c 33 = 1 → c 46 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k305 : c 33 = 2 → c 46 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k306 : c 33 = 0 → c 53 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k307 : c 33 = 1 → c 53 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k308 : c 33 = 2 → c 53 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k309 : c 34 = 0 → c 37 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k310 : c 34 = 1 → c 37 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k311 : c 34 = 2 → c 37 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k312 : c 35 = 0 → c 39 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k313 : c 35 = 1 → c 39 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k314 : c 35 = 2 → c 39 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k315 : c 35 = 0 → c 41 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k316 : c 35 = 1 → c 41 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k317 : c 35 = 2 → c 41 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k318 : c 37 = 0 → c 39 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k319 : c 37 = 1 → c 39 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k320 : c 37 = 2 → c 39 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k321 : c 37 = 0 → c 41 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k322 : c 37 = 1 → c 41 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k323 : c 37 = 2 → c 41 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k324 : c 39 = 0 → c 46 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k325 : c 39 = 1 → c 46 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k326 : c 39 = 2 → c 46 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k327 : c 40 = 0 → c 49 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k328 : c 40 = 1 → c 49 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k329 : c 40 = 2 → c 49 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k330 : c 42 = 0 → c 44 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k331 : c 42 = 1 → c 44 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k332 : c 42 = 2 → c 44 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k333 : c 42 = 0 → c 50 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k334 : c 42 = 1 → c 50 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k335 : c 42 = 2 → c 50 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k336 : c 43 = 0 → c 47 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k337 : c 43 = 1 → c 47 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k338 : c 43 = 2 → c 47 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k339 : c 43 = 0 → c 53 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k340 : c 43 = 1 → c 53 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k341 : c 43 = 2 → c 53 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k342 : c 44 = 0 → c 45 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k343 : c 44 = 1 → c 45 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k344 : c 44 = 2 → c 45 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k345 : c 45 = 0 → c 50 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k346 : c 45 = 1 → c 50 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k347 : c 45 = 2 → c 50 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k348 : c 45 = 1 → c 51 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k349 : c 45 = 2 → c 51 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k350 : c 45 = 1 → c 54 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k351 : c 45 = 2 → c 54 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k352 : c 47 = 1 → c 52 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k353 : c 47 = 2 → c 52 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k354 : c 48 = 0 → c 49 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k355 : c 48 = 1 → c 49 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k356 : c 48 = 2 → c 49 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k357 : c 48 = 0 → c 50 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k358 : c 48 = 1 → c 50 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k359 : c 48 = 2 → c 50 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k360:c 1 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k110 a0 p0
  have k361:c 3 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k131 a0 p0
  have k362:c 9 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k167 a0 p0
  have k363:c 12 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k170 p0 a0
  have k364:c 21 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k171 p0 a0
  have k365:c 22 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k172 p0 a0
  have k366:c 23 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k173 p0 a0
  have k367:c 31 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k174 p0 a0
  have k368:c 36 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k175 p0 a0
  have k369:c 38 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k176 p0 a0
  have k370:c 51 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k177 p0 a0
  have k371:c 52 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k178 p0 a0
  have k372:c 54 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k179 p0 a0
  have k373:c 14 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k194 p0 a0
  have k374:c 29 = 1 → c 40 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=nn (fun hu=>k67 hu p0 a1)
   let p2:=fun hu=>k196 hu p1
   let p3:=fun hu=>k373 hu
   let p4:=fun hu=>k369 hu
   let p5:=fun hu=>k284 a0 hu
   let p6:=nn (fun hu=>k62 p4 p5 hu)
   let p7:=fun hu=>k195 hu p6
   k17 p2 p3 p7
  have k375:c 8 = 1 → c 7 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k154 hu a0
   let p1:=nn (fun hu=>k11 hu p0 a1)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k361 hu
   let p4:=fun hu=>k367 hu
   let p5:=fun hu=>k164 a0 hu
   let p6:=nn (fun hu=>k44 p4 p5 hu)
   let p7:=fun hu=>k132 hu p6
   k6 p2 p3 p7
  have k376:c 39 = 0 → c 37 ≠ 2 → c 17 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k318 hu a0
   let p1:=nn (fun hu=>k60 p0 hu a1)
   let p2:=fun hu=>k220 hu p1
   let p3:=fun hu=>k121 hu a0
   let p4:=nn (fun hu=>k4 p3 a3 hu)
   let p5:=fun hu=>k117 p4 hu
   k23 a2 p2 p5
  have k377:c 41 = 2 → c 46 = 2 → c 17 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k323 hu a0
   let p2:=fun hu=>k376 hu p1 a2 a3
   let p3:=fun hu=>k326 hu a1
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k313 hu p4
   let p6:=fun hu=>k317 hu a0
   let p7:=nn (fun hu=>k57 hu p5 p6)
   let p8:=fun hu=>k263 hu p7
   let p9:=fun hu=>k268 hu a1
   let p10:=nn (fun hu=>k34 p8 hu p9)
   let p11:=fun hu=>k168 hu p10
   let p12:=fun hu=>k165 hu p7
   let p13:=fun hu=>k161 hu a0
   let p14:=fun hu=>k375 hu p13
   let p15:=nn (fun hu=>k13 p12 p14 hu)
   let p16:=fun hu=>k163 p15 hu
   k14 p0 p11 p16
  have k378:c 32 = 0 → c 35 ≠ 1 → c 30 ≠ 1 → c 25 ≠ 2 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k238 hu a0
   let p2:=nn (fun hu=>k29 p1 a4 hu)
   let p3:=fun hu=>k243 p2 hu
   let p4:=nn (fun hu=>k57 hu a1 p3)
   let p5:=fun hu=>k263 hu p4
   let p6:=nn (fun hu=>k34 p5 hu a3)
   let p7:=fun hu=>k168 hu p6
   let p8:=fun hu=>k165 hu p4
   let p9:=fun hu=>k288 hu a0
   let p10:=nn (fun hu=>k43 p9 a2 hu)
   let p11:=fun hu=>k158 hu p10
   let p12:=fun hu=>k375 hu p11
   let p13:=nn (fun hu=>k13 p8 p12 hu)
   let p14:=fun hu=>k163 p13 hu
   k14 p0 p7 p14
  have k379:c 39 = 1 → c 30 ≠ 1 → c 32 ≠ 2 → c 41 ≠ 2 → c 25 ≠ 2 → c 17 ≠ 0 → c 20 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k313 hu a0
   let p2:=fun hu=>k378 hu p1 a1 a4 a6
   let p3:=nn (fun hu=>k45 p2 hu a2)
   let p4:=fun hu=>k295 p3 hu
   let p5:=fun hu=>k298 p3 hu
   let p6:=nn (fun hu=>k68 hu p5 a3)
   let p7:=fun hu=>k321 hu p6
   let p8:=fun hu=>k319 hu a0
   let p9:=nn (fun hu=>k60 p7 p8 hu)
   let p10:=fun hu=>k311 hu p9
   let p11:=nn (fun hu=>k53 hu p4 p10)
   let p12:=fun hu=>k255 hu p11
   let p13:=nn (fun hu=>k33 p12 hu a7)
   let p14:=fun hu=>k192 hu p13
   let p15:=fun hu=>k107 hu p11
   let p16:=fun hu=>k221 hu p9
   let p17:=nn (fun hu=>k23 a5 hu p16)
   let p18:=fun hu=>k103 hu p17
   let p19:=nn (fun hu=>k2 p15 p18 hu)
   let p20:=fun hu=>k101 p19 hu
   k16 p0 p14 p20
  have k380:c 34 = 0 → c 0 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k255 hu a0
   let p2:=nn (fun hu=>k33 p1 hu a2)
   let p3:=fun hu=>k192 hu p2
   let p4:=fun hu=>k107 hu a0
   let p5:=nn (fun hu=>k2 p4 a1 hu)
   let p6:=fun hu=>k101 p5 hu
   k16 p0 p3 p6
  have k381:c 30 ≠ 1 → c 32 ≠ 2 → c 46 = 2 → c 17 ≠ 0 → c 2 ≠ 1 → c 20 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k377 hu a2 a3 a4
   let p1:=fun hu=>k268 hu a2
   let p2:=fun hu=>k379 hu a0 a1 p0 p1 a3 a5 a6
   let p3:=fun hu=>k326 hu a2
   let p4:=nn (fun hu=>k63 hu p2 p3)
   let p5:=fun hu=>k121 hu p4
   let p6:=nn (fun hu=>k4 p5 a4 hu)
   let p7:=fun hu=>k117 p6 hu
   let p8:=nn (fun hu=>k23 a3 hu p7)
   let p9:=fun hu=>k103 hu p8
   let p10:=fun hu=>k380 hu p9 a6
   let p11:=nn (fun hu=>k376 p4 hu a3 a4)
   let p12:=fun hu=>k311 hu p11
   let p13:=nn (fun hu=>k53 p10 hu p12)
   let p14:=fun hu=>k295 hu p13
   let p15:=nn (fun hu=>k45 hu p14 a1)
   let p16:=nn (fun hu=>k378 p15 hu a0 p1 a5)
   let p17:=fun hu=>k297 p15 hu
   let p18:=nn (fun hu=>k68 p17 hu p0)
   k316 p16 p18
  have k382:c 32 ≠ 2 → c 46 = 2 → c 17 ≠ 0 → c 2 ≠ 1 → c 5 ≠ 2 → c 20 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k362 hu
   let p1:=nn (fun hu=>k381 hu a0 a1 a2 a3 a5 a6)
   let p2:=fun hu=>k289 p1 hu
   let p3:=nn (fun hu=>k45 hu p2 a0)
   let p4:=fun hu=>k297 p3 hu
   let p5:=fun hu=>k377 hu a1 a2 a3
   let p6:=nn (fun hu=>k68 p4 hu p5)
   let p7:=fun hu=>k316 hu p6
   let p8:=fun hu=>k238 hu p3
   let p9:=nn (fun hu=>k29 p8 a5 hu)
   let p10:=fun hu=>k243 p9 hu
   let p11:=nn (fun hu=>k57 hu p7 p10)
   let p12:=fun hu=>k263 hu p11
   let p13:=fun hu=>k268 hu a1
   let p14:=nn (fun hu=>k34 p12 hu p13)
   let p15:=fun hu=>k168 hu p14
   let p16:=fun hu=>k157 hu p1
   let p17:=fun hu=>k139 hu p1
   let p18:=nn (fun hu=>k7 hu p17 a4)
   let p19:=fun hu=>k127 hu p18
   let p20:=fun hu=>k361 hu
   let p21:=nn (fun hu=>k6 p19 p20 hu)
   let p22:=fun hu=>k130 p21 hu
   let p23:=nn (fun hu=>k11 hu p16 p22)
   let p24:=fun hu=>k153 p23 hu
   let p25:=fun hu=>k375 hu p22
   let p26:=nn (fun hu=>k13 p24 p25 hu)
   let p27:=fun hu=>k163 p26 hu
   k14 p0 p15 p27
  have k383:c 34 = 0 → c 39 ≠ 2 → c 17 ≠ 0 → c 2 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k309 a0 hu
   let p1:=nn (fun hu=>k380 a0 hu a4)
   let p2:=fun hu=>k103 p1 hu
   let p3:=nn (fun hu=>k23 a2 p2 hu)
   let p4:=fun hu=>k221 p3 hu
   let p5:=nn (fun hu=>k60 p0 hu p4)
   let p6:=fun hu=>k376 hu p4 a2 a3
   let p7:=nn (fun hu=>k63 p6 hu a1)
   k319 p5 p7
  have k384:c 46 = 2 → c 17 ≠ 0 → c 2 ≠ 1 → c 5 ≠ 2 → c 20 ≠ 1 → c 42 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k382 hu a0 a1 a2 a3 a4 a6)
   let p1:=fun hu=>k240 hu p0
   let p2:=nn (fun hu=>k29 hu a4 p1)
   let p3:=fun hu=>k241 p2 hu
   let p4:=fun hu=>k326 hu a0
   let p5:=fun hu=>k383 hu p4 a1 a2 a6
   let p6:=fun hu=>k296 p0 hu
   let p7:=nn (fun hu=>k53 p5 hu p6)
   let p8:=fun hu=>k256 hu p7
   let p9:=nn (fun hu=>k33 hu p8 a6)
   let p10:=fun hu=>k258 p9 hu
   let p11:=fun hu=>k302 p0 hu
   let p12:=nn (fun hu=>k79 p10 hu p11)
   let p13:=fun hu=>k331 hu p12
   let p14:=nn (fun hu=>k72 hu p13 a5)
   let p15:=fun hu=>k291 hu p14
   let p16:=fun hu=>k290 hu p0
   let p17:=nn (fun hu=>k43 p15 hu p16)
   let p18:=fun hu=>k157 hu p17
   let p19:=fun hu=>k139 hu p17
   let p20:=nn (fun hu=>k7 hu p19 a3)
   let p21:=fun hu=>k127 hu p20
   let p22:=fun hu=>k361 hu
   let p23:=nn (fun hu=>k6 p21 p22 hu)
   let p24:=fun hu=>k130 p23 hu
   let p25:=nn (fun hu=>k11 hu p18 p24)
   let p26:=fun hu=>k159 p25 hu
   let p27:=fun hu=>k377 hu a0 a1 a2
   let p28:=nn (fun hu=>k68 p26 hu p27)
   let p29:=fun hu=>k316 hu p28
   let p30:=fun hu=>k153 p25 hu
   let p31:=fun hu=>k375 hu p24
   let p32:=nn (fun hu=>k13 p30 p31 hu)
   let p33:=fun hu=>k166 p32 hu
   k57 p3 p29 p33
  have k385:c 32 = 2 → c 35 ≠ 1 → c 44 ≠ 0 → c 5 ≠ 2 → c 20 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k302 a0 hu
   let p1:=nn (fun hu=>k79 a2 hu p0)
   let p2:=fun hu=>k331 hu p1
   let p3:=nn (fun hu=>k72 hu p2 a5)
   let p4:=fun hu=>k291 hu p3
   let p5:=fun hu=>k290 hu a0
   let p6:=nn (fun hu=>k43 p4 hu p5)
   let p7:=fun hu=>k157 hu p6
   let p8:=fun hu=>k139 hu p6
   let p9:=nn (fun hu=>k7 hu p8 a3)
   let p10:=fun hu=>k127 hu p9
   let p11:=fun hu=>k361 hu
   let p12:=nn (fun hu=>k6 p10 p11 hu)
   let p13:=fun hu=>k130 p12 hu
   let p14:=nn (fun hu=>k11 hu p7 p13)
   let p15:=fun hu=>k375 hu p13
   let p16:=fun hu=>k240 hu a0
   let p17:=nn (fun hu=>k29 hu a4 p16)
   let p18:=fun hu=>k241 p17 hu
   let p19:=nn (fun hu=>k57 p18 a1 hu)
   let p20:=fun hu=>k166 hu p19
   let p21:=nn (fun hu=>k13 hu p15 p20)
   k153 p14 p21
  have k386:c 26 = 2 → c 6 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k146 hu a0
   let p1:=nn (fun hu=>k9 hu a1 p0)
   let p2:=fun hu=>k147 p1 hu
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k112 hu a0
   let p5:=nn (fun hu=>k3 p3 hu p4)
   let p6:=fun hu=>k113 p5 hu
   k38 p2 p6 a2
  have k387:c 35 ≠ 1 → c 39 ≠ 2 → c 28 ≠ 2 → c 44 ≠ 0 → c 32 ≠ 1 → c 46 ≠ 2 → c 5 ≠ 2 → c 20 ≠ 1 → c 42 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k385 hu a0 a3 a6 a7 a8
   let p1:=nn (fun hu=>k45 hu a4 p0)
   let p2:=fun hu=>k238 hu p1
   let p3:=nn (fun hu=>k29 p2 a7 hu)
   let p4:=fun hu=>k243 p3 hu
   let p5:=nn (fun hu=>k57 hu a0 p4)
   let p6:=fun hu=>k165 hu p5
   let p7:=fun hu=>k362 hu
   let p8:=fun hu=>k263 hu p5
   let p9:=fun hu=>k366 hu
   let p10:=fun hu=>k312 p5 hu
   let p11:=nn (fun hu=>k63 p10 hu a1)
   let p12:=fun hu=>k325 p11 hu
   let p13:=nn (fun hu=>k83 hu p12 a5)
   let p14:=fun hu=>k269 hu p13
   let p15:=fun hu=>k303 hu p13
   let p16:=nn (fun hu=>k49 p15 hu a9)
   let p17:=fun hu=>k151 hu p16
   let p18:=fun hu=>k386 hu p17 a2
   let p19:=nn (fun hu=>k35 p14 hu p18)
   let p20:=fun hu=>k253 hu p19
   let p21:=nn (fun hu=>k32 p9 p20 hu)
   let p22:=fun hu=>k252 p21 hu
   let p23:=nn (fun hu=>k34 p8 hu p22)
   let p24:=fun hu=>k168 hu p23
   let p25:=nn (fun hu=>k14 p7 p24 hu)
   let p26:=fun hu=>k163 hu p25
   let p27:=nn (fun hu=>k13 p6 hu p26)
   let p28:=nn (fun hu=>k378 p1 a0 hu p22 a7)
   let p29:=fun hu=>k139 hu p28
   let p30:=nn (fun hu=>k7 hu p29 a6)
   let p31:=fun hu=>k127 hu p30
   let p32:=fun hu=>k361 hu
   let p33:=nn (fun hu=>k6 p31 p32 hu)
   let p34:=fun hu=>k130 p33 hu
   k375 p27 p34
  have k388:c 41 = 0 → c 44 ≠ 0 → c 32 ≠ 1 → c 5 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k297 hu a0
   let p1:=nn (fun hu=>k45 p0 a2 hu)
   let p2:=fun hu=>k302 p1 hu
   let p3:=nn (fun hu=>k79 a1 hu p2)
   let p4:=fun hu=>k331 hu p3
   let p5:=nn (fun hu=>k72 hu p4 a4)
   let p6:=fun hu=>k291 hu p5
   let p7:=fun hu=>k290 hu p1
   let p8:=nn (fun hu=>k43 p6 hu p7)
   let p9:=fun hu=>k139 hu p8
   let p10:=nn (fun hu=>k7 hu p9 a3)
   let p11:=fun hu=>k127 hu p10
   let p12:=fun hu=>k361 hu
   let p13:=fun hu=>k159 hu a0
   let p14:=fun hu=>k157 hu p8
   let p15:=nn (fun hu=>k11 p13 p14 hu)
   let p16:=fun hu=>k130 hu p15
   k6 p11 p12 p16
  have k389:c 35 ≠ 1 → c 28 ≠ 2 → c 44 ≠ 0 → c 32 ≠ 1 → c 46 ≠ 2 → c 2 ≠ 1 → c 5 ≠ 2 → c 20 ≠ 1 → c 42 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k387 a0 hu a1 a2 a3 a4 a6 a7 a8 a9)
   let p1:=fun hu=>k314 hu p0
   let p2:=nn (fun hu=>k57 hu a0 p1)
   let p3:=fun hu=>k165 hu p2
   let p4:=fun hu=>k362 hu
   let p5:=fun hu=>k263 hu p2
   let p6:=fun hu=>k366 hu
   let p7:=fun hu=>k123 hu p0
   let p8:=nn (fun hu=>k4 hu a5 p7)
   let p9:=fun hu=>k118 p8 hu
   let p10:=nn (fun hu=>k49 p9 hu a9)
   let p11:=fun hu=>k304 p10 hu
   let p12:=nn (fun hu=>k83 hu p11 a4)
   let p13:=fun hu=>k269 hu p12
   let p14:=fun hu=>k151 hu p10
   let p15:=fun hu=>k386 hu p14 a1
   let p16:=nn (fun hu=>k35 p13 hu p15)
   let p17:=fun hu=>k253 hu p16
   let p18:=nn (fun hu=>k32 p6 p17 hu)
   let p19:=fun hu=>k252 p18 hu
   let p20:=nn (fun hu=>k34 p5 hu p19)
   let p21:=fun hu=>k168 hu p20
   let p22:=nn (fun hu=>k14 p4 p21 hu)
   let p23:=fun hu=>k163 hu p22
   let p24:=nn (fun hu=>k13 p3 hu p23)
   let p25:=fun hu=>k385 hu a0 a2 a6 a7 a8
   let p26:=nn (fun hu=>k45 hu a3 p25)
   let p27:=nn (fun hu=>k378 p26 a0 hu p19 a7)
   let p28:=fun hu=>k139 hu p27
   let p29:=nn (fun hu=>k7 hu p28 a6)
   let p30:=fun hu=>k127 hu p29
   let p31:=fun hu=>k361 hu
   let p32:=nn (fun hu=>k6 p30 p31 hu)
   let p33:=fun hu=>k130 p32 hu
   k375 p24 p33
  have k390:c 34 = 1 → c 17 ≠ 0 → c 2 ≠ 1 → c 5 ≠ 2 → c 48 = 1 → c 42 ≠ 2 → c 27 ≠ 2 → c 33 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k256 hu a0
   let p2:=nn (fun hu=>k33 hu p1 a8)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k295 hu a0
   let p5:=fun hu=>k388 hu p3 p4 a3 a5
   let p6:=fun hu=>k273 hu a0
   let p7:=nn (fun hu=>k36 hu p6 a6)
   let p8:=fun hu=>k201 hu p7
   let p9:=fun hu=>k208 hu a4
   let p10:=nn (fun hu=>k18 p8 p9 hu)
   let p11:=fun hu=>k206 p10 hu
   let p12:=fun hu=>k245 hu a4
   let p13:=fun hu=>k384 hu a1 a2 a3 p12 a5 a8
   let p14:=nn (fun hu=>k389 hu p11 p3 p4 p13 a2 a3 p12 a5 a7)
   let p15:=fun hu=>k316 p14 hu
   let p16:=nn (fun hu=>k68 p5 p15 hu)
   let p17:=fun hu=>k323 hu p16
   let p18:=fun hu=>k376 hu p17 a1 a2
   let p19:=fun hu=>k313 p14 hu
   let p20:=nn (fun hu=>k63 p18 p19 hu)
   let p21:=fun hu=>k123 hu p20
   let p22:=nn (fun hu=>k4 hu a2 p21)
   let p23:=fun hu=>k118 p22 hu
   let p24:=nn (fun hu=>k49 p23 hu a7)
   let p25:=fun hu=>k304 p24 hu
   let p26:=nn (fun hu=>k83 hu p25 p13)
   let p27:=fun hu=>k269 hu p26
   let p28:=fun hu=>k151 hu p24
   let p29:=fun hu=>k386 hu p28 p11
   let p30:=nn (fun hu=>k35 p27 hu p29)
   let p31:=fun hu=>k253 hu p30
   let p32:=fun hu=>k266 hu p26
   let p33:=fun hu=>k264 hu p14
   let p34:=nn (fun hu=>k34 p32 p33 hu)
   let p35:=fun hu=>k252 hu p34
   k32 p0 p31 p35
  have k391:c 34 = 0 → c 46 ≠ 2 → c 17 ≠ 0 → c 2 ≠ 1 → c 27 ≠ 2 → c 33 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k383 a0 hu a2 a3 a6)
   let p1:=fun hu=>k123 hu p0
   let p2:=nn (fun hu=>k4 hu a3 p1)
   let p3:=fun hu=>k118 p2 hu
   let p4:=nn (fun hu=>k49 p3 hu a5)
   let p5:=fun hu=>k304 p4 hu
   let p6:=nn (fun hu=>k83 hu p5 a1)
   let p7:=fun hu=>k266 hu p6
   let p8:=fun hu=>k366 hu
   let p9:=fun hu=>k269 hu p6
   let p10:=fun hu=>k151 hu p4
   let p11:=fun hu=>k368 hu
   let p12:=fun hu=>k272 hu a0
   let p13:=nn (fun hu=>k36 p12 hu a4)
   let p14:=fun hu=>k275 p13 hu
   let p15:=nn (fun hu=>k59 p11 p14 hu)
   let p16:=fun hu=>k283 hu p15
   let p17:=fun hu=>k386 hu p10 p16
   let p18:=nn (fun hu=>k35 p9 hu p17)
   let p19:=fun hu=>k253 hu p18
   let p20:=nn (fun hu=>k32 p8 p19 hu)
   let p21:=fun hu=>k252 p20 hu
   let p22:=nn (fun hu=>k34 p7 hu p21)
   let p23:=fun hu=>k264 p22 hu
   let p24:=fun hu=>k314 hu p0
   let p25:=nn (fun hu=>k57 hu p23 p24)
   let p26:=fun hu=>k165 hu p25
   let p27:=fun hu=>k362 hu
   let p28:=fun hu=>k168 hu p22
   let p29:=nn (fun hu=>k14 p27 p28 hu)
   let p30:=fun hu=>k163 hu p29
   let p31:=nn (fun hu=>k13 p26 hu p30)
   let p32:=fun hu=>k315 p25 hu
   let p33:=fun hu=>k309 a0 hu
   let p34:=fun hu=>k320 hu p0
   let p35:=nn (fun hu=>k60 p33 hu p34)
   let p36:=fun hu=>k322 p35 hu
   let p37:=nn (fun hu=>k68 p32 p36 hu)
   let p38:=fun hu=>k161 hu p37
   k375 p31 p38
  have k392:c 35 = 0 → c 8 ≠ 2 → c 41 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k165 hu a0
   let p1:=nn (fun hu=>k13 p0 hu a1)
   let p2:=fun hu=>k315 a0 hu
   let p3:=nn (fun hu=>k68 p2 a2 hu)
   let p4:=fun hu=>k161 hu p3
   k375 p1 p4
  have k393:c 35 = 2 → c 41 ≠ 1 → c 39 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=nn (fun hu=>k68 hu a1 p0)
   let p2:=fun hu=>k321 hu p1
   let p3:=fun hu=>k314 a0 hu
   let p4:=nn (fun hu=>k63 a2 hu p3)
   let p5:=fun hu=>k319 hu p4
   k60 p2 p5 a3
  have k394:c 28 = 2 → c 15 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k206 hu a0
   let p1:=nn (fun hu=>k18 hu a1 p0)
   let p2:=fun hu=>k201 p1 hu
   let p3:=fun hu=>k368 hu
   let p4:=fun hu=>k283 a0 hu
   let p5:=nn (fun hu=>k59 p3 hu p4)
   let p6:=fun hu=>k275 hu p5
   k36 p2 p6 a2
  have k395:c 33 = 0 → c 39 ≠ 0 → c 46 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=nn (fun hu=>k83 p0 hu a2)
   let p2:=fun hu=>k325 hu p1
   let p3:=fun hu=>k118 hu a0
   let p4:=nn (fun hu=>k4 p3 a3 hu)
   let p5:=fun hu=>k123 p4 hu
   k63 a1 p2 p5
  have k396:c 41 ≠ 1 → c 8 ≠ 2 → c 35 ≠ 1 → c 39 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k392 hu a1 a0
   let p1:=fun hu=>k393 hu a0 a3 a4
   k57 p0 a2 p1
  have k397:c 7 = 2 → c 30 ≠ 0 → c 19 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k158 a0 hu
   let p1:=nn (fun hu=>k43 a1 hu p0)
   let p2:=fun hu=>k292 p1 hu
   let p3:=nn (fun hu=>k72 hu p2 a3)
   let p4:=fun hu=>k232 hu p3
   let p5:=fun hu=>k361 hu
   let p6:=fun hu=>k130 hu a0
   let p7:=nn (fun hu=>k6 hu p5 p6)
   let p8:=fun hu=>k127 p7 hu
   let p9:=fun hu=>k139 hu p1
   let p10:=nn (fun hu=>k7 p8 p9 hu)
   let p11:=fun hu=>k137 p10 hu
   k27 p4 a2 p11
  have k398:c 32 = 0 → c 41 = 1 → c 2 ≠ 1 → c 17 ≠ 0 → c 28 ≠ 2 → c 20 ≠ 1 → c 19 ≠ 1 → c 42 ≠ 2 → c 33 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k316 hu a1
   let p1:=fun hu=>k300 a0 hu
   let p2:=fun hu=>k46 a0 hu
   let p3:=fun hu=>k47 a0 hu
   let p4:=fun hu=>k160 hu a1
   let p5:=fun hu=>k288 hu a0
   let p6:=fun hu=>k397 hu p5 a6 a7
   let p7:=nn (fun hu=>k11 hu p4 p6)
   let p8:=fun hu=>k129 hu p7
   let p9:=fun hu=>k361 hu
   let p10:=nn (fun hu=>k6 p8 p9 hu)
   let p11:=fun hu=>k128 p10 hu
   let p12:=fun hu=>k382 p3 hu a3 a2 p11 a5 a9
   k389 p0 a4 p1 p2 p12 a2 p11 a5 a7 a8
  have k399:c 41 = 1 → c 37 ≠ 2 → c 2 ≠ 1 → c 17 ≠ 0 → c 48 = 1 → c 42 ≠ 2 → c 27 ≠ 2 → c 33 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k236 hu a4
   let p1:=fun hu=>k322 hu a0
   let p2:=nn (fun hu=>k60 hu p1 a1)
   let p3:=fun hu=>k309 hu p2
   let p4:=fun hu=>k208 hu a4
   let p5:=fun hu=>k394 hu p4 a6
   let p6:=fun hu=>k245 hu a4
   let p7:=fun hu=>k398 hu a0 a2 a3 p5 p6 p0 a5 a7 a8
   let p8:=fun hu=>k298 hu a0
   let p9:=nn (fun hu=>k45 p7 p8 hu)
   let p10:=fun hu=>k296 p9 hu
   let p11:=nn (fun hu=>k53 p3 hu p10)
   let p12:=nn (fun hu=>k390 p11 a3 a2 hu a4 a5 a6 a7 a8)
   let p13:=fun hu=>k137 p12 hu
   let p14:=nn (fun hu=>k27 hu p0 p13)
   let p15:=fun hu=>k232 p14 hu
   let p16:=fun hu=>k256 hu p11
   let p17:=nn (fun hu=>k33 hu p16 a8)
   let p18:=fun hu=>k258 p17 hu
   let p19:=fun hu=>k302 p9 hu
   let p20:=nn (fun hu=>k79 p18 hu p19)
   let p21:=fun hu=>k331 hu p20
   k72 p15 p21 a5
  have k400:c 25 = 1 → c 41 ≠ 1 → c 39 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k264 a0 hu
   let p1:=nn (fun hu=>k396 a1 hu p0 a2 a3)
   let p2:=fun hu=>k362 hu
   let p3:=fun hu=>k168 hu a0
   let p4:=nn (fun hu=>k14 p2 p3 hu)
   k163 p1 p4
  have k401:c 25 = 2 → c 39 ≠ 0 → c 2 ≠ 1 → c 28 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k252 hu a0
   let p2:=nn (fun hu=>k32 p0 hu p1)
   let p3:=fun hu=>k253 p2 hu
   let p4:=fun hu=>k268 a0 hu
   let p5:=fun hu=>k395 hu a1 p4 a2
   let p6:=nn (fun hu=>k49 p5 hu a4)
   let p7:=fun hu=>k151 hu p6
   let p8:=fun hu=>k386 hu p7 a3
   let p9:=nn (fun hu=>k35 hu p3 p8)
   let p10:=fun hu=>k304 p6 hu
   let p11:=nn (fun hu=>k83 hu p10 p4)
   k269 p9 p11
  have k402:c 37 ≠ 2 → c 2 ≠ 1 → c 17 ≠ 0 → c 48 = 1 → c 42 ≠ 2 → c 27 ≠ 2 → c 33 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k376 hu a0 a2 a1
   let p1:=fun hu=>k399 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p2:=fun hu=>k400 hu p1 p0 a0
   let p3:=fun hu=>k208 hu a3
   let p4:=fun hu=>k394 hu p3 a5
   let p5:=fun hu=>k401 hu p0 a1 p4 a6
   let p6:=nn (fun hu=>k34 hu p2 p5)
   let p7:=fun hu=>k263 p6 hu
   let p8:=fun hu=>k393 hu p1 p0 a0
   let p9:=nn (fun hu=>k57 p7 hu p8)
   let p10:=fun hu=>k313 p9 hu
   let p11:=nn (fun hu=>k63 p0 p10 hu)
   let p12:=fun hu=>k326 p11 hu
   let p13:=fun hu=>k395 hu p0 p12 a1
   let p14:=nn (fun hu=>k49 p13 hu a6)
   let p15:=fun hu=>k266 p6 hu
   let p16:=nn (fun hu=>k83 p15 hu p12)
   k304 p14 p16
  have k403:c 2 ≠ 1 → c 17 ≠ 0 → c 48 = 1 → c 42 ≠ 2 → c 27 ≠ 2 → c 33 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k236 hu a2
   let p1:=nn (fun hu=>k402 hu a0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k320 p1 hu
   let p3:=fun hu=>k383 hu p2 a1 a0 a6
   let p4:=fun hu=>k311 hu p1
   let p5:=nn (fun hu=>k53 p3 hu p4)
   let p6:=nn (fun hu=>k390 p5 a1 a0 hu a2 a3 a4 a5 a6)
   let p7:=fun hu=>k137 p6 hu
   let p8:=nn (fun hu=>k27 hu p0 p7)
   let p9:=fun hu=>k232 p8 hu
   let p10:=nn (fun hu=>k72 p9 hu a3)
   let p11:=fun hu=>k292 hu p10
   let p12:=fun hu=>k140 p6 hu
   let p13:=nn (fun hu=>k43 hu p11 p12)
   let p14:=fun hu=>k288 p13 hu
   let p15:=fun hu=>k295 hu p5
   let p16:=fun hu=>k256 hu p5
   let p17:=nn (fun hu=>k33 hu p16 a6)
   let p18:=fun hu=>k258 p17 hu
   let p19:=fun hu=>k331 p10 hu
   let p20:=nn (fun hu=>k79 p18 p19 hu)
   let p21:=fun hu=>k302 hu p20
   k45 p14 p15 p21
  have k404:c 47 = 1 → c 29 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k184 hu a0
   let p1:=nn (fun hu=>k15 hu p0 a2)
   let p2:=fun hu=>k180 p1 hu
   let p3:=fun hu=>k364 hu
   let p4:=fun hu=>k249 hu a0
   let p5:=nn (fun hu=>k30 p3 p4 hu)
   let p6:=fun hu=>k248 p5 hu
   k41 p2 a1 p6
  have k405:c 25 = 2 → c 39 ≠ 0 → c 2 ≠ 1 → c 27 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=fun hu=>k395 hu a1 p0 a2
   let p2:=fun hu=>k308 hu a4
   let p3:=nn (fun hu=>k49 p1 hu p2)
   let p4:=fun hu=>k151 hu p3
   let p5:=nn (fun hu=>k401 a0 a1 a2 hu p2)
   let p6:=fun hu=>k149 hu p5
   let p7:=nn (fun hu=>k9 hu p4 p6)
   let p8:=fun hu=>k141 p7 hu
   let p9:=nn (fun hu=>k394 p5 hu a3)
   let p10:=fun hu=>k199 p9 hu
   let p11:=fun hu=>k215 hu a4
   k21 p8 p10 p11
  have k406:c 35 = 2 → c 44 ≠ 0 → c 32 ≠ 0 → c 39 ≠ 0 → c 37 ≠ 2 → c 19 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k393 a0 hu a3 a4)
   let p1:=fun hu=>k160 hu p0
   let p2:=fun hu=>k298 hu p0
   let p3:=nn (fun hu=>k45 a2 p2 hu)
   let p4:=fun hu=>k302 p3 hu
   let p5:=nn (fun hu=>k79 a1 hu p4)
   let p6:=fun hu=>k331 hu p5
   let p7:=nn (fun hu=>k72 hu p6 a6)
   let p8:=fun hu=>k291 hu p7
   let p9:=fun hu=>k397 hu p8 a5 a6
   let p10:=nn (fun hu=>k11 hu p1 p9)
   let p11:=fun hu=>k153 p10 hu
   let p12:=fun hu=>k375 hu p9
   let p13:=fun hu=>k166 hu a0
   k13 p11 p12 p13
  have k407:c 44 ≠ 0 → c 32 ≠ 0 → c 35 ≠ 1 → c 25 ≠ 2 → c 39 ≠ 0 → c 37 ≠ 2 → c 19 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k406 hu a0 a1 a4 a5 a6 a7
   let p1:=nn (fun hu=>k57 hu a2 p0)
   let p2:=fun hu=>k165 hu p1
   let p3:=fun hu=>k362 hu
   let p4:=fun hu=>k263 hu p1
   let p5:=nn (fun hu=>k34 p4 hu a3)
   let p6:=fun hu=>k168 hu p5
   let p7:=nn (fun hu=>k14 p3 p6 hu)
   let p8:=fun hu=>k163 hu p7
   let p9:=nn (fun hu=>k13 p2 hu p8)
   let p10:=nn (fun hu=>k375 p9 hu)
   let p11:=nn (fun hu=>k397 p10 hu a6 a7)
   let p12:=fun hu=>k291 p11 hu
   let p13:=nn (fun hu=>k400 p5 hu a4 a5)
   let p14:=fun hu=>k298 hu p13
   let p15:=nn (fun hu=>k45 a1 p14 hu)
   let p16:=fun hu=>k302 p15 hu
   let p17:=nn (fun hu=>k79 a0 hu p16)
   let p18:=fun hu=>k331 hu p17
   k72 p12 p18 a7
  have k408:c 32 = 1 → c 46 ≠ 1 → c 25 ≠ 2 → c 37 ≠ 2 → c 5 ≠ 2 → c 17 ≠ 0 → c 2 ≠ 1 → c 42 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k298 a0 hu
   let p1:=fun hu=>k376 hu a3 a5 a6
   let p2:=fun hu=>k400 hu p0 p1 a3
   let p3:=nn (fun hu=>k34 hu p2 a2)
   let p4:=fun hu=>k289 hu a0
   let p5:=fun hu=>k48 a0 hu
   let p6:=fun hu=>k239 hu a0
   let p7:=fun hu=>k381 p4 p5 hu a5 a6 p6 a8
   let p8:=nn (fun hu=>k83 hu a1 p7)
   k266 p3 p8
  have k409:c 32 ≠ 0 → c 32 ≠ 1 → c 35 ≠ 1 → c 34 ≠ 0 → c 25 ≠ 2 → c 39 ≠ 0 → c 37 ≠ 2 → c 19 ≠ 1 → c 42 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k407 hu a0 a2 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k258 hu p0
   let p2:=nn (fun hu=>k45 a0 a1 hu)
   let p3:=fun hu=>k296 p2 hu
   let p4:=nn (fun hu=>k53 a3 hu p3)
   let p5:=fun hu=>k256 hu p4
   k33 p1 p5 a9
  have k410:c 8 = 2 → c 35 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=nn (fun hu=>k57 hu a1 p0)
   let p2:=fun hu=>k263 hu p1
   let p3:=fun hu=>k362 hu
   let p4:=fun hu=>k163 a0 hu
   let p5:=nn (fun hu=>k14 p3 hu p4)
   let p6:=fun hu=>k168 p5 hu
   k34 p2 p6 a2
  have k411:c 32 ≠ 1 → c 35 ≠ 1 → c 24 ≠ 2 → c 34 ≠ 0 → c 25 ≠ 2 → c 39 ≠ 0 → c 37 ≠ 2 → c 19 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k410 hu a1 a4
   let p1:=nn (fun hu=>k396 hu p0 a1 a5 a6)
   let p2:=fun hu=>k160 hu p1
   let p3:=nn (fun hu=>k409 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
   let p4:=fun hu=>k288 hu p3
   let p5:=fun hu=>k397 hu p4 a7 a8
   let p6:=nn (fun hu=>k11 hu p2 p5)
   let p7:=fun hu=>k375 hu p5
   let p8:=nn (fun hu=>k13 hu p7 p0)
   k153 p6 p8
  have k412:c 39 ≠ 2 → c 25 ≠ 2 → c 37 ≠ 2 → c 5 ≠ 2 → c 19 ≠ 1 → c 17 ≠ 0 → c 2 ≠ 1 → c 42 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k376 hu a2 a5 a6
   let p1:=nn (fun hu=>k63 p0 hu a0)
   let p2:=fun hu=>k325 p1 hu
   let p3:=fun hu=>k408 hu p2 a1 a2 a3 a5 a6 a7 a8
   let p4:=fun hu=>k313 hu p1
   let p5:=fun hu=>k383 hu a0 a5 a6 a8
   k411 p3 p4 a8 p5 a1 p0 a2 a4 a7
  have k413:c 37 ≠ 2 → c 5 ≠ 2 → c 19 ≠ 1 → c 17 ≠ 0 → c 2 ≠ 1 → c 42 ≠ 2 → c 27 ≠ 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k376 hu a0 a3 a4
   let p1:=fun hu=>k405 hu p0 a4 a6 a7
   let p2:=nn (fun hu=>k412 hu p1 a0 a1 a2 a3 a4 a5 a8)
   let p3:=fun hu=>k326 p2 hu
   let p4:=fun hu=>k395 hu p0 p3 a4
   let p5:=fun hu=>k308 hu a7
   let p6:=nn (fun hu=>k49 p4 hu p5)
   let p7:=fun hu=>k304 p6 hu
   let p8:=nn (fun hu=>k83 hu p7 p3)
   let p9:=fun hu=>k266 hu p8
   let p10:=fun hu=>k408 hu p7 p1 a0 a1 a3 a4 a5 a8
   let p11:=fun hu=>k391 hu p3 a3 a4 a6 p5 a8
   let p12:=nn (fun hu=>k411 p10 hu a8 p11 p1 p0 a0 a2 a5)
   let p13:=fun hu=>k264 hu p12
   k34 p9 p13 p1
  have k414:c 30 = 0 → c 44 ≠ 0 → c 32 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a3)
   let p2:=fun hu=>k331 p1 hu
   let p3:=fun hu=>k288 a0 hu
   let p4:=nn (fun hu=>k45 p3 a2 hu)
   let p5:=fun hu=>k302 p4 hu
   k79 a1 p2 p5
  have k415:c 5 ≠ 2 → c 19 ≠ 1 → c 24 ≠ 2 → c 17 ≠ 0 → c 2 ≠ 1 → c 42 ≠ 2 → c 27 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k413 hu a0 a1 a3 a4 a5 a6 a7 a2)
   let p1:=fun hu=>k320 p0 hu
   let p2:=fun hu=>k383 hu p1 a3 a4 a2
   let p3:=fun hu=>k311 hu p0
   let p4:=nn (fun hu=>k53 p2 hu p3)
   let p5:=fun hu=>k256 hu p4
   let p6:=nn (fun hu=>k33 hu p5 a2)
   let p7:=fun hu=>k258 p6 hu
   let p8:=fun hu=>k295 hu p4
   let p9:=fun hu=>k388 hu p7 p8 a0 a5
   let p10:=fun hu=>k323 p0 hu
   let p11:=nn (fun hu=>k68 p9 hu p10)
   let p12:=fun hu=>k160 hu p11
   let p13:=fun hu=>k414 hu p7 p8 a5
   let p14:=fun hu=>k397 hu p13 a1 a5
   let p15:=nn (fun hu=>k11 hu p12 p14)
   let p16:=fun hu=>k153 p15 hu
   let p17:=fun hu=>k375 hu p14
   let p18:=nn (fun hu=>k13 p16 p17 hu)
   let p19:=fun hu=>k316 hu p11
   let p20:=nn (fun hu=>k410 p18 p19 hu)
   let p21:=fun hu=>k166 p18 hu
   let p22:=nn (fun hu=>k57 hu p19 p21)
   let p23:=fun hu=>k312 p22 hu
   k405 p20 p23 a4 a6 a7
  have k416:c 19 ≠ 1 → c 19 ≠ 0 → c 17 ≠ 0 → c 2 ≠ 1 → c 42 ≠ 2 → c 27 ≠ 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k27 a1 a0 hu)
   let p1:=fun hu=>k137 hu p0
   k415 p1 a0 a7 a2 a3 a4 a5 a6
  have k417:c 39 = 0 → c 41 ≠ 0 → c 7 ≠ 2 → c 17 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k376 a0 hu a3 a4)
   let p1:=fun hu=>k323 p0 hu
   let p2:=nn (fun hu=>k68 a1 hu p1)
   let p3:=fun hu=>k160 hu p2
   let p4:=nn (fun hu=>k11 hu p3 a2)
   let p5:=fun hu=>k153 p4 hu
   let p6:=fun hu=>k375 hu a2
   let p7:=fun hu=>k312 hu a0
   let p8:=fun hu=>k316 hu p2
   let p9:=nn (fun hu=>k57 p7 p8 hu)
   let p10:=fun hu=>k166 hu p9
   k13 p5 p6 p10
  have k418:c 35 ≠ 1 → c 25 ≠ 2 → c 41 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k375 hu a3
   let p1:=fun hu=>k410 hu a0 a1
   let p2:=nn (fun hu=>k13 hu p0 p1)
   let p3:=fun hu=>k153 hu p2
   let p4:=nn (fun hu=>k11 p3 hu a3)
   let p5:=fun hu=>k160 p4 hu
   let p6:=fun hu=>k165 p2 hu
   let p7:=nn (fun hu=>k57 p6 a0 hu)
   let p8:=fun hu=>k317 p7 hu
   k68 a2 p5 p8
  have k419:c 41 ≠ 0 → c 7 ≠ 2 → c 5 ≠ 2 → c 17 ≠ 0 → c 2 ≠ 1 → c 42 ≠ 2 → c 27 ≠ 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k417 hu a0 a1 a3 a4
   let p1:=fun hu=>k405 hu p0 a4 a6 a7
   let p2:=nn (fun hu=>k418 hu p1 a0 a1)
   let p3:=fun hu=>k264 hu p2
   let p4:=nn (fun hu=>k34 hu p3 p1)
   let p5:=fun hu=>k266 p4 hu
   let p6:=fun hu=>k242 hu p2
   let p7:=fun hu=>k384 hu a3 a4 a2 p6 a5 a8
   let p8:=fun hu=>k395 hu p0 p7 a4
   let p9:=fun hu=>k308 hu a7
   let p10:=nn (fun hu=>k49 p8 hu p9)
   let p11:=fun hu=>k304 p10 hu
   k83 p5 p11 p7
  have k420:c 40 ≠ 2 → c 50 = 2 → c 27 ≠ 2 → c 52 = 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k374 hu a0
   let p1:=fun hu=>k191 hu a4
   let p2:=fun hu=>k404 hu p0 p1
   let p3:=fun hu=>k353 hu a3
   let p4:=nn (fun hu=>k84 hu p2 p3)
   let p5:=fun hu=>k336 hu p4
   let p6:=fun hu=>k341 hu a4
   let p7:=nn (fun hu=>k76 p5 hu p6)
   let p8:=fun hu=>k125 hu p7
   let p9:=fun hu=>k225 hu p7
   let p10:=fun hu=>k228 hu a3
   let p11:=nn (fun hu=>k25 hu p9 p10)
   let p12:=fun hu=>k216 hu p11
   let p13:=fun hu=>k335 hu a1
   let p14:=fun hu=>k308 hu a4
   let p15:=fun hu=>k403 p8 p12 hu p13 a2 p14 a5
   let p16:=fun hu=>k359 hu a1
   let p17:=nn (fun hu=>k86 hu p15 p16)
   let p18:=fun hu=>k235 hu p17
   let p19:=nn (fun hu=>k416 hu p18 p12 p8 p13 a2 a4 a5)
   let p20:=fun hu=>k136 hu p19
   let p21:=fun hu=>k230 p19 hu
   let p22:=nn (fun hu=>k67 hu p21 a0)
   let p23:=fun hu=>k196 hu p22
   let p24:=fun hu=>k373 hu
   let p25:=nn (fun hu=>k17 p23 p24 hu)
   let p26:=fun hu=>k134 hu p25
   let p27:=nn (fun hu=>k7 hu p20 p26)
   let p28:=fun hu=>k127 hu p27
   let p29:=fun hu=>k361 hu
   let p30:=nn (fun hu=>k6 p28 p29 hu)
   let p31:=fun hu=>k130 p30 hu
   let p32:=nn (fun hu=>k419 hu p31 p26 p12 p8 p13 a2 a4 a5)
   let p33:=fun hu=>k159 hu p32
   let p34:=nn (fun hu=>k11 p33 hu p31)
   let p35:=fun hu=>k157 p34 hu
   let p36:=fun hu=>k233 p19 hu
   let p37:=nn (fun hu=>k72 hu p36 p13)
   let p38:=fun hu=>k330 p37 hu
   let p39:=nn (fun hu=>k388 p32 p38 hu p26 p13)
   let p40:=fun hu=>k48 p39 hu
   let p41:=fun hu=>k239 hu p39
   let p42:=fun hu=>k381 p35 p40 hu p12 p8 p41 a5
   let p43:=fun hu=>k391 hu p42 p12 p8 a2 p14 a5
   let p44:=fun hu=>k295 p39 hu
   let p45:=nn (fun hu=>k53 p43 p44 hu)
   let p46:=fun hu=>k311 p45 hu
   let p47:=fun hu=>k376 hu p46 p12 p8
   let p48:=fun hu=>k395 hu p47 p42 p8
   let p49:=nn (fun hu=>k49 p48 hu p14)
   let p50:=fun hu=>k405 hu p47 p8 a2 a4
   let p51:=nn (fun hu=>k408 p39 hu p50 p46 p26 p12 p8 p13 a5)
   k304 p49 p51
  have k421:c 5 ≠ 2 → c 2 ≠ 1 → c 50 = 2 → c 27 ≠ 2 → c 52 = 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k373 hu
   let p1:=nn (fun hu=>k420 hu a2 a3 a4 a5 a6)
   let p2:=fun hu=>k197 hu p1
   let p3:=nn (fun hu=>k17 hu p0 p2)
   let p4:=fun hu=>k133 hu p3
   let p5:=nn (fun hu=>k7 p4 hu a0)
   let p6:=fun hu=>k136 p5 hu
   let p7:=fun hu=>k231 hu p1
   let p8:=nn (fun hu=>k27 hu p6 p7)
   let p9:=fun hu=>k235 p8 hu
   let p10:=fun hu=>k359 hu a2
   let p11:=nn (fun hu=>k86 p9 hu p10)
   let p12:=fun hu=>k355 p11 hu
   let p13:=fun hu=>k329 p1 hu
   let p14:=nn (fun hu=>k88 hu p12 p13)
   let p15:=fun hu=>k186 hu p14
   let p16:=fun hu=>k191 hu a5
   let p17:=nn (fun hu=>k15 p15 hu p16)
   let p18:=fun hu=>k335 hu a2
   let p19:=nn (fun hu=>k415 a0 p6 a6 hu a1 p18 a3 a5)
   let p20:=fun hu=>k216 p19 hu
   let p21:=fun hu=>k228 hu a4
   let p22:=nn (fun hu=>k25 p20 hu p21)
   let p23:=fun hu=>k225 p22 hu
   let p24:=fun hu=>k341 hu a5
   let p25:=nn (fun hu=>k76 hu p23 p24)
   let p26:=fun hu=>k336 p25 hu
   let p27:=fun hu=>k353 hu a4
   let p28:=nn (fun hu=>k84 p26 hu p27)
   k184 p17 p28
  have k422:c 34 = 0 → c 32 ≠ 1 → c 44 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k255 hu a0
   let p1:=nn (fun hu=>k33 p0 hu a3)
   let p2:=fun hu=>k259 p1 hu
   let p3:=fun hu=>k294 hu a0
   let p4:=nn (fun hu=>k45 p3 a1 hu)
   let p5:=fun hu=>k302 p4 hu
   k79 a2 p2 p5
  have k423:c 17 = 0 → c 5 = 2 → c 49 ≠ 2 → c 19 ≠ 2 → c 48 ≠ 2 → c 42 ≠ 2 → c 52 = 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k216 a0 hu
   let p1:=fun hu=>k228 hu a6
   let p2:=nn (fun hu=>k25 p0 hu p1)
   let p3:=fun hu=>k225 p2 hu
   let p4:=fun hu=>k341 hu a7
   let p5:=nn (fun hu=>k76 hu p3 p4)
   let p6:=fun hu=>k336 p5 hu
   let p7:=fun hu=>k353 hu a6
   let p8:=nn (fun hu=>k84 p6 hu p7)
   let p9:=fun hu=>k184 hu p8
   let p10:=fun hu=>k191 hu a7
   let p11:=nn (fun hu=>k15 hu p9 p10)
   let p12:=fun hu=>k186 p11 hu
   let p13:=nn (fun hu=>k88 p12 hu a2)
   let p14:=fun hu=>k355 hu p13
   let p15:=nn (fun hu=>k86 hu p14 a4)
   let p16:=fun hu=>k235 hu p15
   let p17:=nn (fun hu=>k27 p16 hu a3)
   let p18:=fun hu=>k233 p17 hu
   let p19:=nn (fun hu=>k72 hu p18 a5)
   let p20:=fun hu=>k291 hu p19
   let p21:=fun hu=>k140 a1 hu
   let p22:=nn (fun hu=>k43 p20 hu p21)
   let p23:=fun hu=>k289 p22 hu
   let p24:=fun hu=>k330 p19 hu
   let p25:=fun hu=>k422 hu p23 p24 a8
   let p26:=fun hu=>k102 hu a0
   let p27:=fun hu=>k365 hu
   let p28:=fun hu=>k222 p2 hu
   let p29:=nn (fun hu=>k31 p27 p28 hu)
   let p30:=fun hu=>k106 hu p29
   let p31:=nn (fun hu=>k2 p26 hu p30)
   let p32:=fun hu=>k108 p31 hu
   let p33:=nn (fun hu=>k53 p25 p32 hu)
   let p34:=fun hu=>k296 hu p33
   let p35:=nn (fun hu=>k45 hu p23 p34)
   let p36:=fun hu=>k297 p35 hu
   let p37:=fun hu=>k219 a0 hu
   let p38:=fun hu=>k311 p33 hu
   let p39:=nn (fun hu=>k60 p37 hu p38)
   let p40:=fun hu=>k322 p39 hu
   let p41:=fun hu=>k361 hu
   let p42:=fun hu=>k128 hu a1
   let p43:=nn (fun hu=>k6 hu p41 p42)
   let p44:=fun hu=>k129 p43 hu
   let p45:=fun hu=>k157 hu p22
   let p46:=nn (fun hu=>k11 p44 p45 hu)
   let p47:=fun hu=>k161 p46 hu
   k68 p36 p40 p47
  have k424:c 2 ≠ 1 → c 50 = 2 → c 27 ≠ 2 → c 52 = 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k421 hu a0 a1 a2 a3 a4 a5)
   let p1:=nn (fun hu=>k420 hu a1 a2 a3 a4 a5)
   let p2:=fun hu=>k329 p1 hu
   let p3:=fun hu=>k137 p0 hu
   let p4:=fun hu=>k359 hu a1
   let p5:=fun hu=>k335 hu a1
   let p6:=fun hu=>k423 hu p0 p2 p3 p4 p5 a3 a4 a5
   let p7:=fun hu=>k308 hu a4
   let p8:=fun hu=>k403 a0 p6 hu p5 a2 p7 a5
   let p9:=nn (fun hu=>k86 hu p8 p4)
   let p10:=fun hu=>k354 p9 hu
   let p11:=nn (fun hu=>k88 p10 hu p2)
   let p12:=fun hu=>k187 hu p11
   let p13:=fun hu=>k191 hu a4
   let p14:=nn (fun hu=>k15 hu p12 p13)
   let p15:=fun hu=>k183 p14 hu
   let p16:=fun hu=>k353 hu a3
   let p17:=nn (fun hu=>k84 p15 hu p16)
   let p18:=fun hu=>k337 hu p17
   let p19:=fun hu=>k341 hu a4
   let p20:=nn (fun hu=>k76 hu p18 p19)
   let p21:=fun hu=>k224 hu p20
   let p22:=fun hu=>k228 hu a3
   let p23:=nn (fun hu=>k25 p21 hu p22)
   let p24:=fun hu=>k217 hu p23
   let p25:=fun hu=>k124 hu p20
   let p26:=nn (fun hu=>k4 p25 a0 hu)
   let p27:=fun hu=>k117 p26 hu
   k23 p6 p24 p27
  have k425:c 41 = 1 → c 8 ≠ 2 → c 37 ≠ 2 → c 46 ≠ 0 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k316 hu a0
   let p2:=fun hu=>k322 hu a0
   let p3:=nn (fun hu=>k60 hu p2 a2)
   let p4:=fun hu=>k318 p3 hu
   let p5:=nn (fun hu=>k63 p4 a4 hu)
   let p6:=fun hu=>k314 hu p5
   let p7:=nn (fun hu=>k57 hu p1 p6)
   let p8:=fun hu=>k165 hu p7
   let p9:=nn (fun hu=>k13 p8 hu a1)
   let p10:=fun hu=>k162 p9 hu
   let p11:=fun hu=>k263 hu p7
   let p12:=fun hu=>k326 p5 hu
   let p13:=nn (fun hu=>k83 a3 hu p12)
   let p14:=fun hu=>k267 hu p13
   let p15:=nn (fun hu=>k34 p11 p14 hu)
   let p16:=fun hu=>k169 hu p15
   k14 p0 p10 p16
  have k426:c 50 = 2 → c 27 ≠ 2 → c 52 = 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k424 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k125 p0 hu
   let p2:=fun hu=>k341 hu a3
   let p3:=nn (fun hu=>k76 hu p1 p2)
   let p4:=fun hu=>k336 p3 hu
   let p5:=fun hu=>k353 hu a2
   let p6:=nn (fun hu=>k84 p4 hu p5)
   let p7:=fun hu=>k184 hu p6
   let p8:=fun hu=>k191 hu a3
   let p9:=nn (fun hu=>k15 hu p7 p8)
   let p10:=fun hu=>k186 p9 hu
   let p11:=nn (fun hu=>k420 hu a0 a1 a2 a3 a4)
   let p12:=fun hu=>k329 p11 hu
   let p13:=nn (fun hu=>k88 p10 hu p12)
   let p14:=fun hu=>k355 hu p13
   let p15:=fun hu=>k359 hu a0
   let p16:=nn (fun hu=>k86 hu p14 p15)
   let p17:=fun hu=>k235 hu p16
   let p18:=fun hu=>k231 hu p11
   let p19:=nn (fun hu=>k27 p17 hu p18)
   let p20:=fun hu=>k233 p19 hu
   let p21:=fun hu=>k335 hu a0
   let p22:=nn (fun hu=>k72 hu p20 p21)
   let p23:=fun hu=>k291 hu p22
   let p24:=fun hu=>k373 hu
   let p25:=fun hu=>k197 hu p11
   let p26:=nn (fun hu=>k17 hu p24 p25)
   let p27:=fun hu=>k133 hu p26
   let p28:=fun hu=>k136 hu p19
   let p29:=nn (fun hu=>k7 p27 p28 hu)
   let p30:=fun hu=>k140 p29 hu
   let p31:=nn (fun hu=>k43 p23 hu p30)
   let p32:=fun hu=>k289 p31 hu
   let p33:=fun hu=>k330 p22 hu
   let p34:=fun hu=>k422 hu p32 p33 a4
   let p35:=fun hu=>k361 hu
   let p36:=fun hu=>k128 hu p29
   let p37:=nn (fun hu=>k6 hu p35 p36)
   let p38:=fun hu=>k129 p37 hu
   let p39:=fun hu=>k157 hu p31
   let p40:=nn (fun hu=>k11 p38 p39 hu)
   let p41:=fun hu=>k155 p40 hu
   let p42:=fun hu=>k423 hu p29 p12 p18 p15 p21 a2 a3 a4
   let p43:=fun hu=>k116 p0 hu
   let p44:=nn (fun hu=>k23 p42 p43 hu)
   let p45:=fun hu=>k221 p44 hu
   let p46:=fun hu=>k119 p0 hu
   let p47:=fun hu=>k308 hu a3
   let p48:=nn (fun hu=>k49 hu p46 p47)
   let p49:=fun hu=>k303 p48 hu
   let p50:=fun hu=>k122 p0 hu
   let p51:=fun hu=>k425 hu p41 p45 p49 p50
   let p52:=fun hu=>k161 p40 hu
   let p53:=nn (fun hu=>k68 hu p51 p52)
   let p54:=fun hu=>k321 hu p53
   let p55:=nn (fun hu=>k60 p54 hu p45)
   let p56:=fun hu=>k310 hu p55
   let p57:=fun hu=>k297 hu p53
   let p58:=nn (fun hu=>k45 p57 p32 hu)
   let p59:=fun hu=>k296 p58 hu
   k53 p34 p56 p59
  have k427:c 48 = 0 → c 42 ≠ 2 → c 34 ≠ 1 → c 32 ≠ 0 → c 30 ≠ 2 → c 19 ≠ 2 → c 50 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k235 hu a0
   let p1:=nn (fun hu=>k27 p0 hu a5)
   let p2:=fun hu=>k233 p1 hu
   let p3:=nn (fun hu=>k72 hu p2 a1)
   let p4:=fun hu=>k291 hu p3
   let p5:=nn (fun hu=>k43 p4 hu a4)
   let p6:=fun hu=>k289 p5 hu
   let p7:=fun hu=>k357 a0 hu
   let p8:=nn (fun hu=>k91 p7 hu a6)
   let p9:=fun hu=>k278 hu p8
   let p10:=nn (fun hu=>k36 hu p9 a7)
   let p11:=fun hu=>k272 p10 hu
   let p12:=nn (fun hu=>k53 p11 a2 hu)
   let p13:=fun hu=>k296 hu p12
   k45 a3 p6 p13
  have k428:c 42 ≠ 2 → c 34 ≠ 1 → c 32 ≠ 0 → c 30 ≠ 2 → c 15 ≠ 0 → c 48 ≠ 1 → c 19 ≠ 2 → c 50 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k427 hu a0 a1 a2 a3 a6 a7 a8
   let p1:=nn (fun hu=>k86 p0 a5 hu)
   let p2:=fun hu=>k209 hu p1
   let p3:=nn (fun hu=>k18 a4 hu p2)
   let p4:=fun hu=>k202 p3 hu
   let p5:=nn (fun hu=>k36 hu p4 a8)
   let p6:=fun hu=>k277 p5 hu
   let p7:=nn (fun hu=>k91 p6 hu a7)
   let p8:=fun hu=>k334 hu p7
   let p9:=nn (fun hu=>k72 hu p8 a0)
   let p10:=fun hu=>k291 hu p9
   let p11:=fun hu=>k272 p5 hu
   let p12:=nn (fun hu=>k53 p11 a1 hu)
   let p13:=fun hu=>k296 hu p12
   let p14:=nn (fun hu=>k45 a2 hu p13)
   let p15:=fun hu=>k289 hu p14
   k43 p10 p15 a3
  have k429:c 27 = 0 → c 44 ≠ 2 → c 34 ≠ 1 → c 32 ≠ 0 → c 50 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k277 a0 hu
   let p1:=nn (fun hu=>k91 p0 hu a4)
   let p2:=fun hu=>k346 hu p1
   let p3:=nn (fun hu=>k82 hu p2 a5)
   let p4:=fun hu=>k342 hu p3
   let p5:=fun hu=>k272 a0 hu
   let p6:=nn (fun hu=>k53 p5 a2 hu)
   let p7:=fun hu=>k296 hu p6
   let p8:=nn (fun hu=>k45 a3 hu p7)
   let p9:=fun hu=>k301 p8 hu
   k79 p4 p9 a1
  have k430:c 27 = 1 → c 15 ≠ 0 → c 48 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k278 a0 hu
   let p1:=nn (fun hu=>k91 hu p0 a3)
   let p2:=fun hu=>k357 hu p1
   let p3:=fun hu=>k202 hu a0
   let p4:=nn (fun hu=>k18 a1 p3 hu)
   let p5:=fun hu=>k209 p4 hu
   k86 p2 a2 p5
  have k431:c 41 = 0 → c 37 ≠ 2 → c 15 ≠ 0 → c 5 ≠ 0 → c 48 ≠ 1 → c 19 ≠ 2 → c 50 ≠ 2 → c 27 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k430 hu a2 a4 a6
   let p1:=nn (fun hu=>k36 hu p0 a7)
   let p2:=fun hu=>k321 hu a0
   let p3:=nn (fun hu=>k60 p2 hu a1)
   let p4:=fun hu=>k310 hu p3
   let p5:=fun hu=>k297 hu a0
   let p6:=nn (fun hu=>k429 p1 hu p4 p5 a6 a8)
   let p7:=fun hu=>k332 hu p6
   let p8:=nn (fun hu=>k428 p7 p4 p5 hu a2 a4 a5 a6 a7)
   let p9:=fun hu=>k140 hu p8
   let p10:=nn (fun hu=>k7 a3 hu p9)
   let p11:=fun hu=>k277 p1 hu
   let p12:=nn (fun hu=>k91 p11 hu a6)
   let p13:=fun hu=>k334 hu p12
   let p14:=nn (fun hu=>k72 hu p13 p7)
   let p15:=fun hu=>k232 hu p14
   let p16:=nn (fun hu=>k27 p15 hu a5)
   k136 p10 p16
  have k432:c 42 = 0 → c 7 ≠ 2 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k373 hu
   let p2:=fun hu=>k197 hu a2
   let p3:=nn (fun hu=>k17 hu p1 p2)
   let p4:=fun hu=>k133 hu p3
   let p5:=fun hu=>k232 hu a0
   let p6:=fun hu=>k231 hu a2
   let p7:=nn (fun hu=>k27 p5 hu p6)
   let p8:=fun hu=>k136 hu p7
   let p9:=nn (fun hu=>k7 p4 p8 hu)
   let p10:=fun hu=>k128 hu p9
   let p11:=nn (fun hu=>k6 hu p0 p10)
   let p12:=fun hu=>k129 p11 hu
   let p13:=fun hu=>k291 hu a0
   let p14:=fun hu=>k140 p9 hu
   let p15:=nn (fun hu=>k43 p13 hu p14)
   let p16:=fun hu=>k157 hu p15
   k11 p12 p16 a1
  have k433:c 37 = 1 → c 41 ≠ 0 → c 27 = 0 → c 40 = 2 → c 50 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k322 a0 hu
   let p1:=nn (fun hu=>k68 a1 p0 hu)
   let p2:=fun hu=>k161 hu p1
   let p3:=fun hu=>k432 hu p2 a3
   let p4:=fun hu=>k277 a2 hu
   let p5:=nn (fun hu=>k91 p4 hu a4)
   let p6:=fun hu=>k334 hu p5
   let p7:=nn (fun hu=>k72 p3 p6 hu)
   let p8:=fun hu=>k332 p7 hu
   let p9:=fun hu=>k310 hu a0
   let p10:=nn (fun hu=>k429 a2 p8 p9 hu a4 a5)
   let p11:=fun hu=>k288 hu p10
   let p12:=fun hu=>k293 hu p7
   let p13:=nn (fun hu=>k43 p11 hu p12)
   let p14:=fun hu=>k157 hu p13
   let p15:=nn (fun hu=>k11 hu p14 p2)
   let p16:=fun hu=>k129 hu p15
   let p17:=fun hu=>k361 hu
   let p18:=fun hu=>k373 hu
   let p19:=fun hu=>k197 hu a3
   let p20:=nn (fun hu=>k17 hu p18 p19)
   let p21:=fun hu=>k133 hu p20
   let p22:=fun hu=>k139 hu p13
   let p23:=nn (fun hu=>k7 p21 p22 hu)
   let p24:=fun hu=>k128 hu p23
   k6 p16 p17 p24
  have k434:c 7 = 1 → c 32 ≠ 1 → c 30 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=nn (fun hu=>k43 hu p0 a2)
   let p2:=fun hu=>k288 p1 hu
   let p3:=fun hu=>k160 a0 hu
   let p4:=nn (fun hu=>k68 a3 p3 hu)
   let p5:=fun hu=>k299 hu p4
   k45 p2 a1 p5
  have k435:c 7 = 2 → c 41 ≠ 0 → c 37 ≠ 2 → c 46 ≠ 0 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k155 a0 hu
   let p1:=fun hu=>k425 hu p0 a2 a3 a4
   let p2:=fun hu=>k161 a0 hu
   k68 a1 p1 p2
  have k436:c 42 = 2 → c 7 ≠ 2 → c 41 ≠ 0 → c 44 ≠ 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k332 a0 hu
   let p1:=nn (fun hu=>k79 a3 hu p0)
   let p2:=fun hu=>k301 hu p1
   let p3:=fun hu=>k293 hu a0
   let p4:=fun hu=>k434 hu p2 p3 a2
   let p5:=nn (fun hu=>k11 hu p4 a1)
   let p6:=fun hu=>k156 p5 hu
   let p7:=nn (fun hu=>k43 p6 hu p3)
   let p8:=fun hu=>k139 hu p7
   let p9:=fun hu=>k129 hu p5
   let p10:=fun hu=>k361 hu
   let p11:=nn (fun hu=>k6 p9 p10 hu)
   let p12:=fun hu=>k128 p11 hu
   k7 a4 p8 p12
  have k437:c 37 ≠ 2 → c 15 ≠ 0 → c 48 ≠ 1 → c 40 = 2 → c 46 ≠ 0 → c 39 ≠ 1 → c 50 ≠ 2 → c 27 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k197 hu a3
   let p2:=nn (fun hu=>k17 hu p0 p1)
   let p3:=fun hu=>k133 hu p2
   let p4:=fun hu=>k231 hu a3
   let p5:=fun hu=>k431 hu a0 a1 p3 a2 p4 a6 a7 a8
   let p6:=fun hu=>k435 hu p5 a0 a4 a5
   let p7:=fun hu=>k432 hu p6 a3
   let p8:=fun hu=>k430 hu a1 a2 a6
   let p9:=nn (fun hu=>k36 hu p8 a7)
   let p10:=fun hu=>k277 p9 hu
   let p11:=nn (fun hu=>k91 p10 hu a6)
   let p12:=fun hu=>k334 hu p11
   let p13:=nn (fun hu=>k72 p7 p12 hu)
   let p14:=fun hu=>k346 hu p11
   let p15:=nn (fun hu=>k82 hu p14 a8)
   let p16:=fun hu=>k342 hu p15
   k436 p13 p6 p5 p16 p3
  have k438:c 2 = 1 → c 50 ≠ 2 → c 27 ≠ 2 → c 52 = 2 → c 53 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=fun hu=>k125 a0 hu
   let p2:=fun hu=>k341 hu a4
   let p3:=nn (fun hu=>k76 hu p1 p2)
   let p4:=fun hu=>k336 p3 hu
   let p5:=fun hu=>k353 hu a3
   let p6:=nn (fun hu=>k84 p4 hu p5)
   let p7:=fun hu=>k184 hu p6
   let p8:=fun hu=>k191 hu a4
   let p9:=nn (fun hu=>k15 hu p7 p8)
   let p10:=fun hu=>k186 p9 hu
   let p11:=nn (fun hu=>k404 p6 hu p8)
   let p12:=nn (fun hu=>k374 p11 hu)
   let p13:=fun hu=>k329 p12 hu
   let p14:=nn (fun hu=>k88 p10 hu p13)
   let p15:=fun hu=>k211 hu p14
   let p16:=fun hu=>k215 hu a4
   let p17:=nn (fun hu=>k21 hu p15 p16)
   let p18:=fun hu=>k198 hu p17
   let p19:=fun hu=>k355 hu p14
   let p20:=fun hu=>k119 a0 hu
   let p21:=fun hu=>k308 hu a4
   let p22:=nn (fun hu=>k49 hu p20 p21)
   let p23:=fun hu=>k303 p22 hu
   let p24:=fun hu=>k122 a0 hu
   let p25:=nn (fun hu=>k437 hu p18 p19 p12 p23 p24 a1 a2 a5)
   let p26:=fun hu=>k221 hu p25
   let p27:=nn (fun hu=>k23 hu p0 p26)
   let p28:=fun hu=>k102 hu p27
   let p29:=fun hu=>k430 hu p18 p19 a1
   let p30:=nn (fun hu=>k36 hu p29 a2)
   let p31:=fun hu=>k272 p30 hu
   let p32:=fun hu=>k311 hu p25
   let p33:=nn (fun hu=>k53 p31 hu p32)
   let p34:=fun hu=>k108 hu p33
   let p35:=fun hu=>k365 hu
   let p36:=fun hu=>k224 hu p3
   let p37:=fun hu=>k228 hu a3
   let p38:=nn (fun hu=>k25 p36 hu p37)
   let p39:=fun hu=>k222 p38 hu
   let p40:=nn (fun hu=>k31 p35 p39 hu)
   let p41:=fun hu=>k106 hu p40
   k2 p28 p34 p41
  have k439:c 18 = 1 → c 0 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k23 hu p0 a2)
   let p2:=fun hu=>k102 hu p1
   let p3:=fun hu=>k365 hu
   let p4:=fun hu=>k222 a0 hu
   let p5:=nn (fun hu=>k31 p3 p4 hu)
   let p6:=fun hu=>k106 hu p5
   k2 p2 a1 p6
  have k440:c 49 = 0 → c 15 ≠ 0 → c 48 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 hu a0
   let p1:=nn (fun hu=>k21 p0 hu a3)
   let p2:=fun hu=>k199 hu p1
   let p3:=fun hu=>k354 hu a0
   let p4:=nn (fun hu=>k86 p3 a2 hu)
   let p5:=fun hu=>k209 hu p4
   k18 a1 p2 p5
  have k441:c 19 = 1 → c 39 = 0 → c 40 ≠ 2 → c 17 ≠ 0 → c 32 ≠ 1 → c 44 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k136 hu a0
   let p1:=fun hu=>k230 a0 hu
   let p2:=nn (fun hu=>k67 hu p1 a2)
   let p3:=fun hu=>k196 hu p2
   let p4:=fun hu=>k373 hu
   let p5:=nn (fun hu=>k17 p3 p4 hu)
   let p6:=fun hu=>k134 hu p5
   let p7:=nn (fun hu=>k7 hu p0 p6)
   let p8:=fun hu=>k138 p7 hu
   let p9:=fun hu=>k127 hu p7
   let p10:=fun hu=>k361 hu
   let p11:=nn (fun hu=>k6 p9 p10 hu)
   let p12:=fun hu=>k130 p11 hu
   let p13:=nn (fun hu=>k417 a1 hu p12 a3 a6)
   let p14:=fun hu=>k159 hu p13
   let p15:=nn (fun hu=>k11 p14 hu p12)
   let p16:=fun hu=>k157 p15 hu
   let p17:=fun hu=>k297 hu p13
   let p18:=nn (fun hu=>k45 p17 a4 hu)
   let p19:=fun hu=>k290 hu p18
   k43 p8 p16 p19
  have k442:c 19 ≠ 1 → c 19 ≠ 0 → c 17 ≠ 0 → c 2 ≠ 1 → c 27 ≠ 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k27 a1 a0 hu)
   let p1:=fun hu=>k137 hu p0
   let p2:=fun hu=>k234 p0 hu
   k415 p1 a0 a6 a2 a3 p2 a4 a5
  have k443:c 37 = 2 → c 49 ≠ 0 → c 44 ≠ 0 → c 34 ≠ 0 → c 48 ≠ 1 → c 2 ≠ 1 → c 27 ≠ 2 → c 52 = 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k311 hu a0
   let p1:=nn (fun hu=>k53 a3 hu p0)
   let p2:=fun hu=>k108 hu p1
   let p3:=fun hu=>k221 hu a0
   let p4:=fun hu=>k439 hu p2 p3
   let p5:=fun hu=>k228 hu a7
   let p6:=nn (fun hu=>k25 hu p4 p5)
   let p7:=fun hu=>k224 p6 hu
   let p8:=fun hu=>k341 hu a8
   let p9:=nn (fun hu=>k76 p7 hu p8)
   let p10:=fun hu=>k337 p9 hu
   let p11:=fun hu=>k353 hu a7
   let p12:=nn (fun hu=>k84 hu p10 p11)
   let p13:=fun hu=>k183 hu p12
   let p14:=fun hu=>k191 hu a8
   let p15:=nn (fun hu=>k15 p13 hu p14)
   let p16:=fun hu=>k187 p15 hu
   let p17:=nn (fun hu=>k88 a1 p16 hu)
   let p18:=fun hu=>k356 hu p17
   let p19:=nn (fun hu=>k86 hu a4 p18)
   let p20:=fun hu=>k235 hu p19
   let p21:=fun hu=>k216 hu p6
   let p22:=nn (fun hu=>k442 hu p20 p21 a5 a6 a8 a9)
   let p23:=fun hu=>k136 hu p22
   let p24:=fun hu=>k230 p22 hu
   let p25:=fun hu=>k329 hu p17
   let p26:=nn (fun hu=>k67 hu p24 p25)
   let p27:=fun hu=>k196 hu p26
   let p28:=fun hu=>k373 hu
   let p29:=nn (fun hu=>k17 p27 p28 hu)
   let p30:=fun hu=>k134 hu p29
   let p31:=nn (fun hu=>k7 hu p23 p30)
   let p32:=fun hu=>k138 p31 hu
   let p33:=fun hu=>k127 hu p31
   let p34:=fun hu=>k361 hu
   let p35:=nn (fun hu=>k6 p33 p34 hu)
   let p36:=fun hu=>k130 p35 hu
   let p37:=fun hu=>k375 hu p36
   let p38:=fun hu=>k295 hu p1
   let p39:=fun hu=>k441 p22 hu p25 p21 p38 a2 a5
   let p40:=fun hu=>k320 a0 hu
   let p41:=nn (fun hu=>k63 p39 hu p40)
   let p42:=fun hu=>k313 hu p41
   let p43:=fun hu=>k405 hu p39 a5 a6 a8
   let p44:=fun hu=>k410 hu p42 p43
   let p45:=nn (fun hu=>k13 hu p37 p44)
   let p46:=fun hu=>k153 hu p45
   let p47:=nn (fun hu=>k11 p46 hu p36)
   let p48:=fun hu=>k157 p47 hu
   let p49:=nn (fun hu=>k418 p42 p43 hu p36)
   let p50:=fun hu=>k297 hu p49
   let p51:=nn (fun hu=>k45 p50 p38 hu)
   let p52:=fun hu=>k290 hu p51
   k43 p32 p48 p52
  have k444:c 35 = 1 → c 25 ≠ 2 → c 39 ≠ 0 → c 2 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k313 a0 hu
   let p1:=nn (fun hu=>k63 a2 p0 hu)
   let p2:=fun hu=>k326 p1 hu
   let p3:=fun hu=>k395 hu a2 p2 a3
   let p4:=nn (fun hu=>k49 p3 hu a4)
   let p5:=fun hu=>k264 hu a0
   let p6:=nn (fun hu=>k34 hu p5 a1)
   let p7:=fun hu=>k266 p6 hu
   let p8:=nn (fun hu=>k83 p7 hu p2)
   k304 p4 p8
  have k445:c 49 = 2 → c 5 ≠ 0 → c 17 ≠ 0 → c 48 ≠ 1 → c 2 ≠ 1 → c 27 ≠ 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k356 hu a0
   let p1:=nn (fun hu=>k86 hu a3 p0)
   let p2:=fun hu=>k235 hu p1
   let p3:=nn (fun hu=>k442 hu p2 a2 a4 a5 a6 a7)
   let p4:=fun hu=>k230 p3 hu
   let p5:=fun hu=>k329 hu a0
   let p6:=nn (fun hu=>k67 hu p4 p5)
   let p7:=fun hu=>k196 hu p6
   let p8:=fun hu=>k373 hu
   let p9:=fun hu=>k136 hu p3
   let p10:=nn (fun hu=>k7 a1 p9 hu)
   let p11:=fun hu=>k134 p10 hu
   k17 p7 p8 p11
  have k446:c 17 ≠ 0 → c 37 ≠ 2 → c 49 ≠ 0 → c 48 ≠ 1 → c 2 ≠ 1 → c 27 ≠ 2 → c 52 = 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k376 hu a1 a0 a4
   let p2:=fun hu=>k405 hu p1 a4 a5 a7
   let p3:=fun hu=>k308 hu a7
   let p4:=fun hu=>k444 hu p2 p1 a4 p3
   let p5:=fun hu=>k410 hu p4 p2
   let p6:=nn (fun hu=>k396 hu p5 p4 p1 a1)
   let p7:=fun hu=>k69 hu p6
   let p8:=nn (fun hu=>k418 p4 p2 p7 hu)
   let p9:=fun hu=>k130 hu p8
   let p10:=nn (fun hu=>k6 hu p0 p9)
   let p11:=fun hu=>k127 p10 hu
   let p12:=fun hu=>k445 hu p11 a0 a3 a4 a5 a7 a8
   let p13:=nn (fun hu=>k88 a2 hu p12)
   let p14:=fun hu=>k187 hu p13
   let p15:=fun hu=>k191 hu a7
   let p16:=nn (fun hu=>k15 hu p14 p15)
   let p17:=fun hu=>k183 p16 hu
   let p18:=fun hu=>k353 hu a6
   let p19:=nn (fun hu=>k84 p17 hu p18)
   let p20:=fun hu=>k337 hu p19
   let p21:=fun hu=>k341 hu a7
   let p22:=nn (fun hu=>k76 hu p20 p21)
   let p23:=fun hu=>k224 hu p22
   let p24:=fun hu=>k228 hu a6
   let p25:=nn (fun hu=>k25 p23 hu p24)
   let p26:=fun hu=>k217 hu p25
   let p27:=fun hu=>k124 hu p22
   let p28:=nn (fun hu=>k4 p27 a4 hu)
   let p29:=fun hu=>k117 p28 hu
   k23 a0 p26 p29
  have k447:c 15 ≠ 0 → c 48 ≠ 1 → c 27 ≠ 2 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k215 hu a4
   let p1:=fun hu=>k440 hu a0 a1 p0
   let p2:=fun hu=>k262 hu a5
   let p3:=fun hu=>k426 hu a2 a3 a4 p2
   let p4:=fun hu=>k430 hu a0 a1 p3
   let p5:=nn (fun hu=>k36 hu p4 a2)
   let p6:=fun hu=>k277 p5 hu
   let p7:=nn (fun hu=>k91 p6 hu p3)
   let p8:=fun hu=>k346 hu p7
   let p9:=fun hu=>k351 hu a5
   let p10:=nn (fun hu=>k82 hu p8 p9)
   let p11:=fun hu=>k342 hu p10
   let p12:=fun hu=>k272 p5 hu
   let p13:=fun hu=>k438 hu p3 a2 a3 a4 p9
   let p14:=fun hu=>k443 hu p1 p11 p12 a1 p13 a2 a3 a4 p2
   let p15:=nn (fun hu=>k446 hu p14 p1 a1 p13 a2 a3 a4 p2)
   let p16:=fun hu=>k216 p15 hu
   let p17:=fun hu=>k228 hu a3
   let p18:=nn (fun hu=>k25 p16 hu p17)
   let p19:=fun hu=>k225 p18 hu
   let p20:=fun hu=>k341 hu a4
   let p21:=nn (fun hu=>k76 hu p19 p20)
   let p22:=fun hu=>k336 p21 hu
   let p23:=fun hu=>k353 hu a3
   let p24:=nn (fun hu=>k84 p22 hu p23)
   let p25:=fun hu=>k219 p15 hu
   let p26:=nn (fun hu=>k60 p25 hu p14)
   let p27:=fun hu=>k319 p26 hu
   let p28:=fun hu=>k115 hu p15
   let p29:=nn (fun hu=>k4 p28 p13 hu)
   let p30:=fun hu=>k123 p29 hu
   let p31:=nn (fun hu=>k63 hu p27 p30)
   let p32:=fun hu=>k324 p31 hu
   let p33:=fun hu=>k437 p14 a0 a1 hu p32 p27 p3 a2 p9
   let p34:=fun hu=>k374 hu p33
   let p35:=fun hu=>k191 hu a4
   k404 p24 p34 p35
  have k448:c 39 = 0 → c 17 ≠ 0 → c 34 ≠ 1 → c 2 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k65 a0 hu
   let p1:=fun hu=>k383 hu p0 a1 a3 a4
   let p2:=nn (fun hu=>k53 p1 a2 hu)
   let p3:=nn (fun hu=>k376 a0 hu a1 a3)
   k311 p2 p3
  have k449:c 37 = 2 → c 17 ≠ 0 → c 34 ≠ 1 → c 2 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k320 a0 hu
   let p1:=fun hu=>k383 hu p0 a1 a3 a4
   let p2:=fun hu=>k311 hu a0
   k53 p1 a2 p2
  have k450:c 48 ≠ 1 → c 27 ≠ 2 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k447 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k201 p0 hu
   let p2:=nn (fun hu=>k36 p1 hu a1)
   let p3:=fun hu=>k278 p2 hu
   let p4:=fun hu=>k262 hu a4
   let p5:=fun hu=>k426 hu a1 a2 a3 p4
   let p6:=nn (fun hu=>k91 hu p3 p5)
   let p7:=fun hu=>k333 hu p6
   let p8:=fun hu=>k198 p0 hu
   let p9:=fun hu=>k215 hu a3
   let p10:=nn (fun hu=>k21 p8 hu p9)
   let p11:=fun hu=>k211 p10 hu
   let p12:=fun hu=>k207 p0 hu
   let p13:=nn (fun hu=>k86 p12 a0 hu)
   let p14:=fun hu=>k356 p13 hu
   let p15:=nn (fun hu=>k88 hu p11 p14)
   let p16:=fun hu=>k186 hu p15
   let p17:=fun hu=>k191 hu a3
   let p18:=nn (fun hu=>k15 p16 hu p17)
   let p19:=fun hu=>k184 p18 hu
   let p20:=fun hu=>k353 hu a2
   let p21:=nn (fun hu=>k84 hu p19 p20)
   let p22:=fun hu=>k336 hu p21
   let p23:=fun hu=>k341 hu a3
   let p24:=nn (fun hu=>k76 p22 hu p23)
   let p25:=fun hu=>k225 hu p24
   let p26:=fun hu=>k228 hu a2
   let p27:=nn (fun hu=>k25 hu p25 p26)
   let p28:=fun hu=>k216 hu p27
   let p29:=fun hu=>k273 p2 hu
   let p30:=fun hu=>k351 hu a4
   let p31:=fun hu=>k438 hu p5 a1 a2 a3 p30
   let p32:=fun hu=>k448 hu p28 p29 p31 p4
   let p33:=fun hu=>k19 p0 hu
   let p34:=fun hu=>k394 hu p33 a1
   let p35:=fun hu=>k308 hu a3
   let p36:=fun hu=>k401 hu p32 p31 p34 p35
   let p37:=fun hu=>k444 hu p36 p32 p31 p35
   let p38:=fun hu=>k410 hu p37 p36
   let p39:=fun hu=>k449 hu p28 p29 p31 p4
   let p40:=nn (fun hu=>k396 hu p38 p37 p32 p39)
   let p41:=fun hu=>k298 hu p40
   let p42:=fun hu=>k322 hu p40
   let p43:=nn (fun hu=>k60 hu p42 p39)
   let p44:=fun hu=>k309 hu p43
   let p45:=nn (fun hu=>k53 p44 p29 hu)
   let p46:=fun hu=>k296 hu p45
   let p47:=nn (fun hu=>k45 hu p41 p46)
   let p48:=fun hu=>k288 hu p47
   let p49:=fun hu=>k69 hu p40
   let p50:=nn (fun hu=>k418 p37 p36 p49 hu)
   let p51:=fun hu=>k158 p50 hu
   let p52:=nn (fun hu=>k43 p48 hu p51)
   let p53:=fun hu=>k292 p52 hu
   let p54:=fun hu=>k300 p47 hu
   let p55:=fun hu=>k345 hu p6
   let p56:=nn (fun hu=>k82 p55 hu p30)
   let p57:=fun hu=>k343 hu p56
   let p58:=nn (fun hu=>k79 p54 p57 hu)
   let p59:=fun hu=>k332 hu p58
   k72 p7 p53 p59
  have k451:c 17 ≠ 0 → c 44 ≠ 1 → c 34 ≠ 1 → c 48 = 1 → c 2 ≠ 1 → c 27 ≠ 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k448 hu a0 a2 a4 a7
   let p1:=fun hu=>k208 hu a3
   let p2:=fun hu=>k394 hu p1 a5
   let p3:=fun hu=>k308 hu a6
   let p4:=fun hu=>k401 hu p0 a4 p2 p3
   let p5:=fun hu=>k444 hu p4 p0 a4 p3
   let p6:=fun hu=>k410 hu p5 p4
   let p7:=fun hu=>k449 hu a0 a2 a4 a7
   let p8:=nn (fun hu=>k396 hu p6 p5 p0 p7)
   let p9:=fun hu=>k322 hu p8
   let p10:=nn (fun hu=>k60 hu p9 p7)
   let p11:=fun hu=>k309 hu p10
   let p12:=nn (fun hu=>k403 a4 a0 a3 hu a5 p3 a7)
   let p13:=fun hu=>k332 p12 hu
   let p14:=nn (fun hu=>k79 hu a1 p13)
   let p15:=fun hu=>k300 hu p14
   let p16:=fun hu=>k298 hu p8
   let p17:=nn (fun hu=>k45 p15 p16 hu)
   let p18:=fun hu=>k296 p17 hu
   k53 p11 a2 p18
  have k452:c 27 ≠ 2 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k450 hu a0 a1 a2 a3)
   let p1:=fun hu=>k358 p0 hu
   let p2:=fun hu=>k262 hu a3
   let p3:=fun hu=>k426 hu a0 a1 a2 p2
   let p4:=nn (fun hu=>k91 hu p1 p3)
   let p5:=fun hu=>k345 hu p4
   let p6:=fun hu=>k351 hu a3
   let p7:=nn (fun hu=>k82 p5 hu p6)
   let p8:=fun hu=>k343 hu p7
   let p9:=fun hu=>k277 hu p4
   let p10:=nn (fun hu=>k36 p9 hu a0)
   let p11:=fun hu=>k273 p10 hu
   let p12:=fun hu=>k438 hu p3 a0 a1 a2 p6
   let p13:=nn (fun hu=>k451 hu p8 p11 p0 p12 a0 a2 p2)
   let p14:=fun hu=>k216 p13 hu
   let p15:=fun hu=>k228 hu a1
   let p16:=nn (fun hu=>k25 p14 hu p15)
   let p17:=fun hu=>k225 p16 hu
   let p18:=fun hu=>k341 hu a2
   let p19:=nn (fun hu=>k76 hu p17 p18)
   let p20:=fun hu=>k336 p19 hu
   let p21:=fun hu=>k353 hu a1
   let p22:=nn (fun hu=>k84 p20 hu p21)
   let p23:=fun hu=>k191 hu a2
   let p24:=nn (fun hu=>k404 p22 hu p23)
   let p25:=nn (fun hu=>k374 p24 hu)
   let p26:=fun hu=>k184 hu p22
   let p27:=nn (fun hu=>k15 hu p26 p23)
   let p28:=fun hu=>k186 p27 hu
   let p29:=fun hu=>k355 p0 hu
   let p30:=nn (fun hu=>k88 p28 p29 hu)
   k329 p25 p30
  have k453:c 17 = 0 → c 42 ≠ 1 → c 44 ≠ 0 → c 34 ≠ 2 → c 47 ≠ 2 → c 18 ≠ 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k216 a0 hu
   let p1:=nn (fun hu=>k25 p0 hu a5)
   let p2:=fun hu=>k24 a0 hu
   let p3:=nn (fun hu=>k439 p1 hu p2)
   let p4:=fun hu=>k108 p3 hu
   let p5:=nn (fun hu=>k53 hu p4 a3)
   let p6:=fun hu=>k255 hu p5
   let p7:=nn (fun hu=>k33 p6 hu a7)
   let p8:=fun hu=>k259 p7 hu
   let p9:=nn (fun hu=>k79 a2 p8 hu)
   let p10:=fun hu=>k332 hu p9
   let p11:=nn (fun hu=>k72 hu a1 p10)
   let p12:=fun hu=>k225 p1 hu
   let p13:=fun hu=>k341 hu a6
   let p14:=nn (fun hu=>k76 hu p12 p13)
   let p15:=fun hu=>k336 p14 hu
   let p16:=nn (fun hu=>k84 p15 hu a4)
   let p17:=fun hu=>k191 hu a6
   let p18:=nn (fun hu=>k404 p16 hu p17)
   let p19:=nn (fun hu=>k374 p18 hu)
   let p20:=nn (fun hu=>k432 p11 hu p19)
   let p21:=fun hu=>k291 hu p11
   let p22:=nn (fun hu=>k422 p5 hu a2 a7)
   let p23:=fun hu=>k289 hu p22
   let p24:=nn (fun hu=>k43 p21 p23 hu)
   k158 p20 p24
  have k454:c 34 ≠ 1 → c 17 ≠ 0 → c 48 ≠ 1 → c 42 ≠ 1 → c 44 ≠ 0 → c 34 ≠ 2 → c 15 ≠ 2 → c 47 ≠ 2 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k53 hu a0 a5)
   let p1:=fun hu=>k255 hu p0
   let p2:=nn (fun hu=>k33 p1 hu a9)
   let p3:=fun hu=>k259 p2 hu
   let p4:=nn (fun hu=>k79 a4 p3 hu)
   let p5:=fun hu=>k332 hu p4
   let p6:=nn (fun hu=>k72 hu a3 p5)
   let p7:=fun hu=>k291 hu p6
   let p8:=nn (fun hu=>k422 p0 hu a4 a9)
   let p9:=fun hu=>k289 hu p8
   let p10:=nn (fun hu=>k43 p7 p9 hu)
   let p11:=fun hu=>k158 hu p10
   let p12:=fun hu=>k432 p6 p11 hu
   let p13:=fun hu=>k374 hu p12
   let p14:=fun hu=>k191 hu a8
   let p15:=fun hu=>k404 hu p13 p14
   let p16:=nn (fun hu=>k84 hu p15 a7)
   let p17:=fun hu=>k183 hu p16
   let p18:=nn (fun hu=>k15 p17 hu p14)
   let p19:=fun hu=>k187 p18 hu
   let p20:=nn (fun hu=>k380 p0 hu a9)
   let p21:=fun hu=>k103 p20 hu
   let p22:=nn (fun hu=>k23 a1 p21 hu)
   let p23:=fun hu=>k221 p22 hu
   let p24:=fun hu=>k336 hu p16
   let p25:=fun hu=>k341 hu a8
   let p26:=nn (fun hu=>k76 p24 hu p25)
   let p27:=fun hu=>k125 hu p26
   let p28:=fun hu=>k376 hu p23 a1 p27
   let p29:=fun hu=>k48 p8 hu
   let p30:=fun hu=>k239 hu p8
   let p31:=fun hu=>k381 p9 p29 hu a1 p27 p30 a9
   let p32:=fun hu=>k395 hu p28 p31 p27
   let p33:=fun hu=>k308 hu a8
   let p34:=nn (fun hu=>k49 p32 hu p33)
   let p35:=fun hu=>k151 hu p34
   let p36:=fun hu=>k304 p34 hu
   let p37:=fun hu=>k140 hu p10
   let p38:=nn (fun hu=>k408 p8 p36 hu p23 p37 a1 p27 p5 a9)
   let p39:=nn (fun hu=>k401 p38 p28 p27 hu p33)
   let p40:=fun hu=>k149 hu p39
   let p41:=nn (fun hu=>k9 hu p35 p40)
   let p42:=fun hu=>k141 p41 hu
   let p43:=fun hu=>k215 hu a8
   let p44:=nn (fun hu=>k21 p42 hu p43)
   let p45:=fun hu=>k199 hu p44
   let p46:=nn (fun hu=>k18 hu p45 a6)
   let p47:=fun hu=>k207 p46 hu
   let p48:=nn (fun hu=>k86 p47 a2 hu)
   let p49:=fun hu=>k356 p48 hu
   let p50:=nn (fun hu=>k88 hu p19 p49)
   let p51:=fun hu=>k327 hu p50
   let p52:=fun hu=>k232 hu p6
   let p53:=fun hu=>k237 hu p48
   let p54:=nn (fun hu=>k27 p52 hu p53)
   let p55:=fun hu=>k230 p54 hu
   k67 p51 p55 p12
  have k455:c 49 = 0 → c 40 ≠ 2 → c 19 ≠ 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k327 hu a0
   let p1:=nn (fun hu=>k67 p0 hu a1)
   let p2:=fun hu=>k230 hu p1
   let p3:=fun hu=>k354 hu a0
   let p4:=nn (fun hu=>k86 p3 a3 hu)
   let p5:=fun hu=>k237 hu p4
   k27 a2 p2 p5
  have k456:c 25 ≠ 2 → c 39 ≠ 0 → c 7 ≠ 2 → c 2 ≠ 1 → c 41 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k418 hu a0 a4 a2)
   k444 p0 a0 a1 a3 a5
  have k457:c 7 ≠ 2 → c 6 ≠ 0 → c 2 ≠ 1 → c 41 ≠ 0 → c 17 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k417 hu a3 a0 a4 a2
   let p1:=nn (fun hu=>k456 hu p0 a0 a2 a3 a5)
   let p2:=fun hu=>k268 p1 hu
   let p3:=fun hu=>k395 hu p0 p2 a2
   let p4:=nn (fun hu=>k49 p3 hu a5)
   let p5:=fun hu=>k151 hu p4
   let p6:=nn (fun hu=>k401 p1 p0 a2 hu a5)
   let p7:=fun hu=>k149 hu p6
   k9 a1 p5 p7
  have k458:c 40 ≠ 2 → c 49 ≠ 1 → c 2 ≠ 1 → c 19 ≠ 0 → c 41 ≠ 0 → c 30 ≠ 0 → c 42 ≠ 2 → c 17 ≠ 0 → c 48 ≠ 1 → c 15 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k455 hu a0 a3 a8
   let p1:=nn (fun hu=>k88 p0 a1 hu)
   let p2:=fun hu=>k356 hu p1
   let p3:=nn (fun hu=>k86 hu a8 p2)
   let p4:=fun hu=>k207 hu p3
   let p5:=nn (fun hu=>k18 p4 hu a9)
   let p6:=fun hu=>k199 p5 hu
   let p7:=fun hu=>k215 hu a10
   let p8:=nn (fun hu=>k21 hu p6 p7)
   let p9:=fun hu=>k141 hu p8
   let p10:=fun hu=>k308 hu a10
   let p11:=nn (fun hu=>k457 hu p9 a2 a4 a7 p10)
   let p12:=nn (fun hu=>k397 p11 a5 hu a6)
   let p13:=fun hu=>k230 p12 hu
   let p14:=nn (fun hu=>k67 hu p13 a0)
   let p15:=fun hu=>k196 hu p14
   let p16:=fun hu=>k373 hu
   let p17:=fun hu=>k361 hu
   let p18:=fun hu=>k130 hu p11
   let p19:=nn (fun hu=>k6 hu p17 p18)
   let p20:=fun hu=>k127 p19 hu
   let p21:=fun hu=>k136 hu p12
   let p22:=nn (fun hu=>k7 p20 p21 hu)
   let p23:=fun hu=>k134 p22 hu
   k17 p15 p16 p23
  have k459:c 43 = 0 → c 37 ≠ 1 → c 0 ≠ 1 → c 42 ≠ 1 → c 44 ≠ 0 → c 47 ≠ 2 → c 18 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k224 hu a0
   let p1:=nn (fun hu=>k25 p0 hu a6)
   let p2:=nn (fun hu=>k439 p1 a2 hu)
   let p3:=fun hu=>k221 p2 hu
   let p4:=nn (fun hu=>k60 hu a1 p3)
   let p5:=fun hu=>k321 p4 hu
   let p6:=fun hu=>k124 hu a0
   let p7:=fun hu=>k117 hu p2
   let p8:=nn (fun hu=>k4 p6 hu p7)
   let p9:=fun hu=>k119 p8 hu
   let p10:=fun hu=>k308 hu a7
   let p11:=nn (fun hu=>k49 hu p9 p10)
   let p12:=fun hu=>k303 p11 hu
   let p13:=fun hu=>k122 p8 hu
   let p14:=fun hu=>k435 hu p5 p3 p12 p13
   let p15:=fun hu=>k373 hu
   let p16:=fun hu=>k369 hu
   let p17:=fun hu=>k336 a0 hu
   let p18:=nn (fun hu=>k84 p17 hu a5)
   let p19:=fun hu=>k191 hu a7
   let p20:=nn (fun hu=>k404 p18 hu p19)
   let p21:=fun hu=>k284 p20 hu
   let p22:=nn (fun hu=>k62 p16 p21 hu)
   let p23:=fun hu=>k195 hu p22
   let p24:=nn (fun hu=>k17 hu p15 p23)
   let p25:=fun hu=>k133 hu p24
   let p26:=fun hu=>k436 hu p14 p5 a4 p25
   let p27:=nn (fun hu=>k72 hu a3 p26)
   let p28:=nn (fun hu=>k374 p20 hu)
   k432 p27 p14 p28
  have k460:c 40 = 2 → c 41 ≠ 0 → c 7 ≠ 2 → c 42 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k432 hu a2 a0
   let p1:=nn (fun hu=>k72 p0 a3 hu)
   let p2:=fun hu=>k373 hu
   let p3:=fun hu=>k197 hu a0
   let p4:=nn (fun hu=>k17 hu p2 p3)
   let p5:=fun hu=>k133 hu p4
   k436 p1 a2 a1 a4 p5
  have k461:c 41 ≠ 0 → c 7 ≠ 2 → c 49 ≠ 1 → c 2 ≠ 1 → c 17 ≠ 0 → c 48 ≠ 1 → c 42 ≠ 1 → c 44 ≠ 0 → c 15 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k308 hu a9
   let p1:=nn (fun hu=>k457 a1 hu a3 a0 a4 p0)
   let p2:=fun hu=>k141 p1 hu
   let p3:=fun hu=>k215 hu a9
   let p4:=nn (fun hu=>k21 p2 hu p3)
   let p5:=fun hu=>k199 hu p4
   let p6:=nn (fun hu=>k18 hu p5 a8)
   let p7:=fun hu=>k207 p6 hu
   let p8:=nn (fun hu=>k86 p7 a5 hu)
   let p9:=fun hu=>k356 p8 hu
   let p10:=nn (fun hu=>k88 hu a2 p9)
   let p11:=fun hu=>k460 hu a0 a1 a6 a7
   let p12:=nn (fun hu=>k455 p10 p11 hu a5)
   let p13:=fun hu=>k232 p12 hu
   let p14:=fun hu=>k135 hu p12
   let p15:=fun hu=>k436 hu a1 a0 a7 p14
   k72 p13 a6 p15
  have k462:c 16 = 1 → c 39 ≠ 2 → c 35 ≠ 0 → c 27 = 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k142 hu a0
   let p1:=fun hu=>k199 hu a0
   let p2:=fun hu=>k203 hu a3
   let p3:=nn (fun hu=>k18 hu p1 p2)
   let p4:=fun hu=>k204 p3 hu
   let p5:=fun hu=>k368 hu
   let p6:=fun hu=>k276 a3 hu
   let p7:=nn (fun hu=>k59 p5 hu p6)
   let p8:=fun hu=>k282 hu p7
   let p9:=nn (fun hu=>k38 p4 p8 hu)
   let p10:=fun hu=>k149 hu p9
   let p11:=nn (fun hu=>k9 hu p0 p10)
   let p12:=fun hu=>k150 p11 hu
   let p13:=nn (fun hu=>k49 p12 hu a4)
   let p14:=fun hu=>k304 p13 hu
   let p15:=fun hu=>k144 p11 hu
   let p16:=fun hu=>k360 hu
   let p17:=fun hu=>k114 hu p9
   let p18:=nn (fun hu=>k3 p16 hu p17)
   let p19:=fun hu=>k111 p18 hu
   let p20:=nn (fun hu=>k35 p15 p19 hu)
   let p21:=fun hu=>k271 p20 hu
   let p22:=nn (fun hu=>k83 hu p14 p21)
   let p23:=fun hu=>k324 hu p22
   let p24:=nn (fun hu=>k63 p23 hu a1)
   let p25:=fun hu=>k313 hu p24
   let p26:=fun hu=>k266 hu p22
   let p27:=fun hu=>k366 hu
   let p28:=fun hu=>k254 hu p20
   let p29:=nn (fun hu=>k32 p27 hu p28)
   let p30:=fun hu=>k251 p29 hu
   let p31:=nn (fun hu=>k34 p26 p30 hu)
   let p32:=fun hu=>k265 p31 hu
   k57 a2 p25 p32
  have k463:c 7 ≠ 2 → c 49 ≠ 1 → c 2 ≠ 1 → c 37 ≠ 1 → c 32 ≠ 1 → c 17 ≠ 0 → c 48 ≠ 1 → c 42 ≠ 1 → c 44 ≠ 0 → c 27 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k203 hu a9
   let p1:=nn (fun hu=>k461 hu a0 a1 a2 a5 a6 a7 a8 p0 a10)
   let p2:=fun hu=>k321 hu p1
   let p3:=nn (fun hu=>k60 p2 a3 hu)
   let p4:=fun hu=>k320 p3 hu
   let p5:=fun hu=>k315 hu p1
   let p6:=fun hu=>k308 hu a10
   let p7:=fun hu=>k462 hu p4 p5 a9 p6
   let p8:=fun hu=>k215 hu a10
   let p9:=nn (fun hu=>k21 hu p7 p8)
   let p10:=fun hu=>k210 p9 hu
   let p11:=nn (fun hu=>k88 p10 a1 hu)
   let p12:=fun hu=>k356 hu p11
   let p13:=nn (fun hu=>k86 hu a6 p12)
   let p14:=fun hu=>k235 hu p13
   let p15:=fun hu=>k159 hu p1
   let p16:=nn (fun hu=>k11 p15 hu a0)
   let p17:=fun hu=>k157 p16 hu
   let p18:=fun hu=>k297 hu p1
   let p19:=nn (fun hu=>k45 p18 a4 hu)
   let p20:=fun hu=>k290 hu p19
   let p21:=nn (fun hu=>k43 hu p17 p20)
   let p22:=nn (fun hu=>k414 p21 a8 a4 hu)
   let p23:=fun hu=>k234 hu p22
   let p24:=nn (fun hu=>k27 p14 hu p23)
   let p25:=fun hu=>k230 p24 hu
   let p26:=fun hu=>k329 hu p11
   let p27:=nn (fun hu=>k67 hu p25 p26)
   let p28:=fun hu=>k196 hu p27
   let p29:=fun hu=>k373 hu
   let p30:=fun hu=>k138 hu p21
   let p31:=fun hu=>k136 hu p24
   let p32:=nn (fun hu=>k7 p30 p31 hu)
   let p33:=fun hu=>k134 p32 hu
   k17 p28 p29 p33
  have k464:c 19 = 1 → c 40 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k230 a0 hu
   let p1:=nn (fun hu=>k67 hu p0 a1)
   let p2:=fun hu=>k196 hu p1
   let p3:=fun hu=>k373 hu
   let p4:=fun hu=>k136 hu a0
   let p5:=nn (fun hu=>k7 a2 p4 hu)
   let p6:=fun hu=>k134 p5 hu
   k17 p2 p3 p6
  have k465:c 41 = 0 → c 5 ≠ 0 → c 49 ≠ 1 → c 37 ≠ 1 → c 32 ≠ 1 → c 48 ≠ 1 → c 44 ≠ 0 → c 27 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k321 hu a0
   let p1:=nn (fun hu=>k60 p0 a3 hu)
   let p2:=fun hu=>k320 p1 hu
   let p3:=fun hu=>k315 hu a0
   let p4:=fun hu=>k308 hu a8
   let p5:=fun hu=>k462 hu p2 p3 a7 p4
   let p6:=fun hu=>k215 hu a8
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k210 p7 hu
   let p9:=nn (fun hu=>k88 p8 a2 hu)
   let p10:=fun hu=>k356 hu p9
   let p11:=nn (fun hu=>k86 hu a5 p10)
   let p12:=fun hu=>k235 hu p11
   let p13:=fun hu=>k329 hu p9
   let p14:=fun hu=>k464 hu p13 a1
   let p15:=nn (fun hu=>k27 p12 p14 hu)
   let p16:=fun hu=>k137 hu p15
   let p17:=fun hu=>k234 p15 hu
   k388 a0 a6 a4 p16 p17
  have k466:c 42 ≠ 2 → c 19 ≠ 1 → c 7 = 2 → c 32 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k397 a2 hu a1 a0)
   k414 p0 a4 a3 a0
  have k467:c 25 = 2 → c 35 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=nn (fun hu=>k57 hu a1 p0)
   let p2:=fun hu=>k165 hu p1
   let p3:=fun hu=>k362 hu
   let p4:=fun hu=>k169 hu a0
   let p5:=nn (fun hu=>k14 p3 hu p4)
   let p6:=fun hu=>k162 hu p5
   k13 p2 p6 a2
  have k468:c 49 = 0 → c 26 ≠ 2 → c 48 ≠ 1 → c 28 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k210 hu a0
   let p1:=nn (fun hu=>k21 p0 hu a4)
   let p2:=fun hu=>k142 hu p1
   let p3:=nn (fun hu=>k440 a0 hu a2 a4)
   let p4:=fun hu=>k204 p3 hu
   let p5:=nn (fun hu=>k38 p4 a3 hu)
   let p6:=fun hu=>k149 hu p5
   let p7:=nn (fun hu=>k9 hu p2 p6)
   let p8:=fun hu=>k144 p7 hu
   let p9:=fun hu=>k360 hu
   let p10:=fun hu=>k114 hu p5
   let p11:=nn (fun hu=>k3 p9 hu p10)
   let p12:=fun hu=>k111 p11 hu
   k35 p8 p12 a1
  have k469:c 49 = 2 → c 7 = 2 → c 32 ≠ 1 → c 48 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k356 hu a0
   let p1:=nn (fun hu=>k86 hu a3 p0)
   let p2:=fun hu=>k235 hu p1
   let p3:=fun hu=>k329 hu a0
   let p4:=fun hu=>k361 hu
   let p5:=fun hu=>k130 hu a1
   let p6:=nn (fun hu=>k6 hu p4 p5)
   let p7:=fun hu=>k127 p6 hu
   let p8:=fun hu=>k464 hu p3 p7
   let p9:=nn (fun hu=>k27 p2 p8 hu)
   let p10:=nn (fun hu=>k466 hu p8 a1 a2 a4)
   k234 p9 p10
  have k470:c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k370 hu
   let p2:=nn (fun hu=>k452 hu a0 a1 a2)
   let p3:=fun hu=>k281 p2 hu
   let p4:=nn (fun hu=>k93 p1 hu p3)
   let p5:=fun hu=>k348 hu p4
   let p6:=fun hu=>k351 hu a2
   let p7:=nn (fun hu=>k82 hu p5 p6)
   let p8:=fun hu=>k345 p7 hu
   let p9:=fun hu=>k279 p2 hu
   let p10:=nn (fun hu=>k91 p8 hu p9)
   let p11:=fun hu=>k334 hu p10
   let p12:=fun hu=>k342 hu p7
   let p13:=fun hu=>k274 p2 hu
   let p14:=fun hu=>k353 hu a0
   let p15:=fun hu=>k228 hu a0
   let p16:=fun hu=>k262 hu a2
   let p17:=fun hu=>k453 hu p11 p12 p13 p14 p15 a1 p16
   let p18:=fun hu=>k358 hu p10
   let p19:=fun hu=>k203 hu p2
   let p20:=nn (fun hu=>k454 hu p17 p18 p11 p12 p13 p19 p14 a1 p16)
   let p21:=fun hu=>k310 p20 hu
   let p22:=fun hu=>k108 hu p20
   let p23:=fun hu=>k459 hu p21 p22 p11 p12 p14 p15 a1
   let p24:=fun hu=>k341 hu a1
   let p25:=nn (fun hu=>k76 p23 hu p24)
   let p26:=fun hu=>k337 p25 hu
   let p27:=nn (fun hu=>k84 hu p26 p14)
   let p28:=fun hu=>k183 hu p27
   let p29:=fun hu=>k191 hu a1
   let p30:=nn (fun hu=>k15 p28 hu p29)
   let p31:=fun hu=>k187 p30 hu
   let p32:=fun hu=>k125 hu p25
   let p33:=fun hu=>k295 hu p20
   let p34:=nn (fun hu=>k463 hu p31 p32 p21 p33 p17 p18 p11 p12 p2 a1)
   let p35:=fun hu=>k469 hu p34 p33 p18 p12
   let p36:=nn (fun hu=>k88 hu p31 p35)
   let p37:=fun hu=>k368 hu
   let p38:=fun hu=>k276 p2 hu
   let p39:=nn (fun hu=>k59 p37 hu p38)
   let p40:=fun hu=>k282 hu p39
   let p41:=fun hu=>k215 hu a1
   let p42:=nn (fun hu=>k468 p36 hu p18 p40 p41)
   let p43:=fun hu=>k254 hu p42
   let p44:=nn (fun hu=>k32 p0 hu p43)
   let p45:=fun hu=>k251 p44 hu
   let p46:=fun hu=>k361 hu
   let p47:=fun hu=>k130 hu p34
   let p48:=nn (fun hu=>k6 hu p46 p47)
   let p49:=fun hu=>k127 p48 hu
   let p50:=fun hu=>k465 hu p49 p31 p21 p33 p18 p12 p2 a1
   let p51:=fun hu=>k161 p34 hu
   let p52:=nn (fun hu=>k68 p50 hu p51)
   let p53:=fun hu=>k316 hu p52
   let p54:=fun hu=>k155 p34 hu
   let p55:=fun hu=>k467 hu p53 p54
   let p56:=nn (fun hu=>k34 hu p45 p55)
   let p57:=fun hu=>k266 p56 hu
   let p58:=fun hu=>k210 hu p36
   let p59:=nn (fun hu=>k21 p58 hu p41)
   let p60:=fun hu=>k142 hu p59
   let p61:=fun hu=>k146 hu p42
   let p62:=nn (fun hu=>k9 hu p60 p61)
   let p63:=fun hu=>k150 p62 hu
   let p64:=fun hu=>k308 hu a1
   let p65:=nn (fun hu=>k49 p63 hu p64)
   let p66:=fun hu=>k304 p65 hu
   let p67:=fun hu=>k271 p42 hu
   k83 p57 p66 p67
  have k471:c 7 = 2 → c 25 = 2 → c 44 ≠ 0 → c 27 = 2 → c 42 ≠ 1 → c 16 = 1 → c 33 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k155 a0 hu
   let p1:=nn (fun hu=>k467 a1 hu p0)
   let p2:=fun hu=>k316 p1 hu
   let p3:=fun hu=>k161 a0 hu
   let p4:=nn (fun hu=>k68 hu p2 p3)
   let p5:=fun hu=>k321 hu p4
   let p6:=fun hu=>k58 hu p1
   let p7:=nn (fun hu=>k462 a5 hu p6 a3 a6)
   let p8:=fun hu=>k320 hu p7
   let p9:=nn (fun hu=>k60 p5 hu p8)
   let p10:=fun hu=>k310 hu p9
   let p11:=fun hu=>k274 a3 hu
   let p12:=nn (fun hu=>k53 hu p10 p11)
   let p13:=nn (fun hu=>k422 p12 hu a2 a7)
   let p14:=fun hu=>k289 hu p13
   let p15:=fun hu=>k158 a0 hu
   let p16:=nn (fun hu=>k43 hu p14 p15)
   let p17:=fun hu=>k291 p16 hu
   let p18:=fun hu=>k255 hu p12
   let p19:=nn (fun hu=>k33 p18 hu a7)
   let p20:=fun hu=>k259 p19 hu
   let p21:=nn (fun hu=>k79 a2 p20 hu)
   let p22:=fun hu=>k332 hu p21
   k72 p17 a4 p22
  have k472:c 42 = 0 → c 7 ≠ 2 → c 49 = 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k432 a0 a1 hu
   let p1:=fun hu=>k232 hu a0
   k455 a2 p0 p1 a3
  have k473:c 50 = 1 → c 49 = 0 → c 49 ≠ 1 → c 48 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k210 hu a1
   let p1:=fun hu=>k215 hu a4
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=fun hu=>k142 hu p2
   let p4:=fun hu=>k368 hu
   let p5:=nn (fun hu=>k440 a1 hu a3 p1)
   let p6:=fun hu=>k201 p5 hu
   let p7:=fun hu=>k278 hu a0
   let p8:=nn (fun hu=>k36 p6 p7 hu)
   let p9:=fun hu=>k276 p8 hu
   let p10:=nn (fun hu=>k59 p4 hu p9)
   let p11:=fun hu=>k282 hu p10
   let p12:=nn (fun hu=>k468 a1 hu a3 p11 p1)
   let p13:=fun hu=>k146 hu p12
   let p14:=nn (fun hu=>k9 hu p3 p13)
   let p15:=fun hu=>k150 p14 hu
   let p16:=fun hu=>k308 hu a4
   let p17:=nn (fun hu=>k49 p15 hu p16)
   let p18:=fun hu=>k304 p17 hu
   let p19:=fun hu=>k271 p12 hu
   let p20:=nn (fun hu=>k83 hu p18 p19)
   let p21:=fun hu=>k266 hu p20
   let p22:=fun hu=>k366 hu
   let p23:=fun hu=>k254 hu p12
   let p24:=nn (fun hu=>k32 p22 hu p23)
   let p25:=fun hu=>k251 p24 hu
   let p26:=nn (fun hu=>k34 p21 p25 hu)
   let p27:=fun hu=>k346 hu a0
   let p28:=fun hu=>k351 hu a5
   let p29:=nn (fun hu=>k82 hu p27 p28)
   let p30:=fun hu=>k342 hu p29
   let p31:=fun hu=>k334 hu a0
   let p32:=fun hu=>k262 hu a5
   let p33:=fun hu=>k471 hu p26 p30 p8 p31 p2 p16 p32
   let p34:=fun hu=>k119 hu p17
   let p35:=fun hu=>k472 hu p33 a1 a3
   let p36:=nn (fun hu=>k72 p35 p31 hu)
   let p37:=fun hu=>k332 p36 hu
   let p38:=nn (fun hu=>k79 p30 hu p37)
   let p39:=fun hu=>k301 hu p38
   let p40:=fun hu=>k422 hu p39 p30 p32
   let p41:=fun hu=>k274 p8 hu
   let p42:=nn (fun hu=>k53 p40 hu p41)
   let p43:=fun hu=>k310 p42 hu
   let p44:=nn (fun hu=>k463 p33 a2 p34 p43 p39 hu a3 p31 p30 p8 a4)
   let p45:=fun hu=>k115 hu p44
   let p46:=nn (fun hu=>k4 p45 p34 hu)
   let p47:=fun hu=>k123 p46 hu
   let p48:=nn (fun hu=>k462 p2 p47 hu p8 p16)
   let p49:=fun hu=>k315 p48 hu
   let p50:=fun hu=>k460 hu p49 p33 p31 p30
   let p51:=nn (fun hu=>k436 p36 p33 p49 p30 hu)
   let p52:=fun hu=>k135 p51 hu
   k455 a1 p50 p52 a3
  have k474:c 37 = 0 → c 6 ≠ 0 → c 7 ≠ 2 → c 18 ≠ 1 → c 43 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k321 a0 hu
   let p1:=fun hu=>k219 hu a0
   let p2:=nn (fun hu=>k457 a2 a1 hu p0 p1 a5)
   let p3:=fun hu=>k125 p2 hu
   let p4:=nn (fun hu=>k76 hu p3 a4)
   let p5:=fun hu=>k224 hu p4
   let p6:=fun hu=>k116 p2 hu
   let p7:=nn (fun hu=>k23 p1 p6 hu)
   let p8:=fun hu=>k218 p7 hu
   k25 p5 a3 p8
  have k475:c 37 = 2 → c 34 ≠ 1 → c 18 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a0
   let p1:=nn (fun hu=>k53 hu a1 p0)
   let p2:=nn (fun hu=>k380 p1 hu a3)
   let p3:=fun hu=>k103 p2 hu
   let p4:=fun hu=>k221 hu a0
   let p5:=nn (fun hu=>k23 hu p3 p4)
   let p6:=fun hu=>k216 p5 hu
   let p7:=fun hu=>k365 hu
   let p8:=fun hu=>k105 p2 hu
   let p9:=nn (fun hu=>k31 p7 p8 hu)
   let p10:=fun hu=>k223 hu p9
   k25 p6 a2 p10
  have k476:c 17 = 0 → c 34 ≠ 1 → c 18 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k102 hu a0
   let p1:=fun hu=>k365 hu
   let p2:=fun hu=>k216 a0 hu
   let p3:=nn (fun hu=>k25 p2 a2 hu)
   let p4:=fun hu=>k223 p3 hu
   let p5:=nn (fun hu=>k31 p1 hu p4)
   let p6:=fun hu=>k105 hu p5
   let p7:=nn (fun hu=>k2 p0 p6 hu)
   let p8:=fun hu=>k380 hu p6 a3
   let p9:=nn (fun hu=>k53 p8 a1 hu)
   k109 p7 p9
  have k477:c 25 = 2 → c 7 ≠ 2 → c 17 ≠ 0 → c 37 ≠ 2 → c 26 ≠ 2 → c 18 ≠ 1 → c 43 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k252 hu a0
   let p2:=nn (fun hu=>k32 p0 hu p1)
   let p3:=fun hu=>k253 p2 hu
   let p4:=nn (fun hu=>k35 hu p3 a4)
   let p5:=fun hu=>k144 hu p4
   let p6:=fun hu=>k474 hu p5 a1 a5 a6 a7
   let p7:=nn (fun hu=>k60 p6 hu a3)
   let p8:=fun hu=>k220 hu p7
   let p9:=nn (fun hu=>k23 a2 p8 hu)
   let p10:=fun hu=>k218 p9 hu
   let p11:=nn (fun hu=>k25 hu a5 p10)
   let p12:=fun hu=>k224 p11 hu
   let p13:=fun hu=>k269 p4 hu
   let p14:=fun hu=>k268 a0 hu
   let p15:=nn (fun hu=>k83 p13 hu p14)
   let p16:=fun hu=>k304 hu p15
   let p17:=nn (fun hu=>k49 hu p16 a7)
   let p18:=fun hu=>k118 hu p17
   let p19:=fun hu=>k117 hu p9
   let p20:=nn (fun hu=>k4 p18 hu p19)
   let p21:=fun hu=>k125 p20 hu
   k76 p12 p21 a6
  have k478:c 2 = 1 → c 17 ≠ 0 → c 18 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k125 a0 hu
   let p1:=nn (fun hu=>k76 hu p0 a3)
   let p2:=fun hu=>k224 hu p1
   let p3:=fun hu=>k116 a0 hu
   let p4:=nn (fun hu=>k23 a1 p3 hu)
   let p5:=fun hu=>k218 p4 hu
   k25 p2 a2 p5
  have k479:c 7 ≠ 2 → c 39 ≠ 0 → c 17 ≠ 0 → c 37 ≠ 2 → c 26 ≠ 2 → c 18 ≠ 1 → c 43 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k477 hu a0 a2 a3 a4 a5 a6 a7
   let p1:=fun hu=>k478 hu a2 a5 a6
   let p2:=nn (fun hu=>k456 p0 a1 a0 p1 hu a7)
   let p3:=fun hu=>k69 p2 hu
   let p4:=fun hu=>k444 hu p0 a1 p1 a7
   let p5:=nn (fun hu=>k396 p3 hu p4 a1 a3)
   k410 p5 p4 p0
  have k480:c 49 = 0 → c 49 ≠ 1 → c 48 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k473 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k354 hu a0
   let p2:=nn (fun hu=>k86 p1 a2 hu)
   let p3:=fun hu=>k359 p2 hu
   let p4:=nn (fun hu=>k91 hu p0 p3)
   let p5:=fun hu=>k333 hu p4
   let p6:=fun hu=>k215 hu a3
   let p7:=nn (fun hu=>k440 a0 hu a2 p6)
   let p8:=fun hu=>k201 p7 hu
   let p9:=fun hu=>k370 hu
   let p10:=fun hu=>k345 hu p4
   let p11:=fun hu=>k351 hu a4
   let p12:=nn (fun hu=>k82 p10 hu p11)
   let p13:=fun hu=>k348 p12 hu
   let p14:=nn (fun hu=>k93 p9 p13 hu)
   let p15:=fun hu=>k281 hu p14
   let p16:=nn (fun hu=>k36 p8 hu p15)
   let p17:=fun hu=>k273 p16 hu
   let p18:=fun hu=>k371 hu
   let p19:=fun hu=>k470 hu a3 a4
   let p20:=nn (fun hu=>k94 p18 hu p19)
   let p21:=fun hu=>k227 hu p20
   let p22:=fun hu=>k262 hu a4
   let p23:=fun hu=>k475 hu p17 p21 p22
   let p24:=fun hu=>k476 hu p17 p21 p22
   let p25:=fun hu=>k341 hu a3
   let p26:=fun hu=>k478 hu p24 p21 p25
   let p27:=fun hu=>k376 hu p23 p24 p26
   let p28:=fun hu=>k210 hu a0
   let p29:=nn (fun hu=>k21 p28 hu p6)
   let p30:=fun hu=>k142 hu p29
   let p31:=fun hu=>k19 p7 hu
   let p32:=fun hu=>k394 hu p31 p15
   let p33:=fun hu=>k386 hu p30 p32
   let p34:=fun hu=>k308 hu a3
   let p35:=nn (fun hu=>k479 hu p27 p24 p23 p33 p21 p25 p34)
   let p36:=fun hu=>k155 p35 hu
   let p37:=fun hu=>k401 hu p27 p26 p32 p34
   let p38:=fun hu=>k444 hu p37 p27 p26 p34
   let p39:=nn (fun hu=>k396 hu p36 p38 p27 p23)
   let p40:=fun hu=>k298 hu p39
   let p41:=fun hu=>k322 hu p39
   let p42:=nn (fun hu=>k60 hu p41 p23)
   let p43:=fun hu=>k309 hu p42
   let p44:=nn (fun hu=>k53 p43 p17 hu)
   let p45:=fun hu=>k296 hu p44
   let p46:=nn (fun hu=>k45 hu p40 p45)
   let p47:=fun hu=>k288 hu p46
   let p48:=fun hu=>k158 p35 hu
   let p49:=nn (fun hu=>k43 p47 hu p48)
   let p50:=fun hu=>k292 p49 hu
   let p51:=fun hu=>k300 p46 hu
   let p52:=fun hu=>k343 hu p12
   let p53:=nn (fun hu=>k79 p51 p52 hu)
   let p54:=fun hu=>k332 hu p53
   k72 p5 p50 p54
  have k481:c 7 = 2 → c 2 ≠ 1 → c 17 ≠ 0 → c 49 = 2 → c 48 ≠ 1 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k329 hu a3
   let p1:=fun hu=>k361 hu
   let p2:=fun hu=>k130 hu a0
   let p3:=nn (fun hu=>k6 hu p1 p2)
   let p4:=fun hu=>k127 p3 hu
   let p5:=fun hu=>k464 hu p0 p4
   let p6:=fun hu=>k356 hu a3
   let p7:=nn (fun hu=>k86 hu a4 p6)
   let p8:=fun hu=>k235 hu p7
   let p9:=nn (fun hu=>k27 p8 p5 hu)
   let p10:=fun hu=>k234 p9 hu
   let p11:=nn (fun hu=>k397 a0 hu p5 p10)
   let p12:=fun hu=>k291 p11 hu
   let p13:=fun hu=>k357 p7 hu
   let p14:=nn (fun hu=>k445 a3 p4 a2 a4 a1 hu a5 a6)
   let p15:=fun hu=>k279 p14 hu
   let p16:=nn (fun hu=>k91 p13 hu p15)
   let p17:=fun hu=>k334 hu p16
   k72 p12 p17 p10
  have k482:c 34 ≠ 1 → c 7 ≠ 2 → c 17 ≠ 0 → c 15 ≠ 0 → c 18 ≠ 1 → c 43 ≠ 2 → c 33 ≠ 2 → c 16 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k475 hu a0 a4 a8
   let p1:=fun hu=>k478 hu a2 a4 a5
   let p2:=fun hu=>k376 hu p0 a2 p1
   let p3:=nn (fun hu=>k479 a1 p2 a2 p0 hu a4 a5 a6)
   let p4:=fun hu=>k271 p3 hu
   let p5:=fun hu=>k395 hu p2 p4 p1
   let p6:=nn (fun hu=>k49 p5 hu a6)
   let p7:=fun hu=>k151 hu p6
   let p8:=nn (fun hu=>k386 p3 p7 hu)
   let p9:=fun hu=>k206 hu p8
   let p10:=nn (fun hu=>k18 a3 hu p9)
   let p11:=fun hu=>k146 hu p3
   let p12:=nn (fun hu=>k9 hu p7 p11)
   let p13:=fun hu=>k141 p12 hu
   let p14:=nn (fun hu=>k21 p13 hu a7)
   k199 p10 p14
  have k483:c 27 ≠ 2 → c 39 ≠ 0 → c 44 ≠ 0 → c 32 ≠ 1 → c 2 ≠ 1 → c 17 ≠ 0 → c 49 = 2 → c 48 ≠ 1 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k445 a6 hu a5 a7 a4 a0 a8 a9)
   let p1:=fun hu=>k138 p0 hu
   let p2:=fun hu=>k469 a6 hu a3 a7 a2
   let p3:=fun hu=>k375 hu p2
   let p4:=fun hu=>k405 hu a1 a4 a0 a8
   let p5:=fun hu=>k308 hu a8
   let p6:=fun hu=>k444 hu p4 a1 a4 p5
   let p7:=fun hu=>k410 hu p6 p4
   let p8:=nn (fun hu=>k13 hu p3 p7)
   let p9:=fun hu=>k153 hu p8
   let p10:=nn (fun hu=>k11 p9 hu p2)
   let p11:=fun hu=>k157 p10 hu
   let p12:=nn (fun hu=>k418 p6 p4 hu p2)
   let p13:=fun hu=>k297 hu p12
   let p14:=nn (fun hu=>k45 p13 a3 hu)
   let p15:=fun hu=>k290 hu p14
   k43 p1 p11 p15
  have k484:c 27 = 2 → c 44 ≠ 0 → c 37 ≠ 1 → c 32 ≠ 1 → c 7 ≠ 2 → c 2 ≠ 1 → c 17 ≠ 0 → c 50 ≠ 0 → c 49 ≠ 1 → c 48 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k463 a4 a8 a5 a2 a3 a6 a9 hu a1 a0 a10)
   let p1:=fun hu=>k279 a0 hu
   let p2:=nn (fun hu=>k91 a7 hu p1)
   k334 p0 p2
  have k485:c 17 ≠ 0 → c 49 = 2 → c 49 ≠ 1 → c 48 ≠ 1 → c 18 ≠ 1 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k356 hu a1
   let p1:=nn (fun hu=>k86 hu a3 p0)
   let p2:=fun hu=>k235 hu p1
   let p3:=fun hu=>k341 hu a5
   let p4:=fun hu=>k478 hu a0 a4 p3
   let p5:=fun hu=>k481 hu p4 a0 a1 a3 a5 a6
   let p6:=fun hu=>k207 hu p1
   let p7:=fun hu=>k308 hu a5
   let p8:=fun hu=>k212 hu a1
   let p9:=nn (fun hu=>k482 hu p5 a0 p6 a4 p3 p7 p8 a6)
   let p10:=fun hu=>k256 hu p9
   let p11:=nn (fun hu=>k33 hu p10 a6)
   let p12:=fun hu=>k258 p11 hu
   let p13:=fun hu=>k310 p9 hu
   let p14:=fun hu=>k295 hu p9
   let p15:=fun hu=>k357 p1 hu
   let p16:=fun hu=>k484 hu p12 p13 p14 p5 p4 a0 p15 a2 a3 a5
   let p17:=nn (fun hu=>k442 hu p2 a0 p4 p16 a5 a6)
   let p18:=nn (fun hu=>k483 p16 hu p12 p14 p4 a0 a1 a3 a5 a6)
   let p19:=fun hu=>k329 hu a1
   k441 p17 p18 p19 a0 p14 p12 p4
  have k486:c 41 = 0 → c 5 = 0 → c 7 ≠ 2 → c 44 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k138 a1 hu
   let p1:=fun hu=>k159 hu a0
   let p2:=nn (fun hu=>k11 p1 hu a2)
   let p3:=fun hu=>k157 p2 hu
   let p4:=fun hu=>k297 hu a0
   let p5:=nn (fun hu=>k45 p4 a4 hu)
   let p6:=fun hu=>k290 hu p5
   k43 p0 p3 p6
  have k487:c 41 ≠ 0 → c 35 ≠ 0 → c 7 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k68 a0 hu a3)
   let p1:=fun hu=>k316 hu p0
   let p2:=nn (fun hu=>k418 p1 hu a0 a2)
   let p3:=nn (fun hu=>k467 p2 p1 hu)
   let p4:=nn (fun hu=>k57 a1 p1 hu)
   k166 p3 p4
  have k488:c 41 = 0 → c 7 ≠ 2 → c 44 ≠ 0 → c 32 ≠ 1 → c 19 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k486 a0 hu a1 a2 a3
   let p1:=fun hu=>k464 hu a5 p0
   let p2:=nn (fun hu=>k27 a4 p1 hu)
   let p3:=fun hu=>k137 hu p2
   let p4:=fun hu=>k234 p2 hu
   k388 a0 a2 a3 p3 p4
  have k489:c 2 ≠ 1 → c 25 = 2 → c 39 ≠ 0 → c 15 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k268 a1 hu
   let p1:=fun hu=>k395 hu a2 p0 a0
   let p2:=fun hu=>k308 hu a4
   let p3:=nn (fun hu=>k49 p1 hu p2)
   let p4:=fun hu=>k151 hu p3
   let p5:=nn (fun hu=>k401 a1 a2 a0 hu p2)
   let p6:=fun hu=>k149 hu p5
   let p7:=nn (fun hu=>k9 hu p4 p6)
   let p8:=fun hu=>k141 p7 hu
   let p9:=nn (fun hu=>k405 a1 a2 a0 hu a4)
   let p10:=fun hu=>k203 hu p9
   let p11:=nn (fun hu=>k18 a3 hu p10)
   let p12:=fun hu=>k199 p11 hu
   let p13:=fun hu=>k215 hu a4
   k21 p8 p12 p13
  have k490:c 49 ≠ 1 → c 48 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k480 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k88 p0 a0 hu)
   let p2:=fun hu=>k371 hu
   let p3:=fun hu=>k470 hu a2 a3
   let p4:=nn (fun hu=>k94 p2 hu p3)
   let p5:=fun hu=>k227 hu p4
   let p6:=fun hu=>k262 hu a3
   let p7:=nn (fun hu=>k485 hu p1 a0 a1 p5 a2 p6)
   let p8:=nn (fun hu=>k476 p7 hu p5 p6)
   let p9:=fun hu=>k295 hu p8
   let p10:=fun hu=>k256 hu p8
   let p11:=nn (fun hu=>k33 hu p10 p6)
   let p12:=fun hu=>k258 p11 hu
   let p13:=fun hu=>k469 p1 hu p9 a1 p12
   let p14:=fun hu=>k356 hu p1
   let p15:=nn (fun hu=>k86 hu a1 p14)
   let p16:=fun hu=>k235 hu p15
   let p17:=fun hu=>k329 hu p1
   let p18:=fun hu=>k488 hu p13 p12 p9 p16 p17
   let p19:=fun hu=>k219 p7 hu
   let p20:=fun hu=>k310 p8 hu
   let p21:=nn (fun hu=>k60 p19 p20 hu)
   let p22:=fun hu=>k323 p21 hu
   let p23:=nn (fun hu=>k68 p18 hu p22)
   let p24:=fun hu=>k316 hu p23
   let p25:=nn (fun hu=>k418 p24 hu p18 p13)
   let p26:=nn (fun hu=>k487 p18 hu p13 p22)
   let p27:=fun hu=>k312 p26 hu
   let p28:=fun hu=>k207 hu p15
   let p29:=nn (fun hu=>k489 hu p25 p27 p28 a2)
   let p30:=fun hu=>k320 p21 hu
   let p31:=nn (fun hu=>k63 p27 hu p30)
   k122 p29 p31
  have k491:c 35 = 0 → c 41 ≠ 0 → c 37 ≠ 0 → c 7 ≠ 2 → c 15 ≠ 0 → c 18 ≠ 1 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k58 a0 hu
   let p1:=nn (fun hu=>k418 p0 hu a1 a3)
   let p2:=fun hu=>k312 a0 hu
   let p3:=nn (fun hu=>k489 hu p1 p2 a4 a6)
   let p4:=fun hu=>k341 hu a6
   let p5:=nn (fun hu=>k478 p3 hu a5 p4)
   let p6:=nn (fun hu=>k476 p5 hu a5 a7)
   let p7:=fun hu=>k122 p3 hu
   let p8:=nn (fun hu=>k63 p2 p7 hu)
   let p9:=fun hu=>k320 hu p8
   let p10:=nn (fun hu=>k60 a2 hu p9)
   k310 p6 p10
  have k492:c 34 ≠ 1 → c 7 ≠ 2 → c 15 ≠ 0 → c 18 ≠ 1 → c 43 ≠ 2 → c 33 ≠ 2 → c 16 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k476 hu a0 a3 a7
   k482 a0 a1 p0 a2 a3 a4 a5 a6 a7
  have k493:c 7 ≠ 2 → c 19 ≠ 0 → c 40 ≠ 2 → c 15 ≠ 0 → c 6 ≠ 0 → c 18 ≠ 1 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k341 hu a6
   let p1:=fun hu=>k308 hu a6
   let p2:=fun hu=>k215 hu a6
   let p3:=nn (fun hu=>k492 hu a0 a3 a5 p0 p1 p2 a7)
   let p4:=fun hu=>k256 hu p3
   let p5:=nn (fun hu=>k33 hu p4 a7)
   let p6:=fun hu=>k258 p5 hu
   let p7:=fun hu=>k295 hu p3
   let p8:=fun hu=>k488 hu a0 p6 p7 a1 a2
   let p9:=fun hu=>k474 hu a4 a0 a5 p0 p1
   let p10:=fun hu=>k491 hu p8 p9 a0 a3 a5 a6 a7
   let p11:=fun hu=>k310 p3 hu
   let p12:=nn (fun hu=>k60 p9 p11 hu)
   let p13:=fun hu=>k323 p12 hu
   k487 p8 p10 a0 p13
  have k494:c 34 = 1 → c 42 ≠ 2 → c 19 ≠ 1 → c 7 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k256 hu a0
   let p1:=nn (fun hu=>k33 hu p0 a4)
   let p2:=nn (fun hu=>k397 a3 hu a2 a1)
   let p3:=fun hu=>k295 hu a0
   let p4:=nn (fun hu=>k414 p2 hu p3 a1)
   k258 p1 p4
  have k495:c 48 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k490 hu a0 a1 a2)
   let p1:=fun hu=>k328 hu p0
   let p2:=fun hu=>k187 hu p0
   let p3:=fun hu=>k191 hu a1
   let p4:=nn (fun hu=>k15 hu p2 p3)
   let p5:=fun hu=>k180 p4 hu
   let p6:=fun hu=>k364 hu
   let p7:=fun hu=>k183 p4 hu
   let p8:=fun hu=>k371 hu
   let p9:=fun hu=>k470 hu a1 a2
   let p10:=nn (fun hu=>k94 p8 hu p9)
   let p11:=fun hu=>k352 hu p10
   let p12:=nn (fun hu=>k84 p7 p11 hu)
   let p13:=fun hu=>k250 hu p12
   let p14:=nn (fun hu=>k30 p6 hu p13)
   let p15:=fun hu=>k247 p14 hu
   let p16:=nn (fun hu=>k41 p5 p15 hu)
   let p17:=fun hu=>k287 p16 hu
   let p18:=nn (fun hu=>k67 hu p1 p17)
   let p19:=fun hu=>k196 hu p18
   let p20:=fun hu=>k373 hu
   let p21:=nn (fun hu=>k17 p19 p20 hu)
   let p22:=fun hu=>k134 hu p21
   let p23:=fun hu=>k361 hu
   let p24:=fun hu=>k229 hu p18
   let p25:=fun hu=>k211 hu p0
   let p26:=fun hu=>k215 hu a1
   let p27:=nn (fun hu=>k21 hu p25 p26)
   let p28:=fun hu=>k198 hu p27
   let p29:=fun hu=>k141 hu p27
   let p30:=fun hu=>k227 hu p10
   let p31:=fun hu=>k262 hu a2
   let p32:=nn (fun hu=>k493 hu p24 p17 p28 p29 p30 a1 p31)
   let p33:=fun hu=>k130 hu p32
   let p34:=nn (fun hu=>k6 hu p23 p33)
   let p35:=fun hu=>k127 p34 hu
   let p36:=fun hu=>k464 hu p17 p35
   let p37:=nn (fun hu=>k27 p24 p36 hu)
   let p38:=fun hu=>k234 p37 hu
   let p39:=fun hu=>k494 hu p38 p36 p32 p31
   let p40:=fun hu=>k476 hu p39 p30 p31
   let p41:=fun hu=>k341 hu a1
   let p42:=fun hu=>k478 hu p40 p30 p41
   let p43:=nn (fun hu=>k415 p22 p36 p31 p40 p42 p38 hu a1)
   let p44:=fun hu=>k237 p37 hu
   let p45:=nn (fun hu=>k86 hu a0 p44)
   let p46:=fun hu=>k357 p45 hu
   let p47:=nn (fun hu=>k397 p32 hu p36 p38)
   let p48:=fun hu=>k291 p47 hu
   let p49:=nn (fun hu=>k72 p48 hu p38)
   let p50:=fun hu=>k334 p49 hu
   let p51:=nn (fun hu=>k91 p46 p50 hu)
   k279 p43 p51
  have k496:c 34 ≠ 1 → c 27 ≠ 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k371 hu
   let p1:=fun hu=>k470 hu a2 a3
   let p2:=nn (fun hu=>k94 p0 hu p1)
   let p3:=fun hu=>k227 hu p2
   let p4:=fun hu=>k262 hu a3
   let p5:=fun hu=>k476 hu a0 p3 p4
   let p6:=nn (fun hu=>k495 hu a2 a3)
   let p7:=fun hu=>k341 hu a2
   let p8:=fun hu=>k478 hu p5 p3 p7
   let p9:=nn (fun hu=>k451 p5 hu a0 p6 p8 a1 a2 p4)
   let p10:=fun hu=>k343 p9 hu
   let p11:=fun hu=>k351 hu a3
   let p12:=nn (fun hu=>k82 hu p10 p11)
   let p13:=fun hu=>k358 p6 hu
   let p14:=fun hu=>k308 hu a2
   let p15:=nn (fun hu=>k403 p8 p5 p6 hu a1 p14 p4)
   let p16:=fun hu=>k335 p15 hu
   let p17:=nn (fun hu=>k91 hu p13 p16)
   k345 p12 p17
  have k497:c 27 ≠ 2 → c 7 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k496 hu a0 a2 a3)
   let p1:=fun hu=>k273 hu p0
   let p2:=nn (fun hu=>k36 hu p1 a0)
   let p3:=fun hu=>k277 p2 hu
   let p4:=nn (fun hu=>k495 hu a2 a3)
   let p5:=fun hu=>k358 p4 hu
   let p6:=fun hu=>k236 hu p4
   let p7:=fun hu=>k262 hu a3
   let p8:=nn (fun hu=>k494 p0 hu p6 a1 p7)
   let p9:=fun hu=>k335 p8 hu
   k91 p3 p5 p9
  have k498:c 27 = 2 → c 50 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k279 a0 hu
   let p1:=nn (fun hu=>k91 hu a1 p0)
   let p2:=fun hu=>k345 hu p1
   let p3:=fun hu=>k370 hu
   let p4:=fun hu=>k281 a0 hu
   let p5:=nn (fun hu=>k93 p3 hu p4)
   let p6:=fun hu=>k348 hu p5
   k82 p2 p6 a2
  have k499:c 17 ≠ 0 → c 42 ≠ 2 → c 27 ≠ 2 → c 48 = 1 → c 18 ≠ 1 → c 43 ≠ 2 → c 33 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k403 hu a0 a3 a1 a2 a6 a7)
   k478 p0 a0 a4 a5
  have k500:c 41 ≠ 0 → c 41 ≠ 2 → c 37 ≠ 0 → c 15 ≠ 0 → c 7 ≠ 2 → c 18 ≠ 1 → c 53 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k487 a0 hu a4 a1)
   k491 p0 a0 a2 a4 a3 a5 a6 a7
  have k501:c 53 = 2 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k495 hu a0 a1)
   let p1:=fun hu=>k358 p0 hu
   let p2:=fun hu=>k351 hu a1
   let p3:=fun hu=>k498 hu p1 p2
   let p4:=nn (fun hu=>k496 hu p3 a0 a1)
   let p5:=fun hu=>k256 hu p4
   let p6:=fun hu=>k262 hu a1
   let p7:=nn (fun hu=>k33 hu p5 p6)
   let p8:=fun hu=>k258 p7 hu
   let p9:=fun hu=>k295 hu p4
   let p10:=fun hu=>k273 hu p4
   let p11:=nn (fun hu=>k36 hu p10 p3)
   let p12:=fun hu=>k277 p11 hu
   let p13:=nn (fun hu=>k91 p12 p1 hu)
   let p14:=fun hu=>k335 hu p13
   let p15:=fun hu=>k414 hu p8 p9 p14
   let p16:=fun hu=>k371 hu
   let p17:=fun hu=>k470 hu a0 a1
   let p18:=nn (fun hu=>k94 p16 hu p17)
   let p19:=fun hu=>k227 hu p18
   let p20:=fun hu=>k341 hu a0
   let p21:=fun hu=>k308 hu a0
   let p22:=nn (fun hu=>k499 hu p14 p3 p0 p19 p20 p21 p6)
   let p23:=fun hu=>k219 p22 hu
   let p24:=fun hu=>k310 p4 hu
   let p25:=nn (fun hu=>k60 p23 p24 hu)
   let p26:=fun hu=>k323 p25 hu
   let p27:=fun hu=>k201 hu p11
   let p28:=fun hu=>k497 p3 hu a0 a1
   let p29:=nn (fun hu=>k500 hu p26 p23 p27 p28 p19 a0 p6)
   let p30:=fun hu=>k159 hu p29
   let p31:=nn (fun hu=>k11 p30 hu p28)
   let p32:=fun hu=>k157 p31 hu
   let p33:=nn (fun hu=>k388 p29 p8 p9 hu p14)
   let p34:=fun hu=>k140 p33 hu
   k43 p15 p32 p34
  have k502:c 15 = 2 → c 48 ≠ 1 → c 41 = 0 → c 7 ≠ 2 → c 47 ≠ 1 → c 15 ≠ 0 → c 44 ≠ 0 → c 43 ≠ 2 → c 32 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k200 a0 hu
   let p1:=fun hu=>k440 hu a5 a1 p0
   let p2:=fun hu=>k209 a0 hu
   let p3:=nn (fun hu=>k86 hu a1 p2)
   let p4:=fun hu=>k235 hu p3
   let p5:=nn (fun hu=>k488 a2 a3 a6 a8 p4 hu)
   let p6:=fun hu=>k329 p5 hu
   let p7:=nn (fun hu=>k88 p1 hu p6)
   let p8:=fun hu=>k187 hu p7
   let p9:=fun hu=>k211 hu p7
   let p10:=nn (fun hu=>k21 hu p9 p0)
   let p11:=fun hu=>k213 p10 hu
   let p12:=nn (fun hu=>k95 p11 hu a9)
   let p13:=fun hu=>k340 hu p12
   let p14:=nn (fun hu=>k76 hu p13 a7)
   let p15:=fun hu=>k336 p14 hu
   let p16:=nn (fun hu=>k84 p15 a4 hu)
   let p17:=fun hu=>k185 hu p16
   let p18:=nn (fun hu=>k15 hu p8 p17)
   let p19:=fun hu=>k180 p18 hu
   let p20:=fun hu=>k364 hu
   let p21:=fun hu=>k250 hu p16
   let p22:=nn (fun hu=>k30 p20 hu p21)
   let p23:=fun hu=>k247 p22 hu
   let p24:=fun hu=>k287 hu p5
   k41 p19 p23 p24
  have k503:c 16 = 0 → c 40 = 2 → c 18 = 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=fun hu=>k329 a1 hu
   let p2:=nn (fun hu=>k88 p0 hu p1)
   let p3:=fun hu=>k187 hu p2
   let p4:=fun hu=>k213 a0 hu
   let p5:=nn (fun hu=>k95 p4 hu a3)
   let p6:=fun hu=>k340 hu p5
   let p7:=fun hu=>k226 a2 hu
   let p8:=nn (fun hu=>k76 hu p6 p7)
   let p9:=fun hu=>k336 p8 hu
   let p10:=fun hu=>k371 hu
   let p11:=fun hu=>k228 a2 hu
   let p12:=nn (fun hu=>k94 p10 hu p11)
   let p13:=fun hu=>k352 hu p12
   let p14:=nn (fun hu=>k84 p9 p13 hu)
   let p15:=fun hu=>k185 hu p14
   let p16:=nn (fun hu=>k15 hu p3 p15)
   let p17:=fun hu=>k180 p16 hu
   let p18:=fun hu=>k364 hu
   let p19:=fun hu=>k250 hu p14
   let p20:=nn (fun hu=>k30 p18 hu p19)
   let p21:=fun hu=>k247 p20 hu
   let p22:=fun hu=>k287 hu a1
   k41 p17 p21 p22
  have k504:c 47 = 2 → c 11 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k185 hu a0
   let p1:=nn (fun hu=>k15 hu a1 p0)
   let p2:=fun hu=>k180 p1 hu
   let p3:=fun hu=>k364 hu
   let p4:=fun hu=>k250 hu a0
   let p5:=nn (fun hu=>k30 p3 hu p4)
   let p6:=fun hu=>k247 p5 hu
   k41 p2 p6 a2
  have k505:c 33 = 1 → c 6 ≠ 2 → c 28 ≠ 1 → c 35 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k304 a0 hu
   let p1:=fun hu=>k151 hu a0
   let p2:=nn (fun hu=>k9 hu p1 a1)
   let p3:=fun hu=>k144 p2 hu
   let p4:=fun hu=>k360 hu
   let p5:=fun hu=>k147 p2 hu
   let p6:=nn (fun hu=>k38 p5 a2 hu)
   let p7:=fun hu=>k114 hu p6
   let p8:=nn (fun hu=>k3 p4 hu p7)
   let p9:=fun hu=>k111 p8 hu
   let p10:=nn (fun hu=>k35 p3 p9 hu)
   let p11:=fun hu=>k271 p10 hu
   let p12:=nn (fun hu=>k83 hu p0 p11)
   let p13:=fun hu=>k324 hu p12
   let p14:=nn (fun hu=>k63 p13 hu a4)
   let p15:=fun hu=>k313 hu p14
   let p16:=fun hu=>k266 hu p12
   let p17:=fun hu=>k366 hu
   let p18:=fun hu=>k254 hu p10
   let p19:=nn (fun hu=>k32 p17 hu p18)
   let p20:=fun hu=>k251 p19 hu
   let p21:=nn (fun hu=>k34 p16 p20 hu)
   let p22:=fun hu=>k265 p21 hu
   k57 a3 p15 p22
  have k506:c 40 = 2 → c 33 ≠ 2 → c 28 ≠ 1 → c 16 ≠ 1 → c 35 ≠ 0 → c 39 ≠ 2 → c 18 = 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k503 hu a0 a6 a7
   let p1:=nn (fun hu=>k21 p0 a3 hu)
   let p2:=fun hu=>k143 hu p1
   let p3:=fun hu=>k505 hu p2 a2 a4 a5
   let p4:=nn (fun hu=>k49 hu p3 a1)
   let p5:=fun hu=>k306 p4 hu
   let p6:=nn (fun hu=>k95 p5 hu a7)
   let p7:=fun hu=>k340 hu p6
   let p8:=fun hu=>k226 a6 hu
   let p9:=nn (fun hu=>k76 hu p7 p8)
   let p10:=fun hu=>k371 hu
   let p11:=fun hu=>k228 a6 hu
   let p12:=nn (fun hu=>k94 p10 hu p11)
   let p13:=fun hu=>k352 hu p12
   let p14:=fun hu=>k190 hu p6
   let p15:=fun hu=>k287 hu a0
   let p16:=fun hu=>k504 hu p14 p15
   let p17:=nn (fun hu=>k84 hu p13 p16)
   k336 p9 p17
  have k507:c 49 = 0 → c 33 ≠ 2 → c 28 ≠ 1 → c 48 ≠ 1 → c 35 ≠ 0 → c 47 ≠ 1 → c 39 ≠ 2 → c 15 ≠ 0 → c 43 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k440 a0 a7 a3 hu)
   let p1:=fun hu=>k143 hu p0
   let p2:=fun hu=>k505 hu p1 a2 a4 a6
   let p3:=nn (fun hu=>k49 hu p2 a1)
   let p4:=fun hu=>k306 p3 hu
   let p5:=nn (fun hu=>k95 p4 hu a9)
   let p6:=fun hu=>k340 hu p5
   let p7:=nn (fun hu=>k76 hu p6 a8)
   let p8:=fun hu=>k336 p7 hu
   let p9:=fun hu=>k186 hu a0
   let p10:=fun hu=>k190 hu p5
   let p11:=nn (fun hu=>k15 p9 p10 hu)
   let p12:=fun hu=>k185 p11 hu
   k84 p8 a5 p12
  have k508:c 33 ≠ 2 → c 48 ≠ 1 → c 41 = 0 → c 7 ≠ 2 → c 39 ≠ 2 → c 15 ≠ 0 → c 44 ≠ 0 → c 32 ≠ 1 → c 18 = 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k371 hu
   let p1:=fun hu=>k228 a8 hu
   let p2:=nn (fun hu=>k94 p0 hu p1)
   let p3:=fun hu=>k352 hu p2
   let p4:=fun hu=>k226 a8 hu
   let p5:=fun hu=>k502 hu a1 a2 a3 p3 a5 a6 p4 a7 a9
   let p6:=nn (fun hu=>k18 a5 hu p5)
   let p7:=fun hu=>k205 p6 hu
   let p8:=fun hu=>k315 hu a2
   let p9:=fun hu=>k507 hu a0 p7 a1 p8 p3 a4 a5 p4 a9
   let p10:=fun hu=>k199 p6 hu
   let p11:=fun hu=>k506 hu a0 p7 p10 p8 a4 a8 a9
   let p12:=nn (fun hu=>k488 a2 a3 a6 a7 hu p11)
   let p13:=fun hu=>k229 p12 hu
   let p14:=nn (fun hu=>k67 p13 hu p11)
   let p15:=fun hu=>k328 p14 hu
   let p16:=fun hu=>k235 p12 hu
   let p17:=nn (fun hu=>k86 p16 a1 hu)
   let p18:=fun hu=>k356 p17 hu
   k88 p9 p15 p18
  have k509:c 41 = 0 → c 7 ≠ 2 → c 39 ≠ 2 → c 50 ≠ 0 → c 15 ≠ 0 → c 44 ≠ 0 → c 32 ≠ 1 → c 18 = 2 → c 2 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k159 hu a0
   let p1:=nn (fun hu=>k11 p0 hu a1)
   let p2:=fun hu=>k157 p1 hu
   let p3:=fun hu=>k297 hu a0
   let p4:=nn (fun hu=>k45 p3 a6 hu)
   let p5:=fun hu=>k290 hu p4
   let p6:=nn (fun hu=>k43 hu p2 p5)
   let p7:=nn (fun hu=>k414 p6 a5 a6 hu)
   let p8:=fun hu=>k335 p7 hu
   let p9:=nn (fun hu=>k91 a3 hu p8)
   let p10:=fun hu=>k358 hu p9
   let p11:=nn (fun hu=>k508 hu p10 a0 a1 a2 a4 a5 a6 a7 a9)
   let p12:=fun hu=>k120 hu p11
   let p13:=nn (fun hu=>k4 a8 hu p12)
   let p14:=fun hu=>k125 p13 hu
   let p15:=fun hu=>k226 a7 hu
   let p16:=nn (fun hu=>k76 hu p14 p15)
   let p17:=fun hu=>k339 p16 hu
   let p18:=nn (fun hu=>k95 p17 hu a9)
   let p19:=fun hu=>k190 hu p18
   let p20:=fun hu=>k336 p16 hu
   let p21:=fun hu=>k371 hu
   let p22:=fun hu=>k228 a7 hu
   let p23:=nn (fun hu=>k94 p21 hu p22)
   let p24:=fun hu=>k352 hu p23
   let p25:=nn (fun hu=>k84 p20 p24 hu)
   let p26:=fun hu=>k185 hu p25
   let p27:=nn (fun hu=>k15 hu p19 p26)
   let p28:=fun hu=>k186 p27 hu
   let p29:=nn (fun hu=>k504 p25 p19 hu)
   let p30:=fun hu=>k287 p29 hu
   let p31:=nn (fun hu=>k488 a0 a1 a5 a6 hu p30)
   let p32:=fun hu=>k229 p31 hu
   let p33:=nn (fun hu=>k67 p32 hu p30)
   let p34:=fun hu=>k328 p33 hu
   let p35:=fun hu=>k235 p31 hu
   let p36:=nn (fun hu=>k86 p35 p10 hu)
   let p37:=fun hu=>k356 p36 hu
   k88 p28 p34 p37
  have k510:c 49 = 0 → c 48 ≠ 1 → c 41 ≠ 0 → c 7 ≠ 2 → c 50 ≠ 0 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k472 hu a3 a0 a1
   let p1:=fun hu=>k354 hu a0
   let p2:=nn (fun hu=>k86 p1 a1 hu)
   let p3:=fun hu=>k359 p2 hu
   let p4:=nn (fun hu=>k91 a4 hu p3)
   let p5:=fun hu=>k334 hu p4
   let p6:=nn (fun hu=>k72 p0 p5 hu)
   let p7:=nn (fun hu=>k436 p6 a3 a2 a5 hu)
   let p8:=fun hu=>k460 hu a2 a3 p5 a5
   let p9:=nn (fun hu=>k455 a0 p8 hu a1)
   k135 p7 p9
  have k511:c 40 ≠ 2 → c 29 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k67 hu a2 a0)
   let p1:=fun hu=>k285 hu p0
   let p2:=fun hu=>k374 hu a0
   k41 p1 p2 a1
  have k512:c 7 ≠ 2 → c 41 ≠ 2 → c 39 ≠ 2 → c 50 ≠ 0 → c 15 ≠ 0 → c 44 ≠ 0 → c 32 ≠ 1 → c 18 = 2 → c 2 ≠ 0 → c 27 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k509 hu a0 a2 a3 a4 a5 a6 a7 a8 a10
   let p1:=nn (fun hu=>k487 p0 hu a0 a1)
   let p2:=fun hu=>k312 p1 hu
   let p3:=nn (fun hu=>k68 p0 hu a1)
   let p4:=fun hu=>k316 hu p3
   let p5:=nn (fun hu=>k418 p4 hu p0 a0)
   let p6:=fun hu=>k268 p5 hu
   let p7:=nn (fun hu=>k63 p2 hu a2)
   let p8:=fun hu=>k122 hu p7
   let p9:=fun hu=>k395 hu p2 p6 p8
   let p10:=nn (fun hu=>k4 a8 p8 hu)
   let p11:=fun hu=>k120 p10 hu
   let p12:=nn (fun hu=>k49 p9 hu p11)
   let p13:=fun hu=>k307 p12 hu
   let p14:=nn (fun hu=>k95 hu p13 a10)
   let p15:=fun hu=>k189 hu p14
   let p16:=nn (fun hu=>k401 p5 p2 p8 hu p11)
   let p17:=nn (fun hu=>k394 p16 hu a9)
   let p18:=fun hu=>k208 p17 hu
   let p19:=fun hu=>k510 hu p18 p0 a0 a3 a5
   let p20:=fun hu=>k151 hu p12
   let p21:=fun hu=>k325 p7 hu
   let p22:=nn (fun hu=>k83 hu p21 p6)
   let p23:=fun hu=>k269 hu p22
   let p24:=fun hu=>k366 hu
   let p25:=fun hu=>k252 hu p5
   let p26:=nn (fun hu=>k32 p24 hu p25)
   let p27:=fun hu=>k253 p26 hu
   let p28:=nn (fun hu=>k35 p23 p27 hu)
   let p29:=fun hu=>k146 hu p28
   let p30:=nn (fun hu=>k9 hu p20 p29)
   let p31:=fun hu=>k141 p30 hu
   let p32:=fun hu=>k199 p17 hu
   let p33:=nn (fun hu=>k21 p31 p32 hu)
   let p34:=fun hu=>k212 p33 hu
   let p35:=nn (fun hu=>k88 p19 hu p34)
   let p36:=fun hu=>k187 hu p35
   let p37:=nn (fun hu=>k15 p15 p36 hu)
   let p38:=fun hu=>k182 p37 hu
   let p39:=fun hu=>k328 hu p35
   let p40:=nn (fun hu=>k511 hu p38 p39)
   let p41:=nn (fun hu=>k460 p40 p0 a0 hu a5)
   let p42:=fun hu=>k233 hu p41
   let p43:=fun hu=>k231 hu p40
   let p44:=nn (fun hu=>k27 hu p42 p43)
   let p45:=fun hu=>k235 p44 hu
   let p46:=fun hu=>k334 p41 hu
   let p47:=nn (fun hu=>k91 a3 p46 hu)
   let p48:=fun hu=>k359 hu p47
   k86 p45 p18 p48
  have k513:c 40 = 2 → c 49 = 1 → c 25 ≠ 2 → c 39 ≠ 2 → c 15 ≠ 0 → c 18 = 2 → c 2 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k371 hu
   let p2:=fun hu=>k228 a5 hu
   let p3:=nn (fun hu=>k94 p1 hu p2)
   let p4:=fun hu=>k352 hu p3
   let p5:=fun hu=>k187 hu a1
   let p6:=fun hu=>k287 hu a0
   let p7:=fun hu=>k504 hu p5 p6
   let p8:=nn (fun hu=>k84 hu p4 p7)
   let p9:=fun hu=>k336 hu p8
   let p10:=fun hu=>k226 a5 hu
   let p11:=nn (fun hu=>k76 p9 hu p10)
   let p12:=fun hu=>k340 p11 hu
   let p13:=nn (fun hu=>k95 hu p12 a7)
   let p14:=fun hu=>k306 hu p13
   let p15:=fun hu=>k125 hu p11
   let p16:=nn (fun hu=>k4 a6 p15 hu)
   let p17:=fun hu=>k120 p16 hu
   let p18:=nn (fun hu=>k49 p14 hu p17)
   let p19:=fun hu=>k151 hu p18
   let p20:=fun hu=>k503 hu a0 a5 a7
   let p21:=fun hu=>k211 hu a1
   let p22:=nn (fun hu=>k21 p20 p21 hu)
   let p23:=fun hu=>k143 hu p22
   let p24:=nn (fun hu=>k9 hu p19 p23)
   let p25:=fun hu=>k147 p24 hu
   let p26:=fun hu=>k200 hu p22
   let p27:=nn (fun hu=>k18 a4 hu p26)
   let p28:=fun hu=>k205 p27 hu
   let p29:=nn (fun hu=>k38 p25 p28 hu)
   let p30:=fun hu=>k114 hu p29
   let p31:=nn (fun hu=>k3 p0 hu p30)
   let p32:=fun hu=>k144 p24 hu
   let p33:=fun hu=>k366 hu
   let p34:=nn (fun hu=>k506 a0 p17 p28 p21 hu a3 a5 a7)
   let p35:=fun hu=>k263 hu p34
   let p36:=nn (fun hu=>k34 p35 hu a2)
   let p37:=fun hu=>k251 hu p36
   let p38:=nn (fun hu=>k32 p33 p37 hu)
   let p39:=fun hu=>k254 p38 hu
   let p40:=nn (fun hu=>k35 p32 hu p39)
   k111 p31 p40
  have k514:c 49 = 1 → c 25 ≠ 2 → c 7 = 2 → c 39 ≠ 2 → c 15 ≠ 0 → c 18 = 2 → c 34 = 1 → c 2 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k328 hu a0
   let p1:=fun hu=>k501 hu a8
   let p2:=fun hu=>k513 hu a0 a1 a3 a4 a5 a7 p1
   let p3:=nn (fun hu=>k67 hu p0 p2)
   let p4:=fun hu=>k229 hu p3
   let p5:=fun hu=>k361 hu
   let p6:=fun hu=>k130 hu a2
   let p7:=nn (fun hu=>k6 hu p5 p6)
   let p8:=fun hu=>k127 p7 hu
   let p9:=fun hu=>k464 hu p2 p8
   let p10:=nn (fun hu=>k27 p4 p9 hu)
   let p11:=fun hu=>k295 hu a6
   let p12:=fun hu=>k256 hu a6
   let p13:=fun hu=>k262 hu a8
   let p14:=nn (fun hu=>k33 hu p12 p13)
   let p15:=fun hu=>k258 p14 hu
   let p16:=nn (fun hu=>k466 hu p9 a2 p11 p15)
   k234 p10 p16
  have k515:c 53 = 0 → c 28 ≠ 1 → c 49 = 0 → c 48 ≠ 1 → c 25 ≠ 2 → c 47 ≠ 1 → c 39 ≠ 2 → c 15 ≠ 0 → c 43 ≠ 2 → c 2 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k306 hu a0
   let p2:=fun hu=>k339 hu a0
   let p3:=nn (fun hu=>k76 p2 hu a8)
   let p4:=fun hu=>k125 hu p3
   let p5:=nn (fun hu=>k4 a9 p4 hu)
   let p6:=fun hu=>k120 p5 hu
   let p7:=nn (fun hu=>k49 p1 hu p6)
   let p8:=fun hu=>k151 hu p7
   let p9:=nn (fun hu=>k440 a2 a7 a3 hu)
   let p10:=fun hu=>k143 hu p9
   let p11:=nn (fun hu=>k9 hu p8 p10)
   let p12:=fun hu=>k147 p11 hu
   let p13:=nn (fun hu=>k38 p12 a1 hu)
   let p14:=fun hu=>k114 hu p13
   let p15:=nn (fun hu=>k3 p0 hu p14)
   let p16:=fun hu=>k144 p11 hu
   let p17:=fun hu=>k366 hu
   let p18:=nn (fun hu=>k507 a2 p6 a1 a3 hu a5 a6 a7 a8 a10)
   let p19:=fun hu=>k263 hu p18
   let p20:=nn (fun hu=>k34 p19 hu a4)
   let p21:=fun hu=>k251 hu p20
   let p22:=nn (fun hu=>k32 p17 p21 hu)
   let p23:=fun hu=>k254 p22 hu
   let p24:=nn (fun hu=>k35 p16 hu p23)
   k111 p15 p24
  have k516:c 19 ≠ 1 → c 49 ≠ 1 → c 25 ≠ 2 → c 7 = 2 → c 47 ≠ 1 → c 39 ≠ 2 → c 50 ≠ 0 → c 15 ≠ 0 → c 43 ≠ 2 → c 34 = 1 → c 2 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k262 hu a11
   let p1:=nn (fun hu=>k494 a9 hu a0 a3 p0)
   let p2:=fun hu=>k234 hu p1
   let p3:=nn (fun hu=>k27 hu a0 p2)
   let p4:=fun hu=>k235 p3 hu
   let p5:=fun hu=>k335 p1 hu
   let p6:=nn (fun hu=>k91 a6 hu p5)
   let p7:=fun hu=>k358 hu p6
   let p8:=nn (fun hu=>k86 p4 p7 hu)
   let p9:=fun hu=>k209 hu p8
   let p10:=nn (fun hu=>k18 a7 hu p9)
   let p11:=fun hu=>k205 p10 hu
   let p12:=fun hu=>k295 hu a9
   let p13:=fun hu=>k256 hu a9
   let p14:=nn (fun hu=>k33 hu p13 p0)
   let p15:=fun hu=>k258 p14 hu
   let p16:=fun hu=>k469 hu a3 p12 p7 p15
   let p17:=nn (fun hu=>k88 hu a1 p16)
   let p18:=fun hu=>k501 hu a11
   let p19:=fun hu=>k515 hu p11 p17 p7 a2 a4 a5 a7 a8 a10 p18
   let p20:=nn (fun hu=>k95 p19 hu p18)
   let p21:=fun hu=>k340 hu p20
   let p22:=nn (fun hu=>k76 hu p21 a8)
   let p23:=fun hu=>k336 p22 hu
   let p24:=fun hu=>k186 hu p17
   let p25:=fun hu=>k190 hu p20
   let p26:=nn (fun hu=>k15 p24 p25 hu)
   let p27:=fun hu=>k185 p26 hu
   k84 p23 a4 p27
  have k517:c 25 ≠ 2 → c 7 = 2 → c 39 ≠ 2 → c 50 ≠ 0 → c 15 ≠ 0 → c 18 = 2 → c 34 = 1 → c 2 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k514 hu a0 a1 a2 a4 a5 a6 a7 a8
   let p1:=fun hu=>k295 hu a6
   let p2:=fun hu=>k371 hu
   let p3:=fun hu=>k228 a5 hu
   let p4:=nn (fun hu=>k94 p2 hu p3)
   let p5:=fun hu=>k352 hu p4
   let p6:=fun hu=>k226 a5 hu
   let p7:=nn (fun hu=>k516 hu p0 a0 a1 p5 a2 a3 a4 p6 a6 a7 a8)
   let p8:=fun hu=>k236 p7 hu
   let p9:=fun hu=>k256 hu a6
   let p10:=fun hu=>k262 hu a8
   let p11:=nn (fun hu=>k33 hu p9 p10)
   let p12:=fun hu=>k258 p11 hu
   let p13:=fun hu=>k469 hu a1 p1 p8 p12
   let p14:=nn (fun hu=>k88 hu p0 p13)
   let p15:=nn (fun hu=>k440 p14 a4 p8 hu)
   let p16:=fun hu=>k200 hu p15
   let p17:=nn (fun hu=>k18 a4 hu p16)
   let p18:=fun hu=>k205 p17 hu
   let p19:=fun hu=>k501 hu a8
   let p20:=fun hu=>k515 hu p18 p14 p8 a0 p5 a2 a4 p6 a7 p19
   let p21:=nn (fun hu=>k95 p20 hu p19)
   let p22:=fun hu=>k340 hu p21
   let p23:=nn (fun hu=>k76 hu p22 p6)
   let p24:=fun hu=>k190 hu p21
   let p25:=fun hu=>k361 hu
   let p26:=fun hu=>k130 hu a1
   let p27:=nn (fun hu=>k6 hu p25 p26)
   let p28:=fun hu=>k127 p27 hu
   let p29:=nn (fun hu=>k464 p7 hu p28)
   let p30:=fun hu=>k287 hu p29
   let p31:=fun hu=>k504 hu p24 p30
   let p32:=nn (fun hu=>k84 hu p5 p31)
   k336 p23 p32
  have k518:c 15 = 1 → c 49 ≠ 1 → c 35 ≠ 0 → c 7 = 2 → c 47 ≠ 1 → c 39 ≠ 2 → c 15 ≠ 0 → c 44 ≠ 0 → c 43 ≠ 2 → c 32 ≠ 1 → c 2 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=fun hu=>k469 hu a3 a9 p0 a7
   let p2:=nn (fun hu=>k88 hu a1 p1)
   let p3:=fun hu=>k186 hu p2
   let p4:=fun hu=>k205 a0 hu
   let p5:=nn (fun hu=>k507 p2 hu p4 p0 a2 a4 a5 a6 a8 a11)
   let p6:=fun hu=>k120 hu p5
   let p7:=nn (fun hu=>k4 a10 hu p6)
   let p8:=fun hu=>k125 p7 hu
   let p9:=nn (fun hu=>k76 hu p8 a8)
   let p10:=fun hu=>k339 p9 hu
   let p11:=nn (fun hu=>k95 p10 hu a11)
   let p12:=fun hu=>k190 hu p11
   let p13:=fun hu=>k336 p9 hu
   let p14:=nn (fun hu=>k84 p13 a4 hu)
   let p15:=fun hu=>k185 hu p14
   k15 p3 p12 p15
  have k519:c 48 = 1 → c 7 = 2 → c 50 ≠ 0 → c 34 = 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k236 hu a0
   let p1:=nn (fun hu=>k494 a3 hu p0 a1 a4)
   let p2:=fun hu=>k358 a0 hu
   let p3:=nn (fun hu=>k91 a2 p2 hu)
   k335 p1 p3
  have k520:c 40 = 2 → c 11 ≠ 1 → c 28 ≠ 1 → c 16 ≠ 1 → c 35 ≠ 0 → c 39 ≠ 2 → c 18 = 2 → c 2 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k371 hu
   let p1:=fun hu=>k228 a6 hu
   let p2:=nn (fun hu=>k94 p0 hu p1)
   let p3:=fun hu=>k352 hu p2
   let p4:=fun hu=>k287 hu a0
   let p5:=fun hu=>k504 hu a1 p4
   let p6:=nn (fun hu=>k84 hu p3 p5)
   let p7:=fun hu=>k336 hu p6
   let p8:=nn (fun hu=>k506 a0 hu a2 a3 a4 a5 a6 a8)
   let p9:=fun hu=>k120 hu p8
   let p10:=nn (fun hu=>k4 a7 hu p9)
   let p11:=fun hu=>k125 p10 hu
   let p12:=fun hu=>k226 a6 hu
   k76 p7 p11 p12
  have k521:c 17 = 0 → c 18 ≠ 1 → c 27 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 hu a3
   let p1:=nn (fun hu=>k476 a0 hu a1 p0)
   let p2:=fun hu=>k273 hu p1
   let p3:=nn (fun hu=>k36 hu p2 a2)
   let p4:=fun hu=>k201 hu p3
   let p5:=fun hu=>k219 a0 hu
   let p6:=fun hu=>k310 p1 hu
   let p7:=nn (fun hu=>k60 p5 p6 hu)
   let p8:=fun hu=>k323 p7 hu
   let p9:=fun hu=>k320 p7 hu
   let p10:=fun hu=>k277 p3 hu
   let p11:=fun hu=>k256 hu p1
   let p12:=nn (fun hu=>k33 hu p11 p0)
   let p13:=fun hu=>k258 p12 hu
   let p14:=fun hu=>k295 hu p1
   let p15:=fun hu=>k216 a0 hu
   let p16:=nn (fun hu=>k25 p15 a1 hu)
   let p17:=fun hu=>k115 hu a0
   let p18:=fun hu=>k501 hu a3
   let p19:=nn (fun hu=>k512 hu p8 p9 p10 p4 p13 p14 p16 p17 a2 p18)
   let p20:=nn (fun hu=>k517 hu p19 p9 p10 p4 p16 p1 p17 a3)
   let p21:=fun hu=>k155 p19 hu
   let p22:=nn (fun hu=>k467 p20 hu p21)
   let p23:=fun hu=>k242 hu p22
   let p24:=fun hu=>k316 p22 hu
   let p25:=nn (fun hu=>k68 hu p24 p8)
   let p26:=fun hu=>k297 hu p25
   let p27:=nn (fun hu=>k45 p26 p14 hu)
   let p28:=fun hu=>k240 hu p27
   let p29:=nn (fun hu=>k29 hu p23 p28)
   let p30:=fun hu=>k244 p29 hu
   let p31:=fun hu=>k519 hu p19 p10 p1 p0
   let p32:=nn (fun hu=>k86 p30 p31 hu)
   let p33:=fun hu=>k209 hu p32
   let p34:=nn (fun hu=>k18 p4 hu p33)
   let p35:=fun hu=>k58 hu p22
   let p36:=fun hu=>k371 hu
   let p37:=fun hu=>k228 p16 hu
   let p38:=nn (fun hu=>k94 p36 hu p37)
   let p39:=fun hu=>k352 hu p38
   let p40:=fun hu=>k226 p16 hu
   let p41:=nn (fun hu=>k518 p34 hu p35 p19 p39 p9 p4 p13 p40 p14 p17 p18)
   let p42:=fun hu=>k328 hu p41
   let p43:=fun hu=>k187 hu p41
   let p44:=fun hu=>k205 p34 hu
   let p45:=fun hu=>k199 p34 hu
   let p46:=fun hu=>k520 hu p43 p44 p45 p35 p9 p16 p17 p18
   let p47:=nn (fun hu=>k67 hu p42 p46)
   let p48:=fun hu=>k229 hu p47
   let p49:=fun hu=>k361 hu
   let p50:=fun hu=>k130 hu p19
   let p51:=nn (fun hu=>k6 hu p49 p50)
   let p52:=fun hu=>k127 p51 hu
   let p53:=fun hu=>k464 hu p46 p52
   let p54:=fun hu=>k237 hu p32
   k27 p48 p53 p54
  have k522:c 30 = 2 → c 42 ≠ 0 → c 50 ≠ 0 → c 5 ≠ 0 → c 19 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k140 hu a0
   let p1:=nn (fun hu=>k7 a3 hu p0)
   let p2:=fun hu=>k136 p1 hu
   let p3:=nn (fun hu=>k27 hu p2 a4)
   let p4:=fun hu=>k235 p3 hu
   let p5:=fun hu=>k293 a0 hu
   let p6:=nn (fun hu=>k72 a1 hu p5)
   let p7:=fun hu=>k334 p6 hu
   let p8:=nn (fun hu=>k91 a2 p7 hu)
   let p9:=fun hu=>k359 hu p8
   k86 p4 a5 p9
  have k523:c 7 = 0 → c 30 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=nn (fun hu=>k43 p0 hu a1)
   let p2:=fun hu=>k139 hu p1
   let p3:=fun hu=>k129 hu a0
   let p4:=fun hu=>k361 hu
   let p5:=nn (fun hu=>k6 p3 p4 hu)
   let p6:=fun hu=>k128 p5 hu
   k7 a2 p2 p6
  have k524:c 42 ≠ 2 → c 32 ≠ 1 → c 42 ≠ 0 → c 7 = 2 → c 34 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k72 a2 hu a0)
   let p1:=fun hu=>k233 hu p0
   let p2:=nn (fun hu=>k397 a3 hu p1 a0)
   let p3:=fun hu=>k288 p2 hu
   let p4:=fun hu=>k494 hu a0 p1 a3 a5
   let p5:=nn (fun hu=>k53 a4 p4 hu)
   let p6:=fun hu=>k296 hu p5
   k45 p3 a1 p6
  have k525:c 44 = 0 → c 34 ≠ 0 → c 32 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k258 hu a0
   let p1:=nn (fun hu=>k33 p0 hu a3)
   let p2:=fun hu=>k256 p1 hu
   let p3:=fun hu=>k300 hu a0
   let p4:=nn (fun hu=>k45 p3 a2 hu)
   let p5:=fun hu=>k296 p4 hu
   k53 a1 p2 p5
  have k526:c 15 = 1 → c 39 ≠ 2 → c 33 = 1 → c 16 ≠ 0 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=nn (fun hu=>k505 a2 hu p0 a4 a1)
   let p2:=fun hu=>k199 a0 hu
   let p3:=nn (fun hu=>k21 a3 p2 hu)
   k143 p1 p3
  have k527:c 7 ≠ 2 → c 49 ≠ 1 → c 48 ≠ 2 → c 16 ≠ 2 → c 50 ≠ 0 → c 15 ≠ 0 → c 44 ≠ 0 → c 32 ≠ 1 → c 41 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k159 hu a8
   let p1:=nn (fun hu=>k11 p0 hu a0)
   let p2:=fun hu=>k157 p1 hu
   let p3:=fun hu=>k297 hu a8
   let p4:=nn (fun hu=>k45 p3 a7 hu)
   let p5:=fun hu=>k290 hu p4
   let p6:=nn (fun hu=>k43 hu p2 p5)
   let p7:=nn (fun hu=>k414 p6 a6 a7 hu)
   let p8:=fun hu=>k335 p7 hu
   let p9:=nn (fun hu=>k91 a4 hu p8)
   let p10:=fun hu=>k358 hu p9
   let p11:=nn (fun hu=>k86 hu p10 a2)
   let p12:=fun hu=>k235 hu p11
   let p13:=fun hu=>k440 hu a5 p10 a3
   let p14:=nn (fun hu=>k88 p13 a1 hu)
   let p15:=fun hu=>k329 hu p14
   k488 a8 a0 a6 a7 p12 p15
  have k528:c 32 = 1 → c 34 ≠ 0 → c 50 ≠ 0 → c 48 ≠ 1 → c 30 ≠ 2 → c 44 ≠ 0 → c 16 = 2 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k289 hu a0
   let p1:=nn (fun hu=>k43 hu p0 a4)
   let p2:=fun hu=>k291 p1 hu
   let p3:=fun hu=>k301 a0 hu
   let p4:=nn (fun hu=>k79 a5 p3 hu)
   let p5:=fun hu=>k332 hu p4
   let p6:=nn (fun hu=>k72 p2 hu p5)
   let p7:=fun hu=>k334 p6 hu
   let p8:=nn (fun hu=>k91 a2 p7 hu)
   let p9:=fun hu=>k359 hu p8
   let p10:=nn (fun hu=>k86 hu a3 p9)
   let p11:=fun hu=>k354 p10 hu
   let p12:=fun hu=>k212 a6 hu
   let p13:=nn (fun hu=>k88 p11 hu p12)
   let p14:=fun hu=>k187 hu p13
   let p15:=fun hu=>k235 hu p10
   let p16:=fun hu=>k233 hu p6
   let p17:=nn (fun hu=>k27 p15 p16 hu)
   let p18:=fun hu=>k231 p17 hu
   let p19:=fun hu=>k328 hu p13
   let p20:=nn (fun hu=>k511 p18 hu p19)
   let p21:=fun hu=>k182 hu p20
   let p22:=nn (fun hu=>k15 hu p14 p21)
   let p23:=fun hu=>k189 p22 hu
   let p24:=fun hu=>k215 a6 hu
   let p25:=nn (fun hu=>k95 p23 hu p24)
   let p26:=fun hu=>k340 hu p25
   let p27:=fun hu=>k183 p22 hu
   let p28:=fun hu=>k374 hu p18
   let p29:=fun hu=>k404 hu p28 p21
   let p30:=nn (fun hu=>k84 p27 p29 hu)
   let p31:=fun hu=>k338 hu p30
   let p32:=nn (fun hu=>k76 hu p26 p31)
   let p33:=fun hu=>k124 hu p32
   let p34:=fun hu=>k295 a0 hu
   let p35:=fun hu=>k371 hu
   let p36:=fun hu=>k353 p30 hu
   let p37:=nn (fun hu=>k94 p35 hu p36)
   let p38:=fun hu=>k227 hu p37
   let p39:=nn (fun hu=>k53 a1 p34 hu)
   let p40:=fun hu=>k257 hu p39
   let p41:=fun hu=>k476 hu p34 p38 p40
   let p42:=fun hu=>k478 hu p41 p38 p31
   let p43:=nn (fun hu=>k4 p33 p42 hu)
   let p44:=fun hu=>k311 p39 hu
   let p45:=nn (fun hu=>k60 a7 hu p44)
   let p46:=fun hu=>k220 hu p45
   let p47:=nn (fun hu=>k23 p41 p46 hu)
   k117 p43 p47
  have k529:c 43 = 0 → c 40 = 2 → c 25 ≠ 2 → c 49 = 1 → c 18 ≠ 1 → c 39 ≠ 2 → c 15 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k224 hu a0
   let p1:=fun hu=>k124 hu a0
   let p2:=fun hu=>k513 a1 a3 a2 a5 a6 hu p1 a7
   k25 p0 a4 p2
  have k530:c 26 = 1 → c 28 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k145 hu a0
   let p1:=nn (fun hu=>k9 hu p0 a2)
   let p2:=fun hu=>k147 p1 hu
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k111 hu a0
   let p5:=nn (fun hu=>k3 p3 p4 hu)
   let p6:=fun hu=>k114 p5 hu
   k38 p2 a1 p6
  have k531:c 2 = 0 → c 39 ≠ 2 → c 46 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=nn (fun hu=>k63 p0 hu a1)
   let p2:=fun hu=>k325 p1 hu
   let p3:=fun hu=>k118 a0 hu
   let p4:=nn (fun hu=>k49 p3 a3 hu)
   let p5:=fun hu=>k305 p4 hu
   k83 a2 p2 p5
  have k532:c 2 = 1 → c 40 = 2 → c 2 ≠ 0 → c 18 ≠ 1 → c 39 ≠ 2 → c 17 ≠ 2 → c 11 ≠ 1 → c 28 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=nn (fun hu=>k23 hu p0 a5)
   let p2:=fun hu=>k216 p1 hu
   let p3:=fun hu=>k22 hu a8
   let p4:=fun hu=>k122 a0 hu
   let p5:=nn (fun hu=>k63 hu p4 a4)
   let p6:=fun hu=>k312 hu p5
   let p7:=fun hu=>k215 a8 hu
   let p8:=fun hu=>k520 a1 a6 a7 p3 p6 a4 hu a2 p7
   k25 p2 a3 p8
  have k533:c 32 = 2 → c 7 ≠ 0 → c 20 ≠ 1 → c 19 ≠ 0 → c 40 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k240 hu a0
   let p1:=nn (fun hu=>k29 hu a2 p0)
   let p2:=fun hu=>k244 p1 hu
   let p3:=nn (fun hu=>k86 p2 a5 hu)
   let p4:=fun hu=>k237 hu p3
   let p5:=nn (fun hu=>k27 a3 hu p4)
   let p6:=nn (fun hu=>k464 p5 a4 hu)
   let p7:=fun hu=>k138 p6 hu
   let p8:=fun hu=>k290 hu a0
   let p9:=nn (fun hu=>k43 p7 hu p8)
   let p10:=fun hu=>k157 hu p9
   let p11:=fun hu=>k127 hu p6
   let p12:=fun hu=>k361 hu
   let p13:=nn (fun hu=>k6 p11 p12 hu)
   let p14:=fun hu=>k130 p13 hu
   k11 a1 p10 p14
  have k534:c 19 = 1 → c 42 ≠ 0 → c 30 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k464 a0 a3 hu)
   let p1:=fun hu=>k138 p0 hu
   let p2:=fun hu=>k233 a0 hu
   let p3:=nn (fun hu=>k72 a1 p2 hu)
   let p4:=fun hu=>k293 hu p3
   k43 p1 a2 p4
  have k535:c 32 = 1 → c 18 ≠ 1 → c 19 ≠ 0 → c 40 ≠ 2 → c 15 = 1 → c 37 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k208 a4 hu
   let p1:=fun hu=>k301 a0 hu
   let p2:=fun hu=>k295 a0 hu
   let p3:=nn (fun hu=>k475 a5 p2 a1 hu)
   let p4:=fun hu=>k260 p3 hu
   let p5:=nn (fun hu=>k79 hu p1 p4)
   let p6:=fun hu=>k330 hu p5
   let p7:=fun hu=>k289 hu a0
   let p8:=fun hu=>k534 hu p6 p7 a3
   let p9:=nn (fun hu=>k27 a2 p8 hu)
   let p10:=fun hu=>k237 p9 hu
   let p11:=nn (fun hu=>k86 hu p0 p10)
   let p12:=fun hu=>k357 p11 hu
   let p13:=fun hu=>k234 p9 hu
   let p14:=nn (fun hu=>k72 p6 hu p13)
   let p15:=fun hu=>k334 p14 hu
   let p16:=fun hu=>k311 hu a5
   let p17:=nn (fun hu=>k53 hu p2 p16)
   let p18:=fun hu=>k272 hu p17
   let p19:=fun hu=>k202 a4 hu
   let p20:=nn (fun hu=>k36 p18 p19 hu)
   let p21:=fun hu=>k279 p20 hu
   k91 p12 p15 p21
  have k536:c 50 = 2 → c 27 ≠ 1 → c 44 = 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k279 hu a0
   let p1:=nn (fun hu=>k36 hu a1 p0)
   let p2:=fun hu=>k272 p1 hu
   let p3:=nn (fun hu=>k525 a2 p2 a3 hu)
   let p4:=fun hu=>k372 hu
   let p5:=fun hu=>k342 a2 hu
   let p6:=fun hu=>k347 hu a0
   let p7:=nn (fun hu=>k82 p5 hu p6)
   let p8:=fun hu=>k350 p7 hu
   let p9:=nn (fun hu=>k99 p4 p8 hu)
   k262 p3 p9
  have k537:c 2 = 2 → c 35 ≠ 0 → c 47 ≠ 1 → c 39 ≠ 2 → c 49 = 0 → c 48 ≠ 1 → c 28 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k440 a4 a7 a5 hu)
   let p1:=fun hu=>k120 a0 hu
   let p2:=fun hu=>k126 a0 hu
   let p3:=nn (fun hu=>k507 a4 p1 a6 a5 a1 a2 a3 a7 p2 hu)
   k215 p0 p3
  have k538:c 2 ≠ 0 → c 2 ≠ 2 → c 25 ≠ 2 → c 47 ≠ 1 → c 18 ≠ 1 → c 39 ≠ 2 → c 17 ≠ 2 → c 49 = 0 → c 48 ≠ 1 → c 28 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k186 hu a7
   let p1:=nn (fun hu=>k4 a0 hu a1)
   let p2:=fun hu=>k116 p1 hu
   let p3:=nn (fun hu=>k23 hu p2 a6)
   let p4:=fun hu=>k216 p3 hu
   let p5:=nn (fun hu=>k25 p4 a4 hu)
   let p6:=fun hu=>k226 p5 hu
   let p7:=nn (fun hu=>k440 a7 a10 a8 hu)
   let p8:=fun hu=>k215 p7 hu
   let p9:=fun hu=>k515 hu a9 a7 a8 a2 a3 a5 a10 p6 a0 p8
   let p10:=nn (fun hu=>k95 p9 hu p8)
   let p11:=fun hu=>k190 hu p10
   let p12:=nn (fun hu=>k15 p0 p11 hu)
   let p13:=fun hu=>k125 p1 hu
   let p14:=nn (fun hu=>k76 hu p13 p6)
   let p15:=fun hu=>k336 p14 hu
   let p16:=nn (fun hu=>k84 p15 a3 hu)
   k185 p12 p16
  have k539:c 35 ≠ 0 → c 35 ≠ 1 → c 47 ≠ 1 → c 18 ≠ 1 → c 39 ≠ 2 → c 17 ≠ 2 → c 49 = 0 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k208 a7 hu
   let p2:=fun hu=>k205 a7 hu
   let p3:=fun hu=>k19 hu a7
   let p4:=fun hu=>k537 hu a0 a2 a4 a6 p1 p2 p3
   let p5:=nn (fun hu=>k57 a0 a1 hu)
   let p6:=fun hu=>k265 hu p5
   let p7:=nn (fun hu=>k538 hu p4 p6 a2 a3 a4 a5 a6 p1 p2 p3)
   let p8:=fun hu=>k210 hu a6
   let p9:=fun hu=>k526 a7 a4 hu p8 a0
   let p10:=nn (fun hu=>k531 p7 a4 hu p9)
   let p11:=fun hu=>k266 hu p10
   let p12:=nn (fun hu=>k34 p11 hu p6)
   let p13:=fun hu=>k251 hu p12
   let p14:=fun hu=>k269 hu p10
   let p15:=nn (fun hu=>k440 a6 p3 p1 hu)
   let p16:=fun hu=>k143 hu p15
   let p17:=fun hu=>k530 hu p2 p16
   let p18:=nn (fun hu=>k35 p14 p17 hu)
   let p19:=fun hu=>k254 hu p18
   k32 p0 p13 p19
  have k540:c 35 ≠ 1 → c 47 ≠ 1 → c 18 ≠ 1 → c 39 ≠ 2 → c 17 ≠ 2 → c 49 = 0 → c 15 = 1 → c 7 ≠ 0 → c 30 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k205 a6 hu
   let p1:=fun hu=>k19 hu a6
   let p2:=fun hu=>k208 a6 hu
   let p3:=nn (fun hu=>k440 a5 p1 p2 hu)
   let p4:=fun hu=>k143 hu p3
   let p5:=fun hu=>k530 hu p0 p4
   let p6:=fun hu=>k366 hu
   let p7:=nn (fun hu=>k539 hu a0 a1 a2 a3 a4 a5 a6)
   let p8:=fun hu=>k263 hu p7
   let p9:=fun hu=>k315 p7 hu
   let p10:=fun hu=>k434 hu a9 a8 p9
   let p11:=nn (fun hu=>k11 a7 p10 hu)
   let p12:=fun hu=>k155 p11 hu
   let p13:=fun hu=>k467 hu a0 p12
   let p14:=nn (fun hu=>k34 p8 hu p13)
   let p15:=fun hu=>k251 hu p14
   let p16:=nn (fun hu=>k32 p6 p15 hu)
   let p17:=fun hu=>k254 p16 hu
   let p18:=nn (fun hu=>k35 hu p5 p17)
   let p19:=fun hu=>k144 hu p18
   let p20:=nn (fun hu=>k9 p19 hu p4)
   let p21:=fun hu=>k151 p20 hu
   let p22:=fun hu=>k269 p18 hu
   let p23:=fun hu=>k312 p7 hu
   let p24:=nn (fun hu=>k63 p23 hu a3)
   let p25:=fun hu=>k325 p24 hu
   let p26:=nn (fun hu=>k83 p22 p25 hu)
   let p27:=fun hu=>k305 hu p26
   let p28:=nn (fun hu=>k49 hu p21 p27)
   let p29:=fun hu=>k306 p28 hu
   let p30:=fun hu=>k215 p3 hu
   let p31:=nn (fun hu=>k95 p29 hu p30)
   let p32:=fun hu=>k340 hu p31
   let p33:=fun hu=>k531 hu a3 p22 p21
   let p34:=nn (fun hu=>k538 p33 hu p13 a1 a2 a3 a4 a5 p2 p0 p1)
   let p35:=fun hu=>k126 p34 hu
   let p36:=nn (fun hu=>k76 hu p32 p35)
   let p37:=fun hu=>k336 p36 hu
   let p38:=fun hu=>k186 hu a5
   let p39:=fun hu=>k190 hu p31
   let p40:=nn (fun hu=>k15 p38 p39 hu)
   let p41:=fun hu=>k185 p40 hu
   k84 p37 a1 p41
  have k541:c 47 ≠ 1 → c 18 ≠ 1 → c 39 ≠ 2 → c 17 ≠ 2 → c 49 = 0 → c 15 = 1 → c 7 ≠ 0 → c 30 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k186 hu a4
   let p1:=nn (fun hu=>k540 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p2:=fun hu=>k313 p1 hu
   let p3:=nn (fun hu=>k63 hu p2 a2)
   let p4:=fun hu=>k121 hu p3
   let p5:=fun hu=>k58 hu p1
   let p6:=fun hu=>k208 a5 hu
   let p7:=fun hu=>k205 a5 hu
   let p8:=fun hu=>k19 hu a5
   let p9:=fun hu=>k537 hu p5 a0 a2 a4 p6 p7 p8
   let p10:=nn (fun hu=>k4 p4 hu p9)
   let p11:=fun hu=>k125 p10 hu
   let p12:=fun hu=>k116 p10 hu
   let p13:=nn (fun hu=>k23 hu p12 a3)
   let p14:=fun hu=>k216 p13 hu
   let p15:=nn (fun hu=>k25 p14 a1 hu)
   let p16:=fun hu=>k226 p15 hu
   let p17:=nn (fun hu=>k76 hu p11 p16)
   let p18:=fun hu=>k339 p17 hu
   let p19:=nn (fun hu=>k440 a4 p8 p6 hu)
   let p20:=fun hu=>k215 p19 hu
   let p21:=nn (fun hu=>k95 p18 hu p20)
   let p22:=fun hu=>k190 hu p21
   let p23:=fun hu=>k336 p17 hu
   let p24:=nn (fun hu=>k84 p23 a0 hu)
   let p25:=fun hu=>k185 hu p24
   k15 p0 p22 p25
  have k542:c 49 = 0 → c 35 ≠ 0 → c 2 = 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k210 hu a0
   let p2:=fun hu=>k526 a4 a3 hu p1 a1
   let p3:=nn (fun hu=>k531 a2 a3 hu p2)
   let p4:=fun hu=>k269 hu p3
   let p5:=fun hu=>k205 a4 hu
   let p6:=fun hu=>k19 hu a4
   let p7:=fun hu=>k208 a4 hu
   let p8:=nn (fun hu=>k440 a0 p6 p7 hu)
   let p9:=fun hu=>k143 hu p8
   let p10:=fun hu=>k530 hu p5 p9
   let p11:=nn (fun hu=>k35 p4 p10 hu)
   let p12:=fun hu=>k254 hu p11
   let p13:=nn (fun hu=>k32 p0 hu p12)
   let p14:=fun hu=>k266 hu p3
   let p15:=fun hu=>k121 a2 hu
   let p16:=nn (fun hu=>k63 p15 hu a3)
   let p17:=fun hu=>k313 hu p16
   let p18:=nn (fun hu=>k57 a1 p17 hu)
   let p19:=fun hu=>k265 hu p18
   let p20:=nn (fun hu=>k34 p14 hu p19)
   k251 p13 p20
  have k543:c 30 = 0 → c 32 ≠ 1 → c 50 ≠ 0 → c 19 ≠ 0 → c 40 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=fun hu=>k138 hu a0
   let p2:=fun hu=>k464 hu a4 p1
   let p3:=nn (fun hu=>k27 a3 p2 hu)
   let p4:=fun hu=>k234 p3 hu
   let p5:=nn (fun hu=>k72 p0 hu p4)
   let p6:=nn (fun hu=>k414 a0 hu a1 p4)
   let p7:=fun hu=>k536 hu a5 p6 a1
   let p8:=nn (fun hu=>k91 a2 hu p7)
   k334 p5 p8
  have k544:c 7 ≠ 2 → c 7 ≠ 1 → c 33 ≠ 2 → c 6 ≠ 0 → c 2 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k5 a4 hu
   let p1:=nn (fun hu=>k11 hu a1 a0)
   let p2:=fun hu=>k159 p1 hu
   let p3:=fun hu=>k115 a4 hu
   k457 a0 a3 p0 p2 p3 a2
  have k545:c 30 = 1 → c 33 ≠ 2 → c 32 ≠ 1 → c 6 ≠ 0 → c 49 = 2 → c 2 = 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k157 hu a0
   let p2:=nn (fun hu=>k544 hu p1 a1 a3 a5)
   let p3:=fun hu=>k130 hu p2
   let p4:=nn (fun hu=>k6 hu p0 p3)
   let p5:=fun hu=>k127 p4 hu
   let p6:=fun hu=>k139 hu a0
   let p7:=nn (fun hu=>k7 p5 p6 hu)
   let p8:=fun hu=>k356 hu a4
   let p9:=nn (fun hu=>k86 hu a6 p8)
   let p10:=fun hu=>k235 hu p9
   let p11:=fun hu=>k329 hu a4
   let p12:=fun hu=>k464 hu p11 p5
   let p13:=nn (fun hu=>k27 p10 p12 hu)
   k137 p7 p13
  have k546:c 49 = 2 → c 2 = 0 → c 47 ≠ 2 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k115 a1 hu
   let p1:=fun hu=>k221 hu a3
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k217 p2 hu
   let p4:=fun hu=>k208 a4 hu
   let p5:=fun hu=>k356 hu a0
   let p6:=nn (fun hu=>k86 hu p4 p5)
   let p7:=fun hu=>k235 hu p6
   let p8:=fun hu=>k329 hu a0
   let p9:=fun hu=>k535 hu p3 p7 p8 a4 a3
   let p10:=fun hu=>k357 p6 hu
   let p11:=fun hu=>k202 a4 hu
   let p12:=fun hu=>k543 hu p9 p10 p7 p8 p11
   let p13:=fun hu=>k199 a4 hu
   let p14:=fun hu=>k212 hu a0
   let p15:=nn (fun hu=>k21 hu p13 p14)
   let p16:=fun hu=>k213 p15 hu
   let p17:=fun hu=>k374 hu p8
   let p18:=fun hu=>k188 hu a0
   let p19:=fun hu=>k404 hu p17 p18
   let p20:=nn (fun hu=>k84 hu p19 a2)
   let p21:=fun hu=>k183 hu p20
   let p22:=nn (fun hu=>k15 p21 hu p18)
   let p23:=fun hu=>k190 p22 hu
   let p24:=nn (fun hu=>k95 p16 p23 hu)
   let p25:=fun hu=>k308 hu p24
   let p26:=fun hu=>k141 hu p15
   let p27:=fun hu=>k545 hu p25 p9 p26 a0 a1 p4
   let p28:=nn (fun hu=>k43 p12 p27 hu)
   let p29:=fun hu=>k290 p28 hu
   let p30:=nn (fun hu=>k45 hu p9 p29)
   let p31:=fun hu=>k121 a1 hu
   let p32:=fun hu=>k320 a3 hu
   let p33:=nn (fun hu=>k63 p31 hu p32)
   let p34:=fun hu=>k313 hu p33
   let p35:=fun hu=>k5 a1 hu
   let p36:=fun hu=>k19 hu a4
   let p37:=fun hu=>k489 p35 hu p31 p36 p24
   let p38:=fun hu=>k158 hu p28
   let p39:=nn (fun hu=>k418 p34 p37 hu p38)
   k297 p30 p39
  have k547:c 30 = 2 → c 7 ≠ 2 → c 32 ≠ 1 → c 41 ≠ 0 → c 49 = 0 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k208 a5 hu
   let p1:=fun hu=>k290 a0 hu
   let p2:=nn (fun hu=>k45 hu a2 p1)
   let p3:=fun hu=>k300 p2 hu
   let p4:=nn (fun hu=>k510 a4 p0 a3 a1 hu p3)
   let p5:=fun hu=>k277 hu p4
   let p6:=fun hu=>k202 a5 hu
   let p7:=fun hu=>k472 hu a1 a4 p0
   let p8:=fun hu=>k293 a0 hu
   let p9:=nn (fun hu=>k72 p7 hu p8)
   let p10:=fun hu=>k334 p9 hu
   let p11:=fun hu=>k331 p9 hu
   let p12:=nn (fun hu=>k79 p3 p11 hu)
   let p13:=fun hu=>k344 p12 hu
   let p14:=fun hu=>k498 hu p10 p13
   k36 p5 p6 p14
  have k548:c 5 = 0 → c 49 = 0 → c 48 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=fun hu=>k373 hu
   let p2:=nn (fun hu=>k17 p0 p1 hu)
   let p3:=fun hu=>k135 a0 hu
   let p4:=nn (fun hu=>k455 a1 hu p3 a2)
   k197 p2 p4
  have k549:c 26 = 0 → c 6 ≠ 2 → c 2 = 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k144 hu a0
   let p1:=nn (fun hu=>k9 p0 hu a1)
   let p2:=fun hu=>k269 a0 hu
   let p3:=nn (fun hu=>k531 a2 a3 p2 hu)
   k151 p1 p3
  have k550:c 49 = 0 → c 2 = 0 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k320 a2 hu
   let p1:=nn (fun hu=>k542 a0 hu a1 p0 a3)
   let p2:=fun hu=>k315 p1 hu
   let p3:=fun hu=>k323 a2 hu
   let p4:=nn (fun hu=>k68 p2 hu p3)
   let p5:=fun hu=>k160 hu p4
   let p6:=fun hu=>k263 hu p1
   let p7:=fun hu=>k366 hu
   let p8:=fun hu=>k19 hu a3
   let p9:=fun hu=>k208 a3 hu
   let p10:=nn (fun hu=>k440 a0 p8 p9 hu)
   let p11:=fun hu=>k143 hu p10
   let p12:=fun hu=>k549 hu p11 a1 p0
   let p13:=fun hu=>k205 a3 hu
   let p14:=fun hu=>k530 hu p13 p11
   let p15:=nn (fun hu=>k35 p12 p14 hu)
   let p16:=fun hu=>k254 hu p15
   let p17:=nn (fun hu=>k32 p7 hu p16)
   let p18:=fun hu=>k251 p17 hu
   let p19:=nn (fun hu=>k34 p6 p18 hu)
   let p20:=fun hu=>k58 p1 hu
   let p21:=nn (fun hu=>k467 p19 p20 hu)
   let p22:=fun hu=>k155 hu p21
   let p23:=nn (fun hu=>k11 hu p5 p22)
   let p24:=fun hu=>k241 hu p1
   let p25:=fun hu=>k354 hu a0
   let p26:=nn (fun hu=>k86 p25 p9 hu)
   let p27:=fun hu=>k246 hu p26
   let p28:=nn (fun hu=>k29 p24 hu p27)
   let p29:=fun hu=>k239 p28 hu
   let p30:=fun hu=>k547 hu p22 p29 p2 a0 a3
   let p31:=fun hu=>k548 hu a0 p9
   k523 p23 p30 p31
  have k551:c 40 ≠ 2 → c 49 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k187 hu a1
   let p1:=fun hu=>k328 hu a1
   let p2:=nn (fun hu=>k511 a0 hu p1)
   let p3:=fun hu=>k182 hu p2
   let p4:=nn (fun hu=>k15 hu p0 p3)
   let p5:=fun hu=>k374 hu a0
   let p6:=fun hu=>k404 hu p5 p3
   let p7:=nn (fun hu=>k84 hu p6 a2)
   k183 p4 p7
  have k552:c 25 = 2 → c 40 = 2 → c 35 ≠ 1 → c 41 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=nn (fun hu=>k57 hu a2 p0)
   let p2:=fun hu=>k315 p1 hu
   let p3:=nn (fun hu=>k68 p2 hu a3)
   let p4:=fun hu=>k160 hu p3
   let p5:=nn (fun hu=>k467 a0 a2 hu)
   let p6:=fun hu=>k155 hu p5
   let p7:=nn (fun hu=>k11 hu p4 p6)
   let p8:=fun hu=>k373 hu
   let p9:=fun hu=>k197 hu a1
   let p10:=nn (fun hu=>k17 hu p8 p9)
   let p11:=fun hu=>k133 hu p10
   let p12:=nn (fun hu=>k523 p7 hu p11)
   let p13:=fun hu=>k432 hu p6 a1
   let p14:=fun hu=>k231 hu a1
   let p15:=fun hu=>k208 a4 hu
   let p16:=nn (fun hu=>k522 p12 p13 hu p11 p14 p15)
   let p17:=fun hu=>k277 hu p16
   let p18:=fun hu=>k202 a4 hu
   let p19:=nn (fun hu=>k36 p17 p18 hu)
   let p20:=fun hu=>k92 p16 hu
   let p21:=fun hu=>k298 hu p3
   let p22:=fun hu=>k290 p12 hu
   let p23:=nn (fun hu=>k45 hu p21 p22)
   let p24:=fun hu=>k300 p23 hu
   let p25:=fun hu=>k293 p12 hu
   let p26:=nn (fun hu=>k72 p13 hu p25)
   let p27:=fun hu=>k331 p26 hu
   let p28:=nn (fun hu=>k79 p24 p27 hu)
   let p29:=fun hu=>k344 p28 hu
   k498 p19 p20 p29
  have k553:c 53 = 2 → c 11 ≠ 1 → c 43 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k191 hu a0
   let p1:=nn (fun hu=>k15 hu a1 p0)
   let p2:=fun hu=>k183 p1 hu
   let p3:=fun hu=>k341 hu a0
   let p4:=nn (fun hu=>k76 a2 hu p3)
   let p5:=fun hu=>k337 p4 hu
   k84 p2 p5 a3
  have k554:c 33 ≠ 1 → c 25 ≠ 2 → c 2 = 0 → c 39 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k366 hu
   let p1:=nn (fun hu=>k531 a2 a3 hu a0)
   let p2:=fun hu=>k266 hu p1
   let p3:=nn (fun hu=>k34 p2 hu a1)
   let p4:=fun hu=>k251 hu p3
   let p5:=fun hu=>k269 hu p1
   let p6:=fun hu=>k118 a2 hu
   let p7:=nn (fun hu=>k49 p6 a0 hu)
   let p8:=fun hu=>k152 hu p7
   let p9:=fun hu=>k530 hu a4 p8
   let p10:=nn (fun hu=>k35 p5 p9 hu)
   let p11:=fun hu=>k254 hu p10
   k32 p0 p4 p11
  have k555:c 2 = 0 → c 47 ≠ 2 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k320 a2 hu
   let p2:=fun hu=>k550 hu a0 a2 a3
   let p3:=fun hu=>k546 hu a0 a1 a2 a3
   let p4:=nn (fun hu=>k88 p2 hu p3)
   let p5:=nn (fun hu=>k551 hu p4 a1)
   let p6:=fun hu=>k121 a0 hu
   let p7:=nn (fun hu=>k63 p6 hu p1)
   let p8:=fun hu=>k313 hu p7
   let p9:=fun hu=>k323 a2 hu
   let p10:=fun hu=>k552 hu p5 p8 p9 a3
   let p11:=fun hu=>k205 a3 hu
   let p12:=nn (fun hu=>k554 hu p10 a0 p1 p11)
   let p13:=fun hu=>k307 p12 hu
   let p14:=fun hu=>k187 hu p4
   let p15:=fun hu=>k124 a0 hu
   let p16:=fun hu=>k553 hu p14 p15 a1
   let p17:=nn (fun hu=>k95 hu p13 p16)
   let p18:=fun hu=>k213 hu p17
   let p19:=nn (fun hu=>k526 a3 p1 p12 p18 hu)
   let p20:=fun hu=>k263 hu p19
   let p21:=nn (fun hu=>k34 p20 hu p10)
   let p22:=fun hu=>k251 hu p21
   let p23:=fun hu=>k199 a3 hu
   let p24:=nn (fun hu=>k21 p18 p23 hu)
   let p25:=fun hu=>k143 hu p24
   let p26:=fun hu=>k549 hu p25 a0 p1
   let p27:=fun hu=>k530 hu p11 p25
   let p28:=nn (fun hu=>k35 p26 p27 hu)
   let p29:=fun hu=>k254 hu p28
   k32 p0 p22 p29
  have k556:c 16 ≠ 2 → c 49 ≠ 2 → c 53 ≠ 1 → c 52 = 2 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k199 a5 hu
   let p1:=nn (fun hu=>k21 hu p0 a0)
   let p2:=fun hu=>k213 p1 hu
   let p3:=nn (fun hu=>k95 p2 a2 hu)
   let p4:=fun hu=>k19 hu a5
   let p5:=fun hu=>k208 a5 hu
   let p6:=fun hu=>k440 hu p4 p5 a0
   let p7:=nn (fun hu=>k88 p6 hu a1)
   let p8:=fun hu=>k187 hu p7
   let p9:=fun hu=>k353 hu a3
   let p10:=nn (fun hu=>k553 p3 p8 hu p9)
   let p11:=fun hu=>k224 hu p10
   let p12:=fun hu=>k228 hu a3
   let p13:=nn (fun hu=>k25 p11 hu p12)
   let p14:=fun hu=>k221 hu a4
   let p15:=nn (fun hu=>k439 p13 hu p14)
   let p16:=fun hu=>k108 p15 hu
   let p17:=fun hu=>k311 hu a4
   let p18:=nn (fun hu=>k53 hu p16 p17)
   let p19:=fun hu=>k255 hu p18
   let p20:=fun hu=>k372 hu
   let p21:=fun hu=>k470 a3 p3 hu
   let p22:=nn (fun hu=>k99 p20 hu p21)
   let p23:=fun hu=>k261 hu p22
   let p24:=fun hu=>k363 hu
   let p25:=fun hu=>k100 p15 hu
   let p26:=nn (fun hu=>k16 p24 p25 hu)
   let p27:=fun hu=>k193 p26 hu
   k33 p19 p23 p27
  have k557:c 25 = 1 → c 33 ≠ 0 → c 26 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k251 hu a0
   let p2:=nn (fun hu=>k32 p0 p1 hu)
   let p3:=fun hu=>k254 p2 hu
   let p4:=nn (fun hu=>k35 hu a2 p3)
   let p5:=fun hu=>k144 hu p4
   let p6:=nn (fun hu=>k9 p5 hu a3)
   let p7:=fun hu=>k151 p6 hu
   let p8:=fun hu=>k269 p4 hu
   let p9:=fun hu=>k267 a0 hu
   let p10:=nn (fun hu=>k83 p8 p9 hu)
   let p11:=fun hu=>k305 hu p10
   k49 a1 p7 p11
  have k558:c 0 = 1 → c 40 = 2 → c 34 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 a0 hu
   let p1:=nn (fun hu=>k53 hu p0 a2)
   let p2:=fun hu=>k272 hu p1
   let p3:=nn (fun hu=>k36 p2 a3 hu)
   let p4:=fun hu=>k372 hu
   let p5:=fun hu=>k255 hu p1
   let p6:=fun hu=>k363 hu
   let p7:=fun hu=>k100 a0 hu
   let p8:=nn (fun hu=>k16 p6 p7 hu)
   let p9:=fun hu=>k193 p8 hu
   let p10:=nn (fun hu=>k33 p5 hu p9)
   let p11:=fun hu=>k261 p10 hu
   let p12:=nn (fun hu=>k99 p4 p11 hu)
   let p13:=fun hu=>k351 hu p12
   let p14:=nn (fun hu=>k498 p3 hu p13)
   let p15:=fun hu=>k334 hu p14
   let p16:=fun hu=>k370 hu
   let p17:=fun hu=>k281 p3 hu
   let p18:=nn (fun hu=>k93 p16 hu p17)
   let p19:=fun hu=>k348 hu p18
   let p20:=nn (fun hu=>k82 hu p19 p13)
   let p21:=fun hu=>k342 hu p20
   let p22:=fun hu=>k259 p10 hu
   let p23:=nn (fun hu=>k79 p21 p22 hu)
   let p24:=fun hu=>k332 hu p23
   let p25:=nn (fun hu=>k72 hu p15 p24)
   let p26:=nn (fun hu=>k432 p25 hu a1)
   let p27:=fun hu=>k291 hu p25
   let p28:=nn (fun hu=>k422 p1 hu p21 p9)
   let p29:=fun hu=>k289 hu p28
   let p30:=nn (fun hu=>k43 p27 p29 hu)
   k158 p26 p30
  have k559:c 40 = 2 → c 53 ≠ 1 → c 52 = 2 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k329 a0 hu
   let p1:=nn (fun hu=>k556 hu p0 a1 a2 a3 a4)
   let p2:=fun hu=>k215 p1 hu
   let p3:=nn (fun hu=>k95 hu a1 p2)
   let p4:=fun hu=>k306 hu p3
   let p5:=fun hu=>k353 hu a2
   let p6:=fun hu=>k555 hu p5 a3 a4
   let p7:=fun hu=>k311 hu a3
   let p8:=fun hu=>k202 a4 hu
   let p9:=fun hu=>k558 hu a0 p7 p8
   let p10:=fun hu=>k221 hu a3
   let p11:=fun hu=>k439 hu p9 p10
   let p12:=fun hu=>k228 hu a2
   let p13:=nn (fun hu=>k25 hu p11 p12)
   let p14:=fun hu=>k216 hu p13
   let p15:=nn (fun hu=>k23 p14 hu p10)
   let p16:=fun hu=>k116 hu p15
   let p17:=nn (fun hu=>k4 p6 p16 hu)
   let p18:=fun hu=>k120 p17 hu
   let p19:=nn (fun hu=>k49 p4 hu p18)
   let p20:=fun hu=>k143 hu p1
   let p21:=fun hu=>k205 a4 hu
   let p22:=fun hu=>k320 a3 hu
   let p23:=nn (fun hu=>k505 p19 p20 p21 hu p22)
   let p24:=fun hu=>k263 hu p23
   let p25:=fun hu=>k530 hu p21 p20
   let p26:=fun hu=>k557 hu p4 p25 p20
   let p27:=fun hu=>k58 p23 hu
   let p28:=fun hu=>k323 a3 hu
   let p29:=fun hu=>k552 hu a0 p27 p28 a4
   k34 p24 p26 p29
  have k560:c 53 = 0 → c 18 = 0 → c 49 ≠ 1 → c 2 ≠ 0 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k306 hu a0
   let p1:=fun hu=>k216 hu a1
   let p2:=fun hu=>k221 hu a4
   let p3:=nn (fun hu=>k23 p1 hu p2)
   let p4:=fun hu=>k116 hu p3
   let p5:=nn (fun hu=>k4 a3 p4 hu)
   let p6:=fun hu=>k120 p5 hu
   let p7:=nn (fun hu=>k49 p0 hu p6)
   let p8:=fun hu=>k213 hu a0
   let p9:=fun hu=>k199 a5 hu
   let p10:=nn (fun hu=>k21 p8 p9 hu)
   let p11:=fun hu=>k143 hu p10
   let p12:=fun hu=>k205 a5 hu
   let p13:=fun hu=>k320 a4 hu
   let p14:=nn (fun hu=>k505 p7 p11 p12 hu p13)
   let p15:=fun hu=>k315 p14 hu
   let p16:=fun hu=>k323 a4 hu
   let p17:=nn (fun hu=>k68 p15 hu p16)
   let p18:=fun hu=>k160 hu p17
   let p19:=fun hu=>k212 p10 hu
   let p20:=nn (fun hu=>k88 hu a2 p19)
   let p21:=fun hu=>k208 a5 hu
   let p22:=fun hu=>k224 a1 hu
   let p23:=fun hu=>k126 p5 hu
   let p24:=nn (fun hu=>k76 p22 hu p23)
   let p25:=fun hu=>k337 p24 hu
   let p26:=fun hu=>k19 hu a5
   let p27:=fun hu=>k97 a0 hu
   let p28:=nn (fun hu=>k515 a0 p12 p20 p21 hu p25 p13 p26 p23 a3 p27)
   let p29:=fun hu=>k58 p14 hu
   let p30:=nn (fun hu=>k467 p28 p29 hu)
   let p31:=fun hu=>k155 hu p30
   let p32:=nn (fun hu=>k11 hu p18 p31)
   let p33:=fun hu=>k241 hu p14
   let p34:=fun hu=>k354 hu p20
   let p35:=nn (fun hu=>k86 p34 p21 hu)
   let p36:=fun hu=>k246 hu p35
   let p37:=nn (fun hu=>k29 p33 hu p36)
   let p38:=fun hu=>k239 p37 hu
   let p39:=fun hu=>k547 hu p31 p38 p15 p20 a5
   let p40:=fun hu=>k548 hu p20 p21
   k523 p32 p39 p40
  have k561:c 35 = 1 → c 32 ≠ 1 → c 20 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k316 a0 hu
   let p1:=nn (fun hu=>k68 hu p0 a3)
   let p2:=fun hu=>k297 hu p1
   let p3:=fun hu=>k242 hu a0
   let p4:=nn (fun hu=>k29 a2 p3 hu)
   let p5:=fun hu=>k240 p4 hu
   k45 p2 a1 p5
  have k562:c 41 = 0 → c 30 ≠ 0 → c 32 ≠ 1 → c 49 = 2 → c 40 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k159 hu a0
   let p2:=fun hu=>k297 hu a0
   let p3:=nn (fun hu=>k45 p2 a2 hu)
   let p4:=fun hu=>k290 hu p3
   let p5:=nn (fun hu=>k43 a1 hu p4)
   let p6:=fun hu=>k157 hu p5
   let p7:=nn (fun hu=>k11 p1 p6 hu)
   let p8:=fun hu=>k130 hu p7
   let p9:=nn (fun hu=>k6 hu p0 p8)
   let p10:=fun hu=>k127 p9 hu
   let p11:=fun hu=>k139 hu p5
   let p12:=nn (fun hu=>k7 p10 p11 hu)
   let p13:=fun hu=>k356 hu a3
   let p14:=nn (fun hu=>k86 hu a5 p13)
   let p15:=fun hu=>k235 hu p14
   let p16:=fun hu=>k464 hu a4 p10
   let p17:=nn (fun hu=>k27 p15 p16 hu)
   k137 p12 p17
  have k563:c 18 ≠ 1 → c 53 ≠ 1 → c 52 = 2 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k208 a4 hu
   let p1:=fun hu=>k228 hu a2
   let p2:=nn (fun hu=>k25 hu a0 p1)
   let p3:=fun hu=>k559 hu a1 a2 a3 a4
   let p4:=fun hu=>k353 hu a2
   let p5:=fun hu=>k551 p3 hu p4
   let p6:=fun hu=>k555 hu p4 a3 a4
   let p7:=fun hu=>k560 hu p2 p5 p6 a3 a4
   let p8:=nn (fun hu=>k95 p7 a1 hu)
   let p9:=fun hu=>k215 hu p8
   let p10:=nn (fun hu=>k556 p9 hu a1 a2 a3 a4)
   let p11:=fun hu=>k356 hu p10
   let p12:=nn (fun hu=>k86 hu p0 p11)
   let p13:=fun hu=>k235 hu p12
   let p14:=fun hu=>k216 hu p2
   let p15:=fun hu=>k221 hu a3
   let p16:=nn (fun hu=>k23 p14 hu p15)
   let p17:=fun hu=>k116 hu p16
   let p18:=fun hu=>k535 hu a0 p13 p3 a4 a3
   let p19:=fun hu=>k357 p12 hu
   let p20:=fun hu=>k202 a4 hu
   let p21:=fun hu=>k543 hu p18 p19 p13 p3 p20
   let p22:=fun hu=>k562 hu p21 p18 p10 p3 p0
   let p23:=fun hu=>k20 a4 hu
   let p24:=nn (fun hu=>k458 p3 p5 p17 p13 p22 p21 hu p14 p0 p23 p8)
   let p25:=fun hu=>k234 hu p24
   let p26:=nn (fun hu=>k27 p13 hu p25)
   let p27:=fun hu=>k361 hu
   let p28:=fun hu=>k199 a4 hu
   let p29:=nn (fun hu=>k21 hu p28 p9)
   let p30:=fun hu=>k141 hu p29
   let p31:=fun hu=>k308 hu p8
   let p32:=nn (fun hu=>k457 hu p30 p17 p22 p14 p31)
   let p33:=fun hu=>k130 hu p32
   let p34:=nn (fun hu=>k6 hu p27 p33)
   let p35:=fun hu=>k127 p34 hu
   k464 p26 p3 p35
  have k564:c 53 ≠ 1 → c 52 = 2 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k559 hu a0 a1 a2 a3
   let p1:=fun hu=>k353 hu a1
   let p2:=fun hu=>k551 p0 hu p1
   let p3:=fun hu=>k372 hu
   let p4:=nn (fun hu=>k563 hu a0 a1 a2 a3)
   let p5:=fun hu=>k221 hu a2
   let p6:=nn (fun hu=>k439 p4 hu p5)
   let p7:=fun hu=>k108 p6 hu
   let p8:=fun hu=>k311 hu a2
   let p9:=nn (fun hu=>k53 hu p7 p8)
   let p10:=fun hu=>k255 hu p9
   let p11:=fun hu=>k363 hu
   let p12:=fun hu=>k100 p6 hu
   let p13:=nn (fun hu=>k16 p11 p12 hu)
   let p14:=fun hu=>k193 p13 hu
   let p15:=nn (fun hu=>k33 p10 hu p14)
   let p16:=fun hu=>k261 p15 hu
   let p17:=nn (fun hu=>k99 p3 p16 hu)
   let p18:=fun hu=>k470 a1 hu p17
   let p19:=nn (fun hu=>k95 hu a0 p18)
   let p20:=fun hu=>k213 hu p19
   let p21:=fun hu=>k199 a3 hu
   let p22:=nn (fun hu=>k21 p20 p21 hu)
   let p23:=fun hu=>k212 p22 hu
   let p24:=nn (fun hu=>k88 hu p2 p23)
   let p25:=fun hu=>k272 hu p9
   let p26:=fun hu=>k202 a3 hu
   let p27:=nn (fun hu=>k36 p25 p26 hu)
   let p28:=fun hu=>k351 hu p17
   let p29:=nn (fun hu=>k498 p27 hu p28)
   let p30:=fun hu=>k334 hu p29
   let p31:=fun hu=>k370 hu
   let p32:=fun hu=>k281 p27 hu
   let p33:=nn (fun hu=>k93 p31 hu p32)
   let p34:=fun hu=>k348 hu p33
   let p35:=nn (fun hu=>k82 hu p34 p28)
   let p36:=fun hu=>k342 hu p35
   let p37:=fun hu=>k259 p15 hu
   let p38:=nn (fun hu=>k79 p36 p37 hu)
   let p39:=fun hu=>k332 hu p38
   let p40:=nn (fun hu=>k72 hu p30 p39)
   let p41:=fun hu=>k232 hu p40
   let p42:=fun hu=>k208 a3 hu
   k455 p24 p0 p41 p42
  have k565:c 11 ≠ 2 → c 29 ≠ 1 → c 11 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k15 hu a2 a0)
   let p1:=fun hu=>k183 p0 hu
   let p2:=fun hu=>k404 hu a1 a0
   k84 p1 p2 a3
  have k566:c 0 = 1 → c 42 ≠ 0 → c 34 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 a0 hu
   let p1:=nn (fun hu=>k53 hu p0 a2)
   let p2:=fun hu=>k272 hu p1
   let p3:=nn (fun hu=>k36 p2 a3 hu)
   let p4:=fun hu=>k372 hu
   let p5:=fun hu=>k255 hu p1
   let p6:=fun hu=>k363 hu
   let p7:=fun hu=>k100 a0 hu
   let p8:=nn (fun hu=>k16 p6 p7 hu)
   let p9:=fun hu=>k193 p8 hu
   let p10:=nn (fun hu=>k33 p5 hu p9)
   let p11:=fun hu=>k261 p10 hu
   let p12:=nn (fun hu=>k99 p4 p11 hu)
   let p13:=fun hu=>k351 hu p12
   let p14:=nn (fun hu=>k498 p3 hu p13)
   let p15:=fun hu=>k334 hu p14
   let p16:=nn (fun hu=>k72 a1 p15 hu)
   let p17:=fun hu=>k370 hu
   let p18:=fun hu=>k281 p3 hu
   let p19:=nn (fun hu=>k93 p17 hu p18)
   let p20:=fun hu=>k348 hu p19
   let p21:=nn (fun hu=>k82 hu p20 p13)
   let p22:=fun hu=>k342 hu p21
   let p23:=fun hu=>k259 p10 hu
   let p24:=nn (fun hu=>k79 p22 p23 hu)
   k332 p16 p24
  have k567:c 18 = 0 → c 43 ≠ 1 → c 2 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k216 hu a0
   let p1:=nn (fun hu=>k23 p0 hu a3)
   let p2:=fun hu=>k116 hu p1
   let p3:=fun hu=>k224 a0 hu
   let p4:=nn (fun hu=>k76 p3 a1 hu)
   let p5:=fun hu=>k126 hu p4
   k4 a2 p2 p5
  have k568:c 52 = 2 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k564 hu a0 a1 a2)
   let p1:=fun hu=>k340 hu p0
   let p2:=fun hu=>k353 hu a0
   let p3:=fun hu=>k555 hu p2 a1 a2
   let p4:=fun hu=>k221 hu a1
   let p5:=fun hu=>k567 hu p1 p3 p4
   let p6:=fun hu=>k228 hu a0
   let p7:=nn (fun hu=>k25 p5 hu p6)
   let p8:=nn (fun hu=>k439 p7 hu p4)
   let p9:=fun hu=>k311 hu a1
   let p10:=fun hu=>k202 a2 hu
   let p11:=fun hu=>k558 p8 hu p9 p10
   let p12:=fun hu=>k374 hu p11
   let p13:=fun hu=>k190 hu p0
   let p14:=nn (fun hu=>k565 hu p12 p13 p2)
   let p15:=nn (fun hu=>k566 p8 hu p9 p10)
   let p16:=fun hu=>k232 hu p15
   let p17:=fun hu=>k208 a2 hu
   let p18:=fun hu=>k455 hu p11 p16 p17
   let p19:=fun hu=>k551 p11 hu p2
   let p20:=nn (fun hu=>k88 p18 p19 hu)
   k188 p14 p20
  have k569:c 47 ≠ 2 → c 43 ≠ 1 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k371 hu
   let p1:=fun hu=>k568 hu a2 a3
   let p2:=nn (fun hu=>k94 p0 hu p1)
   let p3:=fun hu=>k352 hu p2
   let p4:=nn (fun hu=>k84 hu p3 a0)
   let p5:=fun hu=>k336 hu p4
   let p6:=fun hu=>k555 hu a0 a2 a3
   let p7:=fun hu=>k221 hu a2
   let p8:=fun hu=>k567 hu a1 p6 p7
   let p9:=fun hu=>k227 hu p2
   let p10:=nn (fun hu=>k25 p8 p9 hu)
   let p11:=fun hu=>k226 p10 hu
   k76 p5 a1 p11
  have k570:c 7 ≠ 2 → c 33 = 0 → c 2 ≠ 1 → c 41 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k487 a3 hu a0 a4)
   let p1:=fun hu=>k312 p0 hu
   let p2:=nn (fun hu=>k68 a3 hu a4)
   let p3:=fun hu=>k316 hu p2
   let p4:=nn (fun hu=>k418 p3 hu a3 a0)
   let p5:=fun hu=>k268 p4 hu
   k395 a1 p1 p5 a2
  have k571:c 7 = 2 → c 42 = 0 → c 32 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k130 hu a0
   let p2:=nn (fun hu=>k6 hu p0 p1)
   let p3:=fun hu=>k291 hu a1
   let p4:=fun hu=>k74 a1 hu
   let p5:=nn (fun hu=>k397 a0 p3 hu p4)
   let p6:=nn (fun hu=>k464 p5 a3 hu)
   k127 p2 p6
  have k572:c 41 ≠ 0 → c 7 ≠ 2 → c 2 ≠ 0 → c 33 ≠ 1 → c 37 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k323 a4 hu
   let p1:=nn (fun hu=>k487 a0 hu a1 p0)
   let p2:=fun hu=>k312 p1 hu
   let p3:=fun hu=>k320 a4 hu
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k122 hu p4
   let p6:=nn (fun hu=>k4 a2 p5 hu)
   let p7:=fun hu=>k58 p1 hu
   let p8:=nn (fun hu=>k418 p7 hu a0 a1)
   let p9:=fun hu=>k268 p8 hu
   let p10:=fun hu=>k395 hu p2 p9 p5
   let p11:=nn (fun hu=>k49 p10 a3 hu)
   k120 p6 p11
  have k573:c 42 = 0 → c 32 ≠ 1 → c 18 = 2 → c 2 ≠ 0 → c 40 ≠ 2 → c 33 ≠ 1 → c 53 ≠ 2 → c 37 = 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k571 hu a0 a1 a4
   let p1:=nn (fun hu=>k572 hu p0 a3 a5 a7)
   let p2:=fun hu=>k330 a0 hu
   let p3:=fun hu=>k232 hu a0
   k488 p1 p0 p2 a1 p3 a4
  have k574:c 41 = 0 → c 44 ≠ 0 → c 42 ≠ 0 → c 32 ≠ 1 → c 19 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k361 hu
   let p1:=nn (fun hu=>k488 a0 hu a1 a3 a4 a5)
   let p2:=fun hu=>k130 hu p1
   let p3:=nn (fun hu=>k6 hu p0 p2)
   let p4:=fun hu=>k127 p3 hu
   let p5:=fun hu=>k464 hu a5 p4
   let p6:=nn (fun hu=>k27 a4 p5 hu)
   let p7:=nn (fun hu=>k466 hu p5 p1 a3 a1)
   k234 p6 p7
  have k575:c 7 = 2 → c 32 ≠ 1 → c 19 ≠ 0 → c 40 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k208 a4 hu
   let p1:=fun hu=>k361 hu
   let p2:=fun hu=>k130 hu a0
   let p3:=nn (fun hu=>k6 hu p1 p2)
   let p4:=fun hu=>k127 p3 hu
   let p5:=fun hu=>k464 hu a3 p4
   let p6:=nn (fun hu=>k27 a2 p5 hu)
   let p7:=fun hu=>k237 p6 hu
   let p8:=nn (fun hu=>k86 hu p0 p7)
   let p9:=fun hu=>k234 p6 hu
   let p10:=nn (fun hu=>k397 a0 hu p5 p9)
   let p11:=fun hu=>k202 a4 hu
   let p12:=nn (fun hu=>k543 p10 a1 hu a2 a3 p11)
   k357 p8 p12
  have k576:c 19 ≠ 0 → c 53 = 1 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 a3 hu
   let p1:=fun hu=>k371 hu
   let p2:=fun hu=>k568 hu a2 a3
   let p3:=nn (fun hu=>k94 p1 hu p2)
   let p4:=fun hu=>k227 hu p3
   let p5:=fun hu=>k340 hu a1
   let p6:=nn (fun hu=>k569 hu p5 a2 a3)
   let p7:=fun hu=>k190 hu a1
   let p8:=nn (fun hu=>k504 p6 p7 hu)
   let p9:=fun hu=>k287 p8 hu
   let p10:=fun hu=>k535 hu p4 a0 p9 a3 a2
   let p11:=fun hu=>k338 hu p6
   let p12:=nn (fun hu=>k76 hu p5 p11)
   let p13:=fun hu=>k224 hu p12
   let p14:=nn (fun hu=>k25 p13 p4 hu)
   let p15:=fun hu=>k124 hu p12
   let p16:=fun hu=>k307 hu a1
   let p17:=fun hu=>k98 a1 hu
   let p18:=fun hu=>k19 hu a3
   let p19:=fun hu=>k573 hu p10 p14 p15 p9 p16 p17 a2 p18
   let p20:=fun hu=>k575 hu p10 a0 p9 a3
   let p21:=nn (fun hu=>k572 hu p20 p15 p16 a2)
   let p22:=fun hu=>k159 hu p21
   let p23:=nn (fun hu=>k11 p22 hu p20)
   let p24:=fun hu=>k157 p23 hu
   let p25:=fun hu=>k534 hu p19 p24 p9
   let p26:=nn (fun hu=>k27 a0 p25 hu)
   let p27:=fun hu=>k237 p26 hu
   let p28:=nn (fun hu=>k86 hu p0 p27)
   let p29:=fun hu=>k297 hu p21
   let p30:=nn (fun hu=>k45 p29 p10 hu)
   let p31:=fun hu=>k290 hu p30
   let p32:=nn (fun hu=>k43 hu p24 p31)
   let p33:=fun hu=>k202 a3 hu
   let p34:=nn (fun hu=>k543 p32 p10 hu a0 p9 p33)
   k357 p28 p34
  have k577:c 53 = 1 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k576 hu a0 a1 a2)
   let p1:=fun hu=>k229 p0 hu
   let p2:=fun hu=>k340 hu a0
   let p3:=nn (fun hu=>k569 hu p2 a1 a2)
   let p4:=fun hu=>k190 hu a0
   let p5:=nn (fun hu=>k504 p3 p4 hu)
   let p6:=fun hu=>k287 p5 hu
   let p7:=nn (fun hu=>k67 p1 hu p6)
   let p8:=fun hu=>k185 hu p3
   let p9:=nn (fun hu=>k15 hu p4 p8)
   let p10:=fun hu=>k186 p9 hu
   let p11:=fun hu=>k235 p0 hu
   let p12:=fun hu=>k208 a2 hu
   let p13:=nn (fun hu=>k86 p11 p12 hu)
   let p14:=fun hu=>k356 p13 hu
   let p15:=nn (fun hu=>k88 p10 hu p14)
   k328 p7 p15
  have k578:c 19 = 0 → c 40 ≠ 2 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=nn (fun hu=>k67 p0 hu a1)
   let p2:=fun hu=>k328 p1 hu
   let p3:=fun hu=>k235 a0 hu
   let p4:=fun hu=>k208 a3 hu
   let p5:=nn (fun hu=>k86 p3 p4 hu)
   let p6:=fun hu=>k356 p5 hu
   let p7:=nn (fun hu=>k88 hu p2 p6)
   let p8:=fun hu=>k550 p7 hu a2 a3
   let p9:=fun hu=>k577 hu a2 a3
   let p10:=fun hu=>k19 hu a3
   let p11:=nn (fun hu=>k440 p7 p10 p4 hu)
   let p12:=fun hu=>k215 p11 hu
   let p13:=nn (fun hu=>k95 hu p9 p12)
   let p14:=fun hu=>k339 hu p13
   let p15:=fun hu=>k560 p13 hu p2 p8 a2 a3
   let p16:=fun hu=>k371 hu
   let p17:=fun hu=>k568 hu a2 a3
   let p18:=nn (fun hu=>k94 p16 hu p17)
   let p19:=fun hu=>k227 hu p18
   let p20:=nn (fun hu=>k25 p15 p19 hu)
   let p21:=fun hu=>k226 p20 hu
   let p22:=nn (fun hu=>k76 p14 hu p21)
   let p23:=fun hu=>k125 hu p22
   let p24:=nn (fun hu=>k4 p8 p23 hu)
   let p25:=fun hu=>k120 p24 hu
   let p26:=fun hu=>k205 a3 hu
   let p27:=fun hu=>k352 hu p18
   let p28:=fun hu=>k320 a2 hu
   let p29:=nn (fun hu=>k507 p7 p25 p26 p4 hu p27 p28 p10 p21 p12)
   let p30:=fun hu=>k315 p29 hu
   let p31:=fun hu=>k323 a2 hu
   let p32:=nn (fun hu=>k68 p30 hu p31)
   let p33:=fun hu=>k160 hu p32
   let p34:=nn (fun hu=>k515 p13 p26 p7 p4 hu p27 p28 p10 p21 p8 p12)
   let p35:=fun hu=>k58 p29 hu
   let p36:=nn (fun hu=>k467 p34 p35 hu)
   let p37:=fun hu=>k155 hu p36
   let p38:=nn (fun hu=>k11 hu p33 p37)
   let p39:=fun hu=>k241 hu p29
   let p40:=fun hu=>k246 hu p5
   let p41:=nn (fun hu=>k29 p39 hu p40)
   let p42:=fun hu=>k239 p41 hu
   let p43:=fun hu=>k547 hu p37 p42 p30 p7 a3
   let p44:=fun hu=>k135 hu a0
   k523 p38 p43 p44
  have k579:c 41 ≠ 0 → c 2 ≠ 1 → c 53 = 2 → c 7 ≠ 2 → c 41 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k487 a0 hu a3 a4)
   let p1:=nn (fun hu=>k68 a0 hu a4)
   let p2:=fun hu=>k316 hu p1
   let p3:=nn (fun hu=>k418 p2 hu a0 a3)
   let p4:=nn (fun hu=>k489 a1 p3 hu a5 a2)
   k312 p0 p4
  have k580:c 41 = 0 → c 19 = 1 → c 7 ≠ 2 → c 32 ≠ 1 → c 19 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k464 a1 a5 hu)
   let p1:=nn (fun hu=>k486 a0 p0 a2 hu a3)
   let p2:=fun hu=>k330 hu p1
   let p3:=fun hu=>k159 hu a0
   let p4:=nn (fun hu=>k11 p3 hu a2)
   let p5:=fun hu=>k157 p4 hu
   k534 a1 p2 p5 a5
  have k581:c 48 = 2 → c 7 ≠ 2 → c 32 ≠ 1 → c 49 ≠ 0 → c 19 ≠ 0 → c 40 ≠ 2 → c 53 ≠ 1 → c 41 ≠ 2 → c 39 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k237 hu a0
   let p1:=nn (fun hu=>k27 a4 hu p0)
   let p2:=fun hu=>k580 hu p1 a1 a2 a4 a5
   let p3:=nn (fun hu=>k487 p2 hu a1 a7)
   let p4:=fun hu=>k312 p3 hu
   let p5:=nn (fun hu=>k63 p4 hu a8)
   let p6:=fun hu=>k122 hu p5
   let p7:=nn (fun hu=>k68 p2 hu a7)
   let p8:=fun hu=>k316 hu p7
   let p9:=nn (fun hu=>k418 p8 hu p2 a1)
   let p10:=fun hu=>k356 a0 hu
   let p11:=nn (fun hu=>k88 a3 hu p10)
   let p12:=fun hu=>k187 hu p11
   let p13:=fun hu=>k230 p1 hu
   let p14:=nn (fun hu=>k511 a5 hu p13)
   let p15:=fun hu=>k182 hu p14
   let p16:=nn (fun hu=>k15 hu p12 p15)
   let p17:=fun hu=>k189 p16 hu
   let p18:=nn (fun hu=>k95 p17 a6 hu)
   k489 p6 p9 p4 a9 p18
  have k582:c 53 = 0 → c 49 ≠ 0 → c 40 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k189 hu a0
   let p1:=fun hu=>k213 hu a0
   let p2:=nn (fun hu=>k21 p1 a3 hu)
   let p3:=fun hu=>k212 p2 hu
   let p4:=nn (fun hu=>k88 a1 hu p3)
   let p5:=fun hu=>k187 hu p4
   let p6:=nn (fun hu=>k15 p0 p5 hu)
   let p7:=fun hu=>k328 hu p4
   let p8:=nn (fun hu=>k511 a2 hu p7)
   k182 p6 p8
  have k583:c 41 ≠ 0 → c 53 = 2 → c 7 ≠ 2 → c 37 = 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k323 a3 hu
   let p1:=nn (fun hu=>k579 a0 hu a1 a2 p0 a4)
   let p2:=fun hu=>k5 hu p1
   let p3:=fun hu=>k119 p1 hu
   k572 a0 a2 p2 p3 a3
  have k584:c 40 ≠ 2 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k371 hu
   let p1:=fun hu=>k568 hu a1 a2
   let p2:=nn (fun hu=>k94 p0 hu p1)
   let p3:=fun hu=>k227 hu p2
   let p4:=fun hu=>k578 hu a0 a1 a2
   let p5:=fun hu=>k535 hu p3 p4 a0 a2 a1
   let p6:=fun hu=>k208 a2 hu
   let p7:=fun hu=>k575 hu p5 p4 a0 a2
   let p8:=fun hu=>k455 hu a0 p4 p6
   let p9:=fun hu=>k577 hu a1 a2
   let p10:=fun hu=>k323 a1 hu
   let p11:=fun hu=>k320 a1 hu
   let p12:=fun hu=>k19 hu a2
   let p13:=fun hu=>k581 hu p7 p5 p8 p4 a0 p9 p10 p11 p12
   let p14:=nn (fun hu=>k86 hu p6 p13)
   let p15:=fun hu=>k357 p14 hu
   let p16:=fun hu=>k202 a2 hu
   let p17:=fun hu=>k543 hu p5 p15 p4 a0 p16
   let p18:=fun hu=>k199 a2 hu
   let p19:=fun hu=>k582 hu p8 a0 p18
   let p20:=nn (fun hu=>k95 p19 p9 hu)
   let p21:=nn (fun hu=>k583 hu p20 p7 a1 p12)
   let p22:=fun hu=>k159 hu p21
   let p23:=nn (fun hu=>k11 p22 hu p7)
   let p24:=fun hu=>k157 p23 hu
   let p25:=fun hu=>k297 hu p21
   let p26:=nn (fun hu=>k45 p25 p5 hu)
   let p27:=fun hu=>k290 hu p26
   k43 p17 p24 p27
  have k585:c 53 = 2 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k19 hu a2
   let p1:=fun hu=>k208 a2 hu
   let p2:=fun hu=>k215 hu a0
   let p3:=fun hu=>k440 hu p0 p1 p2
   let p4:=nn (fun hu=>k584 hu a1 a2)
   let p5:=fun hu=>k329 p4 hu
   let p6:=nn (fun hu=>k88 p3 hu p5)
   let p7:=fun hu=>k187 hu p6
   let p8:=fun hu=>k287 hu p4
   let p9:=fun hu=>k504 hu p7 p8
   let p10:=nn (fun hu=>k553 a0 p7 hu p9)
   let p11:=nn (fun hu=>k569 p9 hu a1 a2)
   k77 p10 p11
  have k586:c 35 = 0 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k263 hu a0
   let p1:=nn (fun hu=>k584 hu a1 a2)
   let p2:=fun hu=>k58 a0 hu
   let p3:=fun hu=>k323 a1 hu
   let p4:=fun hu=>k552 hu p1 p2 p3 a2
   let p5:=nn (fun hu=>k34 p0 hu p4)
   let p6:=fun hu=>k577 hu a1 a2
   let p7:=fun hu=>k585 hu a1 a2
   let p8:=nn (fun hu=>k95 hu p6 p7)
   let p9:=fun hu=>k306 hu p8
   let p10:=fun hu=>k205 a2 hu
   let p11:=fun hu=>k213 hu p8
   let p12:=fun hu=>k199 a2 hu
   let p13:=nn (fun hu=>k21 p11 p12 hu)
   let p14:=fun hu=>k143 hu p13
   let p15:=fun hu=>k530 hu p10 p14
   k557 p5 p9 p15 p14
  have k587:c 35 ≠ 1 → c 37 = 2 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k320 a1 hu
   let p1:=fun hu=>k577 hu a1 a2
   let p2:=fun hu=>k585 hu a1 a2
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k213 hu p3
   let p5:=fun hu=>k586 hu a1 a2
   let p6:=fun hu=>k526 a2 p0 hu p4 p5
   let p7:=nn (fun hu=>k57 p5 a0 hu)
   let p8:=fun hu=>k265 hu p7
   let p9:=fun hu=>k205 a2 hu
   let p10:=fun hu=>k554 p6 p8 hu p0 p9
   let p11:=nn (fun hu=>k584 hu a1 a2)
   let p12:=fun hu=>k371 hu
   let p13:=fun hu=>k568 hu a1 a2
   let p14:=nn (fun hu=>k94 p12 hu p13)
   let p15:=fun hu=>k227 hu p14
   let p16:=fun hu=>k221 hu a1
   let p17:=fun hu=>k352 hu p14
   let p18:=fun hu=>k539 p5 a0 p17 p15 p0 p16 hu a2
   let p19:=fun hu=>k329 p11 hu
   let p20:=nn (fun hu=>k88 p18 hu p19)
   let p21:=fun hu=>k187 hu p20
   let p22:=fun hu=>k199 a2 hu
   let p23:=nn (fun hu=>k21 p4 p22 hu)
   let p24:=fun hu=>k532 hu p11 p10 p15 p0 p16 p21 p9 p23
   let p25:=fun hu=>k306 hu p3
   let p26:=nn (fun hu=>k49 p25 p6 hu)
   let p27:=fun hu=>k120 hu p26
   k4 p10 p24 p27
  have k588:c 37 = 2 → c 15 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k587 hu a0 a1)
   let p1:=fun hu=>k313 p0 hu
   let p2:=fun hu=>k320 a0 hu
   let p3:=nn (fun hu=>k63 hu p1 p2)
   let p4:=fun hu=>k121 hu p3
   let p5:=fun hu=>k577 hu a0 a1
   let p6:=fun hu=>k585 hu a0 a1
   let p7:=nn (fun hu=>k95 hu p5 p6)
   let p8:=fun hu=>k306 hu p7
   let p9:=fun hu=>k213 hu p7
   let p10:=fun hu=>k586 hu a0 a1
   let p11:=fun hu=>k526 a1 p2 hu p9 p10
   let p12:=nn (fun hu=>k49 p8 p11 hu)
   let p13:=fun hu=>k120 hu p12
   let p14:=nn (fun hu=>k4 p4 hu p13)
   let p15:=fun hu=>k125 p14 hu
   let p16:=fun hu=>k221 hu a0
   let p17:=fun hu=>k567 hu p15 p4 p16
   let p18:=fun hu=>k371 hu
   let p19:=fun hu=>k568 hu a0 a1
   let p20:=nn (fun hu=>k94 p18 hu p19)
   let p21:=fun hu=>k227 hu p20
   let p22:=nn (fun hu=>k25 p17 p21 hu)
   let p23:=fun hu=>k339 hu p7
   let p24:=nn (fun hu=>k76 p23 p15 hu)
   k226 p22 p24
  have k589:c 32 = 1 → c 19 ≠ 0 → c 50 ≠ 2 → c 44 ≠ 2 → c 40 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k301 a0 hu
   let p1:=nn (fun hu=>k79 hu p0 a3)
   let p2:=fun hu=>k330 hu p1
   let p3:=fun hu=>k289 hu a0
   let p4:=fun hu=>k534 hu p2 p3 a4
   let p5:=nn (fun hu=>k27 a1 p4 hu)
   let p6:=fun hu=>k237 p5 hu
   let p7:=nn (fun hu=>k86 hu a5 p6)
   let p8:=fun hu=>k357 p7 hu
   let p9:=fun hu=>k234 p5 hu
   let p10:=nn (fun hu=>k72 p2 hu p9)
   let p11:=fun hu=>k334 p10 hu
   k91 p8 p11 a2
  have k590:c 47 = 2 → c 16 = 2 → c 2 = 1 → c 35 = 1 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k122 a2 hu
   let p1:=nn (fun hu=>k63 hu p0 a5)
   let p2:=fun hu=>k318 hu p1
   let p3:=fun hu=>k588 hu a6
   let p4:=nn (fun hu=>k60 p2 hu p3)
   let p5:=fun hu=>k310 hu p4
   let p6:=fun hu=>k371 hu
   let p7:=fun hu=>k353 a0 hu
   let p8:=nn (fun hu=>k94 p6 hu p7)
   let p9:=fun hu=>k227 hu p8
   let p10:=fun hu=>k338 hu a0
   let p11:=nn (fun hu=>k478 a2 hu p9 p10)
   let p12:=nn (fun hu=>k476 p11 p5 p9 hu)
   let p13:=fun hu=>k257 p12 hu
   let p14:=nn (fun hu=>k53 hu p5 p13)
   let p15:=fun hu=>k294 hu p14
   let p16:=fun hu=>k125 a2 hu
   let p17:=nn (fun hu=>k76 hu p16 p10)
   let p18:=fun hu=>k339 p17 hu
   let p19:=fun hu=>k215 a1 hu
   let p20:=nn (fun hu=>k95 p18 hu p19)
   let p21:=fun hu=>k190 hu p20
   let p22:=fun hu=>k185 hu a0
   let p23:=nn (fun hu=>k15 hu p21 p22)
   let p24:=fun hu=>k186 p23 hu
   let p25:=fun hu=>k212 a1 hu
   let p26:=nn (fun hu=>k88 p24 hu p25)
   let p27:=fun hu=>k328 hu p26
   let p28:=fun hu=>k205 a6 hu
   let p29:=fun hu=>k22 hu a1
   let p30:=fun hu=>k224 hu p17
   let p31:=nn (fun hu=>k25 p30 p9 hu)
   let p32:=fun hu=>k5 hu a2
   let p33:=fun hu=>k520 hu p21 p28 p29 a4 a5 p31 p32 p19
   let p34:=nn (fun hu=>k67 hu p27 p33)
   let p35:=fun hu=>k229 hu p34
   let p36:=fun hu=>k272 hu p14
   let p37:=fun hu=>k202 a6 hu
   let p38:=nn (fun hu=>k36 p36 p37 hu)
   let p39:=fun hu=>k279 p38 hu
   let p40:=fun hu=>k260 p12 hu
   let p41:=fun hu=>k208 a6 hu
   let p42:=fun hu=>k589 hu p35 p39 p40 p33 p41
   let p43:=nn (fun hu=>k45 p15 p42 hu)
   let p44:=fun hu=>k242 hu a3
   let p45:=nn (fun hu=>k533 p43 hu p44 p35 p33 p41)
   let p46:=fun hu=>k316 a3 hu
   let p47:=fun hu=>k299 p43 hu
   let p48:=nn (fun hu=>k68 hu p46 p47)
   k159 p45 p48
  have k591:c 32 ≠ 1 → c 32 ≠ 0 → c 42 ≠ 0 → c 49 = 0 → c 43 ≠ 1 → c 39 = 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k371 hu
   let p1:=nn (fun hu=>k45 a1 a0 hu)
   let p2:=fun hu=>k296 p1 hu
   let p3:=fun hu=>k202 a7 hu
   let p4:=fun hu=>k566 hu a2 p2 p3
   let p5:=fun hu=>k318 hu a5
   let p6:=fun hu=>k588 hu a7
   let p7:=nn (fun hu=>k60 p5 hu p6)
   let p8:=fun hu=>k310 hu p7
   let p9:=nn (fun hu=>k53 hu p8 p2)
   let p10:=fun hu=>k107 hu p9
   let p11:=nn (fun hu=>k2 p10 p4 hu)
   let p12:=fun hu=>k104 p11 hu
   let p13:=fun hu=>k439 hu p4 p12
   let p14:=fun hu=>k290 hu p1
   let p15:=fun hu=>k208 a7 hu
   let p16:=fun hu=>k548 hu a3 p15
   let p17:=fun hu=>k523 hu p14 p16
   let p18:=nn (fun hu=>k541 hu p13 a6 p12 a3 a7 p17 p14 a0)
   let p19:=fun hu=>k352 p18 hu
   let p20:=fun hu=>k121 hu a5
   let p21:=fun hu=>k567 hu a4 p20 p12
   let p22:=nn (fun hu=>k25 p21 p13 hu)
   let p23:=fun hu=>k228 p22 hu
   k94 p0 p19 p23
  have k592:c 18 = 2 → c 47 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k226 a0 hu
   let p1:=nn (fun hu=>k76 hu a2 p0)
   let p2:=fun hu=>k336 p1 hu
   let p3:=fun hu=>k371 hu
   let p4:=fun hu=>k228 a0 hu
   let p5:=nn (fun hu=>k94 p3 hu p4)
   let p6:=fun hu=>k352 hu p5
   k84 p2 p6 a1
  have k593:c 34 ≠ 2 → c 0 ≠ 2 → c 42 ≠ 0 → c 34 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k53 hu a3 a0)
   let p1:=fun hu=>k107 hu p0
   let p2:=fun hu=>k566 hu a2 a0 a4
   k2 p1 p2 a1
  have k594:c 34 = 2 → c 32 = 1 → c 32 ≠ 0 → c 50 ≠ 2 → c 42 ≠ 0 → c 19 ≠ 2 → c 5 ≠ 0 → c 16 = 2 → c 37 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k372 hu
   let p1:=fun hu=>k55 hu a0
   let p2:=fun hu=>k202 a9 hu
   let p3:=fun hu=>k274 hu a0
   let p4:=nn (fun hu=>k36 hu p2 p3)
   let p5:=fun hu=>k277 p4 hu
   let p6:=fun hu=>k208 a9 hu
   let p7:=fun hu=>k522 hu a4 p5 a6 a5 p6
   let p8:=nn (fun hu=>k528 a1 p1 p5 p6 p7 hu a7 a8)
   let p9:=fun hu=>k258 hu p8
   let p10:=fun hu=>k257 hu a0
   let p11:=nn (fun hu=>k33 p9 hu p10)
   let p12:=fun hu=>k261 p11 hu
   let p13:=fun hu=>k81 p8 hu
   let p14:=fun hu=>k56 hu a0
   let p15:=nn (fun hu=>k429 p4 p13 p14 a2 a3 hu)
   let p16:=fun hu=>k351 p15 hu
   k99 p0 p12 p16
  have k595:c 40 ≠ 2 → c 47 ≠ 2 → c 16 = 2 → c 43 ≠ 1 → c 35 = 1 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k313 a4 hu
   let p1:=nn (fun hu=>k63 hu p0 a5)
   let p2:=fun hu=>k121 hu p1
   let p3:=fun hu=>k242 hu a4
   let p4:=fun hu=>k551 a0 hu a1
   let p5:=fun hu=>k212 a2 hu
   let p6:=nn (fun hu=>k88 hu p4 p5)
   let p7:=fun hu=>k354 hu p6
   let p8:=fun hu=>k208 a6 hu
   let p9:=nn (fun hu=>k86 p7 p8 hu)
   let p10:=fun hu=>k246 hu p9
   let p11:=nn (fun hu=>k29 hu p3 p10)
   let p12:=fun hu=>k238 p11 hu
   let p13:=nn (fun hu=>k455 p6 a0 hu p8)
   let p14:=fun hu=>k232 p13 hu
   let p15:=nn (fun hu=>k591 hu p12 p14 p6 a3 p1 a5 a6)
   let p16:=fun hu=>k359 p9 hu
   let p17:=fun hu=>k28 p13 hu
   let p18:=fun hu=>k548 hu p6 p8
   let p19:=fun hu=>k318 hu p1
   let p20:=fun hu=>k594 hu p15 p12 p16 p14 p17 p18 a2 p19 a6
   let p21:=fun hu=>k588 hu a6
   let p22:=nn (fun hu=>k60 p19 hu p21)
   let p23:=fun hu=>k310 hu p22
   let p24:=fun hu=>k202 a6 hu
   let p25:=nn (fun hu=>k593 p20 hu p14 p23 p24)
   let p26:=fun hu=>k104 p25 hu
   let p27:=fun hu=>k567 hu a3 p2 p26
   let p28:=fun hu=>k566 hu p14 p20 p24
   let p29:=fun hu=>k439 hu p28 p26
   let p30:=fun hu=>k592 hu a1 a3
   k25 p27 p29 p30
  have k596:c 34 ≠ 2 → c 42 ≠ 0 → c 18 ≠ 2 → c 43 ≠ 1 → c 34 ≠ 1 → c 2 ≠ 0 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k593 a0 hu a1 a4 a6)
   let p1:=fun hu=>k104 p0 hu
   let p2:=fun hu=>k567 hu a3 a5 p1
   let p3:=fun hu=>k566 hu a1 a0 a6
   let p4:=fun hu=>k439 hu p3 p1
   k25 p2 p4 a2
  have k597:c 19 = 0 → c 5 ≠ 0 → c 19 ≠ 2 → c 18 ≠ 2 → c 16 = 2 → c 43 ≠ 1 → c 37 ≠ 0 → c 2 ≠ 0 → c 20 ≠ 1 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k235 a0 hu
   let p1:=fun hu=>k208 a9 hu
   let p2:=nn (fun hu=>k86 p0 p1 hu)
   let p3:=fun hu=>k246 hu p2
   let p4:=nn (fun hu=>k29 hu a8 p3)
   let p5:=fun hu=>k238 p4 hu
   let p6:=fun hu=>k232 a0 hu
   let p7:=fun hu=>k588 hu a9
   let p8:=nn (fun hu=>k60 a6 hu p7)
   let p9:=fun hu=>k310 hu p8
   let p10:=fun hu=>k202 a9 hu
   let p11:=nn (fun hu=>k596 hu p6 a3 a5 p9 a7 p10)
   let p12:=fun hu=>k359 p2 hu
   let p13:=fun hu=>k594 p11 hu p5 p12 p6 a2 a1 a4 a6 a9
   let p14:=fun hu=>k296 hu p11
   k45 p5 p13 p14
  have k598:c 42 = 2 → c 34 = 2 → c 30 ≠ 2 → c 40 = 2 → c 16 = 2 → c 46 ≠ 0 → c 37 ≠ 0 → c 39 ≠ 1 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k55 hu a1
   let p1:=fun hu=>k202 a8 hu
   let p2:=fun hu=>k274 hu a1
   let p3:=nn (fun hu=>k36 hu p1 p2)
   let p4:=fun hu=>k277 p3 hu
   let p5:=fun hu=>k208 a8 hu
   let p6:=fun hu=>k372 hu
   let p7:=fun hu=>k311 a1 hu
   let p8:=fun hu=>k19 hu a8
   let p9:=fun hu=>k335 a0 hu
   let p10:=nn (fun hu=>k437 p7 p8 p5 a3 a5 a7 p9 p2 hu)
   let p11:=fun hu=>k351 p10 hu
   let p12:=nn (fun hu=>k99 p6 hu p11)
   let p13:=fun hu=>k261 hu p12
   let p14:=fun hu=>k257 hu a1
   let p15:=nn (fun hu=>k33 hu p13 p14)
   let p16:=fun hu=>k258 p15 hu
   let p17:=fun hu=>k528 hu p0 p4 p5 a2 p16 a4 a6
   let p18:=fun hu=>k296 hu a1
   let p19:=nn (fun hu=>k45 hu p17 p18)
   let p20:=fun hu=>k297 p19 hu
   let p21:=fun hu=>k435 hu p20 p7 a5 a7
   let p22:=fun hu=>k373 hu
   let p23:=fun hu=>k197 hu a3
   let p24:=nn (fun hu=>k17 hu p22 p23)
   let p25:=fun hu=>k133 hu p24
   k436 a0 p21 p20 p16 p25
  have k599:c 34 = 2 → c 30 ≠ 2 → c 42 ≠ 1 → c 40 = 2 → c 16 = 2 → c 46 ≠ 0 → c 37 ≠ 0 → c 39 ≠ 1 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k55 hu a0
   let p1:=fun hu=>k202 a8 hu
   let p2:=fun hu=>k274 hu a0
   let p3:=nn (fun hu=>k36 hu p1 p2)
   let p4:=fun hu=>k277 p3 hu
   let p5:=fun hu=>k208 a8 hu
   let p6:=fun hu=>k598 hu a0 a1 a3 a4 a5 a6 a7 a8
   let p7:=nn (fun hu=>k72 hu a2 p6)
   let p8:=fun hu=>k330 p7 hu
   let p9:=fun hu=>k528 hu p0 p4 p5 a1 p8 a4 a6
   let p10:=fun hu=>k296 hu a0
   let p11:=nn (fun hu=>k45 hu p9 p10)
   let p12:=nn (fun hu=>k432 p7 hu a3)
   let p13:=fun hu=>k311 a0 hu
   let p14:=nn (fun hu=>k435 p12 hu p13 a5 a7)
   k297 p11 p14
  have k600:c 16 = 2 → c 2 = 1 → c 35 = 1 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k125 a1 hu
   let p1:=fun hu=>k5 hu a1
   let p2:=fun hu=>k122 a1 hu
   let p3:=nn (fun hu=>k63 hu p2 a4)
   let p4:=fun hu=>k318 hu p3
   let p5:=fun hu=>k588 hu a5
   let p6:=nn (fun hu=>k60 p4 hu p5)
   let p7:=fun hu=>k310 hu p6
   let p8:=fun hu=>k373 hu
   let p9:=fun hu=>k590 hu a0 a1 a2 a3 a4 a5
   let p10:=nn (fun hu=>k595 hu p9 a0 p0 a2 a4 a5)
   let p11:=fun hu=>k197 hu p10
   let p12:=nn (fun hu=>k17 hu p8 p11)
   let p13:=fun hu=>k133 hu p12
   let p14:=fun hu=>k231 hu p10
   let p15:=fun hu=>k592 hu p9 p0
   let p16:=fun hu=>k242 hu a2
   let p17:=fun hu=>k597 hu p13 p14 p15 a0 p0 p4 p1 p16 a5
   let p18:=nn (fun hu=>k27 p17 hu p14)
   let p19:=fun hu=>k136 hu p18
   let p20:=nn (fun hu=>k7 p13 p19 hu)
   let p21:=fun hu=>k140 p20 hu
   let p22:=fun hu=>k233 p18 hu
   let p23:=fun hu=>k324 p3 hu
   let p24:=fun hu=>k599 hu p21 p22 p10 a0 p23 p4 p2 a5
   let p25:=nn (fun hu=>k53 hu p7 p24)
   let p26:=fun hu=>k107 hu p25
   let p27:=fun hu=>k202 a5 hu
   let p28:=fun hu=>k558 hu p10 p24 p27
   let p29:=nn (fun hu=>k2 p26 p28 hu)
   let p30:=fun hu=>k104 p29 hu
   let p31:=fun hu=>k567 hu p0 p1 p30
   let p32:=fun hu=>k439 hu p28 p30
   k25 p31 p32 p15
  have k601:c 0 ≠ 1 → c 18 ≠ 2 → c 0 ≠ 0 → c 43 ≠ 1 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k2 a2 a0 hu)
   let p1:=fun hu=>k104 p0 hu
   let p2:=fun hu=>k567 hu a3 a4 p1
   let p3:=fun hu=>k439 hu a0 p1
   k25 p2 p3 a1
  have k602:c 47 ≠ 2 → c 24 ≠ 0 → c 0 ≠ 0 → c 34 ≠ 2 → c 53 ≠ 0 → c 49 ≠ 0 → c 43 ≠ 1 → c 2 ≠ 0 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k592 hu a0 a6
   let p1:=nn (fun hu=>k601 hu p0 a2 a6 a7)
   let p2:=fun hu=>k558 p1 hu a3 a8
   let p3:=fun hu=>k551 p2 hu a0
   let p4:=nn (fun hu=>k88 a5 p3 hu)
   let p5:=fun hu=>k188 hu p4
   let p6:=fun hu=>k374 hu p2
   let p7:=nn (fun hu=>k565 p5 p6 hu a0)
   let p8:=fun hu=>k190 p7 hu
   let p9:=fun hu=>k372 hu
   let p10:=fun hu=>k363 hu
   let p11:=fun hu=>k100 p1 hu
   let p12:=nn (fun hu=>k16 p10 p11 hu)
   let p13:=fun hu=>k193 p12 hu
   let p14:=nn (fun hu=>k33 a1 hu p13)
   let p15:=fun hu=>k261 p14 hu
   let p16:=nn (fun hu=>k99 p9 p15 hu)
   let p17:=fun hu=>k501 hu p16
   k95 a4 p8 p17
  have k603:c 48 = 0 → c 40 ≠ 2 → c 44 ≠ 2 → c 50 ≠ 2 → c 32 ≠ 0 → c 20 ≠ 1 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k244 hu a0
   let p1:=nn (fun hu=>k29 p0 a5 hu)
   let p2:=fun hu=>k235 hu a0
   let p3:=fun hu=>k589 hu p2 a3 a2 a1 a6
   let p4:=nn (fun hu=>k45 a4 p3 hu)
   k240 p1 p4
  have k604:c 40 ≠ 2 → c 44 ≠ 2 → c 50 ≠ 2 → c 32 ≠ 0 → c 49 ≠ 0 → c 35 = 1 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k242 hu a5
   let p1:=fun hu=>k208 a6 hu
   let p2:=fun hu=>k603 hu a0 a1 a2 a3 p0 p1
   let p3:=nn (fun hu=>k86 p2 p1 hu)
   let p4:=fun hu=>k356 p3 hu
   let p5:=nn (fun hu=>k88 a4 hu p4)
   let p6:=fun hu=>k328 hu p5
   let p7:=nn (fun hu=>k67 hu p6 a0)
   let p8:=fun hu=>k229 hu p7
   let p9:=fun hu=>k237 hu p3
   let p10:=nn (fun hu=>k27 p8 hu p9)
   let p11:=fun hu=>k589 hu p8 a2 a1 a0 p1
   let p12:=fun hu=>k575 hu p11 p8 a0 a6
   let p13:=fun hu=>k580 hu p10 p12 p11 p8 a0
   let p14:=fun hu=>k316 a5 hu
   let p15:=nn (fun hu=>k45 a3 p11 hu)
   let p16:=fun hu=>k299 p15 hu
   k68 p13 p14 p16
  have k605:c 34 ≠ 2 → c 53 ≠ 0 → c 49 ≠ 0 → c 2 = 1 → c 34 ≠ 1 → c 2 ≠ 0 → c 35 = 1 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k53 hu a4 a0)
   let p1:=fun hu=>k255 hu p0
   let p2:=fun hu=>k107 hu p0
   let p3:=fun hu=>k125 a3 hu
   let p4:=fun hu=>k202 a7 hu
   let p5:=nn (fun hu=>k602 hu p1 p2 a0 a1 a2 p3 a5 p4)
   let p6:=fun hu=>k371 hu
   let p7:=fun hu=>k353 p5 hu
   let p8:=nn (fun hu=>k94 p6 hu p7)
   let p9:=fun hu=>k227 hu p8
   let p10:=fun hu=>k338 hu p5
   let p11:=nn (fun hu=>k478 a3 hu p9 p10)
   let p12:=nn (fun hu=>k476 p11 a4 p9 hu)
   let p13:=fun hu=>k260 p12 hu
   let p14:=fun hu=>k272 hu p0
   let p15:=nn (fun hu=>k36 p14 p4 hu)
   let p16:=fun hu=>k279 p15 hu
   let p17:=fun hu=>k294 hu p0
   let p18:=nn (fun hu=>k604 hu p13 p16 p17 a2 a6 a7)
   let p19:=fun hu=>k287 hu p18
   let p20:=nn (fun hu=>k504 p5 hu p19)
   let p21:=fun hu=>k329 p18 hu
   let p22:=nn (fun hu=>k88 a2 hu p21)
   k187 p20 p22
  have k606:c 45 = 2 → c 44 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k344 hu a0
   let p1:=nn (fun hu=>k79 hu a1 p0)
   let p2:=fun hu=>k258 hu p1
   let p3:=fun hu=>k372 hu
   let p4:=fun hu=>k351 a0 hu
   let p5:=nn (fun hu=>k99 p3 hu p4)
   let p6:=fun hu=>k261 hu p5
   k33 p2 p6 a2
  have k607:c 32 = 1 → c 40 = 2 → c 34 = 2 → c 46 ≠ 0 → c 39 ≠ 1 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k208 a5 hu
   let p1:=fun hu=>k311 a2 hu
   let p2:=fun hu=>k19 hu a5
   let p3:=fun hu=>k274 hu a2
   let p4:=fun hu=>k301 a0 hu
   let p5:=fun hu=>k257 hu a2
   let p6:=fun hu=>k606 hu p4 p5
   let p7:=nn (fun hu=>k437 p1 p2 p0 a1 a3 a4 hu p3 p6)
   let p8:=fun hu=>k359 hu p7
   let p9:=nn (fun hu=>k86 hu p0 p8)
   let p10:=fun hu=>k235 hu p9
   let p11:=fun hu=>k231 hu a1
   let p12:=nn (fun hu=>k27 p10 hu p11)
   let p13:=fun hu=>k233 p12 hu
   let p14:=fun hu=>k335 hu p7
   let p15:=nn (fun hu=>k72 hu p13 p14)
   let p16:=fun hu=>k291 hu p15
   let p17:=fun hu=>k289 hu a0
   let p18:=fun hu=>k373 hu
   let p19:=fun hu=>k197 hu a1
   let p20:=nn (fun hu=>k17 hu p18 p19)
   let p21:=fun hu=>k133 hu p20
   let p22:=fun hu=>k136 hu p12
   let p23:=nn (fun hu=>k7 p21 p22 hu)
   let p24:=fun hu=>k140 p23 hu
   k43 p16 p17 p24
  have k608:c 40 = 2 → c 34 = 2 → c 46 ≠ 0 → c 39 ≠ 1 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k607 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k296 hu a1
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k288 hu p2
   let p4:=fun hu=>k297 p2 hu
   let p5:=fun hu=>k311 a1 hu
   let p6:=fun hu=>k435 hu p4 p5 a2 a3
   let p7:=fun hu=>k300 p2 hu
   let p8:=nn (fun hu=>k460 a0 p4 p6 hu p7)
   let p9:=fun hu=>k292 hu p8
   let p10:=fun hu=>k73 hu p8
   let p11:=fun hu=>k202 a4 hu
   let p12:=fun hu=>k274 hu a1
   let p13:=nn (fun hu=>k36 hu p11 p12)
   let p14:=fun hu=>k277 p13 hu
   let p15:=fun hu=>k373 hu
   let p16:=fun hu=>k197 hu a0
   let p17:=nn (fun hu=>k17 hu p15 p16)
   let p18:=fun hu=>k133 hu p17
   let p19:=fun hu=>k231 hu a0
   let p20:=fun hu=>k208 a4 hu
   let p21:=fun hu=>k522 hu p10 p14 p18 p19 p20
   k43 p3 p9 p21
  have k609:c 47 = 2 → c 24 ≠ 2 → c 2 = 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k371 hu
   let p1:=fun hu=>k353 a0 hu
   let p2:=nn (fun hu=>k94 p0 hu p1)
   let p3:=fun hu=>k227 hu p2
   let p4:=fun hu=>k476 hu a3 p3 a1
   let p5:=fun hu=>k338 hu a0
   k478 a2 p4 p3 p5
  have k610:c 11 ≠ 2 → c 47 ≠ 2 → c 29 ≠ 1 → c 53 ≠ 0 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k404 hu a2 a0
   let p1:=nn (fun hu=>k84 hu p0 a1)
   let p2:=fun hu=>k336 hu p1
   let p3:=nn (fun hu=>k76 p2 a4 hu)
   let p4:=nn (fun hu=>k565 a0 a2 hu a1)
   let p5:=fun hu=>k190 p4 hu
   let p6:=nn (fun hu=>k95 a3 p5 hu)
   k341 p3 p6
  have k611:c 2 = 1 → c 35 = 1 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k199 a4 hu
   let p1:=fun hu=>k600 hu a0 a1 a2 a3 a4
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k210 p2 hu
   let p4:=fun hu=>k213 p2 hu
   let p5:=fun hu=>k122 a0 hu
   let p6:=nn (fun hu=>k63 hu p5 a3)
   let p7:=fun hu=>k318 hu p6
   let p8:=fun hu=>k588 hu a4
   let p9:=nn (fun hu=>k60 p7 hu p8)
   let p10:=fun hu=>k310 hu p9
   let p11:=fun hu=>k5 hu a0
   let p12:=nn (fun hu=>k605 hu p4 p3 a0 p10 p11 a1 a4)
   let p13:=fun hu=>k324 p6 hu
   let p14:=fun hu=>k608 hu p12 p13 p5 a4
   let p15:=fun hu=>k257 hu p12
   let p16:=fun hu=>k609 hu p15 a0 p10
   let p17:=fun hu=>k551 p14 hu p16
   let p18:=fun hu=>k374 hu p14
   let p19:=fun hu=>k125 a0 hu
   let p20:=nn (fun hu=>k610 hu p16 p18 p4 p19)
   let p21:=fun hu=>k188 p20 hu
   k88 p3 p17 p21
  have k612:c 18 = 1 → c 40 ≠ 2 → c 53 ≠ 0 → c 35 = 1 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k199 a5 hu
   let p1:=fun hu=>k371 hu
   let p2:=fun hu=>k227 a0 hu
   let p3:=nn (fun hu=>k94 p1 p2 hu)
   let p4:=fun hu=>k353 hu p3
   let p5:=fun hu=>k225 a0 hu
   let p6:=fun hu=>k595 a1 p4 hu p5 a3 a4 a5
   let p7:=nn (fun hu=>k21 hu p0 p6)
   let p8:=fun hu=>k210 p7 hu
   let p9:=fun hu=>k551 a1 hu p4
   let p10:=fun hu=>k374 hu a1
   let p11:=nn (fun hu=>k610 hu p4 p10 a2 p5)
   let p12:=fun hu=>k188 p11 hu
   k88 p8 p9 p12
  have k613:c 40 ≠ 2 → c 53 ≠ 0 → c 35 = 1 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k313 a2 hu
   let p1:=nn (fun hu=>k63 hu p0 a4)
   let p2:=fun hu=>k318 hu p1
   let p3:=fun hu=>k588 hu a5
   let p4:=nn (fun hu=>k60 p2 hu p3)
   let p5:=fun hu=>k310 hu p4
   let p6:=fun hu=>k611 hu a2 a3 a4 a5
   let p7:=nn (fun hu=>k376 p1 p3 hu p6)
   let p8:=fun hu=>k612 hu a0 a1 a2 a4 a5
   let p9:=nn (fun hu=>k476 p7 p5 p8 hu)
   let p10:=fun hu=>k257 p9 hu
   let p11:=nn (fun hu=>k53 hu p5 p10)
   let p12:=fun hu=>k272 hu p11
   let p13:=fun hu=>k202 a5 hu
   let p14:=nn (fun hu=>k36 p12 p13 hu)
   let p15:=fun hu=>k260 p9 hu
   let p16:=fun hu=>k294 hu p11
   let p17:=fun hu=>k121 hu p1
   let p18:=nn (fun hu=>k4 p17 p6 hu)
   let p19:=fun hu=>k371 hu
   let p20:=fun hu=>k216 p7 hu
   let p21:=nn (fun hu=>k25 p20 p8 hu)
   let p22:=fun hu=>k228 p21 hu
   let p23:=nn (fun hu=>k94 p19 hu p22)
   let p24:=fun hu=>k352 hu p23
   let p25:=fun hu=>k208 a5 hu
   let p26:=fun hu=>k205 a5 hu
   let p27:=fun hu=>k19 hu a5
   let p28:=fun hu=>k537 p18 a3 p24 a4 hu p25 p26 p27
   let p29:=nn (fun hu=>k604 a0 p15 hu p16 p28 a2 a5)
   k279 p14 p29
  have k614:c 40 = 2 → c 35 = 1 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k313 a1 hu
   let p1:=nn (fun hu=>k63 hu p0 a3)
   let p2:=fun hu=>k121 hu p1
   let p3:=fun hu=>k611 hu a1 a2 a3 a4
   let p4:=nn (fun hu=>k4 p2 p3 hu)
   let p5:=fun hu=>k120 p4 hu
   let p6:=fun hu=>k205 a4 hu
   let p7:=fun hu=>k199 a4 hu
   let p8:=fun hu=>k588 hu a4
   let p9:=nn (fun hu=>k376 p1 p8 hu p3)
   let p10:=fun hu=>k216 p9 hu
   let p11:=fun hu=>k324 p1 hu
   let p12:=fun hu=>k608 a0 hu p11 p0 a4
   let p13:=fun hu=>k202 a4 hu
   let p14:=fun hu=>k558 hu a0 p12 p13
   let p15:=fun hu=>k24 p9 hu
   let p16:=fun hu=>k439 hu p14 p15
   let p17:=nn (fun hu=>k25 p10 p16 hu)
   let p18:=nn (fun hu=>k506 a0 p5 p6 p7 a2 a3 p17 hu)
   let p19:=fun hu=>k19 hu a4
   let p20:=fun hu=>k208 a4 hu
   let p21:=fun hu=>k215 hu p18
   let p22:=fun hu=>k440 hu p19 p20 p21
   let p23:=fun hu=>k329 a0 hu
   let p24:=nn (fun hu=>k88 p22 hu p23)
   let p25:=fun hu=>k187 hu p24
   let p26:=fun hu=>k287 hu a0
   let p27:=fun hu=>k504 hu p25 p26
   let p28:=nn (fun hu=>k553 p18 p25 hu p27)
   let p29:=nn (fun hu=>k592 p17 p27 hu)
   k77 p28 p29
  have k615:c 35 = 1 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k614 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k613 p0 hu a0 a1 a2 a3)
   let p2:=fun hu=>k306 hu p1
   let p3:=fun hu=>k213 hu p1
   let p4:=fun hu=>k526 a3 a2 hu p3 a1
   let p5:=fun hu=>k313 a0 hu
   let p6:=nn (fun hu=>k63 hu p5 a2)
   let p7:=fun hu=>k121 hu p6
   let p8:=fun hu=>k611 hu a0 a1 a2 a3
   let p9:=nn (fun hu=>k4 p7 p8 hu)
   let p10:=fun hu=>k120 p9 hu
   k49 p2 p4 p10
  have k616:c 53 = 0 → c 40 ≠ 2 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k199 a4 hu
   let p1:=nn (fun hu=>k582 a0 hu a1 p0)
   let p2:=fun hu=>k208 a4 hu
   let p3:=nn (fun hu=>k455 p1 a1 hu p2)
   let p4:=fun hu=>k548 hu p1 p2
   let p5:=fun hu=>k28 p3 hu
   let p6:=fun hu=>k339 hu a0
   let p7:=fun hu=>k542 p1 a2 hu a3 a4
   let p8:=fun hu=>k306 hu a0
   let p9:=fun hu=>k213 hu a0
   let p10:=fun hu=>k526 a4 a3 hu p9 a2
   let p11:=nn (fun hu=>k49 p8 p10 hu)
   let p12:=fun hu=>k120 hu p11
   let p13:=nn (fun hu=>k4 p7 hu p12)
   let p14:=fun hu=>k125 p13 hu
   let p15:=nn (fun hu=>k76 p6 p14 hu)
   let p16:=fun hu=>k226 hu p15
   let p17:=nn (fun hu=>k21 p9 p0 hu)
   let p18:=fun hu=>k122 p13 hu
   let p19:=nn (fun hu=>k63 hu p18 a3)
   let p20:=fun hu=>k318 hu p19
   let p21:=nn (fun hu=>k597 p3 p4 p5 p16 p17 p14 p20 p7 hu a4)
   let p22:=fun hu=>k615 hu a2 a3 a4
   let p23:=nn (fun hu=>k57 a2 p22 hu)
   let p24:=fun hu=>k166 hu p23
   let p25:=fun hu=>k588 hu a4
   let p26:=fun hu=>k205 a4 hu
   let p27:=fun hu=>k143 hu p17
   let p28:=fun hu=>k530 hu p26 p27
   let p29:=fun hu=>k557 hu p8 p28 p27
   let p30:=fun hu=>k265 hu p23
   let p31:=nn (fun hu=>k34 hu p29 p30)
   let p32:=fun hu=>k266 p31 hu
   let p33:=fun hu=>k425 hu p24 p25 p32 p18
   let p34:=fun hu=>k317 p23 hu
   let p35:=nn (fun hu=>k68 hu p33 p34)
   let p36:=fun hu=>k297 hu p35
   let p37:=fun hu=>k232 p3 hu
   let p38:=nn (fun hu=>k591 hu p36 p37 p1 p14 p19 a3 a4)
   k239 p21 p38
  have k617:c 49 = 0 → c 16 = 2 → c 11 ≠ 1 → c 43 ≠ 1 → c 32 ≠ 0 → c 39 = 0 → c 40 ≠ 2 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k208 a8 hu
   let p1:=nn (fun hu=>k455 a0 a6 hu p0)
   let p2:=fun hu=>k232 p1 hu
   let p3:=nn (fun hu=>k591 hu a4 p2 a0 a3 a5 a7 a8)
   let p4:=fun hu=>k354 hu a0
   let p5:=nn (fun hu=>k86 p4 p0 hu)
   let p6:=fun hu=>k359 p5 hu
   let p7:=fun hu=>k28 p1 hu
   let p8:=fun hu=>k548 hu a0 p0
   let p9:=fun hu=>k318 hu a5
   let p10:=fun hu=>k594 hu p3 a4 p6 p2 p7 p8 a1 p9 a8
   let p11:=fun hu=>k186 hu a0
   let p12:=nn (fun hu=>k15 p11 a2 hu)
   let p13:=fun hu=>k185 p12 hu
   let p14:=fun hu=>k592 hu p13 a3
   let p15:=fun hu=>k588 hu a8
   let p16:=nn (fun hu=>k60 p9 hu p15)
   let p17:=fun hu=>k310 hu p16
   let p18:=fun hu=>k121 hu a5
   let p19:=fun hu=>k202 a8 hu
   k596 p10 p2 p14 a3 p17 p18 p19
  have k618:c 49 = 1 → c 2 = 1 → c 41 = 0 → c 34 ≠ 1 → c 40 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k159 hu a2
   let p1:=fun hu=>k328 hu a0
   let p2:=nn (fun hu=>k67 hu p1 a4)
   let p3:=fun hu=>k229 hu p2
   let p4:=nn (fun hu=>k551 a4 a0 hu)
   let p5:=nn (fun hu=>k609 p4 hu a1 a3)
   let p6:=fun hu=>k257 p5 hu
   let p7:=nn (fun hu=>k53 hu a3 p6)
   let p8:=fun hu=>k272 hu p7
   let p9:=fun hu=>k202 a5 hu
   let p10:=nn (fun hu=>k36 p8 p9 hu)
   let p11:=fun hu=>k279 p10 hu
   let p12:=fun hu=>k260 p5 hu
   let p13:=fun hu=>k208 a5 hu
   let p14:=fun hu=>k589 hu p3 p11 p12 a4 p13
   let p15:=fun hu=>k575 hu p14 p3 a4 a5
   let p16:=nn (fun hu=>k11 p0 hu p15)
   let p17:=fun hu=>k157 p16 hu
   let p18:=fun hu=>k297 hu a2
   let p19:=nn (fun hu=>k45 p18 p14 hu)
   let p20:=fun hu=>k290 hu p19
   let p21:=nn (fun hu=>k43 hu p17 p20)
   let p22:=fun hu=>k580 a2 hu p15 p14 p3 a4
   let p23:=nn (fun hu=>k27 p3 p22 hu)
   let p24:=fun hu=>k237 p23 hu
   let p25:=nn (fun hu=>k86 hu p13 p24)
   let p26:=fun hu=>k357 p25 hu
   k543 p21 p14 p26 p3 a4 p9
  have k619:c 49 = 2 → c 41 = 0 → c 40 ≠ 2 → c 20 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k208 a4 hu
   let p1:=fun hu=>k356 hu a0
   let p2:=nn (fun hu=>k86 hu p0 p1)
   let p3:=fun hu=>k244 hu p2
   let p4:=nn (fun hu=>k29 p3 hu a3)
   let p5:=fun hu=>k239 p4 hu
   let p6:=fun hu=>k357 p2 hu
   let p7:=fun hu=>k235 hu p2
   let p8:=fun hu=>k202 a4 hu
   let p9:=fun hu=>k543 hu p5 p6 p7 a2 p8
   k562 a1 p9 p5 a0 a2 p0
  have k620:c 49 = 0 → c 32 ≠ 0 → c 39 = 0 → c 53 ≠ 0 → c 40 ≠ 2 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k19 hu a6
   let p1:=fun hu=>k208 a6 hu
   let p2:=nn (fun hu=>k440 a0 p0 p1 hu)
   let p3:=fun hu=>k215 p2 hu
   let p4:=nn (fun hu=>k95 a3 hu p3)
   let p5:=fun hu=>k190 hu p4
   let p6:=fun hu=>k340 hu p4
   k617 a0 p2 p5 p6 a1 a2 a4 a5 a6
  have k621:c 39 ≠ 1 → c 53 ≠ 0 → c 40 ≠ 2 → c 35 = 2 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k63 hu a0 a4)
   let p1:=fun hu=>k318 hu p0
   let p2:=fun hu=>k588 hu a5
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k322 p3 hu
   let p5:=fun hu=>k317 a3 hu
   let p6:=nn (fun hu=>k68 hu p4 p5)
   let p7:=fun hu=>k159 hu p6
   let p8:=fun hu=>k297 hu p6
   let p9:=fun hu=>k620 hu p8 p0 a1 a2 a4 a5
   let p10:=fun hu=>k243 hu a3
   let p11:=fun hu=>k619 hu p6 a2 p10 a5
   let p12:=nn (fun hu=>k88 p9 hu p11)
   let p13:=fun hu=>k328 hu p12
   let p14:=nn (fun hu=>k67 hu p13 a2)
   let p15:=fun hu=>k229 hu p14
   let p16:=fun hu=>k310 hu p3
   let p17:=fun hu=>k618 p12 hu p6 p16 a2 a5
   let p18:=nn (fun hu=>k376 p0 p2 hu p17)
   let p19:=fun hu=>k371 hu
   let p20:=nn (fun hu=>k551 a2 p12 hu)
   let p21:=fun hu=>k353 p20 hu
   let p22:=nn (fun hu=>k94 p19 hu p21)
   let p23:=fun hu=>k227 hu p22
   let p24:=nn (fun hu=>k476 p18 p16 p23 hu)
   let p25:=fun hu=>k257 p24 hu
   let p26:=nn (fun hu=>k53 hu p16 p25)
   let p27:=fun hu=>k272 hu p26
   let p28:=fun hu=>k202 a5 hu
   let p29:=nn (fun hu=>k36 p27 p28 hu)
   let p30:=fun hu=>k279 p29 hu
   let p31:=fun hu=>k260 p24 hu
   let p32:=fun hu=>k208 a5 hu
   let p33:=fun hu=>k589 hu p15 p30 p31 a2 p32
   let p34:=fun hu=>k575 hu p33 p15 a2 a5
   let p35:=nn (fun hu=>k11 p7 hu p34)
   let p36:=fun hu=>k157 p35 hu
   let p37:=nn (fun hu=>k45 p8 p33 hu)
   let p38:=fun hu=>k290 hu p37
   let p39:=nn (fun hu=>k43 hu p36 p38)
   let p40:=fun hu=>k580 p6 hu p34 p33 p15 a2
   let p41:=nn (fun hu=>k27 p15 p40 hu)
   let p42:=fun hu=>k237 p41 hu
   let p43:=nn (fun hu=>k86 hu p32 p42)
   let p44:=fun hu=>k357 p43 hu
   k543 p39 p33 p44 p15 a2 p28
  have k622:c 40 ≠ 2 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k615 hu a1 a2 a3
   let p1:=nn (fun hu=>k57 a1 p0 hu)
   let p2:=fun hu=>k265 hu p1
   let p3:=fun hu=>k616 hu a0 a1 a2 a3
   let p4:=nn (fun hu=>k621 hu p3 a0 p1 a2 a3)
   let p5:=fun hu=>k64 hu p4
   let p6:=fun hu=>k588 hu a3
   let p7:=nn (fun hu=>k393 p1 hu p5 p6)
   let p8:=fun hu=>k69 hu p7
   let p9:=nn (fun hu=>k418 p0 p2 p8 hu)
   let p10:=fun hu=>k298 hu p7
   let p11:=nn (fun hu=>k575 p9 p10 hu a0 a3)
   let p12:=fun hu=>k229 p11 hu
   let p13:=nn (fun hu=>k67 p12 hu a0)
   let p14:=fun hu=>k328 p13 hu
   let p15:=fun hu=>k235 p11 hu
   let p16:=fun hu=>k208 a3 hu
   let p17:=nn (fun hu=>k86 p15 p16 hu)
   let p18:=fun hu=>k356 p17 hu
   let p19:=nn (fun hu=>k88 hu p14 p18)
   let p20:=fun hu=>k542 p19 a1 hu a2 a3
   let p21:=fun hu=>k122 hu p4
   let p22:=nn (fun hu=>k4 p20 p21 hu)
   let p23:=fun hu=>k120 p22 hu
   let p24:=fun hu=>k205 a3 hu
   let p25:=fun hu=>k19 hu a3
   let p26:=fun hu=>k126 p22 hu
   let p27:=nn (fun hu=>k440 p19 p25 p16 hu)
   let p28:=fun hu=>k215 p27 hu
   let p29:=nn (fun hu=>k507 p19 p23 p24 p16 a1 hu a2 p25 p26 p28)
   let p30:=fun hu=>k337 hu p29
   let p31:=fun hu=>k117 p22 hu
   let p32:=fun hu=>k567 hu p30 p20 p31
   let p33:=fun hu=>k319 hu p4
   let p34:=nn (fun hu=>k60 hu p33 p6)
   let p35:=fun hu=>k219 hu p34
   let p36:=nn (fun hu=>k23 p35 hu p31)
   let p37:=fun hu=>k217 p36 hu
   let p38:=fun hu=>k85 p29 hu
   let p39:=fun hu=>k592 hu p38 p30
   k25 p32 p37 p39
  have k623:c 37 = 0 → c 49 = 0 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k542 a1 a2 hu a3 a4
   let p1:=fun hu=>k318 a0 hu
   let p2:=nn (fun hu=>k63 p1 hu a3)
   let p3:=fun hu=>k122 hu p2
   let p4:=nn (fun hu=>k4 p0 p3 hu)
   let p5:=fun hu=>k120 p4 hu
   let p6:=fun hu=>k205 a4 hu
   let p7:=fun hu=>k208 a4 hu
   let p8:=fun hu=>k19 hu a4
   let p9:=fun hu=>k126 p4 hu
   let p10:=nn (fun hu=>k440 a1 p8 p7 hu)
   let p11:=fun hu=>k215 p10 hu
   let p12:=nn (fun hu=>k507 a1 p5 p6 p7 a2 hu a3 p8 p9 p11)
   let p13:=fun hu=>k337 hu p12
   let p14:=fun hu=>k117 p4 hu
   let p15:=fun hu=>k567 hu p13 p0 p14
   let p16:=fun hu=>k219 hu a0
   let p17:=nn (fun hu=>k23 p16 hu p14)
   let p18:=fun hu=>k217 p17 hu
   let p19:=nn (fun hu=>k622 hu a2 a3 a4)
   let p20:=fun hu=>k199 a4 hu
   let p21:=fun hu=>k506 p19 p5 p6 p20 a2 a3 hu p11
   k25 p15 p18 p21
  have k624:c 49 = 0 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k622 hu a1 a2 a3)
   let p1:=fun hu=>k615 hu a1 a2 a3
   let p2:=nn (fun hu=>k57 a1 p1 hu)
   let p3:=fun hu=>k623 hu a0 a1 a2 a3
   let p4:=fun hu=>k588 hu a3
   let p5:=nn (fun hu=>k60 p3 hu p4)
   let p6:=fun hu=>k322 p5 hu
   let p7:=nn (fun hu=>k393 p2 p6 hu p4)
   let p8:=fun hu=>k324 p7 hu
   let p9:=fun hu=>k319 p5 hu
   let p10:=fun hu=>k608 p0 hu p8 p9 a3
   let p11:=fun hu=>k202 a3 hu
   let p12:=fun hu=>k558 hu p0 p10 p11
   let p13:=fun hu=>k310 hu p5
   let p14:=nn (fun hu=>k53 hu p13 p10)
   let p15:=fun hu=>k107 hu p14
   let p16:=nn (fun hu=>k2 p15 p12 hu)
   let p17:=fun hu=>k104 p16 hu
   let p18:=fun hu=>k439 hu p12 p17
   let p19:=nn (fun hu=>k539 a1 p1 hu p18 a2 p17 a0 a3)
   let p20:=fun hu=>k184 hu p19
   let p21:=fun hu=>k205 a3 hu
   let p22:=fun hu=>k199 a3 hu
   let p23:=fun hu=>k542 a0 a1 hu a2 a3
   let p24:=fun hu=>k19 hu a3
   let p25:=fun hu=>k208 a3 hu
   let p26:=nn (fun hu=>k440 a0 p24 p25 hu)
   let p27:=fun hu=>k215 p26 hu
   let p28:=fun hu=>k520 p0 p20 p21 p22 a1 a2 hu p23 p27
   let p29:=fun hu=>k337 hu p19
   k601 p12 p28 p15 p29 p23
  have k625:c 39 ≠ 1 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k622 hu a1 a2 a3)
   let p1:=fun hu=>k624 hu a1 a2 a3
   let p2:=fun hu=>k329 p0 hu
   let p3:=nn (fun hu=>k88 p1 hu p2)
   let p4:=fun hu=>k615 hu a1 a2 a3
   let p5:=nn (fun hu=>k57 a1 p4 hu)
   let p6:=fun hu=>k265 hu p5
   let p7:=fun hu=>k19 hu a3
   let p8:=nn (fun hu=>k63 hu a0 a2)
   let p9:=fun hu=>k318 hu p8
   let p10:=fun hu=>k588 hu a3
   let p11:=nn (fun hu=>k60 p9 hu p10)
   let p12:=fun hu=>k220 hu p11
   let p13:=fun hu=>k310 hu p11
   let p14:=fun hu=>k324 p8 hu
   let p15:=fun hu=>k608 p0 hu p14 a0 a3
   let p16:=nn (fun hu=>k53 hu p13 p15)
   let p17:=fun hu=>k107 hu p16
   let p18:=fun hu=>k202 a3 hu
   let p19:=fun hu=>k558 hu p0 p15 p18
   let p20:=nn (fun hu=>k2 p17 p19 hu)
   let p21:=fun hu=>k104 p20 hu
   let p22:=nn (fun hu=>k23 hu p12 p21)
   let p23:=fun hu=>k216 p22 hu
   let p24:=fun hu=>k439 hu p19 p21
   let p25:=nn (fun hu=>k25 p23 p24 hu)
   let p26:=fun hu=>k121 hu p8
   let p27:=nn (fun hu=>k513 p0 p3 p6 a2 p7 p25 p26 hu)
   let p28:=fun hu=>k187 hu p3
   let p29:=fun hu=>k287 hu p0
   let p30:=fun hu=>k504 hu p28 p29
   let p31:=nn (fun hu=>k553 p27 p28 hu p30)
   let p32:=nn (fun hu=>k592 p25 p30 hu)
   k77 p31 p32
  have k626:c 53 = 0 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k213 hu a0
   let p1:=fun hu=>k526 a3 a2 hu p0 a1
   let p2:=fun hu=>k615 hu a1 a2 a3
   let p3:=nn (fun hu=>k57 a1 p2 hu)
   let p4:=fun hu=>k265 hu p3
   let p5:=fun hu=>k205 a3 hu
   let p6:=fun hu=>k554 p1 p4 hu a2 p5
   let p7:=nn (fun hu=>k625 hu a1 a2 a3)
   let p8:=fun hu=>k122 hu p7
   let p9:=fun hu=>k306 hu a0
   let p10:=nn (fun hu=>k49 p9 p1 hu)
   let p11:=fun hu=>k120 hu p10
   k4 p6 p8 p11
  have k627:c 53 ≠ 2 → c 18 ≠ 1 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k626 hu a2 a3 a4
   let p1:=nn (fun hu=>k95 p0 hu a0)
   let p2:=fun hu=>k190 hu p1
   let p3:=nn (fun hu=>k622 hu a2 a3 a4)
   let p4:=fun hu=>k287 hu p3
   let p5:=fun hu=>k504 hu p2 p4
   let p6:=fun hu=>k340 hu p1
   let p7:=fun hu=>k592 hu p5 p6
   let p8:=nn (fun hu=>k25 hu a1 p7)
   let p9:=fun hu=>k307 hu p1
   let p10:=fun hu=>k615 hu a2 a3 a4
   let p11:=nn (fun hu=>k57 a2 p10 hu)
   let p12:=fun hu=>k265 hu p11
   let p13:=fun hu=>k205 a4 hu
   let p14:=fun hu=>k554 p9 p12 hu a3 p13
   let p15:=nn (fun hu=>k625 hu a2 a3 a4)
   let p16:=fun hu=>k122 hu p15
   let p17:=nn (fun hu=>k4 p14 p16 hu)
   let p18:=fun hu=>k117 p17 hu
   k567 p8 p6 p14 p18
  have k628:c 18 ≠ 1 → c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k627 hu a0 a1 a2 a3)
   let p1:=fun hu=>k624 hu a1 a2 a3
   let p2:=nn (fun hu=>k622 hu a1 a2 a3)
   let p3:=fun hu=>k329 p2 hu
   let p4:=nn (fun hu=>k88 p1 hu p3)
   let p5:=fun hu=>k187 hu p4
   let p6:=fun hu=>k287 hu p2
   let p7:=fun hu=>k504 hu p5 p6
   let p8:=nn (fun hu=>k553 p0 p5 hu p7)
   let p9:=fun hu=>k224 hu p8
   let p10:=fun hu=>k77 p8 hu
   let p11:=fun hu=>k592 hu p7 p10
   k25 p9 a0 p11
  have k629:c 35 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k615 hu a0 a1 a2
   let p1:=nn (fun hu=>k57 a0 p0 hu)
   let p2:=fun hu=>k265 hu p1
   let p3:=nn (fun hu=>k625 hu a0 a1 a2)
   let p4:=fun hu=>k122 hu p3
   let p5:=fun hu=>k319 hu p3
   let p6:=fun hu=>k588 hu a2
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k219 hu p7
   let p9:=nn (fun hu=>k628 hu a0 a1 a2)
   let p10:=fun hu=>k217 hu p9
   let p11:=nn (fun hu=>k23 p8 p10 hu)
   let p12:=fun hu=>k117 hu p11
   let p13:=nn (fun hu=>k4 hu p4 p12)
   let p14:=fun hu=>k205 a2 hu
   let p15:=nn (fun hu=>k554 hu p2 p13 a1 p14)
   let p16:=fun hu=>k626 hu a0 a1 a2
   let p17:=fun hu=>k624 hu a0 a1 a2
   let p18:=nn (fun hu=>k622 hu a0 a1 a2)
   let p19:=fun hu=>k329 p18 hu
   let p20:=nn (fun hu=>k88 p17 hu p19)
   let p21:=fun hu=>k187 hu p20
   let p22:=fun hu=>k124 p13 hu
   let p23:=fun hu=>k371 hu
   let p24:=fun hu=>k227 p9 hu
   let p25:=nn (fun hu=>k94 p23 p24 hu)
   let p26:=fun hu=>k353 hu p25
   let p27:=fun hu=>k553 hu p21 p22 p26
   let p28:=nn (fun hu=>k95 p16 hu p27)
   k307 p15 p28
  have k630:c 25 ≠ 2 → c 2 = 0 → c 53 ≠ 2 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k629 hu a3 a4)
   let p1:=fun hu=>k263 hu p0
   let p2:=nn (fun hu=>k34 p1 hu a0)
   let p3:=fun hu=>k118 a1 hu
   let p4:=fun hu=>k205 a4 hu
   let p5:=nn (fun hu=>k554 hu a0 a1 a3 p4)
   let p6:=fun hu=>k307 p5 hu
   let p7:=nn (fun hu=>k95 hu p6 a2)
   let p8:=fun hu=>k213 hu p7
   let p9:=fun hu=>k199 a4 hu
   let p10:=nn (fun hu=>k21 p8 p9 hu)
   let p11:=fun hu=>k143 hu p10
   let p12:=fun hu=>k530 hu p4 p11
   k557 p2 p3 p12 p11
  have k631:c 34 ≠ 1 → c 40 = 2 → c 7 ≠ 2 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k202 a4 hu
   let p1:=nn (fun hu=>k629 hu a3 a4)
   let p2:=fun hu=>k312 p1 hu
   let p3:=nn (fun hu=>k63 p2 hu a3)
   let p4:=fun hu=>k319 hu p3
   let p5:=fun hu=>k588 hu a4
   let p6:=nn (fun hu=>k60 hu p4 p5)
   let p7:=fun hu=>k309 hu p6
   let p8:=nn (fun hu=>k53 p7 a0 hu)
   let p9:=fun hu=>k274 hu p8
   let p10:=nn (fun hu=>k36 hu p0 p9)
   let p11:=fun hu=>k315 p1 hu
   let p12:=fun hu=>k208 a4 hu
   let p13:=fun hu=>k241 hu p1
   let p14:=fun hu=>k432 hu a2 a1
   let p15:=fun hu=>k277 p10 hu
   let p16:=fun hu=>k373 hu
   let p17:=fun hu=>k197 hu a1
   let p18:=nn (fun hu=>k17 hu p16 p17)
   let p19:=fun hu=>k133 hu p18
   let p20:=fun hu=>k231 hu a1
   let p21:=fun hu=>k522 hu p14 p15 p19 p20 p12
   let p22:=fun hu=>k523 hu p21 p19
   let p23:=nn (fun hu=>k11 p22 hu a2)
   let p24:=nn (fun hu=>k434 p23 hu p21 p11)
   let p25:=fun hu=>k239 hu p24
   let p26:=nn (fun hu=>k29 p13 p25 hu)
   let p27:=fun hu=>k246 p26 hu
   let p28:=nn (fun hu=>k86 hu p12 p27)
   let p29:=fun hu=>k235 hu p28
   let p30:=nn (fun hu=>k27 p29 hu p20)
   let p31:=fun hu=>k233 p30 hu
   let p32:=nn (fun hu=>k460 a1 p11 a2 p31 hu)
   let p33:=fun hu=>k81 p32 hu
   let p34:=fun hu=>k46 hu p24
   let p35:=nn (fun hu=>k72 p14 p31 hu)
   let p36:=fun hu=>k335 p35 hu
   let p37:=fun hu=>k301 p24 hu
   let p38:=fun hu=>k257 hu p8
   let p39:=fun hu=>k606 hu p37 p38
   k429 p10 p33 a0 p34 p36 p39
  have k632:c 40 = 2 → c 25 = 2 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k202 a3 hu
   let p1:=nn (fun hu=>k629 hu a2 a3)
   let p2:=fun hu=>k315 p1 hu
   let p3:=fun hu=>k58 p1 hu
   let p4:=nn (fun hu=>k467 a1 p3 hu)
   let p5:=fun hu=>k155 hu p4
   let p6:=nn (fun hu=>k631 hu a0 p5 a2 a3)
   let p7:=fun hu=>k295 hu p6
   let p8:=nn (fun hu=>k552 a1 a0 p3 hu a3)
   let p9:=fun hu=>k299 hu p8
   let p10:=nn (fun hu=>k45 hu p7 p9)
   let p11:=fun hu=>k300 p10 hu
   let p12:=nn (fun hu=>k460 a0 p2 p5 hu p11)
   let p13:=fun hu=>k334 p12 hu
   let p14:=fun hu=>k331 p12 hu
   let p15:=nn (fun hu=>k79 p11 p14 hu)
   let p16:=fun hu=>k344 p15 hu
   let p17:=fun hu=>k498 hu p13 p16
   let p18:=nn (fun hu=>k36 hu p0 p17)
   let p19:=fun hu=>k288 hu p10
   let p20:=fun hu=>k292 hu p12
   let p21:=nn (fun hu=>k43 p19 p20 hu)
   let p22:=fun hu=>k432 hu p5 a0
   let p23:=fun hu=>k373 hu
   let p24:=fun hu=>k197 hu a0
   let p25:=nn (fun hu=>k17 hu p23 p24)
   let p26:=fun hu=>k133 hu p25
   let p27:=fun hu=>k231 hu a0
   let p28:=fun hu=>k208 a3 hu
   let p29:=nn (fun hu=>k522 p21 p22 hu p26 p27 p28)
   k277 p18 p29
  have k633:c 49 = 0 → c 7 ≠ 2 → c 35 = 0 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 hu a2
   let p1:=fun hu=>k354 hu a0
   let p2:=fun hu=>k208 a3 hu
   let p3:=nn (fun hu=>k86 p1 p2 hu)
   let p4:=fun hu=>k246 hu p3
   let p5:=nn (fun hu=>k29 p0 hu p4)
   let p6:=fun hu=>k239 p5 hu
   let p7:=fun hu=>k315 a2 hu
   let p8:=fun hu=>k547 hu a1 p6 p7 a0 a3
   let p9:=fun hu=>k548 hu a0 p2
   let p10:=fun hu=>k523 hu p8 p9
   let p11:=fun hu=>k434 hu p6 p8 p7
   k11 p10 p11 a1
  have k634:c 18 = 1 → c 53 ≠ 2 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k629 hu a2 a3)
   let p1:=fun hu=>k312 p0 hu
   let p2:=nn (fun hu=>k63 p1 hu a2)
   let p3:=fun hu=>k122 hu p2
   let p4:=fun hu=>k319 hu p2
   let p5:=fun hu=>k588 hu a3
   let p6:=nn (fun hu=>k60 hu p4 p5)
   let p7:=fun hu=>k219 hu p6
   let p8:=fun hu=>k217 hu a0
   let p9:=nn (fun hu=>k23 p7 p8 hu)
   let p10:=fun hu=>k117 hu p9
   let p11:=nn (fun hu=>k4 hu p3 p10)
   let p12:=nn (fun hu=>k630 hu p11 a1 a2 a3)
   let p13:=fun hu=>k58 p0 hu
   let p14:=nn (fun hu=>k467 p12 p13 hu)
   let p15:=fun hu=>k155 hu p14
   let p16:=fun hu=>k633 hu p15 p0 a3
   let p17:=fun hu=>k632 hu p12 a2 a3
   let p18:=fun hu=>k371 hu
   let p19:=fun hu=>k227 a0 hu
   let p20:=nn (fun hu=>k94 p18 p19 hu)
   let p21:=fun hu=>k353 hu p20
   let p22:=fun hu=>k551 p17 hu p21
   let p23:=nn (fun hu=>k88 p16 p22 hu)
   let p24:=fun hu=>k188 hu p23
   let p25:=fun hu=>k374 hu p17
   let p26:=fun hu=>k199 a3 hu
   let p27:=fun hu=>k582 hu p16 p17 p26
   let p28:=fun hu=>k225 a0 hu
   k610 p24 p21 p25 p27 p28
  have k635:c 7 ≠ 2 → c 40 ≠ 2 → c 53 ≠ 2 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k374 hu a1
   let p1:=nn (fun hu=>k629 hu a3 a4)
   let p2:=fun hu=>k633 hu a0 p1 a4
   let p3:=fun hu=>k199 a4 hu
   let p4:=fun hu=>k582 hu p2 a1 p3
   let p5:=nn (fun hu=>k95 p4 hu a2)
   let p6:=fun hu=>k190 hu p5
   let p7:=fun hu=>k312 p1 hu
   let p8:=nn (fun hu=>k63 p7 hu a3)
   let p9:=fun hu=>k122 hu p8
   let p10:=fun hu=>k58 p1 hu
   let p11:=fun hu=>k315 p1 hu
   let p12:=nn (fun hu=>k418 p10 hu p11 a0)
   let p13:=fun hu=>k268 p12 hu
   let p14:=fun hu=>k395 hu p7 p13 p9
   let p15:=fun hu=>k307 hu p5
   let p16:=nn (fun hu=>k49 p14 p15 hu)
   let p17:=fun hu=>k120 hu p16
   let p18:=nn (fun hu=>k4 hu p9 p17)
   let p19:=fun hu=>k124 p18 hu
   let p20:=fun hu=>k340 hu p5
   let p21:=nn (fun hu=>k76 p19 p20 hu)
   let p22:=fun hu=>k338 p21 hu
   let p23:=nn (fun hu=>k565 hu p0 p6 p22)
   let p24:=fun hu=>k551 a1 hu p22
   let p25:=nn (fun hu=>k88 p2 p24 hu)
   k188 p23 p25
  have k636:c 40 ≠ 2 → c 53 ≠ 2 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k634 hu a1 a2 a3
   let p1:=nn (fun hu=>k629 hu a2 a3)
   let p2:=fun hu=>k58 p1 hu
   let p3:=nn (fun hu=>k635 hu a0 a1 a2 a3)
   let p4:=fun hu=>k155 p3 hu
   let p5:=fun hu=>k467 hu p2 p4
   let p6:=fun hu=>k630 p5 hu a1 a2 a3
   let p7:=fun hu=>k312 p1 hu
   let p8:=nn (fun hu=>k63 p7 hu a2)
   let p9:=fun hu=>k122 hu p8
   let p10:=nn (fun hu=>k4 p6 p9 hu)
   let p11:=fun hu=>k117 p10 hu
   let p12:=nn (fun hu=>k392 p1 p4 hu)
   let p13:=fun hu=>k298 hu p12
   let p14:=nn (fun hu=>k575 p3 p13 hu a0 a3)
   let p15:=fun hu=>k229 p14 hu
   let p16:=nn (fun hu=>k67 p15 hu a0)
   let p17:=fun hu=>k328 p16 hu
   let p18:=fun hu=>k235 p14 hu
   let p19:=fun hu=>k208 a3 hu
   let p20:=nn (fun hu=>k86 p18 p19 hu)
   let p21:=fun hu=>k356 p20 hu
   let p22:=nn (fun hu=>k88 hu p17 p21)
   let p23:=fun hu=>k12 hu p3
   let p24:=fun hu=>k158 p3 hu
   let p25:=nn (fun hu=>k541 hu p0 a2 p11 p22 a3 p23 p24 p13)
   let p26:=fun hu=>k337 hu p25
   let p27:=fun hu=>k567 hu p26 p6 p11
   let p28:=fun hu=>k85 p25 hu
   let p29:=fun hu=>k592 hu p28 p26
   k25 p27 p0 p29
  have k637:c 47 = 1 → c 17 ≠ 2 → c 2 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k337 hu a0
   let p1:=fun hu=>k567 hu p0 a2 a1
   let p2:=fun hu=>k85 a0 hu
   let p3:=fun hu=>k592 hu p2 p0
   k25 p1 a3 p3
  have k638:c 53 ≠ 2 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k629 hu a1 a2)
   let p1:=fun hu=>k263 hu p0
   let p2:=nn (fun hu=>k636 hu a0 a1 a2)
   let p3:=fun hu=>k632 p2 hu a1 a2
   let p4:=nn (fun hu=>k34 p1 hu p3)
   let p5:=fun hu=>k630 p3 hu a0 a1 a2
   let p6:=fun hu=>k312 p0 hu
   let p7:=nn (fun hu=>k63 p6 hu a1)
   let p8:=fun hu=>k122 hu p7
   let p9:=nn (fun hu=>k4 p5 p8 hu)
   let p10:=fun hu=>k117 p9 hu
   let p11:=fun hu=>k634 hu a0 a1 a2
   let p12:=fun hu=>k637 hu p10 p5 p11
   let p13:=fun hu=>k58 p0 hu
   let p14:=fun hu=>k315 p0 hu
   let p15:=nn (fun hu=>k418 p13 p3 p14 hu)
   let p16:=fun hu=>k12 hu p15
   let p17:=fun hu=>k158 p15 hu
   let p18:=fun hu=>k588 hu a2
   let p19:=nn (fun hu=>k400 p4 hu p6 p18)
   let p20:=fun hu=>k298 hu p19
   let p21:=fun hu=>k541 p12 p11 a1 p10 hu a2 p16 p17 p20
   let p22:=fun hu=>k329 p2 hu
   let p23:=nn (fun hu=>k88 p21 hu p22)
   let p24:=fun hu=>k19 hu a2
   let p25:=fun hu=>k529 hu p2 p3 p23 p11 a1 p24 a0
   let p26:=fun hu=>k126 p9 hu
   let p27:=nn (fun hu=>k76 p25 hu p26)
   let p28:=fun hu=>k340 p27 hu
   let p29:=nn (fun hu=>k95 hu p28 a0)
   let p30:=fun hu=>k306 hu p29
   let p31:=fun hu=>k205 a2 hu
   let p32:=fun hu=>k213 hu p29
   let p33:=fun hu=>k199 a2 hu
   let p34:=nn (fun hu=>k21 p32 p33 hu)
   let p35:=fun hu=>k143 hu p34
   let p36:=fun hu=>k530 hu p31 p35
   k557 p4 p30 p36 p35
  have k639:c 1 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k3 hu a0 a1)
   k360 p0
  have k640:c 3 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k6 a0 hu a1)
   k361 p0
  have k641:c 12 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k16 hu a0 a1)
   k363 p0
  have k642:c 14 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k17 a0 hu a1)
   k373 p0
  have k643:c 22 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k31 hu a0 a1)
   k365 p0
  have k644:c 23 ≠ 1 → c 23 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k32 hu a0 a1)
   k366 p0
  have k645:c 36 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k59 hu a0 a1)
   k368 p0
  have k646:c 51 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k93 hu a0 a1)
   k370 p0
  have k647:c 52 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k94 hu a0 a1)
   k371 p0
  have k648:c 54 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k99 hu a0 a1)
   k372 p0
  have k649:c 40 = 2 → c 43 ≠ 0 → c 49 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 a0 hu
   let p1:=nn (fun hu=>k88 a2 hu p0)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k287 hu a0
   let p4:=fun hu=>k504 hu p2 p3
   k553 a3 p2 a1 p4
  have k650:c 40 ≠ 2 → c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k19 hu a2
   let p1:=fun hu=>k208 a2 hu
   let p2:=nn (fun hu=>k638 hu a1 a2)
   let p3:=fun hu=>k215 hu p2
   let p4:=fun hu=>k440 hu p0 p1 p3
   let p5:=nn (fun hu=>k629 hu a1 a2)
   let p6:=fun hu=>k58 p5 hu
   let p7:=fun hu=>k312 p5 hu
   let p8:=nn (fun hu=>k63 p7 hu a1)
   let p9:=fun hu=>k122 hu p8
   let p10:=fun hu=>k489 p9 hu p7 p0 p2
   let p11:=fun hu=>k315 p5 hu
   let p12:=nn (fun hu=>k418 p6 p10 p11 hu)
   let p13:=fun hu=>k263 hu p5
   let p14:=nn (fun hu=>k34 p13 hu p10)
   let p15:=fun hu=>k588 hu a2
   let p16:=nn (fun hu=>k400 p14 hu p7 p15)
   let p17:=fun hu=>k298 hu p16
   let p18:=nn (fun hu=>k575 p12 p17 hu a0 a2)
   let p19:=fun hu=>k229 p18 hu
   let p20:=nn (fun hu=>k67 p19 hu a0)
   let p21:=fun hu=>k328 p20 hu
   let p22:=fun hu=>k235 p18 hu
   let p23:=nn (fun hu=>k86 p22 p1 hu)
   let p24:=fun hu=>k356 p23 hu
   k88 p4 p21 p24
  have k651:c 39 ≠ 2 → c 15 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k629 hu a0 a1)
   let p1:=fun hu=>k312 p0 hu
   let p2:=nn (fun hu=>k63 p1 hu a0)
   let p3:=fun hu=>k319 hu p2
   let p4:=fun hu=>k588 hu a1
   let p5:=nn (fun hu=>k60 hu p3 p4)
   let p6:=fun hu=>k219 hu p5
   let p7:=nn (fun hu=>k650 hu a0 a1)
   let p8:=fun hu=>k19 hu a1
   let p9:=fun hu=>k208 a1 hu
   let p10:=nn (fun hu=>k638 hu a0 a1)
   let p11:=fun hu=>k215 hu p10
   let p12:=fun hu=>k440 hu p8 p9 p11
   let p13:=nn (fun hu=>k649 p7 hu p12 p10)
   let p14:=fun hu=>k224 hu p13
   let p15:=fun hu=>k329 p7 hu
   let p16:=nn (fun hu=>k88 p12 hu p15)
   let p17:=fun hu=>k187 hu p16
   let p18:=fun hu=>k287 hu p7
   let p19:=fun hu=>k504 hu p17 p18
   let p20:=fun hu=>k77 p13 hu
   let p21:=fun hu=>k592 hu p19 p20
   let p22:=nn (fun hu=>k25 p14 hu p21)
   let p23:=fun hu=>k217 hu p22
   let p24:=fun hu=>k124 hu p13
   let p25:=fun hu=>k122 hu p2
   let p26:=nn (fun hu=>k4 p24 p25 hu)
   let p27:=fun hu=>k117 p26 hu
   k23 p6 p23 p27
  have k652:c 32 = 0 → c 41 ≠ 0 → c 46 ≠ 0 → c 40 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k202 a4 hu
   let p1:=fun hu=>k588 hu a4
   let p2:=nn (fun hu=>k651 hu a4)
   let p3:=fun hu=>k66 hu p2
   let p4:=fun hu=>k435 hu a1 p1 a2 p3
   let p5:=fun hu=>k300 a0 hu
   let p6:=nn (fun hu=>k460 a3 a1 p4 hu p5)
   let p7:=fun hu=>k334 p6 hu
   let p8:=fun hu=>k331 p6 hu
   let p9:=nn (fun hu=>k79 p5 p8 hu)
   let p10:=fun hu=>k344 p9 hu
   let p11:=fun hu=>k498 hu p7 p10
   let p12:=nn (fun hu=>k36 hu p0 p11)
   let p13:=fun hu=>k288 hu a0
   let p14:=fun hu=>k292 hu p6
   let p15:=nn (fun hu=>k43 p13 p14 hu)
   let p16:=fun hu=>k73 hu p6
   let p17:=fun hu=>k197 hu a3
   let p18:=nn (fun hu=>k642 hu p17)
   let p19:=fun hu=>k133 hu p18
   let p20:=fun hu=>k231 hu a3
   let p21:=fun hu=>k208 a4 hu
   let p22:=nn (fun hu=>k522 p15 p16 hu p19 p20 p21)
   k277 p12 p22
  have k653:c 40 = 2 → c 53 = 2 → c 49 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k649 a0 hu a2 a1)
   let p1:=fun hu=>k124 hu p0
   let p2:=nn (fun hu=>k651 hu a3)
   let p3:=fun hu=>k123 hu p2
   let p4:=nn (fun hu=>k4 p1 hu p3)
   let p5:=fun hu=>k119 p4 hu
   let p6:=fun hu=>k308 hu a1
   let p7:=nn (fun hu=>k49 hu p5 p6)
   let p8:=fun hu=>k303 p7 hu
   let p9:=fun hu=>k66 hu p2
   let p10:=fun hu=>k608 a0 hu p8 p9 a3
   let p11:=fun hu=>k202 a3 hu
   let p12:=fun hu=>k558 hu a0 p10 p11
   let p13:=fun hu=>k329 a0 hu
   let p14:=nn (fun hu=>k88 a2 hu p13)
   let p15:=fun hu=>k187 hu p14
   let p16:=fun hu=>k287 hu a0
   let p17:=fun hu=>k504 hu p15 p16
   let p18:=fun hu=>k77 p0 hu
   let p19:=fun hu=>k592 hu p17 p18
   let p20:=nn (fun hu=>k601 p12 p19 hu p18 p1)
   let p21:=fun hu=>k107 p20 hu
   let p22:=nn (fun hu=>k53 p21 hu p10)
   let p23:=fun hu=>k310 p22 hu
   let p24:=fun hu=>k588 hu a3
   let p25:=nn (fun hu=>k60 hu p23 p24)
   let p26:=fun hu=>k321 p25 hu
   let p27:=fun hu=>k652 hu p26 p8 a0 a3
   let p28:=fun hu=>k295 hu p22
   let p29:=nn (fun hu=>k45 p27 p28 hu)
   let p30:=fun hu=>k290 hu p29
   let p31:=fun hu=>k197 hu a0
   let p32:=nn (fun hu=>k642 hu p31)
   let p33:=fun hu=>k133 hu p32
   let p34:=fun hu=>k523 hu p30 p33
   let p35:=fun hu=>k434 hu p28 p30 p26
   let p36:=fun hu=>k435 hu p26 p24 p8 p9
   k11 p34 p35 p36
  have k654:c 18 = 1 → c 29 ≠ 1 → c 11 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k225 a0 hu
   let p1:=nn (fun hu=>k610 a2 hu a1 a3 p0)
   let p2:=fun hu=>k227 a0 hu
   let p3:=nn (fun hu=>k647 p2 hu)
   k353 p1 p3
  have k655:c 19 = 0 → c 40 ≠ 2 → c 49 ≠ 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=nn (fun hu=>k67 p0 hu a1)
   let p2:=fun hu=>k328 p1 hu
   let p3:=fun hu=>k235 a0 hu
   let p4:=nn (fun hu=>k86 p3 a3 hu)
   let p5:=fun hu=>k356 p4 hu
   k88 a2 p2 p5
  have k656:c 37 = 0 → c 19 ≠ 0 → c 40 ≠ 2 → c 53 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k199 a4 hu
   let p1:=fun hu=>k215 hu a3
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k141 hu p2
   let p4:=fun hu=>k374 hu a2
   let p5:=fun hu=>k191 hu a3
   let p6:=fun hu=>k97 hu a3
   let p7:=fun hu=>k654 hu p4 p5 p6
   let p8:=fun hu=>k341 hu a3
   let p9:=fun hu=>k308 hu a3
   let p10:=nn (fun hu=>k474 a0 p3 hu p7 p8 p9)
   let p11:=nn (fun hu=>k575 p10 hu a1 a2 a4)
   let p12:=fun hu=>k298 p11 hu
   let p13:=fun hu=>k155 p10 hu
   let p14:=fun hu=>k318 a0 hu
   let p15:=fun hu=>k61 a0 hu
   let p16:=nn (fun hu=>k396 p12 p13 hu p14 p15)
   let p17:=fun hu=>k219 hu a0
   let p18:=fun hu=>k478 hu p17 p7 p8
   let p19:=fun hu=>k19 hu a4
   let p20:=fun hu=>k489 p18 hu p14 p19 a3
   k444 p16 p20 p14 p18 p9
  have k657:c 7 = 2 → c 19 ≠ 0 → c 40 ≠ 2 → c 53 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k130 hu a0
   let p1:=nn (fun hu=>k640 hu p0)
   let p2:=fun hu=>k127 p1 hu
   let p3:=fun hu=>k464 hu a2 p2
   let p4:=nn (fun hu=>k27 a1 p3 hu)
   let p5:=fun hu=>k137 hu p4
   let p6:=fun hu=>k202 a4 hu
   let p7:=fun hu=>k208 a4 hu
   let p8:=fun hu=>k237 p4 hu
   let p9:=nn (fun hu=>k86 hu p7 p8)
   let p10:=fun hu=>k357 p9 hu
   let p11:=nn (fun hu=>k575 a0 hu a1 a2 a4)
   let p12:=fun hu=>k289 hu p11
   let p13:=fun hu=>k158 a0 hu
   let p14:=nn (fun hu=>k43 hu p12 p13)
   let p15:=fun hu=>k291 p14 hu
   let p16:=fun hu=>k234 p4 hu
   let p17:=nn (fun hu=>k72 p15 hu p16)
   let p18:=fun hu=>k334 p17 hu
   let p19:=nn (fun hu=>k91 p10 p18 hu)
   let p20:=fun hu=>k279 hu p19
   let p21:=nn (fun hu=>k36 hu p6 p20)
   let p22:=fun hu=>k272 p21 hu
   let p23:=fun hu=>k295 p11 hu
   let p24:=nn (fun hu=>k53 p22 p23 hu)
   let p25:=fun hu=>k257 hu p24
   let p26:=fun hu=>k374 hu a2
   let p27:=fun hu=>k191 hu a3
   let p28:=fun hu=>k97 hu a3
   let p29:=fun hu=>k654 hu p26 p27 p28
   let p30:=fun hu=>k476 hu p23 p29 p25
   let p31:=fun hu=>k341 hu a3
   let p32:=fun hu=>k478 hu p30 p29 p31
   k415 p5 p3 p25 p30 p32 p16 p20 a3
  have k658:c 53 = 2 → c 49 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k653 hu a0 a1 a2
   let p1:=fun hu=>k208 a2 hu
   let p2:=fun hu=>k655 hu p0 a1 p1
   let p3:=fun hu=>k656 hu p2 p0 a0 a2
   let p4:=fun hu=>k588 hu a2
   let p5:=nn (fun hu=>k60 p3 hu p4)
   let p6:=fun hu=>k310 hu p5
   let p7:=fun hu=>k657 hu p2 p0 a0 a2
   let p8:=fun hu=>k19 hu a2
   let p9:=fun hu=>k374 hu p0
   let p10:=fun hu=>k191 hu a0
   let p11:=fun hu=>k97 hu a0
   let p12:=fun hu=>k654 hu p9 p10 p11
   let p13:=fun hu=>k341 hu a0
   let p14:=fun hu=>k308 hu a0
   let p15:=fun hu=>k215 hu a0
   let p16:=nn (fun hu=>k492 p6 p7 p8 p12 p13 p14 p15 hu)
   let p17:=fun hu=>k260 p16 hu
   let p18:=fun hu=>k257 p16 hu
   let p19:=nn (fun hu=>k53 hu p6 p18)
   let p20:=fun hu=>k272 hu p19
   let p21:=fun hu=>k202 a2 hu
   let p22:=nn (fun hu=>k36 p20 p21 hu)
   let p23:=fun hu=>k279 p22 hu
   let p24:=fun hu=>k294 hu p19
   let p25:=fun hu=>k604 p0 p17 p23 p24 a1 hu a2
   let p26:=nn (fun hu=>k651 hu a2)
   let p27:=fun hu=>k314 hu p26
   let p28:=nn (fun hu=>k57 hu p25 p27)
   let p29:=fun hu=>k315 p28 hu
   let p30:=fun hu=>k322 p5 hu
   let p31:=fun hu=>k589 hu p2 p23 p17 p0 p1
   let p32:=nn (fun hu=>k45 p24 p31 hu)
   let p33:=fun hu=>k299 p32 hu
   k68 p29 p30 p33
  have k659:c 34 = 0 → c 32 ≠ 1 → c 40 ≠ 2 → c 49 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k294 hu a0
   let p1:=nn (fun hu=>k45 p0 a1 hu)
   let p2:=fun hu=>k302 p1 hu
   let p3:=fun hu=>k272 hu a0
   let p4:=fun hu=>k202 a4 hu
   let p5:=nn (fun hu=>k36 p3 p4 hu)
   let p6:=fun hu=>k279 p5 hu
   let p7:=fun hu=>k604 a2 p2 p6 p0 a3 hu a4
   let p8:=nn (fun hu=>k651 hu a4)
   let p9:=fun hu=>k314 hu p8
   let p10:=nn (fun hu=>k57 hu p7 p9)
   let p11:=fun hu=>k309 a0 hu
   let p12:=fun hu=>k588 hu a4
   let p13:=nn (fun hu=>k60 p11 hu p12)
   let p14:=fun hu=>k322 p13 hu
   let p15:=fun hu=>k299 p1 hu
   let p16:=nn (fun hu=>k68 hu p14 p15)
   k315 p10 p16
  have k660:c 47 ≠ 2 → c 43 ≠ 1 → c 53 ≠ 0 → c 40 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k374 hu a3
   let p1:=nn (fun hu=>k610 hu a0 p0 a2 a1)
   let p2:=fun hu=>k551 a3 hu a0
   let p3:=nn (fun hu=>k88 a4 p2 hu)
   k188 p1 p3
  have k661:c 18 ≠ 1 → c 34 ≠ 0 → c 2 = 1 → c 18 ≠ 0 → c 43 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k478 a2 hu a0 a4)
   let p1:=fun hu=>k219 p0 hu
   let p2:=nn (fun hu=>k60 p1 hu a5)
   let p3:=fun hu=>k310 hu p2
   let p4:=fun hu=>k102 hu p0
   let p5:=nn (fun hu=>k25 a3 a0 hu)
   let p6:=fun hu=>k223 p5 hu
   let p7:=nn (fun hu=>k643 hu p6)
   let p8:=fun hu=>k105 hu p7
   let p9:=nn (fun hu=>k2 p4 p8 hu)
   let p10:=fun hu=>k109 p9 hu
   k53 a1 p3 p10
  have k662:c 40 ≠ 2 → c 49 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k374 hu a0
   let p1:=fun hu=>k199 a2 hu
   let p2:=fun hu=>k582 hu a1 a0 p1
   let p3:=fun hu=>k658 hu a1 a2
   let p4:=nn (fun hu=>k95 p2 hu p3)
   let p5:=fun hu=>k340 hu p4
   let p6:=nn (fun hu=>k660 hu p5 p2 a0 a1)
   let p7:=fun hu=>k185 hu p6
   let p8:=fun hu=>k654 hu p0 p7 p2
   let p9:=fun hu=>k338 hu p6
   let p10:=nn (fun hu=>k76 hu p5 p9)
   let p11:=fun hu=>k124 hu p10
   let p12:=nn (fun hu=>k651 hu a2)
   let p13:=fun hu=>k123 hu p12
   let p14:=nn (fun hu=>k4 p11 hu p13)
   let p15:=fun hu=>k224 hu p10
   let p16:=fun hu=>k588 hu a2
   let p17:=nn (fun hu=>k661 p8 hu p14 p15 p9 p16)
   let p18:=nn (fun hu=>k659 p17 hu a0 a1 a2)
   let p19:=fun hu=>k208 a2 hu
   let p20:=fun hu=>k655 hu a0 a1 p19
   let p21:=fun hu=>k272 hu p17
   let p22:=fun hu=>k202 a2 hu
   let p23:=nn (fun hu=>k36 p21 p22 hu)
   let p24:=fun hu=>k279 p23 hu
   let p25:=nn (fun hu=>k25 p15 p8 hu)
   let p26:=fun hu=>k223 p25 hu
   let p27:=nn (fun hu=>k643 hu p26)
   let p28:=fun hu=>k105 hu p27
   let p29:=nn (fun hu=>k380 p17 p28 hu)
   let p30:=fun hu=>k260 p29 hu
   k589 p18 p20 p24 p30 a0 p19
  have k663:c 34 = 0 → c 49 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k309 a0 hu
   let p1:=fun hu=>k588 hu a2
   let p2:=nn (fun hu=>k60 p0 hu p1)
   let p3:=fun hu=>k220 hu p2
   let p4:=fun hu=>k107 hu a0
   let p5:=nn (fun hu=>k662 hu a1 a2)
   let p6:=fun hu=>k55 a0 hu
   let p7:=fun hu=>k202 a2 hu
   let p8:=fun hu=>k558 hu p5 p6 p7
   let p9:=nn (fun hu=>k2 p4 p8 hu)
   let p10:=fun hu=>k104 p9 hu
   let p11:=nn (fun hu=>k23 hu p3 p10)
   let p12:=fun hu=>k216 p11 hu
   let p13:=fun hu=>k439 hu p8 p10
   let p14:=nn (fun hu=>k25 p12 p13 hu)
   let p15:=fun hu=>k329 p5 hu
   let p16:=nn (fun hu=>k88 a1 hu p15)
   let p17:=fun hu=>k187 hu p16
   let p18:=fun hu=>k287 hu p5
   let p19:=fun hu=>k504 hu p17 p18
   let p20:=fun hu=>k115 hu p11
   let p21:=nn (fun hu=>k651 hu a2)
   let p22:=fun hu=>k123 hu p21
   let p23:=nn (fun hu=>k4 p20 hu p22)
   let p24:=fun hu=>k125 p23 hu
   k592 p14 p19 p24
  have k664:c 50 ≠ 2 → c 30 ≠ 2 → c 45 ≠ 2 → c 27 ≠ 2 → c 34 ≠ 1 → c 32 ≠ 0 → c 19 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k202 a7 hu
   let p1:=nn (fun hu=>k36 hu p0 a3)
   let p2:=fun hu=>k19 hu a7
   let p3:=fun hu=>k208 a7 hu
   let p4:=nn (fun hu=>k428 hu a4 a5 a1 p2 p3 a6 a0 a3)
   let p5:=fun hu=>k332 p4 hu
   k429 p1 p5 a4 a5 a0 a2
  have k665:c 42 ≠ 0 → c 45 ≠ 2 → c 27 ≠ 2 → c 34 ≠ 1 → c 32 ≠ 0 → c 40 = 2 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k208 a6 hu
   let p1:=fun hu=>k202 a6 hu
   let p2:=nn (fun hu=>k36 hu p1 a2)
   let p3:=fun hu=>k277 p2 hu
   let p4:=fun hu=>k197 hu a5
   let p5:=nn (fun hu=>k642 hu p4)
   let p6:=fun hu=>k133 hu p5
   let p7:=fun hu=>k231 hu a5
   let p8:=fun hu=>k522 hu a0 p3 p6 p7 p0
   let p9:=nn (fun hu=>k664 hu p8 a1 a2 a3 a4 p7 a6)
   let p10:=fun hu=>k359 hu p9
   let p11:=nn (fun hu=>k86 hu p0 p10)
   let p12:=fun hu=>k235 hu p11
   let p13:=fun hu=>k335 hu p9
   let p14:=nn (fun hu=>k72 a0 hu p13)
   let p15:=fun hu=>k233 hu p14
   k27 p12 p15 p7
  have k666:c 32 = 1 → c 49 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k301 a0 hu
   let p1:=fun hu=>k663 hu a1 a2
   let p2:=fun hu=>k295 a0 hu
   let p3:=nn (fun hu=>k53 p1 p2 hu)
   let p4:=fun hu=>k257 hu p3
   let p5:=fun hu=>k606 hu p0 p4
   let p6:=fun hu=>k274 hu p3
   let p7:=fun hu=>k46 hu a0
   let p8:=nn (fun hu=>k662 hu a1 a2)
   let p9:=nn (fun hu=>k665 hu p5 p6 p2 p7 p8 a2)
   let p10:=nn (fun hu=>k432 p9 hu p8)
   let p11:=fun hu=>k291 hu p9
   let p12:=fun hu=>k289 hu a0
   let p13:=nn (fun hu=>k43 p11 p12 hu)
   k158 p10 p13
  have k667:c 30 = 2 → c 50 ≠ 0 → c 40 = 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k158 hu a0
   let p1:=fun hu=>k432 hu p0 a2
   let p2:=fun hu=>k231 hu a2
   let p3:=nn (fun hu=>k522 a0 p1 a1 hu p2 a3)
   let p4:=fun hu=>k197 hu a2
   let p5:=nn (fun hu=>k642 hu p4)
   k133 p3 p5
  have k668:c 34 = 2 → c 49 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k199 a2 hu
   let p1:=nn (fun hu=>k662 hu a1 a2)
   let p2:=nn (fun hu=>k651 hu a2)
   let p3:=fun hu=>k66 hu p2
   let p4:=nn (fun hu=>k608 p1 a0 hu p3 a2)
   let p5:=fun hu=>k269 hu p4
   let p6:=fun hu=>k266 hu p4
   let p7:=fun hu=>k666 hu a1 a2
   let p8:=fun hu=>k296 hu a0
   let p9:=nn (fun hu=>k45 hu p7 p8)
   let p10:=fun hu=>k238 hu p9
   let p11:=fun hu=>k297 p9 hu
   let p12:=fun hu=>k288 hu p9
   let p13:=fun hu=>k202 a2 hu
   let p14:=fun hu=>k274 hu a0
   let p15:=nn (fun hu=>k36 hu p13 p14)
   let p16:=fun hu=>k277 p15 hu
   let p17:=fun hu=>k208 a2 hu
   let p18:=fun hu=>k667 hu p16 p1 p17
   let p19:=nn (fun hu=>k43 p12 hu p18)
   let p20:=fun hu=>k292 p19 hu
   let p21:=fun hu=>k300 p9 hu
   let p22:=nn (fun hu=>k460 p1 p11 hu p20 p21)
   let p23:=fun hu=>k161 p22 hu
   let p24:=fun hu=>k561 hu p7 p10 p23
   let p25:=fun hu=>k155 p22 hu
   let p26:=fun hu=>k467 hu p24 p25
   let p27:=nn (fun hu=>k34 p6 hu p26)
   let p28:=fun hu=>k251 hu p27
   let p29:=nn (fun hu=>k644 p28 hu)
   let p30:=fun hu=>k254 p29 hu
   let p31:=nn (fun hu=>k35 p5 hu p30)
   let p32:=fun hu=>k205 a2 hu
   let p33:=nn (fun hu=>k530 p31 p32 hu)
   let p34:=fun hu=>k143 p33 hu
   let p35:=nn (fun hu=>k21 hu p0 p34)
   let p36:=fun hu=>k213 p35 hu
   let p37:=fun hu=>k303 hu p4
   let p38:=fun hu=>k152 p33 hu
   let p39:=nn (fun hu=>k49 p37 hu p38)
   let p40:=fun hu=>k307 p39 hu
   let p41:=fun hu=>k658 hu a1 a2
   k95 p36 p40 p41
  have k669:c 7 = 2 → c 49 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k199 a2 hu
   let p1:=fun hu=>k663 hu a1 a2
   let p2:=fun hu=>k668 hu a1 a2
   let p3:=nn (fun hu=>k53 p1 hu p2)
   let p4:=fun hu=>k310 p3 hu
   let p5:=fun hu=>k588 hu a2
   let p6:=nn (fun hu=>k60 hu p4 p5)
   let p7:=fun hu=>k321 p6 hu
   let p8:=nn (fun hu=>k651 hu a2)
   let p9:=fun hu=>k66 hu p8
   let p10:=nn (fun hu=>k435 a0 p7 p5 hu p9)
   let p11:=fun hu=>k269 hu p10
   let p12:=fun hu=>k266 hu p10
   let p13:=fun hu=>k161 a0 hu
   let p14:=nn (fun hu=>k68 p7 hu p13)
   let p15:=fun hu=>k316 hu p14
   let p16:=fun hu=>k155 a0 hu
   let p17:=fun hu=>k467 hu p15 p16
   let p18:=nn (fun hu=>k34 p12 hu p17)
   let p19:=fun hu=>k251 hu p18
   let p20:=nn (fun hu=>k644 p19 hu)
   let p21:=fun hu=>k254 p20 hu
   let p22:=nn (fun hu=>k35 p11 hu p21)
   let p23:=fun hu=>k205 a2 hu
   let p24:=nn (fun hu=>k530 p22 p23 hu)
   let p25:=fun hu=>k143 p24 hu
   let p26:=nn (fun hu=>k21 hu p0 p25)
   let p27:=fun hu=>k213 p26 hu
   let p28:=fun hu=>k303 hu p10
   let p29:=fun hu=>k152 p24 hu
   let p30:=nn (fun hu=>k49 p28 hu p29)
   let p31:=fun hu=>k307 p30 hu
   let p32:=fun hu=>k658 hu a1 a2
   k95 p27 p31 p32
  have k670:c 32 = 0 → c 49 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k202 a2 hu
   let p1:=nn (fun hu=>k662 hu a1 a2)
   let p2:=fun hu=>k297 a0 hu
   let p3:=fun hu=>k669 hu a1 a2
   let p4:=fun hu=>k300 a0 hu
   let p5:=nn (fun hu=>k460 p1 p2 p3 hu p4)
   let p6:=fun hu=>k334 p5 hu
   let p7:=fun hu=>k331 p5 hu
   let p8:=nn (fun hu=>k79 p4 p7 hu)
   let p9:=fun hu=>k344 p8 hu
   let p10:=fun hu=>k498 hu p6 p9
   let p11:=nn (fun hu=>k36 hu p0 p10)
   let p12:=fun hu=>k288 hu a0
   let p13:=fun hu=>k292 hu p5
   let p14:=nn (fun hu=>k43 p12 p13 hu)
   let p15:=fun hu=>k432 hu p3 p1
   let p16:=fun hu=>k197 hu p1
   let p17:=nn (fun hu=>k642 hu p16)
   let p18:=fun hu=>k133 hu p17
   let p19:=fun hu=>k231 hu p1
   let p20:=fun hu=>k208 a2 hu
   let p21:=nn (fun hu=>k522 p14 p15 hu p18 p19 p20)
   k277 p11 p21
  have k671:c 49 ≠ 0 → c 15 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k670 hu a0 a1
   let p1:=fun hu=>k666 hu a0 a1
   let p2:=nn (fun hu=>k45 p0 p1 hu)
   let p3:=fun hu=>k290 hu p2
   let p4:=nn (fun hu=>k662 hu a0 a1)
   let p5:=fun hu=>k197 hu p4
   let p6:=nn (fun hu=>k642 hu p5)
   let p7:=fun hu=>k133 hu p6
   let p8:=fun hu=>k523 hu p3 p7
   let p9:=fun hu=>k663 hu a0 a1
   let p10:=fun hu=>k668 hu a0 a1
   let p11:=nn (fun hu=>k53 p9 hu p10)
   let p12:=fun hu=>k310 p11 hu
   let p13:=fun hu=>k588 hu a1
   let p14:=nn (fun hu=>k60 hu p12 p13)
   let p15:=fun hu=>k321 p14 hu
   let p16:=fun hu=>k434 hu p1 p3 p15
   let p17:=fun hu=>k669 hu a0 a1
   k11 p8 p16 p17
  have k672:c 34 ≠ 2 → c 40 = 2 → c 34 ≠ 1 → c 42 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k53 hu a2 a0)
   let p1:=fun hu=>k309 p0 hu
   let p2:=fun hu=>k588 hu a4
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k220 hu p3
   let p5:=fun hu=>k202 a4 hu
   let p6:=nn (fun hu=>k593 a0 hu a3 a2 p5)
   let p7:=fun hu=>k104 p6 hu
   let p8:=nn (fun hu=>k23 hu p4 p7)
   let p9:=fun hu=>k216 p8 hu
   let p10:=fun hu=>k558 hu a1 a0 p5
   let p11:=fun hu=>k439 hu p10 p7
   let p12:=nn (fun hu=>k25 p9 p11 hu)
   let p13:=fun hu=>k115 hu p8
   let p14:=nn (fun hu=>k651 hu a4)
   let p15:=fun hu=>k123 hu p14
   let p16:=nn (fun hu=>k4 p13 hu p15)
   let p17:=fun hu=>k125 p16 hu
   let p18:=nn (fun hu=>k592 p12 hu p17)
   let p19:=fun hu=>k287 hu a1
   let p20:=nn (fun hu=>k504 p18 hu p19)
   let p21:=fun hu=>k226 p12 hu
   let p22:=nn (fun hu=>k76 hu p17 p21)
   let p23:=fun hu=>k339 p22 hu
   let p24:=nn (fun hu=>k671 hu a4)
   let p25:=fun hu=>k19 hu a4
   let p26:=fun hu=>k208 a4 hu
   let p27:=nn (fun hu=>k440 p24 p25 p26 hu)
   let p28:=fun hu=>k215 p27 hu
   let p29:=nn (fun hu=>k95 p23 hu p28)
   k190 p20 p29
  have k673:c 40 = 2 → c 32 = 1 → c 7 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k432 hu a2 a0
   let p1:=fun hu=>k301 a1 hu
   let p2:=fun hu=>k295 a1 hu
   let p3:=nn (fun hu=>k672 hu a0 p2 p0 a3)
   let p4:=fun hu=>k257 hu p3
   let p5:=fun hu=>k606 hu p1 p4
   let p6:=fun hu=>k274 hu p3
   let p7:=fun hu=>k46 hu a1
   k665 p0 p5 p6 p2 p7 a0 a3
  have k674:c 34 = 2 → c 32 = 1 → c 7 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k671 hu a3)
   let p1:=fun hu=>k354 hu p0
   let p2:=fun hu=>k208 a3 hu
   let p3:=nn (fun hu=>k86 p1 p2 hu)
   let p4:=fun hu=>k359 p3 hu
   let p5:=fun hu=>k472 hu a2 p0 p2
   let p6:=fun hu=>k202 a3 hu
   let p7:=fun hu=>k274 hu a0
   let p8:=nn (fun hu=>k36 hu p6 p7)
   let p9:=fun hu=>k277 p8 hu
   let p10:=fun hu=>k548 hu p0 p2
   let p11:=fun hu=>k673 hu a1 a2 a3
   let p12:=nn (fun hu=>k455 p0 p11 hu p2)
   let p13:=fun hu=>k28 p12 hu
   let p14:=fun hu=>k522 hu p5 p9 p10 p13 p2
   let p15:=fun hu=>k301 a1 hu
   let p16:=fun hu=>k257 hu a0
   let p17:=fun hu=>k606 hu p15 p16
   let p18:=fun hu=>k56 hu a0
   let p19:=fun hu=>k46 hu a1
   k664 p4 p14 p17 p7 p18 p19 p13 a3
  have k675:c 32 = 1 → c 7 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k671 hu a2)
   let p1:=fun hu=>k186 hu p0
   let p2:=fun hu=>k295 a0 hu
   let p3:=fun hu=>k674 hu a0 a1 a2
   let p4:=nn (fun hu=>k53 hu p2 p3)
   let p5:=fun hu=>k309 p4 hu
   let p6:=fun hu=>k588 hu a2
   let p7:=nn (fun hu=>k60 p5 hu p6)
   let p8:=fun hu=>k220 hu p7
   let p9:=fun hu=>k208 a2 hu
   let p10:=fun hu=>k472 hu a1 p0 p9
   let p11:=fun hu=>k202 a2 hu
   let p12:=nn (fun hu=>k593 p3 hu p10 p2 p11)
   let p13:=fun hu=>k104 p12 hu
   let p14:=nn (fun hu=>k23 hu p8 p13)
   let p15:=fun hu=>k216 p14 hu
   let p16:=fun hu=>k566 hu p10 p3 p11
   let p17:=fun hu=>k439 hu p16 p13
   let p18:=nn (fun hu=>k25 p15 p17 hu)
   let p19:=fun hu=>k115 hu p14
   let p20:=nn (fun hu=>k651 hu a2)
   let p21:=fun hu=>k123 hu p20
   let p22:=nn (fun hu=>k4 p19 hu p21)
   let p23:=fun hu=>k125 p22 hu
   let p24:=nn (fun hu=>k592 p18 hu p23)
   let p25:=fun hu=>k185 hu p24
   let p26:=nn (fun hu=>k15 p1 hu p25)
   let p27:=fun hu=>k226 p18 hu
   let p28:=nn (fun hu=>k76 hu p23 p27)
   let p29:=fun hu=>k339 p28 hu
   let p30:=fun hu=>k19 hu a2
   let p31:=nn (fun hu=>k440 p0 p30 p9 hu)
   let p32:=fun hu=>k215 p31 hu
   let p33:=nn (fun hu=>k95 p29 hu p32)
   k190 p26 p33
  have k676:c 7 ≠ 2 → c 15 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k671 hu a1)
   let p1:=fun hu=>k186 hu p0
   let p2:=fun hu=>k633 p0 a0 hu a1
   let p3:=nn (fun hu=>k651 hu a1)
   let p4:=fun hu=>k314 hu p3
   let p5:=nn (fun hu=>k57 p2 hu p4)
   let p6:=fun hu=>k242 hu p5
   let p7:=fun hu=>k354 hu p0
   let p8:=fun hu=>k208 a1 hu
   let p9:=nn (fun hu=>k86 p7 p8 hu)
   let p10:=fun hu=>k246 hu p9
   let p11:=nn (fun hu=>k29 hu p6 p10)
   let p12:=fun hu=>k238 p11 hu
   let p13:=fun hu=>k675 hu a0 a1
   let p14:=nn (fun hu=>k45 p12 p13 hu)
   let p15:=fun hu=>k299 p14 hu
   let p16:=nn (fun hu=>k487 hu p2 a0 p15)
   let p17:=fun hu=>k321 hu p16
   let p18:=fun hu=>k588 hu a1
   let p19:=nn (fun hu=>k60 p17 hu p18)
   let p20:=fun hu=>k220 hu p19
   let p21:=fun hu=>k296 p14 hu
   let p22:=fun hu=>k472 hu a0 p0 p8
   let p23:=fun hu=>k310 hu p19
   let p24:=fun hu=>k202 a1 hu
   let p25:=nn (fun hu=>k593 p21 hu p22 p23 p24)
   let p26:=fun hu=>k104 p25 hu
   let p27:=nn (fun hu=>k23 hu p20 p26)
   let p28:=fun hu=>k216 p27 hu
   let p29:=fun hu=>k566 hu p22 p21 p24
   let p30:=fun hu=>k439 hu p29 p26
   let p31:=nn (fun hu=>k25 p28 p30 hu)
   let p32:=fun hu=>k115 hu p27
   let p33:=fun hu=>k123 hu p3
   let p34:=nn (fun hu=>k4 p32 hu p33)
   let p35:=fun hu=>k125 p34 hu
   let p36:=nn (fun hu=>k592 p31 hu p35)
   let p37:=fun hu=>k185 hu p36
   let p38:=nn (fun hu=>k15 p1 hu p37)
   let p39:=fun hu=>k226 p31 hu
   let p40:=nn (fun hu=>k76 hu p35 p39)
   let p41:=fun hu=>k339 p40 hu
   let p42:=fun hu=>k19 hu a1
   let p43:=nn (fun hu=>k440 p0 p42 p8 hu)
   let p44:=fun hu=>k215 p43 hu
   let p45:=nn (fun hu=>k95 p41 hu p44)
   k190 p38 p45
  have k677:c 42 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k671 hu a3)
   let p1:=fun hu=>k186 hu p0
   let p2:=nn (fun hu=>k53 hu a1 a2)
   let p3:=fun hu=>k309 p2 hu
   let p4:=fun hu=>k588 hu a3
   let p5:=nn (fun hu=>k60 p3 hu p4)
   let p6:=fun hu=>k220 hu p5
   let p7:=fun hu=>k202 a3 hu
   let p8:=nn (fun hu=>k593 a2 hu a0 a1 p7)
   let p9:=fun hu=>k104 p8 hu
   let p10:=nn (fun hu=>k23 hu p6 p9)
   let p11:=fun hu=>k216 p10 hu
   let p12:=fun hu=>k566 hu a0 a2 p7
   let p13:=fun hu=>k439 hu p12 p9
   let p14:=nn (fun hu=>k25 p11 p13 hu)
   let p15:=fun hu=>k115 hu p10
   let p16:=nn (fun hu=>k651 hu a3)
   let p17:=fun hu=>k123 hu p16
   let p18:=nn (fun hu=>k4 p15 hu p17)
   let p19:=fun hu=>k125 p18 hu
   let p20:=nn (fun hu=>k592 p14 hu p19)
   let p21:=fun hu=>k185 hu p20
   let p22:=nn (fun hu=>k15 p1 hu p21)
   let p23:=fun hu=>k226 p14 hu
   let p24:=nn (fun hu=>k76 hu p19 p23)
   let p25:=fun hu=>k339 p24 hu
   let p26:=fun hu=>k19 hu a3
   let p27:=fun hu=>k208 a3 hu
   let p28:=nn (fun hu=>k440 p0 p26 p27 hu)
   let p29:=fun hu=>k215 p28 hu
   let p30:=nn (fun hu=>k95 p25 hu p29)
   k190 p22 p30
  have k678:c 34 ≠ 1 → c 34 ≠ 2 → c 32 ≠ 1 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k53 hu a0 a1)
   let p1:=fun hu=>k309 p0 hu
   let p2:=fun hu=>k588 hu a3
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k220 hu p3
   let p5:=fun hu=>k107 hu p0
   let p6:=nn (fun hu=>k671 hu a3)
   let p7:=nn (fun hu=>k677 hu a0 a1 a3)
   let p8:=fun hu=>k232 hu p7
   let p9:=fun hu=>k208 a3 hu
   let p10:=nn (fun hu=>k455 p6 hu p8 p9)
   let p11:=fun hu=>k202 a3 hu
   let p12:=fun hu=>k558 hu p10 a1 p11
   let p13:=nn (fun hu=>k2 p5 p12 hu)
   let p14:=fun hu=>k104 p13 hu
   let p15:=nn (fun hu=>k23 hu p4 p14)
   let p16:=fun hu=>k216 p15 hu
   let p17:=fun hu=>k439 hu p12 p14
   let p18:=nn (fun hu=>k25 p16 p17 hu)
   let p19:=fun hu=>k115 hu p15
   let p20:=nn (fun hu=>k651 hu a3)
   let p21:=fun hu=>k123 hu p20
   let p22:=nn (fun hu=>k4 p19 hu p21)
   let p23:=fun hu=>k125 p22 hu
   let p24:=nn (fun hu=>k592 p18 hu p23)
   let p25:=fun hu=>k287 hu p10
   let p26:=nn (fun hu=>k504 p24 hu p25)
   let p27:=fun hu=>k226 p18 hu
   let p28:=nn (fun hu=>k76 hu p23 p27)
   let p29:=fun hu=>k339 p28 hu
   let p30:=fun hu=>k19 hu a3
   let p31:=nn (fun hu=>k440 p6 p30 p9 hu)
   let p32:=fun hu=>k215 p31 hu
   let p33:=nn (fun hu=>k95 p29 hu p32)
   k190 p26 p33
  have k679:c 41 ≠ 0 → c 15 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k676 hu a1)
   let p1:=fun hu=>k588 hu a1
   let p2:=nn (fun hu=>k651 hu a1)
   let p3:=fun hu=>k66 hu p2
   let p4:=nn (fun hu=>k435 p0 a0 p1 hu p3)
   let p5:=fun hu=>k266 hu p4
   let p6:=fun hu=>k303 hu p4
   let p7:=fun hu=>k205 a1 hu
   let p8:=nn (fun hu=>k671 hu a1)
   let p9:=fun hu=>k19 hu a1
   let p10:=fun hu=>k208 a1 hu
   let p11:=nn (fun hu=>k440 p8 p9 p10 hu)
   let p12:=fun hu=>k143 hu p11
   let p13:=fun hu=>k530 hu p7 p12
   let p14:=fun hu=>k557 hu p6 p13 p12
   let p15:=fun hu=>k161 p0 hu
   let p16:=nn (fun hu=>k68 a0 hu p15)
   let p17:=fun hu=>k316 hu p16
   let p18:=fun hu=>k155 p0 hu
   let p19:=fun hu=>k467 hu p17 p18
   k34 p5 p14 p19
  have k680:c 32 ≠ 1 → c 15 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k679 hu a1)
   let p1:=fun hu=>k321 hu p0
   let p2:=fun hu=>k588 hu a1
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k310 hu p3
   let p5:=fun hu=>k297 hu p0
   let p6:=nn (fun hu=>k45 p5 a0 hu)
   let p7:=fun hu=>k296 p6 hu
   k678 p4 p7 a0 a1
  have k681:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k680 hu a0)
   let p1:=fun hu=>k289 hu p0
   let p2:=nn (fun hu=>k676 hu a0)
   let p3:=fun hu=>k158 p2 hu
   let p4:=nn (fun hu=>k43 hu p1 p3)
   let p5:=fun hu=>k291 p4 hu
   let p6:=fun hu=>k295 p0 hu
   let p7:=fun hu=>k46 hu p0
   let p8:=nn (fun hu=>k671 hu a0)
   let p9:=fun hu=>k354 hu p8
   let p10:=fun hu=>k208 a0 hu
   let p11:=nn (fun hu=>k86 p9 p10 hu)
   let p12:=fun hu=>k359 p11 hu
   let p13:=fun hu=>k237 hu p11
   let p14:=fun hu=>k548 hu p8 p10
   let p15:=fun hu=>k19 hu a0
   let p16:=nn (fun hu=>k440 p8 p15 p10 hu)
   let p17:=nn (fun hu=>k679 hu a0)
   let p18:=fun hu=>k321 hu p17
   let p19:=fun hu=>k594 hu p0 p7 p12 p5 p13 p14 p16 p18 a0
   k677 p5 p6 p19 a0
  have k682:c 6 ≠ 1 → c 26 ≠ 1 → c 6 ≠ 2 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k9 hu a0 a2)
   let p1:=fun hu=>k144 p0 hu
   let p2:=fun hu=>k386 hu a0 a3
   k35 p1 a1 p2
  have k683:c 47 = 2 → c 43 ≠ 1 → c 2 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 hu a3
   let p1:=fun hu=>k56 hu a3
   let p2:=fun hu=>k609 a0 p0 hu p1
   let p3:=nn (fun hu=>k4 hu p2 a2)
   let p4:=fun hu=>k338 hu a0
   let p5:=nn (fun hu=>k76 hu a1 p4)
   k124 p3 p5
  have k684:c 40 = 2 → c 49 ≠ 0 → c 15 ≠ 0 → c 42 ≠ 0 → c 5 ≠ 0 → c 41 = 0 → c 45 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k329 a0 hu
   let p1:=nn (fun hu=>k88 a1 hu p0)
   let p2:=fun hu=>k355 hu p1
   let p3:=fun hu=>k274 hu a7
   let p4:=fun hu=>k56 hu a7
   let p5:=fun hu=>k297 hu a5
   let p6:=fun hu=>k665 a3 a6 p3 p4 p5 a0 hu
   let p7:=nn (fun hu=>k18 a2 p6 hu)
   let p8:=fun hu=>k209 p7 hu
   let p9:=nn (fun hu=>k86 hu p2 p8)
   let p10:=fun hu=>k235 hu p9
   let p11:=fun hu=>k231 hu a0
   let p12:=nn (fun hu=>k27 p10 hu p11)
   let p13:=fun hu=>k311 a7 hu
   let p14:=nn (fun hu=>k431 a5 p13 a2 a4 p2 p11 hu p3 a6)
   let p15:=fun hu=>k335 hu p14
   let p16:=nn (fun hu=>k72 a3 hu p15)
   k233 p12 p16
  have k685:c 15 ≠ 0 → c 53 ≠ 2 → c 2 ≠ 2 → c 16 ≠ 1 → c 42 ≠ 0 → c 5 ≠ 0 → c 41 = 0 → c 45 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k681 hu
   let p1:=nn (fun hu=>k18 a0 p0 hu)
   let p2:=fun hu=>k200 p1 hu
   let p3:=nn (fun hu=>k21 hu a3 p2)
   let p4:=fun hu=>k213 p3 hu
   let p5:=nn (fun hu=>k95 p4 hu a1)
   let p6:=fun hu=>k340 hu p5
   let p7:=fun hu=>k210 p3 hu
   let p8:=fun hu=>k684 hu p7 a0 a4 a5 a6 a7 a8
   let p9:=nn (fun hu=>k660 hu p6 p4 p8 p7)
   k683 p9 p6 a2 a8
  have k686:c 6 = 1 → c 33 ≠ 0 → c 42 ≠ 0 → c 5 ≠ 0 → c 41 = 0 → c 45 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=nn (fun hu=>k49 a1 p0 hu)
   let p2:=fun hu=>k308 p1 hu
   let p3:=fun hu=>k120 hu p1
   let p4:=fun hu=>k142 a0 hu
   let p5:=nn (fun hu=>k685 hu p2 p3 p4 a2 a3 a4 a5 a6)
   let p6:=fun hu=>k148 a0 hu
   let p7:=fun hu=>k681 hu
   let p8:=fun hu=>k274 hu a6
   let p9:=fun hu=>k394 hu p7 p8
   let p10:=nn (fun hu=>k38 hu p6 p9)
   k204 p5 p10
  have k687:c 6 ≠ 2 → c 6 ≠ 1 → c 33 ≠ 0 → c 46 ≠ 0 → c 41 = 0 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k321 hu a4
   let p1:=fun hu=>k311 a5 hu
   let p2:=nn (fun hu=>k60 p0 hu p1)
   let p3:=fun hu=>k319 p2 hu
   let p4:=fun hu=>k681 hu
   let p5:=fun hu=>k274 hu a5
   let p6:=fun hu=>k394 hu p4 p5
   let p7:=nn (fun hu=>k682 a1 hu a0 p6)
   let p8:=fun hu=>k270 p7 hu
   let p9:=nn (fun hu=>k83 a3 p8 hu)
   let p10:=fun hu=>k326 hu p9
   let p11:=nn (fun hu=>k63 hu p3 p10)
   let p12:=fun hu=>k305 hu p9
   let p13:=nn (fun hu=>k49 a2 hu p12)
   let p14:=fun hu=>k119 hu p13
   let p15:=nn (fun hu=>k376 p11 p1 hu p14)
   let p16:=fun hu=>k56 hu a5
   let p17:=fun hu=>k257 hu a5
   let p18:=nn (fun hu=>k476 p15 p16 hu p17)
   let p19:=fun hu=>k225 p18 hu
   let p20:=fun hu=>k121 hu p11
   let p21:=nn (fun hu=>k4 p20 p14 hu)
   let p22:=fun hu=>k126 p21 hu
   let p23:=nn (fun hu=>k76 hu p19 p22)
   let p24:=fun hu=>k336 p23 hu
   let p25:=fun hu=>k227 p18 hu
   let p26:=nn (fun hu=>k647 p25 hu)
   let p27:=fun hu=>k353 hu p26
   let p28:=nn (fun hu=>k84 p24 hu p27)
   let p29:=fun hu=>k339 p23 hu
   let p30:=fun hu=>k307 p13 hu
   let p31:=nn (fun hu=>k95 p29 p30 hu)
   let p32:=fun hu=>k191 hu p31
   let p33:=nn (fun hu=>k404 p28 hu p32)
   let p34:=nn (fun hu=>k374 p33 hu)
   let p35:=fun hu=>k184 hu p28
   let p36:=nn (fun hu=>k15 hu p35 p32)
   let p37:=fun hu=>k186 p36 hu
   let p38:=nn (fun hu=>k9 hu a1 a0)
   let p39:=fun hu=>k141 p38 hu
   let p40:=fun hu=>k215 hu p31
   let p41:=nn (fun hu=>k21 p39 hu p40)
   let p42:=fun hu=>k211 p41 hu
   let p43:=nn (fun hu=>k88 p37 p42 hu)
   k329 p34 p43
  have k688:c 33 ≠ 0 → c 25 ≠ 2 → c 35 = 1 → c 42 ≠ 0 → c 5 ≠ 0 → c 41 = 0 → c 45 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k686 hu a0 a3 a4 a5 a6 a7
   let p1:=fun hu=>k264 hu a2
   let p2:=nn (fun hu=>k34 hu p1 a1)
   let p3:=fun hu=>k266 p2 hu
   let p4:=nn (fun hu=>k687 hu p0 a0 p3 a5 a7)
   let p5:=fun hu=>k152 p4 hu
   let p6:=nn (fun hu=>k49 a0 hu p5)
   let p7:=fun hu=>k119 hu p6
   let p8:=nn (fun hu=>k444 a2 a1 hu p7 p5)
   let p9:=fun hu=>k56 hu a7
   let p10:=fun hu=>k257 hu a7
   let p11:=nn (fun hu=>k448 p8 hu p9 p7 p10)
   let p12:=nn (fun hu=>k476 p11 p9 hu p10)
   let p13:=fun hu=>k225 p12 hu
   let p14:=fun hu=>k115 hu p11
   let p15:=nn (fun hu=>k4 p14 p7 hu)
   let p16:=fun hu=>k126 p15 hu
   let p17:=nn (fun hu=>k76 hu p13 p16)
   let p18:=fun hu=>k336 p17 hu
   let p19:=fun hu=>k227 p12 hu
   let p20:=nn (fun hu=>k647 p19 hu)
   let p21:=fun hu=>k353 hu p20
   let p22:=nn (fun hu=>k84 p18 hu p21)
   let p23:=fun hu=>k339 p17 hu
   let p24:=fun hu=>k307 p6 hu
   let p25:=nn (fun hu=>k95 p23 p24 hu)
   let p26:=fun hu=>k191 hu p25
   let p27:=nn (fun hu=>k404 p22 hu p26)
   let p28:=nn (fun hu=>k374 p27 hu)
   let p29:=fun hu=>k184 hu p22
   let p30:=nn (fun hu=>k15 hu p29 p26)
   let p31:=fun hu=>k186 p30 hu
   let p32:=nn (fun hu=>k684 p28 p31 hu a3 a4 a5 a6 a7)
   let p33:=fun hu=>k198 p32 hu
   let p34:=fun hu=>k143 p4 hu
   let p35:=nn (fun hu=>k21 p33 hu p34)
   let p36:=fun hu=>k329 p28 hu
   let p37:=nn (fun hu=>k88 p31 hu p36)
   k211 p35 p37
  have k689:c 11 ≠ 2 → c 16 ≠ 2 → c 2 = 2 → c 42 ≠ 0 → c 5 ≠ 0 → c 41 = 0 → c 45 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k321 hu a5
   let p1:=fun hu=>k311 a7 hu
   let p2:=nn (fun hu=>k60 p0 hu p1)
   let p3:=fun hu=>k220 hu p2
   let p4:=fun hu=>k117 a2 hu
   let p5:=nn (fun hu=>k23 hu p3 p4)
   let p6:=fun hu=>k56 hu a7
   let p7:=fun hu=>k257 hu a7
   let p8:=nn (fun hu=>k476 p5 p6 hu p7)
   let p9:=fun hu=>k227 p8 hu
   let p10:=nn (fun hu=>k647 p9 hu)
   let p11:=fun hu=>k353 hu p10
   let p12:=fun hu=>k225 p8 hu
   let p13:=fun hu=>k126 a2 hu
   let p14:=nn (fun hu=>k76 hu p12 p13)
   let p15:=fun hu=>k339 p14 hu
   let p16:=nn (fun hu=>k610 a0 p11 hu p15 p12)
   let p17:=nn (fun hu=>k374 p16 hu)
   let p18:=fun hu=>k181 hu p16
   let p19:=nn (fun hu=>k15 hu p18 a0)
   let p20:=fun hu=>k186 p19 hu
   let p21:=nn (fun hu=>k684 p17 p20 hu a3 a4 a5 a6 a7)
   let p22:=fun hu=>k198 p21 hu
   let p23:=fun hu=>k329 p17 hu
   let p24:=nn (fun hu=>k88 p20 hu p23)
   let p25:=fun hu=>k211 hu p24
   k21 p22 p25 a1
  have k690:c 16 = 0 → c 18 = 1 → c 53 ≠ 0 → c 42 ≠ 0 → c 5 ≠ 0 → c 41 = 0 → c 45 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k227 a1 hu
   let p1:=nn (fun hu=>k647 p0 hu)
   let p2:=fun hu=>k353 hu p1
   let p3:=fun hu=>k225 a1 hu
   let p4:=fun hu=>k210 a0 hu
   let p5:=fun hu=>k198 hu a0
   let p6:=fun hu=>k684 hu p4 p5 a3 a4 a5 a6 a7
   k660 p2 p3 a2 p6 p4
  have k691:c 16 = 2 → c 6 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k681 hu
   let p1:=fun hu=>k200 hu a0
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k204 p2 hu
   let p4:=fun hu=>k143 hu a0
   let p5:=nn (fun hu=>k9 a1 hu p4)
   let p6:=fun hu=>k148 p5 hu
   k38 p3 p6 a2
  have k692:c 2 = 2 → c 33 = 0 → c 42 ≠ 0 → c 5 ≠ 0 → c 41 = 0 → c 45 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k306 a1 hu
   let p1:=fun hu=>k321 hu a4
   let p2:=fun hu=>k311 a6 hu
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k220 hu p3
   let p5:=fun hu=>k117 a0 hu
   let p6:=nn (fun hu=>k23 hu p4 p5)
   let p7:=fun hu=>k56 hu a6
   let p8:=fun hu=>k257 hu a6
   let p9:=nn (fun hu=>k476 p6 p7 hu p8)
   let p10:=fun hu=>k690 hu p9 p0 a2 a3 a4 a5 a6
   let p11:=fun hu=>k150 hu a1
   let p12:=fun hu=>k123 a0 hu
   let p13:=fun hu=>k651 p12 hu
   let p14:=fun hu=>k274 hu a6
   let p15:=fun hu=>k394 hu p13 p14
   let p16:=fun hu=>k691 hu p11 p15
   let p17:=nn (fun hu=>k21 p10 hu p16)
   let p18:=fun hu=>k214 p17 hu
   let p19:=nn (fun hu=>k689 hu p16 a0 a2 a3 a4 a5 a6)
   let p20:=fun hu=>k191 p19 hu
   k95 p0 p18 p20
  have k693:c 16 = 1 → c 47 ≠ 2 → c 43 ≠ 1 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 a0 hu
   let p1:=nn (fun hu=>k95 a3 p0 hu)
   let p2:=fun hu=>k191 hu p1
   let p3:=nn (fun hu=>k610 p2 a1 hu a3 a2)
   let p4:=fun hu=>k181 hu p3
   let p5:=nn (fun hu=>k15 hu p4 p2)
   let p6:=fun hu=>k186 p5 hu
   let p7:=fun hu=>k211 a0 hu
   let p8:=nn (fun hu=>k374 p3 hu)
   let p9:=fun hu=>k329 p8 hu
   k88 p6 p7 p9
  have k694:c 33 = 0 → c 42 ≠ 0 → c 5 ≠ 0 → c 41 = 0 → c 45 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k257 hu a5
   let p1:=fun hu=>k118 hu a0
   let p2:=fun hu=>k692 hu a0 a1 a2 a3 a4 a5
   let p3:=nn (fun hu=>k4 p1 hu p2)
   let p4:=fun hu=>k56 hu a5
   let p5:=fun hu=>k609 hu p0 p3 p4
   let p6:=fun hu=>k125 p3 hu
   let p7:=fun hu=>k306 a0 hu
   let p8:=fun hu=>k693 hu p5 p6 p7
   let p9:=fun hu=>k150 hu a0
   let p10:=fun hu=>k681 hu
   let p11:=fun hu=>k274 hu a5
   let p12:=fun hu=>k394 hu p10 p11
   let p13:=fun hu=>k691 hu p9 p12
   let p14:=nn (fun hu=>k21 hu p8 p13)
   let p15:=fun hu=>k210 p14 hu
   let p16:=nn (fun hu=>k660 p5 p6 p7 hu p15)
   let p17:=fun hu=>k198 hu p14
   k684 p16 p15 p17 a1 a2 a3 a4 a5
  have k695:c 25 = 2 → c 6 ≠ 1 → c 33 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k252 hu a0
   let p1:=nn (fun hu=>k644 hu p0)
   let p2:=fun hu=>k253 p1 hu
   let p3:=nn (fun hu=>k682 a1 p2 hu a3)
   let p4:=fun hu=>k152 p3 hu
   let p5:=nn (fun hu=>k49 a2 hu p4)
   let p6:=fun hu=>k386 hu a1 a3
   let p7:=nn (fun hu=>k35 hu p2 p6)
   let p8:=fun hu=>k269 p7 hu
   let p9:=fun hu=>k268 a0 hu
   let p10:=nn (fun hu=>k83 p8 hu p9)
   k304 p5 p10
  have k696:c 7 = 2 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k155 a0 hu
   let p1:=fun hu=>k298 a1 hu
   let p2:=fun hu=>k392 hu p0 p1
   let p3:=fun hu=>k289 hu a1
   let p4:=fun hu=>k158 a0 hu
   let p5:=nn (fun hu=>k43 hu p3 p4)
   let p6:=fun hu=>k291 p5 hu
   let p7:=fun hu=>k130 hu a0
   let p8:=nn (fun hu=>k640 hu p7)
   let p9:=fun hu=>k127 p8 hu
   let p10:=fun hu=>k161 a0 hu
   let p11:=nn (fun hu=>k68 hu p1 p10)
   let p12:=fun hu=>k301 a1 hu
   let p13:=fun hu=>k257 hu a2
   let p14:=fun hu=>k606 hu p12 p13
   let p15:=fun hu=>k694 hu p6 p9 p11 p14 a2
   let p16:=fun hu=>k686 hu p15 p6 p9 p11 p14 a2
   let p17:=fun hu=>k681 hu
   let p18:=fun hu=>k274 hu a2
   let p19:=fun hu=>k394 hu p17 p18
   let p20:=fun hu=>k695 hu p16 p15 p19
   let p21:=fun hu=>k688 p15 p20 hu p6 p9 p11 p14 a2
   let p22:=nn (fun hu=>k57 p2 p21 hu)
   let p23:=fun hu=>k311 a2 hu
   let p24:=nn (fun hu=>k393 p22 p1 hu p23)
   let p25:=fun hu=>k324 p24 hu
   let p26:=nn (fun hu=>k687 hu p16 p15 p25 p11 a2)
   let p27:=fun hu=>k152 p26 hu
   let p28:=nn (fun hu=>k49 p15 hu p27)
   let p29:=fun hu=>k119 hu p28
   let p30:=nn (fun hu=>k376 p24 p23 hu p29)
   let p31:=fun hu=>k56 hu a2
   let p32:=nn (fun hu=>k476 p30 p31 hu p13)
   let p33:=fun hu=>k225 p32 hu
   let p34:=fun hu=>k121 hu p24
   let p35:=nn (fun hu=>k4 p34 p29 hu)
   let p36:=fun hu=>k126 p35 hu
   let p37:=nn (fun hu=>k76 hu p33 p36)
   let p38:=fun hu=>k339 p37 hu
   let p39:=fun hu=>k690 hu p32 p38 p6 p9 p11 p14 a2
   let p40:=fun hu=>k143 p26 hu
   let p41:=nn (fun hu=>k689 hu p40 p35 p6 p9 p11 p14 a2)
   let p42:=fun hu=>k185 p41 hu
   let p43:=fun hu=>k693 hu p42 p33 p38
   k21 p39 p43 p40
  have k697:c 5 ≠ 0 → c 42 ≠ 0 → c 41 = 0 → c 33 ≠ 0 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k315 hu a2
   let p1:=fun hu=>k301 a4 hu
   let p2:=fun hu=>k257 hu a5
   let p3:=fun hu=>k606 hu p1 p2
   let p4:=fun hu=>k686 hu a3 a1 a0 a2 p3 a5
   let p5:=fun hu=>k681 hu
   let p6:=fun hu=>k274 hu a5
   let p7:=fun hu=>k394 hu p5 p6
   let p8:=fun hu=>k695 hu p4 a3 p7
   let p9:=fun hu=>k688 a3 p8 hu a1 a0 a2 p3 a5
   let p10:=nn (fun hu=>k57 p0 p9 hu)
   let p11:=fun hu=>k69 a2 hu
   let p12:=fun hu=>k311 a5 hu
   let p13:=nn (fun hu=>k393 p10 p11 hu p12)
   let p14:=fun hu=>k324 p13 hu
   let p15:=nn (fun hu=>k687 hu p4 a3 p14 a2 a5)
   let p16:=fun hu=>k152 p15 hu
   let p17:=nn (fun hu=>k49 a3 hu p16)
   let p18:=fun hu=>k119 hu p17
   let p19:=nn (fun hu=>k376 p13 p12 hu p18)
   let p20:=fun hu=>k56 hu a5
   let p21:=nn (fun hu=>k476 p19 p20 hu p2)
   let p22:=fun hu=>k225 p21 hu
   let p23:=fun hu=>k121 hu p13
   let p24:=nn (fun hu=>k4 p23 p18 hu)
   let p25:=fun hu=>k126 p24 hu
   let p26:=nn (fun hu=>k76 hu p22 p25)
   let p27:=fun hu=>k339 p26 hu
   let p28:=fun hu=>k690 hu p21 p27 a1 a0 a2 p3 a5
   let p29:=fun hu=>k143 p15 hu
   let p30:=nn (fun hu=>k689 hu p29 p24 a1 a0 a2 p3 a5)
   let p31:=fun hu=>k185 p30 hu
   let p32:=fun hu=>k693 hu p31 p22 p27
   k21 p28 p32 p29
  have k698:c 33 = 1 → c 39 = 0 → c 29 ≠ 1 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 a3 hu
   let p1:=fun hu=>k119 hu a0
   let p2:=nn (fun hu=>k376 a1 p0 hu p1)
   let p3:=fun hu=>k56 hu a3
   let p4:=fun hu=>k257 hu a3
   let p5:=nn (fun hu=>k476 p2 p3 hu p4)
   let p6:=fun hu=>k227 p5 hu
   let p7:=nn (fun hu=>k647 p6 hu)
   let p8:=fun hu=>k353 hu p7
   let p9:=fun hu=>k225 p5 hu
   let p10:=fun hu=>k121 hu a1
   let p11:=nn (fun hu=>k4 p10 p1 hu)
   let p12:=fun hu=>k126 p11 hu
   let p13:=nn (fun hu=>k76 hu p9 p12)
   let p14:=fun hu=>k339 p13 hu
   let p15:=nn (fun hu=>k610 hu p8 a2 p14 p9)
   let p16:=fun hu=>k307 a0 hu
   let p17:=nn (fun hu=>k95 p14 p16 hu)
   k191 p15 p17
  have k699:c 39 = 0 → c 40 ≠ 2 → c 41 = 0 → c 33 ≠ 0 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k257 hu a4
   let p1:=fun hu=>k121 hu a0
   let p2:=fun hu=>k374 hu a1
   let p3:=fun hu=>k698 hu a0 p2 a4
   let p4:=nn (fun hu=>k49 a3 p3 hu)
   let p5:=fun hu=>k120 hu p4
   let p6:=nn (fun hu=>k4 p1 hu p5)
   let p7:=fun hu=>k56 hu a4
   let p8:=fun hu=>k609 hu p0 p6 p7
   let p9:=fun hu=>k125 p6 hu
   let p10:=fun hu=>k152 hu p4
   let p11:=fun hu=>k324 a0 hu
   let p12:=nn (fun hu=>k687 p10 hu a3 p11 a2 a4)
   let p13:=fun hu=>k142 p12 hu
   let p14:=fun hu=>k10 hu p12
   let p15:=fun hu=>k65 a0 hu
   let p16:=fun hu=>k651 p15 hu
   let p17:=fun hu=>k274 hu a4
   let p18:=fun hu=>k394 hu p16 p17
   let p19:=fun hu=>k691 hu p14 p18
   let p20:=nn (fun hu=>k21 hu p13 p19)
   let p21:=fun hu=>k213 p20 hu
   let p22:=fun hu=>k210 p20 hu
   k660 p8 p9 p21 a1 p22
  have k700:c 6 ≠ 1 → c 6 ≠ 2 → c 25 ≠ 1 → c 41 = 0 → c 33 ≠ 0 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k687 a1 a0 a4 hu a3 a5)
   let p1:=fun hu=>k266 hu p0
   let p2:=fun hu=>k681 hu
   let p3:=fun hu=>k274 hu a5
   let p4:=fun hu=>k394 hu p2 p3
   let p5:=fun hu=>k695 hu a0 a4 p4
   k34 p1 a2 p5
  have k701:c 33 = 2 → c 25 ≠ 1 → c 40 ≠ 2 → c 41 = 0 → c 33 ≠ 0 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k152 hu a0
   let p1:=nn (fun hu=>k700 hu p0 a1 a3 a4 a5)
   let p2:=fun hu=>k142 p1 hu
   let p3:=fun hu=>k10 hu p1
   let p4:=fun hu=>k681 hu
   let p5:=fun hu=>k274 hu a5
   let p6:=fun hu=>k394 hu p4 p5
   let p7:=fun hu=>k691 hu p3 p6
   let p8:=nn (fun hu=>k21 hu p2 p7)
   let p9:=fun hu=>k213 p8 hu
   let p10:=fun hu=>k308 a0 hu
   let p11:=nn (fun hu=>k95 p9 hu p10)
   let p12:=fun hu=>k340 hu p11
   let p13:=fun hu=>k210 p8 hu
   let p14:=nn (fun hu=>k660 hu p12 p9 a2 p13)
   let p15:=fun hu=>k120 hu a0
   k683 p14 p12 p15 a5
  have k702:c 40 ≠ 2 → c 41 = 0 → c 33 ≠ 0 → c 41 ≠ 1 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k315 hu a1
   let p1:=fun hu=>k699 hu a0 a1 a2 a4
   let p2:=fun hu=>k311 a4 hu
   let p3:=fun hu=>k393 hu a3 p1 p2
   let p4:=nn (fun hu=>k57 p0 hu p3)
   let p5:=fun hu=>k400 hu a3 p1 p2
   let p6:=fun hu=>k701 hu p5 a0 a1 a2 a4
   let p7:=nn (fun hu=>k49 a2 hu p6)
   let p8:=fun hu=>k119 hu p7
   let p9:=fun hu=>k681 hu
   let p10:=fun hu=>k274 hu a4
   let p11:=fun hu=>k394 hu p9 p10
   let p12:=fun hu=>k401 hu p1 p8 p11 p6
   k444 p4 p12 p1 p8 p6
  have k703:c 41 = 0 → c 33 ≠ 0 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k696 hu a2 a3
   let p1:=fun hu=>k69 a0 hu
   let p2:=nn (fun hu=>k702 hu a0 a1 p1 a3)
   let p3:=fun hu=>k432 hu p0 p2
   let p4:=nn (fun hu=>k697 hu p3 a0 a1 a2 a3)
   let p5:=fun hu=>k197 hu p2
   let p6:=nn (fun hu=>k642 hu p5)
   k133 p4 p6
  have k704:c 33 ≠ 2 → c 40 = 2 → c 33 ≠ 0 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k49 a2 hu a0)
   let p1:=fun hu=>k151 hu p0
   let p2:=fun hu=>k681 hu
   let p3:=fun hu=>k274 hu a4
   let p4:=fun hu=>k394 hu p2 p3
   let p5:=fun hu=>k695 hu p1 a2 p4
   let p6:=fun hu=>k703 hu a2 a3 a4
   let p7:=fun hu=>k696 hu a3 a4
   let p8:=nn (fun hu=>k418 hu p5 p6 p7)
   let p9:=fun hu=>k119 hu p0
   let p10:=nn (fun hu=>k444 p8 p5 hu p9 a0)
   let p11:=fun hu=>k56 hu a4
   let p12:=fun hu=>k257 hu a4
   let p13:=nn (fun hu=>k448 p10 hu p11 p9 p12)
   let p14:=nn (fun hu=>k476 p13 p11 hu p12)
   let p15:=fun hu=>k227 p14 hu
   let p16:=nn (fun hu=>k647 p15 hu)
   let p17:=fun hu=>k225 p14 hu
   let p18:=fun hu=>k115 hu p13
   let p19:=nn (fun hu=>k4 p18 p9 hu)
   let p20:=fun hu=>k126 p19 hu
   let p21:=nn (fun hu=>k76 hu p17 p20)
   let p22:=fun hu=>k339 p21 hu
   let p23:=fun hu=>k307 p0 hu
   let p24:=nn (fun hu=>k95 p22 p23 hu)
   let p25:=fun hu=>k470 p16 p24 hu
   let p26:=nn (fun hu=>k648 hu p25)
   let p27:=fun hu=>k350 hu p26
   let p28:=fun hu=>k301 a3 hu
   let p29:=fun hu=>k606 hu p28 p12
   let p30:=nn (fun hu=>k82 hu p27 p29)
   let p31:=fun hu=>k219 p13 hu
   let p32:=fun hu=>k311 a4 hu
   let p33:=nn (fun hu=>k60 p31 hu p32)
   let p34:=fun hu=>k426 hu p3 p16 p24 p12
   let p35:=fun hu=>k433 p33 p6 hu a1 p34 p29
   let p36:=nn (fun hu=>k36 p35 hu p3)
   let p37:=fun hu=>k278 p36 hu
   let p38:=nn (fun hu=>k91 hu p37 p34)
   k345 p30 p38
  have k705:c 39 = 0 → c 46 ≠ 2 → c 6 ≠ 2 → c 42 ≠ 0 → c 40 = 2 → c 45 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k324 a0 hu
   let p1:=nn (fun hu=>k83 p0 hu a1)
   let p2:=fun hu=>k270 hu p1
   let p3:=fun hu=>k64 a0 hu
   let p4:=fun hu=>k608 a4 a6 p0 p3 hu
   let p5:=fun hu=>k274 hu a6
   let p6:=fun hu=>k394 hu p4 p5
   let p7:=nn (fun hu=>k682 hu p2 a2 p6)
   let p8:=fun hu=>k142 p7 hu
   let p9:=fun hu=>k10 hu p7
   let p10:=fun hu=>k691 hu p9 p6
   let p11:=nn (fun hu=>k21 hu p8 p10)
   let p12:=fun hu=>k210 p11 hu
   let p13:=fun hu=>k329 a4 hu
   let p14:=nn (fun hu=>k88 p12 hu p13)
   let p15:=fun hu=>k355 hu p14
   let p16:=fun hu=>k198 hu p11
   let p17:=nn (fun hu=>k18 p16 p4 hu)
   let p18:=fun hu=>k209 p17 hu
   let p19:=nn (fun hu=>k86 hu p15 p18)
   let p20:=fun hu=>k235 hu p19
   let p21:=fun hu=>k231 hu a4
   let p22:=nn (fun hu=>k27 p20 hu p21)
   let p23:=fun hu=>k311 a6 hu
   let p24:=nn (fun hu=>k437 p23 p16 p15 a4 p0 p3 hu p5 a5)
   let p25:=fun hu=>k335 hu p24
   let p26:=nn (fun hu=>k72 a3 hu p25)
   k233 p22 p26
  have k706:c 6 = 1 → c 40 = 2 → c 41 ≠ 0 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k696 hu a3 a4
   let p1:=fun hu=>k142 a0 hu
   let p2:=fun hu=>k10 hu a0
   let p3:=fun hu=>k679 a2 hu
   let p4:=fun hu=>k274 hu a4
   let p5:=fun hu=>k394 hu p3 p4
   let p6:=fun hu=>k691 hu p2 p5
   let p7:=nn (fun hu=>k21 hu p1 p6)
   let p8:=fun hu=>k210 p7 hu
   let p9:=fun hu=>k329 a1 hu
   let p10:=nn (fun hu=>k88 p8 hu p9)
   let p11:=fun hu=>k355 hu p10
   let p12:=fun hu=>k198 hu p7
   let p13:=nn (fun hu=>k18 p12 p3 hu)
   let p14:=fun hu=>k209 p13 hu
   let p15:=nn (fun hu=>k86 hu p11 p14)
   let p16:=fun hu=>k235 hu p15
   let p17:=fun hu=>k231 hu a1
   let p18:=nn (fun hu=>k27 p16 hu p17)
   let p19:=fun hu=>k233 p18 hu
   let p20:=nn (fun hu=>k460 a1 a2 p0 p19 hu)
   let p21:=fun hu=>k81 p20 hu
   let p22:=fun hu=>k56 hu a4
   let p23:=fun hu=>k46 hu a3
   let p24:=fun hu=>k432 hu p0 a1
   let p25:=nn (fun hu=>k72 p24 p19 hu)
   let p26:=fun hu=>k335 p25 hu
   let p27:=fun hu=>k301 a3 hu
   let p28:=fun hu=>k257 hu a4
   let p29:=fun hu=>k606 hu p27 p28
   let p30:=fun hu=>k429 hu p21 p22 p23 p26 p29
   let p31:=fun hu=>k430 hu p12 p11 p26
   k36 p30 p31 p4
  have k707:c 40 = 2 → c 33 ≠ 0 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k298 a2 hu
   let p1:=nn (fun hu=>k704 hu a0 a1 a2 a3)
   let p2:=fun hu=>k305 p1 hu
   let p3:=fun hu=>k152 hu p1
   let p4:=fun hu=>k696 hu a2 a3
   let p5:=fun hu=>k432 hu p4 a0
   let p6:=fun hu=>k301 a2 hu
   let p7:=fun hu=>k257 hu a3
   let p8:=fun hu=>k606 hu p6 p7
   let p9:=fun hu=>k705 hu p2 p3 p5 a0 p8 a3
   let p10:=fun hu=>k311 a3 hu
   let p11:=fun hu=>k400 hu p0 p9 p10
   let p12:=fun hu=>k703 hu a1 a2 a3
   let p13:=fun hu=>k706 hu a0 p12 a2 a3
   let p14:=fun hu=>k681 hu
   let p15:=fun hu=>k274 hu a3
   let p16:=fun hu=>k394 hu p14 p15
   let p17:=fun hu=>k695 hu p13 a1 p16
   let p18:=nn (fun hu=>k34 hu p11 p17)
   let p19:=nn (fun hu=>k682 p13 hu p3 p16)
   let p20:=fun hu=>k270 p19 hu
   let p21:=nn (fun hu=>k83 hu p20 p2)
   k266 p18 p21
  have k708:c 33 = 2 → c 46 ≠ 0 → c 6 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k152 hu a0
   let p1:=nn (fun hu=>k682 a2 hu p0 a3)
   let p2:=fun hu=>k305 a0 hu
   let p3:=nn (fun hu=>k83 a1 hu p2)
   k270 p1 p3
  have k709:c 6 ≠ 1 → c 29 ≠ 1 → c 41 ≠ 0 → c 33 ≠ 0 → c 7 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k676 a4 hu
   let p1:=fun hu=>k274 hu a5
   let p2:=fun hu=>k394 hu p0 p1
   let p3:=fun hu=>k695 hu a0 a3 p2
   let p4:=nn (fun hu=>k418 hu p3 a2 a4)
   let p5:=fun hu=>k264 hu p4
   let p6:=nn (fun hu=>k34 hu p5 p3)
   let p7:=fun hu=>k266 p6 hu
   let p8:=fun hu=>k708 hu p7 a0 p2
   let p9:=nn (fun hu=>k49 a3 hu p8)
   let p10:=fun hu=>k119 hu p9
   let p11:=nn (fun hu=>k444 p4 p3 hu p10 p8)
   k698 p9 p11 a1 a5
  have k710:c 33 ≠ 0 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k707 hu a0 a1 a2
   let p1:=fun hu=>k374 hu p0
   let p2:=fun hu=>k703 hu a0 a1 a2
   let p3:=fun hu=>k696 hu a1 a2
   let p4:=nn (fun hu=>k709 hu p1 p2 a0 p3 a2)
   let p5:=fun hu=>k142 p4 hu
   let p6:=fun hu=>k10 hu p4
   let p7:=fun hu=>k681 hu
   let p8:=fun hu=>k274 hu a2
   let p9:=fun hu=>k394 hu p7 p8
   let p10:=fun hu=>k691 hu p6 p9
   let p11:=nn (fun hu=>k21 hu p5 p10)
   let p12:=fun hu=>k213 p11 hu
   let p13:=fun hu=>k151 p4 hu
   let p14:=nn (fun hu=>k49 a0 p13 hu)
   let p15:=fun hu=>k308 p14 hu
   let p16:=nn (fun hu=>k95 p12 hu p15)
   let p17:=fun hu=>k340 hu p16
   let p18:=fun hu=>k210 p11 hu
   let p19:=nn (fun hu=>k660 hu p17 p12 p0 p18)
   let p20:=fun hu=>k120 hu p14
   k683 p19 p17 p20 a2
  have k711:c 47 = 2 → c 29 ≠ 1 → c 15 ≠ 0 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k56 hu a4
   let p1:=fun hu=>k696 hu a3 a4
   let p2:=fun hu=>k353 a0 hu
   let p3:=nn (fun hu=>k647 hu p2)
   let p4:=fun hu=>k227 hu p3
   let p5:=fun hu=>k338 hu a0
   let p6:=nn (fun hu=>k710 hu a3 a4)
   let p7:=fun hu=>k51 p6 hu
   let p8:=fun hu=>k681 hu
   let p9:=nn (fun hu=>k18 a2 p8 hu)
   let p10:=fun hu=>k200 p9 hu
   let p11:=fun hu=>k257 hu a4
   k492 p0 p1 a2 p4 p5 p7 p10 p11
  have k712:c 43 = 1 → c 15 ≠ 0 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k710 hu a2 a3)
   let p1:=fun hu=>k311 a3 hu
   let p2:=fun hu=>k56 hu a3
   let p3:=fun hu=>k225 hu a0
   let p4:=fun hu=>k257 hu a3
   let p5:=fun hu=>k476 hu p2 p3 p4
   let p6:=fun hu=>k125 hu a0
   let p7:=fun hu=>k376 hu p1 p5 p6
   let p8:=fun hu=>k289 hu a2
   let p9:=fun hu=>k48 a2 hu
   let p10:=fun hu=>k239 hu a2
   let p11:=fun hu=>k381 p8 p9 hu p5 p6 p10 p4
   k395 p0 p7 p11 p6
  have k713:c 40 ≠ 2 → c 16 = 0 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k374 hu a0
   let p1:=fun hu=>k198 hu a1
   let p2:=fun hu=>k711 hu p0 p1 a2 a3
   let p3:=fun hu=>k712 hu p1 a2 a3
   let p4:=fun hu=>k213 a1 hu
   let p5:=fun hu=>k210 a1 hu
   k660 p2 p3 p4 a0 p5
  have k714:c 6 = 1 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=fun hu=>k10 hu a0
   let p2:=fun hu=>k681 hu
   let p3:=fun hu=>k274 hu a2
   let p4:=fun hu=>k394 hu p2 p3
   let p5:=fun hu=>k691 hu p1 p4
   let p6:=nn (fun hu=>k21 hu p0 p5)
   let p7:=nn (fun hu=>k713 hu p6 a1 a2)
   let p8:=fun hu=>k210 p6 hu
   let p9:=fun hu=>k198 hu p6
   let p10:=fun hu=>k696 hu a1 a2
   let p11:=fun hu=>k432 hu p10 p7
   let p12:=fun hu=>k197 hu p7
   let p13:=nn (fun hu=>k642 hu p12)
   let p14:=fun hu=>k133 hu p13
   let p15:=nn (fun hu=>k706 a0 p7 hu a1 a2)
   let p16:=fun hu=>k301 a1 hu
   let p17:=fun hu=>k257 hu a2
   let p18:=fun hu=>k606 hu p16 p17
   k684 p7 p8 p9 p11 p14 p15 p18 a2
  have k715:c 16 = 0 → c 40 = 2 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=fun hu=>k198 hu a0
   let p2:=fun hu=>k696 hu a2 a3
   let p3:=fun hu=>k432 hu p2 a1
   let p4:=fun hu=>k197 hu a1
   let p5:=nn (fun hu=>k642 hu p4)
   let p6:=fun hu=>k133 hu p5
   let p7:=fun hu=>k301 a2 hu
   let p8:=fun hu=>k257 hu a3
   let p9:=fun hu=>k606 hu p7 p8
   let p10:=fun hu=>k684 a1 p0 p1 p3 p6 hu p9 a3
   let p11:=fun hu=>k329 a1 hu
   let p12:=nn (fun hu=>k88 p0 hu p11)
   let p13:=fun hu=>k355 hu p12
   let p14:=fun hu=>k671 p0 hu
   let p15:=nn (fun hu=>k18 p1 p14 hu)
   let p16:=fun hu=>k209 p15 hu
   let p17:=nn (fun hu=>k86 hu p13 p16)
   let p18:=fun hu=>k235 hu p17
   let p19:=fun hu=>k231 hu a1
   let p20:=nn (fun hu=>k27 p18 hu p19)
   let p21:=fun hu=>k233 p20 hu
   let p22:=nn (fun hu=>k460 a1 p10 p2 p21 hu)
   let p23:=fun hu=>k81 p22 hu
   let p24:=fun hu=>k56 hu a3
   let p25:=fun hu=>k46 hu a2
   let p26:=nn (fun hu=>k72 p3 p21 hu)
   let p27:=fun hu=>k335 p26 hu
   let p28:=fun hu=>k429 hu p23 p24 p25 p27 p9
   let p29:=fun hu=>k430 hu p1 p13 p27
   let p30:=fun hu=>k274 hu a3
   k36 p28 p29 p30
  have k716:c 40 = 2 → c 32 = 1 → c 34 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k715 hu a0 a1 a2
   let p1:=nn (fun hu=>k710 hu a1 a2)
   let p2:=fun hu=>k150 hu p1
   let p3:=fun hu=>k681 hu
   let p4:=fun hu=>k274 hu a2
   let p5:=fun hu=>k394 hu p3 p4
   let p6:=fun hu=>k691 hu p2 p5
   let p7:=nn (fun hu=>k21 p0 hu p6)
   let p8:=fun hu=>k211 p7 hu
   let p9:=fun hu=>k329 a0 hu
   let p10:=nn (fun hu=>k88 hu p8 p9)
   let p11:=fun hu=>k56 hu a2
   let p12:=fun hu=>k186 hu p10
   let p13:=fun hu=>k306 p1 hu
   let p14:=fun hu=>k214 p7 hu
   let p15:=nn (fun hu=>k95 p13 p14 hu)
   let p16:=fun hu=>k191 hu p15
   let p17:=nn (fun hu=>k15 p12 hu p16)
   let p18:=fun hu=>k181 p17 hu
   let p19:=fun hu=>k654 hu p18 p16 p13
   let p20:=fun hu=>k257 hu a2
   let p21:=fun hu=>k476 hu p11 p19 p20
   let p22:=fun hu=>k696 hu a1 a2
   let p23:=fun hu=>k432 hu p22 a0
   let p24:=fun hu=>k197 hu a0
   let p25:=nn (fun hu=>k642 hu p24)
   let p26:=fun hu=>k133 hu p25
   let p27:=fun hu=>k301 a1 hu
   let p28:=fun hu=>k606 hu p27 p20
   let p29:=fun hu=>k694 p1 p23 p26 hu p28 a2
   let p30:=fun hu=>k501 p15 hu
   let p31:=nn (fun hu=>k648 hu p30)
   let p32:=fun hu=>k261 hu p31
   let p33:=nn (fun hu=>k33 hu p32 p20)
   let p34:=fun hu=>k258 p33 hu
   let p35:=fun hu=>k436 hu p22 p29 p34 p26
   let p36:=fun hu=>k341 hu p15
   let p37:=fun hu=>k51 p1 hu
   let p38:=fun hu=>k499 p21 p35 p4 hu p19 p36 p37 p20
   let p39:=fun hu=>k350 hu p31
   let p40:=nn (fun hu=>k82 hu p39 p28)
   let p41:=fun hu=>k345 p40 hu
   k510 p10 p38 p29 p22 p41 p34
  have k717:c 18 ≠ 1 → c 43 ≠ 2 → c 7 ≠ 2 → c 17 ≠ 0 → c 37 ≠ 2 → c 26 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k479 a2 hu a3 a4 a5 a0 a1 a6)
   let p1:=fun hu=>k478 hu a3 a0 a1
   k376 p0 a4 a3 p1
  have k718:c 32 = 1 → c 34 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k716 hu a0 a1
   let p1:=fun hu=>k374 hu p0
   let p2:=nn (fun hu=>k710 hu a0 a1)
   let p3:=fun hu=>k306 p2 hu
   let p4:=fun hu=>k713 p0 hu a0 a1
   let p5:=fun hu=>k150 hu p2
   let p6:=fun hu=>k681 hu
   let p7:=fun hu=>k274 hu a1
   let p8:=fun hu=>k394 hu p6 p7
   let p9:=fun hu=>k691 hu p5 p8
   let p10:=nn (fun hu=>k21 p4 hu p9)
   let p11:=fun hu=>k214 p10 hu
   let p12:=nn (fun hu=>k95 p3 p11 hu)
   let p13:=fun hu=>k191 hu p12
   let p14:=fun hu=>k654 hu p1 p13 p3
   let p15:=fun hu=>k341 hu p12
   let p16:=fun hu=>k696 hu a0 a1
   let p17:=fun hu=>k311 a1 hu
   let p18:=fun hu=>k714 hu a0 a1
   let p19:=nn (fun hu=>k9 p5 p18 hu)
   let p20:=fun hu=>k146 p19 hu
   let p21:=fun hu=>k51 p2 hu
   let p22:=nn (fun hu=>k717 p14 p15 p16 hu p17 p20 p21)
   let p23:=fun hu=>k56 hu a1
   let p24:=fun hu=>k257 hu a1
   k476 p22 p23 p14 p24
  have k719:c 2 ≠ 1 → c 17 ≠ 0 → c 33 ≠ 2 → c 7 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k311 a4 hu
   let p1:=fun hu=>k376 hu p0 a1 a0
   let p2:=fun hu=>k676 a3 hu
   let p3:=fun hu=>k274 hu a4
   let p4:=fun hu=>k394 hu p2 p3
   let p5:=fun hu=>k401 hu p1 a0 p4 a2
   let p6:=fun hu=>k718 hu a4
   let p7:=fun hu=>k296 hu a4
   let p8:=nn (fun hu=>k45 hu p6 p7)
   let p9:=fun hu=>k297 p8 hu
   let p10:=nn (fun hu=>k418 hu p5 p9 a3)
   k444 p10 p5 p1 a0 a2
  have k720:c 2 = 1 → c 33 ≠ 2 → c 7 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 hu a3
   let p1:=fun hu=>k56 hu a3
   let p2:=fun hu=>k609 hu p0 a0 p1
   let p3:=fun hu=>k125 a0 hu
   let p4:=fun hu=>k119 a0 hu
   let p5:=nn (fun hu=>k49 hu p4 a1)
   let p6:=fun hu=>k306 p5 hu
   let p7:=fun hu=>k693 hu p2 p3 p6
   let p8:=fun hu=>k150 hu p5
   let p9:=fun hu=>k676 a2 hu
   let p10:=fun hu=>k274 hu a3
   let p11:=fun hu=>k394 hu p9 p10
   let p12:=fun hu=>k691 hu p8 p11
   let p13:=nn (fun hu=>k21 hu p7 p12)
   let p14:=fun hu=>k210 p13 hu
   let p15:=nn (fun hu=>k660 p2 p3 p6 hu p14)
   let p16:=fun hu=>k718 hu a3
   let p17:=fun hu=>k296 hu a3
   let p18:=nn (fun hu=>k45 hu p16 p17)
   let p19:=fun hu=>k297 p18 hu
   let p20:=fun hu=>k300 p18 hu
   let p21:=nn (fun hu=>k460 p15 p19 a2 hu p20)
   let p22:=fun hu=>k233 hu p21
   let p23:=fun hu=>k231 hu p15
   let p24:=nn (fun hu=>k27 hu p22 p23)
   let p25:=fun hu=>k329 p15 hu
   let p26:=nn (fun hu=>k88 p14 hu p25)
   let p27:=fun hu=>k355 hu p26
   let p28:=fun hu=>k198 hu p13
   let p29:=nn (fun hu=>k18 p28 p9 hu)
   let p30:=fun hu=>k209 p29 hu
   let p31:=nn (fun hu=>k86 hu p27 p30)
   k235 p24 p31
  have k721:c 49 = 0 → c 11 ≠ 1 → c 16 ≠ 1 → c 53 ≠ 0 → c 33 ≠ 2 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k210 hu a0
   let p1:=nn (fun hu=>k21 p0 a2 hu)
   let p2:=nn (fun hu=>k691 p1 hu a5)
   let p3:=fun hu=>k150 p2 hu
   let p4:=fun hu=>k186 hu a0
   let p5:=nn (fun hu=>k15 p4 a1 hu)
   let p6:=fun hu=>k191 p5 hu
   let p7:=nn (fun hu=>k95 a3 hu p6)
   let p8:=fun hu=>k307 hu p7
   k49 p3 p8 a4
  have k722:c 33 ≠ 2 → c 7 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k720 hu a0 a1 a2
   let p1:=nn (fun hu=>k719 p0 hu a0 a1 a2)
   let p2:=fun hu=>k56 hu a2
   let p3:=fun hu=>k257 hu a2
   let p4:=nn (fun hu=>k476 p1 p2 hu p3)
   let p5:=fun hu=>k227 p4 hu
   let p6:=nn (fun hu=>k647 p5 hu)
   let p7:=fun hu=>k353 hu p6
   let p8:=fun hu=>k225 p4 hu
   let p9:=fun hu=>k115 hu p1
   let p10:=nn (fun hu=>k4 p9 p0 hu)
   let p11:=fun hu=>k126 p10 hu
   let p12:=nn (fun hu=>k76 hu p8 p11)
   let p13:=fun hu=>k339 p12 hu
   let p14:=fun hu=>k336 p12 hu
   let p15:=nn (fun hu=>k84 p14 hu p7)
   let p16:=fun hu=>k184 hu p15
   let p17:=fun hu=>k693 hu p7 p8 p13
   let p18:=fun hu=>k676 a1 hu
   let p19:=fun hu=>k274 hu a2
   let p20:=fun hu=>k394 hu p18 p19
   let p21:=fun hu=>k721 hu p16 p17 p13 a0 p20
   let p22:=nn (fun hu=>k660 p7 p8 p13 hu p21)
   let p23:=fun hu=>k718 hu a2
   let p24:=fun hu=>k296 hu a2
   let p25:=nn (fun hu=>k45 hu p23 p24)
   let p26:=fun hu=>k297 p25 hu
   let p27:=fun hu=>k300 p25 hu
   let p28:=nn (fun hu=>k460 p22 p26 a1 hu p27)
   let p29:=fun hu=>k233 hu p28
   let p30:=fun hu=>k231 hu p22
   let p31:=nn (fun hu=>k27 hu p29 p30)
   let p32:=fun hu=>k329 p22 hu
   let p33:=nn (fun hu=>k88 p21 hu p32)
   let p34:=fun hu=>k355 hu p33
   let p35:=fun hu=>k238 hu p25
   let p36:=fun hu=>k219 p1 hu
   let p37:=fun hu=>k311 a2 hu
   let p38:=nn (fun hu=>k60 p36 hu p37)
   let p39:=fun hu=>k319 p38 hu
   let p40:=fun hu=>k123 p10 hu
   let p41:=nn (fun hu=>k63 hu p39 p40)
   let p42:=fun hu=>k312 hu p41
   let p43:=fun hu=>k322 p38 hu
   let p44:=nn (fun hu=>k68 p26 p43 hu)
   let p45:=fun hu=>k317 hu p44
   let p46:=nn (fun hu=>k57 p42 hu p45)
   let p47:=fun hu=>k242 hu p46
   let p48:=nn (fun hu=>k29 p35 p47 hu)
   let p49:=fun hu=>k246 p48 hu
   let p50:=nn (fun hu=>k86 hu p34 p49)
   k235 p31 p50
  have k723:c 49 ≠ 0 → c 53 ≠ 0 → c 7 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k718 hu a3
   let p1:=fun hu=>k296 hu a3
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k238 hu p2
   let p4:=nn (fun hu=>k722 hu a2 a3)
   let p5:=fun hu=>k308 p4 hu
   let p6:=nn (fun hu=>k95 a1 hu p5)
   let p7:=fun hu=>k340 hu p6
   let p8:=fun hu=>k120 hu p4
   let p9:=fun hu=>k683 hu p7 p8 a3
   let p10:=nn (fun hu=>k660 p9 p7 a1 hu a0)
   let p11:=fun hu=>k297 p2 hu
   let p12:=fun hu=>k300 p2 hu
   let p13:=nn (fun hu=>k460 p10 p11 a2 hu p12)
   let p14:=fun hu=>k233 hu p13
   let p15:=fun hu=>k231 hu p10
   let p16:=nn (fun hu=>k27 hu p14 p15)
   let p17:=fun hu=>k235 p16 hu
   let p18:=fun hu=>k329 p10 hu
   let p19:=nn (fun hu=>k88 a0 hu p18)
   let p20:=fun hu=>k355 hu p19
   let p21:=nn (fun hu=>k86 p17 p20 hu)
   let p22:=fun hu=>k246 hu p21
   let p23:=nn (fun hu=>k29 p3 hu p22)
   let p24:=fun hu=>k242 p23 hu
   let p25:=fun hu=>k257 hu a3
   let p26:=fun hu=>k55 hu a3
   let p27:=fun hu=>k305 p4 hu
   let p28:=fun hu=>k152 hu p4
   let p29:=fun hu=>k432 hu a2 p10
   let p30:=fun hu=>k331 p13 hu
   let p31:=fun hu=>k606 hu p30 p25
   let p32:=fun hu=>k705 hu p27 p28 p29 p10 p31 a3
   let p33:=fun hu=>k311 a3 hu
   let p34:=fun hu=>k75 p13 hu
   let p35:=nn (fun hu=>k411 p0 p24 p25 p26 hu p32 p33 p14 p34)
   let p36:=fun hu=>k51 hu p4
   let p37:=fun hu=>k671 a0 hu
   let p38:=fun hu=>k274 hu a3
   let p39:=fun hu=>k394 hu p37 p38
   let p40:=nn (fun hu=>k695 p35 hu p36 p39)
   let p41:=fun hu=>k209 hu p21
   let p42:=nn (fun hu=>k18 hu p37 p41)
   let p43:=fun hu=>k204 p42 hu
   let p44:=nn (fun hu=>k38 p43 hu p39)
   k148 p40 p44
  have k724:c 6 ≠ 1 → c 7 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k722 hu a1 a2)
   let p1:=fun hu=>k676 a1 hu
   let p2:=fun hu=>k274 hu a2
   let p3:=fun hu=>k394 hu p1 p2
   let p4:=nn (fun hu=>k708 p0 hu a0 p3)
   let p5:=fun hu=>k266 hu p4
   let p6:=fun hu=>k51 hu p0
   let p7:=fun hu=>k695 hu a0 p6 p3
   let p8:=nn (fun hu=>k34 p5 hu p7)
   let p9:=fun hu=>k718 hu a2
   let p10:=fun hu=>k296 hu a2
   let p11:=nn (fun hu=>k45 hu p9 p10)
   let p12:=fun hu=>k297 p11 hu
   let p13:=nn (fun hu=>k418 hu p7 p12 a1)
   k264 p8 p13
  have k725:c 16 = 0 → c 7 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=fun hu=>k213 a0 hu
   k723 p0 p1 a1 a2
  have k726:c 7 ≠ 2 → c 34 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k725 hu a0 a1
   let p1:=nn (fun hu=>k724 hu a0 a1)
   let p2:=fun hu=>k142 p1 hu
   let p3:=fun hu=>k10 hu p1
   let p4:=fun hu=>k676 a0 hu
   let p5:=fun hu=>k274 hu a1
   let p6:=fun hu=>k394 hu p4 p5
   let p7:=fun hu=>k691 hu p3 p6
   k21 p0 p2 p7
  have k727:c 50 = 0 → c 45 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k718 hu a2
   let p1:=fun hu=>k333 hu a0
   let p2:=nn (fun hu=>k726 hu a2)
   let p3:=fun hu=>k55 hu a2
   let p4:=fun hu=>k257 hu a2
   let p5:=nn (fun hu=>k524 hu p0 p1 p2 p3 p4)
   let p6:=fun hu=>k296 hu a2
   let p7:=nn (fun hu=>k45 hu p0 p6)
   let p8:=fun hu=>k300 p7 hu
   let p9:=fun hu=>k345 hu a0
   let p10:=nn (fun hu=>k82 p9 hu a1)
   let p11:=fun hu=>k343 hu p10
   let p12:=nn (fun hu=>k79 p8 p11 hu)
   k332 p5 p12
  have k728:c 15 = 0 → c 34 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k726 hu a1)
   let p1:=fun hu=>k718 hu a1
   let p2:=fun hu=>k296 hu a1
   let p3:=nn (fun hu=>k45 hu p1 p2)
   let p4:=fun hu=>k288 hu p3
   let p5:=fun hu=>k201 a0 hu
   let p6:=fun hu=>k274 hu a1
   let p7:=nn (fun hu=>k36 p5 hu p6)
   let p8:=fun hu=>k280 p7 hu
   let p9:=nn (fun hu=>k646 p8 hu)
   let p10:=fun hu=>k349 hu p9
   let p11:=fun hu=>k727 hu p10 a1
   let p12:=fun hu=>k278 p7 hu
   let p13:=nn (fun hu=>k91 p11 p12 hu)
   let p14:=fun hu=>k335 hu p13
   let p15:=nn (fun hu=>k397 p0 p4 hu p14)
   let p16:=fun hu=>k207 a0 hu
   let p17:=fun hu=>k359 hu p13
   let p18:=nn (fun hu=>k86 p16 hu p17)
   k236 p15 p18
  have k729:c 53 = 2 → c 50 = 2 → c 49 ≠ 0 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k726 hu a3)
   let p1:=fun hu=>k335 hu a1
   let p2:=fun hu=>k718 hu a3
   let p3:=fun hu=>k55 hu a3
   let p4:=fun hu=>k257 hu a3
   let p5:=nn (fun hu=>k524 p1 p2 hu p0 p3 p4)
   let p6:=nn (fun hu=>k571 p0 p5 p2 hu)
   let p7:=nn (fun hu=>k649 p6 hu a2 a0)
   let p8:=fun hu=>k336 p7 hu
   let p9:=fun hu=>k274 hu a3
   let p10:=fun hu=>k426 a1 p9 hu a0 p4
   let p11:=nn (fun hu=>k647 hu p10)
   let p12:=fun hu=>k352 hu p11
   let p13:=nn (fun hu=>k84 p8 p12 hu)
   let p14:=fun hu=>k329 p6 hu
   let p15:=nn (fun hu=>k88 a2 hu p14)
   let p16:=fun hu=>k187 hu p15
   let p17:=fun hu=>k287 hu p6
   k504 p13 p16 p17
  have k730:c 33 = 0 → c 43 ≠ 1 → c 18 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k726 hu a3)
   let p1:=fun hu=>k718 hu a3
   let p2:=fun hu=>k296 hu a3
   let p3:=nn (fun hu=>k45 hu p1 p2)
   let p4:=fun hu=>k297 p3 hu
   let p5:=fun hu=>k311 a3 hu
   let p6:=fun hu=>k303 a0 hu
   let p7:=nn (fun hu=>k435 p0 p4 p5 p6 hu)
   let p8:=fun hu=>k319 hu p7
   let p9:=nn (fun hu=>k60 hu p8 p5)
   let p10:=fun hu=>k219 hu p9
   let p11:=fun hu=>k118 hu a0
   let p12:=fun hu=>k122 hu p7
   let p13:=nn (fun hu=>k4 p11 p12 hu)
   let p14:=fun hu=>k117 p13 hu
   let p15:=nn (fun hu=>k23 p10 hu p14)
   let p16:=fun hu=>k567 hu a1 p11 p14
   let p17:=nn (fun hu=>k25 p16 hu a2)
   k217 p15 p17
  have k731:c 50 = 2 → c 16 = 0 → c 34 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k718 hu a2
   let p1:=fun hu=>k296 hu a2
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k297 p2 hu
   let p4:=nn (fun hu=>k726 hu a2)
   let p5:=fun hu=>k161 p4 hu
   let p6:=nn (fun hu=>k68 p3 hu p5)
   let p7:=fun hu=>k155 p4 hu
   let p8:=fun hu=>k311 a2 hu
   let p9:=fun hu=>k213 a1 hu
   let p10:=fun hu=>k210 a1 hu
   let p11:=fun hu=>k729 hu a0 p10 a2
   let p12:=nn (fun hu=>k95 p9 hu p11)
   let p13:=fun hu=>k340 hu p12
   let p14:=fun hu=>k335 hu a0
   let p15:=fun hu=>k55 hu a2
   let p16:=fun hu=>k257 hu a2
   let p17:=nn (fun hu=>k524 p14 p0 hu p4 p15 p16)
   let p18:=nn (fun hu=>k571 p4 p17 p0 hu)
   let p19:=fun hu=>k503 a1 p18 hu p11
   let p20:=fun hu=>k730 hu p13 p19 a2
   let p21:=fun hu=>k141 hu a1
   let p22:=fun hu=>k307 hu p12
   let p23:=nn (fun hu=>k49 p20 p22 hu)
   let p24:=fun hu=>k152 hu p23
   let p25:=nn (fun hu=>k9 p21 hu p24)
   let p26:=fun hu=>k145 p25 hu
   let p27:=fun hu=>k557 hu p20 p26 p24
   let p28:=fun hu=>k238 hu p2
   let p29:=fun hu=>k561 hu p0 p28 p5
   let p30:=fun hu=>k467 hu p29 p7
   let p31:=nn (fun hu=>k34 hu p27 p30)
   let p32:=fun hu=>k266 p31 hu
   let p33:=nn (fun hu=>k425 p6 p7 p8 p32 hu)
   let p34:=fun hu=>k305 p23 hu
   let p35:=nn (fun hu=>k83 p32 hu p34)
   k325 p33 p35
  have k732:c 33 = 2 → c 33 ≠ 0 → c 6 ≠ 0 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k718 hu a3
   let p1:=fun hu=>k296 hu a3
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k297 p2 hu
   let p4:=nn (fun hu=>k726 hu a3)
   let p5:=fun hu=>k161 p4 hu
   let p6:=nn (fun hu=>k68 p3 hu p5)
   let p7:=fun hu=>k155 p4 hu
   let p8:=fun hu=>k311 a3 hu
   let p9:=fun hu=>k152 hu a0
   let p10:=nn (fun hu=>k9 a2 hu p9)
   let p11:=fun hu=>k145 p10 hu
   let p12:=fun hu=>k557 hu a1 p11 p9
   let p13:=fun hu=>k238 hu p2
   let p14:=fun hu=>k561 hu p0 p13 p5
   let p15:=fun hu=>k467 hu p14 p7
   let p16:=nn (fun hu=>k34 hu p12 p15)
   let p17:=fun hu=>k266 p16 hu
   let p18:=nn (fun hu=>k425 p6 p7 p8 p17 hu)
   let p19:=fun hu=>k305 a0 hu
   let p20:=nn (fun hu=>k83 p17 hu p19)
   k325 p18 p20
  have k733:c 40 = 2 → c 43 ≠ 1 → c 16 = 0 → c 34 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k213 a2 hu
   let p1:=fun hu=>k210 a2 hu
   let p2:=fun hu=>k329 a0 hu
   let p3:=nn (fun hu=>k88 p1 hu p2)
   let p4:=fun hu=>k187 hu p3
   let p5:=fun hu=>k287 hu a0
   let p6:=fun hu=>k504 hu p4 p5
   let p7:=fun hu=>k592 hu p6 a1
   let p8:=fun hu=>k730 hu a1 p7 a3
   let p9:=fun hu=>k141 hu a2
   let p10:=fun hu=>k732 hu p8 p9 a3
   let p11:=nn (fun hu=>k49 p8 hu p10)
   let p12:=fun hu=>k307 p11 hu
   let p13:=nn (fun hu=>k95 p0 p12 hu)
   let p14:=nn (fun hu=>k553 p13 p4 hu p6)
   let p15:=fun hu=>k224 hu p14
   let p16:=fun hu=>k718 hu a3
   let p17:=fun hu=>k296 hu a3
   let p18:=nn (fun hu=>k45 hu p16 p17)
   let p19:=fun hu=>k297 p18 hu
   let p20:=nn (fun hu=>k726 hu a3)
   let p21:=fun hu=>k161 p20 hu
   let p22:=nn (fun hu=>k68 p19 hu p21)
   let p23:=fun hu=>k322 hu p22
   let p24:=fun hu=>k311 a3 hu
   let p25:=nn (fun hu=>k60 hu p23 p24)
   let p26:=fun hu=>k219 hu p25
   let p27:=fun hu=>k355 hu p3
   let p28:=fun hu=>k119 hu p11
   let p29:=fun hu=>k274 hu a3
   let p30:=fun hu=>k257 hu a3
   let p31:=fun hu=>k446 p26 p24 p1 p27 p28 p29 hu p13 p30
   let p32:=nn (fun hu=>k647 hu p31)
   let p33:=fun hu=>k227 hu p32
   k25 p15 p33 p7
  have k734:c 50 = 0 → c 34 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k277 hu a0
   let p1:=fun hu=>k274 hu a1
   let p2:=nn (fun hu=>k36 p0 hu p1)
   let p3:=fun hu=>k280 p2 hu
   let p4:=nn (fun hu=>k727 a0 hu a1)
   let p5:=fun hu=>k349 p4 hu
   k646 p3 p5
  have k735:c 16 = 0 → c 34 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k213 a0 hu
   let p1:=fun hu=>k734 hu a1
   let p2:=fun hu=>k731 hu a0 a1
   let p3:=nn (fun hu=>k91 p1 hu p2)
   let p4:=fun hu=>k358 hu p3
   let p5:=fun hu=>k198 hu a0
   let p6:=fun hu=>k210 a0 hu
   let p7:=fun hu=>k671 p6 hu
   let p8:=nn (fun hu=>k18 p5 p7 hu)
   let p9:=fun hu=>k209 p8 hu
   let p10:=nn (fun hu=>k86 hu p4 p9)
   let p11:=fun hu=>k235 hu p10
   let p12:=nn (fun hu=>k726 hu a1)
   let p13:=fun hu=>k130 hu p12
   let p14:=nn (fun hu=>k640 hu p13)
   let p15:=fun hu=>k127 p14 hu
   let p16:=fun hu=>k718 hu a1
   let p17:=fun hu=>k296 hu a1
   let p18:=nn (fun hu=>k45 hu p16 p17)
   let p19:=fun hu=>k288 hu p18
   let p20:=fun hu=>k158 p12 hu
   let p21:=nn (fun hu=>k43 p19 hu p20)
   let p22:=fun hu=>k139 hu p21
   let p23:=nn (fun hu=>k7 p15 p22 hu)
   let p24:=fun hu=>k137 p23 hu
   let p25:=nn (fun hu=>k27 p11 hu p24)
   let p26:=nn (fun hu=>k464 p25 hu p15)
   let p27:=nn (fun hu=>k733 p26 hu a0 a1)
   let p28:=fun hu=>k340 p27 hu
   let p29:=fun hu=>k300 p18 hu
   let p30:=fun hu=>k469 hu p12 p16 p4 p29
   let p31:=nn (fun hu=>k88 p6 hu p30)
   let p32:=fun hu=>k187 hu p31
   let p33:=fun hu=>k77 hu p27
   let p34:=fun hu=>k287 hu p26
   let p35:=fun hu=>k504 hu p32 p34
   let p36:=fun hu=>k553 hu p32 p33 p35
   k95 p0 p28 p36
  have k736:c 48 ≠ 1 → c 34 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k735 hu a1
   let p1:=fun hu=>k728 hu a1
   let p2:=fun hu=>k681 hu
   let p3:=nn (fun hu=>k18 p1 p2 hu)
   let p4:=fun hu=>k200 p3 hu
   let p5:=nn (fun hu=>k21 p0 hu p4)
   let p6:=fun hu=>k440 hu p1 a0 p4
   let p7:=nn (fun hu=>k726 hu a1)
   let p8:=fun hu=>k718 hu a1
   let p9:=fun hu=>k296 hu a1
   let p10:=nn (fun hu=>k45 hu p8 p9)
   let p11:=fun hu=>k300 p10 hu
   let p12:=fun hu=>k469 hu p7 p8 a0 p11
   let p13:=nn (fun hu=>k88 p6 hu p12)
   k211 p5 p13
  have k737:c 34 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k726 hu a0)
   let p1:=fun hu=>k718 hu a0
   let p2:=fun hu=>k296 hu a0
   let p3:=nn (fun hu=>k45 hu p1 p2)
   let p4:=fun hu=>k288 hu p3
   let p5:=nn (fun hu=>k736 hu a0)
   let p6:=fun hu=>k236 hu p5
   let p7:=nn (fun hu=>k397 p0 p4 p6 hu)
   let p8:=fun hu=>k734 hu a0
   let p9:=fun hu=>k358 p5 hu
   let p10:=nn (fun hu=>k91 p8 p9 hu)
   k335 p7 p10
  have k738:c 33 ≠ 2 → c 17 ≠ 2 → c 2 ≠ 1 → c 16 = 1 → c 27 = 2 → c 7 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k142 hu a3
   let p1:=fun hu=>k199 hu a3
   let p2:=fun hu=>k203 hu a4
   let p3:=nn (fun hu=>k18 hu p1 p2)
   let p4:=fun hu=>k204 p3 hu
   let p5:=fun hu=>k276 a4 hu
   let p6:=nn (fun hu=>k645 hu p5)
   let p7:=fun hu=>k282 hu p6
   let p8:=nn (fun hu=>k38 p4 p7 hu)
   let p9:=fun hu=>k149 hu p8
   let p10:=nn (fun hu=>k9 hu p0 p9)
   let p11:=fun hu=>k150 p10 hu
   let p12:=nn (fun hu=>k49 p11 hu a0)
   let p13:=fun hu=>k304 p12 hu
   let p14:=fun hu=>k144 p10 hu
   let p15:=fun hu=>k530 hu p7 p9
   let p16:=nn (fun hu=>k35 p14 p15 hu)
   let p17:=fun hu=>k271 p16 hu
   let p18:=nn (fun hu=>k83 hu p13 p17)
   let p19:=fun hu=>k266 hu p18
   let p20:=fun hu=>k557 hu p11 p15 p9
   let p21:=nn (fun hu=>k34 p19 p20 hu)
   let p22:=fun hu=>k155 a5 hu
   let p23:=nn (fun hu=>k467 p21 hu p22)
   let p24:=fun hu=>k58 hu p23
   let p25:=nn (fun hu=>k462 a3 hu p24 a4 a0)
   let p26:=fun hu=>k123 hu p25
   let p27:=nn (fun hu=>k4 hu a2 p26)
   let p28:=fun hu=>k115 p27 hu
   let p29:=fun hu=>k316 p23 hu
   let p30:=fun hu=>k161 a5 hu
   let p31:=nn (fun hu=>k68 hu p29 p30)
   let p32:=fun hu=>k321 hu p31
   let p33:=fun hu=>k320 hu p25
   let p34:=nn (fun hu=>k60 p32 hu p33)
   let p35:=fun hu=>k220 hu p34
   k23 p28 p35 a1
  have k739:c 35 ≠ 1 → c 2 = 0 → c 33 ≠ 1 → c 25 ≠ 1 → c 28 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k121 a1 hu
   let p1:=fun hu=>k467 hu a0 a5
   let p2:=nn (fun hu=>k554 a2 p1 a1 hu a4)
   let p3:=fun hu=>k320 hu p2
   let p4:=nn (fun hu=>k396 hu a5 a0 p0 p3)
   let p5:=nn (fun hu=>k34 hu a3 p1)
   let p6:=fun hu=>k266 p5 hu
   let p7:=fun hu=>k66 hu p2
   k425 p4 a5 p3 p6 p7
  have k740:c 17 ≠ 2 → c 2 ≠ 1 → c 16 = 1 → c 27 = 2 → c 7 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k738 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k120 hu p0
   let p2:=nn (fun hu=>k4 hu a1 p1)
   let p3:=fun hu=>k52 hu p0
   let p4:=fun hu=>k51 hu p0
   let p5:=fun hu=>k276 a3 hu
   let p6:=nn (fun hu=>k645 hu p5)
   let p7:=fun hu=>k282 hu p6
   let p8:=fun hu=>k152 hu p0
   let p9:=fun hu=>k530 hu p7 p8
   let p10:=fun hu=>k557 hu p4 p9 p8
   let p11:=fun hu=>k155 a4 hu
   let p12:=nn (fun hu=>k739 hu p2 p3 p10 p7 p11)
   let p13:=fun hu=>k316 p12 hu
   let p14:=fun hu=>k161 a4 hu
   let p15:=nn (fun hu=>k68 hu p13 p14)
   let p16:=fun hu=>k321 hu p15
   let p17:=fun hu=>k115 p2 hu
   let p18:=nn (fun hu=>k23 p17 hu a0)
   let p19:=fun hu=>k220 p18 hu
   let p20:=fun hu=>k121 p2 hu
   let p21:=fun hu=>k313 p12 hu
   let p22:=nn (fun hu=>k63 p20 p21 hu)
   let p23:=fun hu=>k320 hu p22
   k60 p16 p19 p23
  have k741:c 2 ≠ 1 → c 16 = 1 → c 27 = 2 → c 27 ≠ 1 → c 42 ≠ 0 → c 7 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k274 a2 hu
   let p1:=nn (fun hu=>k740 hu a0 a1 a2 a5)
   let p2:=fun hu=>k104 hu p1
   let p3:=nn (fun hu=>k593 p0 p2 a4 hu a3)
   let p4:=fun hu=>k310 p3 hu
   let p5:=fun hu=>k221 p1 hu
   let p6:=nn (fun hu=>k60 hu p4 p5)
   let p7:=fun hu=>k321 p6 hu
   let p8:=fun hu=>k161 a5 hu
   let p9:=nn (fun hu=>k68 p7 hu p8)
   let p10:=fun hu=>k155 a5 hu
   let p11:=fun hu=>k117 hu p1
   let p12:=nn (fun hu=>k4 hu a0 p11)
   let p13:=fun hu=>k118 p12 hu
   let p14:=fun hu=>k276 a2 hu
   let p15:=nn (fun hu=>k645 hu p14)
   let p16:=fun hu=>k282 hu p15
   let p17:=fun hu=>k199 hu a1
   let p18:=fun hu=>k203 hu a2
   let p19:=nn (fun hu=>k18 hu p17 p18)
   let p20:=fun hu=>k204 p19 hu
   let p21:=nn (fun hu=>k38 p20 p16 hu)
   let p22:=fun hu=>k149 hu p21
   let p23:=fun hu=>k530 hu p16 p22
   let p24:=fun hu=>k557 hu p13 p23 p22
   let p25:=fun hu=>k316 hu p9
   let p26:=fun hu=>k467 hu p25 p10
   let p27:=nn (fun hu=>k34 hu p24 p26)
   let p28:=fun hu=>k266 p27 hu
   let p29:=nn (fun hu=>k425 p9 p10 p5 p28 hu)
   let p30:=fun hu=>k263 p27 hu
   let p31:=nn (fun hu=>k739 p25 p12 hu p24 p16 p10)
   let p32:=fun hu=>k52 p31 hu
   let p33:=nn (fun hu=>k462 a1 hu p30 a2 p32)
   k66 p29 p33
  have k742:c 44 ≠ 0 → c 42 ≠ 0 → c 32 ≠ 1 → c 7 = 2 → c 19 ≠ 1 → c 16 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k737 hu
   let p1:=fun hu=>k680 a2 hu
   let p2:=nn (fun hu=>k466 hu a4 a3 a2 a0)
   let p3:=fun hu=>k335 p2 hu
   let p4:=nn (fun hu=>k91 hu a6 p3)
   let p5:=fun hu=>k277 hu p4
   let p6:=fun hu=>k345 hu p4
   let p7:=fun hu=>k332 p2 hu
   let p8:=nn (fun hu=>k79 a0 hu p7)
   let p9:=fun hu=>k343 p8 hu
   let p10:=nn (fun hu=>k82 p6 p9 hu)
   let p11:=fun hu=>k349 p10 hu
   let p12:=nn (fun hu=>k646 hu p11)
   let p13:=fun hu=>k280 hu p12
   let p14:=nn (fun hu=>k36 p5 p13 hu)
   let p15:=fun hu=>k203 hu p14
   let p16:=nn (fun hu=>k18 hu p1 p15)
   let p17:=fun hu=>k198 p16 hu
   let p18:=nn (fun hu=>k21 p17 hu a5)
   let p19:=fun hu=>k214 p18 hu
   let p20:=fun hu=>k142 hu p18
   let p21:=fun hu=>k204 p16 hu
   let p22:=fun hu=>k276 p14 hu
   let p23:=nn (fun hu=>k645 hu p22)
   let p24:=fun hu=>k282 hu p23
   let p25:=nn (fun hu=>k38 p21 p24 hu)
   let p26:=fun hu=>k149 hu p25
   let p27:=nn (fun hu=>k9 hu p20 p26)
   let p28:=fun hu=>k150 p27 hu
   let p29:=nn (fun hu=>k741 hu p18 p14 p13 a1 a3)
   let p30:=fun hu=>k119 p29 hu
   let p31:=nn (fun hu=>k49 p28 p30 hu)
   let p32:=fun hu=>k308 p31 hu
   let p33:=nn (fun hu=>k95 hu p19 p32)
   let p34:=fun hu=>k339 hu p33
   let p35:=fun hu=>k125 p29 hu
   let p36:=nn (fun hu=>k76 p34 p35 hu)
   let p37:=fun hu=>k226 hu p36
   let p38:=fun hu=>k5 hu p29
   let p39:=nn (fun hu=>k596 p0 a1 p37 p35 hu p38 p13)
   let p40:=fun hu=>k310 p39 hu
   let p41:=fun hu=>k566 hu a1 p0 p13
   let p42:=nn (fun hu=>k601 p41 p37 hu p35 p38)
   let p43:=fun hu=>k102 p42 hu
   let p44:=fun hu=>k116 p29 hu
   let p45:=nn (fun hu=>k23 p43 p44 hu)
   let p46:=fun hu=>k221 p45 hu
   let p47:=nn (fun hu=>k60 hu p40 p46)
   let p48:=fun hu=>k321 p47 hu
   let p49:=fun hu=>k122 p29 hu
   let p50:=nn (fun hu=>k435 a3 p48 p46 hu p49)
   let p51:=fun hu=>k266 hu p50
   let p52:=fun hu=>k530 hu p24 p26
   let p53:=fun hu=>k557 hu p28 p52 p26
   let p54:=fun hu=>k161 a3 hu
   let p55:=nn (fun hu=>k68 p48 hu p54)
   let p56:=fun hu=>k316 hu p55
   let p57:=fun hu=>k155 a3 hu
   let p58:=fun hu=>k467 hu p56 p57
   k34 p51 p53 p58
  have k743:c 27 = 2 → c 16 = 1 → c 0 ≠ 0 → c 39 ≠ 2 → c 2 = 1 → c 35 ≠ 0 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k125 a4 hu
   let p1:=fun hu=>k274 a0 hu
   let p2:=fun hu=>k37 hu a0
   let p3:=fun hu=>k566 hu a6 p1 p2
   let p4:=fun hu=>k5 hu a4
   let p5:=nn (fun hu=>k601 p3 hu a2 p0 p4)
   let p6:=fun hu=>k226 p5 hu
   let p7:=nn (fun hu=>k76 hu p0 p6)
   let p8:=fun hu=>k214 a1 hu
   let p9:=nn (fun hu=>k462 a1 a3 a5 a0 hu)
   let p10:=fun hu=>k308 p9 hu
   let p11:=nn (fun hu=>k95 hu p8 p10)
   k339 p7 p11
  have k744:c 16 = 1 → c 0 ≠ 0 → c 46 ≠ 0 → c 39 ≠ 2 → c 2 = 1 → c 33 ≠ 1 → c 35 ≠ 0 → c 45 ≠ 0 → c 42 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k142 hu a0
   let p1:=fun hu=>k199 hu a0
   let p2:=fun hu=>k743 hu a0 a1 a3 a4 a6 a8
   let p3:=fun hu=>k394 hu p1 p2
   let p4:=fun hu=>k708 hu a2 p0 p3
   let p5:=nn (fun hu=>k49 hu a5 p4)
   let p6:=fun hu=>k306 p5 hu
   let p7:=fun hu=>k214 a0 hu
   let p8:=nn (fun hu=>k95 p6 p7 hu)
   let p9:=fun hu=>k501 p8 hu
   let p10:=nn (fun hu=>k648 hu p9)
   let p11:=fun hu=>k350 hu p10
   let p12:=nn (fun hu=>k82 a7 p11 hu)
   let p13:=fun hu=>k347 p12 hu
   let p14:=nn (fun hu=>k91 hu a9 p13)
   let p15:=fun hu=>k277 hu p14
   let p16:=fun hu=>k349 p12 hu
   let p17:=nn (fun hu=>k646 hu p16)
   let p18:=fun hu=>k280 hu p17
   k36 p15 p18 p2
  have k745:c 17 ≠ 2 → c 46 ≠ 0 → c 39 ≠ 2 → c 2 = 1 → c 33 ≠ 1 → c 35 ≠ 0 → c 45 ≠ 0 → c 42 ≠ 0 → c 7 = 2 → c 49 = 2 → c 16 ≠ 2 → c 49 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k116 a3 hu
   let p1:=nn (fun hu=>k23 hu p0 a0)
   let p2:=fun hu=>k329 hu a9
   let p3:=fun hu=>k374 hu p2
   let p4:=fun hu=>k188 hu a9
   let p5:=fun hu=>k102 hu p1
   let p6:=fun hu=>k744 hu p5 a1 a2 a3 a4 a5 a6 a7 a12
   let p7:=nn (fun hu=>k21 hu p6 a10)
   let p8:=fun hu=>k213 p7 hu
   let p9:=fun hu=>k654 hu p3 p4 p8
   let p10:=fun hu=>k198 hu p7
   let p11:=fun hu=>k651 a2 hu
   let p12:=nn (fun hu=>k18 p10 p11 hu)
   let p13:=fun hu=>k203 p12 hu
   let p14:=fun hu=>k521 p1 p9 p13 hu
   let p15:=nn (fun hu=>k648 hu p14)
   let p16:=fun hu=>k350 hu p15
   let p17:=nn (fun hu=>k82 a6 p16 hu)
   let p18:=fun hu=>k347 p17 hu
   let p19:=nn (fun hu=>k91 hu a12 p18)
   let p20:=fun hu=>k277 hu p19
   let p21:=fun hu=>k349 p17 hu
   let p22:=nn (fun hu=>k646 hu p21)
   let p23:=fun hu=>k280 hu p22
   k36 p20 p23 p13
  have k746:c 35 ≠ 1 → c 25 ≠ 1 → c 2 = 1 → c 33 ≠ 1 → c 35 ≠ 0 → c 45 ≠ 0 → c 42 ≠ 0 → c 7 = 2 → c 49 = 2 → c 16 ≠ 2 → c 49 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k57 a4 a0 hu)
   let p1:=fun hu=>k265 hu p0
   let p2:=nn (fun hu=>k34 hu a1 p1)
   let p3:=fun hu=>k266 p2 hu
   let p4:=fun hu=>k314 p0 hu
   let p5:=nn (fun hu=>k745 hu p3 p4 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
   let p6:=fun hu=>k24 hu p5
   let p7:=fun hu=>k329 hu a8
   let p8:=fun hu=>k374 hu p7
   let p9:=fun hu=>k188 hu a8
   let p10:=fun hu=>k122 a2 hu
   let p11:=nn (fun hu=>k63 hu p10 p4)
   let p12:=fun hu=>k318 hu p11
   let p13:=fun hu=>k221 p5 hu
   let p14:=nn (fun hu=>k60 p12 hu p13)
   let p15:=fun hu=>k310 hu p14
   let p16:=fun hu=>k737 hu
   let p17:=nn (fun hu=>k53 hu p15 p16)
   let p18:=fun hu=>k107 hu p17
   let p19:=fun hu=>k744 hu p18 p3 p4 a2 a3 a4 a5 a6 a11
   let p20:=nn (fun hu=>k21 hu p19 a9)
   let p21:=fun hu=>k213 p20 hu
   let p22:=fun hu=>k654 hu p8 p9 p21
   let p23:=fun hu=>k125 a2 hu
   let p24:=nn (fun hu=>k610 p9 hu p8 p21 p23)
   let p25:=fun hu=>k338 hu p24
   k478 a2 p6 p22 p25
  have k747:c 16 ≠ 1 → c 2 = 1 → c 45 ≠ 0 → c 49 = 2 → c 16 ≠ 2 → c 49 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k329 hu a3
   let p1:=fun hu=>k374 hu p0
   let p2:=fun hu=>k188 hu a3
   let p3:=nn (fun hu=>k21 hu a0 a4)
   let p4:=fun hu=>k213 p3 hu
   let p5:=fun hu=>k654 hu p1 p2 p4
   let p6:=fun hu=>k125 a1 hu
   let p7:=nn (fun hu=>k610 p2 hu p1 p4 p6)
   let p8:=fun hu=>k338 hu p7
   let p9:=nn (fun hu=>k478 a1 hu p5 p8)
   let p10:=fun hu=>k198 hu p3
   let p11:=fun hu=>k671 a5 hu
   let p12:=nn (fun hu=>k18 p10 p11 hu)
   let p13:=fun hu=>k203 p12 hu
   let p14:=fun hu=>k521 p9 p5 p13 hu
   let p15:=nn (fun hu=>k648 hu p14)
   let p16:=fun hu=>k350 hu p15
   let p17:=nn (fun hu=>k82 a2 p16 hu)
   let p18:=fun hu=>k347 p17 hu
   let p19:=nn (fun hu=>k91 hu a6 p18)
   let p20:=fun hu=>k277 hu p19
   let p21:=fun hu=>k349 p17 hu
   let p22:=nn (fun hu=>k646 hu p21)
   let p23:=fun hu=>k280 hu p22
   k36 p20 p23 p13
  have k748:c 53 ≠ 0 → c 17 = 0 → c 2 = 1 → c 33 ≠ 1 → c 35 ≠ 0 → c 45 ≠ 0 → c 42 ≠ 0 → c 7 = 2 → c 49 = 2 → c 16 ≠ 2 → c 49 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k671 a10 hu
   let p1:=fun hu=>k329 hu a8
   let p2:=fun hu=>k374 hu p1
   let p3:=fun hu=>k188 hu a8
   let p4:=fun hu=>k654 hu p2 p3 a0
   let p5:=fun hu=>k216 a1 hu
   let p6:=nn (fun hu=>k25 p5 p4 hu)
   let p7:=fun hu=>k226 p6 hu
   let p8:=nn (fun hu=>k747 hu a2 a5 a8 a9 a10 a11)
   let p9:=fun hu=>k102 hu a1
   let p10:=fun hu=>k214 p8 hu
   let p11:=nn (fun hu=>k95 a0 p10 hu)
   let p12:=fun hu=>k308 hu p11
   let p13:=nn (fun hu=>k49 hu a3 p12)
   let p14:=fun hu=>k303 p13 hu
   let p15:=nn (fun hu=>k744 p8 p9 p14 hu a2 a3 a4 a5 a6 a11)
   let p16:=fun hu=>k320 hu p15
   let p17:=nn (fun hu=>k661 p4 hu a2 p5 p7 p16)
   let p18:=fun hu=>k272 hu p17
   let p19:=fun hu=>k501 p11 hu
   let p20:=nn (fun hu=>k648 hu p19)
   let p21:=fun hu=>k350 hu p20
   let p22:=nn (fun hu=>k82 a5 p21 hu)
   let p23:=fun hu=>k349 p22 hu
   let p24:=nn (fun hu=>k646 hu p23)
   let p25:=fun hu=>k280 hu p24
   let p26:=nn (fun hu=>k36 p18 p25 hu)
   let p27:=fun hu=>k203 hu p26
   let p28:=nn (fun hu=>k18 hu p0 p27)
   let p29:=fun hu=>k204 p28 hu
   let p30:=fun hu=>k276 p26 hu
   let p31:=nn (fun hu=>k645 hu p30)
   let p32:=fun hu=>k282 hu p31
   let p33:=fun hu=>k150 hu p13
   let p34:=fun hu=>k142 hu p8
   let p35:=nn (fun hu=>k9 p33 p34 hu)
   let p36:=fun hu=>k149 p35 hu
   k38 p29 p32 p36
  have k749:c 17 = 0 → c 25 ≠ 1 → c 2 = 1 → c 33 ≠ 1 → c 35 ≠ 0 → c 45 ≠ 0 → c 42 ≠ 0 → c 7 = 2 → c 49 = 2 → c 16 ≠ 2 → c 49 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k747 hu a2 a5 a8 a9 a10 a11)
   let p1:=fun hu=>k142 hu p0
   let p2:=nn (fun hu=>k748 hu a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
   let p3:=fun hu=>k306 hu p2
   let p4:=fun hu=>k671 a10 hu
   let p5:=fun hu=>k339 hu p2
   let p6:=fun hu=>k125 a2 hu
   let p7:=nn (fun hu=>k76 p5 p6 hu)
   let p8:=fun hu=>k226 hu p7
   let p9:=fun hu=>k102 hu a0
   let p10:=fun hu=>k5 hu a2
   let p11:=nn (fun hu=>k601 hu p8 p9 p6 p10)
   let p12:=fun hu=>k737 hu
   let p13:=nn (fun hu=>k566 p11 a6 p12 hu)
   let p14:=fun hu=>k37 p13 hu
   let p15:=fun hu=>k394 hu p4 p14
   let p16:=fun hu=>k695 hu p1 p3 p15
   let p17:=nn (fun hu=>k34 hu a1 p16)
   let p18:=nn (fun hu=>k49 p3 a3 hu)
   let p19:=nn (fun hu=>k708 p18 hu p1 p15)
   k266 p17 p19
  have k750:c 25 ≠ 1 → c 2 = 1 → c 33 ≠ 1 → c 35 ≠ 0 → c 45 ≠ 0 → c 42 ≠ 0 → c 7 = 2 → c 49 = 2 → c 16 ≠ 2 → c 49 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k188 hu a7
   let p1:=fun hu=>k749 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
   let p2:=fun hu=>k116 a1 hu
   let p3:=nn (fun hu=>k23 p1 p2 hu)
   let p4:=fun hu=>k218 p3 hu
   let p5:=nn (fun hu=>k746 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)
   let p6:=fun hu=>k316 p5 hu
   let p7:=fun hu=>k161 a6 hu
   let p8:=nn (fun hu=>k68 hu p6 p7)
   let p9:=fun hu=>k321 hu p8
   let p10:=fun hu=>k221 p3 hu
   let p11:=nn (fun hu=>k60 p9 hu p10)
   let p12:=fun hu=>k310 hu p11
   let p13:=fun hu=>k737 hu
   let p14:=nn (fun hu=>k53 hu p12 p13)
   let p15:=fun hu=>k107 hu p14
   let p16:=fun hu=>k125 a1 hu
   let p17:=fun hu=>k5 hu a1
   let p18:=nn (fun hu=>k601 hu p4 p15 p16 p17)
   let p19:=fun hu=>k100 p18 hu
   let p20:=nn (fun hu=>k641 p19 hu)
   let p21:=fun hu=>k193 p20 hu
   let p22:=fun hu=>k609 hu p21 a1 p12
   let p23:=fun hu=>k329 hu a7
   let p24:=fun hu=>k374 hu p23
   let p25:=nn (fun hu=>k610 p0 p22 p24 hu p16)
   let p26:=fun hu=>k306 hu p25
   let p27:=nn (fun hu=>k49 p26 a2 hu)
   let p28:=nn (fun hu=>k747 hu a1 a4 a7 a8 a9 a10)
   let p29:=fun hu=>k142 hu p28
   let p30:=fun hu=>k671 a9 hu
   let p31:=fun hu=>k104 hu p3
   let p32:=nn (fun hu=>k593 p13 p31 a5 p12 hu)
   let p33:=fun hu=>k37 p32 hu
   let p34:=fun hu=>k394 hu p30 p33
   let p35:=fun hu=>k695 hu p29 p26 p34
   let p36:=nn (fun hu=>k34 hu a0 p35)
   let p37:=fun hu=>k266 p36 hu
   k708 p27 p37 p29 p34
  have k751:c 2 = 1 → c 33 ≠ 1 → c 35 ≠ 0 → c 45 ≠ 0 → c 42 ≠ 0 → c 7 = 2 → c 49 = 2 → c 16 ≠ 2 → c 49 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k747 hu a0 a3 a6 a7 a8 a9)
   let p1:=fun hu=>k122 a0 hu
   let p2:=nn (fun hu=>k750 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
   let p3:=fun hu=>k264 p2 hu
   let p4:=nn (fun hu=>k57 a2 p3 hu)
   let p5:=fun hu=>k314 p4 hu
   let p6:=nn (fun hu=>k63 hu p1 p5)
   let p7:=fun hu=>k324 p6 hu
   let p8:=nn (fun hu=>k744 p0 hu p7 p5 a0 a1 a2 a3 a4 a9)
   let p9:=fun hu=>k107 p8 hu
   let p10:=fun hu=>k737 hu
   let p11:=nn (fun hu=>k53 p9 hu p10)
   let p12:=fun hu=>k318 hu p6
   let p13:=nn (fun hu=>k745 hu p7 p5 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
   let p14:=fun hu=>k221 p13 hu
   let p15:=nn (fun hu=>k60 p12 hu p14)
   k310 p11 p15
  have k752:c 27 ≠ 1 → c 32 ≠ 1 → c 7 = 2 → c 44 = 0 → c 2 ≠ 1 → c 16 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k680 a1 hu
   let p1:=fun hu=>k536 hu a0 a3 a1
   let p2:=nn (fun hu=>k91 hu a6 p1)
   let p3:=fun hu=>k277 hu p2
   let p4:=nn (fun hu=>k36 p3 a0 hu)
   let p5:=fun hu=>k203 hu p4
   let p6:=nn (fun hu=>k18 hu p0 p5)
   let p7:=fun hu=>k330 hu a3
   let p8:=fun hu=>k741 a4 hu p4 a0 p7 a2
   let p9:=nn (fun hu=>k21 hu p8 a5)
   k198 p6 p9
  have k753:c 53 ≠ 0 → c 18 ≠ 2 → c 53 ≠ 2 → c 11 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k654 hu a4 a3 a0
   let p1:=nn (fun hu=>k25 hu p0 a1)
   let p2:=fun hu=>k224 p1 hu
   let p3:=nn (fun hu=>k95 a0 hu a2)
   let p4:=fun hu=>k340 hu p3
   let p5:=fun hu=>k190 hu p3
   let p6:=nn (fun hu=>k565 a3 a4 p5 hu)
   let p7:=fun hu=>k338 hu p6
   k76 p2 p4 p7
  have k754:c 33 = 2 → c 35 ≠ 0 → c 25 ≠ 2 → c 6 ≠ 1 → c 24 ≠ 2 → c 34 = 0 → c 28 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k708 a0 hu a3 a6)
   let p1:=fun hu=>k266 hu p0
   let p2:=nn (fun hu=>k34 p1 hu a2)
   let p3:=fun hu=>k309 a5 hu
   let p4:=fun hu=>k120 hu a0
   let p5:=nn (fun hu=>k4 hu a7 p4)
   let p6:=fun hu=>k115 p5 hu
   let p7:=fun hu=>k54 a5 hu
   let p8:=fun hu=>k449 hu p6 p7 a7 a4
   let p9:=nn (fun hu=>k60 p3 hu p8)
   let p10:=fun hu=>k322 p9 hu
   let p11:=fun hu=>k121 p5 hu
   k400 p2 p10 p11 p8
  have k755:c 17 = 0 → c 27 ≠ 2 → c 2 ≠ 1 → c 43 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k521 a0 hu a1 a4)
   let p1:=fun hu=>k225 p0 hu
   let p2:=fun hu=>k115 hu a0
   let p3:=nn (fun hu=>k4 p2 a2 hu)
   let p4:=fun hu=>k126 p3 hu
   k76 a3 p1 p4
  have k756:c 27 ≠ 2 → c 34 ≠ 1 → c 2 ≠ 1 → c 43 ≠ 0 → c 33 ≠ 0 → c 54 = 2 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k737 hu
   let p1:=nn (fun hu=>k53 hu a1 p0)
   let p2:=fun hu=>k309 p1 hu
   let p3:=fun hu=>k755 hu a0 a2 a3 a5
   let p4:=fun hu=>k262 hu a5
   let p5:=fun hu=>k449 hu p3 a1 a2 p4
   let p6:=nn (fun hu=>k60 p2 hu p5)
   let p7:=fun hu=>k322 p6 hu
   let p8:=fun hu=>k448 hu p3 a1 a2 p4
   let p9:=fun hu=>k400 hu p7 p8 p5
   let p10:=fun hu=>k681 hu
   let p11:=fun hu=>k394 hu p10 a0
   let p12:=fun hu=>k695 hu a6 a4 p11
   let p13:=nn (fun hu=>k34 hu p9 p12)
   let p14:=nn (fun hu=>k383 p1 hu p3 a2 p4)
   let p15:=fun hu=>k326 p14 hu
   let p16:=nn (fun hu=>k391 p1 p15 p3 a2 a0 hu p4)
   let p17:=nn (fun hu=>k754 p16 hu p12 a6 p4 p1 p11 a2)
   k263 p13 p17
  have k757:c 34 ≠ 1 → c 2 ≠ 1 → c 54 = 2 → c 16 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k199 hu a3
   let p1:=fun hu=>k214 a3 hu
   let p2:=fun hu=>k501 hu a2
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k339 hu p3
   let p5:=fun hu=>k306 hu p3
   let p6:=fun hu=>k142 hu a3
   let p7:=nn (fun hu=>k756 hu a0 a1 p4 p5 a2 p6)
   let p8:=fun hu=>k203 hu p7
   let p9:=nn (fun hu=>k18 hu p0 p8)
   let p10:=fun hu=>k207 p9 hu
   let p11:=fun hu=>k351 hu a2
   let p12:=nn (fun hu=>k498 p7 hu p11)
   let p13:=fun hu=>k358 hu p12
   let p14:=nn (fun hu=>k86 p10 p13 hu)
   let p15:=fun hu=>k737 hu
   let p16:=nn (fun hu=>k53 hu a0 p15)
   let p17:=fun hu=>k262 hu a2
   let p18:=nn (fun hu=>k380 p16 hu p17)
   let p19:=fun hu=>k37 hu p7
   let p20:=fun hu=>k558 p18 hu p15 p19
   let p21:=nn (fun hu=>k566 p18 hu p15 p19)
   let p22:=fun hu=>k232 hu p21
   let p23:=fun hu=>k455 hu p20 p22 p13
   let p24:=fun hu=>k211 a3 hu
   let p25:=nn (fun hu=>k88 p23 p24 hu)
   k356 p14 p25
  have k758:c 41 = 0 → c 16 = 1 → c 37 ≠ 1 → c 27 = 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k315 hu a0
   let p1:=fun hu=>k321 hu a0
   let p2:=nn (fun hu=>k60 p1 a2 hu)
   let p3:=fun hu=>k320 p2 hu
   let p4:=nn (fun hu=>k462 a1 p3 p0 a3 hu)
   let p5:=fun hu=>k120 hu p4
   let p6:=nn (fun hu=>k4 hu a4 p5)
   let p7:=fun hu=>k121 p6 hu
   let p8:=nn (fun hu=>k63 p7 hu p3)
   let p9:=fun hu=>k313 hu p8
   let p10:=fun hu=>k52 hu p4
   let p11:=fun hu=>k276 a3 hu
   let p12:=nn (fun hu=>k645 hu p11)
   let p13:=fun hu=>k282 hu p12
   let p14:=nn (fun hu=>k554 p10 hu p6 p3 p13)
   let p15:=fun hu=>k265 p14 hu
   k57 p0 p9 p15
  have k759:c 16 = 1 → c 37 ≠ 1 → c 44 ≠ 0 → c 48 ≠ 1 → c 50 ≠ 0 → c 27 = 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k758 hu a0 a1 a5 a6
   let p1:=fun hu=>k211 a0 hu
   let p2:=fun hu=>k199 hu a0
   let p3:=fun hu=>k203 hu a5
   let p4:=nn (fun hu=>k18 hu p2 p3)
   let p5:=fun hu=>k207 p4 hu
   let p6:=nn (fun hu=>k86 p5 a3 hu)
   let p7:=fun hu=>k356 p6 hu
   let p8:=nn (fun hu=>k88 hu p1 p7)
   let p9:=nn (fun hu=>k510 p8 a3 p0 hu a4 a2)
   let p10:=fun hu=>k161 p9 hu
   let p11:=nn (fun hu=>k68 p0 hu p10)
   let p12:=fun hu=>k155 p9 hu
   let p13:=nn (fun hu=>k740 hu a6 a0 a5 p9)
   let p14:=fun hu=>k221 p13 hu
   let p15:=fun hu=>k142 hu a0
   let p16:=fun hu=>k204 p4 hu
   let p17:=fun hu=>k276 a5 hu
   let p18:=nn (fun hu=>k645 hu p17)
   let p19:=fun hu=>k282 hu p18
   let p20:=nn (fun hu=>k38 p16 p19 hu)
   let p21:=fun hu=>k149 hu p20
   let p22:=nn (fun hu=>k9 hu p15 p21)
   let p23:=fun hu=>k150 p22 hu
   let p24:=fun hu=>k530 hu p19 p21
   let p25:=fun hu=>k557 hu p23 p24 p21
   let p26:=fun hu=>k316 hu p11
   let p27:=fun hu=>k467 hu p26 p12
   let p28:=nn (fun hu=>k34 hu p25 p27)
   let p29:=fun hu=>k266 p28 hu
   let p30:=nn (fun hu=>k425 p11 p12 p14 p29 hu)
   let p31:=fun hu=>k263 p28 hu
   let p32:=fun hu=>k117 hu p13
   let p33:=nn (fun hu=>k4 hu a6 p32)
   let p34:=nn (fun hu=>k739 p26 p33 hu p25 p19 p12)
   let p35:=fun hu=>k52 p34 hu
   let p36:=nn (fun hu=>k462 a0 hu p31 a5 p35)
   k66 p30 p36
  have k760:c 33 = 1 → c 25 = 0 → c 27 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k276 a2 hu
   let p1:=nn (fun hu=>k645 hu p0)
   let p2:=fun hu=>k282 hu p1
   let p3:=fun hu=>k263 a1 hu
   let p4:=fun hu=>k266 a1 hu
   let p5:=fun hu=>k304 a0 hu
   let p6:=nn (fun hu=>k83 p4 p5 hu)
   let p7:=fun hu=>k326 hu p6
   let p8:=nn (fun hu=>k505 a0 hu p2 p3 p7)
   let p9:=fun hu=>k681 hu
   let p10:=fun hu=>k203 hu a2
   let p11:=nn (fun hu=>k18 hu p9 p10)
   let p12:=fun hu=>k198 p11 hu
   let p13:=fun hu=>k52 a0 hu
   let p14:=fun hu=>k462 hu p7 p3 a2 p13
   let p15:=nn (fun hu=>k21 p12 p14 hu)
   k143 p8 p15
  have k761:c 44 ≠ 0 → c 7 ≠ 2 → c 41 ≠ 0 → c 48 ≠ 1 → c 49 = 0 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k472 hu a1 a4 a3
   let p1:=fun hu=>k548 hu a4 a3
   let p2:=fun hu=>k436 hu a1 a2 a0 p1
   let p3:=nn (fun hu=>k72 p0 hu p2)
   let p4:=fun hu=>k331 p3 hu
   let p5:=nn (fun hu=>k510 a4 a3 a2 a1 hu a0)
   let p6:=fun hu=>k92 p5 hu
   let p7:=nn (fun hu=>k498 a5 p6 hu)
   let p8:=fun hu=>k344 hu p7
   k79 a0 p4 p8
  have k762:c 35 = 0 → c 48 ≠ 1 → c 49 = 0 → c 32 ≠ 1 → c 25 = 2 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k58 a0 hu
   let p1:=nn (fun hu=>k467 a4 p0 hu)
   let p2:=fun hu=>k155 hu p1
   let p3:=fun hu=>k315 a0 hu
   let p4:=nn (fun hu=>k761 hu p2 p3 a1 a2 a5)
   let p5:=fun hu=>k300 hu p4
   let p6:=nn (fun hu=>k45 p5 a3 hu)
   let p7:=fun hu=>k290 hu p6
   let p8:=fun hu=>k548 hu a2 a1
   let p9:=fun hu=>k523 hu p7 p8
   let p10:=fun hu=>k434 hu a3 p7 p3
   k11 p9 p10 p2
  have k763:c 48 ≠ 1 → c 49 = 0 → c 34 = 1 → c 33 = 1 → c 25 = 2 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k310 a2 hu
   let p1:=fun hu=>k151 hu a3
   let p2:=fun hu=>k50 hu a3
   let p3:=nn (fun hu=>k695 a4 p1 p2 hu)
   let p4:=fun hu=>k149 hu p3
   let p5:=fun hu=>k40 hu p3
   let p6:=fun hu=>k295 hu a2
   let p7:=fun hu=>k762 hu a0 a1 p6 a4 a5
   let p8:=nn (fun hu=>k505 a3 p4 p5 p7 hu)
   let p9:=fun hu=>k320 hu p8
   let p10:=nn (fun hu=>k60 hu p0 p9)
   let p11:=fun hu=>k321 p10 hu
   let p12:=fun hu=>k265 a4 hu
   let p13:=nn (fun hu=>k57 p7 hu p12)
   let p14:=fun hu=>k316 p13 hu
   let p15:=fun hu=>k242 hu p13
   let p16:=fun hu=>k354 hu a1
   let p17:=nn (fun hu=>k86 p16 a0 hu)
   let p18:=fun hu=>k246 hu p17
   let p19:=nn (fun hu=>k29 hu p15 p18)
   let p20:=fun hu=>k238 p19 hu
   let p21:=nn (fun hu=>k45 p20 p6 hu)
   let p22:=fun hu=>k299 p21 hu
   k68 p11 p14 p22
  have k764:c 44 ≠ 0 → c 7 ≠ 2 → c 41 ≠ 0 → c 42 ≠ 0 → c 44 ≠ 2 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k79 a0 hu a4)
   let p1:=fun hu=>k331 hu p0
   let p2:=nn (fun hu=>k72 a3 p1 hu)
   let p3:=nn (fun hu=>k436 p2 a1 a2 a0 hu)
   let p4:=fun hu=>k234 hu p2
   let p5:=nn (fun hu=>k27 hu a5 p4)
   k135 p3 p5
  have k765:c 33 = 1 → c 2 ≠ 0 → c 35 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k276 a3 hu
   let p1:=nn (fun hu=>k645 hu p0)
   let p2:=fun hu=>k282 hu p1
   let p3:=fun hu=>k119 hu a0
   let p4:=nn (fun hu=>k4 a1 p3 hu)
   let p5:=fun hu=>k123 p4 hu
   let p6:=nn (fun hu=>k505 a0 hu p2 a2 p5)
   let p7:=fun hu=>k681 hu
   let p8:=fun hu=>k203 hu a3
   let p9:=nn (fun hu=>k18 hu p7 p8)
   let p10:=fun hu=>k198 p9 hu
   let p11:=fun hu=>k52 a0 hu
   let p12:=fun hu=>k462 hu p5 a2 a3 p11
   let p13:=nn (fun hu=>k21 p10 p12 hu)
   k143 p6 p13
  have k766:c 53 = 2 → c 33 ≠ 1 → c 27 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k308 hu a0
   let p1:=nn (fun hu=>k49 hu a1 p0)
   let p2:=fun hu=>k150 hu p1
   let p3:=fun hu=>k681 hu
   let p4:=fun hu=>k203 hu a2
   let p5:=nn (fun hu=>k18 hu p3 p4)
   let p6:=fun hu=>k198 p5 hu
   let p7:=fun hu=>k215 hu a0
   let p8:=nn (fun hu=>k21 p6 hu p7)
   let p9:=fun hu=>k142 hu p8
   let p10:=fun hu=>k204 p5 hu
   let p11:=fun hu=>k276 a2 hu
   let p12:=nn (fun hu=>k645 hu p11)
   let p13:=fun hu=>k282 hu p12
   let p14:=nn (fun hu=>k38 p10 p13 hu)
   let p15:=fun hu=>k149 hu p14
   k9 p2 p9 p15
  have k767:c 48 = 1 → c 34 ≠ 1 → c 43 ≠ 1 → c 2 ≠ 0 → c 53 ≠ 2 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k274 a5 hu
   let p1:=fun hu=>k358 a0 hu
   let p2:=fun hu=>k279 a5 hu
   let p3:=nn (fun hu=>k91 hu p1 p2)
   let p4:=fun hu=>k333 hu p3
   let p5:=fun hu=>k37 hu a5
   let p6:=nn (fun hu=>k596 p0 p4 hu a2 a1 a3 p5)
   let p7:=fun hu=>k226 p6 hu
   let p8:=nn (fun hu=>k76 hu a2 p7)
   let p9:=fun hu=>k339 p8 hu
   let p10:=nn (fun hu=>k95 p9 hu a4)
   let p11:=fun hu=>k190 hu p10
   let p12:=nn (fun hu=>k592 p6 hu a2)
   let p13:=fun hu=>k185 hu p12
   let p14:=nn (fun hu=>k15 hu p11 p13)
   let p15:=fun hu=>k186 p14 hu
   let p16:=fun hu=>k355 a0 hu
   let p17:=fun hu=>k208 hu a0
   let p18:=fun hu=>k203 hu a5
   let p19:=nn (fun hu=>k18 hu p17 p18)
   let p20:=fun hu=>k198 p19 hu
   let p21:=fun hu=>k214 hu p10
   let p22:=nn (fun hu=>k21 p20 p21 hu)
   let p23:=fun hu=>k212 p22 hu
   k88 p15 p16 p23
  have k768:c 34 ≠ 1 → c 49 ≠ 0 → c 44 ≠ 2 → c 42 ≠ 0 → c 48 ≠ 1 → c 2 ≠ 0 → c 53 = 1 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k274 a7 hu
   let p1:=nn (fun hu=>k53 hu a0 p0)
   let p2:=fun hu=>k309 p1 hu
   let p3:=fun hu=>k340 hu a6
   let p4:=fun hu=>k37 hu a7
   let p5:=nn (fun hu=>k596 p0 a3 hu p3 a0 a5 p4)
   let p6:=nn (fun hu=>k592 p5 hu p3)
   let p7:=fun hu=>k190 hu a6
   let p8:=nn (fun hu=>k504 p6 p7 hu)
   let p9:=fun hu=>k287 p8 hu
   let p10:=fun hu=>k655 hu p9 a1 a4
   let p11:=fun hu=>k671 a1 hu
   let p12:=fun hu=>k203 hu a7
   let p13:=nn (fun hu=>k18 hu p11 p12)
   let p14:=fun hu=>k207 p13 hu
   let p15:=nn (fun hu=>k86 p14 a4 hu)
   let p16:=fun hu=>k237 hu p15
   let p17:=nn (fun hu=>k27 p10 hu p16)
   let p18:=nn (fun hu=>k464 p17 p9 hu)
   let p19:=fun hu=>k127 hu p18
   let p20:=nn (fun hu=>k640 p19 hu)
   let p21:=fun hu=>k130 p20 hu
   let p22:=fun hu=>k279 a7 hu
   let p23:=fun hu=>k589 hu p10 p22 a2 p9 a4
   let p24:=fun hu=>k580 hu p17 p21 p23 p10 p9
   let p25:=fun hu=>k294 hu p1
   let p26:=nn (fun hu=>k45 p25 p23 hu)
   let p27:=fun hu=>k299 p26 hu
   let p28:=nn (fun hu=>k68 p24 hu p27)
   let p29:=fun hu=>k322 hu p28
   let p30:=fun hu=>k307 hu a6
   let p31:=fun hu=>k572 p24 p21 a5 p30 hu
   k60 p2 p29 p31
  have k769:c 47 = 2 → c 32 ≠ 1 → c 34 ≠ 0 → c 49 ≠ 0 → c 19 ≠ 2 → c 48 ≠ 1 → c 2 = 1 → c 2 ≠ 0 → c 53 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k122 a6 hu
   let p1:=fun hu=>k353 a0 hu
   let p2:=nn (fun hu=>k647 hu p1)
   let p3:=fun hu=>k227 hu p2
   let p4:=fun hu=>k125 a6 hu
   let p5:=fun hu=>k338 hu a0
   let p6:=nn (fun hu=>k76 hu p4 p5)
   let p7:=fun hu=>k224 hu p6
   let p8:=nn (fun hu=>k661 p3 a2 a6 p7 p5 hu)
   let p9:=fun hu=>k320 p8 hu
   let p10:=nn (fun hu=>k63 hu p0 p9)
   let p11:=fun hu=>k312 hu p10
   let p12:=fun hu=>k190 hu a8
   let p13:=nn (fun hu=>k504 a0 p12 hu)
   let p14:=fun hu=>k287 p13 hu
   let p15:=fun hu=>k655 hu p14 a3 a5
   let p16:=nn (fun hu=>k27 p15 hu a4)
   let p17:=nn (fun hu=>k464 p16 p14 hu)
   let p18:=fun hu=>k127 hu p17
   let p19:=nn (fun hu=>k640 p18 hu)
   let p20:=fun hu=>k130 p19 hu
   let p21:=fun hu=>k323 p8 hu
   let p22:=nn (fun hu=>k487 hu p11 p20 p21)
   k580 p22 p16 p20 a1 p15 p14
  have k770:c 49 ≠ 0 → c 44 ≠ 2 → c 30 ≠ 2 → c 42 ≠ 0 → c 48 ≠ 1 → c 2 = 1 → c 2 ≠ 0 → c 53 = 1 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k671 a0 hu
   let p1:=fun hu=>k203 hu a8
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k198 p2 hu
   let p4:=fun hu=>k214 hu a7
   let p5:=nn (fun hu=>k21 p3 p4 hu)
   let p6:=fun hu=>k212 p5 hu
   let p7:=nn (fun hu=>k88 a0 hu p6)
   let p8:=nn (fun hu=>k768 hu a0 a1 a3 a4 a6 a7 a8)
   let p9:=fun hu=>k295 hu p8
   let p10:=fun hu=>k54 hu p8
   let p11:=fun hu=>k207 p2 hu
   let p12:=nn (fun hu=>k86 p11 a4 hu)
   let p13:=fun hu=>k237 hu p12
   let p14:=fun hu=>k769 hu p9 p10 a0 p13 a4 a5 a6 a7
   let p15:=nn (fun hu=>k551 hu p7 p14)
   let p16:=fun hu=>k197 hu p15
   let p17:=nn (fun hu=>k642 hu p16)
   let p18:=fun hu=>k133 hu p17
   let p19:=fun hu=>k523 hu a2 p18
   let p20:=fun hu=>k310 p8 hu
   let p21:=fun hu=>k274 a8 hu
   let p22:=fun hu=>k37 hu a8
   let p23:=fun hu=>k566 hu a3 p21 p22
   let p24:=fun hu=>k125 a5 hu
   let p25:=fun hu=>k592 hu p14 p24
   let p26:=nn (fun hu=>k601 p23 p25 hu p24 a6)
   let p27:=fun hu=>k102 p26 hu
   let p28:=fun hu=>k116 a5 hu
   let p29:=nn (fun hu=>k23 p27 p28 hu)
   let p30:=fun hu=>k221 p29 hu
   let p31:=nn (fun hu=>k60 hu p20 p30)
   let p32:=fun hu=>k321 p31 hu
   let p33:=fun hu=>k434 hu p9 a2 p32
   let p34:=nn (fun hu=>k11 p19 p33 hu)
   let p35:=fun hu=>k122 a5 hu
   let p36:=nn (fun hu=>k435 p34 p32 p30 hu p35)
   let p37:=fun hu=>k266 hu p36
   let p38:=fun hu=>k303 hu p36
   let p39:=fun hu=>k276 a8 hu
   let p40:=nn (fun hu=>k645 hu p39)
   let p41:=fun hu=>k282 hu p40
   let p42:=fun hu=>k143 hu p5
   let p43:=fun hu=>k530 hu p41 p42
   let p44:=fun hu=>k557 hu p38 p43 p42
   let p45:=fun hu=>k161 p34 hu
   let p46:=nn (fun hu=>k68 p32 hu p45)
   let p47:=fun hu=>k316 hu p46
   let p48:=fun hu=>k155 p34 hu
   let p49:=fun hu=>k467 hu p47 p48
   k34 p37 p44 p49
  have k771:c 42 ≠ 0 → c 42 ≠ 1 → c 48 ≠ 1 → c 2 = 1 → c 2 ≠ 0 → c 53 = 1 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k72 a0 a1 hu)
   let p1:=fun hu=>k293 hu p0
   let p2:=fun hu=>k332 p0 hu
   let p3:=nn (fun hu=>k770 hu p2 p1 a0 a2 a3 a4 a5 a6)
   let p4:=fun hu=>k548 hu p3 a2
   let p5:=fun hu=>k523 hu p1 p4
   let p6:=fun hu=>k274 a6 hu
   let p7:=fun hu=>k186 hu p3
   let p8:=fun hu=>k190 hu a5
   let p9:=nn (fun hu=>k15 p7 p8 hu)
   let p10:=fun hu=>k185 p9 hu
   let p11:=fun hu=>k125 a3 hu
   let p12:=fun hu=>k592 hu p10 p11
   let p13:=fun hu=>k37 hu a6
   let p14:=nn (fun hu=>k596 p6 a0 p12 p11 hu a4 p13)
   let p15:=fun hu=>k295 hu p14
   let p16:=fun hu=>k310 p14 hu
   let p17:=fun hu=>k566 hu a0 p6 p13
   let p18:=nn (fun hu=>k601 p17 p12 hu p11 a4)
   let p19:=fun hu=>k102 p18 hu
   let p20:=fun hu=>k116 a3 hu
   let p21:=nn (fun hu=>k23 p19 p20 hu)
   let p22:=fun hu=>k221 p21 hu
   let p23:=nn (fun hu=>k60 hu p16 p22)
   let p24:=fun hu=>k321 p23 hu
   let p25:=fun hu=>k434 hu p15 p1 p24
   let p26:=nn (fun hu=>k11 p5 p25 hu)
   let p27:=fun hu=>k122 a3 hu
   let p28:=nn (fun hu=>k435 p26 p24 p22 hu p27)
   let p29:=fun hu=>k266 hu p28
   let p30:=fun hu=>k303 hu p28
   let p31:=fun hu=>k276 a6 hu
   let p32:=nn (fun hu=>k645 hu p31)
   let p33:=fun hu=>k282 hu p32
   let p34:=fun hu=>k681 hu
   let p35:=fun hu=>k203 hu a6
   let p36:=nn (fun hu=>k18 hu p34 p35)
   let p37:=fun hu=>k198 p36 hu
   let p38:=fun hu=>k214 hu a5
   let p39:=nn (fun hu=>k21 p37 p38 hu)
   let p40:=fun hu=>k143 hu p39
   let p41:=fun hu=>k530 hu p33 p40
   let p42:=fun hu=>k557 hu p30 p41 p40
   let p43:=fun hu=>k161 p26 hu
   let p44:=nn (fun hu=>k68 p24 hu p43)
   let p45:=fun hu=>k316 hu p44
   let p46:=fun hu=>k155 p26 hu
   let p47:=fun hu=>k467 hu p45 p46
   k34 p29 p42 p47
  have k772:c 46 = 0 → c 25 ≠ 2 → c 26 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k266 hu a0
   let p1:=fun hu=>k303 hu a0
   let p2:=fun hu=>k557 hu p1 a2 a3
   k34 p0 p2 a1
  have k773:c 17 ≠ 2 → c 0 ≠ 1 → c 18 ≠ 2 → c 2 ≠ 0 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k567 hu a4 a3 a0
   let p1:=fun hu=>k439 hu a1 a0
   k25 p0 p1 a2
  have k774:c 48 ≠ 1 → c 27 = 2 → c 25 = 2 → c 7 = 0 → c 7 ≠ 2 → c 35 = 0 → c 2 = 1 → c 47 ≠ 2 → c 32 ≠ 1 → c 2 ≠ 0 → c 53 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k125 a6 hu
   let p1:=fun hu=>k96 hu a10
   let p2:=fun hu=>k762 a5 a0 hu a8 a2 a1
   let p3:=nn (fun hu=>k660 a7 p0 p1 hu p2)
   let p4:=fun hu=>k197 hu p3
   let p5:=nn (fun hu=>k642 hu p4)
   let p6:=fun hu=>k133 hu p5
   let p7:=nn (fun hu=>k523 a3 hu p6)
   let p8:=fun hu=>k290 p7 hu
   let p9:=nn (fun hu=>k45 hu a8 p8)
   let p10:=fun hu=>k159 a3 hu
   let p11:=fun hu=>k432 hu a4 p3
   let p12:=nn (fun hu=>k771 p11 hu a0 a6 a9 a10 a1)
   let p13:=fun hu=>k334 p12 hu
   let p14:=nn (fun hu=>k498 a1 p13 hu)
   let p15:=fun hu=>k331 p12 hu
   let p16:=nn (fun hu=>k606 p14 p15 hu)
   let p17:=fun hu=>k260 p16 hu
   let p18:=fun hu=>k233 hu p12
   let p19:=nn (fun hu=>k764 hu a4 p10 p11 p17 p18)
   k300 p9 p19
  have k775:c 27 = 2 → c 25 = 2 → c 7 = 0 → c 7 ≠ 2 → c 35 = 0 → c 41 ≠ 0 → c 2 = 1 → c 47 ≠ 2 → c 32 ≠ 1 → c 2 ≠ 0 → c 53 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k241 hu a4
   let p1:=nn (fun hu=>k774 hu a0 a1 a2 a3 a4 a6 a7 a8 a9 a10)
   let p2:=fun hu=>k245 hu p1
   let p3:=nn (fun hu=>k29 p0 p2 hu)
   let p4:=fun hu=>k240 p3 hu
   let p5:=nn (fun hu=>k45 hu a8 p4)
   let p6:=fun hu=>k358 p1 hu
   let p7:=fun hu=>k279 a0 hu
   let p8:=nn (fun hu=>k91 hu p6 p7)
   let p9:=fun hu=>k333 hu p8
   let p10:=nn (fun hu=>k498 a0 p6 hu)
   let p11:=fun hu=>k344 hu p10
   let p12:=fun hu=>k236 hu p1
   let p13:=nn (fun hu=>k764 hu a3 a5 p9 p11 p12)
   k300 p5 p13
  have k776:c 33 = 0 → c 41 = 1 → c 47 ≠ 2 → c 34 = 1 → c 2 ≠ 0 → c 53 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k160 hu a1
   let p1:=fun hu=>k69 hu a1
   let p2:=fun hu=>k108 hu a3
   let p3:=fun hu=>k340 hu a5
   let p4:=fun hu=>k592 hu a2 p3
   let p5:=nn (fun hu=>k773 hu p2 p4 a4 p3)
   let p6:=fun hu=>k221 p5 hu
   let p7:=fun hu=>k303 a0 hu
   let p8:=fun hu=>k117 hu p5
   let p9:=nn (fun hu=>k4 a4 hu p8)
   let p10:=fun hu=>k122 p9 hu
   let p11:=fun hu=>k435 hu p1 p6 p7 p10
   let p12:=nn (fun hu=>k11 hu p0 p11)
   let p13:=fun hu=>k96 hu a5
   let p14:=fun hu=>k190 hu a5
   let p15:=fun hu=>k214 hu a5
   let p16:=fun hu=>k51 a0 hu
   let p17:=fun hu=>k679 p1 hu
   let p18:=nn (fun hu=>k425 a1 hu p6 p7 p10)
   let p19:=fun hu=>k316 hu a1
   let p20:=nn (fun hu=>k410 p18 p19 hu)
   let p21:=fun hu=>k71 a1 hu
   let p22:=nn (fun hu=>k487 p1 hu p11 p21)
   let p23:=fun hu=>k295 hu a3
   let p24:=fun hu=>k775 hu p20 p12 p11 p22 p1 p9 a2 p23 a4 a5
   let p25:=fun hu=>k394 hu p17 p24
   let p26:=fun hu=>k721 hu p14 p15 p13 p16 p25
   let p27:=nn (fun hu=>k660 a2 p3 p13 hu p26)
   let p28:=fun hu=>k432 hu p11 p27
   let p29:=fun hu=>k273 hu a3
   let p30:=nn (fun hu=>k36 hu p29 p24)
   let p31:=fun hu=>k277 p30 hu
   let p32:=fun hu=>k197 hu p27
   let p33:=nn (fun hu=>k642 hu p32)
   let p34:=fun hu=>k133 hu p33
   let p35:=fun hu=>k231 hu p27
   let p36:=fun hu=>k329 p27 hu
   let p37:=nn (fun hu=>k88 p26 hu p36)
   let p38:=fun hu=>k355 hu p37
   let p39:=fun hu=>k522 hu p28 p31 p34 p35 p38
   k523 p12 p39 p34
  have k777:c 27 = 0 → c 48 ≠ 1 → c 7 ≠ 2 → c 41 ≠ 0 → c 47 ≠ 2 → c 32 ≠ 1 → c 53 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k277 a0 hu
   let p1:=fun hu=>k340 hu a6
   let p2:=fun hu=>k96 hu a6
   let p3:=fun hu=>k201 hu a0
   let p4:=fun hu=>k676 a2 hu
   let p5:=nn (fun hu=>k18 p3 p4 hu)
   let p6:=fun hu=>k200 p5 hu
   let p7:=fun hu=>k440 hu p3 a1 p6
   let p8:=nn (fun hu=>k660 a4 p1 p2 hu p7)
   let p9:=fun hu=>k667 hu p0 p8 a1
   let p10:=fun hu=>k434 hu a5 p9 a3
   let p11:=nn (fun hu=>k11 hu p10 a2)
   let p12:=fun hu=>k197 hu p8
   let p13:=nn (fun hu=>k642 hu p12)
   let p14:=fun hu=>k133 hu p13
   k523 p11 p9 p14
  have k778:c 48 ≠ 1 → c 7 ≠ 2 → c 25 = 2 → c 35 = 0 → c 47 ≠ 2 → c 34 = 1 → c 2 ≠ 0 → c 53 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k295 hu a5
   let p1:=fun hu=>k315 a3 hu
   let p2:=fun hu=>k777 hu a0 a1 p1 a4 p0 a7
   let p3:=fun hu=>k273 hu a5
   let p4:=nn (fun hu=>k36 p2 p3 hu)
   let p5:=fun hu=>k108 hu a5
   let p6:=fun hu=>k340 hu a7
   let p7:=fun hu=>k592 hu a4 p6
   let p8:=nn (fun hu=>k773 hu p5 p7 a6 p6)
   let p9:=fun hu=>k117 hu p8
   let p10:=nn (fun hu=>k4 a6 hu p9)
   let p11:=fun hu=>k774 a0 p4 a2 hu a1 a3 p10 a4 p0 a6 a7
   let p12:=nn (fun hu=>k11 p11 hu a1)
   let p13:=nn (fun hu=>k434 p12 p0 hu p1)
   let p14:=fun hu=>k290 p13 hu
   let p15:=nn (fun hu=>k45 hu p0 p14)
   let p16:=fun hu=>k300 p15 hu
   let p17:=fun hu=>k96 hu a7
   let p18:=fun hu=>k762 a3 a0 hu p0 a2 p4
   let p19:=nn (fun hu=>k660 a4 p6 p17 hu p18)
   let p20:=fun hu=>k432 hu a1 p19
   let p21:=nn (fun hu=>k667 p13 hu p19 a0)
   let p22:=fun hu=>k92 p21 hu
   let p23:=nn (fun hu=>k498 p4 p22 hu)
   let p24:=nn (fun hu=>k771 p20 hu a0 p10 a6 a7 p4)
   let p25:=fun hu=>k331 p24 hu
   let p26:=nn (fun hu=>k606 p23 p25 hu)
   let p27:=fun hu=>k260 p26 hu
   let p28:=fun hu=>k233 hu p24
   k764 p16 a1 p1 p20 p27 p28
  have k779:c 27 = 2 → c 44 ≠ 0 → c 50 ≠ 1 → c 19 ≠ 1 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k279 a0 hu
   let p1:=nn (fun hu=>k91 hu a2 p0)
   let p2:=fun hu=>k333 hu p1
   let p3:=nn (fun hu=>k498 a0 a2 hu)
   let p4:=fun hu=>k344 hu p3
   k764 a1 a4 a5 p2 p4 a3
  have k780:c 25 = 2 → c 35 ≠ 1 → c 47 ≠ 2 → c 34 = 1 → c 2 ≠ 0 → c 53 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k340 hu a5
   let p1:=fun hu=>k96 hu a5
   let p2:=fun hu=>k214 hu a5
   let p3:=fun hu=>k273 hu a3
   let p4:=fun hu=>k295 hu a3
   let p5:=fun hu=>k265 a0 hu
   let p6:=nn (fun hu=>k57 hu a1 p5)
   let p7:=fun hu=>k241 hu p6
   let p8:=nn (fun hu=>k467 a0 a1 hu)
   let p9:=fun hu=>k155 hu p8
   let p10:=nn (fun hu=>k778 hu p9 a0 p6 a2 a3 a4 a5)
   let p11:=fun hu=>k245 hu p10
   let p12:=nn (fun hu=>k29 p7 p11 hu)
   let p13:=fun hu=>k240 p12 hu
   let p14:=nn (fun hu=>k45 hu p4 p13)
   let p15:=fun hu=>k300 p14 hu
   let p16:=fun hu=>k358 p10 hu
   let p17:=fun hu=>k236 hu p10
   let p18:=fun hu=>k315 p6 hu
   let p19:=fun hu=>k779 hu p15 p16 p17 p9 p18
   let p20:=nn (fun hu=>k36 hu p3 p19)
   let p21:=fun hu=>k201 hu p20
   let p22:=fun hu=>k680 p4 hu
   let p23:=nn (fun hu=>k18 p21 p22 hu)
   let p24:=fun hu=>k200 p23 hu
   let p25:=nn (fun hu=>k21 hu p2 p24)
   let p26:=fun hu=>k210 p25 hu
   let p27:=nn (fun hu=>k660 a2 p0 p1 hu p26)
   let p28:=fun hu=>k355 p10 hu
   let p29:=nn (fun hu=>k88 p26 p28 hu)
   k329 p27 p29
  have k781:c 35 ≠ 1 → c 47 ≠ 2 → c 34 = 1 → c 2 ≠ 0 → c 53 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k295 hu a2
   let p1:=fun hu=>k680 p0 hu
   let p2:=fun hu=>k780 hu a0 a1 a2 a3 a4
   let p3:=fun hu=>k410 hu a0 p2
   let p4:=fun hu=>k310 a2 hu
   let p5:=fun hu=>k108 hu a2
   let p6:=fun hu=>k340 hu a4
   let p7:=fun hu=>k592 hu a1 p6
   let p8:=nn (fun hu=>k773 hu p5 p7 a3 p6)
   let p9:=fun hu=>k221 p8 hu
   let p10:=nn (fun hu=>k60 hu p4 p9)
   let p11:=fun hu=>k318 p10 hu
   let p12:=nn (fun hu=>k396 hu p3 a0 p11 p9)
   let p13:=fun hu=>k117 hu p8
   let p14:=nn (fun hu=>k4 a3 hu p13)
   let p15:=fun hu=>k122 p14 hu
   let p16:=nn (fun hu=>k425 p12 p3 p9 hu p15)
   let p17:=fun hu=>k776 hu p12 a1 a2 a3 a4
   let p18:=fun hu=>k307 hu a4
   let p19:=nn (fun hu=>k49 p17 p18 hu)
   let p20:=fun hu=>k152 hu p19
   let p21:=nn (fun hu=>k772 p16 p2 hu p20)
   let p22:=fun hu=>k145 hu p21
   let p23:=nn (fun hu=>k9 hu p22 p20)
   let p24:=fun hu=>k141 p23 hu
   let p25:=fun hu=>k214 hu a4
   let p26:=nn (fun hu=>k21 p24 p25 hu)
   let p27:=fun hu=>k200 hu p26
   let p28:=nn (fun hu=>k18 hu p1 p27)
   let p29:=fun hu=>k273 hu a2
   let p30:=nn (fun hu=>k530 p21 hu p20)
   let p31:=fun hu=>k282 p30 hu
   let p32:=nn (fun hu=>k645 p31 hu)
   let p33:=fun hu=>k276 hu p32
   let p34:=nn (fun hu=>k36 hu p29 p33)
   k201 p28 p34
  have k782:c 47 ≠ 2 → c 27 = 0 → c 32 ≠ 1 → c 53 = 1 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k340 hu a3
   let p1:=fun hu=>k96 hu a3
   let p2:=fun hu=>k214 hu a3
   let p3:=fun hu=>k201 hu a1
   let p4:=fun hu=>k676 a4 hu
   let p5:=nn (fun hu=>k18 p3 p4 hu)
   let p6:=fun hu=>k200 p5 hu
   let p7:=nn (fun hu=>k21 hu p2 p6)
   let p8:=fun hu=>k210 p7 hu
   let p9:=nn (fun hu=>k660 a0 p0 p1 hu p8)
   let p10:=nn (fun hu=>k777 a1 hu a4 a5 a0 a2 a3)
   let p11:=fun hu=>k355 p10 hu
   let p12:=nn (fun hu=>k88 p8 p11 hu)
   k329 p9 p12
  have k783:c 34 = 1 → c 53 = 1 → c 27 ≠ 2 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k310 a0 hu
   let p1:=fun hu=>k340 hu a1
   let p2:=fun hu=>k273 hu a0
   let p3:=nn (fun hu=>k36 hu p2 a2)
   let p4:=fun hu=>k295 hu a0
   let p5:=nn (fun hu=>k782 hu p3 p4 a1 a3 a4)
   let p6:=fun hu=>k338 hu p5
   let p7:=nn (fun hu=>k76 hu p1 p6)
   let p8:=fun hu=>k124 hu p7
   let p9:=fun hu=>k307 hu a1
   let p10:=fun hu=>k572 a4 a3 p8 p9 hu
   let p11:=nn (fun hu=>k60 hu p0 p10)
   let p12:=fun hu=>k318 p11 hu
   let p13:=fun hu=>k353 p5 hu
   let p14:=nn (fun hu=>k647 hu p13)
   let p15:=fun hu=>k227 hu p14
   let p16:=fun hu=>k54 hu a0
   let p17:=fun hu=>k224 hu p7
   let p18:=fun hu=>k661 p15 p16 hu p17 p6 p10
   let p19:=fun hu=>k676 a3 hu
   let p20:=fun hu=>k394 hu p19 a2
   let p21:=nn (fun hu=>k4 p8 p18 hu)
   let p22:=fun hu=>k120 p21 hu
   let p23:=fun hu=>k401 hu p12 p18 p20 p22
   let p24:=nn (fun hu=>k418 hu p23 a4 a3)
   k444 p24 p23 p12 p18 p22
  have k784:c 47 = 2 → c 53 = 1 → c 27 ≠ 2 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k783 hu a1 a2 a3 a4
   let p1:=fun hu=>k726 a3 hu
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k294 hu p2
   let p4:=fun hu=>k309 p2 hu
   let p5:=fun hu=>k340 hu a1
   let p6:=fun hu=>k338 hu a0
   let p7:=nn (fun hu=>k76 hu p5 p6)
   let p8:=fun hu=>k124 hu p7
   let p9:=fun hu=>k307 hu a1
   let p10:=fun hu=>k572 a4 a3 p8 p9 hu
   let p11:=nn (fun hu=>k60 p4 hu p10)
   let p12:=fun hu=>k322 p11 hu
   let p13:=nn (fun hu=>k68 a4 p12 hu)
   let p14:=fun hu=>k299 hu p13
   let p15:=nn (fun hu=>k45 p3 hu p14)
   let p16:=fun hu=>k301 p15 hu
   let p17:=fun hu=>k96 hu a1
   let p18:=fun hu=>k98 a1 hu
   let p19:=fun hu=>k185 hu a0
   let p20:=fun hu=>k190 hu a1
   let p21:=nn (fun hu=>k504 a0 p20 hu)
   let p22:=fun hu=>k42 hu p21
   let p23:=nn (fun hu=>k753 p17 hu p18 p19 p22)
   let p24:=fun hu=>k223 p23 hu
   let p25:=nn (fun hu=>k643 hu p24)
   let p26:=fun hu=>k105 hu p25
   let p27:=nn (fun hu=>k380 p2 p26 hu)
   let p28:=fun hu=>k260 p27 hu
   let p29:=nn (fun hu=>k79 hu p16 p28)
   let p30:=fun hu=>k220 hu p11
   let p31:=fun hu=>k218 hu p23
   let p32:=nn (fun hu=>k23 hu p30 p31)
   let p33:=fun hu=>k353 a0 hu
   let p34:=nn (fun hu=>k647 hu p33)
   let p35:=fun hu=>k227 hu p34
   let p36:=fun hu=>k521 p32 p35 a2 hu
   let p37:=nn (fun hu=>k648 hu p36)
   let p38:=fun hu=>k350 hu p37
   let p39:=fun hu=>k272 hu p2
   let p40:=nn (fun hu=>k36 p39 hu a2)
   let p41:=fun hu=>k280 p40 hu
   let p42:=nn (fun hu=>k646 p41 hu)
   let p43:=fun hu=>k349 hu p42
   let p44:=nn (fun hu=>k82 hu p38 p43)
   k342 p29 p44
  have k785:c 16 = 0 → c 42 ≠ 0 → c 49 ≠ 2 → c 47 ≠ 2 → c 27 = 1 → c 43 ≠ 1 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=nn (fun hu=>k88 p0 hu a2)
   let p2:=fun hu=>k355 hu p1
   let p3:=fun hu=>k198 hu a0
   let p4:=fun hu=>k202 hu a4
   let p5:=nn (fun hu=>k18 p3 p4 hu)
   let p6:=fun hu=>k209 p5 hu
   let p7:=nn (fun hu=>k86 hu p2 p6)
   let p8:=fun hu=>k235 hu p7
   let p9:=nn (fun hu=>k660 a3 a5 a6 hu p0)
   let p10:=fun hu=>k231 hu p9
   let p11:=nn (fun hu=>k27 p8 hu p10)
   let p12:=nn (fun hu=>k430 a4 p3 p2 hu)
   let p13:=fun hu=>k335 hu p12
   let p14:=nn (fun hu=>k72 a1 hu p13)
   k233 p11 p14
  have k786:c 6 = 0 → c 33 ≠ 1 → c 28 ≠ 2 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k49 p0 a1 hu)
   let p2:=fun hu=>k10 a0 hu
   let p3:=nn (fun hu=>k708 p1 hu p2 a2)
   let p4:=fun hu=>k266 hu p3
   let p5:=fun hu=>k695 hu p2 p0 a2
   let p6:=nn (fun hu=>k418 hu p5 a4 a3)
   let p7:=fun hu=>k264 hu p6
   k34 p4 p7 p5
  have k787:c 53 = 1 → c 27 ≠ 2 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 hu a0
   let p1:=fun hu=>k307 hu a0
   let p2:=fun hu=>k676 a2 hu
   let p3:=fun hu=>k394 hu p2 a1
   let p4:=fun hu=>k786 hu p1 p3 a2 a3
   let p5:=fun hu=>k691 hu p4 p3
   let p6:=nn (fun hu=>k21 hu p0 p5)
   let p7:=fun hu=>k784 hu a0 a1 a2 a3
   let p8:=fun hu=>k340 hu a0
   let p9:=fun hu=>k96 hu a0
   let p10:=fun hu=>k210 p6 hu
   let p11:=nn (fun hu=>k660 p7 p8 p9 hu p10)
   let p12:=fun hu=>k432 hu a2 p11
   let p13:=fun hu=>k329 p11 hu
   let p14:=fun hu=>k783 hu a0 a1 a2 a3
   let p15:=fun hu=>k726 a2 hu
   let p16:=nn (fun hu=>k53 hu p14 p15)
   let p17:=fun hu=>k272 hu p16
   let p18:=nn (fun hu=>k36 p17 hu a1)
   k785 p6 p12 p13 p7 p18 p8 p9
  have k788:c 53 ≠ 0 → c 43 ≠ 1 → c 47 ≠ 2 → c 33 ≠ 1 → c 16 ≠ 2 → c 27 ≠ 2 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k693 hu a2 a1 a0
   let p1:=nn (fun hu=>k21 hu p0 a4)
   let p2:=fun hu=>k210 p1 hu
   let p3:=nn (fun hu=>k660 a2 a1 a0 hu p2)
   let p4:=fun hu=>k432 hu a6 p3
   let p5:=fun hu=>k329 p3 hu
   let p6:=fun hu=>k785 p1 p4 p5 a2 hu a1 a0
   let p7:=nn (fun hu=>k36 hu p6 a5)
   let p8:=fun hu=>k277 p7 hu
   let p9:=fun hu=>k197 hu p3
   let p10:=nn (fun hu=>k642 hu p9)
   let p11:=fun hu=>k133 hu p10
   let p12:=fun hu=>k231 hu p3
   let p13:=nn (fun hu=>k88 p2 hu p5)
   let p14:=fun hu=>k355 hu p13
   let p15:=fun hu=>k522 hu p4 p8 p11 p12 p14
   let p16:=fun hu=>k523 hu p15 p11
   let p17:=nn (fun hu=>k11 p16 hu a6)
   let p18:=fun hu=>k726 a6 hu
   let p19:=fun hu=>k592 hu a2 a1
   let p20:=fun hu=>k787 hu a5 a6 a7
   let p21:=nn (fun hu=>k95 a0 p20 hu)
   let p22:=fun hu=>k308 hu p21
   let p23:=nn (fun hu=>k49 hu a3 p22)
   let p24:=fun hu=>k118 hu p23
   let p25:=nn (fun hu=>k596 p18 p4 p19 a1 hu p24 p6)
   let p26:=fun hu=>k295 hu p25
   k434 p17 p26 p15 a7
  have k789:c 53 = 0 → c 6 ≠ 0 → c 33 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k213 hu a0
   let p1:=nn (fun hu=>k21 p0 hu a3)
   let p2:=fun hu=>k142 hu p1
   let p3:=fun hu=>k306 hu a0
   let p4:=nn (fun hu=>k49 p3 a2 hu)
   let p5:=fun hu=>k152 hu p4
   k9 a1 p2 p5
  have k790:c 43 = 1 → c 45 ≠ 1 → c 33 = 0 → c 43 ≠ 2 → c 33 ≠ 2 → c 6 ≠ 0 → c 27 ≠ 2 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k225 hu a0
   let p1:=fun hu=>k474 hu a5 a7 p0 a3 a4
   let p2:=fun hu=>k118 hu a2
   let p3:=fun hu=>k50 a2 hu
   let p4:=fun hu=>k572 a8 a7 p2 p3 hu
   let p5:=nn (fun hu=>k60 p1 hu p4)
   let p6:=fun hu=>k310 hu p5
   let p7:=fun hu=>k726 a7 hu
   let p8:=nn (fun hu=>k53 hu p6 p7)
   let p9:=fun hu=>k294 hu p8
   let p10:=fun hu=>k125 hu a0
   let p11:=nn (fun hu=>k570 a7 a2 p10 a8 hu)
   let p12:=fun hu=>k299 hu p11
   let p13:=nn (fun hu=>k45 p9 hu p12)
   let p14:=fun hu=>k301 p13 hu
   let p15:=nn (fun hu=>k457 a7 a5 p10 a8 hu a4)
   let p16:=nn (fun hu=>k476 p15 p6 p0 hu)
   let p17:=fun hu=>k260 p16 hu
   let p18:=nn (fun hu=>k79 hu p14 p17)
   let p19:=fun hu=>k342 p18 hu
   let p20:=fun hu=>k272 hu p8
   let p21:=nn (fun hu=>k36 p20 hu a6)
   let p22:=fun hu=>k280 p21 hu
   let p23:=nn (fun hu=>k646 p22 hu)
   let p24:=fun hu=>k349 hu p23
   k82 p19 a1 p24
  have k791:c 33 ≠ 1 → c 16 ≠ 2 → c 27 ≠ 2 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k676 a3 hu
   let p1:=fun hu=>k394 hu p0 a2
   let p2:=fun hu=>k786 hu a0 p1 a3 a4
   let p3:=fun hu=>k789 hu p2 a0 a1
   let p4:=fun hu=>k787 hu a2 a3 a4
   let p5:=nn (fun hu=>k95 p3 p4 hu)
   let p6:=fun hu=>k501 p5 hu
   let p7:=nn (fun hu=>k648 hu p6)
   let p8:=fun hu=>k350 hu p7
   let p9:=fun hu=>k308 hu p5
   let p10:=nn (fun hu=>k49 hu a0 p9)
   let p11:=fun hu=>k341 hu p5
   let p12:=fun hu=>k790 hu p8 p10 p11 p9 p2 a2 a3 a4
   let p13:=nn (fun hu=>k788 p3 p12 hu a0 a1 a2 a3 a4)
   let p14:=fun hu=>k353 p13 hu
   let p15:=nn (fun hu=>k647 hu p14)
   let p16:=fun hu=>k227 hu p15
   let p17:=fun hu=>k474 hu p2 a3 p16 p11 p9
   let p18:=fun hu=>k118 hu p10
   let p19:=fun hu=>k572 a4 a3 p18 a0 hu
   let p20:=nn (fun hu=>k60 p17 hu p19)
   let p21:=fun hu=>k310 hu p20
   let p22:=fun hu=>k726 a3 hu
   let p23:=nn (fun hu=>k53 hu p21 p22)
   let p24:=fun hu=>k294 hu p23
   let p25:=fun hu=>k322 p20 hu
   let p26:=nn (fun hu=>k68 a4 p25 hu)
   let p27:=fun hu=>k299 hu p26
   let p28:=nn (fun hu=>k45 p24 hu p27)
   let p29:=fun hu=>k301 p28 hu
   let p30:=nn (fun hu=>k76 hu p12 p11)
   let p31:=fun hu=>k224 hu p30
   let p32:=nn (fun hu=>k25 p31 p16 hu)
   let p33:=fun hu=>k223 p32 hu
   let p34:=nn (fun hu=>k643 hu p33)
   let p35:=fun hu=>k105 hu p34
   let p36:=nn (fun hu=>k380 p23 p35 hu)
   let p37:=fun hu=>k260 p36 hu
   let p38:=nn (fun hu=>k79 hu p29 p37)
   let p39:=fun hu=>k342 p38 hu
   let p40:=fun hu=>k272 hu p23
   let p41:=nn (fun hu=>k36 p40 hu a2)
   let p42:=fun hu=>k280 p41 hu
   let p43:=nn (fun hu=>k646 p42 hu)
   let p44:=fun hu=>k349 hu p43
   k82 p39 p8 p44
  have k792:c 18 ≠ 1 → c 44 ≠ 1 → c 34 ≠ 1 → c 17 = 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k476 a3 a2 a0 hu)
   let p1:=fun hu=>k260 p0 hu
   let p2:=nn (fun hu=>k79 hu a1 p1)
   let p3:=fun hu=>k342 p2 hu
   let p4:=fun hu=>k521 a3 a0 a4 hu
   let p5:=nn (fun hu=>k648 hu p4)
   let p6:=fun hu=>k350 hu p5
   let p7:=nn (fun hu=>k82 p3 p6 hu)
   let p8:=fun hu=>k737 hu
   let p9:=nn (fun hu=>k53 hu a2 p8)
   let p10:=fun hu=>k272 hu p9
   let p11:=nn (fun hu=>k36 p10 hu a4)
   let p12:=fun hu=>k280 p11 hu
   let p13:=nn (fun hu=>k646 p12 hu)
   k349 p7 p13
  have k793:c 33 = 1 → c 27 ≠ 2 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k151 hu a0
   let p1:=fun hu=>k50 hu a0
   let p2:=fun hu=>k676 a2 hu
   let p3:=fun hu=>k394 hu p2 a1
   let p4:=fun hu=>k695 hu p0 p1 p3
   let p5:=nn (fun hu=>k418 hu p4 a3 a2)
   let p6:=fun hu=>k119 hu a0
   let p7:=fun hu=>k52 a0 hu
   let p8:=nn (fun hu=>k444 p5 p4 hu p6 p7)
   let p9:=fun hu=>k318 hu p8
   let p10:=fun hu=>k58 hu p5
   let p11:=nn (fun hu=>k487 a3 p10 a2 hu)
   let p12:=fun hu=>k323 hu p11
   let p13:=nn (fun hu=>k60 p9 hu p12)
   let p14:=fun hu=>k310 hu p13
   let p15:=fun hu=>k726 a2 hu
   let p16:=nn (fun hu=>k53 hu p14 p15)
   let p17:=fun hu=>k255 hu p16
   let p18:=fun hu=>k294 hu p16
   let p19:=fun hu=>k299 hu p11
   let p20:=nn (fun hu=>k45 p18 hu p19)
   let p21:=fun hu=>k301 p20 hu
   let p22:=nn (fun hu=>k417 p8 a3 a2 hu p6)
   let p23:=nn (fun hu=>k792 hu p21 p14 p22 a1)
   let p24:=fun hu=>k24 p22 hu
   let p25:=nn (fun hu=>k439 p23 hu p24)
   let p26:=fun hu=>k100 p25 hu
   let p27:=nn (fun hu=>k641 p26 hu)
   let p28:=fun hu=>k193 p27 hu
   let p29:=nn (fun hu=>k33 p17 hu p28)
   let p30:=fun hu=>k227 p23 hu
   let p31:=nn (fun hu=>k647 p30 hu)
   let p32:=fun hu=>k225 p23 hu
   let p33:=fun hu=>k121 hu p8
   let p34:=nn (fun hu=>k4 p33 p6 hu)
   let p35:=fun hu=>k126 p34 hu
   let p36:=nn (fun hu=>k76 hu p32 p35)
   let p37:=fun hu=>k339 p36 hu
   let p38:=fun hu=>k307 a0 hu
   let p39:=nn (fun hu=>k95 p37 p38 hu)
   let p40:=fun hu=>k470 p31 p39 hu
   let p41:=nn (fun hu=>k648 hu p40)
   k261 p29 p41
  have k794:c 27 ≠ 2 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k793 hu a0 a1 a2
   let p1:=nn (fun hu=>k791 p0 hu a0 a1 a2)
   let p2:=fun hu=>k676 a1 hu
   let p3:=fun hu=>k394 hu p2 a0
   let p4:=fun hu=>k786 hu p0 p3 a1 a2
   k691 p1 p4 p3
  have k795:c 18 = 1 → c 34 ≠ 1 → c 49 ≠ 2 → c 50 ≠ 2 → c 27 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k726 a5 hu
   let p1:=fun hu=>k222 a0 hu
   let p2:=nn (fun hu=>k643 p1 hu)
   let p3:=fun hu=>k106 hu p2
   let p4:=nn (fun hu=>k593 p0 p3 hu a1 a4)
   let p5:=fun hu=>k432 p4 a5 hu
   let p6:=fun hu=>k227 a0 hu
   let p7:=nn (fun hu=>k647 p6 hu)
   let p8:=fun hu=>k353 hu p7
   let p9:=fun hu=>k551 p5 hu p8
   let p10:=nn (fun hu=>k88 hu p9 a2)
   let p11:=fun hu=>k232 hu p4
   let p12:=fun hu=>k333 p4 hu
   let p13:=nn (fun hu=>k91 p12 hu a3)
   let p14:=fun hu=>k358 hu p13
   k455 p10 p5 p11 p14
  have k796:c 0 = 1 → c 16 = 2 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k726 a2 hu
   let p1:=nn (fun hu=>k794 hu a2 a3)
   let p2:=fun hu=>k37 hu p1
   let p3:=fun hu=>k558 a0 hu p0 p2
   let p4:=nn (fun hu=>k566 a0 hu p0 p2)
   let p5:=fun hu=>k232 hu p4
   let p6:=fun hu=>k333 p4 hu
   let p7:=fun hu=>k279 p1 hu
   let p8:=nn (fun hu=>k91 p6 hu p7)
   let p9:=fun hu=>k358 hu p8
   let p10:=fun hu=>k455 hu p3 p5 p9
   let p11:=fun hu=>k22 hu a1
   let p12:=fun hu=>k582 hu p10 p3 p11
   let p13:=fun hu=>k105 a0 hu
   let p14:=nn (fun hu=>k643 p13 hu)
   let p15:=fun hu=>k223 hu p14
   let p16:=fun hu=>k215 a1 hu
   let p17:=fun hu=>k374 hu p3
   let p18:=nn (fun hu=>k753 p12 p15 p16 hu p17)
   let p19:=fun hu=>k182 p18 hu
   let p20:=fun hu=>k212 a1 hu
   let p21:=nn (fun hu=>k88 p10 hu p20)
   let p22:=fun hu=>k328 hu p21
   k511 p3 p19 p22
  have k797:c 53 = 0 → c 43 ≠ 2 → c 2 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 hu a0
   let p1:=nn (fun hu=>k76 p0 hu a1)
   let p2:=fun hu=>k125 hu p1
   let p3:=fun hu=>k306 hu a0
   let p4:=nn (fun hu=>k49 p3 a3 hu)
   let p5:=fun hu=>k120 hu p4
   k4 a2 p2 p5
  have k798:c 32 = 1 → c 17 ≠ 2 → c 44 ≠ 2 → c 18 ≠ 1 → c 34 ≠ 1 → c 33 ≠ 1 → c 53 ≠ 2 → c 27 = 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k301 a0 hu
   let p1:=nn (fun hu=>k79 hu p0 a2)
   let p2:=fun hu=>k330 hu p1
   let p3:=fun hu=>k274 a7 hu
   let p4:=nn (fun hu=>k53 hu a4 p3)
   let p5:=fun hu=>k309 p4 hu
   let p6:=fun hu=>k298 a0 hu
   let p7:=nn (fun hu=>k68 a8 p6 hu)
   let p8:=fun hu=>k323 hu p7
   let p9:=nn (fun hu=>k60 p5 hu p8)
   let p10:=fun hu=>k220 hu p9
   let p11:=nn (fun hu=>k23 hu p10 a1)
   let p12:=fun hu=>k216 p11 hu
   let p13:=nn (fun hu=>k25 p12 a3 hu)
   let p14:=fun hu=>k226 p13 hu
   let p15:=fun hu=>k115 hu p11
   let p16:=fun hu=>k797 hu p14 p15 a5
   let p17:=nn (fun hu=>k95 p16 hu a6)
   let p18:=fun hu=>k340 hu p17
   let p19:=fun hu=>k767 hu a4 p18 p15 a6 a7
   let p20:=nn (fun hu=>k768 a4 hu a2 p2 p19 p15 p17 a7)
   let p21:=fun hu=>k186 hu p20
   let p22:=fun hu=>k190 hu p17
   let p23:=nn (fun hu=>k592 p13 hu p18)
   let p24:=fun hu=>k185 hu p23
   k15 p21 p22 p24
  have k799:c 34 ≠ 1 → c 33 ≠ 1 → c 16 = 2 → c 7 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k726 a3 hu
   let p1:=nn (fun hu=>k53 hu a0 p0)
   let p2:=fun hu=>k309 p1 hu
   let p3:=fun hu=>k294 hu p1
   let p4:=fun hu=>k107 hu p1
   let p5:=fun hu=>k796 hu a2 a3 a4
   let p6:=nn (fun hu=>k2 p4 p5 hu)
   let p7:=fun hu=>k104 p6 hu
   let p8:=nn (fun hu=>k380 p1 p5 hu)
   let p9:=fun hu=>k260 p8 hu
   let p10:=fun hu=>k212 a2 hu
   let p11:=nn (fun hu=>k794 hu a3 a4)
   let p12:=fun hu=>k279 p11 hu
   let p13:=fun hu=>k37 hu p11
   let p14:=fun hu=>k795 hu a0 p10 p12 p13 a3
   let p15:=fun hu=>k215 a2 hu
   let p16:=fun hu=>k798 hu p7 p9 p14 a0 a1 p15 p11 a4
   let p17:=nn (fun hu=>k45 p3 p16 hu)
   let p18:=fun hu=>k299 p17 hu
   let p19:=nn (fun hu=>k68 a4 hu p18)
   let p20:=fun hu=>k322 hu p19
   let p21:=nn (fun hu=>k60 p2 p20 hu)
   let p22:=nn (fun hu=>k572 a4 a3 hu a1 p21)
   let p23:=fun hu=>k124 p22 hu
   let p24:=fun hu=>k290 hu p17
   let p25:=fun hu=>k434 hu p16 p24 a4
   let p26:=nn (fun hu=>k11 hu p25 a3)
   let p27:=nn (fun hu=>k523 p26 p24 hu)
   let p28:=nn (fun hu=>k487 a4 hu a3 p18)
   let p29:=fun hu=>k241 hu p28
   let p30:=fun hu=>k240 hu p17
   let p31:=nn (fun hu=>k29 p29 hu p30)
   let p32:=fun hu=>k245 p31 hu
   let p33:=fun hu=>k548 p27 hu p32
   let p34:=fun hu=>k133 p27 hu
   let p35:=nn (fun hu=>k642 p34 hu)
   let p36:=fun hu=>k197 p35 hu
   let p37:=fun hu=>k22 hu a2
   let p38:=fun hu=>k582 hu p33 p36 p37
   let p39:=nn (fun hu=>k95 p38 hu p15)
   let p40:=fun hu=>k340 hu p39
   let p41:=nn (fun hu=>k88 p33 hu p10)
   let p42:=nn (fun hu=>k551 p36 p41 hu)
   let p43:=fun hu=>k338 hu p42
   k76 p23 p40 p43
  have k800:c 30 = 2 → c 32 ≠ 1 → c 41 ≠ 0 → c 48 ≠ 1 → c 40 = 2 → c 27 = 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=nn (fun hu=>k45 hu a1 p0)
   let p2:=fun hu=>k300 p1 hu
   let p3:=nn (fun hu=>k667 a0 hu a4 a3)
   let p4:=fun hu=>k92 p3 hu
   let p5:=fun hu=>k432 hu a6 a4
   let p6:=fun hu=>k293 a0 hu
   let p7:=nn (fun hu=>k72 p5 hu p6)
   let p8:=fun hu=>k233 hu p7
   k779 a5 p2 p4 p8 a6 a2
  have k801:c 41 ≠ 0 → c 48 ≠ 1 → c 40 = 2 → c 16 = 2 → c 27 = 2 → c 7 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k799 hu a6 a3 a5 a0)
   let p1:=fun hu=>k295 hu p0
   let p2:=fun hu=>k800 hu p1 a0 a1 a2 a4 a5
   let p3:=fun hu=>k197 hu a2
   let p4:=nn (fun hu=>k642 hu p3)
   let p5:=fun hu=>k133 hu p4
   let p6:=fun hu=>k523 hu p2 p5
   let p7:=fun hu=>k434 hu p1 p2 a0
   k11 p6 p7 a5
  have k802:c 39 ≠ 2 → c 35 ≠ 0 → c 28 ≠ 1 → c 2 = 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k121 a3 hu
   let p1:=nn (fun hu=>k63 p0 hu a0)
   let p2:=fun hu=>k313 hu p1
   let p3:=nn (fun hu=>k554 a4 hu a3 a0 a2)
   let p4:=fun hu=>k265 p3 hu
   k57 a1 p2 p4
  have k803:c 49 ≠ 0 → c 27 = 2 → c 7 ≠ 2 → c 2 = 0 → c 53 = 1 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k274 a1 hu
   let p1:=fun hu=>k124 a3 hu
   let p2:=fun hu=>k340 hu a4
   let p3:=nn (fun hu=>k76 p1 p2 hu)
   let p4:=fun hu=>k338 p3 hu
   let p5:=nn (fun hu=>k660 p4 p2 a5 hu a0)
   let p6:=fun hu=>k432 hu a2 p5
   let p7:=fun hu=>k671 a0 hu
   let p8:=fun hu=>k203 hu a1
   let p9:=nn (fun hu=>k18 hu p7 p8)
   let p10:=fun hu=>k198 p9 hu
   let p11:=fun hu=>k214 hu a4
   let p12:=nn (fun hu=>k21 p10 p11 hu)
   let p13:=fun hu=>k212 p12 hu
   let p14:=nn (fun hu=>k88 a0 hu p13)
   let p15:=fun hu=>k355 hu p14
   let p16:=fun hu=>k307 hu a4
   let p17:=nn (fun hu=>k801 hu p15 p5 p12 a1 a2 p16)
   let p18:=fun hu=>k321 hu p17
   let p19:=fun hu=>k315 hu p17
   let p20:=fun hu=>k276 a1 hu
   let p21:=nn (fun hu=>k645 hu p20)
   let p22:=fun hu=>k282 hu p21
   let p23:=nn (fun hu=>k802 hu p19 p22 a3 p16)
   let p24:=fun hu=>k320 hu p23
   let p25:=nn (fun hu=>k60 p18 hu p24)
   let p26:=fun hu=>k310 hu p25
   let p27:=fun hu=>k37 hu a1
   let p28:=nn (fun hu=>k593 p0 hu p6 p26 p27)
   let p29:=fun hu=>k115 a3 hu
   let p30:=fun hu=>k220 hu p25
   let p31:=nn (fun hu=>k23 p29 p30 hu)
   k104 p28 p31
  have k804:c 27 = 2 → c 7 ≠ 2 → c 37 = 1 → c 2 = 0 → c 53 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k96 hu a4
   let p1:=nn (fun hu=>k803 hu a0 a1 a3 a4 p0)
   let p2:=fun hu=>k274 a0 hu
   let p3:=fun hu=>k115 a3 hu
   let p4:=fun hu=>k220 hu a2
   let p5:=nn (fun hu=>k23 p3 p4 hu)
   let p6:=fun hu=>k104 hu p5
   let p7:=fun hu=>k310 hu a2
   let p8:=fun hu=>k37 hu a0
   let p9:=nn (fun hu=>k593 p2 p6 hu p7 p8)
   let p10:=fun hu=>k432 p9 a1 hu
   let p11:=fun hu=>k232 hu p9
   let p12:=nn (fun hu=>k455 p1 p10 p11 hu)
   let p13:=fun hu=>k333 p9 hu
   let p14:=fun hu=>k279 a0 hu
   let p15:=nn (fun hu=>k91 p13 hu p14)
   k358 p12 p15
  have k805:c 7 ≠ 2 → c 37 = 1 → c 2 = 0 → c 53 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 hu a3
   let p1:=fun hu=>k804 hu a0 a1 a2 a3
   let p2:=fun hu=>k310 hu a1
   let p3:=fun hu=>k5 a2 hu
   let p4:=fun hu=>k124 a2 hu
   let p5:=fun hu=>k118 a2 hu
   let p6:=fun hu=>k726 a0 hu
   let p7:=nn (fun hu=>k53 hu p2 p6)
   let p8:=fun hu=>k255 hu p7
   let p9:=fun hu=>k107 hu p7
   let p10:=fun hu=>k115 a2 hu
   let p11:=fun hu=>k220 hu a1
   let p12:=nn (fun hu=>k23 p10 p11 hu)
   let p13:=fun hu=>k104 hu p12
   let p14:=nn (fun hu=>k2 p9 hu p13)
   let p15:=fun hu=>k100 p14 hu
   let p16:=nn (fun hu=>k641 p15 hu)
   let p17:=fun hu=>k193 p16 hu
   let p18:=nn (fun hu=>k33 p8 hu p17)
   let p19:=fun hu=>k261 p18 hu
   let p20:=nn (fun hu=>k648 p19 hu)
   let p21:=nn (fun hu=>k756 p1 p2 p3 p4 p5 p20 hu)
   let p22:=fun hu=>k10 hu p21
   let p23:=fun hu=>k676 a0 hu
   let p24:=fun hu=>k394 hu p23 p1
   let p25:=fun hu=>k691 hu p22 p24
   let p26:=nn (fun hu=>k21 hu p0 p25)
   let p27:=fun hu=>k340 hu a3
   let p28:=nn (fun hu=>k76 p4 p27 hu)
   let p29:=fun hu=>k338 p28 hu
   let p30:=fun hu=>k96 hu a3
   let p31:=fun hu=>k210 p26 hu
   let p32:=nn (fun hu=>k660 p29 p27 p30 hu p31)
   let p33:=fun hu=>k432 hu a0 p32
   let p34:=fun hu=>k329 p32 hu
   let p35:=fun hu=>k272 hu p7
   let p36:=nn (fun hu=>k36 p35 hu p1)
   k785 p26 p33 p34 p29 p36 p27 p30
  have k806:c 42 = 0 → c 30 ≠ 2 → c 24 ≠ 2 → c 34 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu a0
   let p1:=nn (fun hu=>k43 p0 hu a1)
   let p2:=fun hu=>k330 a0 hu
   let p3:=nn (fun hu=>k422 a3 hu p2 a2)
   k289 p1 p3
  have k807:c 37 = 1 → c 2 = 0 → c 53 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k124 a1 hu
   let p1:=fun hu=>k340 hu a2
   let p2:=nn (fun hu=>k76 p0 p1 hu)
   let p3:=fun hu=>k338 p2 hu
   let p4:=fun hu=>k96 hu a2
   let p5:=fun hu=>k214 hu a2
   let p6:=fun hu=>k310 hu a0
   let p7:=fun hu=>k737 hu
   let p8:=nn (fun hu=>k53 hu p6 p7)
   let p9:=fun hu=>k107 hu p8
   let p10:=fun hu=>k115 a1 hu
   let p11:=fun hu=>k220 hu a0
   let p12:=nn (fun hu=>k23 p10 p11 hu)
   let p13:=fun hu=>k104 hu p12
   let p14:=nn (fun hu=>k2 p9 hu p13)
   let p15:=nn (fun hu=>k805 hu a0 a1 a2)
   let p16:=fun hu=>k158 p15 hu
   let p17:=fun hu=>k100 p14 hu
   let p18:=nn (fun hu=>k641 p17 hu)
   let p19:=fun hu=>k193 p18 hu
   let p20:=fun hu=>k806 hu p16 p19 p8
   let p21:=nn (fun hu=>k566 p14 p20 p7 hu)
   let p22:=fun hu=>k37 p21 hu
   let p23:=fun hu=>k5 a1 hu
   let p24:=fun hu=>k118 a1 hu
   let p25:=fun hu=>k255 hu p8
   let p26:=nn (fun hu=>k33 p25 hu p19)
   let p27:=fun hu=>k261 p26 hu
   let p28:=nn (fun hu=>k648 p27 hu)
   let p29:=nn (fun hu=>k756 p22 p6 p23 p0 p24 p28 hu)
   let p30:=fun hu=>k10 hu p29
   let p31:=fun hu=>k681 hu
   let p32:=fun hu=>k394 hu p31 p22
   let p33:=fun hu=>k691 hu p30 p32
   let p34:=nn (fun hu=>k21 hu p5 p33)
   let p35:=fun hu=>k210 p34 hu
   let p36:=nn (fun hu=>k660 p3 p1 p4 hu p35)
   let p37:=nn (fun hu=>k785 p34 p20 hu p3 p21 p1 p4)
   k329 p36 p37
  have k808:c 2 = 0 → c 53 = 1 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k321 hu a2
   let p1:=fun hu=>k807 hu a0 a1
   let p2:=nn (fun hu=>k60 p0 p1 hu)
   let p3:=fun hu=>k320 p2 hu
   let p4:=fun hu=>k315 hu a2
   let p5:=fun hu=>k307 hu a1
   let p6:=nn (fun hu=>k802 p3 p4 hu a0 p5)
   let p7:=fun hu=>k282 p6 hu
   let p8:=nn (fun hu=>k645 p7 hu)
   let p9:=fun hu=>k276 hu p8
   let p10:=fun hu=>k681 hu
   let p11:=fun hu=>k148 hu p6
   let p12:=fun hu=>k118 a0 hu
   let p13:=nn (fun hu=>k49 p12 p5 hu)
   let p14:=fun hu=>k152 hu p13
   let p15:=nn (fun hu=>k9 hu p11 p14)
   let p16:=fun hu=>k141 p15 hu
   let p17:=fun hu=>k214 hu a1
   let p18:=nn (fun hu=>k21 p16 p17 hu)
   let p19:=fun hu=>k200 hu p18
   let p20:=nn (fun hu=>k18 hu p10 p19)
   let p21:=fun hu=>k201 p20 hu
   let p22:=nn (fun hu=>k36 p21 hu p9)
   let p23:=fun hu=>k273 p22 hu
   let p24:=fun hu=>k5 a0 hu
   let p25:=fun hu=>k124 a0 hu
   let p26:=fun hu=>k756 p9 p23 p24 p25 p12 hu p11
   let p27:=nn (fun hu=>k648 hu p26)
   let p28:=fun hu=>k350 hu p27
   let p29:=fun hu=>k280 p22 hu
   let p30:=nn (fun hu=>k646 p29 hu)
   let p31:=fun hu=>k349 hu p30
   let p32:=nn (fun hu=>k82 hu p28 p31)
   let p33:=fun hu=>k342 hu p32
   let p34:=fun hu=>k115 a0 hu
   let p35:=nn (fun hu=>k449 p2 p34 p23 p24 hu)
   let p36:=fun hu=>k260 p35 hu
   let p37:=nn (fun hu=>k79 p33 hu p36)
   let p38:=fun hu=>k301 hu p37
   let p39:=fun hu=>k345 p32 hu
   let p40:=fun hu=>k278 p22 hu
   let p41:=nn (fun hu=>k91 p39 p40 hu)
   let p42:=fun hu=>k335 hu p41
   let p43:=fun hu=>k414 hu p33 p38 p42
   let p44:=fun hu=>k207 p20 hu
   let p45:=fun hu=>k359 hu p41
   let p46:=nn (fun hu=>k86 p44 hu p45)
   let p47:=fun hu=>k236 hu p46
   let p48:=fun hu=>k397 hu p43 p47 p42
   let p49:=fun hu=>k331 hu p37
   let p50:=nn (fun hu=>k72 hu p49 p42)
   let p51:=fun hu=>k232 hu p50
   let p52:=fun hu=>k432 p50 p48 hu
   k488 a2 p48 p33 p38 p51 p52
  have k809:c 6 = 0 → c 28 ≠ 2 → c 2 ≠ 0 → c 33 ≠ 1 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k49 p0 a3 hu)
   let p2:=fun hu=>k10 a0 hu
   let p3:=nn (fun hu=>k708 p1 hu p2 a1)
   let p4:=fun hu=>k266 hu p3
   let p5:=fun hu=>k695 hu p2 p0 a1
   let p6:=nn (fun hu=>k34 p4 hu p5)
   let p7:=fun hu=>k324 hu p3
   let p8:=fun hu=>k120 hu p1
   let p9:=nn (fun hu=>k4 a2 hu p8)
   let p10:=fun hu=>k122 p9 hu
   let p11:=nn (fun hu=>k63 p7 p10 hu)
   let p12:=fun hu=>k320 hu p11
   k400 p6 a4 p7 p12
  have k810:c 24 = 2 → c 37 = 2 → c 42 = 0 → c 16 = 0 → c 0 ≠ 0 → c 2 ≠ 0 → c 43 ≠ 1 → c 33 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k323 a1 hu
   let p1:=fun hu=>k320 a1 hu
   let p2:=fun hu=>k333 a2 hu
   let p3:=fun hu=>k198 hu a3
   let p4:=fun hu=>k330 a2 hu
   let p5:=fun hu=>k260 a0 hu
   let p6:=nn (fun hu=>k79 p4 hu p5)
   let p7:=fun hu=>k301 hu p6
   let p8:=fun hu=>k193 hu a0
   let p9:=nn (fun hu=>k641 hu p8)
   let p10:=fun hu=>k100 hu p9
   let p11:=nn (fun hu=>k601 p10 hu a4 a6 a5)
   let p12:=fun hu=>k588 a1 hu
   let p13:=nn (fun hu=>k18 p3 p12 hu)
   let p14:=fun hu=>k203 p13 hu
   let p15:=nn (fun hu=>k512 hu p0 p1 p2 p3 p4 p7 p11 a5 p14 a8)
   let p16:=fun hu=>k503 a3 hu p11 a8
   k571 p15 a2 p7 p16
  have k811:c 24 ≠ 2 → c 42 = 0 → c 49 ≠ 0 → c 34 = 0 → c 53 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k96 hu a4
   let p1:=nn (fun hu=>k380 a3 hu a0)
   let p2:=fun hu=>k105 p1 hu
   let p3:=nn (fun hu=>k643 p2 hu)
   let p4:=fun hu=>k223 hu p3
   let p5:=fun hu=>k98 a4 hu
   let p6:=fun hu=>k340 hu a4
   let p7:=nn (fun hu=>k806 a1 hu a0 a3)
   let p8:=fun hu=>k158 hu p7
   let p9:=fun hu=>k432 a1 p8 hu
   let p10:=nn (fun hu=>k660 hu p6 p0 p9 a2)
   let p11:=fun hu=>k185 hu p10
   let p12:=fun hu=>k374 hu p9
   k753 p0 p4 p5 p11 p12
  have k812:c 42 = 0 → c 16 = 0 → c 34 = 0 → c 53 = 1 → c 41 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k232 hu a0
   let p1:=fun hu=>k330 a0 hu
   let p2:=fun hu=>k210 a1 hu
   let p3:=nn (fun hu=>k811 hu a0 p2 a2 a3)
   let p4:=fun hu=>k260 p3 hu
   let p5:=nn (fun hu=>k79 p1 hu p4)
   let p6:=fun hu=>k301 hu p5
   let p7:=fun hu=>k193 hu p3
   let p8:=nn (fun hu=>k641 hu p7)
   let p9:=fun hu=>k100 hu p8
   let p10:=fun hu=>k107 hu a2
   let p11:=fun hu=>k340 hu a3
   let p12:=fun hu=>k808 hu a3 a4
   let p13:=nn (fun hu=>k601 p9 hu p10 p11 p12)
   let p14:=fun hu=>k98 a3 hu
   let p15:=fun hu=>k503 a1 hu p13 p14
   let p16:=fun hu=>k571 hu a0 p6 p15
   let p17:=fun hu=>k580 a4 hu p16 p6 p0 p15
   let p18:=fun hu=>k74 a0 hu
   let p19:=nn (fun hu=>k388 a4 p1 p6 hu p18)
   let p20:=fun hu=>k137 p19 hu
   k27 p0 p17 p20
  have k813:c 24 = 2 → c 42 ≠ 0 → c 45 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 a0 hu
   let p1:=nn (fun hu=>k648 hu p0)
   let p2:=fun hu=>k350 hu p1
   let p3:=nn (fun hu=>k82 hu p2 a2)
   let p4:=fun hu=>k342 hu p3
   let p5:=fun hu=>k260 a0 hu
   let p6:=nn (fun hu=>k79 p4 hu p5)
   let p7:=fun hu=>k331 hu p6
   let p8:=fun hu=>k345 p3 hu
   let p9:=nn (fun hu=>k91 p8 a3 hu)
   let p10:=fun hu=>k335 hu p9
   k72 a1 p7 p10
  have k814:c 40 ≠ 2 → c 18 ≠ 2 → c 49 ≠ 0 → c 53 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k96 hu a3
   let p1:=fun hu=>k98 a3 hu
   let p2:=fun hu=>k374 hu a0
   let p3:=nn (fun hu=>k753 p0 a1 p1 hu p2)
   let p4:=fun hu=>k340 hu a3
   let p5:=nn (fun hu=>k660 hu p4 p0 a0 a2)
   k185 p3 p5
  have k815:c 27 = 1 → c 34 = 0 → c 53 = 1 → c 41 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 hu a2
   let p1:=fun hu=>k202 hu a0
   let p2:=fun hu=>k37 a0 hu
   let p3:=fun hu=>k394 hu p1 p2
   let p4:=fun hu=>k808 hu a2 a3
   let p5:=fun hu=>k307 hu a2
   let p6:=fun hu=>k69 a3 hu
   let p7:=fun hu=>k809 hu p3 p4 p5 p6
   let p8:=fun hu=>k691 hu p7 p3
   let p9:=nn (fun hu=>k21 hu p0 p8)
   let p10:=fun hu=>k812 hu p9 a1 a2 a3
   let p11:=fun hu=>k280 a0 hu
   let p12:=nn (fun hu=>k646 p11 hu)
   let p13:=fun hu=>k349 hu p12
   let p14:=fun hu=>k278 a0 hu
   let p15:=fun hu=>k813 hu p10 p13 p14
   let p16:=nn (fun hu=>k380 a1 hu p15)
   let p17:=fun hu=>k105 p16 hu
   let p18:=nn (fun hu=>k643 p17 hu)
   let p19:=fun hu=>k223 hu p18
   let p20:=fun hu=>k210 p9 hu
   let p21:=nn (fun hu=>k814 hu p19 p20 a2)
   let p22:=fun hu=>k329 p21 hu
   let p23:=fun hu=>k190 hu a2
   let p24:=fun hu=>k287 hu p21
   let p25:=fun hu=>k504 hu p23 p24
   let p26:=fun hu=>k340 hu a2
   let p27:=fun hu=>k96 hu a2
   k785 p9 p10 p22 p25 a0 p26 p27
  have k816:c 40 = 2 → c 27 ≠ 1 → c 0 ≠ 0 → c 2 ≠ 0 → c 43 ≠ 1 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k287 hu a0
   let p1:=fun hu=>k504 hu a5 p0
   let p2:=fun hu=>k592 hu p1 a4
   let p3:=nn (fun hu=>k601 hu p2 a2 a4 a3)
   let p4:=fun hu=>k737 hu
   k558 p3 a0 p4 a1
  have k817:c 18 = 2 → c 34 ≠ 1 → c 53 = 1 → c 41 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k190 hu a2
   let p1:=fun hu=>k340 hu a2
   let p2:=nn (fun hu=>k592 a0 hu p1)
   let p3:=fun hu=>k185 hu p2
   let p4:=nn (fun hu=>k15 hu p0 p3)
   let p5:=fun hu=>k186 p4 hu
   let p6:=fun hu=>k737 hu
   let p7:=nn (fun hu=>k53 hu a1 p6)
   let p8:=fun hu=>k223 a0 hu
   let p9:=nn (fun hu=>k643 hu p8)
   let p10:=fun hu=>k105 hu p9
   let p11:=nn (fun hu=>k380 p7 p10 hu)
   let p12:=fun hu=>k260 p11 hu
   let p13:=fun hu=>k808 hu a2 a3
   let p14:=fun hu=>k98 a2 hu
   let p15:=fun hu=>k272 hu p7
   let p16:=fun hu=>k815 hu p7 a2 a3
   let p17:=nn (fun hu=>k36 p15 p16 hu)
   let p18:=fun hu=>k767 hu a1 p1 p13 p14 p17
   let p19:=nn (fun hu=>k768 a1 p5 p12 hu p18 p13 a2 p17)
   let p20:=fun hu=>k330 p19 hu
   let p21:=fun hu=>k232 hu p19
   let p22:=fun hu=>k279 p17 hu
   let p23:=fun hu=>k107 hu p7
   let p24:=fun hu=>k816 hu p16 p23 p13 p1 p0
   let p25:=fun hu=>k589 hu p21 p22 p12 p24 p18
   let p26:=nn (fun hu=>k488 a3 hu p20 p25 p21 p24)
   k571 p26 p19 p25 p24
  have k818:c 34 ≠ 1 → c 53 = 1 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k737 hu
   let p1:=nn (fun hu=>k53 hu a0 p0)
   let p2:=fun hu=>k815 hu p1 a1 a2
   let p3:=fun hu=>k107 hu p1
   let p4:=fun hu=>k808 hu a1 a2
   let p5:=fun hu=>k340 hu a1
   let p6:=fun hu=>k190 hu a1
   let p7:=fun hu=>k816 hu p2 p3 p4 p5 p6
   let p8:=fun hu=>k817 hu a0 a1 a2
   let p9:=nn (fun hu=>k814 p7 p8 hu a1)
   let p10:=nn (fun hu=>k601 hu p8 p3 p5 p4)
   let p11:=nn (fun hu=>k566 p10 hu p0 p2)
   let p12:=fun hu=>k232 hu p11
   let p13:=fun hu=>k98 a1 hu
   let p14:=fun hu=>k272 hu p1
   let p15:=nn (fun hu=>k36 p14 p2 hu)
   let p16:=fun hu=>k767 hu a0 p5 p4 p13 p15
   k455 p9 p7 p12 p16
  have k819:c 42 = 0 → c 53 = 1 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k321 hu a2
   let p1:=nn (fun hu=>k818 hu a1 a2)
   let p2:=fun hu=>k310 p1 hu
   let p3:=nn (fun hu=>k60 p0 p2 hu)
   let p4:=fun hu=>k221 hu p3
   let p5:=fun hu=>k108 hu p1
   let p6:=fun hu=>k808 hu a1 a2
   let p7:=fun hu=>k340 hu a1
   let p8:=nn (fun hu=>k773 p4 p5 hu p6 p7)
   let p9:=nn (fun hu=>k592 p8 hu p7)
   let p10:=fun hu=>k190 hu a1
   let p11:=fun hu=>k232 hu a0
   let p12:=fun hu=>k330 a0 hu
   let p13:=fun hu=>k295 hu p1
   let p14:=fun hu=>k74 a0 hu
   let p15:=nn (fun hu=>k388 a2 p12 p13 hu p14)
   let p16:=fun hu=>k137 p15 hu
   let p17:=nn (fun hu=>k27 p11 hu p16)
   let p18:=fun hu=>k8 hu p15
   let p19:=nn (fun hu=>k464 p17 hu p18)
   let p20:=fun hu=>k287 hu p19
   k504 p9 p10 p20
  have k820:c 7 ≠ 2 → c 19 ≠ 0 → c 53 = 1 → c 41 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k676 a0 hu
   let p1:=fun hu=>k159 hu a3
   let p2:=nn (fun hu=>k11 p1 hu a0)
   let p3:=fun hu=>k157 p2 hu
   let p4:=fun hu=>k297 hu a3
   let p5:=nn (fun hu=>k818 hu a2 a3)
   let p6:=fun hu=>k295 hu p5
   let p7:=nn (fun hu=>k45 p4 p6 hu)
   let p8:=fun hu=>k290 hu p7
   let p9:=nn (fun hu=>k43 hu p3 p8)
   let p10:=fun hu=>k321 hu a3
   let p11:=fun hu=>k310 p5 hu
   let p12:=nn (fun hu=>k60 p10 p11 hu)
   let p13:=fun hu=>k221 hu p12
   let p14:=fun hu=>k108 hu p5
   let p15:=fun hu=>k808 hu a2 a3
   let p16:=fun hu=>k340 hu a2
   let p17:=nn (fun hu=>k773 p13 p14 hu p15 p16)
   let p18:=nn (fun hu=>k592 p17 hu p16)
   let p19:=fun hu=>k190 hu a2
   let p20:=nn (fun hu=>k504 p18 p19 hu)
   let p21:=fun hu=>k287 p20 hu
   let p22:=fun hu=>k273 hu p5
   let p23:=nn (fun hu=>k543 p9 p6 hu a1 p21 p22)
   let p24:=fun hu=>k277 hu p23
   let p25:=nn (fun hu=>k36 p24 p22 hu)
   let p26:=fun hu=>k203 hu p25
   let p27:=nn (fun hu=>k18 hu p0 p26)
   let p28:=fun hu=>k198 p27 hu
   let p29:=fun hu=>k214 hu a2
   let p30:=fun hu=>k185 hu p18
   let p31:=nn (fun hu=>k15 hu p19 p30)
   let p32:=fun hu=>k186 p31 hu
   let p33:=fun hu=>k357 hu p23
   let p34:=fun hu=>k138 hu p9
   let p35:=fun hu=>k464 hu p21 p34
   let p36:=nn (fun hu=>k27 a1 p35 hu)
   let p37:=fun hu=>k237 p36 hu
   let p38:=nn (fun hu=>k86 p33 hu p37)
   let p39:=fun hu=>k355 p38 hu
   let p40:=nn (fun hu=>k88 p32 p39 hu)
   let p41:=fun hu=>k212 hu p40
   k21 p28 p29 p41
  have k821:c 19 ≠ 0 → c 53 = 1 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k818 hu a1 a2)
   let p1:=fun hu=>k273 hu p0
   let p2:=fun hu=>k295 hu p0
   let p3:=nn (fun hu=>k820 hu a0 a1 a2)
   let p4:=fun hu=>k819 hu a1 a2
   let p5:=fun hu=>k321 hu a2
   let p6:=fun hu=>k310 p0 hu
   let p7:=nn (fun hu=>k60 p5 p6 hu)
   let p8:=fun hu=>k221 hu p7
   let p9:=fun hu=>k108 hu p0
   let p10:=fun hu=>k808 hu a1 a2
   let p11:=fun hu=>k340 hu a1
   let p12:=nn (fun hu=>k773 p8 p9 hu p10 p11)
   let p13:=nn (fun hu=>k592 p12 hu p11)
   let p14:=fun hu=>k190 hu a1
   let p15:=nn (fun hu=>k504 p13 p14 hu)
   let p16:=fun hu=>k287 p15 hu
   let p17:=nn (fun hu=>k574 a2 hu p4 p2 a0 p16)
   let p18:=fun hu=>k214 hu a1
   let p19:=fun hu=>k342 p17 hu
   let p20:=fun hu=>k185 hu p13
   let p21:=nn (fun hu=>k15 hu p14 p20)
   let p22:=fun hu=>k186 p21 hu
   let p23:=fun hu=>k130 hu p3
   let p24:=nn (fun hu=>k640 hu p23)
   let p25:=fun hu=>k127 p24 hu
   let p26:=fun hu=>k464 hu p16 p25
   let p27:=nn (fun hu=>k27 a0 p26 hu)
   let p28:=fun hu=>k234 p27 hu
   let p29:=nn (fun hu=>k397 p3 hu p26 p28)
   let p30:=nn (fun hu=>k543 p29 p2 hu a0 p16 p1)
   let p31:=fun hu=>k357 hu p30
   let p32:=fun hu=>k237 p27 hu
   let p33:=nn (fun hu=>k86 p31 hu p32)
   let p34:=fun hu=>k355 p33 hu
   let p35:=nn (fun hu=>k88 p22 p34 hu)
   let p36:=fun hu=>k212 hu p35
   let p37:=fun hu=>k92 p30 hu
   let p38:=fun hu=>k747 p18 hu p19 p35 p36 p22 p37
   k752 p1 p2 p3 p17 p38 p36 p37
  have k822:c 53 = 1 → c 41 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k819 hu a0 a1
   let p1:=nn (fun hu=>k818 hu a0 a1)
   let p2:=fun hu=>k273 hu p1
   let p3:=fun hu=>k214 hu a0
   let p4:=fun hu=>k190 hu a0
   let p5:=fun hu=>k321 hu a1
   let p6:=fun hu=>k310 p1 hu
   let p7:=nn (fun hu=>k60 p5 p6 hu)
   let p8:=fun hu=>k221 hu p7
   let p9:=fun hu=>k108 hu p1
   let p10:=fun hu=>k808 hu a0 a1
   let p11:=fun hu=>k340 hu a0
   let p12:=nn (fun hu=>k773 p8 p9 hu p10 p11)
   let p13:=nn (fun hu=>k592 p12 hu p11)
   let p14:=fun hu=>k185 hu p13
   let p15:=nn (fun hu=>k15 hu p4 p14)
   let p16:=fun hu=>k186 p15 hu
   let p17:=nn (fun hu=>k821 hu a0 a1)
   let p18:=fun hu=>k229 p17 hu
   let p19:=nn (fun hu=>k504 p13 p4 hu)
   let p20:=fun hu=>k287 p19 hu
   let p21:=nn (fun hu=>k67 p18 hu p20)
   let p22:=fun hu=>k328 p21 hu
   let p23:=nn (fun hu=>k88 p16 p22 hu)
   let p24:=fun hu=>k212 hu p23
   let p25:=nn (fun hu=>k21 hu p3 p24)
   let p26:=fun hu=>k198 hu p25
   let p27:=fun hu=>k681 hu
   let p28:=nn (fun hu=>k18 p26 p27 hu)
   let p29:=fun hu=>k203 p28 hu
   let p30:=nn (fun hu=>k36 hu p2 p29)
   let p31:=fun hu=>k277 p30 hu
   let p32:=nn (fun hu=>k655 p17 p20 p16 hu)
   let p33:=fun hu=>k358 p32 hu
   let p34:=nn (fun hu=>k91 p31 p33 hu)
   let p35:=fun hu=>k335 hu p34
   let p36:=nn (fun hu=>k72 p0 hu p35)
   let p37:=fun hu=>k295 hu p1
   let p38:=fun hu=>k536 p34 p2 hu p37
   let p39:=fun hu=>k297 hu a1
   let p40:=nn (fun hu=>k45 p39 p37 hu)
   let p41:=fun hu=>k302 p40 hu
   let p42:=nn (fun hu=>k79 p38 hu p41)
   k331 p36 p42
  have k823:c 27 ≠ 1 → c 27 ≠ 2 → c 16 ≠ 2 → c 50 ≠ 1 → c 48 ≠ 2 → c 32 ≠ 1 → c 7 ≠ 2 → c 49 ≠ 1 → c 41 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k36 hu a0 a1)
   let p1:=fun hu=>k277 p0 hu
   let p2:=fun hu=>k201 hu p0
   let p3:=nn (fun hu=>k527 a6 a7 a4 a2 p1 p2 hu a5 a8)
   let p4:=fun hu=>k536 hu a0 p3 a5
   k91 p1 a3 p4
  have k824:c 27 ≠ 2 → c 49 ≠ 0 → c 32 ≠ 1 → c 7 ≠ 2 → c 19 = 0 → c 40 ≠ 2 → c 41 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k822 hu a6
   let p1:=fun hu=>k229 a4 hu
   let p2:=nn (fun hu=>k67 p1 hu a5)
   let p3:=fun hu=>k328 p2 hu
   let p4:=nn (fun hu=>k88 a1 p3 hu)
   let p5:=fun hu=>k212 hu p4
   let p6:=nn (fun hu=>k655 a4 a5 a1 hu)
   let p7:=fun hu=>k358 p6 hu
   let p8:=fun hu=>k87 p6 hu
   let p9:=nn (fun hu=>k823 hu a0 p5 p7 p8 a2 a3 p3 a6)
   let p10:=fun hu=>k273 p9 hu
   let p11:=fun hu=>k726 a3 hu
   let p12:=nn (fun hu=>k53 hu p10 p11)
   let p13:=fun hu=>k255 hu p12
   let p14:=fun hu=>k232 a4 hu
   let p15:=fun hu=>k280 p9 hu
   let p16:=nn (fun hu=>k646 p15 hu)
   let p17:=fun hu=>k349 hu p16
   let p18:=fun hu=>k813 hu p14 p17 p7
   let p19:=nn (fun hu=>k33 p13 hu p18)
   let p20:=fun hu=>k261 p19 hu
   let p21:=nn (fun hu=>k648 p20 hu)
   let p22:=fun hu=>k501 hu p21
   let p23:=nn (fun hu=>k95 hu p0 p22)
   let p24:=nn (fun hu=>k582 p23 a1 a5 hu)
   let p25:=nn (fun hu=>k757 p10 hu p21 p24)
   let p26:=fun hu=>k119 p25 hu
   let p27:=nn (fun hu=>k789 p23 hu p26 p5)
   let p28:=fun hu=>k671 a1 hu
   let p29:=fun hu=>k394 hu p28 a0
   let p30:=fun hu=>k5 hu p25
   let p31:=fun hu=>k69 a6 hu
   k809 p27 p29 p30 p26 p31
  have k825:c 2 ≠ 0 → c 0 ≠ 1 → c 27 = 2 → c 48 = 1 → c 41 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k321 hu a4
   let p1:=fun hu=>k274 a2 hu
   let p2:=fun hu=>k358 a3 hu
   let p3:=fun hu=>k279 a2 hu
   let p4:=nn (fun hu=>k91 hu p2 p3)
   let p5:=fun hu=>k333 hu p4
   let p6:=fun hu=>k822 hu a4
   let p7:=fun hu=>k315 hu a4
   let p8:=fun hu=>k765 hu a0 p7 a2
   let p9:=fun hu=>k766 hu p8 a2
   let p10:=nn (fun hu=>k95 hu p6 p9)
   let p11:=nn (fun hu=>k797 p10 hu a0 p8)
   let p12:=fun hu=>k226 hu p11
   let p13:=fun hu=>k78 hu p11
   let p14:=fun hu=>k37 hu a2
   let p15:=nn (fun hu=>k596 p1 p5 p12 p13 hu a0 p14)
   let p16:=fun hu=>k310 p15 hu
   let p17:=nn (fun hu=>k773 hu a1 p12 a0 p13)
   let p18:=fun hu=>k221 p17 hu
   k60 p0 p16 p18
  have k826:c 49 ≠ 0 → c 32 ≠ 1 → c 7 ≠ 2 → c 19 = 0 → c 40 ≠ 2 → c 41 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k726 a2 hu
   let p1:=fun hu=>k232 a3 hu
   let p2:=fun hu=>k671 a0 hu
   let p3:=nn (fun hu=>k824 hu a0 a1 a2 a3 a4 a5)
   let p4:=fun hu=>k203 hu p3
   let p5:=nn (fun hu=>k18 hu p2 p4)
   let p6:=fun hu=>k198 p5 hu
   let p7:=fun hu=>k229 a3 hu
   let p8:=nn (fun hu=>k67 p7 hu a4)
   let p9:=fun hu=>k328 p8 hu
   let p10:=nn (fun hu=>k88 a0 p9 hu)
   let p11:=fun hu=>k212 hu p10
   let p12:=nn (fun hu=>k21 p6 hu p11)
   let p13:=fun hu=>k37 hu p3
   let p14:=fun hu=>k566 hu p1 p0 p13
   let p15:=nn (fun hu=>k655 a3 a4 a0 hu)
   let p16:=nn (fun hu=>k825 hu p14 p3 p15 a5)
   let p17:=fun hu=>k5 p16 hu
   let p18:=nn (fun hu=>k758 a5 p12 hu p3 p17)
   let p19:=fun hu=>k310 hu p18
   let p20:=nn (fun hu=>k593 p0 hu p1 p19 p13)
   let p21:=fun hu=>k115 p16 hu
   let p22:=fun hu=>k220 hu p18
   let p23:=nn (fun hu=>k23 p21 p22 hu)
   k104 p20 p23
  have k827:c 39 ≠ 2 → c 2 = 0 → c 27 = 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k276 a2 hu
   let p1:=nn (fun hu=>k645 hu p0)
   let p2:=fun hu=>k282 hu p1
   let p3:=nn (fun hu=>k802 a0 a3 p2 a1 hu)
   let p4:=fun hu=>k651 a0 hu
   let p5:=fun hu=>k203 hu a2
   let p6:=nn (fun hu=>k18 hu p4 p5)
   let p7:=fun hu=>k204 p6 hu
   let p8:=nn (fun hu=>k38 p7 p2 hu)
   let p9:=fun hu=>k149 hu p8
   k505 p3 p9 p2 a3 a0
  have k828:c 2 = 0 → c 27 = 2 → c 42 ≠ 0 → c 41 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k274 a1 hu
   let p1:=fun hu=>k321 hu a3
   let p2:=fun hu=>k315 hu a3
   let p3:=nn (fun hu=>k827 hu a0 a1 p2)
   let p4:=fun hu=>k320 hu p3
   let p5:=nn (fun hu=>k60 p1 hu p4)
   let p6:=fun hu=>k310 hu p5
   let p7:=fun hu=>k37 hu a1
   let p8:=nn (fun hu=>k593 p0 hu a2 p6 p7)
   let p9:=fun hu=>k115 a0 hu
   let p10:=fun hu=>k220 hu p5
   let p11:=nn (fun hu=>k23 p9 p10 hu)
   k104 p8 p11
  have k829:c 27 = 2 → c 42 ≠ 0 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k321 hu a2
   let p1:=fun hu=>k274 a0 hu
   let p2:=fun hu=>k822 hu a2
   let p3:=fun hu=>k828 hu a0 a1 a2
   let p4:=fun hu=>k315 hu a2
   let p5:=fun hu=>k765 hu p3 p4 a0
   let p6:=fun hu=>k766 hu p5 a0
   let p7:=nn (fun hu=>k95 hu p2 p6)
   let p8:=nn (fun hu=>k797 p7 hu p3 p5)
   let p9:=fun hu=>k226 hu p8
   let p10:=fun hu=>k78 hu p8
   let p11:=fun hu=>k37 hu a0
   let p12:=nn (fun hu=>k596 p1 a1 p9 p10 hu p3 p11)
   let p13:=fun hu=>k310 p12 hu
   let p14:=fun hu=>k566 hu a1 p1 p11
   let p15:=nn (fun hu=>k773 hu p14 p9 p3 p10)
   let p16:=fun hu=>k221 p15 hu
   k60 p0 p13 p16
  have k830:c 33 ≠ 1 → c 53 = 0 → c 2 ≠ 0 → c 28 ≠ 2 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k809 hu a3 a2 a0 a4
   let p1:=fun hu=>k691 hu p0 a3
   k789 a1 p0 a0 p1
  have k831:c 34 ≠ 1 → c 2 ≠ 0 → c 42 ≠ 0 → c 41 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k829 hu a2 a3
   let p1:=fun hu=>k822 hu a3
   let p2:=fun hu=>k737 hu
   let p3:=nn (fun hu=>k53 hu a0 p2)
   let p4:=fun hu=>k255 hu p3
   let p5:=fun hu=>k272 hu p3
   let p6:=nn (fun hu=>k36 p5 hu p0)
   let p7:=fun hu=>k280 p6 hu
   let p8:=nn (fun hu=>k646 p7 hu)
   let p9:=fun hu=>k349 hu p8
   let p10:=fun hu=>k278 p6 hu
   let p11:=fun hu=>k813 hu a2 p9 p10
   let p12:=nn (fun hu=>k33 p4 hu p11)
   let p13:=fun hu=>k261 p12 hu
   let p14:=nn (fun hu=>k648 p13 hu)
   let p15:=fun hu=>k501 hu p14
   let p16:=nn (fun hu=>k95 hu p1 p15)
   let p17:=fun hu=>k681 hu
   let p18:=fun hu=>k394 hu p17 p0
   let p19:=fun hu=>k69 a3 hu
   let p20:=nn (fun hu=>k830 hu p16 a1 p18 p19)
   let p21:=fun hu=>k119 hu p20
   let p22:=fun hu=>k339 hu p16
   let p23:=fun hu=>k306 hu p16
   let p24:=fun hu=>k151 hu p20
   k756 p0 a0 p21 p22 p23 p14 p24
  have k832:c 27 ≠ 1 → c 49 = 0 → c 32 ≠ 1 → c 7 ≠ 2 → c 27 ≠ 2 → c 49 ≠ 1 → c 41 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k36 hu a0 a4)
   let p1:=fun hu=>k201 hu p0
   let p2:=fun hu=>k676 a3 hu
   let p3:=nn (fun hu=>k18 p1 p2 hu)
   let p4:=fun hu=>k200 p3 hu
   let p5:=nn (fun hu=>k440 a1 p1 hu p4)
   let p6:=fun hu=>k209 p3 hu
   let p7:=nn (fun hu=>k823 a0 a4 p4 hu p6 a2 a3 a5 a6)
   k358 p5 p7
  have k833:c 32 ≠ 1 → c 7 ≠ 2 → c 19 = 0 → c 40 ≠ 2 → c 41 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k826 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k210 hu p0
   let p2:=fun hu=>k232 a2 hu
   let p3:=fun hu=>k829 hu p2 a4
   let p4:=fun hu=>k89 p0 hu
   let p5:=nn (fun hu=>k832 hu p0 a0 a1 p3 p4 a4)
   let p6:=fun hu=>k273 p5 hu
   let p7:=nn (fun hu=>k831 p6 hu p2 a4)
   let p8:=fun hu=>k5 p7 hu
   let p9:=fun hu=>k726 a1 hu
   let p10:=nn (fun hu=>k53 hu p6 p9)
   let p11:=fun hu=>k255 hu p10
   let p12:=fun hu=>k280 p5 hu
   let p13:=nn (fun hu=>k646 p12 hu)
   let p14:=fun hu=>k349 hu p13
   let p15:=fun hu=>k278 p5 hu
   let p16:=fun hu=>k813 hu p2 p14 p15
   let p17:=nn (fun hu=>k33 p11 hu p16)
   let p18:=fun hu=>k261 p17 hu
   let p19:=nn (fun hu=>k648 p18 hu)
   let p20:=fun hu=>k757 p6 p8 p19 hu
   let p21:=nn (fun hu=>k21 p1 p20 hu)
   let p22:=fun hu=>k124 p7 hu
   let p23:=fun hu=>k118 p7 hu
   let p24:=nn (fun hu=>k756 p3 p6 p8 p22 p23 p19 hu)
   let p25:=fun hu=>k10 hu p24
   let p26:=fun hu=>k676 a1 hu
   let p27:=fun hu=>k394 hu p26 p3
   k691 p21 p25 p27
  have k834:c 7 ≠ 2 → c 19 = 0 → c 40 ≠ 2 → c 41 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k232 a1 hu
   let p1:=fun hu=>k829 hu p0 a3
   let p2:=nn (fun hu=>k833 hu a0 a1 a2 a3)
   let p3:=fun hu=>k295 p2 hu
   let p4:=nn (fun hu=>k831 p3 hu p0 a3)
   let p5:=fun hu=>k5 p4 hu
   let p6:=fun hu=>k124 p4 hu
   let p7:=fun hu=>k118 p4 hu
   let p8:=fun hu=>k726 a0 hu
   let p9:=nn (fun hu=>k53 hu p3 p8)
   let p10:=fun hu=>k255 hu p9
   let p11:=fun hu=>k272 hu p9
   let p12:=nn (fun hu=>k36 p11 hu p1)
   let p13:=fun hu=>k280 p12 hu
   let p14:=nn (fun hu=>k646 p13 hu)
   let p15:=fun hu=>k349 hu p14
   let p16:=fun hu=>k278 p12 hu
   let p17:=fun hu=>k813 hu p0 p15 p16
   let p18:=nn (fun hu=>k33 p10 hu p17)
   let p19:=fun hu=>k261 p18 hu
   let p20:=nn (fun hu=>k648 p19 hu)
   let p21:=nn (fun hu=>k756 p1 p3 p5 p6 p7 p20 hu)
   let p22:=fun hu=>k10 hu p21
   let p23:=fun hu=>k159 hu a3
   let p24:=nn (fun hu=>k11 p23 hu a0)
   let p25:=fun hu=>k157 p24 hu
   let p26:=fun hu=>k48 p2 hu
   let p27:=fun hu=>k115 p4 hu
   let p28:=fun hu=>k239 hu p2
   let p29:=fun hu=>k381 p25 p26 hu p27 p5 p28 p17
   let p30:=nn (fun hu=>k391 p9 p29 p27 p5 p1 hu p17)
   let p31:=fun hu=>k52 hu p30
   let p32:=fun hu=>k676 a0 hu
   let p33:=fun hu=>k394 hu p32 p1
   let p34:=fun hu=>k691 hu p22 p33
   let p35:=fun hu=>k789 hu p22 p31 p34
   let p36:=fun hu=>k822 hu a3
   let p37:=fun hu=>k308 p30 hu
   k95 p35 p36 p37
  have k835:c 27 = 1 → c 42 ≠ 0 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k37 a0 hu
   let p1:=fun hu=>k273 a0 hu
   let p2:=nn (fun hu=>k831 p1 hu a1 a2)
   let p3:=fun hu=>k5 p2 hu
   let p4:=fun hu=>k124 p2 hu
   let p5:=fun hu=>k118 p2 hu
   let p6:=fun hu=>k737 hu
   let p7:=nn (fun hu=>k53 hu p1 p6)
   let p8:=fun hu=>k255 hu p7
   let p9:=fun hu=>k280 a0 hu
   let p10:=nn (fun hu=>k646 p9 hu)
   let p11:=fun hu=>k349 hu p10
   let p12:=fun hu=>k278 a0 hu
   let p13:=fun hu=>k813 hu a1 p11 p12
   let p14:=nn (fun hu=>k33 p8 hu p13)
   let p15:=fun hu=>k261 p14 hu
   let p16:=nn (fun hu=>k648 p15 hu)
   let p17:=nn (fun hu=>k756 p0 p1 p3 p4 p5 p16 hu)
   let p18:=fun hu=>k10 hu p17
   let p19:=fun hu=>k151 p17 hu
   let p20:=fun hu=>k202 hu a0
   let p21:=fun hu=>k394 hu p20 p0
   let p22:=fun hu=>k691 hu p18 p21
   let p23:=fun hu=>k789 hu p18 p19 p22
   let p24:=fun hu=>k822 hu a2
   let p25:=fun hu=>k501 hu p16
   k95 p23 p24 p25
  have k836:c 19 = 0 → c 40 ≠ 2 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k235 a0 hu
   let p1:=fun hu=>k232 a0 hu
   let p2:=fun hu=>k835 hu p1 a2
   let p3:=fun hu=>k829 hu p1 a2
   let p4:=nn (fun hu=>k36 hu p2 p3)
   let p5:=fun hu=>k201 hu p4
   let p6:=fun hu=>k681 hu
   let p7:=nn (fun hu=>k18 p5 p6 hu)
   let p8:=fun hu=>k209 p7 hu
   let p9:=nn (fun hu=>k86 p0 hu p8)
   let p10:=nn (fun hu=>k834 hu a0 a1 a2)
   let p11:=fun hu=>k277 p4 hu
   let p12:=fun hu=>k272 p4 hu
   let p13:=fun hu=>k737 hu
   let p14:=nn (fun hu=>k53 p12 hu p13)
   let p15:=nn (fun hu=>k519 p9 p10 p11 p14 hu)
   let p16:=fun hu=>k358 p9 hu
   let p17:=nn (fun hu=>k813 p15 p1 hu p16)
   let p18:=nn (fun hu=>k91 p11 p16 hu)
   k347 p17 p18
  have k837:c 27 ≠ 1 → c 27 ≠ 2 → c 40 ≠ 2 → c 41 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k836 hu a2 a3
   let p1:=fun hu=>k159 hu a3
   let p2:=nn (fun hu=>k36 hu a0 a1)
   let p3:=fun hu=>k272 p2 hu
   let p4:=fun hu=>k737 hu
   let p5:=nn (fun hu=>k53 p3 hu p4)
   let p6:=fun hu=>k295 hu p5
   let p7:=fun hu=>k277 p2 hu
   let p8:=fun hu=>k543 hu p6 p7 p0 a2 a0
   let p9:=fun hu=>k297 hu a3
   let p10:=nn (fun hu=>k45 p9 p6 hu)
   let p11:=fun hu=>k290 hu p10
   let p12:=nn (fun hu=>k43 p8 hu p11)
   let p13:=fun hu=>k157 hu p12
   let p14:=nn (fun hu=>k11 p1 p13 hu)
   let p15:=fun hu=>k130 hu p14
   let p16:=nn (fun hu=>k640 hu p15)
   let p17:=fun hu=>k127 p16 hu
   let p18:=fun hu=>k464 hu a2 p17
   let p19:=fun hu=>k571 p14 hu p6 a2
   let p20:=fun hu=>k292 p12 hu
   let p21:=nn (fun hu=>k72 p19 p20 hu)
   let p22:=fun hu=>k234 hu p21
   k27 p0 p18 p22
  have k838:c 7 = 2 → c 42 = 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k130 hu a0
   let p1:=nn (fun hu=>k640 hu p0)
   let p2:=fun hu=>k291 hu a1
   let p3:=fun hu=>k74 a1 hu
   let p4:=nn (fun hu=>k397 a0 p2 hu p3)
   let p5:=nn (fun hu=>k464 p4 a2 hu)
   k127 p1 p5
  have k839:c 2 = 1 → c 53 = 0 → c 28 ≠ 2 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k119 a0 hu
   let p1:=fun hu=>k5 hu a0
   k830 p0 a1 p1 a2 a3
  have k840:c 27 ≠ 2 → c 40 ≠ 2 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k822 hu a2
   let p1:=nn (fun hu=>k837 hu a0 a1 a2)
   let p2:=fun hu=>k273 p1 hu
   let p3:=fun hu=>k737 hu
   let p4:=nn (fun hu=>k53 hu p2 p3)
   let p5:=fun hu=>k255 hu p4
   let p6:=nn (fun hu=>k835 p1 hu a2)
   let p7:=fun hu=>k330 p6 hu
   let p8:=fun hu=>k838 hu p6 a1
   let p9:=fun hu=>k836 hu a1 a2
   let p10:=nn (fun hu=>k488 a2 p8 p7 hu p9 a1)
   let p11:=fun hu=>k301 p10 hu
   let p12:=nn (fun hu=>k79 p7 p11 hu)
   let p13:=fun hu=>k260 hu p12
   let p14:=nn (fun hu=>k33 p5 hu p13)
   let p15:=fun hu=>k261 p14 hu
   let p16:=nn (fun hu=>k648 p15 hu)
   let p17:=fun hu=>k501 hu p16
   let p18:=nn (fun hu=>k95 hu p0 p17)
   let p19:=fun hu=>k213 hu p18
   let p20:=fun hu=>k681 hu
   let p21:=fun hu=>k394 hu p20 a0
   let p22:=fun hu=>k69 a2 hu
   let p23:=fun hu=>k839 hu p18 p21 p22
   let p24:=fun hu=>k757 p2 p23 p16 hu
   let p25:=nn (fun hu=>k21 p19 p24 hu)
   let p26:=fun hu=>k339 hu p18
   let p27:=fun hu=>k306 hu p18
   let p28:=nn (fun hu=>k756 a0 p2 p23 p26 p27 p16 hu)
   let p29:=fun hu=>k10 hu p28
   k691 p25 p29 p21
  have k841:c 40 ≠ 2 → c 41 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k681 hu
   let p1:=nn (fun hu=>k840 hu a0 a1)
   let p2:=fun hu=>k203 hu p1
   let p3:=nn (fun hu=>k18 hu p0 p2)
   let p4:=fun hu=>k198 p3 hu
   let p5:=fun hu=>k836 hu a0 a1
   let p6:=nn (fun hu=>k829 p1 hu a1)
   let p7:=fun hu=>k333 p6 hu
   let p8:=fun hu=>k279 p1 hu
   let p9:=nn (fun hu=>k91 p7 hu p8)
   let p10:=fun hu=>k358 hu p9
   let p11:=fun hu=>k455 hu a0 p5 p10
   let p12:=fun hu=>k207 p3 hu
   let p13:=nn (fun hu=>k86 p12 p10 hu)
   let p14:=fun hu=>k356 p13 hu
   let p15:=nn (fun hu=>k88 p11 hu p14)
   let p16:=fun hu=>k211 hu p15
   let p17:=nn (fun hu=>k21 p4 p16 hu)
   let p18:=fun hu=>k582 hu p11 a0 p16
   let p19:=fun hu=>k822 hu a1
   let p20:=nn (fun hu=>k95 p18 p19 hu)
   k215 p17 p20
  have k842:c 2 = 0 → c 17 ≠ 2 → c 27 = 2 → c 41 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k321 hu a3
   let p1:=fun hu=>k115 a0 hu
   let p2:=nn (fun hu=>k23 p1 hu a1)
   let p3:=fun hu=>k220 p2 hu
   let p4:=fun hu=>k315 hu a3
   let p5:=nn (fun hu=>k827 hu a0 a2 p4)
   let p6:=fun hu=>k320 hu p5
   k60 p0 p3 p6
  have k843:c 43 = 2 → c 2 ≠ 0 → c 0 ≠ 0 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k226 hu a0
   let p1:=fun hu=>k78 hu a0
   k601 a3 p0 a2 p1 a1
  have k844:c 0 ≠ 0 → c 27 = 2 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k841 hu a2)
   let p1:=fun hu=>k274 a1 hu
   let p2:=fun hu=>k37 hu a1
   let p3:=fun hu=>k558 hu p0 p1 p2
   let p4:=nn (fun hu=>k2 a0 p3 hu)
   let p5:=fun hu=>k104 p4 hu
   let p6:=fun hu=>k842 hu p5 a1 a2
   let p7:=fun hu=>k843 hu p6 a0 p3
   let p8:=fun hu=>k315 hu a2
   let p9:=fun hu=>k765 hu p6 p8 a1
   let p10:=fun hu=>k797 hu p7 p6 p9
   let p11:=fun hu=>k822 hu a2
   let p12:=fun hu=>k766 hu p9 a1
   k95 p10 p11 p12
  have k845:c 27 = 2 → c 41 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k321 hu a1
   let p1:=nn (fun hu=>k844 hu a0 a1)
   let p2:=fun hu=>k107 p1 hu
   let p3:=fun hu=>k274 a0 hu
   let p4:=nn (fun hu=>k53 p2 hu p3)
   let p5:=fun hu=>k310 p4 hu
   let p6:=nn (fun hu=>k60 p0 p5 hu)
   let p7:=fun hu=>k320 p6 hu
   let p8:=fun hu=>k315 hu a1
   let p9:=fun hu=>k276 a0 hu
   let p10:=nn (fun hu=>k645 hu p9)
   let p11:=fun hu=>k282 hu p10
   let p12:=fun hu=>k681 hu
   let p13:=fun hu=>k203 hu a0
   let p14:=nn (fun hu=>k18 hu p12 p13)
   let p15:=fun hu=>k204 p14 hu
   let p16:=nn (fun hu=>k38 p15 p11 hu)
   let p17:=fun hu=>k149 hu p16
   let p18:=fun hu=>k505 hu p17 p11 p8 p7
   let p19:=fun hu=>k802 p7 p8 p11 hu p18
   let p20:=fun hu=>k102 p1 hu
   let p21:=fun hu=>k221 hu p6
   let p22:=nn (fun hu=>k23 p20 hu p21)
   let p23:=fun hu=>k116 hu p22
   let p24:=nn (fun hu=>k4 p19 p23 hu)
   let p25:=fun hu=>k822 hu a1
   let p26:=fun hu=>k766 hu p18 a0
   let p27:=nn (fun hu=>k95 hu p25 p26)
   let p28:=fun hu=>k306 hu p27
   let p29:=nn (fun hu=>k49 p28 p18 hu)
   k120 p24 p29
  have k846:c 34 = 1 → c 53 = 0 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k273 hu a0
   let p1:=fun hu=>k213 hu a1
   let p2:=fun hu=>k845 hu a2
   let p3:=nn (fun hu=>k36 hu p0 p2)
   let p4:=fun hu=>k201 hu p3
   let p5:=fun hu=>k295 hu a0
   let p6:=fun hu=>k680 p5 hu
   let p7:=nn (fun hu=>k18 p4 p6 hu)
   let p8:=fun hu=>k200 p7 hu
   let p9:=nn (fun hu=>k21 p1 hu p8)
   let p10:=fun hu=>k211 p9 hu
   let p11:=nn (fun hu=>k841 hu a2)
   let p12:=fun hu=>k329 p11 hu
   let p13:=nn (fun hu=>k88 hu p10 p12)
   let p14:=nn (fun hu=>k832 p0 p13 p5 hu p2 p10 a2)
   let p15:=nn (fun hu=>k440 p13 p4 hu p8)
   let p16:=fun hu=>k236 hu p15
   let p17:=fun hu=>k277 p3 hu
   let p18:=fun hu=>k358 p15 hu
   let p19:=nn (fun hu=>k91 p17 p18 hu)
   let p20:=fun hu=>k335 hu p19
   let p21:=nn (fun hu=>k397 p14 hu p16 p20)
   let p22:=fun hu=>k394 hu p6 p2
   let p23:=fun hu=>k69 a2 hu
   let p24:=fun hu=>k839 hu a1 p22 p23
   let p25:=fun hu=>k752 p0 p5 p14 hu p24 p8 p18
   k414 p21 p25 p5 p20
  have k847:c 53 = 0 → c 2 ≠ 0 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k213 hu a0
   let p1:=fun hu=>k846 hu a0 a2
   let p2:=nn (fun hu=>k831 p1 a1 hu a2)
   let p3:=fun hu=>k232 hu p2
   let p4:=nn (fun hu=>k841 hu a2)
   let p5:=fun hu=>k231 hu p4
   let p6:=nn (fun hu=>k27 p3 hu p5)
   let p7:=fun hu=>k236 p6 hu
   let p8:=fun hu=>k333 p2 hu
   let p9:=fun hu=>k737 hu
   let p10:=nn (fun hu=>k53 hu p1 p9)
   let p11:=fun hu=>k272 hu p10
   let p12:=fun hu=>k845 hu a2
   let p13:=nn (fun hu=>k36 p11 hu p12)
   let p14:=fun hu=>k278 p13 hu
   let p15:=nn (fun hu=>k91 p8 p14 hu)
   let p16:=fun hu=>k359 hu p15
   let p17:=nn (fun hu=>k86 hu p7 p16)
   let p18:=fun hu=>k354 p17 hu
   let p19:=fun hu=>k329 p4 hu
   let p20:=nn (fun hu=>k88 p18 hu p19)
   let p21:=fun hu=>k211 hu p20
   let p22:=fun hu=>k207 hu p17
   let p23:=fun hu=>k681 hu
   let p24:=nn (fun hu=>k18 p22 p23 hu)
   let p25:=fun hu=>k200 p24 hu
   k21 p0 p21 p25
  have k848:c 34 = 0 → c 17 ≠ 2 → c 2 ≠ 0 → c 41 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k54 a0 hu
   let p1:=nn (fun hu=>k831 p0 a2 hu a3)
   let p2:=nn (fun hu=>k841 hu a3)
   let p3:=nn (fun hu=>k432 p1 hu p2)
   let p4:=fun hu=>k158 p3 hu
   let p5:=nn (fun hu=>k806 p1 p4 hu a0)
   let p6:=fun hu=>k193 hu p5
   let p7:=nn (fun hu=>k641 hu p6)
   let p8:=fun hu=>k100 hu p7
   let p9:=fun hu=>k232 hu p1
   let p10:=fun hu=>k231 hu p2
   let p11:=nn (fun hu=>k27 p9 hu p10)
   let p12:=fun hu=>k236 p11 hu
   let p13:=fun hu=>k333 p1 hu
   let p14:=fun hu=>k272 hu a0
   let p15:=fun hu=>k845 hu a3
   let p16:=nn (fun hu=>k36 p14 hu p15)
   let p17:=fun hu=>k278 p16 hu
   let p18:=nn (fun hu=>k91 p13 p17 hu)
   let p19:=fun hu=>k359 hu p18
   let p20:=nn (fun hu=>k86 hu p12 p19)
   let p21:=fun hu=>k354 p20 hu
   let p22:=fun hu=>k329 p2 hu
   let p23:=nn (fun hu=>k88 p21 hu p22)
   let p24:=fun hu=>k187 hu p23
   let p25:=fun hu=>k287 hu p2
   let p26:=fun hu=>k504 hu p24 p25
   let p27:=fun hu=>k847 hu a2 a3
   let p28:=fun hu=>k822 hu a3
   let p29:=nn (fun hu=>k95 p27 p28 hu)
   let p30:=nn (fun hu=>k649 p2 hu p21 p29)
   let p31:=fun hu=>k77 p30 hu
   let p32:=fun hu=>k592 hu p26 p31
   let p33:=fun hu=>k107 hu a0
   k601 p8 p32 p33 p31 a2
  have k849:c 49 ≠ 0 → c 47 ≠ 1 → c 53 = 2 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k649 a3 hu a0 a2)
   let p1:=fun hu=>k336 p0 hu
   let p2:=fun hu=>k329 a3 hu
   let p3:=nn (fun hu=>k88 a0 hu p2)
   let p4:=fun hu=>k187 hu p3
   let p5:=fun hu=>k287 hu a3
   let p6:=fun hu=>k504 hu p4 p5
   k84 p1 a1 p6
  have k850:c 17 ≠ 2 → c 2 ≠ 0 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k848 hu a0 a1 a2
   let p1:=fun hu=>k737 hu
   let p2:=nn (fun hu=>k53 p0 hu p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k845 hu a2
   let p5:=nn (fun hu=>k36 hu p3 p4)
   let p6:=fun hu=>k277 p5 hu
   let p7:=fun hu=>k108 hu p2
   let p8:=fun hu=>k439 hu p7 a0
   let p9:=fun hu=>k637 hu a0 a1 p8
   let p10:=fun hu=>k847 hu a1 a2
   let p11:=fun hu=>k822 hu a2
   let p12:=nn (fun hu=>k95 p10 p11 hu)
   let p13:=nn (fun hu=>k841 hu a2)
   let p14:=nn (fun hu=>k849 hu p9 p12 p13)
   let p15:=fun hu=>k201 hu p5
   let p16:=fun hu=>k215 hu p12
   let p17:=nn (fun hu=>k440 p14 p15 hu p16)
   let p18:=fun hu=>k358 p17 hu
   let p19:=nn (fun hu=>k91 p6 p18 hu)
   let p20:=fun hu=>k295 hu p2
   let p21:=fun hu=>k89 p14 hu
   let p22:=nn (fun hu=>k832 p3 p14 p20 hu p4 p21 a2)
   let p23:=fun hu=>k236 hu p17
   let p24:=fun hu=>k335 hu p19
   let p25:=nn (fun hu=>k397 p22 hu p23 p24)
   let p26:=nn (fun hu=>k414 p25 hu p20 p24)
   k536 p19 p3 p26 p20
  have k851:c 2 ≠ 0 → c 41 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k850 hu a0 a1)
   let p1:=fun hu=>k218 p0 hu
   let p2:=fun hu=>k321 hu a1
   let p3:=fun hu=>k221 p0 hu
   let p4:=nn (fun hu=>k60 p2 hu p3)
   let p5:=fun hu=>k310 hu p4
   let p6:=fun hu=>k737 hu
   let p7:=nn (fun hu=>k53 hu p5 p6)
   let p8:=fun hu=>k107 hu p7
   let p9:=fun hu=>k117 hu p0
   let p10:=nn (fun hu=>k4 a0 hu p9)
   let p11:=fun hu=>k125 p10 hu
   let p12:=nn (fun hu=>k601 hu p1 p8 p11 a0)
   let p13:=fun hu=>k100 p12 hu
   let p14:=fun hu=>k255 hu p7
   let p15:=fun hu=>k847 hu a0 a1
   let p16:=fun hu=>k822 hu a1
   let p17:=nn (fun hu=>k95 p15 p16 hu)
   let p18:=fun hu=>k501 p17 hu
   let p19:=nn (fun hu=>k648 hu p18)
   let p20:=fun hu=>k261 hu p19
   let p21:=nn (fun hu=>k33 p14 p20 hu)
   let p22:=fun hu=>k193 hu p21
   k641 p13 p22
  have k852:c 48 = 0 → c 41 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k822 hu a1
   let p1:=nn (fun hu=>k841 hu a1)
   let p2:=nn (fun hu=>k851 hu a1)
   let p3:=fun hu=>k124 p2 hu
   let p4:=fun hu=>k354 a0 hu
   let p5:=fun hu=>k649 p1 p3 p4 hu
   let p6:=nn (fun hu=>k95 hu p0 p5)
   let p7:=fun hu=>k213 hu p6
   let p8:=fun hu=>k329 p1 hu
   let p9:=nn (fun hu=>k88 p4 hu p8)
   let p10:=fun hu=>k211 hu p9
   let p11:=fun hu=>k207 hu a0
   let p12:=fun hu=>k671 p4 hu
   let p13:=nn (fun hu=>k18 p11 p12 hu)
   let p14:=fun hu=>k200 p13 hu
   k21 p7 p10 p14
  have k853:c 27 = 1 → c 41 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k852 hu a1
   let p1:=nn (fun hu=>k835 a0 hu a1)
   let p2:=fun hu=>k232 hu p1
   let p3:=nn (fun hu=>k841 hu a1)
   let p4:=fun hu=>k231 hu p3
   let p5:=nn (fun hu=>k27 p2 hu p4)
   let p6:=fun hu=>k236 p5 hu
   let p7:=fun hu=>k333 p1 hu
   let p8:=fun hu=>k278 a0 hu
   let p9:=nn (fun hu=>k91 p7 p8 hu)
   let p10:=fun hu=>k359 hu p9
   k86 p0 p6 p10
  have k854:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k853 hu a0
   let p1:=fun hu=>k845 hu a0
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k277 p2 hu
   let p4:=fun hu=>k852 hu a0
   let p5:=fun hu=>k201 hu p2
   let p6:=fun hu=>k681 hu
   let p7:=nn (fun hu=>k18 p5 p6 hu)
   let p8:=fun hu=>k209 p7 hu
   let p9:=nn (fun hu=>k86 p4 hu p8)
   let p10:=fun hu=>k358 p9 hu
   let p11:=nn (fun hu=>k91 p3 p10 hu)
   let p12:=fun hu=>k200 p7 hu
   let p13:=fun hu=>k272 p2 hu
   let p14:=fun hu=>k737 hu
   let p15:=nn (fun hu=>k53 p13 hu p14)
   let p16:=fun hu=>k295 hu p15
   let p17:=fun hu=>k355 p9 hu
   let p18:=nn (fun hu=>k823 p0 p1 p12 p10 p8 p16 hu p17 a0)
   let p19:=fun hu=>k236 hu p9
   let p20:=fun hu=>k335 hu p11
   let p21:=nn (fun hu=>k397 p18 hu p19 p20)
   let p22:=nn (fun hu=>k414 p21 hu p16 p20)
   k536 p11 p0 p22 p16
  have k855:c 27 ≠ 1 → c 27 ≠ 2 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k854 hu
   let p1:=nn (fun hu=>k794 a1 hu p0)
   let p2:=fun hu=>k236 hu a2
   let p3:=nn (fun hu=>k36 hu a0 a1)
   let p4:=fun hu=>k277 p3 hu
   let p5:=fun hu=>k358 a2 hu
   let p6:=nn (fun hu=>k91 p4 p5 hu)
   let p7:=fun hu=>k335 hu p6
   let p8:=nn (fun hu=>k397 p1 hu p2 p7)
   let p9:=fun hu=>k272 p3 hu
   let p10:=fun hu=>k737 hu
   let p11:=nn (fun hu=>k53 p9 hu p10)
   let p12:=fun hu=>k295 hu p11
   let p13:=fun hu=>k536 p6 a0 hu p12
   k414 p8 p13 p12 p7
  have k856:c 53 ≠ 0 → c 49 = 0 → c 47 ≠ 2 → c 2 ≠ 0 → c 53 ≠ 2 → c 43 ≠ 1 → c 39 ≠ 2 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k95 a0 hu a4)
   let p1:=fun hu=>k190 hu p0
   let p2:=fun hu=>k214 hu p0
   let p3:=nn (fun hu=>k721 a1 p1 p2 a0 hu a7)
   let p4:=fun hu=>k120 hu p3
   let p5:=nn (fun hu=>k4 a3 hu p4)
   let p6:=fun hu=>k122 p5 hu
   let p7:=nn (fun hu=>k63 hu p6 a6)
   let p8:=fun hu=>k210 hu a1
   let p9:=nn (fun hu=>k21 p8 p2 hu)
   let p10:=nn (fun hu=>k691 p9 hu a7)
   let p11:=fun hu=>k10 p10 hu
   let p12:=nn (fun hu=>k708 p3 hu p11 a7)
   k324 p7 p12
  have k857:c 49 = 0 → c 47 ≠ 2 → c 17 = 0 → c 54 = 2 → c 43 ≠ 1 → c 45 ≠ 0 → c 42 ≠ 0 → c 35 ≠ 0 → c 39 ≠ 2 → c 0 ≠ 0 → c 27 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k210 hu a0
   let p1:=fun hu=>k115 hu a2
   let p2:=fun hu=>k501 hu a3
   let p3:=fun hu=>k651 a8 hu
   let p4:=fun hu=>k394 hu p3 a10
   let p5:=nn (fun hu=>k856 hu a0 a1 p1 p2 a4 a8 p4)
   let p6:=fun hu=>k339 hu p5
   let p7:=nn (fun hu=>k755 a2 a10 hu p6 a3)
   let p8:=fun hu=>k122 p7 hu
   let p9:=nn (fun hu=>k63 hu p8 a8)
   let p10:=fun hu=>k324 p9 hu
   let p11:=fun hu=>k119 p7 hu
   let p12:=fun hu=>k744 hu a9 p10 a8 p7 p11 a7 a5 a6 a11
   let p13:=nn (fun hu=>k21 p0 p12 hu)
   let p14:=fun hu=>k306 hu p5
   let p15:=nn (fun hu=>k49 p14 p11 hu)
   let p16:=nn (fun hu=>k708 p15 p10 hu p4)
   let p17:=fun hu=>k10 hu p16
   k691 p13 p17 p4
  have k858:c 44 = 0 → c 27 ≠ 2 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k855 hu a1 a2)
   let p1:=fun hu=>k273 p0 hu
   let p2:=fun hu=>k737 hu
   let p3:=nn (fun hu=>k53 hu p1 p2)
   let p4:=fun hu=>k330 hu a0
   let p5:=fun hu=>k280 p0 hu
   let p6:=nn (fun hu=>k646 p5 hu)
   let p7:=fun hu=>k349 hu p6
   let p8:=fun hu=>k358 a2 hu
   let p9:=fun hu=>k813 hu p4 p7 p8
   let p10:=nn (fun hu=>k380 p3 hu p9)
   let p11:=fun hu=>k103 p10 hu
   let p12:=fun hu=>k309 p3 hu
   let p13:=fun hu=>k854 hu
   let p14:=nn (fun hu=>k794 a1 hu p13)
   let p15:=fun hu=>k161 p14 hu
   let p16:=nn (fun hu=>k68 p13 hu p15)
   let p17:=fun hu=>k322 hu p16
   let p18:=nn (fun hu=>k60 p12 p17 hu)
   let p19:=fun hu=>k221 hu p18
   let p20:=nn (fun hu=>k23 hu p11 p19)
   let p21:=nn (fun hu=>k475 p18 p1 hu p9)
   let p22:=fun hu=>k227 p21 hu
   let p23:=nn (fun hu=>k647 p22 hu)
   let p24:=fun hu=>k353 hu p23
   let p25:=fun hu=>k258 hu a0
   let p26:=nn (fun hu=>k33 p25 hu p9)
   let p27:=fun hu=>k261 p26 hu
   let p28:=nn (fun hu=>k648 p27 hu)
   let p29:=fun hu=>k225 p21 hu
   let p30:=fun hu=>k342 a0 hu
   let p31:=fun hu=>k245 hu a2
   let p32:=fun hu=>k300 hu a0
   let p33:=fun hu=>k298 hu p16
   let p34:=nn (fun hu=>k45 p32 p33 hu)
   let p35:=fun hu=>k240 hu p34
   let p36:=nn (fun hu=>k29 hu p31 p35)
   let p37:=fun hu=>k241 p36 hu
   let p38:=fun hu=>k320 p18 hu
   let p39:=fun hu=>k107 hu p3
   let p40:=fun hu=>k857 hu p24 p20 p28 p29 p30 p4 p37 p38 p39 a1 p8
   let p41:=fun hu=>k355 a2 hu
   let p42:=nn (fun hu=>k88 p40 p41 hu)
   let p43:=fun hu=>k329 hu p42
   let p44:=fun hu=>k374 hu p43
   let p45:=fun hu=>k188 hu p42
   let p46:=fun hu=>k404 hu p44 p45
   let p47:=nn (fun hu=>k84 hu p46 p24)
   let p48:=fun hu=>k336 hu p47
   let p49:=nn (fun hu=>k755 p20 a1 hu p48 p28)
   let p50:=fun hu=>k119 p49 hu
   let p51:=fun hu=>k212 hu p42
   k751 p49 p50 p37 p30 p4 p14 p42 p51 p40 p8
  have k859:c 27 ≠ 2 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k855 hu a0 a1)
   let p1:=fun hu=>k273 p0 hu
   let p2:=fun hu=>k737 hu
   let p3:=nn (fun hu=>k53 hu p1 p2)
   let p4:=fun hu=>k854 hu
   let p5:=nn (fun hu=>k794 a0 hu p4)
   let p6:=fun hu=>k161 p5 hu
   let p7:=nn (fun hu=>k68 p4 hu p6)
   let p8:=fun hu=>k298 hu p7
   let p9:=fun hu=>k858 hu a0 a1
   let p10:=nn (fun hu=>k422 p3 p8 p9 hu)
   let p11:=fun hu=>k280 p0 hu
   let p12:=nn (fun hu=>k646 p11 hu)
   let p13:=fun hu=>k349 hu p12
   let p14:=fun hu=>k358 a1 hu
   let p15:=nn (fun hu=>k813 p10 hu p13 p14)
   let p16:=fun hu=>k236 hu a1
   let p17:=nn (fun hu=>k466 hu p16 p5 p8 p9)
   k74 p15 p17
  have k860:c 34 = 0 → c 44 ≠ 0 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k309 a0 hu
   let p1:=fun hu=>k854 hu
   let p2:=nn (fun hu=>k859 hu a2)
   let p3:=fun hu=>k358 a2 hu
   let p4:=fun hu=>k236 hu a2
   let p5:=nn (fun hu=>k779 p2 a1 p3 p4 hu p1)
   let p6:=fun hu=>k161 p5 hu
   let p7:=nn (fun hu=>k68 p1 hu p6)
   let p8:=fun hu=>k322 hu p7
   let p9:=nn (fun hu=>k60 p0 p8 hu)
   let p10:=fun hu=>k320 p9 hu
   let p11:=fun hu=>k316 hu p7
   let p12:=fun hu=>k155 p5 hu
   let p13:=fun hu=>k467 hu p11 p12
   let p14:=fun hu=>k276 p2 hu
   let p15:=nn (fun hu=>k645 hu p14)
   let p16:=fun hu=>k282 hu p15
   let p17:=fun hu=>k208 hu a2
   let p18:=fun hu=>k203 hu p2
   let p19:=nn (fun hu=>k18 hu p17 p18)
   let p20:=fun hu=>k204 p19 hu
   let p21:=nn (fun hu=>k38 p20 p16 hu)
   let p22:=fun hu=>k149 hu p21
   let p23:=fun hu=>k530 hu p16 p22
   let p24:=fun hu=>k772 hu p13 p23 p22
   let p25:=fun hu=>k245 hu a2
   let p26:=fun hu=>k294 hu a0
   let p27:=fun hu=>k298 hu p7
   let p28:=nn (fun hu=>k45 p26 p27 hu)
   let p29:=fun hu=>k240 hu p28
   let p30:=nn (fun hu=>k29 hu p25 p29)
   let p31:=fun hu=>k241 p30 hu
   let p32:=fun hu=>k505 hu p22 p16 p31 p10
   let p33:=fun hu=>k531 hu p10 p24 p32
   let p34:=fun hu=>k107 hu a0
   let p35:=fun hu=>k279 p2 hu
   let p36:=nn (fun hu=>k91 hu p3 p35)
   let p37:=fun hu=>k333 hu p36
   let p38:=fun hu=>k55 a0 hu
   let p39:=fun hu=>k37 hu p2
   let p40:=fun hu=>k566 hu p37 p38 p39
   let p41:=fun hu=>k843 hu p33 p34 p40
   let p42:=fun hu=>k797 hu p41 p33 p32
   let p43:=fun hu=>k54 a0 hu
   let p44:=nn (fun hu=>k742 a1 p37 p27 p5 p4 hu p3)
   let p45:=fun hu=>k215 p44 hu
   let p46:=nn (fun hu=>k767 a2 p43 hu p33 p45 p2)
   let p47:=fun hu=>k340 p46 hu
   k95 p42 p47 p45
  have k861:c 53 = 1 → c 34 = 1 → c 11 ≠ 0 → c 35 ≠ 1 → c 8 ≠ 2 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k190 hu a0
   let p1:=nn (fun hu=>k15 a2 p0 hu)
   let p2:=fun hu=>k185 p1 hu
   let p3:=nn (fun hu=>k781 a3 p2 a1 hu a0)
   let p4:=fun hu=>k307 hu a0
   let p5:=fun hu=>k118 p3 hu
   let p6:=fun hu=>k276 a5 hu
   let p7:=nn (fun hu=>k645 hu p6)
   let p8:=fun hu=>k282 hu p7
   let p9:=fun hu=>k295 hu a1
   let p10:=fun hu=>k680 p9 hu
   let p11:=fun hu=>k203 hu a5
   let p12:=nn (fun hu=>k18 hu p10 p11)
   let p13:=fun hu=>k198 p12 hu
   let p14:=fun hu=>k214 hu a0
   let p15:=nn (fun hu=>k21 p13 p14 hu)
   let p16:=fun hu=>k143 hu p15
   let p17:=fun hu=>k530 hu p8 p16
   let p18:=fun hu=>k557 hu p5 p17 p16
   k739 a3 p3 p4 p18 p8 a4
  have k862:c 44 ≠ 0 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k860 hu a0 a1
   let p1:=fun hu=>k737 hu
   let p2:=nn (fun hu=>k53 p0 hu p1)
   let p3:=fun hu=>k108 hu p2
   let p4:=fun hu=>k355 a1 hu
   let p5:=fun hu=>k358 a1 hu
   let p6:=nn (fun hu=>k859 hu a1)
   let p7:=fun hu=>k279 p6 hu
   let p8:=nn (fun hu=>k91 hu p5 p7)
   let p9:=fun hu=>k333 hu p8
   let p10:=fun hu=>k295 hu p2
   let p11:=fun hu=>k236 hu a1
   let p12:=fun hu=>k854 hu
   let p13:=nn (fun hu=>k779 p6 a0 p5 p11 hu p12)
   let p14:=nn (fun hu=>k742 a0 p9 p10 p13 p11 hu p5)
   let p15:=fun hu=>k212 p14 hu
   let p16:=nn (fun hu=>k88 hu p4 p15)
   let p17:=fun hu=>k186 hu p16
   let p18:=fun hu=>k161 p13 hu
   let p19:=nn (fun hu=>k68 p12 hu p18)
   let p20:=fun hu=>k316 hu p19
   let p21:=fun hu=>k155 p13 hu
   let p22:=fun hu=>k861 hu p2 p17 p20 p21 p6
   let p23:=fun hu=>k215 p14 hu
   let p24:=nn (fun hu=>k95 hu p22 p23)
   let p25:=fun hu=>k306 hu p24
   let p26:=fun hu=>k276 p6 hu
   let p27:=nn (fun hu=>k645 hu p26)
   let p28:=fun hu=>k282 hu p27
   let p29:=fun hu=>k143 hu p14
   let p30:=fun hu=>k530 hu p28 p29
   let p31:=fun hu=>k557 hu p25 p30 p29
   let p32:=fun hu=>k467 hu p20 p21
   let p33:=nn (fun hu=>k34 hu p31 p32)
   let p34:=fun hu=>k263 p33 hu
   let p35:=nn (fun hu=>k57 p34 p20 hu)
   let p36:=fun hu=>k314 p35 hu
   let p37:=fun hu=>k772 hu p32 p30 p29
   let p38:=fun hu=>k760 hu p33 p6
   let p39:=fun hu=>k531 hu p36 p37 p38
   let p40:=nn (fun hu=>k797 p24 hu p39 p38)
   let p41:=fun hu=>k226 hu p40
   let p42:=fun hu=>k78 hu p40
   let p43:=nn (fun hu=>k773 hu p3 p41 p39 p42)
   let p44:=nn (fun hu=>k49 p25 p38 hu)
   let p45:=fun hu=>k120 hu p44
   let p46:=nn (fun hu=>k4 p39 hu p45)
   let p47:=fun hu=>k122 p46 hu
   let p48:=nn (fun hu=>k425 p19 p21 hu p37 p47)
   k221 p43 p48
  have k863:c 43 = 2 → c 2 ≠ 0 → c 46 ≠ 0 → c 8 ≠ 2 → c 41 = 1 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k226 hu a0
   let p1:=fun hu=>k78 hu a0
   let p2:=nn (fun hu=>k773 hu a5 p0 a1 p1)
   let p3:=fun hu=>k221 p2 hu
   let p4:=fun hu=>k126 hu a0
   let p5:=nn (fun hu=>k4 a1 hu p4)
   let p6:=fun hu=>k122 p5 hu
   k425 a4 a3 p3 a2 p6
  have k864:c 34 = 1 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k208 hu a1
   let p1:=nn (fun hu=>k859 hu a1)
   let p2:=fun hu=>k203 hu p1
   let p3:=nn (fun hu=>k18 hu p0 p2)
   let p4:=fun hu=>k204 p3 hu
   let p5:=fun hu=>k276 p1 hu
   let p6:=nn (fun hu=>k645 hu p5)
   let p7:=fun hu=>k282 hu p6
   let p8:=nn (fun hu=>k38 p4 p7 hu)
   let p9:=fun hu=>k149 hu p8
   let p10:=fun hu=>k245 hu a1
   let p11:=nn (fun hu=>k862 hu a1)
   let p12:=fun hu=>k300 hu p11
   let p13:=fun hu=>k295 hu a0
   let p14:=nn (fun hu=>k45 p12 p13 hu)
   let p15:=fun hu=>k240 hu p14
   let p16:=nn (fun hu=>k29 hu p10 p15)
   let p17:=fun hu=>k241 p16 hu
   let p18:=fun hu=>k854 hu
   let p19:=fun hu=>k299 p14 hu
   let p20:=nn (fun hu=>k68 p18 hu p19)
   let p21:=fun hu=>k316 hu p20
   let p22:=nn (fun hu=>k57 p17 p21 hu)
   let p23:=fun hu=>k314 p22 hu
   let p24:=fun hu=>k505 hu p9 p7 p17 p23
   let p25:=fun hu=>k265 hu p22
   let p26:=fun hu=>k554 p24 p25 hu p23 p7
   let p27:=fun hu=>k530 hu p7 p9
   let p28:=fun hu=>k772 hu p25 p27 p9
   let p29:=nn (fun hu=>k487 p18 p17 hu p19)
   let p30:=fun hu=>k155 p29 hu
   let p31:=fun hu=>k108 hu a0
   let p32:=fun hu=>k863 hu p26 p28 p30 p20 p31
   let p33:=fun hu=>k797 hu p32 p26 p24
   let p34:=fun hu=>k766 hu p24 p1
   let p35:=nn (fun hu=>k95 p33 hu p34)
   let p36:=nn (fun hu=>k861 p35 a0 hu p21 p30 p1)
   let p37:=fun hu=>k186 p36 hu
   let p38:=fun hu=>k355 a1 hu
   let p39:=fun hu=>k198 p3 hu
   let p40:=fun hu=>k214 hu p35
   let p41:=nn (fun hu=>k21 p39 p40 hu)
   let p42:=fun hu=>k212 p41 hu
   k88 p37 p38 p42
  have k865:c 33 ≠ 1 → c 53 ≠ 0 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k245 hu a2
   let p1:=fun hu=>k864 hu a2
   let p2:=fun hu=>k737 hu
   let p3:=nn (fun hu=>k53 hu p1 p2)
   let p4:=fun hu=>k294 hu p3
   let p5:=nn (fun hu=>k862 hu a2)
   let p6:=fun hu=>k330 hu p5
   let p7:=nn (fun hu=>k859 hu a2)
   let p8:=fun hu=>k37 hu p7
   let p9:=nn (fun hu=>k593 p2 hu p6 p1 p8)
   let p10:=fun hu=>k104 p9 hu
   let p11:=fun hu=>k81 p5 hu
   let p12:=fun hu=>k566 hu p6 p2 p8
   let p13:=fun hu=>k439 hu p12 p10
   let p14:=fun hu=>k766 hu a0 p7
   let p15:=fun hu=>k854 hu
   let p16:=fun hu=>k798 hu p10 p11 p13 p1 a0 p14 p7 p15
   let p17:=nn (fun hu=>k45 p4 p16 hu)
   let p18:=fun hu=>k240 hu p17
   let p19:=nn (fun hu=>k29 hu p0 p18)
   let p20:=fun hu=>k309 p3 hu
   let p21:=nn (fun hu=>k95 a1 hu p14)
   let p22:=fun hu=>k340 hu p21
   let p23:=nn (fun hu=>k767 a2 p1 p22 hu p14 p7)
   let p24:=fun hu=>k807 hu p23 p21
   let p25:=nn (fun hu=>k60 p20 p24 hu)
   let p26:=fun hu=>k320 p25 hu
   let p27:=fun hu=>k276 p7 hu
   let p28:=nn (fun hu=>k645 hu p27)
   let p29:=fun hu=>k282 hu p28
   let p30:=nn (fun hu=>k802 p26 hu p29 p23 a0)
   k241 p19 p30
  have k866:c 2 = 0 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k864 hu a1
   let p1:=fun hu=>k737 hu
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k309 p2 hu
   let p4:=fun hu=>k115 a0 hu
   let p5:=nn (fun hu=>k862 hu a1)
   let p6:=fun hu=>k330 hu p5
   let p7:=nn (fun hu=>k859 hu a1)
   let p8:=fun hu=>k37 hu p7
   let p9:=nn (fun hu=>k593 p1 hu p6 p0 p8)
   let p10:=fun hu=>k104 p9 hu
   let p11:=nn (fun hu=>k23 p4 hu p10)
   let p12:=fun hu=>k220 p11 hu
   let p13:=nn (fun hu=>k60 p3 p12 hu)
   let p14:=fun hu=>k320 p13 hu
   let p15:=nn (fun hu=>k827 p14 a0 p7 hu)
   let p16:=fun hu=>k241 hu p15
   let p17:=fun hu=>k245 hu a1
   let p18:=nn (fun hu=>k29 p16 p17 hu)
   let p19:=fun hu=>k294 hu p2
   let p20:=fun hu=>k854 hu
   let p21:=fun hu=>k323 p13 hu
   let p22:=nn (fun hu=>k68 p20 hu p21)
   let p23:=fun hu=>k298 hu p22
   let p24:=nn (fun hu=>k45 p19 p23 hu)
   k240 p18 p24
  have k867:c 33 = 1 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k854 hu
   let p1:=fun hu=>k864 hu a1
   let p2:=fun hu=>k737 hu
   let p3:=nn (fun hu=>k53 hu p1 p2)
   let p4:=fun hu=>k294 hu p3
   let p5:=fun hu=>k866 hu a1
   let p6:=nn (fun hu=>k859 hu a1)
   let p7:=nn (fun hu=>k765 a0 p5 hu p6)
   let p8:=fun hu=>k241 hu p7
   let p9:=fun hu=>k245 hu a1
   let p10:=nn (fun hu=>k29 p8 p9 hu)
   let p11:=fun hu=>k240 p10 hu
   let p12:=nn (fun hu=>k45 p4 hu p11)
   let p13:=fun hu=>k298 p12 hu
   let p14:=fun hu=>k309 p3 hu
   let p15:=fun hu=>k312 p7 hu
   let p16:=fun hu=>k119 hu a0
   let p17:=nn (fun hu=>k4 p5 p16 hu)
   let p18:=fun hu=>k123 p17 hu
   let p19:=nn (fun hu=>k63 p15 hu p18)
   let p20:=fun hu=>k319 hu p19
   let p21:=nn (fun hu=>k60 p14 p20 hu)
   let p22:=fun hu=>k323 p21 hu
   k68 p0 p13 p22
  have k868:c 48 = 1 → False :=fun a0=>
   let p0:=fun hu=>k867 hu a0
   let p1:=nn (fun hu=>k865 p0 hu a0)
   let p2:=fun hu=>k866 hu a0
   let p3:=fun hu=>k864 hu a0
   let p4:=fun hu=>k737 hu
   let p5:=nn (fun hu=>k53 hu p3 p4)
   let p6:=fun hu=>k107 hu p5
   let p7:=nn (fun hu=>k862 hu a0)
   let p8:=fun hu=>k330 hu p7
   let p9:=nn (fun hu=>k859 hu a0)
   let p10:=fun hu=>k37 hu p9
   let p11:=fun hu=>k566 hu p8 p4 p10
   let p12:=fun hu=>k843 hu p2 p6 p11
   k797 p1 p12 p2 p0
  have k869:c 40 = 2 → c 44 ≠ 0 → c 30 ≠ 0 → c 32 ≠ 1 → c 7 ≠ 2 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k845 a5 hu
   let p1:=fun hu=>k862 a1 hu
   let p2:=fun hu=>k800 hu a3 p0 p1 a0 a5 a4
   let p3:=nn (fun hu=>k43 a2 hu p2)
   let p4:=nn (fun hu=>k460 a0 p0 a4 hu a1)
   k292 p3 p4
  have k870:c 32 ≠ 1 → c 41 = 2 → c 2 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu a1
   let p1:=nn (fun hu=>k45 hu a0 p0)
   let p2:=fun hu=>k294 p1 hu
   let p3:=fun hu=>k274 a3 hu
   let p4:=nn (fun hu=>k53 p2 hu p3)
   let p5:=fun hu=>k310 p4 hu
   let p6:=fun hu=>k323 hu a1
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k318 p7 hu
   let p9:=fun hu=>k71 hu a1
   let p10:=fun hu=>k238 hu p1
   let p11:=fun hu=>k161 hu a1
   let p12:=fun hu=>k676 p11 hu
   let p13:=fun hu=>k203 hu a3
   let p14:=nn (fun hu=>k18 hu p12 p13)
   let p15:=fun hu=>k207 p14 hu
   let p16:=fun hu=>k868 hu
   let p17:=nn (fun hu=>k86 p15 p16 hu)
   let p18:=fun hu=>k246 hu p17
   let p19:=nn (fun hu=>k29 p10 hu p18)
   let p20:=fun hu=>k242 p19 hu
   let p21:=nn (fun hu=>k396 p9 hu p20 p8 p6)
   let p22:=nn (fun hu=>k410 p21 p20 hu)
   let p23:=fun hu=>k268 p22 hu
   let p24:=fun hu=>k219 hu p7
   let p25:=fun hu=>k300 p1 hu
   let p26:=fun hu=>k288 hu p1
   let p27:=fun hu=>k869 hu p25 p26 a0 p11 a3
   let p28:=fun hu=>k374 hu p27
   let p29:=fun hu=>k70 hu a1
   let p30:=fun hu=>k761 p25 p11 p29 p16 hu a3
   let p31:=fun hu=>k655 hu p27 p30 p16
   let p32:=fun hu=>k237 hu p17
   let p33:=nn (fun hu=>k27 p31 hu p32)
   let p34:=fun hu=>k230 p33 hu
   let p35:=nn (fun hu=>k511 p27 hu p34)
   let p36:=fun hu=>k182 hu p35
   let p37:=fun hu=>k356 p17 hu
   let p38:=nn (fun hu=>k88 p30 hu p37)
   let p39:=fun hu=>k211 hu p38
   let p40:=fun hu=>k582 hu p30 p27 p39
   let p41:=fun hu=>k654 hu p28 p36 p40
   let p42:=nn (fun hu=>k551 p27 p38 hu)
   let p43:=fun hu=>k338 hu p42
   let p44:=fun hu=>k478 hu p24 p41 p43
   let p45:=fun hu=>k395 hu p8 p23 p44
   let p46:=fun hu=>k198 p14 hu
   let p47:=nn (fun hu=>k21 p46 p39 hu)
   let p48:=fun hu=>k215 p47 hu
   let p49:=nn (fun hu=>k95 p40 hu p48)
   let p50:=fun hu=>k307 hu p49
   let p51:=nn (fun hu=>k4 a2 p44 hu)
   let p52:=fun hu=>k120 p51 hu
   k49 p45 p50 p52
  have k871:c 41 = 2 → c 2 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k161 hu a0
   let p1:=fun hu=>k676 p0 hu
   let p2:=fun hu=>k203 hu a2
   let p3:=nn (fun hu=>k18 hu p1 p2)
   let p4:=fun hu=>k198 p3 hu
   let p5:=nn (fun hu=>k870 hu a0 a1 a2)
   let p6:=fun hu=>k295 p5 hu
   let p7:=fun hu=>k239 hu p5
   let p8:=fun hu=>k207 p3 hu
   let p9:=fun hu=>k868 hu
   let p10:=nn (fun hu=>k86 p8 p9 hu)
   let p11:=fun hu=>k246 hu p10
   let p12:=nn (fun hu=>k29 hu p7 p11)
   let p13:=fun hu=>k241 p12 hu
   let p14:=fun hu=>k765 hu a1 p13 a2
   let p15:=fun hu=>k70 hu a0
   let p16:=fun hu=>k799 p6 p14 hu p0 p15
   let p17:=nn (fun hu=>k21 p4 hu p16)
   let p18:=fun hu=>k214 p17 hu
   let p19:=fun hu=>k766 hu p14 a2
   let p20:=nn (fun hu=>k95 hu p18 p19)
   let p21:=nn (fun hu=>k797 p20 hu a1 p14)
   let p22:=fun hu=>k274 a2 hu
   let p23:=nn (fun hu=>k53 hu p6 p22)
   let p24:=fun hu=>k107 hu p23
   let p25:=fun hu=>k211 p17 hu
   let p26:=fun hu=>k356 p10 hu
   let p27:=nn (fun hu=>k88 hu p25 p26)
   let p28:=fun hu=>k472 hu p0 p27 p9
   let p29:=fun hu=>k37 hu a2
   let p30:=fun hu=>k566 hu p28 p22 p29
   k843 p21 a1 p24 p30
  have k872:c 7 ≠ 2 → c 53 = 0 → c 41 ≠ 2 → c 27 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k845 a3 hu
   let p1:=nn (fun hu=>k68 p0 hu a2)
   let p2:=fun hu=>k160 hu p1
   let p3:=nn (fun hu=>k11 hu p2 a0)
   let p4:=fun hu=>k298 hu p1
   let p5:=fun hu=>k868 hu
   let p6:=nn (fun hu=>k487 p0 hu a0 a2)
   let p7:=fun hu=>k316 hu p1
   let p8:=nn (fun hu=>k418 p7 hu p0 a0)
   let p9:=fun hu=>k762 p6 p5 hu p4 p8 a3
   let p10:=fun hu=>k676 a0 hu
   let p11:=fun hu=>k203 hu a3
   let p12:=nn (fun hu=>k18 hu p10 p11)
   let p13:=fun hu=>k207 p12 hu
   let p14:=nn (fun hu=>k86 p13 p5 hu)
   let p15:=fun hu=>k356 p14 hu
   let p16:=nn (fun hu=>k88 p9 hu p15)
   let p17:=fun hu=>k211 hu p16
   let p18:=nn (fun hu=>k582 a1 p9 hu p17)
   let p19:=fun hu=>k800 hu p4 p0 p5 p18 a3 a0
   let p20:=nn (fun hu=>k523 p3 p19 hu)
   let p21:=fun hu=>k197 hu p18
   let p22:=nn (fun hu=>k642 hu p21)
   k133 p20 p22
  have k873:c 53 = 0 → c 2 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k871 hu a1 a2
   let p1:=nn (fun hu=>k872 hu a0 p0 a2)
   let p2:=fun hu=>k306 hu a0
   let p3:=fun hu=>k276 a2 hu
   let p4:=nn (fun hu=>k645 hu p3)
   let p5:=fun hu=>k282 hu p4
   let p6:=fun hu=>k681 hu
   let p7:=fun hu=>k203 hu a2
   let p8:=nn (fun hu=>k18 hu p6 p7)
   let p9:=fun hu=>k204 p8 hu
   let p10:=nn (fun hu=>k38 p9 p5 hu)
   let p11:=fun hu=>k149 hu p10
   let p12:=fun hu=>k530 hu p5 p11
   let p13:=fun hu=>k557 hu p2 p12 p11
   let p14:=fun hu=>k845 a2 hu
   let p15:=nn (fun hu=>k68 p14 hu p0)
   let p16:=fun hu=>k316 hu p15
   let p17:=fun hu=>k155 p1 hu
   let p18:=fun hu=>k467 hu p16 p17
   let p19:=nn (fun hu=>k34 hu p13 p18)
   let p20:=fun hu=>k760 hu p19 a2
   let p21:=nn (fun hu=>k797 a0 hu a1 p20)
   let p22:=fun hu=>k772 hu p18 p12 p11
   let p23:=nn (fun hu=>k863 p21 a1 p22 p17 p15 hu)
   let p24:=fun hu=>k274 a2 hu
   let p25:=fun hu=>k37 hu a2
   let p26:=nn (fun hu=>k566 p23 hu p24 p25)
   let p27:=fun hu=>k298 hu p15
   let p28:=fun hu=>k558 p23 hu p24 p25
   k571 p1 p26 p27 p28
  have k874:c 53 = 1 → c 11 ≠ 0 → c 42 ≠ 0 → c 8 ≠ 2 → c 2 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k822 a0 hu
   let p1:=fun hu=>k871 hu a4 a5
   let p2:=nn (fun hu=>k68 p0 hu p1)
   let p3:=fun hu=>k316 hu p2
   let p4:=fun hu=>k190 hu a0
   let p5:=nn (fun hu=>k15 a1 p4 hu)
   let p6:=fun hu=>k185 p5 hu
   let p7:=fun hu=>k274 a5 hu
   let p8:=fun hu=>k340 hu a0
   let p9:=fun hu=>k592 hu p6 p8
   let p10:=fun hu=>k37 hu a5
   let p11:=nn (fun hu=>k596 p7 a2 p9 p8 hu a4 p10)
   k781 p3 p6 p11 a4 a0
  have k875:c 40 ≠ 2 → c 7 = 2 → c 2 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k873 hu a2 a3
   let p1:=fun hu=>k130 hu a1
   let p2:=nn (fun hu=>k640 hu p1)
   let p3:=fun hu=>k127 p2 hu
   let p4:=fun hu=>k464 hu a0 p3
   let p5:=fun hu=>k681 hu
   let p6:=fun hu=>k203 hu a3
   let p7:=nn (fun hu=>k18 hu p5 p6)
   let p8:=fun hu=>k207 p7 hu
   let p9:=fun hu=>k868 hu
   let p10:=nn (fun hu=>k86 p8 p9 hu)
   let p11:=fun hu=>k237 hu p10
   let p12:=nn (fun hu=>k27 hu p4 p11)
   let p13:=nn (fun hu=>k655 p12 a0 hu p9)
   let p14:=fun hu=>k186 hu p13
   let p15:=fun hu=>k838 a1 hu a0
   let p16:=fun hu=>k155 a1 hu
   let p17:=fun hu=>k874 hu p14 p15 p16 a2 a3
   let p18:=nn (fun hu=>k95 p0 p17 hu)
   let p19:=nn (fun hu=>k766 p18 hu a3)
   let p20:=fun hu=>k119 hu p19
   let p21:=fun hu=>k198 p7 hu
   let p22:=fun hu=>k215 hu p18
   let p23:=nn (fun hu=>k21 p21 hu p22)
   let p24:=fun hu=>k37 hu a3
   k741 p20 p23 a3 p24 p15 a1
  have k876:c 53 = 2 → c 42 ≠ 0 → c 7 = 2 → c 27 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k681 hu
   let p1:=fun hu=>k203 hu a3
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k198 p2 hu
   let p4:=nn (fun hu=>k766 a0 hu a3)
   let p5:=fun hu=>k119 hu p4
   let p6:=fun hu=>k37 hu a3
   let p7:=fun hu=>k741 p5 hu a3 p6 a1 a2
   let p8:=fun hu=>k215 hu a0
   k21 p3 p7 p8
  have k877:c 53 = 1 → c 40 = 2 → c 35 ≠ 1 → c 2 ≠ 0 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k340 hu a0
   let p1:=fun hu=>k190 hu a0
   let p2:=nn (fun hu=>k816 a1 a4 hu a3 p0 p1)
   let p3:=fun hu=>k287 hu a1
   let p4:=fun hu=>k504 hu p1 p3
   let p5:=fun hu=>k781 a2 p4 hu a3 a0
   let p6:=fun hu=>k737 hu
   let p7:=nn (fun hu=>k53 hu p5 p6)
   k107 p2 p7
  have k878:c 7 = 2 → c 2 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k681 hu
   let p1:=fun hu=>k203 hu a2
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k198 p2 hu
   let p4:=fun hu=>k873 hu a1 a2
   let p5:=nn (fun hu=>k875 hu a0 a1 a2)
   let p6:=fun hu=>k845 a2 hu
   let p7:=fun hu=>k161 a0 hu
   let p8:=nn (fun hu=>k68 p6 hu p7)
   let p9:=fun hu=>k316 hu p8
   let p10:=fun hu=>k37 hu a2
   let p11:=fun hu=>k877 hu p5 p9 a1 p10
   let p12:=nn (fun hu=>k95 p4 p11 hu)
   let p13:=fun hu=>k215 hu p12
   let p14:=nn (fun hu=>k21 p3 hu p13)
   let p15:=fun hu=>k322 hu p8
   let p16:=nn (fun hu=>k876 p12 hu a0 a2)
   let p17:=fun hu=>k330 p16 hu
   let p18:=fun hu=>k868 hu
   let p19:=fun hu=>k333 p16 hu
   let p20:=nn (fun hu=>k766 p12 hu a2)
   let p21:=fun hu=>k119 hu p20
   k759 p14 p15 p17 p18 p19 a2 p21
  have k879:c 2 ≠ 0 → c 27 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k845 a1 hu
   let p1:=fun hu=>k871 hu a0 a1
   let p2:=nn (fun hu=>k68 p0 hu p1)
   let p3:=fun hu=>k322 hu p2
   let p4:=fun hu=>k878 hu a0 a1
   let p5:=fun hu=>k873 hu a0 a1
   let p6:=fun hu=>k681 hu
   let p7:=fun hu=>k203 hu a1
   let p8:=nn (fun hu=>k18 hu p6 p7)
   let p9:=fun hu=>k198 p8 hu
   let p10:=nn (fun hu=>k487 p0 hu p4 p1)
   let p11:=fun hu=>k868 hu
   let p12:=fun hu=>k298 hu p2
   let p13:=fun hu=>k316 hu p2
   let p14:=nn (fun hu=>k418 p13 hu p0 p4)
   let p15:=fun hu=>k762 p10 p11 hu p12 p14 a1
   let p16:=fun hu=>k207 p8 hu
   let p17:=nn (fun hu=>k86 p16 p11 hu)
   let p18:=fun hu=>k356 p17 hu
   let p19:=nn (fun hu=>k88 p15 hu p18)
   let p20:=fun hu=>k211 hu p19
   let p21:=nn (fun hu=>k21 p9 p20 hu)
   let p22:=fun hu=>k215 p21 hu
   let p23:=nn (fun hu=>k95 p5 hu p22)
   let p24:=fun hu=>k307 hu p23
   let p25:=fun hu=>k572 p0 p4 a0 p24 hu
   let p26:=nn (fun hu=>k60 hu p3 p25)
   let p27:=fun hu=>k219 hu p26
   let p28:=fun hu=>k801 p0 p11 hu p21 a1 p4 p24
   let p29:=nn (fun hu=>k814 p28 hu p15 p23)
   let p30:=fun hu=>k26 hu p29
   let p31:=fun hu=>k226 p29 hu
   let p32:=fun hu=>k478 hu p27 p30 p31
   let p33:=nn (fun hu=>k4 a0 p32 hu)
   let p34:=fun hu=>k570 p4 hu p32 p0 p1
   let p35:=nn (fun hu=>k49 p34 p24 hu)
   k120 p33 p35
  have k880:c 53 = 1 → c 7 ≠ 2 → c 53 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k822 a0 hu
   let p1:=fun hu=>k307 hu a0
   let p2:=fun hu=>k865 p1 a2 hu
   let p3:=nn (fun hu=>k879 hu a3)
   let p4:=nn (fun hu=>k803 hu a3 a1 p3 a0 a2)
   let p5:=nn (fun hu=>k761 hu a1 p0 p2 p4 a3)
   let p6:=fun hu=>k300 hu p5
   let p7:=fun hu=>k676 a1 hu
   let p8:=fun hu=>k203 hu a3
   let p9:=nn (fun hu=>k18 hu p7 p8)
   let p10:=fun hu=>k198 p9 hu
   let p11:=fun hu=>k214 hu a0
   let p12:=nn (fun hu=>k21 p10 p11 hu)
   let p13:=nn (fun hu=>k799 hu p1 p12 a1 p0)
   let p14:=fun hu=>k295 hu p13
   let p15:=nn (fun hu=>k45 p6 p14 hu)
   let p16:=fun hu=>k290 hu p15
   let p17:=fun hu=>k548 hu p4 p2
   let p18:=fun hu=>k523 hu p16 p17
   let p19:=fun hu=>k434 hu p14 p16 p0
   k11 p18 p19 a1
  have k881:c 7 ≠ 2 → c 53 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k676 a0 hu
   let p1:=fun hu=>k203 hu a2
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k198 p2 hu
   let p4:=fun hu=>k880 hu a0 a1 a2
   let p5:=nn (fun hu=>k95 a1 p4 hu)
   let p6:=fun hu=>k215 hu p5
   let p7:=nn (fun hu=>k21 p3 hu p6)
   let p8:=fun hu=>k868 hu
   let p9:=fun hu=>k211 p7 hu
   let p10:=fun hu=>k207 p2 hu
   let p11:=nn (fun hu=>k86 p10 p8 hu)
   let p12:=fun hu=>k356 p11 hu
   let p13:=nn (fun hu=>k88 hu p9 p12)
   let p14:=nn (fun hu=>k766 p5 hu a2)
   let p15:=nn (fun hu=>k879 hu a2)
   let p16:=fun hu=>k121 p15 hu
   let p17:=fun hu=>k5 p15 hu
   let p18:=fun hu=>k845 a2 hu
   let p19:=fun hu=>k308 hu p5
   let p20:=nn (fun hu=>k456 hu p16 a0 p17 p18 p19)
   let p21:=fun hu=>k763 p8 p13 hu p14 p20 a2
   let p22:=fun hu=>k274 a2 hu
   let p23:=nn (fun hu=>k53 hu p21 p22)
   let p24:=fun hu=>k309 p23 hu
   let p25:=fun hu=>k115 p15 hu
   let p26:=fun hu=>k472 hu a0 p13 p8
   let p27:=fun hu=>k37 hu a2
   let p28:=nn (fun hu=>k593 p22 hu p26 p21 p27)
   let p29:=fun hu=>k104 p28 hu
   let p30:=nn (fun hu=>k23 p25 hu p29)
   let p31:=fun hu=>k220 p30 hu
   let p32:=nn (fun hu=>k60 p24 p31 hu)
   let p33:=fun hu=>k320 p32 hu
   let p34:=nn (fun hu=>k462 p7 p33 hu a2 p19)
   let p35:=nn (fun hu=>k762 p34 p8 p13 hu p20 a2)
   let p36:=fun hu=>k323 p32 hu
   let p37:=nn (fun hu=>k68 p18 hu p36)
   k298 p35 p37
  have k882:c 7 = 2 → c 27 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k845 a1 hu
   let p1:=fun hu=>k161 a0 hu
   let p2:=nn (fun hu=>k68 p0 hu p1)
   let p3:=fun hu=>k316 hu p2
   let p4:=nn (fun hu=>k879 hu a1)
   let p5:=fun hu=>k118 p4 hu
   let p6:=fun hu=>k276 a1 hu
   let p7:=nn (fun hu=>k645 hu p6)
   let p8:=fun hu=>k282 hu p7
   let p9:=fun hu=>k681 hu
   let p10:=fun hu=>k203 hu a1
   let p11:=nn (fun hu=>k18 hu p9 p10)
   let p12:=fun hu=>k204 p11 hu
   let p13:=nn (fun hu=>k38 p12 p8 hu)
   let p14:=fun hu=>k149 hu p13
   let p15:=fun hu=>k530 hu p8 p14
   let p16:=fun hu=>k557 hu p5 p15 p14
   let p17:=fun hu=>k155 a0 hu
   let p18:=nn (fun hu=>k739 p3 p4 hu p16 p8 p17)
   let p19:=fun hu=>k760 p18 hu a1
   let p20:=fun hu=>k467 hu p3 p17
   k34 p19 p16 p20
  have k883:c 34 ≠ 1 → c 27 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k882 hu a1
   let p1:=nn (fun hu=>k881 p0 hu a1)
   let p2:=fun hu=>k274 a1 hu
   let p3:=nn (fun hu=>k879 hu a1)
   let p4:=fun hu=>k115 p3 hu
   let p5:=nn (fun hu=>k53 hu a0 p2)
   let p6:=fun hu=>k309 p5 hu
   let p7:=nn (fun hu=>k872 p0 p1 hu a1)
   let p8:=fun hu=>k323 hu p7
   let p9:=nn (fun hu=>k60 p6 hu p8)
   let p10:=fun hu=>k220 hu p9
   let p11:=nn (fun hu=>k23 p4 p10 hu)
   let p12:=fun hu=>k104 hu p11
   let p13:=fun hu=>k37 hu a1
   let p14:=nn (fun hu=>k593 p2 p12 hu a0 p13)
   let p15:=fun hu=>k432 p14 p0 hu
   let p16:=fun hu=>k232 hu p14
   let p17:=fun hu=>k868 hu
   let p18:=fun hu=>k455 hu p15 p16 p17
   let p19:=nn (fun hu=>k582 p1 p18 p15 hu)
   let p20:=fun hu=>k681 hu
   let p21:=fun hu=>k203 hu a1
   let p22:=nn (fun hu=>k18 hu p20 p21)
   let p23:=fun hu=>k207 p22 hu
   let p24:=nn (fun hu=>k86 p23 p17 hu)
   let p25:=fun hu=>k356 p24 hu
   let p26:=nn (fun hu=>k88 p18 hu p25)
   k211 p19 p26
  have k884:c 27 = 2 → False :=fun a0=>
   let p0:=fun hu=>k882 hu a0
   let p1:=nn (fun hu=>k881 p0 hu a0)
   let p2:=nn (fun hu=>k883 hu a0)
   let p3:=fun hu=>k295 hu p2
   let p4:=nn (fun hu=>k872 p0 p1 hu a0)
   let p5:=fun hu=>k299 hu p4
   let p6:=nn (fun hu=>k45 hu p3 p5)
   let p7:=fun hu=>k300 p6 hu
   let p8:=fun hu=>k845 a0 hu
   let p9:=fun hu=>k868 hu
   let p10:=fun hu=>k761 p7 p0 p8 p9 hu a0
   let p11:=fun hu=>k288 hu p6
   let p12:=fun hu=>k869 hu p7 p11 p3 p0 a0
   let p13:=fun hu=>k681 hu
   let p14:=fun hu=>k203 hu a0
   let p15:=nn (fun hu=>k18 hu p13 p14)
   let p16:=fun hu=>k207 p15 hu
   let p17:=nn (fun hu=>k86 p16 p9 hu)
   let p18:=fun hu=>k356 p17 hu
   let p19:=nn (fun hu=>k88 p10 hu p18)
   let p20:=fun hu=>k211 hu p19
   k582 p1 p10 p12 p20
  have k885:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k681 hu
   let p1:=fun hu=>k884 hu
   k394 a0 p0 p1
  have k886:c 7 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k884 hu
   let p1:=fun hu=>k854 hu
   k794 p0 a0 p1
  have k887:c 3 = 2 → False :=fun a0=>
   let p0:=fun hu=>k130 a0 hu
   k886 p0
  have k888:c 8 = 2 → False :=fun a0=>
   let p0:=fun hu=>k155 hu a0
   k886 p0
  have k889:c 41 = 2 → False :=fun a0=>
   let p0:=fun hu=>k161 hu a0
   let p1:=fun hu=>k70 hu a0
   let p2:=nn (fun hu=>k794 hu p0 p1)
   k884 p2
  have k890:c 41 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k854 hu
   let p1:=fun hu=>k889 hu
   k68 p0 a0 p1
  have k891:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k640 p0 hu)
   k887 p1
  have k892:c 32 = 1 → False :=fun a0=>
   let p0:=fun hu=>k298 a0 hu
   k890 p0
  have k893:c 35 = 1 → False :=fun a0=>
   let p0:=fun hu=>k316 a0 hu
   k890 p0
  have k894:c 37 = 1 → False :=fun a0=>
   let p0:=fun hu=>k322 a0 hu
   k890 p0
  have k895:c 25 = 2 → False :=fun a0=>
   let p0:=fun hu=>k893 hu
   let p1:=fun hu=>k888 hu
   k467 a0 p0 p1
  have k896:c 49 ≠ 0 → c 16 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k886 hu)
   let p1:=fun hu=>k211 a1 hu
   let p2:=nn (fun hu=>k88 a0 p1 hu)
   let p3:=fun hu=>k329 hu p2
   let p4:=fun hu=>k891 hu
   let p5:=fun hu=>k464 hu p3 p4
   let p6:=fun hu=>k868 hu
   let p7:=fun hu=>k655 hu p3 a0 p6
   let p8:=nn (fun hu=>k27 p7 p5 hu)
   let p9:=fun hu=>k234 p8 hu
   let p10:=nn (fun hu=>k397 p0 hu p5 p9)
   let p11:=fun hu=>k892 hu
   let p12:=fun hu=>k356 hu p2
   let p13:=nn (fun hu=>k86 hu p6 p12)
   let p14:=fun hu=>k357 p13 hu
   let p15:=nn (fun hu=>k543 p10 p11 p14 p7 p3 hu)
   let p16:=fun hu=>k273 p15 hu
   let p17:=nn (fun hu=>k469 p2 p0 p11 p6 hu)
   let p18:=fun hu=>k258 hu p17
   let p19:=fun hu=>k571 p0 hu p11 p3
   let p20:=fun hu=>k207 hu p13
   let p21:=nn (fun hu=>k430 p15 p20 p6 hu)
   let p22:=fun hu=>k347 hu p21
   let p23:=fun hu=>k278 p15 hu
   let p24:=fun hu=>k813 hu p19 p22 p23
   let p25:=nn (fun hu=>k33 p18 hu p24)
   let p26:=fun hu=>k261 p25 hu
   let p27:=nn (fun hu=>k648 p26 hu)
   let p28:=nn (fun hu=>k757 p16 hu p27 a1)
   let p29:=fun hu=>k119 p28 hu
   let p30:=fun hu=>k342 p17 hu
   let p31:=fun hu=>k22 a1 hu
   let p32:=nn (fun hu=>k751 p28 p29 hu p30 p19 p0 p2 p31 a0 p23)
   let p33:=fun hu=>k122 p28 hu
   let p34:=fun hu=>k737 hu
   let p35:=nn (fun hu=>k53 hu p16 p34)
   let p36:=fun hu=>k309 p35 hu
   let p37:=fun hu=>k894 hu
   let p38:=nn (fun hu=>k60 p36 p37 hu)
   let p39:=fun hu=>k320 p38 hu
   let p40:=nn (fun hu=>k63 hu p33 p39)
   k312 p32 p40
  have k897:c 16 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k896 hu a0)
   let p1:=fun hu=>k868 hu
   let p2:=fun hu=>k22 a0 hu
   let p3:=nn (fun hu=>k440 p0 hu p1 p2)
   let p4:=fun hu=>k201 p3 hu
   let p5:=fun hu=>k884 hu
   let p6:=nn (fun hu=>k36 p4 hu p5)
   let p7:=fun hu=>k273 p6 hu
   let p8:=fun hu=>k737 hu
   let p9:=nn (fun hu=>k53 hu p7 p8)
   let p10:=fun hu=>k107 hu p9
   let p11:=fun hu=>k255 hu p9
   let p12:=fun hu=>k278 p6 hu
   let p13:=fun hu=>k354 hu p0
   let p14:=nn (fun hu=>k86 p13 p1 hu)
   let p15:=fun hu=>k359 p14 hu
   let p16:=nn (fun hu=>k91 hu p12 p15)
   let p17:=fun hu=>k333 hu p16
   let p18:=fun hu=>k280 p6 hu
   let p19:=nn (fun hu=>k646 p18 hu)
   let p20:=fun hu=>k349 hu p19
   let p21:=fun hu=>k813 hu p17 p20 p12
   let p22:=nn (fun hu=>k33 p11 hu p21)
   let p23:=fun hu=>k261 p22 hu
   let p24:=nn (fun hu=>k648 p23 hu)
   let p25:=nn (fun hu=>k757 p7 hu p24 a0)
   let p26:=fun hu=>k122 p25 hu
   let p27:=fun hu=>k309 p9 hu
   let p28:=fun hu=>k894 hu
   let p29:=nn (fun hu=>k60 p27 p28 hu)
   let p30:=fun hu=>k320 p29 hu
   let p31:=nn (fun hu=>k63 hu p26 p30)
   let p32:=fun hu=>k324 p31 hu
   let p33:=fun hu=>k119 p25 hu
   let p34:=fun hu=>k312 hu p31
   let p35:=fun hu=>k345 hu p16
   k744 a0 p10 p32 p30 p25 p33 p34 p35 p17 p12
  have k898:c 49 = 0 → False :=fun a0=>
   let p0:=fun hu=>k681 hu
   let p1:=fun hu=>k210 hu a0
   let p2:=fun hu=>k897 hu
   let p3:=nn (fun hu=>k21 p1 p2 hu)
   let p4:=fun hu=>k200 hu p3
   let p5:=nn (fun hu=>k18 hu p0 p4)
   let p6:=fun hu=>k201 p5 hu
   let p7:=fun hu=>k884 hu
   let p8:=nn (fun hu=>k36 p6 hu p7)
   let p9:=fun hu=>k273 p8 hu
   let p10:=fun hu=>k737 hu
   let p11:=nn (fun hu=>k53 hu p9 p10)
   let p12:=fun hu=>k278 p8 hu
   let p13:=fun hu=>k354 hu a0
   let p14:=fun hu=>k868 hu
   let p15:=nn (fun hu=>k86 p13 p14 hu)
   let p16:=fun hu=>k359 p15 hu
   let p17:=nn (fun hu=>k91 hu p12 p16)
   let p18:=fun hu=>k333 hu p17
   let p19:=fun hu=>k280 p8 hu
   let p20:=nn (fun hu=>k646 p19 hu)
   let p21:=fun hu=>k349 hu p20
   let p22:=fun hu=>k813 hu p18 p21 p12
   let p23:=nn (fun hu=>k380 p11 hu p22)
   let p24:=fun hu=>k103 p23 hu
   let p25:=fun hu=>k309 p11 hu
   let p26:=fun hu=>k894 hu
   let p27:=nn (fun hu=>k60 p25 p26 hu)
   let p28:=fun hu=>k221 hu p27
   let p29:=nn (fun hu=>k23 hu p24 p28)
   let p30:=nn (fun hu=>k475 p27 p9 hu p22)
   let p31:=fun hu=>k227 p30 hu
   let p32:=nn (fun hu=>k647 p31 hu)
   let p33:=fun hu=>k353 hu p32
   let p34:=fun hu=>k115 hu p29
   let p35:=fun hu=>k215 p3 hu
   let p36:=fun hu=>k225 p30 hu
   let p37:=fun hu=>k320 p27 hu
   let p38:=fun hu=>k885 hu
   let p39:=nn (fun hu=>k856 hu a0 p33 p34 p35 p36 p37 p38)
   let p40:=fun hu=>k339 hu p39
   let p41:=fun hu=>k255 hu p11
   let p42:=nn (fun hu=>k33 p41 hu p22)
   let p43:=fun hu=>k261 p42 hu
   let p44:=nn (fun hu=>k648 p43 hu)
   let p45:=nn (fun hu=>k755 p29 p7 hu p40 p44)
   let p46:=fun hu=>k345 hu p17
   let p47:=fun hu=>k107 hu p11
   let p48:=nn (fun hu=>k857 a0 p33 p29 p44 p36 p46 p18 hu p37 p47 p7 p12)
   let p49:=fun hu=>k312 p48 hu
   let p50:=nn (fun hu=>k63 p49 hu p37)
   k122 p45 p50
  have k899:c 49 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k886 hu)
   let p1:=fun hu=>k329 hu a0
   let p2:=fun hu=>k891 hu
   let p3:=fun hu=>k464 hu p1 p2
   let p4:=fun hu=>k868 hu
   let p5:=fun hu=>k356 hu a0
   let p6:=nn (fun hu=>k86 hu p4 p5)
   let p7:=fun hu=>k235 hu p6
   let p8:=nn (fun hu=>k27 p7 p3 hu)
   let p9:=fun hu=>k234 p8 hu
   let p10:=nn (fun hu=>k397 p0 hu p3 p9)
   let p11:=fun hu=>k892 hu
   let p12:=fun hu=>k357 p6 hu
   let p13:=nn (fun hu=>k543 p10 p11 p12 p7 p1 hu)
   let p14:=fun hu=>k273 p13 hu
   let p15:=fun hu=>k737 hu
   let p16:=nn (fun hu=>k53 hu p14 p15)
   let p17:=fun hu=>k309 p16 hu
   let p18:=fun hu=>k894 hu
   let p19:=nn (fun hu=>k60 p17 p18 hu)
   let p20:=fun hu=>k320 p19 hu
   let p21:=fun hu=>k374 hu p1
   let p22:=fun hu=>k188 hu a0
   let p23:=fun hu=>k90 hu a0
   let p24:=fun hu=>k896 p23 hu
   let p25:=fun hu=>k212 hu a0
   let p26:=nn (fun hu=>k21 hu p24 p25)
   let p27:=fun hu=>k213 p26 hu
   let p28:=fun hu=>k654 hu p21 p22 p27
   let p29:=nn (fun hu=>k469 a0 p0 p11 p4 hu)
   let p30:=fun hu=>k80 p29 hu
   let p31:=fun hu=>k884 hu
   let p32:=fun hu=>k792 p28 p30 p14 hu p31
   let p33:=fun hu=>k342 p29 hu
   let p34:=fun hu=>k278 p13 hu
   let p35:=fun hu=>k747 p24 hu p33 a0 p25 p23 p34
   let p36:=fun hu=>k571 p0 hu p11 p1
   let p37:=fun hu=>k198 hu p26
   let p38:=nn (fun hu=>k430 p13 p37 p4 hu)
   let p39:=fun hu=>k347 hu p38
   let p40:=fun hu=>k813 hu p36 p39 p34
   k383 p16 p20 p32 p35 p40
  have k900:c 49 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k898 hu
   let p1:=fun hu=>k899 hu
   k88 p0 a0 p1
  have k901:c 11 = 1 → False :=fun a0=>
   let p0:=fun hu=>k187 a0 hu
   k900 p0
  have k902:c 40 = 1 → False :=fun a0=>
   let p0:=fun hu=>k328 a0 hu
   k900 p0
  have k903:c 42 ≠ 0 → c 34 ≠ 1 → c 16 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k213 a2 hu
   let p1:=fun hu=>k868 hu
   let p2:=fun hu=>k198 hu a2
   let p3:=fun hu=>k210 a2 hu
   let p4:=fun hu=>k671 p3 hu
   let p5:=nn (fun hu=>k18 p2 p4 hu)
   let p6:=fun hu=>k209 p5 hu
   let p7:=nn (fun hu=>k86 hu p1 p6)
   let p8:=fun hu=>k235 hu p7
   let p9:=fun hu=>k735 a2 hu
   let p10:=nn (fun hu=>k53 hu a1 p9)
   let p11:=fun hu=>k272 hu p10
   let p12:=fun hu=>k883 a1 hu
   let p13:=nn (fun hu=>k36 p11 hu p12)
   let p14:=nn (fun hu=>k430 p13 p2 p1 hu)
   let p15:=fun hu=>k335 hu p14
   let p16:=nn (fun hu=>k72 a0 hu p15)
   let p17:=fun hu=>k233 hu p16
   let p18:=nn (fun hu=>k27 p8 p17 hu)
   let p19:=fun hu=>k231 p18 hu
   let p20:=fun hu=>k309 p10 hu
   let p21:=fun hu=>k894 hu
   let p22:=nn (fun hu=>k60 p20 p21 hu)
   let p23:=fun hu=>k347 hu p14
   let p24:=fun hu=>k278 p13 hu
   let p25:=fun hu=>k813 hu a0 p23 p24
   let p26:=nn (fun hu=>k475 p22 a1 hu p25)
   let p27:=fun hu=>k26 p26 hu
   let p28:=fun hu=>k814 p19 p27 p3 hu
   let p29:=fun hu=>k255 hu p10
   let p30:=nn (fun hu=>k33 p29 hu p25)
   let p31:=fun hu=>k261 p30 hu
   let p32:=nn (fun hu=>k648 p31 hu)
   let p33:=fun hu=>k501 hu p32
   k95 p0 p28 p33
  have k904:c 53 ≠ 2 → c 34 ≠ 1 → c 16 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k141 hu a2
   let p1:=fun hu=>k213 a2 hu
   let p2:=nn (fun hu=>k95 p1 hu a0)
   let p3:=fun hu=>k307 hu p2
   let p4:=fun hu=>k895 hu
   let p5:=fun hu=>k735 a2 hu
   let p6:=nn (fun hu=>k53 hu a1 p5)
   let p7:=fun hu=>k892 hu
   let p8:=nn (fun hu=>k903 hu a1 a2)
   let p9:=fun hu=>k330 p8 hu
   let p10:=nn (fun hu=>k422 p6 p7 p9 hu)
   let p11:=fun hu=>k309 p6 hu
   let p12:=fun hu=>k894 hu
   let p13:=nn (fun hu=>k60 p11 p12 hu)
   let p14:=fun hu=>k107 hu p6
   let p15:=fun hu=>k340 hu p2
   let p16:=nn (fun hu=>k810 p10 p13 p8 a2 p14 hu p15 p3 a0)
   let p17:=fun hu=>k320 p13 hu
   let p18:=nn (fun hu=>k554 p3 p4 p16 p17 hu)
   let p19:=fun hu=>k148 hu p18
   let p20:=fun hu=>k118 p16 hu
   let p21:=nn (fun hu=>k49 p20 p3 hu)
   let p22:=fun hu=>k152 hu p21
   k9 p0 p19 p22
  have k905:c 34 ≠ 1 → c 16 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k210 a1 hu
   let p1:=nn (fun hu=>k904 hu a0 a1)
   let p2:=nn (fun hu=>k886 hu)
   let p3:=nn (fun hu=>k903 hu a0 a1)
   let p4:=fun hu=>k291 hu p3
   let p5:=fun hu=>k74 p3 hu
   let p6:=nn (fun hu=>k397 p2 p4 hu p5)
   let p7:=fun hu=>k891 hu
   let p8:=nn (fun hu=>k464 p6 hu p7)
   let p9:=nn (fun hu=>k849 p0 hu p1 p8)
   let p10:=fun hu=>k85 p9 hu
   let p11:=nn (fun hu=>k649 p8 hu p0 p1)
   let p12:=fun hu=>k77 p11 hu
   let p13:=fun hu=>k592 hu p10 p12
   let p14:=fun hu=>k735 a1 hu
   let p15:=nn (fun hu=>k53 hu a0 p14)
   let p16:=fun hu=>k107 hu p15
   let p17:=fun hu=>k124 hu p11
   let p18:=nn (fun hu=>k601 hu p13 p16 p12 p17)
   let p19:=fun hu=>k892 hu
   let p20:=fun hu=>k330 p3 hu
   let p21:=nn (fun hu=>k422 p15 p19 p20 hu)
   let p22:=fun hu=>k193 hu p21
   let p23:=nn (fun hu=>k641 hu p22)
   k100 p18 p23
  have k906:c 53 = 2 → c 40 = 2 → c 0 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k901 hu
   let p1:=fun hu=>k287 hu a1
   let p2:=fun hu=>k504 hu p0 p1
   let p3:=nn (fun hu=>k553 a0 p0 hu p2)
   let p4:=fun hu=>k124 hu p3
   let p5:=fun hu=>k77 p3 hu
   let p6:=fun hu=>k592 hu p2 p5
   let p7:=nn (fun hu=>k773 hu a2 p6 p4 p5)
   let p8:=fun hu=>k117 hu p7
   let p9:=nn (fun hu=>k4 p4 hu p8)
   let p10:=fun hu=>k119 p9 hu
   let p11:=fun hu=>k308 hu a0
   let p12:=nn (fun hu=>k49 hu p10 p11)
   let p13:=nn (fun hu=>k890 hu)
   let p14:=fun hu=>k888 hu
   let p15:=fun hu=>k221 p7 hu
   let p16:=fun hu=>k122 p9 hu
   let p17:=nn (fun hu=>k425 p13 p14 p15 hu p16)
   k303 p12 p17
  have k907:c 40 = 2 → c 16 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k893 hu
   let p1:=fun hu=>k901 hu
   let p2:=fun hu=>k287 hu a0
   let p3:=fun hu=>k504 hu p1 p2
   let p4:=nn (fun hu=>k905 hu a1)
   let p5:=fun hu=>k213 a1 hu
   let p6:=fun hu=>k108 hu p4
   let p7:=fun hu=>k906 hu a0 p6
   let p8:=nn (fun hu=>k95 p5 hu p7)
   let p9:=nn (fun hu=>k781 p0 p3 p4 hu p8)
   let p10:=fun hu=>k307 hu p8
   let p11:=fun hu=>k118 p9 hu
   let p12:=fun hu=>k141 hu a1
   let p13:=nn (fun hu=>k49 p11 p10 hu)
   let p14:=fun hu=>k152 hu p13
   let p15:=nn (fun hu=>k9 p12 hu p14)
   let p16:=fun hu=>k145 p15 hu
   let p17:=fun hu=>k557 hu p11 p16 p14
   let p18:=fun hu=>k148 p15 hu
   let p19:=fun hu=>k888 hu
   k739 p0 p9 p10 p17 p18 p19
  have k908:c 16 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k886 hu)
   let p1:=fun hu=>k907 hu a0
   let p2:=fun hu=>k891 hu
   let p3:=fun hu=>k464 hu p1 p2
   let p4:=fun hu=>k902 hu
   let p5:=nn (fun hu=>k67 hu p4 p1)
   let p6:=fun hu=>k229 hu p5
   let p7:=nn (fun hu=>k27 p6 p3 hu)
   let p8:=fun hu=>k234 p7 hu
   let p9:=nn (fun hu=>k397 p0 hu p3 p8)
   let p10:=fun hu=>k892 hu
   let p11:=nn (fun hu=>k905 hu a0)
   let p12:=fun hu=>k273 hu p11
   let p13:=fun hu=>k884 hu
   let p14:=nn (fun hu=>k36 hu p12 p13)
   let p15:=fun hu=>k277 p14 hu
   k543 p9 p10 p15 p6 p1 p12
  have k909:c 16 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k908 hu
   let p1:=fun hu=>k897 hu
   k21 p0 p1 a0
  have k910:c 15 = 2 → False :=fun a0=>
   let p0:=fun hu=>k200 a0 hu
   k909 p0
  have k911:c 53 = 2 → False :=fun a0=>
   let p0:=fun hu=>k215 hu a0
   k909 p0
  have k912:c 6 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k909 hu)
   let p1:=fun hu=>k885 hu
   k691 p0 a0 p1
  have k913:c 15 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k681 hu
   let p1:=fun hu=>k910 hu
   k18 a0 p0 p1
  have k914:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k144 hu a0
   k912 p0
  have k915:c 28 = 0 → False :=fun a0=>
   let p0:=fun hu=>k147 hu a0
   let p1:=fun hu=>k39 a0 hu
   let p2:=fun hu=>k691 hu p0 p1
   k909 p2
  have k916:c 33 = 0 → False :=fun a0=>
   let p0:=fun hu=>k150 hu a0
   k912 p0
  have k917:c 27 = 0 → False :=fun a0=>
   let p0:=fun hu=>k201 hu a0
   k913 p0
  have k918:c 48 = 0 → False :=fun a0=>
   let p0:=fun hu=>k207 hu a0
   k913 p0
  have k919:c 26 = 2 → False :=fun a0=>
   let p0:=fun hu=>k112 hu a0
   let p1:=nn (fun hu=>k639 hu p0)
   let p2:=fun hu=>k915 hu
   let p3:=fun hu=>k885 hu
   let p4:=nn (fun hu=>k38 p2 hu p3)
   k113 p1 p4
  have k920:c 26 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k914 hu
   let p1:=fun hu=>k919 hu
   k35 p0 a0 p1
  have k921:c 27 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k917 hu
   let p1:=fun hu=>k884 hu
   k36 p0 a0 p1
  have k922:c 48 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k918 hu
   let p1:=fun hu=>k868 hu
   k86 p0 p1 a0
  have k923:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k270 hu a0
   k920 p0
  have k924:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k273 hu a0
   k921 p0
  have k925:c 50 = 1 → False :=fun a0=>
   let p0:=fun hu=>k278 hu a0
   k921 p0
  have k926:c 51 = 1 → False :=fun a0=>
   let p0:=fun hu=>k280 hu a0
   k921 p0
  have k927:c 50 = 2 → False :=fun a0=>
   let p0:=fun hu=>k359 hu a0
   k922 p0
  have k928:c 34 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k924 hu
   let p1:=fun hu=>k737 hu
   k53 a0 p0 p1
  have k929:c 50 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k925 hu
   let p1:=fun hu=>k927 hu
   k91 a0 p0 p1
  have k930:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k309 hu a0
   k928 p0
  have k931:c 45 = 2 → False :=fun a0=>
   let p0:=fun hu=>k349 a0 hu
   let p1:=nn (fun hu=>k646 hu p0)
   k926 p1
  have k932:c 45 = 0 → False :=fun a0=>
   let p0:=fun hu=>k345 a0 hu
   k929 p0
  have k933:c 37 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k930 hu
   let p1:=fun hu=>k894 hu
   k60 p0 p1 a0
  have k934:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k932 hu
   let p1:=fun hu=>k931 hu
   let p2:=nn (fun hu=>k82 p0 hu p1)
   let p3:=fun hu=>k262 a0 hu
   let p4:=nn (fun hu=>k648 hu p3)
   k350 p2 p4
  have k935:c 17 = 2 → False :=fun a0=>
   let p0:=fun hu=>k221 a0 hu
   k933 p0
  have k936:c 39 = 2 → False :=fun a0=>
   let p0:=fun hu=>k320 hu a0
   k933 p0
  have k937:c 0 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k928 hu)
   let p1:=fun hu=>k934 hu
   k380 p0 a0 p1
  have k938:c 18 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k933 hu)
   let p1:=fun hu=>k924 hu
   let p2:=fun hu=>k934 hu
   k475 p0 p1 a0 p2
  have k939:c 17 = 1 → False :=fun a0=>
   let p0:=fun hu=>k103 hu a0
   k937 p0
  have k940:c 43 = 1 → False :=fun a0=>
   let p0:=fun hu=>k225 hu a0
   k938 p0
  have k941:c 17 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k939 hu
   let p1:=fun hu=>k935 hu
   k23 a0 p0 p1
  have k942:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k115 a0 hu
   k941 p0
  have k943:c 33 = 2 → False :=fun a0=>
   let p0:=fun hu=>k923 hu
   let p1:=fun hu=>k305 a0 hu
   let p2:=nn (fun hu=>k83 hu p0 p1)
   let p3:=fun hu=>k324 hu p2
   let p4:=fun hu=>k942 hu
   let p5:=fun hu=>k120 hu a0
   let p6:=nn (fun hu=>k4 p4 hu p5)
   let p7:=fun hu=>k122 p6 hu
   let p8:=fun hu=>k936 hu
   k63 p3 p7 p8
  have k944:c 33 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k916 hu
   let p1:=fun hu=>k943 hu
   k49 p0 a0 p1
  have k945:c 2 = 1 → False :=fun a0=>
   let p0:=fun hu=>k119 a0 hu
   k944 p0
  have k946:c 53 = 1 → False :=fun a0=>
   let p0:=fun hu=>k307 hu a0
   k944 p0
  have k947:c 43 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k942 hu
   let p1:=fun hu=>k945 hu
   let p2:=nn (fun hu=>k4 p0 p1 hu)
   let p3:=fun hu=>k940 hu
   let p4:=nn (fun hu=>k76 a0 p3 hu)
   k126 p2 p4
  have k948:c 53 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k946 hu
   let p1:=fun hu=>k911 hu
   k95 a0 p0 p1
  have k949:False :=
   let p0:=nn (fun hu=>k947 hu)
   let p1:=nn (fun hu=>k948 hu)
   k339 p0 p1
  exact k949
