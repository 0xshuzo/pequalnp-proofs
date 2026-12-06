import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27694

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

end PEqualNP.Outside.L_lib_27694

open PEqualNP.Outside.L_lib_27694 in
theorem PEqualNP.Outside.L_lib_27694 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 25), (0, 48), (0, 57), (1, 7), (1, 11), (1, 13), (1, 31), (2, 4), (2, 5), (2, 44), (3, 23), (3, 29), (4, 6), (4, 9), (4, 16), (4, 19), (4, 28), (4, 49), (5, 9), (5, 15), (5, 38), (6, 44), (6, 46), (7, 18), (7, 22), (7, 30), (8, 11), (8, 34), (8, 51), (8, 54), (9, 50), (10, 13), (10, 25), (10, 48), (10, 56), (11, 18), (11, 41), (12, 20), (12, 25), (12, 37), (12, 57), (13, 28), (13, 33), (14, 29), (14, 40), (14, 55), (15, 16), (15, 44), (15, 49), (16, 38), (17, 20), (17, 42), (17, 52), (17, 57), (18, 27), (18, 34), (19, 38), (19, 46), (20, 24), (20, 45), (21, 34), (21, 45), (21, 54), (21, 58), (22, 31), (22, 39), (22, 53), (23, 26), (23, 52), (23, 57), (24, 37), (24, 40), (24, 55), (25, 33), (26, 29), (26, 35), (27, 30), (27, 42), (27, 52), (28, 50), (28, 51), (28, 56), (29, 32), (29, 43), (29, 47), (29, 48), (29, 51), (29, 54), (29, 56), (29, 58), (30, 35), (30, 53), (31, 33), (31, 36), (32, 35), (32, 53), (33, 37), (34, 42), (35, 52), (36, 37), (36, 39), (36, 55), (38, 50), (39, 43), (39, 47), (40, 45), (40, 58), (41, 44), (41, 46), (41, 49), (42, 45), (43, 53), (46, 50), (47, 55)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 3) (col0 29) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 25), (0, 48), (0, 57), (1, 7), (1, 11), (1, 13), (1, 31), (2, 4), (2, 5), (2, 44), (3, 23), (3, 29), (4, 6), (4, 9), (4, 16), (4, 19), (4, 28), (4, 49), (5, 9), (5, 15), (5, 38), (6, 44), (6, 46), (7, 18), (7, 22), (7, 30), (8, 11), (8, 34), (8, 51), (8, 54), (9, 50), (10, 13), (10, 25), (10, 48), (10, 56), (11, 18), (11, 41), (12, 20), (12, 25), (12, 37), (12, 57), (13, 28), (13, 33), (14, 29), (14, 40), (14, 55), (15, 16), (15, 44), (15, 49), (16, 38), (17, 20), (17, 42), (17, 52), (17, 57), (18, 27), (18, 34), (19, 38), (19, 46), (20, 24), (20, 45), (21, 34), (21, 45), (21, 54), (21, 58), (22, 31), (22, 39), (22, 53), (23, 26), (23, 52), (23, 57), (24, 37), (24, 40), (24, 55), (25, 33), (26, 29), (26, 35), (27, 30), (27, 42), (27, 52), (28, 50), (28, 51), (28, 56), (29, 32), (29, 43), (29, 47), (29, 48), (29, 51), (29, 54), (29, 56), (29, 58), (30, 35), (30, 53), (31, 33), (31, 36), (32, 35), (32, 53), (33, 37), (34, 42), (35, 52), (36, 37), (36, 39), (36, 55), (38, 50), (39, 43), (39, 47), (40, 45), (40, 58), (41, 44), (41, 46), (41, 49), (42, 45), (43, 53), (46, 50), (47, 55)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 3) (col0 29) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 3 = 0 := perm_left (col0 3) (col0 29)
  have cv0 : c 29 = 1 := perm_right (col0 3) (col0 29) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨e109, h⟩ := peel h
  have ⟨e110, h⟩ := peel h
  have ⟨e111, h⟩ := peel h
  have ⟨e112, h⟩ := peel h
  have ⟨e113, h⟩ := peel h
  have e114 := (peel h).1
  have k0 : c 3 ≠ 0 → False := fun h => h cu0
  have k1 : c 29 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 1 = 0 → c 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k5 : c 1 = 0 → c 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k6 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 4 = 0 → c 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k12 : c 7 = 0 → c 7 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k13 : c 7 = 1 → c 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k14 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k17 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k18 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k20 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k21 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k22 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k23 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k24 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k25 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k26 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k27 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k28 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k29 : c 17 = 1 → c 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k30 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k31 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k32 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k33 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k34 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k35 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k36 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k38 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k39 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k40 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k41 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k42 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k43 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k44 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k45 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k46 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k47 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k48 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k49 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k50 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k51 : c 27 = 1 → c 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k52 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k53 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k54 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k55 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k56 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k57 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k59 : c 31 = 0 → c 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k60 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k61 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k62 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k63 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k64 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k65 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k66 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k67 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k68 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k69 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k70 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k71 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k72 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k73 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k74 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k75 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k76 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k77 : c 41 = 0 → c 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k78 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k79 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k80 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k81 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k82 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k83 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k84 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k85 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k86 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k87 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k88 : c 50 = 1 → c 50 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k89 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k90 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k91 : c 52 = 1 → c 52 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k92 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k93 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k94 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k95 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k96 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k97 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k98 : c 0 = 0 → c 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k99 : c 0 = 1 → c 25 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k100 : c 0 = 2 → c 25 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k101 : c 0 = 2 → c 48 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k102 : c 0 = 1 → c 57 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k103 : c 0 = 2 → c 57 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k104 : c 1 = 0 → c 7 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k105 : c 1 = 1 → c 7 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k106 : c 1 = 2 → c 7 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k107 : c 1 = 0 → c 11 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k108 : c 1 = 1 → c 11 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k109 : c 1 = 2 → c 11 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k110 : c 1 = 0 → c 13 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k111 : c 1 = 1 → c 13 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k112 : c 1 = 2 → c 13 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k113 : c 1 = 0 → c 31 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k114 : c 1 = 1 → c 31 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k115 : c 1 = 2 → c 31 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k116 : c 2 = 0 → c 4 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k117 : c 2 = 1 → c 4 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k118 : c 2 = 2 → c 4 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k119 : c 2 = 0 → c 5 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k120 : c 2 = 1 → c 5 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k121 : c 2 = 2 → c 5 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k122 : c 2 = 0 → c 44 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k123 : c 2 = 1 → c 44 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k124 : c 2 = 2 → c 44 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k125 : c 3 = 0 → c 23 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k126 : c 4 = 0 → c 6 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k127 : c 4 = 1 → c 6 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k128 : c 4 = 2 → c 6 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k129 : c 4 = 0 → c 9 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k130 : c 4 = 1 → c 9 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k131 : c 4 = 2 → c 9 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k132 : c 4 = 0 → c 16 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k133 : c 4 = 1 → c 16 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k134 : c 4 = 2 → c 16 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k135 : c 4 = 0 → c 19 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k136 : c 4 = 1 → c 19 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k137 : c 4 = 2 → c 19 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k138 : c 4 = 0 → c 28 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k139 : c 4 = 1 → c 28 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k140 : c 4 = 2 → c 28 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k141 : c 4 = 0 → c 49 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k142 : c 4 = 1 → c 49 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k143 : c 4 = 2 → c 49 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k144 : c 5 = 0 → c 9 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k145 : c 5 = 1 → c 9 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k146 : c 5 = 2 → c 9 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k147 : c 5 = 0 → c 15 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k148 : c 5 = 1 → c 15 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k149 : c 5 = 2 → c 15 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k150 : c 5 = 0 → c 38 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k151 : c 5 = 1 → c 38 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k152 : c 5 = 2 → c 38 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k153 : c 6 = 0 → c 44 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k154 : c 6 = 1 → c 44 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k155 : c 6 = 2 → c 44 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k156 : c 6 = 0 → c 46 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k157 : c 6 = 1 → c 46 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k158 : c 6 = 2 → c 46 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k159 : c 7 = 0 → c 18 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k160 : c 7 = 1 → c 18 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k161 : c 7 = 2 → c 18 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k162 : c 7 = 0 → c 22 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k163 : c 7 = 1 → c 22 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k164 : c 7 = 2 → c 22 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k165 : c 7 = 0 → c 30 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k166 : c 7 = 1 → c 30 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k167 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k168 : c 8 = 0 → c 11 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k169 : c 8 = 1 → c 11 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k170 : c 8 = 2 → c 11 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k171 : c 8 = 0 → c 34 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k172 : c 8 = 1 → c 34 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k173 : c 8 = 2 → c 34 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k174 : c 8 = 0 → c 51 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k175 : c 8 = 2 → c 51 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k176 : c 8 = 0 → c 54 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k177 : c 8 = 2 → c 54 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k178 : c 9 = 0 → c 50 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k179 : c 9 = 1 → c 50 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k180 : c 9 = 2 → c 50 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k181 : c 10 = 1 → c 13 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k182 : c 10 = 2 → c 13 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k183 : c 10 = 0 → c 25 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k184 : c 10 = 1 → c 25 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k185 : c 10 = 2 → c 25 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k186 : c 10 = 0 → c 48 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k187 : c 10 = 0 → c 56 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k188 : c 10 = 2 → c 56 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k189 : c 11 = 0 → c 18 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k190 : c 11 = 1 → c 18 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k191 : c 11 = 2 → c 18 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k192 : c 11 = 0 → c 41 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k193 : c 11 = 1 → c 41 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k194 : c 11 = 2 → c 41 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k195 : c 12 = 0 → c 20 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k196 : c 12 = 1 → c 20 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k197 : c 12 = 2 → c 20 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k198 : c 12 = 0 → c 25 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k199 : c 12 = 1 → c 25 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k200 : c 12 = 2 → c 25 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k201 : c 12 = 0 → c 37 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k202 : c 12 = 1 → c 37 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k203 : c 12 = 2 → c 37 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k204 : c 12 = 0 → c 57 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k205 : c 12 = 1 → c 57 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k206 : c 12 = 2 → c 57 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k207 : c 13 = 0 → c 28 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k208 : c 13 = 1 → c 28 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k209 : c 13 = 2 → c 28 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k210 : c 13 = 0 → c 33 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k211 : c 13 = 1 → c 33 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k212 : c 13 = 2 → c 33 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k213 : c 14 = 1 → c 29 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k214 : c 14 = 0 → c 40 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k215 : c 14 = 2 → c 40 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k216 : c 14 = 0 → c 55 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k217 : c 14 = 2 → c 55 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k218 : c 15 = 0 → c 16 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k219 : c 15 = 1 → c 16 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k220 : c 15 = 2 → c 16 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k221 : c 15 = 0 → c 44 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k222 : c 15 = 1 → c 44 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k223 : c 15 = 2 → c 44 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k224 : c 15 = 0 → c 49 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k225 : c 15 = 1 → c 49 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k226 : c 15 = 2 → c 49 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k227 : c 16 = 0 → c 38 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k228 : c 16 = 1 → c 38 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k229 : c 16 = 2 → c 38 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k230 : c 17 = 0 → c 20 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k231 : c 17 = 1 → c 20 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k232 : c 17 = 2 → c 20 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k233 : c 17 = 0 → c 42 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k234 : c 17 = 1 → c 42 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k235 : c 17 = 2 → c 42 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k236 : c 17 = 0 → c 52 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k237 : c 17 = 1 → c 52 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k238 : c 17 = 2 → c 52 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k239 : c 17 = 0 → c 57 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k240 : c 17 = 1 → c 57 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k241 : c 17 = 2 → c 57 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k242 : c 18 = 0 → c 27 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k243 : c 18 = 1 → c 27 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k244 : c 18 = 2 → c 27 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k245 : c 18 = 0 → c 34 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k246 : c 18 = 1 → c 34 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k247 : c 18 = 2 → c 34 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k248 : c 19 = 0 → c 38 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k249 : c 19 = 1 → c 38 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k250 : c 19 = 2 → c 38 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k251 : c 19 = 0 → c 46 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k252 : c 19 = 1 → c 46 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k253 : c 19 = 2 → c 46 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k254 : c 20 = 0 → c 24 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k255 : c 20 = 1 → c 24 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k256 : c 20 = 2 → c 24 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k257 : c 20 = 0 → c 45 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k258 : c 20 = 1 → c 45 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k259 : c 20 = 2 → c 45 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k260 : c 21 = 0 → c 34 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k261 : c 21 = 1 → c 34 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k262 : c 21 = 2 → c 34 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k263 : c 21 = 0 → c 45 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k264 : c 21 = 1 → c 45 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k265 : c 21 = 2 → c 45 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k266 : c 21 = 0 → c 54 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k267 : c 21 = 2 → c 54 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k268 : c 21 = 0 → c 58 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k269 : c 21 = 2 → c 58 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k270 : c 22 = 0 → c 31 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k271 : c 22 = 1 → c 31 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k272 : c 22 = 2 → c 31 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k273 : c 22 = 0 → c 39 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k274 : c 22 = 1 → c 39 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k275 : c 22 = 2 → c 39 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k276 : c 22 = 0 → c 53 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k277 : c 22 = 1 → c 53 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k278 : c 22 = 2 → c 53 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k279 : c 23 = 2 → c 26 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k280 : c 23 = 1 → c 52 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k281 : c 23 = 2 → c 52 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k282 : c 23 = 1 → c 57 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k283 : c 23 = 2 → c 57 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k284 : c 24 = 0 → c 37 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k285 : c 24 = 1 → c 37 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k286 : c 24 = 2 → c 37 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k287 : c 24 = 0 → c 40 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k288 : c 24 = 1 → c 40 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k289 : c 24 = 2 → c 40 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k290 : c 24 = 0 → c 55 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k291 : c 24 = 1 → c 55 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k292 : c 24 = 2 → c 55 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k293 : c 25 = 0 → c 33 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k294 : c 25 = 1 → c 33 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k295 : c 25 = 2 → c 33 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k296 : c 26 = 1 → c 29 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k297 : c 26 = 0 → c 35 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k298 : c 27 = 0 → c 30 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k299 : c 27 = 1 → c 30 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k300 : c 27 = 2 → c 30 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k301 : c 27 = 0 → c 42 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k302 : c 27 = 1 → c 42 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k303 : c 27 = 2 → c 42 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k304 : c 27 = 0 → c 52 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k305 : c 27 = 1 → c 52 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k306 : c 27 = 2 → c 52 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k307 : c 28 = 0 → c 50 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k308 : c 28 = 1 → c 50 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k309 : c 28 = 2 → c 50 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k310 : c 28 = 0 → c 51 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k311 : c 28 = 2 → c 51 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k312 : c 28 = 0 → c 56 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k313 : c 28 = 2 → c 56 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k314 : c 29 = 1 → c 32 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k315 : c 29 = 1 → c 43 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k316 : c 29 = 1 → c 47 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k317 : c 29 = 1 → c 48 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k318 : c 29 = 1 → c 51 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k319 : c 29 = 1 → c 54 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k320 : c 29 = 1 → c 56 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k321 : c 29 = 1 → c 58 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k322 : c 30 = 1 → c 35 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k323 : c 30 = 2 → c 35 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k324 : c 30 = 0 → c 53 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k325 : c 30 = 1 → c 53 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k326 : c 30 = 2 → c 53 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k327 : c 31 = 0 → c 33 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k328 : c 31 = 1 → c 33 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k329 : c 31 = 2 → c 33 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k330 : c 31 = 0 → c 36 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k331 : c 31 = 1 → c 36 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k332 : c 31 = 2 → c 36 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k333 : c 32 = 0 → c 35 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k334 : c 32 = 2 → c 35 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k335 : c 32 = 0 → c 53 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k336 : c 32 = 2 → c 53 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k337 : c 33 = 0 → c 37 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k338 : c 33 = 1 → c 37 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k339 : c 33 = 2 → c 37 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k340 : c 34 = 0 → c 42 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k341 : c 34 = 1 → c 42 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k342 : c 34 = 2 → c 42 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k343 : c 35 = 0 → c 52 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k344 : c 35 = 1 → c 52 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k345 : c 35 = 2 → c 52 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k346 : c 36 = 0 → c 37 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k347 : c 36 = 1 → c 37 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k348 : c 36 = 2 → c 37 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k349 : c 36 = 0 → c 39 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k350 : c 36 = 1 → c 39 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k351 : c 36 = 2 → c 39 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k352 : c 36 = 0 → c 55 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k353 : c 36 = 1 → c 55 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k354 : c 36 = 2 → c 55 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k355 : c 38 = 0 → c 50 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k356 : c 38 = 1 → c 50 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k357 : c 38 = 2 → c 50 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k358 : c 39 = 0 → c 43 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k359 : c 39 = 2 → c 43 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k360 : c 39 = 0 → c 47 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k361 : c 39 = 2 → c 47 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k362 : c 40 = 0 → c 45 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k363 : c 40 = 1 → c 45 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k364 : c 40 = 2 → c 45 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k365 : c 40 = 0 → c 58 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k366 : c 40 = 2 → c 58 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k367 : c 41 = 0 → c 44 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k368 : c 41 = 1 → c 44 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k369 : c 41 = 2 → c 44 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k370 : c 41 = 0 → c 46 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k371 : c 41 = 1 → c 46 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k372 : c 41 = 2 → c 46 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k373 : c 41 = 0 → c 49 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k374 : c 41 = 1 → c 49 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k375 : c 41 = 2 → c 49 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k376 : c 42 = 0 → c 45 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k377 : c 42 = 1 → c 45 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k378 : c 42 = 2 → c 45 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k379 : c 43 = 0 → c 53 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k380 : c 43 = 2 → c 53 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k381 : c 46 = 0 → c 50 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k382 : c 46 = 1 → c 50 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k383 : c 46 = 2 → c 50 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k384 : c 47 = 0 → c 55 = 0 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k385 : c 47 = 2 → c 55 = 2 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k386:c 0 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k98 a0 p0
  have k387:c 23 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k125 p0 a0
  have k388:c 14 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k213 a0 p0
  have k389:c 26 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k296 a0 p0
  have k390:c 32 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k314 p0 a0
  have k391:c 43 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k315 p0 a0
  have k392:c 47 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k316 p0 a0
  have k393:c 48 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k317 p0 a0
  have k394:c 51 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k318 p0 a0
  have k395:c 54 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k319 p0 a0
  have k396:c 56 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k320 p0 a0
  have k397:c 58 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k321 p0 a0
  have k398:c 45 = 2 → c 42 ≠ 1 → c 20 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k378 hu a0
   let p1:=nn (fun hu=>k78 hu a1 p0)
   let p2:=fun hu=>k233 hu p1
   let p3:=fun hu=>k259 hu a0
   let p4:=nn (fun hu=>k35 a2 hu p3)
   let p5:=fun hu=>k231 hu p4
   k28 p2 p5 a3
  have k399:c 4 = 1 → c 6 ≠ 0 → c 44 ≠ 1 → c 15 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k15 hu p0 a4)
   let p2:=fun hu=>k144 hu p1
   let p3:=fun hu=>k127 a0 hu
   let p4:=nn (fun hu=>k10 a1 p3 hu)
   let p5:=fun hu=>k155 p4 hu
   let p6:=nn (fun hu=>k80 hu a2 p5)
   let p7:=fun hu=>k221 hu p6
   let p8:=nn (fun hu=>k26 p7 hu a3)
   let p9:=fun hu=>k148 hu p8
   let p10:=fun hu=>k122 hu p6
   let p11:=fun hu=>k117 hu a0
   let p12:=nn (fun hu=>k6 p10 p11 hu)
   let p13:=fun hu=>k121 p12 hu
   k9 p2 p9 p13
  have k400:c 33 = 2 → c 37 ≠ 0 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k339 a0 hu
   let p1:=nn (fun hu=>k69 a1 hu p0)
   let p2:=fun hu=>k202 hu p1
   let p3:=fun hu=>k206 hu a2
   let p4:=nn (fun hu=>k20 hu p2 p3)
   let p5:=fun hu=>k386 hu
   let p6:=fun hu=>k103 hu a2
   let p7:=nn (fun hu=>k2 p5 hu p6)
   let p8:=fun hu=>k99 p7 hu
   let p9:=fun hu=>k295 hu a0
   let p10:=nn (fun hu=>k45 hu p8 p9)
   k198 p4 p10
  have k401:c 49 = 2 → c 50 = 2 → c 4 ≠ 0 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 hu a0
   let p1:=nn (fun hu=>k7 a2 hu p0)
   let p2:=fun hu=>k375 hu a0
   let p3:=nn (fun hu=>k76 a3 hu p2)
   let p4:=fun hu=>k368 p3 hu
   let p5:=fun hu=>k226 hu a0
   let p6:=fun hu=>k180 hu a1
   let p7:=nn (fun hu=>k399 p1 hu p4 p5 p6)
   let p8:=fun hu=>k371 p3 hu
   let p9:=fun hu=>k383 hu a1
   let p10:=nn (fun hu=>k83 hu p8 p9)
   k156 p7 p10
  have k402:c 15 ≠ 2 → c 15 ≠ 0 → c 44 ≠ 1 → c 46 = 0 → c 50 = 2 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k26 a1 hu a0)
   let p1:=fun hu=>k219 p0 hu
   let p2:=fun hu=>k156 hu a3
   let p3:=fun hu=>k180 hu a4
   let p4:=fun hu=>k399 hu p2 a2 a0 p3
   let p5:=nn (fun hu=>k7 a5 p4 hu)
   let p6:=fun hu=>k134 p5 hu
   let p7:=nn (fun hu=>k27 hu p1 p6)
   let p8:=fun hu=>k227 p7 hu
   let p9:=fun hu=>k251 hu a3
   let p10:=fun hu=>k137 p5 hu
   let p11:=nn (fun hu=>k34 p9 hu p10)
   let p12:=fun hu=>k249 p11 hu
   let p13:=fun hu=>k357 hu a4
   k71 p8 p12 p13
  have k403:c 4 = 2 → c 2 ≠ 0 → c 5 ≠ 2 → c 19 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k118 hu a0
   let p1:=nn (fun hu=>k6 a1 hu p0)
   let p2:=fun hu=>k120 p1 hu
   let p3:=nn (fun hu=>k9 hu p2 a2)
   let p4:=fun hu=>k137 a0 hu
   let p5:=nn (fun hu=>k34 a3 hu p4)
   let p6:=fun hu=>k249 p5 hu
   let p7:=nn (fun hu=>k71 hu p6 a4)
   k150 p3 p7
  have k404:c 15 = 2 → c 44 ≠ 1 → c 19 ≠ 0 → c 50 = 2 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=nn (fun hu=>k80 hu a1 p0)
   let p2:=fun hu=>k122 hu p1
   let p3:=fun hu=>k149 hu a0
   let p4:=fun hu=>k357 hu a3
   let p5:=fun hu=>k403 hu p2 p3 a2 p4
   let p6:=nn (fun hu=>k7 a4 hu p5)
   let p7:=fun hu=>k130 p6 hu
   let p8:=fun hu=>k180 hu a3
   let p9:=nn (fun hu=>k15 hu p7 p8)
   let p10:=fun hu=>k144 hu p9
   let p11:=nn (fun hu=>k9 p10 hu p3)
   let p12:=fun hu=>k133 p6 hu
   let p13:=fun hu=>k220 a0 hu
   let p14:=nn (fun hu=>k27 hu p12 p13)
   let p15:=fun hu=>k227 p14 hu
   let p16:=nn (fun hu=>k71 p15 hu p4)
   k151 p11 p16
  have k405:c 44 ≠ 1 → c 46 = 0 → c 50 = 2 → c 4 ≠ 0 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k251 hu a1
   let p1:=fun hu=>k404 hu a0 p0 a2 a3
   let p2:=nn (fun hu=>k402 p1 hu a0 a1 a2 a3)
   let p3:=fun hu=>k224 p2 hu
   let p4:=fun hu=>k401 hu a2 a3 a4
   let p5:=nn (fun hu=>k86 p3 hu p4)
   let p6:=fun hu=>k374 hu p5
   let p7:=fun hu=>k221 p2 hu
   let p8:=nn (fun hu=>k80 p7 a0 hu)
   let p9:=fun hu=>k369 hu p8
   k76 a4 p6 p9
  have k406:c 46 = 0 → c 50 = 2 → c 4 ≠ 0 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k156 hu a0
   let p1:=nn (fun hu=>k405 hu a0 a1 a2 a3)
   let p2:=fun hu=>k154 hu p1
   let p3:=nn (fun hu=>k10 p0 p2 hu)
   let p4:=fun hu=>k128 hu p3
   let p5:=nn (fun hu=>k7 a2 hu p4)
   let p6:=fun hu=>k133 p5 hu
   let p7:=fun hu=>k142 p5 hu
   let p8:=fun hu=>k401 hu a1 a2 a3
   let p9:=nn (fun hu=>k86 hu p7 p8)
   let p10:=fun hu=>k224 hu p9
   let p11:=fun hu=>k222 hu p1
   let p12:=nn (fun hu=>k26 p10 p11 hu)
   let p13:=fun hu=>k220 p12 hu
   let p14:=nn (fun hu=>k27 hu p6 p13)
   let p15:=fun hu=>k227 p14 hu
   let p16:=fun hu=>k130 p5 hu
   let p17:=fun hu=>k180 hu a1
   let p18:=nn (fun hu=>k15 hu p16 p17)
   let p19:=fun hu=>k144 hu p18
   let p20:=fun hu=>k149 hu p12
   let p21:=nn (fun hu=>k9 p19 hu p20)
   let p22:=fun hu=>k151 p21 hu
   let p23:=fun hu=>k357 hu a1
   k71 p15 p22 p23
  have k407:c 4 = 1 → c 15 = 2 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=fun hu=>k180 hu a2
   let p2:=nn (fun hu=>k15 hu p0 p1)
   let p3:=fun hu=>k144 hu p2
   let p4:=fun hu=>k149 hu a1
   let p5:=nn (fun hu=>k9 p3 hu p4)
   let p6:=fun hu=>k133 a0 hu
   let p7:=fun hu=>k220 a1 hu
   let p8:=nn (fun hu=>k27 hu p6 p7)
   let p9:=fun hu=>k227 p8 hu
   let p10:=fun hu=>k357 hu a2
   let p11:=nn (fun hu=>k71 p9 hu p10)
   k151 p5 p11
  have k408:c 15 = 2 → c 44 ≠ 2 → c 19 ≠ 1 → c 6 ≠ 1 → c 50 = 2 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k407 hu a0 a4
   let p1:=nn (fun hu=>k7 a5 p0 hu)
   let p2:=fun hu=>k128 p1 hu
   let p3:=nn (fun hu=>k10 hu a3 p2)
   let p4:=fun hu=>k153 p3 hu
   let p5:=nn (fun hu=>k80 p4 hu a1)
   let p6:=fun hu=>k123 hu p5
   let p7:=fun hu=>k118 hu p1
   let p8:=nn (fun hu=>k6 hu p6 p7)
   let p9:=fun hu=>k137 p1 hu
   let p10:=nn (fun hu=>k34 hu a2 p9)
   let p11:=fun hu=>k248 p10 hu
   let p12:=fun hu=>k357 hu a4
   let p13:=nn (fun hu=>k71 p11 hu p12)
   let p14:=fun hu=>k151 hu p13
   let p15:=fun hu=>k149 hu a0
   let p16:=nn (fun hu=>k9 hu p14 p15)
   k119 p8 p16
  have k409:c 4 = 2 → c 15 ≠ 2 → c 44 ≠ 2 → c 19 ≠ 1 → c 6 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k128 a0 hu
   let p1:=nn (fun hu=>k10 hu a4 p0)
   let p2:=fun hu=>k153 p1 hu
   let p3:=nn (fun hu=>k80 p2 hu a2)
   let p4:=fun hu=>k222 hu p3
   let p5:=nn (fun hu=>k26 hu p4 a1)
   let p6:=fun hu=>k137 a0 hu
   let p7:=nn (fun hu=>k34 hu a3 p6)
   let p8:=fun hu=>k248 p7 hu
   let p9:=nn (fun hu=>k71 p8 hu a5)
   let p10:=fun hu=>k228 hu p9
   let p11:=fun hu=>k134 a0 hu
   let p12:=nn (fun hu=>k27 hu p10 p11)
   k218 p5 p12
  have k410:c 50 = 2 → c 4 ≠ 0 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k406 hu a0 a1 a2
   let p1:=fun hu=>k383 hu a0
   let p2:=nn (fun hu=>k83 p0 hu p1)
   let p3:=fun hu=>k371 hu p2
   let p4:=nn (fun hu=>k76 a2 p3 hu)
   let p5:=fun hu=>k369 p4 hu
   let p6:=fun hu=>k252 hu p2
   let p7:=fun hu=>k157 hu p2
   let p8:=fun hu=>k408 hu p5 p6 p7 a0 a1
   let p9:=fun hu=>k357 hu a0
   let p10:=fun hu=>k409 hu p8 p5 p6 p7 p9
   let p11:=nn (fun hu=>k7 a1 hu p10)
   let p12:=fun hu=>k142 p11 hu
   let p13:=fun hu=>k401 hu a0 a1 a2
   let p14:=nn (fun hu=>k86 hu p12 p13)
   let p15:=fun hu=>k224 hu p14
   let p16:=nn (fun hu=>k26 p15 hu p8)
   let p17:=fun hu=>k222 p16 hu
   let p18:=fun hu=>k180 hu a0
   let p19:=nn (fun hu=>k399 p11 hu p17 p8 p18)
   let p20:=nn (fun hu=>k80 hu p17 p5)
   k153 p19 p20
  have k411:c 44 ≠ 1 → c 6 ≠ 0 → c 5 ≠ 0 → c 4 = 1 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k127 a3 hu
   let p1:=nn (fun hu=>k10 a1 p0 hu)
   let p2:=fun hu=>k155 p1 hu
   let p3:=nn (fun hu=>k80 hu a0 p2)
   let p4:=fun hu=>k221 hu p3
   let p5:=nn (fun hu=>k399 a3 a1 a0 a4 hu)
   let p6:=fun hu=>k146 hu p5
   let p7:=nn (fun hu=>k9 a2 hu p6)
   let p8:=fun hu=>k148 p7 hu
   k26 p4 p8 a4
  have k412:c 44 = 1 → c 49 ≠ 1 → c 15 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k26 hu p0 a2)
   let p2:=fun hu=>k224 p1 hu
   let p3:=fun hu=>k368 hu a0
   let p4:=nn (fun hu=>k76 a3 p3 hu)
   let p5:=fun hu=>k375 p4 hu
   k86 p2 a1 p5
  have k413:c 6 ≠ 0 → c 44 ≠ 1 → c 4 = 1 → c 15 ≠ 2 → c 50 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k382 hu a4
   let p1:=fun hu=>k127 a2 hu
   let p2:=nn (fun hu=>k10 a0 p1 hu)
   let p3:=fun hu=>k158 p2 hu
   let p4:=nn (fun hu=>k83 hu p0 p3)
   let p5:=fun hu=>k251 hu p4
   let p6:=fun hu=>k136 a2 hu
   let p7:=nn (fun hu=>k411 a1 a0 hu a2 a3)
   let p8:=fun hu=>k150 p7 hu
   let p9:=fun hu=>k356 hu a4
   let p10:=nn (fun hu=>k71 p8 p9 hu)
   let p11:=fun hu=>k250 hu p10
   k34 p5 p6 p11
  have k414:c 4 = 1 → c 15 ≠ 2 → c 50 = 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=fun hu=>k136 a0 hu
   let p2:=fun hu=>k142 a0 hu
   let p3:=fun hu=>k412 hu p2 a1 a3
   let p4:=nn (fun hu=>k413 hu p3 a0 a1 a2)
   let p5:=fun hu=>k156 p4 hu
   let p6:=fun hu=>k382 hu a2
   let p7:=nn (fun hu=>k83 p5 p6 hu)
   let p8:=fun hu=>k253 hu p7
   let p9:=nn (fun hu=>k34 hu p1 p8)
   let p10:=fun hu=>k248 p9 hu
   let p11:=fun hu=>k356 hu a2
   let p12:=nn (fun hu=>k71 p10 p11 hu)
   let p13:=fun hu=>k229 hu p12
   let p14:=nn (fun hu=>k27 hu p0 p13)
   let p15:=fun hu=>k218 hu p14
   let p16:=fun hu=>k117 hu a0
   let p17:=fun hu=>k153 p4 hu
   let p18:=nn (fun hu=>k80 p17 p3 hu)
   let p19:=fun hu=>k124 hu p18
   let p20:=nn (fun hu=>k6 hu p16 p19)
   let p21:=fun hu=>k119 p20 hu
   let p22:=fun hu=>k152 hu p12
   let p23:=nn (fun hu=>k9 p21 hu p22)
   let p24:=fun hu=>k148 p23 hu
   k26 p15 p24 a1
  have k415:c 15 = 1 → c 5 ≠ 0 → c 16 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k219 a0 hu
   let p1:=nn (fun hu=>k27 hu p0 a2)
   let p2:=fun hu=>k227 p1 hu
   let p3:=fun hu=>k148 hu a0
   let p4:=nn (fun hu=>k9 a1 p3 hu)
   let p5:=fun hu=>k152 p4 hu
   k71 p2 a3 p5
  have k416:c 15 ≠ 2 → c 50 = 1 → c 4 ≠ 0 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k382 hu a1
   let p1:=fun hu=>k179 hu a1
   let p2:=fun hu=>k414 hu a0 a1 a3
   let p3:=nn (fun hu=>k7 a2 p2 hu)
   let p4:=fun hu=>k131 p3 hu
   let p5:=nn (fun hu=>k15 hu p1 p4)
   let p6:=fun hu=>k144 hu p5
   let p7:=fun hu=>k134 p3 hu
   let p8:=fun hu=>k356 hu a1
   let p9:=fun hu=>k415 hu p6 p7 p8
   let p10:=nn (fun hu=>k26 hu p9 a0)
   let p11:=fun hu=>k224 p10 hu
   let p12:=fun hu=>k143 p3 hu
   let p13:=nn (fun hu=>k86 p11 hu p12)
   let p14:=fun hu=>k374 hu p13
   let p15:=nn (fun hu=>k76 a3 p14 hu)
   let p16:=fun hu=>k372 p15 hu
   let p17:=nn (fun hu=>k83 hu p0 p16)
   let p18:=fun hu=>k156 hu p17
   let p19:=fun hu=>k221 p10 hu
   let p20:=fun hu=>k369 p15 hu
   let p21:=nn (fun hu=>k80 p19 hu p20)
   let p22:=fun hu=>k154 hu p21
   let p23:=fun hu=>k128 p3 hu
   k10 p18 p22 p23
  have k417:c 4 = 2 → c 2 ≠ 1 → c 44 ≠ 2 → c 46 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k118 hu a0
   let p1:=nn (fun hu=>k6 hu a1 p0)
   let p2:=fun hu=>k122 p1 hu
   let p3:=nn (fun hu=>k80 p2 hu a2)
   let p4:=fun hu=>k154 hu p3
   let p5:=fun hu=>k128 a0 hu
   let p6:=nn (fun hu=>k10 hu p4 p5)
   let p7:=fun hu=>k156 p6 hu
   let p8:=fun hu=>k368 hu p3
   let p9:=nn (fun hu=>k76 a4 p8 hu)
   let p10:=fun hu=>k372 p9 hu
   k83 p7 a3 p10
  have k418:c 4 = 1 → c 44 ≠ 2 → c 16 ≠ 2 → c 46 ≠ 1 → c 38 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k127 a0 hu
   let p1:=fun hu=>k136 a0 hu
   let p2:=fun hu=>k133 a0 hu
   let p3:=nn (fun hu=>k27 hu p2 a2)
   let p4:=fun hu=>k227 p3 hu
   let p5:=nn (fun hu=>k71 p4 a4 hu)
   let p6:=fun hu=>k250 hu p5
   let p7:=nn (fun hu=>k34 hu p1 p6)
   let p8:=fun hu=>k251 p7 hu
   let p9:=nn (fun hu=>k83 p8 a3 hu)
   let p10:=fun hu=>k158 hu p9
   let p11:=nn (fun hu=>k10 hu p0 p10)
   let p12:=fun hu=>k153 p11 hu
   let p13:=fun hu=>k372 hu p9
   let p14:=nn (fun hu=>k76 a5 hu p13)
   let p15:=fun hu=>k368 p14 hu
   k80 p12 p15 a1
  have k419:c 52 = 2 → c 53 = 2 → c 8 ≠ 2 → c 33 ≠ 2 → c 20 ≠ 0 → c 45 ≠ 1 → c 28 ≠ 2 → c 17 ≠ 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k336 hu a1
   let p2:=nn (fun hu=>k60 hu p0 p1)
   let p3:=fun hu=>k333 p2 hu
   let p4:=fun hu=>k345 hu a0
   let p5:=nn (fun hu=>k66 p3 hu p4)
   let p6:=fun hu=>k322 hu p5
   let p7:=fun hu=>k326 hu a1
   let p8:=nn (fun hu=>k55 hu p6 p7)
   let p9:=fun hu=>k165 hu p8
   let p10:=fun hu=>k298 hu p8
   let p11:=fun hu=>k306 hu a0
   let p12:=nn (fun hu=>k48 p10 hu p11)
   let p13:=fun hu=>k302 p12 hu
   let p14:=fun hu=>k398 hu p13 a4 a7
   let p15:=nn (fun hu=>k81 hu a5 p14)
   let p16:=fun hu=>k263 hu p15
   let p17:=nn (fun hu=>k37 p16 hu a8)
   let p18:=fun hu=>k261 p17 hu
   let p19:=fun hu=>k376 hu p15
   let p20:=nn (fun hu=>k78 p19 p13 hu)
   let p21:=fun hu=>k342 hu p20
   let p22:=nn (fun hu=>k64 hu p18 p21)
   let p23:=fun hu=>k245 hu p22
   let p24:=fun hu=>k243 hu p12
   let p25:=nn (fun hu=>k30 p23 p24 hu)
   let p26:=fun hu=>k161 hu p25
   let p27:=nn (fun hu=>k11 p9 hu p26)
   let p28:=fun hu=>k163 p27 hu
   let p29:=fun hu=>k278 hu a1
   let p30:=nn (fun hu=>k39 hu p28 p29)
   let p31:=fun hu=>k270 p30 hu
   let p32:=fun hu=>k171 hu p22
   let p33:=nn (fun hu=>k14 p32 hu a2)
   let p34:=fun hu=>k169 p33 hu
   let p35:=fun hu=>k191 hu p25
   let p36:=nn (fun hu=>k17 hu p34 p35)
   let p37:=fun hu=>k107 hu p36
   let p38:=fun hu=>k105 hu p27
   let p39:=nn (fun hu=>k3 p37 p38 hu)
   let p40:=fun hu=>k115 p39 hu
   let p41:=nn (fun hu=>k58 p31 hu p40)
   let p42:=fun hu=>k328 p41 hu
   let p43:=nn (fun hu=>k61 hu p42 a3)
   let p44:=fun hu=>k210 hu p43
   let p45:=fun hu=>k112 p39 hu
   let p46:=nn (fun hu=>k23 p44 hu p45)
   let p47:=fun hu=>k208 p46 hu
   let p48:=nn (fun hu=>k52 hu p47 a6)
   let p49:=fun hu=>k307 p48 hu
   let p50:=fun hu=>k138 hu p48
   let p51:=fun hu=>k192 p36 hu
   let p52:=fun hu=>k410 hu p50 p51
   let p53:=nn (fun hu=>k87 p49 hu p52)
   let p54:=fun hu=>k179 hu p53
   let p55:=nn (fun hu=>k416 hu p53 p50 p51)
   let p56:=fun hu=>k223 p55 hu
   let p57:=fun hu=>k220 p55 hu
   let p58:=fun hu=>k382 hu p53
   let p59:=fun hu=>k356 hu p53
   let p60:=fun hu=>k418 hu p56 p57 p58 p59 p51
   let p61:=nn (fun hu=>k7 p50 p60 hu)
   let p62:=fun hu=>k131 p61 hu
   let p63:=nn (fun hu=>k15 hu p54 p62)
   let p64:=fun hu=>k144 hu p63
   let p65:=nn (fun hu=>k417 p61 hu p56 p58 p51)
   let p66:=fun hu=>k120 p65 hu
   let p67:=fun hu=>k149 hu p55
   k9 p64 p66 p67
  have k420:c 53 = 2 → c 8 ≠ 2 → c 33 ≠ 2 → c 20 ≠ 0 → c 45 ≠ 1 → c 28 ≠ 2 → c 57 = 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k283 hu a6
   let p2:=nn (fun hu=>k42 p0 hu p1)
   let p3:=fun hu=>k280 p2 hu
   let p4:=fun hu=>k241 hu a6
   let p5:=fun hu=>k419 hu a0 a1 a2 a3 a4 a5 p4 a7
   let p6:=nn (fun hu=>k90 hu p3 p5)
   let p7:=fun hu=>k304 hu p6
   let p8:=fun hu=>k236 hu p6
   let p9:=nn (fun hu=>k28 p8 hu p4)
   let p10:=fun hu=>k234 p9 hu
   let p11:=fun hu=>k398 hu p10 a3 p4
   let p12:=nn (fun hu=>k81 hu a4 p11)
   let p13:=fun hu=>k376 hu p12
   let p14:=nn (fun hu=>k78 p13 p10 hu)
   let p15:=fun hu=>k303 hu p14
   let p16:=nn (fun hu=>k48 p7 hu p15)
   let p17:=fun hu=>k299 p16 hu
   let p18:=fun hu=>k326 hu a0
   let p19:=nn (fun hu=>k55 hu p17 p18)
   let p20:=fun hu=>k165 hu p19
   let p21:=fun hu=>k263 hu p12
   let p22:=nn (fun hu=>k37 p21 hu a7)
   let p23:=fun hu=>k261 p22 hu
   let p24:=fun hu=>k342 hu p14
   let p25:=nn (fun hu=>k64 hu p23 p24)
   let p26:=fun hu=>k245 hu p25
   let p27:=fun hu=>k243 hu p16
   let p28:=nn (fun hu=>k30 p26 p27 hu)
   let p29:=fun hu=>k161 hu p28
   let p30:=nn (fun hu=>k11 p20 hu p29)
   let p31:=fun hu=>k163 p30 hu
   let p32:=fun hu=>k278 hu a0
   let p33:=nn (fun hu=>k39 hu p31 p32)
   let p34:=fun hu=>k270 p33 hu
   let p35:=fun hu=>k171 hu p25
   let p36:=nn (fun hu=>k14 p35 hu a1)
   let p37:=fun hu=>k169 p36 hu
   let p38:=fun hu=>k191 hu p28
   let p39:=nn (fun hu=>k17 hu p37 p38)
   let p40:=fun hu=>k107 hu p39
   let p41:=fun hu=>k105 hu p30
   let p42:=nn (fun hu=>k3 p40 p41 hu)
   let p43:=fun hu=>k115 p42 hu
   let p44:=nn (fun hu=>k58 p34 hu p43)
   let p45:=fun hu=>k328 p44 hu
   let p46:=nn (fun hu=>k61 hu p45 a2)
   let p47:=fun hu=>k210 hu p46
   let p48:=fun hu=>k112 p42 hu
   let p49:=nn (fun hu=>k23 p47 hu p48)
   let p50:=fun hu=>k208 p49 hu
   let p51:=nn (fun hu=>k52 hu p50 a5)
   let p52:=fun hu=>k307 p51 hu
   let p53:=fun hu=>k138 hu p51
   let p54:=fun hu=>k192 p39 hu
   let p55:=fun hu=>k410 hu p53 p54
   let p56:=nn (fun hu=>k87 p52 hu p55)
   let p57:=fun hu=>k179 hu p56
   let p58:=nn (fun hu=>k416 hu p56 p53 p54)
   let p59:=fun hu=>k223 p58 hu
   let p60:=fun hu=>k220 p58 hu
   let p61:=fun hu=>k382 hu p56
   let p62:=fun hu=>k356 hu p56
   let p63:=fun hu=>k418 hu p59 p60 p61 p62 p54
   let p64:=nn (fun hu=>k7 p53 p63 hu)
   let p65:=fun hu=>k131 p64 hu
   let p66:=nn (fun hu=>k15 hu p57 p65)
   let p67:=fun hu=>k144 hu p66
   let p68:=nn (fun hu=>k417 p64 hu p59 p61 p54)
   let p69:=fun hu=>k120 p68 hu
   let p70:=fun hu=>k149 hu p58
   k9 p67 p69 p70
  have k421:c 31 = 1 → c 30 ≠ 0 → c 7 ≠ 1 → c 1 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k271 hu a0
   let p1:=fun hu=>k114 hu a0
   let p2:=nn (fun hu=>k3 hu p1 a3)
   let p3:=fun hu=>k104 p2 hu
   let p4:=nn (fun hu=>k11 p3 a2 hu)
   let p5:=fun hu=>k164 p4 hu
   let p6:=nn (fun hu=>k39 hu p0 p5)
   let p7:=fun hu=>k276 p6 hu
   let p8:=fun hu=>k167 p4 hu
   let p9:=nn (fun hu=>k55 a1 hu p8)
   let p10:=fun hu=>k325 p9 hu
   k92 p7 p10 a4
  have k422:c 53 = 0 → c 22 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k276 hu a0
   let p1:=nn (fun hu=>k39 p0 hu a1)
   let p2:=fun hu=>k274 p1 hu
   let p3:=fun hu=>k379 hu a0
   let p4:=fun hu=>k391 hu
   let p5:=nn (fun hu=>k79 p3 p4 hu)
   let p6:=fun hu=>k359 hu p5
   k72 a2 p2 p6
  have k423:c 42 = 2 → c 34 ≠ 1 → c 31 ≠ 0 → c 11 ≠ 0 → c 53 ≠ 2 → c 8 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k342 hu a0
   let p1:=nn (fun hu=>k64 hu a1 p0)
   let p2:=fun hu=>k245 hu p1
   let p3:=fun hu=>k171 hu p1
   let p4:=nn (fun hu=>k14 p3 hu a5)
   let p5:=fun hu=>k169 p4 hu
   let p6:=nn (fun hu=>k17 a3 p5 hu)
   let p7:=fun hu=>k191 p6 hu
   let p8:=nn (fun hu=>k30 p2 hu p7)
   let p9:=fun hu=>k243 p8 hu
   let p10:=fun hu=>k303 hu a0
   let p11:=nn (fun hu=>k48 hu p9 p10)
   let p12:=fun hu=>k298 p11 hu
   let p13:=fun hu=>k160 hu p8
   let p14:=fun hu=>k109 hu p6
   let p15:=fun hu=>k421 hu p12 p13 p14 a4
   let p16:=nn (fun hu=>k58 a2 p15 hu)
   let p17:=fun hu=>k272 hu p16
   let p18:=fun hu=>k422 hu p17 a6
   let p19:=nn (fun hu=>k92 p18 hu a4)
   let p20:=fun hu=>k277 hu p19
   let p21:=nn (fun hu=>k39 hu p20 p17)
   let p22:=fun hu=>k162 hu p21
   let p23:=fun hu=>k325 hu p19
   let p24:=nn (fun hu=>k55 p12 p23 hu)
   let p25:=fun hu=>k167 hu p24
   k11 p22 p13 p25
  have k424:c 18 = 2 → c 34 ≠ 1 → c 11 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 a0 hu
   let p1:=nn (fun hu=>k64 hu a1 p0)
   let p2:=fun hu=>k171 hu p1
   let p3:=fun hu=>k191 hu a0
   let p4:=nn (fun hu=>k17 a2 hu p3)
   let p5:=fun hu=>k169 hu p4
   k14 p2 p5 a3
  have k425:c 45 = 0 → c 31 ≠ 0 → c 11 ≠ 0 → c 53 ≠ 2 → c 8 ≠ 2 → c 39 ≠ 0 → c 57 = 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k376 hu a0
   let p1:=fun hu=>k263 hu a0
   let p2:=nn (fun hu=>k37 p1 hu a7)
   let p3:=fun hu=>k261 p2 hu
   let p4:=fun hu=>k423 hu p3 a1 a2 a3 a4 a5
   let p5:=nn (fun hu=>k78 p0 hu p4)
   let p6:=fun hu=>k302 hu p5
   let p7:=fun hu=>k234 hu p5
   let p8:=fun hu=>k241 hu a6
   let p9:=nn (fun hu=>k28 hu p7 p8)
   let p10:=fun hu=>k236 p9 hu
   let p11:=fun hu=>k387 hu
   let p12:=fun hu=>k283 hu a6
   let p13:=nn (fun hu=>k42 p11 hu p12)
   let p14:=fun hu=>k280 p13 hu
   let p15:=nn (fun hu=>k90 p10 p14 hu)
   let p16:=fun hu=>k306 hu p15
   let p17:=nn (fun hu=>k48 hu p6 p16)
   let p18:=fun hu=>k298 p17 hu
   let p19:=fun hu=>k242 hu p17
   let p20:=fun hu=>k424 hu p3 a2 a4
   let p21:=nn (fun hu=>k30 p19 hu p20)
   let p22:=fun hu=>k160 hu p21
   let p23:=fun hu=>k190 hu p21
   let p24:=nn (fun hu=>k17 a2 p23 hu)
   let p25:=fun hu=>k109 hu p24
   let p26:=fun hu=>k421 hu p18 p22 p25 a3
   let p27:=nn (fun hu=>k58 a1 p26 hu)
   let p28:=fun hu=>k272 hu p27
   let p29:=fun hu=>k422 hu p28 a5
   let p30:=nn (fun hu=>k92 p29 hu a3)
   let p31:=fun hu=>k277 hu p30
   let p32:=nn (fun hu=>k39 hu p31 p28)
   let p33:=fun hu=>k162 hu p32
   let p34:=fun hu=>k325 hu p30
   let p35:=nn (fun hu=>k55 p18 p34 hu)
   let p36:=fun hu=>k167 hu p35
   k11 p33 p22 p36
  have k426:c 31 ≠ 0 → c 11 ≠ 0 → c 53 ≠ 2 → c 8 ≠ 2 → c 20 ≠ 0 → c 45 ≠ 1 → c 39 ≠ 0 → c 57 = 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k425 hu a0 a1 a2 a3 a6 a7 a8
   let p1:=nn (fun hu=>k81 p0 a5 hu)
   let p2:=fun hu=>k241 hu a7
   let p3:=nn (fun hu=>k398 p1 hu a4 p2)
   let p4:=fun hu=>k302 hu p3
   let p5:=fun hu=>k259 hu p1
   let p6:=nn (fun hu=>k35 a4 hu p5)
   let p7:=fun hu=>k231 hu p6
   let p8:=nn (fun hu=>k28 hu p7 p2)
   let p9:=fun hu=>k236 p8 hu
   let p10:=fun hu=>k387 hu
   let p11:=fun hu=>k283 hu a7
   let p12:=nn (fun hu=>k42 p10 hu p11)
   let p13:=fun hu=>k280 p12 hu
   let p14:=nn (fun hu=>k90 p9 p13 hu)
   let p15:=fun hu=>k306 hu p14
   let p16:=nn (fun hu=>k48 hu p4 p15)
   let p17:=fun hu=>k298 p16 hu
   let p18:=fun hu=>k242 hu p16
   let p19:=fun hu=>k341 hu p3
   let p20:=fun hu=>k424 hu p19 a1 a3
   let p21:=nn (fun hu=>k30 p18 hu p20)
   let p22:=fun hu=>k160 hu p21
   let p23:=fun hu=>k190 hu p21
   let p24:=nn (fun hu=>k17 a1 p23 hu)
   let p25:=fun hu=>k109 hu p24
   let p26:=fun hu=>k421 hu p17 p22 p25 a2
   let p27:=nn (fun hu=>k58 a0 p26 hu)
   let p28:=fun hu=>k272 hu p27
   let p29:=fun hu=>k422 hu p28 a6
   let p30:=nn (fun hu=>k92 p29 hu a2)
   let p31:=fun hu=>k277 hu p30
   let p32:=nn (fun hu=>k39 hu p31 p28)
   let p33:=fun hu=>k162 hu p32
   let p34:=fun hu=>k325 hu p30
   let p35:=nn (fun hu=>k55 p17 p34 hu)
   let p36:=fun hu=>k167 hu p35
   k11 p33 p22 p36
  have k427:c 31 = 0 → c 53 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k270 hu a0
   let p1:=fun hu=>k392 hu
   let p2:=fun hu=>k385 hu a2
   let p3:=nn (fun hu=>k84 hu p1 p2)
   let p4:=fun hu=>k360 hu p3
   let p5:=fun hu=>k330 a0 hu
   let p6:=fun hu=>k354 hu a2
   let p7:=nn (fun hu=>k67 p5 hu p6)
   let p8:=fun hu=>k350 p7 hu
   let p9:=nn (fun hu=>k72 p4 p8 hu)
   let p10:=fun hu=>k275 hu p9
   let p11:=nn (fun hu=>k39 p0 hu p10)
   let p12:=fun hu=>k422 hu p10 p4
   let p13:=nn (fun hu=>k92 p12 hu a1)
   k277 p11 p13
  have k428:c 27 = 2 → c 20 ≠ 0 → c 45 ≠ 1 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k283 hu a3
   let p2:=nn (fun hu=>k42 p0 hu p1)
   let p3:=fun hu=>k280 p2 hu
   let p4:=fun hu=>k306 a0 hu
   let p5:=nn (fun hu=>k90 hu p3 p4)
   let p6:=fun hu=>k236 hu p5
   let p7:=fun hu=>k241 hu a3
   let p8:=nn (fun hu=>k28 p6 hu p7)
   let p9:=fun hu=>k234 p8 hu
   let p10:=fun hu=>k303 a0 hu
   let p11:=nn (fun hu=>k78 hu p9 p10)
   let p12:=fun hu=>k398 hu p9 a1 p7
   let p13:=nn (fun hu=>k81 hu a2 p12)
   k376 p11 p13
  have k429:c 50 = 1 → c 4 = 2 → c 15 = 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k179 hu a0
   let p1:=fun hu=>k131 a1 hu
   let p2:=nn (fun hu=>k15 hu p0 p1)
   let p3:=fun hu=>k144 hu p2
   let p4:=fun hu=>k223 a2 hu
   let p5:=fun hu=>k382 hu a0
   let p6:=nn (fun hu=>k417 a1 hu p4 p5 a3)
   let p7:=fun hu=>k120 p6 hu
   let p8:=fun hu=>k149 hu a2
   k9 p3 p7 p8
  have k430:c 1 = 2 → c 13 ≠ 1 → c 31 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k112 a0 hu
   let p1:=nn (fun hu=>k23 hu a1 p0)
   let p2:=fun hu=>k210 p1 hu
   let p3:=fun hu=>k115 a0 hu
   let p4:=nn (fun hu=>k58 a2 hu p3)
   let p5:=fun hu=>k328 p4 hu
   k61 p2 p5 a3
  have k431:c 22 ≠ 2 → c 7 ≠ 1 → c 18 ≠ 0 → c 53 ≠ 2 → c 27 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k422 hu a0 a5
   let p1:=nn (fun hu=>k92 p0 hu a3)
   let p2:=fun hu=>k325 hu p1
   let p3:=fun hu=>k277 hu p1
   let p4:=nn (fun hu=>k39 hu p3 a0)
   let p5:=fun hu=>k162 hu p4
   let p6:=nn (fun hu=>k11 p5 a1 hu)
   let p7:=fun hu=>k167 p6 hu
   let p8:=nn (fun hu=>k55 hu p2 p7)
   let p9:=fun hu=>k298 hu p8
   let p10:=fun hu=>k161 p6 hu
   let p11:=nn (fun hu=>k30 a2 hu p10)
   let p12:=fun hu=>k243 p11 hu
   k48 p9 p12 a4
  have k432:c 1 = 1 → c 18 ≠ 0 → c 31 ≠ 0 → c 53 ≠ 2 → c 27 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k105 a0 hu
   let p1:=nn (fun hu=>k431 hu p0 a1 a3 a4 a5)
   let p2:=fun hu=>k114 a0 hu
   let p3:=nn (fun hu=>k58 a2 p2 hu)
   k272 p1 p3
  have k433:c 15 = 2 → c 50 = 1 → c 4 ≠ 0 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=fun hu=>k220 a0 hu
   let p2:=fun hu=>k382 hu a1
   let p3:=fun hu=>k356 hu a1
   let p4:=fun hu=>k418 hu p0 p1 p2 p3 a3
   let p5:=fun hu=>k429 a1 hu a0 a3
   k7 a2 p4 p5
  have k434:c 50 = 1 → c 41 ≠ 0 → c 4 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k416 hu a0 a2 a1)
   k433 p0 a0 a2 a1
  have k435:c 8 ≠ 2 → c 33 ≠ 2 → c 20 ≠ 0 → c 45 ≠ 1 → c 55 = 2 → c 28 ≠ 2 → c 57 = 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k420 hu a0 a1 a2 a3 a5 a6 a7
   let p1:=fun hu=>k427 hu p0 a4
   let p2:=fun hu=>k392 hu
   let p3:=fun hu=>k385 hu a4
   let p4:=nn (fun hu=>k84 hu p2 p3)
   let p5:=fun hu=>k360 hu p4
   let p6:=nn (fun hu=>k426 p1 hu p0 a0 a2 a3 p5 a6 a7)
   let p7:=fun hu=>k107 hu p6
   let p8:=fun hu=>k189 p6 hu
   let p9:=fun hu=>k428 hu a2 a3 a6
   let p10:=fun hu=>k432 hu p8 p1 p0 p9 p5
   let p11:=nn (fun hu=>k3 p7 p10 hu)
   let p12:=nn (fun hu=>k430 p11 hu p1 a1)
   let p13:=fun hu=>k208 p12 hu
   let p14:=nn (fun hu=>k52 hu p13 a5)
   let p15:=fun hu=>k307 p14 hu
   let p16:=fun hu=>k192 p6 hu
   let p17:=fun hu=>k138 hu p14
   let p18:=fun hu=>k434 hu p16 p17
   let p19:=fun hu=>k410 hu p17 p16
   k87 p15 p18 p19
  have k436:c 53 ≠ 2 → c 1 ≠ 0 → c 18 ≠ 0 → c 13 ≠ 1 → c 27 ≠ 2 → c 33 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k427 hu a0 a6
   let p1:=fun hu=>k430 hu a3 p0 a5
   let p2:=nn (fun hu=>k3 a1 hu p1)
   let p3:=fun hu=>k392 hu
   let p4:=fun hu=>k385 hu a6
   let p5:=nn (fun hu=>k84 hu p3 p4)
   let p6:=fun hu=>k360 hu p5
   k432 p2 a2 p0 a0 a4 p6
  have k437:c 30 = 1 → c 35 ≠ 0 → c 27 ≠ 2 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu a0
   let p1:=nn (fun hu=>k48 hu p0 a2)
   let p2:=fun hu=>k304 p1 hu
   let p3:=fun hu=>k322 a0 hu
   let p4:=nn (fun hu=>k66 a1 p3 hu)
   let p5:=fun hu=>k345 p4 hu
   k90 p2 a3 p5
  have k438:c 1 ≠ 0 → c 18 ≠ 0 → c 13 ≠ 1 → c 27 ≠ 2 → c 33 ≠ 2 → c 55 = 2 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k390 hu
   let p1:=nn (fun hu=>k436 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k336 hu p1
   let p3:=nn (fun hu=>k60 hu p0 p2)
   let p4:=fun hu=>k333 p3 hu
   let p5:=fun hu=>k437 hu p4 a3 a6
   let p6:=fun hu=>k326 hu p1
   let p7:=nn (fun hu=>k55 hu p5 p6)
   let p8:=fun hu=>k165 hu p7
   let p9:=fun hu=>k298 hu p7
   let p10:=nn (fun hu=>k48 p9 hu a3)
   let p11:=fun hu=>k243 hu p10
   let p12:=nn (fun hu=>k30 a1 p11 hu)
   let p13:=fun hu=>k161 hu p12
   let p14:=nn (fun hu=>k11 p8 hu p13)
   let p15:=fun hu=>k105 hu p14
   let p16:=nn (fun hu=>k3 a0 p15 hu)
   let p17:=fun hu=>k163 p14 hu
   let p18:=fun hu=>k278 hu p1
   let p19:=nn (fun hu=>k39 hu p17 p18)
   let p20:=fun hu=>k270 p19 hu
   k430 p16 a2 p20 a4
  have k439:c 4 ≠ 0 → c 46 ≠ 2 → c 44 ≠ 2 → c 41 ≠ 0 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k139 hu a4
   let p1:=nn (fun hu=>k7 a0 p0 hu)
   let p2:=fun hu=>k308 a4 hu
   let p3:=fun hu=>k410 hu a0 a3
   let p4:=nn (fun hu=>k87 hu p2 p3)
   let p5:=fun hu=>k381 hu p4
   let p6:=nn (fun hu=>k83 p5 hu a1)
   let p7:=fun hu=>k157 hu p6
   let p8:=fun hu=>k128 p1 hu
   let p9:=nn (fun hu=>k10 hu p7 p8)
   let p10:=fun hu=>k153 p9 hu
   let p11:=nn (fun hu=>k80 p10 hu a2)
   let p12:=fun hu=>k123 hu p11
   let p13:=fun hu=>k118 hu p1
   let p14:=nn (fun hu=>k6 hu p12 p13)
   let p15:=fun hu=>k119 p14 hu
   let p16:=fun hu=>k178 hu p4
   let p17:=fun hu=>k131 p1 hu
   let p18:=nn (fun hu=>k15 p16 hu p17)
   let p19:=fun hu=>k145 hu p18
   let p20:=nn (fun hu=>k9 p15 p19 hu)
   let p21:=fun hu=>k149 p20 hu
   let p22:=fun hu=>k252 hu p6
   let p23:=fun hu=>k152 p20 hu
   k409 p1 p21 a2 p22 p7 p23
  have k440:c 38 = 1 → c 15 ≠ 1 → c 16 ≠ 0 → c 2 ≠ 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k228 hu a0
   let p1:=nn (fun hu=>k27 a2 p0 hu)
   let p2:=fun hu=>k220 hu p1
   let p3:=nn (fun hu=>k26 hu a1 p2)
   let p4:=fun hu=>k221 p3 hu
   let p5:=nn (fun hu=>k80 p4 hu a4)
   let p6:=fun hu=>k123 hu p5
   let p7:=fun hu=>k147 hu p3
   let p8:=fun hu=>k151 hu a0
   let p9:=nn (fun hu=>k9 p7 p8 hu)
   let p10:=fun hu=>k121 hu p9
   k6 a3 p6 p10
  have k441:c 50 = 0 → c 38 ≠ 1 → c 19 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k381 hu a0
   let p1:=nn (fun hu=>k83 p0 hu a3)
   let p2:=fun hu=>k252 hu p1
   let p3:=fun hu=>k355 hu a0
   let p4:=nn (fun hu=>k71 p3 a1 hu)
   let p5:=fun hu=>k250 hu p4
   k34 a2 p2 p5
  have k442:c 41 ≠ 0 → c 41 ≠ 1 → c 28 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k76 a0 a1 hu)
   let p1:=fun hu=>k372 p0 hu
   let p2:=fun hu=>k369 p0 hu
   let p3:=nn (fun hu=>k439 hu p1 p2 a0 a2)
   let p4:=fun hu=>k141 p3 hu
   let p5:=fun hu=>k375 p0 hu
   let p6:=nn (fun hu=>k86 p4 hu p5)
   let p7:=fun hu=>k225 hu p6
   let p8:=fun hu=>k132 p3 hu
   let p9:=fun hu=>k116 hu p3
   let p10:=fun hu=>k440 hu p7 p8 p9 p2
   let p11:=fun hu=>k135 p3 hu
   let p12:=fun hu=>k441 hu p10 p11 p1
   let p13:=fun hu=>k308 a2 hu
   let p14:=nn (fun hu=>k87 p12 p13 hu)
   let p15:=fun hu=>k357 hu p14
   let p16:=nn (fun hu=>k71 hu p10 p15)
   let p17:=fun hu=>k150 hu p16
   let p18:=fun hu=>k129 p3 hu
   let p19:=fun hu=>k180 hu p14
   let p20:=nn (fun hu=>k15 p18 hu p19)
   let p21:=fun hu=>k145 hu p20
   let p22:=nn (fun hu=>k9 p17 p21 hu)
   let p23:=fun hu=>k149 p22 hu
   let p24:=nn (fun hu=>k26 hu p7 p23)
   let p25:=fun hu=>k221 p24 hu
   let p26:=fun hu=>k121 hu p22
   let p27:=nn (fun hu=>k6 p9 hu p26)
   let p28:=fun hu=>k123 p27 hu
   k80 p25 p28 p2
  have k443:c 44 ≠ 2 → c 4 = 0 → c 44 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k80 a2 hu a0)
   let p1:=fun hu=>k222 hu p0
   let p2:=fun hu=>k132 a1 hu
   let p3:=fun hu=>k116 hu a1
   let p4:=fun hu=>k440 hu p1 p2 p3 a0
   let p5:=fun hu=>k135 a1 hu
   let p6:=fun hu=>k126 a1 hu
   let p7:=fun hu=>k154 hu p0
   let p8:=nn (fun hu=>k10 p6 p7 hu)
   let p9:=fun hu=>k158 p8 hu
   let p10:=fun hu=>k441 hu p4 p5 p9
   let p11:=nn (fun hu=>k87 p10 a3 hu)
   let p12:=fun hu=>k357 hu p11
   let p13:=nn (fun hu=>k71 hu p4 p12)
   let p14:=fun hu=>k150 hu p13
   let p15:=fun hu=>k129 a1 hu
   let p16:=fun hu=>k180 hu p11
   let p17:=nn (fun hu=>k15 p15 hu p16)
   let p18:=fun hu=>k145 hu p17
   let p19:=fun hu=>k123 hu p0
   let p20:=nn (fun hu=>k6 p3 p19 hu)
   let p21:=fun hu=>k121 p20 hu
   k9 p14 p18 p21
  have k444:c 4 = 0 → c 46 ≠ 0 → c 44 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 hu a0
   let p1:=nn (fun hu=>k443 hu a0 a2 a3)
   let p2:=fun hu=>k124 hu p1
   let p3:=nn (fun hu=>k6 p0 hu p2)
   let p4:=fun hu=>k120 p3 hu
   let p5:=fun hu=>k126 a0 hu
   let p6:=fun hu=>k155 hu p1
   let p7:=nn (fun hu=>k10 p5 hu p6)
   let p8:=fun hu=>k157 p7 hu
   let p9:=nn (fun hu=>k83 a1 p8 hu)
   let p10:=fun hu=>k383 p9 hu
   let p11:=nn (fun hu=>k87 hu a3 p10)
   let p12:=fun hu=>k355 hu p11
   let p13:=fun hu=>k135 a0 hu
   let p14:=fun hu=>k253 hu p9
   let p15:=nn (fun hu=>k34 p13 hu p14)
   let p16:=fun hu=>k249 p15 hu
   let p17:=nn (fun hu=>k71 p12 p16 hu)
   let p18:=fun hu=>k152 hu p17
   let p19:=nn (fun hu=>k9 hu p4 p18)
   let p20:=fun hu=>k147 p19 hu
   let p21:=fun hu=>k132 a0 hu
   let p22:=fun hu=>k229 hu p17
   let p23:=nn (fun hu=>k27 p21 hu p22)
   let p24:=fun hu=>k219 hu p23
   let p25:=fun hu=>k223 hu p1
   k26 p20 p24 p25
  have k445:c 38 = 2 → c 5 ≠ 0 → c 9 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k357 a0 hu
   let p1:=nn (fun hu=>k87 hu a3 p0)
   let p2:=fun hu=>k178 hu p1
   let p3:=fun hu=>k152 hu a0
   let p4:=nn (fun hu=>k9 a1 hu p3)
   let p5:=fun hu=>k145 p4 hu
   k15 p2 p5 a2
  have k446:c 38 = 0 → c 19 ≠ 2 → c 46 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k248 hu a0
   let p1:=nn (fun hu=>k34 p0 hu a1)
   let p2:=fun hu=>k252 p1 hu
   let p3:=fun hu=>k355 a0 hu
   let p4:=nn (fun hu=>k87 p3 a3 hu)
   let p5:=fun hu=>k383 hu p4
   k83 a2 p2 p5
  have k447:c 38 = 1 → c 15 ≠ 1 → c 16 ≠ 2 → c 2 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k151 hu a0
   let p1:=fun hu=>k228 hu a0
   let p2:=nn (fun hu=>k27 hu p1 a2)
   let p3:=fun hu=>k218 hu p2
   let p4:=nn (fun hu=>k26 p3 a1 hu)
   let p5:=fun hu=>k149 hu p4
   let p6:=nn (fun hu=>k9 hu p0 p5)
   let p7:=fun hu=>k119 hu p6
   let p8:=fun hu=>k223 p4 hu
   let p9:=nn (fun hu=>k80 a4 hu p8)
   let p10:=fun hu=>k123 hu p9
   k6 p7 p10 a3
  have k448:c 55 = 2 → c 28 ≠ 2 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k388 hu
   let p2:=fun hu=>k217 hu a0
   let p3:=nn (fun hu=>k25 hu p1 p2)
   let p4:=fun hu=>k214 p3 hu
   let p5:=fun hu=>k366 hu a3
   let p6:=nn (fun hu=>k74 p4 hu p5)
   let p7:=fun hu=>k288 hu p6
   let p8:=fun hu=>k292 hu a0
   let p9:=nn (fun hu=>k43 hu p7 p8)
   let p10:=fun hu=>k284 p9 hu
   let p11:=fun hu=>k400 hu p10 a2
   let p12:=fun hu=>k254 hu p9
   let p13:=fun hu=>k363 p6 hu
   let p14:=fun hu=>k269 hu a3
   let p15:=nn (fun hu=>k435 hu p11 p12 p13 a0 a1 a2 p14)
   let p16:=fun hu=>k177 p15 hu
   let p17:=nn (fun hu=>k93 hu p0 p16)
   let p18:=fun hu=>k266 hu p17
   let p19:=nn (fun hu=>k37 p18 hu p14)
   let p20:=fun hu=>k261 p19 hu
   let p21:=fun hu=>k173 p15 hu
   let p22:=nn (fun hu=>k64 hu p20 p21)
   let p23:=fun hu=>k245 hu p22
   let p24:=fun hu=>k394 hu
   let p25:=fun hu=>k175 p15 hu
   let p26:=nn (fun hu=>k89 hu p24 p25)
   let p27:=fun hu=>k310 hu p26
   let p28:=nn (fun hu=>k52 p27 hu a1)
   let p29:=fun hu=>k208 hu p28
   let p30:=fun hu=>k428 hu p12 p13 a2
   let p31:=fun hu=>k387 hu
   let p32:=fun hu=>k283 hu a2
   let p33:=nn (fun hu=>k42 p31 hu p32)
   let p34:=fun hu=>k280 p33 hu
   let p35:=nn (fun hu=>k438 hu p23 p29 p30 p11 a0 p34)
   let p36:=fun hu=>k107 p35 hu
   let p37:=fun hu=>k170 p15 hu
   let p38:=nn (fun hu=>k17 p36 hu p37)
   let p39:=fun hu=>k193 p38 hu
   let p40:=nn (fun hu=>k442 hu p39 p28)
   let p41:=fun hu=>k367 p40 hu
   let p42:=fun hu=>k370 p40 hu
   let p43:=fun hu=>k308 p28 hu
   let p44:=fun hu=>k444 hu p42 p41 p43
   let p45:=fun hu=>k139 hu p28
   let p46:=nn (fun hu=>k7 p44 p45 hu)
   let p47:=fun hu=>k137 p46 hu
   let p48:=fun hu=>k446 hu p47 p42 p43
   let p49:=fun hu=>k373 p40 hu
   let p50:=fun hu=>k143 p46 hu
   let p51:=nn (fun hu=>k86 p49 hu p50)
   let p52:=fun hu=>k225 hu p51
   let p53:=fun hu=>k134 p46 hu
   let p54:=fun hu=>k118 hu p46
   let p55:=fun hu=>k447 hu p52 p53 p54 p41
   let p56:=nn (fun hu=>k71 p48 p55 hu)
   let p57:=fun hu=>k131 p46 hu
   let p58:=nn (fun hu=>k445 p56 hu p57 p43)
   let p59:=fun hu=>k119 hu p58
   let p60:=nn (fun hu=>k6 p59 hu p54)
   let p61:=fun hu=>k123 p60 hu
   let p62:=fun hu=>k147 p58 hu
   let p63:=nn (fun hu=>k26 p62 p52 hu)
   let p64:=fun hu=>k223 p63 hu
   k80 p41 p61 p64
  have k449:c 5 = 0 → c 15 ≠ 1 → c 44 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k119 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a3)
   let p2:=fun hu=>k123 p1 hu
   let p3:=fun hu=>k147 a0 hu
   let p4:=nn (fun hu=>k26 p3 a1 hu)
   let p5:=fun hu=>k223 p4 hu
   k80 a2 p2 p5
  have k450:c 34 = 1 → c 45 ≠ 1 → c 20 ≠ 0 → c 17 ≠ 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k261 hu a0
   let p1:=nn (fun hu=>k37 hu p0 a4)
   let p2:=fun hu=>k341 a0 hu
   let p3:=fun hu=>k398 hu p2 a2 a3
   let p4:=nn (fun hu=>k81 hu a1 p3)
   k263 p1 p4
  have k451:c 45 ≠ 1 → c 20 ≠ 0 → c 11 = 1 → c 8 ≠ 2 → c 11 ≠ 0 → c 57 = 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k190 a2 hu
   let p1:=fun hu=>k241 hu a5
   let p2:=fun hu=>k450 hu a0 a1 p1 a6
   let p3:=fun hu=>k424 hu p2 a4 a3
   let p4:=nn (fun hu=>k30 hu p0 p3)
   let p5:=fun hu=>k242 p4 hu
   let p6:=fun hu=>k428 hu a1 a0 a5
   let p7:=nn (fun hu=>k48 p5 hu p6)
   let p8:=fun hu=>k302 p7 hu
   let p9:=fun hu=>k169 hu a2
   let p10:=nn (fun hu=>k14 hu p9 a3)
   let p11:=fun hu=>k171 p10 hu
   let p12:=nn (fun hu=>k64 p11 p2 hu)
   let p13:=fun hu=>k342 p12 hu
   let p14:=nn (fun hu=>k78 hu p8 p13)
   let p15:=fun hu=>k398 hu p8 a1 p1
   let p16:=nn (fun hu=>k81 hu a0 p15)
   k376 p14 p16
  have k452:c 36 = 1 → c 31 ≠ 0 → c 30 ≠ 1 → c 7 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k350 a0 hu
   let p1:=nn (fun hu=>k72 hu p0 a4)
   let p2:=fun hu=>k273 hu p1
   let p3:=fun hu=>k331 hu a0
   let p4:=nn (fun hu=>k58 a1 p3 hu)
   let p5:=fun hu=>k272 hu p4
   let p6:=nn (fun hu=>k39 p2 hu p5)
   let p7:=fun hu=>k277 p6 hu
   let p8:=fun hu=>k358 p1 hu
   let p9:=fun hu=>k391 hu
   let p10:=nn (fun hu=>k79 p8 p9 hu)
   let p11:=fun hu=>k380 p10 hu
   let p12:=nn (fun hu=>k92 hu p7 p11)
   let p13:=fun hu=>k324 hu p12
   let p14:=fun hu=>k163 hu p6
   let p15:=nn (fun hu=>k11 a3 p14 hu)
   let p16:=fun hu=>k167 p15 hu
   k55 p13 a2 p16
  have k453:c 31 ≠ 0 → c 33 ≠ 2 → c 30 ≠ 1 → c 7 ≠ 0 → c 39 ≠ 2 → c 36 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k452 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k67 a5 p0 hu)
   let p2:=fun hu=>k348 p1 hu
   let p3:=nn (fun hu=>k69 hu a6 p2)
   let p4:=fun hu=>k337 hu p3
   let p5:=fun hu=>k332 hu p1
   let p6:=nn (fun hu=>k58 a0 hu p5)
   let p7:=fun hu=>k328 p6 hu
   k61 p4 p7 a1
  have k454:c 33 ≠ 2 → c 30 ≠ 1 → c 7 ≠ 0 → c 39 ≠ 2 → c 36 ≠ 0 → c 37 ≠ 1 → c 1 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k453 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k327 p0 hu
   let p2:=nn (fun hu=>k61 p1 hu a0)
   let p3:=fun hu=>k211 hu p2
   let p4:=fun hu=>k113 hu p0
   let p5:=nn (fun hu=>k3 p4 a6 hu)
   let p6:=fun hu=>k112 p5 hu
   k23 a7 p3 p6
  have k455:c 33 = 2 → c 13 ≠ 0 → c 10 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k295 hu a0
   let p1:=nn (fun hu=>k45 hu a3 p0)
   let p2:=fun hu=>k183 hu p1
   let p3:=fun hu=>k212 hu a0
   let p4:=nn (fun hu=>k23 a1 hu p3)
   let p5:=fun hu=>k181 hu p4
   k16 p2 p5 a2
  have k456:c 18 = 0 → c 39 ≠ 2 → c 36 ≠ 0 → c 37 ≠ 1 → c 1 ≠ 1 → c 33 ≠ 2 → c 13 ≠ 0 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k390 hu
   let p2:=fun hu=>k242 a0 hu
   let p3:=fun hu=>k159 hu a0
   let p4:=nn (fun hu=>k454 a5 hu p3 a1 a2 a3 a4 a6)
   let p5:=fun hu=>k299 hu p4
   let p6:=nn (fun hu=>k48 p2 p5 hu)
   let p7:=fun hu=>k306 p6 hu
   let p8:=nn (fun hu=>k90 hu a7 p7)
   let p9:=fun hu=>k343 hu p8
   let p10:=fun hu=>k322 p4 hu
   let p11:=nn (fun hu=>k66 p9 p10 hu)
   let p12:=fun hu=>k334 hu p11
   let p13:=nn (fun hu=>k60 hu p1 p12)
   let p14:=fun hu=>k335 p13 hu
   let p15:=fun hu=>k325 p4 hu
   let p16:=nn (fun hu=>k92 p14 p15 hu)
   let p17:=fun hu=>k380 hu p16
   let p18:=nn (fun hu=>k79 hu p0 p17)
   let p19:=fun hu=>k358 hu p18
   let p20:=nn (fun hu=>k72 p19 hu a1)
   let p21:=fun hu=>k350 hu p20
   let p22:=nn (fun hu=>k67 a2 p21 hu)
   let p23:=fun hu=>k348 p22 hu
   let p24:=nn (fun hu=>k69 hu a3 p23)
   let p25:=fun hu=>k337 hu p24
   let p26:=fun hu=>k166 hu p4
   let p27:=nn (fun hu=>k11 p3 p26 hu)
   let p28:=fun hu=>k106 hu p27
   let p29:=nn (fun hu=>k3 hu a4 p28)
   let p30:=fun hu=>k113 p29 hu
   let p31:=fun hu=>k332 hu p22
   let p32:=nn (fun hu=>k58 p30 hu p31)
   let p33:=fun hu=>k328 p32 hu
   k61 p25 p33 a5
  have k457:c 1 = 2 → c 36 ≠ 0 → c 37 ≠ 1 → c 33 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k112 a0 hu
   let p1:=nn (fun hu=>k23 a4 hu p0)
   let p2:=fun hu=>k211 p1 hu
   let p3:=nn (fun hu=>k61 hu p2 a3)
   let p4:=fun hu=>k327 hu p3
   let p5:=fun hu=>k115 a0 hu
   let p6:=nn (fun hu=>k58 p4 hu p5)
   let p7:=fun hu=>k331 p6 hu
   let p8:=fun hu=>k337 p3 hu
   let p9:=nn (fun hu=>k69 p8 a2 hu)
   let p10:=fun hu=>k348 hu p9
   k67 a1 p7 p10
  have k458:c 24 = 1 → c 11 = 1 → c 33 ≠ 2 → c 13 ≠ 0 → c 55 ≠ 2 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k108 hu a1
   let p1:=fun hu=>k291 a0 hu
   let p2:=nn (fun hu=>k94 hu p1 a4)
   let p3:=fun hu=>k352 hu p2
   let p4:=fun hu=>k285 a0 hu
   let p5:=fun hu=>k457 hu p3 p4 a2 a3
   let p6:=nn (fun hu=>k3 hu p0 p5)
   let p7:=fun hu=>k104 p6 hu
   let p8:=fun hu=>k113 p6 hu
   let p9:=fun hu=>k384 hu p2
   let p10:=fun hu=>k392 hu
   let p11:=nn (fun hu=>k84 p9 p10 hu)
   let p12:=fun hu=>k361 hu p11
   let p13:=nn (fun hu=>k453 p8 a2 hu p7 p12 p3 p4)
   let p14:=fun hu=>k166 hu p13
   let p15:=fun hu=>k456 hu p12 p3 p4 p0 a2 a3 a5
   let p16:=fun hu=>k190 a1 hu
   let p17:=nn (fun hu=>k30 p15 p16 hu)
   let p18:=fun hu=>k161 hu p17
   k11 p7 p14 p18
  have k459:c 39 ≠ 2 → c 37 ≠ 1 → c 36 ≠ 0 → c 11 = 1 → c 33 ≠ 2 → c 13 ≠ 0 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k108 hu a3
   let p1:=fun hu=>k457 hu a2 a1 a4 a5
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k104 p2 hu
   let p4:=fun hu=>k456 hu a0 a2 a1 p0 a4 a5 a6
   let p5:=fun hu=>k190 a3 hu
   let p6:=nn (fun hu=>k30 p4 p5 hu)
   let p7:=fun hu=>k161 hu p6
   let p8:=nn (fun hu=>k11 p3 hu p7)
   let p9:=fun hu=>k113 p2 hu
   let p10:=nn (fun hu=>k453 p9 a4 hu p3 a0 a2 a1)
   k166 p8 p10
  have k460:c 39 = 2 → c 36 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k392 hu
   let p1:=fun hu=>k361 a0 hu
   let p2:=nn (fun hu=>k84 hu p0 p1)
   let p3:=fun hu=>k384 p2 hu
   let p4:=fun hu=>k351 hu a0
   let p5:=nn (fun hu=>k67 a1 hu p4)
   let p6:=fun hu=>k353 p5 hu
   k94 p3 p6 a2
  have k461:c 39 = 1 → c 34 ≠ 0 → c 31 ≠ 1 → c 36 ≠ 0 → c 42 ≠ 1 → c 11 = 2 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k350 hu a0
   let p1:=nn (fun hu=>k67 a3 p0 hu)
   let p2:=fun hu=>k332 hu p1
   let p3:=nn (fun hu=>k58 hu a2 p2)
   let p4:=fun hu=>k113 hu p3
   let p5:=fun hu=>k109 hu a5
   let p6:=nn (fun hu=>k3 p4 hu p5)
   let p7:=fun hu=>k105 p6 hu
   let p8:=fun hu=>k270 hu p3
   let p9:=fun hu=>k274 hu a0
   let p10:=nn (fun hu=>k39 p8 p9 hu)
   let p11:=fun hu=>k164 hu p10
   let p12:=nn (fun hu=>k11 hu p7 p11)
   let p13:=fun hu=>k165 p12 hu
   let p14:=fun hu=>k159 p12 hu
   let p15:=fun hu=>k191 a5 hu
   let p16:=nn (fun hu=>k30 p14 hu p15)
   let p17:=fun hu=>k246 p16 hu
   let p18:=nn (fun hu=>k64 a1 p17 hu)
   let p19:=fun hu=>k342 p18 hu
   let p20:=nn (fun hu=>k78 hu a4 p19)
   let p21:=fun hu=>k301 hu p20
   let p22:=fun hu=>k243 p16 hu
   let p23:=nn (fun hu=>k48 p21 p22 hu)
   let p24:=fun hu=>k300 p23 hu
   let p25:=nn (fun hu=>k55 p13 hu p24)
   let p26:=fun hu=>k325 p25 hu
   let p27:=fun hu=>k278 p10 hu
   let p28:=nn (fun hu=>k92 hu p26 p27)
   let p29:=fun hu=>k335 hu p28
   let p30:=fun hu=>k390 hu
   let p31:=fun hu=>k306 p23 hu
   let p32:=nn (fun hu=>k90 hu a6 p31)
   let p33:=fun hu=>k343 hu p32
   let p34:=fun hu=>k322 p25 hu
   let p35:=nn (fun hu=>k66 p33 p34 hu)
   let p36:=fun hu=>k334 hu p35
   k60 p29 p30 p36
  have k462:c 27 = 0 → c 34 ≠ 0 → c 42 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k30 p0 hu a3)
   let p2:=fun hu=>k246 p1 hu
   let p3:=fun hu=>k301 a0 hu
   let p4:=nn (fun hu=>k78 p3 a2 hu)
   let p5:=fun hu=>k342 hu p4
   k64 a1 p2 p5
  have k463:c 30 = 1 → c 35 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k325 a0 hu
   let p1:=nn (fun hu=>k92 hu p0 a2)
   let p2:=fun hu=>k335 hu p1
   let p3:=fun hu=>k390 hu
   let p4:=fun hu=>k322 a0 hu
   let p5:=nn (fun hu=>k66 a1 p4 hu)
   let p6:=fun hu=>k334 hu p5
   k60 p2 p3 p6
  have k464:c 30 = 0 → c 7 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k273 hu a2
   let p1:=fun hu=>k165 hu a0
   let p2:=nn (fun hu=>k11 p1 a1 hu)
   let p3:=fun hu=>k164 p2 hu
   let p4:=nn (fun hu=>k39 p0 hu p3)
   let p5:=fun hu=>k324 a0 hu
   let p6:=fun hu=>k358 a2 hu
   let p7:=fun hu=>k391 hu
   let p8:=nn (fun hu=>k79 p6 p7 hu)
   let p9:=fun hu=>k380 p8 hu
   let p10:=nn (fun hu=>k92 p5 hu p9)
   k277 p4 p10
  have k465:c 30 = 2 → c 7 ≠ 1 → c 27 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k11 hu a1 p0)
   let p2:=fun hu=>k159 p1 hu
   let p3:=fun hu=>k300 hu a0
   let p4:=nn (fun hu=>k48 a2 hu p3)
   let p5:=fun hu=>k243 hu p4
   k30 p2 p5 a3
  have k466:c 30 = 1 → c 27 ≠ 0 → c 53 ≠ 2 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k463 a0 hu a2)
   let p1:=fun hu=>k343 p0 hu
   let p2:=fun hu=>k299 hu a0
   let p3:=nn (fun hu=>k48 a1 p2 hu)
   let p4:=fun hu=>k306 p3 hu
   k90 p1 a3 p4
  have k467:c 30 = 0 → c 30 ≠ 1 → c 39 = 0 → c 39 ≠ 2 → c 36 ≠ 0 → c 37 ≠ 1 → c 33 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k165 hu a0
   let p1:=nn (fun hu=>k454 a6 a1 p0 a3 a4 a5 hu a7)
   let p2:=nn (fun hu=>k464 a0 hu a2)
   k105 p1 p2
  have k468:c 34 ≠ 0 → c 31 ≠ 1 → c 39 ≠ 2 → c 36 ≠ 0 → c 42 ≠ 1 → c 37 ≠ 1 → c 11 = 2 → c 33 ≠ 2 → c 13 ≠ 0 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k191 a6 hu
   let p1:=fun hu=>k462 hu a0 a4 p0
   let p2:=fun hu=>k461 hu a0 a1 a3 a4 a6 a9
   let p3:=nn (fun hu=>k72 hu p2 a2)
   let p4:=fun hu=>k358 p3 hu
   let p5:=fun hu=>k391 hu
   let p6:=nn (fun hu=>k79 p4 p5 hu)
   let p7:=fun hu=>k380 p6 hu
   let p8:=fun hu=>k466 hu p1 p7 a9
   let p9:=fun hu=>k467 hu p8 p3 a2 a3 a5 a7 a8
   let p10:=nn (fun hu=>k55 p9 p8 hu)
   let p11:=nn (fun hu=>k465 p10 hu p1 p0)
   let p12:=fun hu=>k12 hu p11
   let p13:=fun hu=>k105 hu p11
   k454 a7 p8 p12 a2 a3 a5 p13 a8
  have k469:c 20 = 0 → c 37 ≠ 2 → c 11 = 2 → c 33 ≠ 2 → c 13 ≠ 0 → c 55 ≠ 2 → c 57 = 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k257 a0 hu
   let p1:=fun hu=>k195 hu a0
   let p2:=fun hu=>k206 hu a6
   let p3:=nn (fun hu=>k20 p1 hu p2)
   let p4:=fun hu=>k202 p3 hu
   let p5:=nn (fun hu=>k69 hu p4 a1)
   let p6:=fun hu=>k337 hu p5
   let p7:=nn (fun hu=>k61 p6 hu a3)
   let p8:=fun hu=>k328 hu p7
   let p9:=fun hu=>k346 hu p5
   let p10:=fun hu=>k460 hu p9 a5
   let p11:=fun hu=>k230 hu a0
   let p12:=fun hu=>k241 hu a6
   let p13:=nn (fun hu=>k28 p11 hu p12)
   let p14:=fun hu=>k234 p13 hu
   let p15:=fun hu=>k237 p13 hu
   let p16:=nn (fun hu=>k468 hu p8 p10 p9 p14 p4 a2 a3 a4 p15)
   let p17:=fun hu=>k260 hu p16
   let p18:=nn (fun hu=>k37 p17 hu a7)
   let p19:=fun hu=>k264 p18 hu
   let p20:=fun hu=>k340 p16 hu
   let p21:=nn (fun hu=>k78 p20 p14 hu)
   let p22:=fun hu=>k378 p21 hu
   k81 p0 p19 p22
  have k470:c 24 = 2 → c 11 = 2 → c 33 ≠ 2 → c 8 ≠ 2 → c 13 ≠ 0 → c 11 ≠ 0 → c 55 ≠ 2 → c 28 ≠ 2 → c 57 = 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=fun hu=>k469 hu p0 a1 a2 a4 a6 a8 a9
   let p2:=fun hu=>k256 hu a0
   let p3:=nn (fun hu=>k35 p1 hu p2)
   let p4:=fun hu=>k231 hu p3
   let p5:=fun hu=>k241 hu a8
   let p6:=nn (fun hu=>k28 hu p4 p5)
   let p7:=fun hu=>k233 p6 hu
   let p8:=fun hu=>k196 hu p3
   let p9:=fun hu=>k206 hu a8
   let p10:=nn (fun hu=>k20 hu p8 p9)
   let p11:=fun hu=>k201 p10 hu
   let p12:=nn (fun hu=>k69 p11 hu p0)
   let p13:=fun hu=>k338 hu p12
   let p14:=nn (fun hu=>k61 hu p13 a2)
   let p15:=fun hu=>k327 hu p14
   let p16:=fun hu=>k258 p3 hu
   let p17:=fun hu=>k420 hu a3 a2 p1 p16 a7 a8 a9
   let p18:=nn (fun hu=>k426 p15 a5 p17 a3 p1 p16 hu a8 a9)
   let p19:=fun hu=>k349 hu p18
   let p20:=fun hu=>k347 hu p12
   let p21:=nn (fun hu=>k67 p19 p20 hu)
   let p22:=fun hu=>k332 hu p21
   let p23:=nn (fun hu=>k58 p15 hu p22)
   let p24:=fun hu=>k114 hu p23
   let p25:=fun hu=>k109 hu a1
   let p26:=nn (fun hu=>k3 hu p24 p25)
   let p27:=fun hu=>k104 p26 hu
   let p28:=fun hu=>k273 hu p18
   let p29:=fun hu=>k271 hu p23
   let p30:=nn (fun hu=>k39 p28 p29 hu)
   let p31:=fun hu=>k164 hu p30
   let p32:=nn (fun hu=>k11 p27 hu p31)
   let p33:=fun hu=>k160 p32 hu
   let p34:=fun hu=>k191 a1 hu
   let p35:=nn (fun hu=>k30 hu p33 p34)
   let p36:=fun hu=>k242 p35 hu
   let p37:=fun hu=>k428 hu p1 p16 a8
   let p38:=nn (fun hu=>k48 p36 hu p37)
   let p39:=fun hu=>k302 p38 hu
   let p40:=fun hu=>k245 p35 hu
   let p41:=fun hu=>k450 hu p16 p1 p5 a9
   let p42:=nn (fun hu=>k64 p40 p41 hu)
   let p43:=fun hu=>k342 p42 hu
   k78 p7 p39 p43
  have k471:c 18 = 0 → c 34 ≠ 1 → c 27 ≠ 2 → c 45 ≠ 1 → c 20 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=nn (fun hu=>k48 p0 hu a2)
   let p2:=fun hu=>k302 p1 hu
   let p3:=fun hu=>k245 a0 hu
   let p4:=nn (fun hu=>k64 p3 a1 hu)
   let p5:=fun hu=>k342 p4 hu
   let p6:=nn (fun hu=>k78 hu p2 p5)
   let p7:=fun hu=>k398 hu p2 a4 a5
   let p8:=nn (fun hu=>k81 hu a3 p7)
   k376 p6 p8
  have k472:c 36 = 2 → c 31 ≠ 1 → c 37 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k332 hu a0
   let p1:=nn (fun hu=>k58 hu a1 p0)
   let p2:=fun hu=>k327 p1 hu
   let p3:=fun hu=>k348 a0 hu
   let p4:=nn (fun hu=>k69 a2 hu p3)
   let p5:=fun hu=>k338 hu p4
   k61 p2 p5 a3
  have k473:c 24 = 0 → c 18 ≠ 2 → c 1 ≠ 2 → c 33 ≠ 2 → c 8 ≠ 2 → c 11 ≠ 0 → c 28 ≠ 2 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=fun hu=>k448 hu a6 a7 a8
   let p2:=nn (fun hu=>k94 p0 hu p1)
   let p3:=fun hu=>k353 hu p2
   let p4:=fun hu=>k287 a0 hu
   let p5:=fun hu=>k366 hu a8
   let p6:=nn (fun hu=>k74 p4 hu p5)
   let p7:=fun hu=>k363 p6 hu
   let p8:=fun hu=>k254 hu a0
   let p9:=fun hu=>k241 hu a7
   let p10:=fun hu=>k269 hu a8
   let p11:=fun hu=>k450 hu p7 p8 p9 p10
   let p12:=fun hu=>k428 hu p8 p7 a7
   let p13:=fun hu=>k471 hu p11 p12 p7 p8 p9
   let p14:=nn (fun hu=>k30 p13 hu a1)
   let p15:=fun hu=>k243 p14 hu
   let p16:=nn (fun hu=>k48 hu p15 p12)
   let p17:=fun hu=>k298 p16 hu
   let p18:=fun hu=>k160 hu p14
   let p19:=fun hu=>k420 hu a4 a3 p8 p7 a6 a7 p10
   let p20:=fun hu=>k421 hu p17 p18 a2 p19
   let p21:=fun hu=>k284 a0 hu
   let p22:=fun hu=>k472 hu p20 p21 a3
   let p23:=nn (fun hu=>k67 hu p3 p22)
   let p24:=fun hu=>k330 hu p23
   let p25:=fun hu=>k349 p23 hu
   k426 p24 a5 p19 a4 p8 p7 p25 a7 p10
  have k474:c 45 = 1 → c 31 ≠ 1 → c 39 ≠ 2 → c 36 ≠ 0 → c 37 ≠ 1 → c 11 = 2 → c 33 ≠ 2 → c 13 ≠ 0 → c 52 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k264 hu a0
   let p1:=nn (fun hu=>k37 hu p0 a9)
   let p2:=fun hu=>k377 hu a0
   let p3:=nn (fun hu=>k468 hu a1 a2 a3 p2 a4 a5 a6 a7 a8)
   k260 p1 p3
  have k475:c 31 ≠ 1 → c 39 ≠ 2 → c 36 ≠ 0 → c 45 ≠ 0 → c 37 ≠ 1 → c 20 ≠ 1 → c 11 = 2 → c 33 ≠ 2 → c 13 ≠ 0 → c 57 = 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k283 hu a9
   let p2:=nn (fun hu=>k42 p0 hu p1)
   let p3:=fun hu=>k280 p2 hu
   let p4:=fun hu=>k474 hu a0 a1 a2 a4 a6 a7 a8 p3 a10
   let p5:=nn (fun hu=>k81 a3 p4 hu)
   let p6:=fun hu=>k259 hu p5
   let p7:=nn (fun hu=>k35 hu a5 p6)
   let p8:=fun hu=>k230 hu p7
   let p9:=fun hu=>k241 hu a9
   let p10:=nn (fun hu=>k28 p8 hu p9)
   let p11:=fun hu=>k234 p10 hu
   let p12:=nn (fun hu=>k468 hu a0 a1 a2 p11 a4 a6 a7 a8 p3)
   let p13:=fun hu=>k378 hu p5
   let p14:=nn (fun hu=>k78 hu p11 p13)
   k340 p12 p14
  have k476:c 39 ≠ 2 → c 36 ≠ 0 → c 21 ≠ 2 → c 45 ≠ 0 → c 37 ≠ 1 → c 20 ≠ 1 → c 11 = 2 → c 33 ≠ 2 → c 13 ≠ 0 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k475 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a2)
   let p1:=fun hu=>k328 p0 hu
   let p2:=nn (fun hu=>k61 hu p1 a7)
   let p3:=fun hu=>k337 p2 hu
   let p4:=fun hu=>k331 p0 hu
   let p5:=nn (fun hu=>k67 a1 p4 hu)
   let p6:=fun hu=>k348 p5 hu
   k69 p3 a4 p6
  have k477:c 11 = 2 → c 1 ≠ 2 → c 13 ≠ 0 → c 33 ≠ 2 → c 36 ≠ 0 → c 28 ≠ 2 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=fun hu=>k170 hu a0
   let p2:=fun hu=>k18 hu a0
   let p3:=fun hu=>k473 hu p0 a1 a3 p1 p2 a5 a6 a7
   let p4:=fun hu=>k448 hu a5 a6 a7
   let p5:=fun hu=>k269 hu a7
   let p6:=fun hu=>k470 hu a0 a3 p1 a2 p2 p4 a5 a6 p5
   let p7:=nn (fun hu=>k43 p3 hu p6)
   let p8:=fun hu=>k288 p7 hu
   let p9:=fun hu=>k366 hu a7
   let p10:=nn (fun hu=>k74 hu p8 p9)
   let p11:=fun hu=>k460 hu a4 p4
   let p12:=fun hu=>k285 p7 hu
   let p13:=fun hu=>k255 hu p7
   let p14:=nn (fun hu=>k476 p11 a4 p5 hu p12 p13 a0 a3 a2 a6)
   k362 p10 p14
  have k478:c 24 = 0 → c 31 ≠ 1 → c 33 ≠ 2 → c 36 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k284 a0 hu
   let p1:=fun hu=>k472 hu a1 p0 a2
   let p2:=nn (fun hu=>k67 a3 hu p1)
   let p3:=fun hu=>k290 a0 hu
   let p4:=nn (fun hu=>k94 p3 hu a4)
   k353 p2 p4
  have k479:c 45 = 0 → c 37 ≠ 1 → c 24 ≠ 0 → c 12 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k362 hu a0
   let p1:=nn (fun hu=>k74 p0 hu a4)
   let p2:=fun hu=>k288 hu p1
   let p3:=nn (fun hu=>k43 a2 p2 hu)
   let p4:=fun hu=>k286 p3 hu
   let p5:=nn (fun hu=>k69 hu a1 p4)
   let p6:=fun hu=>k201 hu p5
   let p7:=fun hu=>k257 hu a0
   let p8:=fun hu=>k256 hu p3
   let p9:=nn (fun hu=>k35 p7 hu p8)
   let p10:=fun hu=>k196 hu p9
   k20 p6 p10 a3
  have k480:c 53 ≠ 2 → c 30 ≠ 2 → c 22 ≠ 0 → c 27 ≠ 0 → c 7 ≠ 1 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k466 hu a3 a0 a5
   let p1:=nn (fun hu=>k55 hu p0 a1)
   let p2:=fun hu=>k324 p1 hu
   let p3:=nn (fun hu=>k92 p2 hu a0)
   let p4:=fun hu=>k277 hu p3
   let p5:=fun hu=>k165 hu p1
   let p6:=nn (fun hu=>k11 p5 a4 hu)
   let p7:=fun hu=>k164 p6 hu
   k39 a2 p4 p7
  have k481:c 53 = 2 → c 22 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k380 hu a0
   let p2:=nn (fun hu=>k79 hu p0 p1)
   let p3:=fun hu=>k358 hu p2
   let p4:=fun hu=>k278 hu a0
   let p5:=nn (fun hu=>k39 a1 hu p4)
   let p6:=fun hu=>k274 p5 hu
   k72 p3 p6 a2
  have k482:c 34 = 1 → c 8 ≠ 0 → c 21 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k261 hu a0
   let p1:=nn (fun hu=>k37 hu p0 a2)
   let p2:=fun hu=>k266 p1 hu
   let p3:=fun hu=>k395 hu
   let p4:=fun hu=>k172 hu a0
   let p5:=nn (fun hu=>k14 a1 p4 hu)
   let p6:=fun hu=>k177 p5 hu
   k93 p2 p3 p6
  have k483:c 53 ≠ 2 → c 30 ≠ 2 → c 27 ≠ 0 → c 37 ≠ 1 → c 7 ≠ 1 → c 33 ≠ 2 → c 39 ≠ 2 → c 36 ≠ 0 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k480 a0 a1 hu a2 a4 a8)
   let p1:=fun hu=>k270 p0 hu
   let p2:=fun hu=>k466 hu a2 a0 a8
   let p3:=fun hu=>k162 hu p0
   k453 p1 a5 p2 p3 a6 a7 a3
  have k484:c 22 = 0 → c 31 ≠ 1 → c 39 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a2)
   let p2:=fun hu=>k350 hu p1
   let p3:=fun hu=>k270 a0 hu
   let p4:=nn (fun hu=>k58 p3 a1 hu)
   let p5:=fun hu=>k332 p4 hu
   k67 a3 p2 p5
  have k485:c 34 = 0 → c 42 ≠ 1 → c 45 ≠ 0 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k260 hu a0
   let p1:=nn (fun hu=>k37 p0 hu a3)
   let p2:=fun hu=>k264 p1 hu
   let p3:=fun hu=>k340 a0 hu
   let p4:=nn (fun hu=>k78 p3 a1 hu)
   let p5:=fun hu=>k378 p4 hu
   k81 a2 p2 p5
  have k486:c 42 ≠ 1 → c 45 ≠ 0 → c 53 ≠ 2 → c 22 ≠ 0 → c 34 ≠ 1 → c 7 ≠ 1 → c 52 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k485 hu a0 a1 a7
   let p1:=nn (fun hu=>k64 p0 a4 hu)
   let p2:=fun hu=>k247 hu p1
   let p3:=fun hu=>k462 hu p0 a0 p2
   let p4:=fun hu=>k465 hu a5 p3 p2
   k480 a2 p4 a3 p3 a5 a6
  have k487:c 37 ≠ 1 → c 53 ≠ 2 → c 22 ≠ 0 → c 34 ≠ 1 → c 24 ≠ 0 → c 7 ≠ 1 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k206 hu a6
   let p1:=fun hu=>k366 hu a7
   let p2:=fun hu=>k479 hu a0 a4 p0 p1
   let p3:=fun hu=>k387 hu
   let p4:=fun hu=>k283 hu a6
   let p5:=nn (fun hu=>k42 p3 hu p4)
   let p6:=fun hu=>k280 p5 hu
   let p7:=fun hu=>k269 hu a7
   let p8:=nn (fun hu=>k486 hu p2 a1 a2 a3 a5 p6 p7)
   let p9:=fun hu=>k234 hu p8
   let p10:=fun hu=>k241 hu a6
   let p11:=nn (fun hu=>k28 hu p9 p10)
   let p12:=fun hu=>k230 p11 hu
   let p13:=fun hu=>k377 p8 hu
   let p14:=nn (fun hu=>k81 p2 p13 hu)
   let p15:=fun hu=>k259 hu p14
   let p16:=nn (fun hu=>k35 p12 hu p15)
   let p17:=fun hu=>k196 hu p16
   let p18:=nn (fun hu=>k20 hu p17 p0)
   let p19:=fun hu=>k201 p18 hu
   let p20:=fun hu=>k255 p16 hu
   let p21:=nn (fun hu=>k43 a4 p20 hu)
   let p22:=fun hu=>k286 p21 hu
   k69 p19 a0 p22
  have k488:c 13 ≠ 0 → c 33 ≠ 2 → c 36 ≠ 0 → c 11 ≠ 1 → c 13 ≠ 1 → c 28 ≠ 2 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k23 a0 a4 hu)
   let p1:=fun hu=>k112 hu p0
   let p2:=fun hu=>k477 hu p1 a0 a1 a2 a5 a6 a7
   let p3:=nn (fun hu=>k17 hu a3 p2)
   let p4:=fun hu=>k107 hu p3
   let p5:=nn (fun hu=>k3 p4 hu p1)
   let p6:=fun hu=>k114 p5 hu
   let p7:=fun hu=>k448 hu a5 a6 a7
   let p8:=fun hu=>k460 hu a2 p7
   let p9:=fun hu=>k484 hu p6 p8 a2
   let p10:=fun hu=>k481 hu p9 p8
   let p11:=fun hu=>k168 hu p3
   let p12:=fun hu=>k269 hu a7
   let p13:=fun hu=>k482 hu p11 p12
   let p14:=fun hu=>k478 hu p6 a1 a2 p7
   let p15:=fun hu=>k105 p5 hu
   let p16:=nn (fun hu=>k487 hu p10 p9 p13 p14 p15 a6 a7)
   let p17:=fun hu=>k347 hu p16
   let p18:=fun hu=>k70 hu p16
   let p19:=fun hu=>k472 hu p6 p18 a1
   k67 a2 p17 p19
  have k489:c 52 ≠ 1 → c 52 ≠ 2 → c 27 ≠ 1 → c 7 ≠ 1 → c 22 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k90 hu a0 a1)
   let p1:=fun hu=>k304 hu p0
   let p2:=nn (fun hu=>k48 p1 a2 hu)
   let p3:=nn (fun hu=>k480 a5 hu a4 p1 a3 a0)
   k300 p2 p3
  have k490:c 52 = 1 → c 30 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k387 hu
   let p2:=fun hu=>k280 hu a0
   let p3:=nn (fun hu=>k42 p1 p2 hu)
   let p4:=fun hu=>k279 p3 hu
   let p5:=nn (fun hu=>k47 hu p0 p4)
   let p6:=fun hu=>k297 p5 hu
   let p7:=fun hu=>k463 hu p6 a2
   let p8:=nn (fun hu=>k55 a1 p7 hu)
   let p9:=fun hu=>k344 hu a0
   let p10:=nn (fun hu=>k66 p6 p9 hu)
   k323 p8 p10
  have k491:c 24 = 0 → c 57 = 2 → c 31 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k360 a3 hu
   let p1:=fun hu=>k392 hu
   let p2:=nn (fun hu=>k84 p0 p1 hu)
   let p3:=fun hu=>k284 a0 hu
   let p4:=fun hu=>k400 hu p3 a1
   let p5:=fun hu=>k349 hu a3
   let p6:=nn (fun hu=>k478 a0 a2 p4 p5 hu)
   k385 p2 p6
  have k492:c 20 = 2 → c 37 ≠ 1 → c 24 ≠ 0 → c 12 ≠ 2 → c 45 ≠ 1 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k256 a0 hu
   let p1:=nn (fun hu=>k43 a2 hu p0)
   let p2:=fun hu=>k291 p1 hu
   let p3:=nn (fun hu=>k94 hu p2 a5)
   let p4:=fun hu=>k216 hu p3
   let p5:=fun hu=>k388 hu
   let p6:=fun hu=>k259 a0 hu
   let p7:=nn (fun hu=>k81 hu a4 p6)
   let p8:=nn (fun hu=>k479 p7 a1 a2 a3 hu)
   let p9:=fun hu=>k215 hu p8
   k25 p4 p5 p9
  have k493:c 37 ≠ 1 → c 24 ≠ 0 → c 12 ≠ 2 → c 20 ≠ 0 → c 45 ≠ 1 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k492 hu a0 a1 a2 a4 a5
   let p1:=nn (fun hu=>k35 a3 hu p0)
   let p2:=fun hu=>k196 hu p1
   let p3:=nn (fun hu=>k20 hu p2 a2)
   let p4:=fun hu=>k201 p3 hu
   let p5:=fun hu=>k255 p1 hu
   let p6:=nn (fun hu=>k43 a1 p5 hu)
   let p7:=fun hu=>k286 p6 hu
   k69 p4 a0 p7
  have k494:c 42 = 1 → c 31 ≠ 1 → c 39 = 0 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k349 hu a2
   let p1:=fun hu=>k234 hu a0
   let p2:=fun hu=>k238 hu a3
   let p3:=nn (fun hu=>k28 hu p1 p2)
   let p4:=fun hu=>k239 p3 hu
   let p5:=fun hu=>k387 hu
   let p6:=fun hu=>k281 hu a3
   let p7:=nn (fun hu=>k42 p5 hu p6)
   let p8:=fun hu=>k282 p7 hu
   let p9:=nn (fun hu=>k96 p4 p8 hu)
   let p10:=fun hu=>k491 hu p9 a1 a2
   let p11:=fun hu=>k206 hu p9
   let p12:=fun hu=>k230 p3 hu
   let p13:=fun hu=>k377 a0 hu
   let p14:=fun hu=>k360 a2 hu
   let p15:=fun hu=>k392 hu
   let p16:=nn (fun hu=>k84 p14 p15 hu)
   let p17:=fun hu=>k385 p16 hu
   let p18:=nn (fun hu=>k493 hu p10 p11 p12 p13 p17)
   let p19:=fun hu=>k347 hu p18
   let p20:=fun hu=>k70 hu p18
   let p21:=fun hu=>k400 hu p20 p9
   let p22:=fun hu=>k472 hu a1 p20 p21
   k67 p0 p19 p22
  have k495:c 17 = 0 → c 52 ≠ 2 → c 42 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=nn (fun hu=>k90 p0 hu a1)
   let p2:=fun hu=>k305 hu p1
   let p3:=fun hu=>k233 a0 hu
   let p4:=nn (fun hu=>k78 p3 a2 hu)
   let p5:=fun hu=>k303 hu p4
   let p6:=nn (fun hu=>k48 hu p2 p5)
   let p7:=nn (fun hu=>k490 p1 hu a3)
   k298 p6 p7
  have k496:c 28 = 1 → c 41 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k442 hu a1 a0)
   let p1:=fun hu=>k370 p0 hu
   let p2:=fun hu=>k367 p0 hu
   let p3:=fun hu=>k308 a0 hu
   let p4:=fun hu=>k444 hu p1 p2 p3
   let p5:=fun hu=>k139 hu a0
   let p6:=nn (fun hu=>k7 p4 p5 hu)
   let p7:=fun hu=>k137 p6 hu
   let p8:=fun hu=>k446 hu p7 p1 p3
   let p9:=fun hu=>k373 p0 hu
   let p10:=fun hu=>k143 p6 hu
   let p11:=nn (fun hu=>k86 p9 hu p10)
   let p12:=fun hu=>k225 hu p11
   let p13:=fun hu=>k134 p6 hu
   let p14:=fun hu=>k118 hu p6
   let p15:=fun hu=>k447 hu p12 p13 p14 p2
   let p16:=nn (fun hu=>k71 p8 p15 hu)
   let p17:=fun hu=>k449 hu p12 p2 p14
   let p18:=fun hu=>k131 p6 hu
   k445 p16 p17 p18 p3
  have k497:c 11 = 1 → c 21 ≠ 2 → c 34 ≠ 0 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k193 a0 hu
   let p2:=fun hu=>k496 hu p1
   let p3:=nn (fun hu=>k52 a3 p2 hu)
   let p4:=fun hu=>k311 p3 hu
   let p5:=nn (fun hu=>k89 hu p0 p4)
   let p6:=fun hu=>k174 hu p5
   let p7:=fun hu=>k169 hu a0
   let p8:=nn (fun hu=>k14 p6 p7 hu)
   let p9:=fun hu=>k482 hu p6 a1
   let p10:=nn (fun hu=>k64 a2 p9 hu)
   k173 p8 p10
  have k498:c 7 ≠ 1 → c 34 ≠ 1 → c 21 ≠ 2 → c 45 ≠ 0 → c 42 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k273 hu a5
   let p1:=fun hu=>k73 a5 hu
   let p2:=fun hu=>k481 hu p0 p1
   let p3:=nn (fun hu=>k486 a4 a3 p2 p0 a1 a0 hu a2)
   let p4:=fun hu=>k464 hu a0 a5
   k490 p3 p4 p2
  have k499:c 34 ≠ 1 → c 11 ≠ 1 → c 21 ≠ 2 → c 45 ≠ 0 → c 34 ≠ 0 → c 42 ≠ 1 → c 1 ≠ 0 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k498 hu a0 a2 a3 a5 a7)
   let p1:=fun hu=>k160 p0 hu
   let p2:=nn (fun hu=>k64 a4 a0 hu)
   let p3:=fun hu=>k247 hu p2
   let p4:=nn (fun hu=>k30 hu p1 p3)
   let p5:=fun hu=>k189 hu p4
   let p6:=fun hu=>k105 hu p0
   let p7:=nn (fun hu=>k3 a6 p6 hu)
   let p8:=fun hu=>k109 p7 hu
   k17 p5 a1 p8
  have k500:c 28 = 0 → c 33 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k207 hu a0
   let p2:=fun hu=>k312 a0 hu
   let p3:=fun hu=>k396 hu
   let p4:=nn (fun hu=>k95 p2 p3 hu)
   let p5:=fun hu=>k188 hu p4
   let p6:=nn (fun hu=>k455 a1 p1 p5 hu)
   let p7:=fun hu=>k99 hu p6
   let p8:=nn (fun hu=>k2 p0 p7 hu)
   let p9:=fun hu=>k212 hu a1
   let p10:=nn (fun hu=>k23 p1 hu p9)
   let p11:=fun hu=>k181 hu p10
   let p12:=nn (fun hu=>k16 hu p11 p5)
   let p13:=fun hu=>k186 p12 hu
   let p14:=fun hu=>k393 hu
   let p15:=nn (fun hu=>k85 p13 p14 hu)
   k101 p8 p15
  have k501:c 11 = 2 → c 27 ≠ 0 → c 1 ≠ 0 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 hu a3
   let p1:=fun hu=>k73 a3 hu
   let p2:=fun hu=>k481 hu p0 p1
   let p3:=fun hu=>k109 hu a0
   let p4:=nn (fun hu=>k3 a2 hu p3)
   let p5:=fun hu=>k105 p4 hu
   let p6:=fun hu=>k191 a0 hu
   let p7:=fun hu=>k465 hu p5 a1 p6
   let p8:=nn (fun hu=>k480 p2 p7 p0 a1 p5 hu)
   let p9:=fun hu=>k464 hu p5 a3
   k490 p8 p9 p2
  have k502:c 21 = 2 → c 45 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k397 hu
   let p1:=fun hu=>k269 a0 hu
   let p2:=nn (fun hu=>k97 hu p0 p1)
   let p3:=fun hu=>k365 hu p2
   let p4:=fun hu=>k265 a0 hu
   let p5:=nn (fun hu=>k81 a1 hu p4)
   let p6:=fun hu=>k363 hu p5
   k74 p3 p6 a2
  have k503:c 11 ≠ 1 → c 21 ≠ 2 → c 11 ≠ 2 → c 45 ≠ 0 → c 34 ≠ 0 → c 42 ≠ 1 → c 1 ≠ 0 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k17 hu a0 a2)
   let p1:=fun hu=>k168 hu p0
   let p2:=fun hu=>k482 hu p1 a1
   k499 p2 a0 a1 a3 a4 a5 a6 a7
  have k504:c 42 = 0 → c 42 ≠ 1 → c 28 ≠ 0 → c 1 ≠ 0 → c 40 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k376 a0 hu
   let p1:=fun hu=>k502 hu p0 a4
   let p2:=fun hu=>k301 hu a0
   let p3:=fun hu=>k501 hu p2 a3 a5
   let p4:=fun hu=>k340 hu a0
   let p5:=nn (fun hu=>k503 hu p1 p3 p0 p4 a1 a3 a5)
   k497 p5 p1 p4 a2
  have k505:c 11 ≠ 1 → c 45 ≠ 0 → c 21 ≠ 2 → c 39 = 0 → c 34 ≠ 0 → c 42 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k503 a0 a2 hu a1 a4 a5 a6 a3)
   let p1:=fun hu=>k191 p0 hu
   let p2:=fun hu=>k462 hu a4 a5 p1
   k501 p0 p2 a6 a3
  have k506:c 45 ≠ 0 → c 21 ≠ 2 → c 42 ≠ 1 → c 28 ≠ 0 → c 1 ≠ 0 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k485 hu a2 a0 a1
   let p1:=fun hu=>k497 hu a1 p0 a3
   k505 p1 a0 a1 a5 p0 a2 a4
  have k507:c 17 = 0 → c 42 ≠ 1 → c 57 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k239 a0 hu
   let p2:=nn (fun hu=>k96 p1 hu a2)
   let p3:=fun hu=>k282 hu p2
   let p4:=nn (fun hu=>k495 a0 hu a1 a3)
   let p5:=fun hu=>k281 hu p4
   k42 p0 p3 p5
  have k508:c 42 ≠ 1 → c 28 ≠ 0 → c 1 ≠ 0 → c 57 ≠ 2 → c 24 = 2 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k273 hu a5
   let p1:=fun hu=>k73 a5 hu
   let p2:=fun hu=>k481 hu p0 p1
   let p3:=fun hu=>k507 hu a0 a3 p2
   let p4:=fun hu=>k289 a4 hu
   let p5:=fun hu=>k504 hu a0 a1 a2 p4 a5
   let p6:=nn (fun hu=>k78 p5 a0 hu)
   let p7:=fun hu=>k235 hu p6
   let p8:=nn (fun hu=>k28 p3 hu p7)
   let p9:=fun hu=>k231 p8 hu
   let p10:=fun hu=>k256 hu a4
   let p11:=nn (fun hu=>k35 hu p9 p10)
   let p12:=fun hu=>k257 p11 hu
   let p13:=fun hu=>k502 hu p12 p4
   k506 p12 p13 a0 a1 a2 a5
  have k509:c 52 ≠ 1 → c 21 ≠ 2 → c 52 ≠ 2 → c 27 ≠ 1 → c 28 ≠ 0 → c 1 ≠ 0 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k273 hu a6
   let p1:=fun hu=>k73 a6 hu
   let p2:=fun hu=>k481 hu p0 p1
   let p3:=nn (fun hu=>k489 a0 a2 a3 hu p0 p2)
   let p4:=fun hu=>k160 p3 hu
   let p5:=nn (fun hu=>k90 hu a0 a2)
   let p6:=fun hu=>k304 hu p5
   let p7:=nn (fun hu=>k48 p6 a3 hu)
   let p8:=fun hu=>k244 hu p7
   let p9:=nn (fun hu=>k30 hu p4 p8)
   let p10:=fun hu=>k189 hu p9
   let p11:=fun hu=>k245 p9 hu
   let p12:=fun hu=>k497 hu a1 p11 a4
   let p13:=fun hu=>k501 hu p6 a5 a6
   k17 p10 p12 p13
  have k510:c 21 ≠ 2 → c 52 ≠ 2 → c 27 ≠ 1 → c 28 ≠ 0 → c 1 ≠ 0 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k509 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k273 hu a5
   let p2:=fun hu=>k73 a5 hu
   let p3:=fun hu=>k481 hu p1 p2
   let p4:=nn (fun hu=>k490 p0 hu p3)
   let p5:=nn (fun hu=>k464 p4 hu a5)
   let p6:=fun hu=>k160 p5 hu
   let p7:=fun hu=>k298 hu p4
   let p8:=nn (fun hu=>k48 p7 a2 hu)
   let p9:=fun hu=>k244 hu p8
   let p10:=nn (fun hu=>k30 hu p6 p9)
   let p11:=fun hu=>k189 hu p10
   let p12:=fun hu=>k245 p10 hu
   let p13:=fun hu=>k497 hu a0 p12 a3
   let p14:=fun hu=>k501 hu p7 a4 a5
   k17 p11 p13 p14
  have k511:c 27 = 0 → c 52 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k304 a0 hu
   let p1:=fun hu=>k298 a0 hu
   let p2:=fun hu=>k490 hu p1 a2
   k90 p0 p2 a1
  have k512:c 31 ≠ 1 → c 24 = 2 → c 37 = 1 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 hu a3
   let p1:=fun hu=>k73 a3 hu
   let p2:=fun hu=>k481 hu p0 p1
   let p3:=fun hu=>k349 hu a3
   let p4:=fun hu=>k347 hu a2
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k70 hu a2
   let p7:=nn (fun hu=>k472 p5 a0 p6 hu)
   let p8:=fun hu=>k500 hu p7
   let p9:=fun hu=>k332 hu p5
   let p10:=nn (fun hu=>k58 hu a0 p9)
   let p11:=fun hu=>k113 hu p10
   let p12:=fun hu=>k400 p7 p6 hu
   let p13:=nn (fun hu=>k508 hu p8 p11 p12 a1 a3)
   let p14:=fun hu=>k494 p13 a0 a3 hu
   let p15:=fun hu=>k511 hu p14 p2
   let p16:=fun hu=>k302 hu p13
   let p17:=nn (fun hu=>k48 p15 p16 hu)
   let p18:=fun hu=>k300 p17 hu
   let p19:=fun hu=>k341 hu p13
   let p20:=nn (fun hu=>k510 hu p14 p16 p8 p11 a3)
   let p21:=fun hu=>k262 p20 hu
   let p22:=nn (fun hu=>k64 hu p19 p21)
   let p23:=fun hu=>k245 hu p22
   let p24:=fun hu=>k244 hu p17
   let p25:=nn (fun hu=>k30 p23 hu p24)
   let p26:=fun hu=>k160 hu p25
   let p27:=nn (fun hu=>k480 p2 p18 p0 p15 p26 hu)
   let p28:=fun hu=>k464 hu p26 a3
   k490 p27 p28 p2
  have k513:c 38 = 2 → c 16 ≠ 0 → c 2 ≠ 2 → c 5 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k152 hu a0
   let p1:=nn (fun hu=>k9 a3 hu p0)
   let p2:=fun hu=>k120 hu p1
   let p3:=nn (fun hu=>k6 hu p2 a2)
   let p4:=fun hu=>k229 hu a0
   let p5:=nn (fun hu=>k27 a1 hu p4)
   let p6:=fun hu=>k133 hu p5
   let p7:=nn (fun hu=>k7 hu p6 a4)
   k116 p3 p7
  have k514:c 4 = 0 → c 2 ≠ 2 → c 5 ≠ 0 → c 41 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a1)
   let p2:=fun hu=>k120 p1 hu
   let p3:=nn (fun hu=>k9 a2 p2 hu)
   let p4:=fun hu=>k129 a0 hu
   let p5:=fun hu=>k370 a3 hu
   let p6:=fun hu=>k367 a3 hu
   let p7:=nn (fun hu=>k444 a0 p5 p6 hu)
   let p8:=fun hu=>k179 hu p7
   let p9:=nn (fun hu=>k15 p4 p8 hu)
   k146 p3 p9
  have k515:c 50 = 1 → c 38 ≠ 2 → c 19 ≠ 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k356 hu a0
   let p1:=nn (fun hu=>k71 hu p0 a1)
   let p2:=fun hu=>k248 hu p1
   let p3:=fun hu=>k382 hu a0
   let p4:=nn (fun hu=>k83 a3 p3 hu)
   let p5:=fun hu=>k253 hu p4
   k34 p2 a2 p5
  have k516:c 38 ≠ 2 → c 4 = 1 → c 5 ≠ 0 → c 46 ≠ 0 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k136 a1 hu
   let p1:=fun hu=>k515 hu a0 p0 a3
   let p2:=nn (fun hu=>k87 hu p1 a4)
   let p3:=fun hu=>k355 hu p2
   let p4:=nn (fun hu=>k71 p3 hu a0)
   let p5:=fun hu=>k151 hu p4
   let p6:=fun hu=>k178 hu p2
   let p7:=fun hu=>k130 a1 hu
   let p8:=nn (fun hu=>k15 p6 p7 hu)
   let p9:=fun hu=>k146 hu p8
   k9 a2 p5 p9
  have k517:c 2 ≠ 2 → c 15 ≠ 1 → c 5 ≠ 0 → c 41 = 0 → c 28 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k373 a3 hu
   let p1:=fun hu=>k514 hu a0 a2 a3
   let p2:=fun hu=>k140 hu a4
   let p3:=nn (fun hu=>k7 p1 hu p2)
   let p4:=fun hu=>k142 p3 hu
   let p5:=nn (fun hu=>k86 p0 p4 hu)
   let p6:=fun hu=>k226 hu p5
   let p7:=nn (fun hu=>k26 hu a1 p6)
   let p8:=fun hu=>k370 a3 hu
   let p9:=fun hu=>k309 a4 hu
   let p10:=nn (fun hu=>k516 hu p3 a2 p8 p9)
   let p11:=nn (fun hu=>k513 p10 hu a0 a2 p2)
   k218 p7 p11
  have k518:c 4 = 1 → c 16 ≠ 2 → c 15 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=nn (fun hu=>k27 hu p0 a1)
   let p2:=fun hu=>k218 hu p1
   let p3:=fun hu=>k142 a0 hu
   let p4:=nn (fun hu=>k86 a3 p3 hu)
   let p5:=fun hu=>k226 hu p4
   k26 p2 a2 p5
  have k519:c 4 = 0 → c 6 ≠ 1 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k370 a2 hu
   let p1:=fun hu=>k367 a2 hu
   let p2:=nn (fun hu=>k444 a0 p0 p1 hu)
   let p3:=fun hu=>k382 hu p2
   let p4:=fun hu=>k126 a0 hu
   let p5:=nn (fun hu=>k10 p4 a1 hu)
   let p6:=fun hu=>k158 p5 hu
   k83 p0 p3 p6
  have k520:c 15 ≠ 1 → c 5 ≠ 0 → c 41 = 0 → c 28 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k367 a2 hu
   let p1:=nn (fun hu=>k517 hu a0 a1 a2 a3)
   let p2:=fun hu=>k124 p1 hu
   let p3:=nn (fun hu=>k80 p0 hu p2)
   let p4:=fun hu=>k154 hu p3
   let p5:=fun hu=>k519 hu p4 a2
   let p6:=fun hu=>k140 hu a3
   let p7:=nn (fun hu=>k7 p5 hu p6)
   let p8:=fun hu=>k373 a2 hu
   let p9:=nn (fun hu=>k518 p7 hu a0 p8)
   let p10:=fun hu=>k370 a2 hu
   let p11:=fun hu=>k309 a3 hu
   let p12:=nn (fun hu=>k516 hu p7 a1 p10 p11)
   k229 p9 p12
  have k521:c 5 ≠ 0 → c 41 = 0 → c 28 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k520 hu a0 a1 a2)
   let p1:=fun hu=>k148 hu p0
   let p2:=nn (fun hu=>k9 a0 p1 hu)
   let p3:=fun hu=>k121 hu p2
   let p4:=fun hu=>k514 hu p3 a0 a1
   let p5:=fun hu=>k152 p2 hu
   let p6:=fun hu=>k370 a1 hu
   let p7:=fun hu=>k309 a2 hu
   let p8:=fun hu=>k516 p5 hu a0 p6 p7
   let p9:=fun hu=>k140 hu a2
   k7 p4 p8 p9
  have k522:c 4 = 0 → c 5 = 0 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k367 a2 hu
   let p1:=nn (fun hu=>k519 a0 hu a2)
   let p2:=fun hu=>k154 p1 hu
   let p3:=nn (fun hu=>k80 p0 p2 hu)
   let p4:=fun hu=>k124 hu p3
   let p5:=nn (fun hu=>k449 a1 hu p0 p4)
   let p6:=fun hu=>k132 a0 hu
   let p7:=fun hu=>k150 a1 hu
   let p8:=fun hu=>k370 a2 hu
   let p9:=nn (fun hu=>k444 a0 p8 p0 hu)
   let p10:=fun hu=>k356 hu p9
   let p11:=nn (fun hu=>k71 p7 p10 hu)
   let p12:=fun hu=>k229 hu p11
   let p13:=nn (fun hu=>k27 p6 hu p12)
   k219 p5 p13
  have k523:c 41 = 0 → c 28 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k521 hu a0 a1)
   let p1:=fun hu=>k147 p0 hu
   let p2:=fun hu=>k373 a0 hu
   let p3:=fun hu=>k522 hu p0 a0
   let p4:=fun hu=>k140 hu a1
   let p5:=nn (fun hu=>k7 p3 hu p4)
   let p6:=fun hu=>k142 p5 hu
   let p7:=nn (fun hu=>k86 p2 p6 hu)
   let p8:=fun hu=>k226 hu p7
   let p9:=nn (fun hu=>k26 p1 hu p8)
   let p10:=fun hu=>k367 a0 hu
   let p11:=fun hu=>k119 hu p0
   let p12:=fun hu=>k117 hu p5
   let p13:=nn (fun hu=>k6 p11 p12 hu)
   let p14:=fun hu=>k124 p13 hu
   let p15:=nn (fun hu=>k80 p10 hu p14)
   k222 p9 p15
  have k524:c 4 = 1 → c 46 ≠ 1 → c 44 ≠ 1 → c 41 ≠ 0 → c 50 ≠ 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k117 hu a0
   let p1:=fun hu=>k127 a0 hu
   let p2:=fun hu=>k8 hu a0
   let p3:=fun hu=>k434 hu a3 p2
   let p4:=nn (fun hu=>k87 hu p3 a4)
   let p5:=fun hu=>k381 hu p4
   let p6:=nn (fun hu=>k83 p5 a1 hu)
   let p7:=fun hu=>k158 hu p6
   let p8:=nn (fun hu=>k10 hu p1 p7)
   let p9:=fun hu=>k153 p8 hu
   let p10:=nn (fun hu=>k80 p9 a2 hu)
   let p11:=fun hu=>k124 hu p10
   let p12:=nn (fun hu=>k6 hu p0 p11)
   let p13:=fun hu=>k119 p12 hu
   let p14:=fun hu=>k178 hu p4
   let p15:=fun hu=>k130 a0 hu
   let p16:=nn (fun hu=>k15 p14 p15 hu)
   let p17:=fun hu=>k146 hu p16
   let p18:=nn (fun hu=>k9 p13 hu p17)
   let p19:=fun hu=>k148 p18 hu
   let p20:=fun hu=>k223 hu p10
   let p21:=nn (fun hu=>k26 hu p19 p20)
   let p22:=nn (fun hu=>k516 hu a0 p13 p5 a4)
   let p23:=nn (fun hu=>k513 p22 hu p11 p13 a5)
   k218 p21 p23
  have k525:c 15 = 0 → c 4 = 0 → c 44 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k221 a0 hu
   let p1:=fun hu=>k129 a1 hu
   let p2:=fun hu=>k147 hu a0
   let p3:=fun hu=>k116 hu a1
   let p4:=nn (fun hu=>k80 p0 a2 hu)
   let p5:=fun hu=>k124 hu p4
   let p6:=nn (fun hu=>k6 p3 hu p5)
   let p7:=fun hu=>k120 p6 hu
   let p8:=nn (fun hu=>k9 p2 p7 hu)
   let p9:=fun hu=>k146 p8 hu
   let p10:=nn (fun hu=>k15 p1 hu p9)
   let p11:=fun hu=>k179 p10 hu
   let p12:=nn (fun hu=>k444 a1 hu p0 p11)
   let p13:=nn (fun hu=>k87 hu p11 a3)
   k381 p12 p13
  have k526:c 50 = 0 → c 38 ≠ 2 → c 19 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k355 hu a0
   let p1:=nn (fun hu=>k71 p0 hu a1)
   let p2:=fun hu=>k249 hu p1
   let p3:=fun hu=>k381 hu a0
   let p4:=nn (fun hu=>k83 p3 a3 hu)
   let p5:=fun hu=>k253 hu p4
   k34 a2 p2 p5
  have k527:c 33 = 2 → c 21 ≠ 2 → c 34 ≠ 0 → c 11 ≠ 0 → c 52 ≠ 2 → c 27 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k500 hu a0
   let p1:=nn (fun hu=>k510 a1 a4 a5 p0 hu a6)
   let p2:=fun hu=>k110 p1 hu
   let p3:=fun hu=>k212 hu a0
   let p4:=nn (fun hu=>k23 p2 hu p3)
   let p5:=fun hu=>k208 p4 hu
   let p6:=nn (fun hu=>k52 p0 p5 hu)
   let p7:=fun hu=>k523 hu p6
   let p8:=fun hu=>k497 hu a1 a2 p0
   let p9:=nn (fun hu=>k17 a3 p8 hu)
   let p10:=fun hu=>k194 p9 hu
   let p11:=nn (fun hu=>k76 p7 hu p10)
   let p12:=fun hu=>k371 p11 hu
   let p13:=fun hu=>k368 p11 hu
   let p14:=fun hu=>k309 p6 hu
   let p15:=fun hu=>k140 hu p6
   let p16:=fun hu=>k524 hu p12 p13 p7 p14 p15
   let p17:=nn (fun hu=>k7 hu p16 p15)
   let p18:=fun hu=>k132 p17 hu
   let p19:=fun hu=>k525 hu p17 p13 p14
   let p20:=fun hu=>k141 p17 hu
   let p21:=fun hu=>k374 p11 hu
   let p22:=nn (fun hu=>k86 p20 p21 hu)
   let p23:=fun hu=>k226 hu p22
   let p24:=nn (fun hu=>k26 p19 hu p23)
   let p25:=fun hu=>k219 p24 hu
   let p26:=nn (fun hu=>k27 p18 p25 hu)
   let p27:=fun hu=>k229 p26 hu
   let p28:=fun hu=>k135 p17 hu
   let p29:=fun hu=>k526 hu p27 p28 p12
   let p30:=nn (fun hu=>k87 p29 hu p14)
   let p31:=fun hu=>k356 hu p30
   let p32:=nn (fun hu=>k71 hu p31 p27)
   let p33:=fun hu=>k150 hu p32
   let p34:=fun hu=>k148 hu p24
   let p35:=fun hu=>k129 p17 hu
   let p36:=fun hu=>k179 hu p30
   let p37:=nn (fun hu=>k15 p35 p36 hu)
   let p38:=fun hu=>k146 hu p37
   k9 p33 p34 p38
  have k528:c 50 = 1 → c 41 = 1 → c 4 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k368 a1 hu
   let p1:=fun hu=>k88 a0 hu
   let p2:=fun hu=>k525 hu a2 p0 p1
   let p3:=fun hu=>k141 a2 hu
   let p4:=fun hu=>k374 a1 hu
   let p5:=nn (fun hu=>k86 p3 p4 hu)
   let p6:=fun hu=>k226 hu p5
   let p7:=nn (fun hu=>k26 p2 hu p6)
   let p8:=fun hu=>k148 hu p7
   let p9:=fun hu=>k129 a2 hu
   let p10:=fun hu=>k179 hu a0
   let p11:=nn (fun hu=>k15 p9 p10 hu)
   let p12:=fun hu=>k146 hu p11
   let p13:=nn (fun hu=>k9 hu p8 p12)
   let p14:=fun hu=>k150 p13 hu
   let p15:=fun hu=>k356 hu a0
   let p16:=fun hu=>k132 a2 hu
   let p17:=fun hu=>k219 p7 hu
   let p18:=nn (fun hu=>k27 p16 p17 hu)
   let p19:=fun hu=>k229 p18 hu
   k71 p14 p15 p19
  have k529:c 50 ≠ 2 → c 41 = 1 → c 4 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k132 a2 hu
   let p1:=fun hu=>k368 a1 hu
   let p2:=fun hu=>k525 hu a2 p1 a0
   let p3:=fun hu=>k141 a2 hu
   let p4:=fun hu=>k374 a1 hu
   let p5:=nn (fun hu=>k86 p3 p4 hu)
   let p6:=fun hu=>k226 hu p5
   let p7:=nn (fun hu=>k26 p2 hu p6)
   let p8:=fun hu=>k219 p7 hu
   let p9:=fun hu=>k528 hu a1 a2
   let p10:=nn (fun hu=>k87 hu p9 a0)
   let p11:=fun hu=>k135 a2 hu
   let p12:=fun hu=>k371 a1 hu
   let p13:=nn (fun hu=>k526 p10 hu p11 p12)
   let p14:=fun hu=>k229 hu p13
   k27 p0 p8 p14
  have k530:c 25 = 1 → c 10 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k184 hu a0
   let p1:=nn (fun hu=>k16 hu p0 a1)
   let p2:=fun hu=>k186 p1 hu
   let p3:=fun hu=>k393 hu
   let p4:=fun hu=>k386 hu
   let p5:=fun hu=>k99 hu a0
   let p6:=nn (fun hu=>k2 p4 p5 hu)
   let p7:=fun hu=>k101 p6 hu
   k85 p2 p3 p7
  have k531:c 25 = 2 → c 57 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k20 hu a2 p0)
   let p2:=fun hu=>k204 p1 hu
   let p3:=fun hu=>k386 hu
   let p4:=fun hu=>k100 hu a0
   let p5:=nn (fun hu=>k2 p3 hu p4)
   let p6:=fun hu=>k102 p5 hu
   k96 p2 p6 a1
  have k532:c 4 = 0 → c 28 ≠ 1 → c 21 ≠ 2 → c 34 ≠ 0 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k138 a0 hu
   let p1:=nn (fun hu=>k52 p0 a1 hu)
   let p2:=fun hu=>k523 hu p1
   let p3:=fun hu=>k309 p1 hu
   let p4:=fun hu=>k529 p3 hu a0
   let p5:=fun hu=>k497 hu a2 a3 p0
   let p6:=nn (fun hu=>k17 a4 p5 hu)
   let p7:=fun hu=>k194 p6 hu
   k76 p2 p4 p7
  have k533:c 52 = 1 → c 52 ≠ 2 → c 42 = 1 → c 37 = 1 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k338 hu a3
   let p1:=fun hu=>k273 hu a4
   let p2:=fun hu=>k73 a4 hu
   let p3:=fun hu=>k481 hu p1 p2
   let p4:=nn (fun hu=>k490 a0 hu p3)
   let p5:=nn (fun hu=>k464 p4 hu a4)
   let p6:=fun hu=>k160 p5 hu
   let p7:=fun hu=>k511 hu a1 p3
   let p8:=fun hu=>k302 hu a2
   let p9:=nn (fun hu=>k48 p7 p8 hu)
   let p10:=fun hu=>k244 hu p9
   let p11:=nn (fun hu=>k30 hu p6 p10)
   let p12:=fun hu=>k245 p11 hu
   let p13:=fun hu=>k341 hu a2
   let p14:=nn (fun hu=>k64 p12 p13 hu)
   let p15:=fun hu=>k262 hu p14
   let p16:=fun hu=>k189 hu p11
   let p17:=fun hu=>k527 hu p15 p12 p16 a1 p8 a4
   let p18:=nn (fun hu=>k61 hu p0 p17)
   let p19:=fun hu=>k210 hu p18
   let p20:=fun hu=>k293 hu p18
   let p21:=fun hu=>k387 hu
   let p22:=fun hu=>k280 hu a0
   let p23:=nn (fun hu=>k42 p21 p22 hu)
   let p24:=fun hu=>k283 p23 hu
   let p25:=fun hu=>k202 hu a3
   let p26:=fun hu=>k531 hu p24 p25
   let p27:=nn (fun hu=>k45 p20 hu p26)
   let p28:=nn (fun hu=>k530 p27 hu)
   let p29:=fun hu=>k182 p28 hu
   let p30:=nn (fun hu=>k23 p19 hu p29)
   let p31:=fun hu=>k208 p30 hu
   let p32:=fun hu=>k532 hu p31 p15 p12 p16
   let p33:=fun hu=>k396 hu
   let p34:=fun hu=>k188 p28 hu
   let p35:=nn (fun hu=>k95 hu p33 p34)
   let p36:=fun hu=>k312 hu p35
   let p37:=nn (fun hu=>k52 p36 p31 hu)
   let p38:=fun hu=>k140 hu p37
   let p39:=nn (fun hu=>k7 p32 hu p38)
   let p40:=fun hu=>k523 hu p37
   let p41:=fun hu=>k497 hu p15 p12 p36
   let p42:=nn (fun hu=>k17 p16 p41 hu)
   let p43:=fun hu=>k194 p42 hu
   let p44:=nn (fun hu=>k76 p40 hu p43)
   let p45:=fun hu=>k371 p44 hu
   let p46:=fun hu=>k368 p44 hu
   let p47:=fun hu=>k309 p37 hu
   k524 p39 p45 p46 p40 p47 p38
  have k534:c 52 ≠ 2 → c 42 = 1 → c 37 = 1 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k338 hu a2
   let p1:=fun hu=>k273 hu a3
   let p2:=fun hu=>k73 a3 hu
   let p3:=fun hu=>k481 hu p1 p2
   let p4:=fun hu=>k511 hu a0 p3
   let p5:=fun hu=>k302 hu a1
   let p6:=nn (fun hu=>k48 p4 p5 hu)
   let p7:=fun hu=>k300 p6 hu
   let p8:=fun hu=>k533 hu a0 a1 a2 a3
   let p9:=nn (fun hu=>k480 p3 p7 p1 p4 hu p8)
   let p10:=fun hu=>k160 p9 hu
   let p11:=fun hu=>k244 hu p6
   let p12:=nn (fun hu=>k30 hu p10 p11)
   let p13:=fun hu=>k245 p12 hu
   let p14:=fun hu=>k341 hu a1
   let p15:=nn (fun hu=>k64 p13 p14 hu)
   let p16:=fun hu=>k262 hu p15
   let p17:=fun hu=>k189 hu p12
   let p18:=fun hu=>k527 hu p16 p13 p17 a0 p5 a3
   let p19:=nn (fun hu=>k61 hu p0 p18)
   let p20:=fun hu=>k210 hu p19
   let p21:=fun hu=>k293 hu p19
   let p22:=nn (fun hu=>k90 hu p8 a0)
   let p23:=fun hu=>k236 hu p22
   let p24:=fun hu=>k234 hu a1
   let p25:=nn (fun hu=>k28 p23 p24 hu)
   let p26:=fun hu=>k241 p25 hu
   let p27:=fun hu=>k202 hu a2
   let p28:=fun hu=>k531 hu p26 p27
   let p29:=nn (fun hu=>k45 p21 hu p28)
   let p30:=nn (fun hu=>k530 p29 hu)
   let p31:=fun hu=>k182 p30 hu
   let p32:=nn (fun hu=>k23 p20 hu p31)
   let p33:=fun hu=>k208 p32 hu
   let p34:=fun hu=>k532 hu p33 p16 p13 p17
   let p35:=fun hu=>k396 hu
   let p36:=fun hu=>k188 p30 hu
   let p37:=nn (fun hu=>k95 hu p35 p36)
   let p38:=fun hu=>k312 hu p37
   let p39:=nn (fun hu=>k52 p38 p33 hu)
   let p40:=fun hu=>k140 hu p39
   let p41:=nn (fun hu=>k7 p34 hu p40)
   let p42:=fun hu=>k523 hu p39
   let p43:=fun hu=>k497 hu p16 p13 p38
   let p44:=nn (fun hu=>k17 p17 p43 hu)
   let p45:=fun hu=>k194 p44 hu
   let p46:=nn (fun hu=>k76 p42 hu p45)
   let p47:=fun hu=>k371 p46 hu
   let p48:=fun hu=>k368 p46 hu
   let p49:=fun hu=>k309 p39 hu
   k524 p41 p47 p48 p42 p49 p40
  have k535:c 4 ≠ 2 → c 41 = 1 → c 4 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k7 a2 hu a0)
   let p1:=fun hu=>k371 a1 hu
   let p2:=fun hu=>k368 a1 hu
   let p3:=fun hu=>k77 hu a1
   let p4:=fun hu=>k410 hu a2 p3
   k524 p0 p1 p2 p3 p4 a0
  have k536:c 41 = 1 → c 4 ≠ 0 → c 33 ≠ 2 → c 30 ≠ 0 → c 18 ≠ 0 → c 31 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k77 hu a0
   let p1:=fun hu=>k434 hu p0 a1
   let p2:=fun hu=>k410 hu a1 p0
   let p3:=nn (fun hu=>k87 hu p1 p2)
   let p4:=fun hu=>k307 hu p3
   let p5:=nn (fun hu=>k535 hu a0 a1)
   let p6:=fun hu=>k140 p5 hu
   let p7:=nn (fun hu=>k52 p4 hu p6)
   let p8:=fun hu=>k208 hu p7
   let p9:=fun hu=>k59 hu a5
   let p10:=fun hu=>k430 hu p8 p9 a2
   let p11:=nn (fun hu=>k421 a5 a3 hu p10 a6)
   let p12:=fun hu=>k160 p11 hu
   let p13:=fun hu=>k114 hu a5
   let p14:=nn (fun hu=>k3 hu p13 p10)
   let p15:=fun hu=>k107 p14 hu
   let p16:=fun hu=>k193 hu a0
   let p17:=nn (fun hu=>k17 p15 p16 hu)
   let p18:=fun hu=>k191 p17 hu
   k30 a4 p12 p18
  have k537:c 28 = 0 → c 50 ≠ 2 → c 4 ≠ 0 → c 30 ≠ 0 → c 18 ≠ 0 → c 34 ≠ 1 → c 31 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k307 a0 hu
   let p1:=nn (fun hu=>k87 p0 hu a1)
   let p2:=nn (fun hu=>k434 p1 hu a2)
   let p3:=fun hu=>k192 hu p2
   let p4:=fun hu=>k310 a0 hu
   let p5:=fun hu=>k394 hu
   let p6:=nn (fun hu=>k89 p4 p5 hu)
   let p7:=fun hu=>k175 hu p6
   let p8:=fun hu=>k424 hu a5 p3 p7
   let p9:=nn (fun hu=>k30 a4 hu p8)
   let p10:=fun hu=>k160 hu p9
   let p11:=nn (fun hu=>k421 a6 a3 p10 hu a7)
   let p12:=fun hu=>k190 hu p9
   let p13:=nn (fun hu=>k17 p3 p12 hu)
   k109 p11 p13
  have k538:c 28 = 2 → c 10 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k313 a0 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k187 hu p2
   let p4:=fun hu=>k209 hu a0
   let p5:=nn (fun hu=>k23 a2 hu p4)
   let p6:=fun hu=>k181 hu p5
   k16 p3 p6 a1
  have k539:c 4 ≠ 0 → c 28 ≠ 2 → c 33 ≠ 2 → c 30 ≠ 0 → c 18 ≠ 0 → c 34 ≠ 1 → c 31 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k536 hu a0 a2 a3 a4 a6 a7
   let p1:=fun hu=>k496 hu p0
   let p2:=nn (fun hu=>k52 hu p1 a1)
   let p3:=nn (fun hu=>k537 p2 hu a0 a3 a4 a5 a6 a7)
   let p4:=nn (fun hu=>k410 p3 a0 hu)
   let p5:=fun hu=>k192 hu p4
   let p6:=fun hu=>k310 p2 hu
   let p7:=fun hu=>k394 hu
   let p8:=nn (fun hu=>k89 p6 p7 hu)
   let p9:=fun hu=>k175 hu p8
   let p10:=fun hu=>k424 hu a5 p5 p9
   let p11:=nn (fun hu=>k30 a4 hu p10)
   let p12:=fun hu=>k160 hu p11
   let p13:=nn (fun hu=>k421 a6 a3 p12 hu a7)
   let p14:=fun hu=>k190 hu p11
   let p15:=nn (fun hu=>k17 p5 p14 hu)
   k109 p13 p15
  have k540:c 42 = 1 → c 31 = 1 → c 37 = 1 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k302 hu a0
   let p1:=nn (fun hu=>k534 hu a0 a2 a3)
   let p2:=fun hu=>k306 hu p1
   let p3:=nn (fun hu=>k48 hu p0 p2)
   let p4:=fun hu=>k242 hu p3
   let p5:=fun hu=>k298 p3 hu
   let p6:=fun hu=>k202 hu a2
   let p7:=fun hu=>k234 hu a0
   let p8:=fun hu=>k238 hu p1
   let p9:=nn (fun hu=>k28 hu p7 p8)
   let p10:=fun hu=>k239 p9 hu
   let p11:=fun hu=>k387 hu
   let p12:=fun hu=>k281 hu p1
   let p13:=nn (fun hu=>k42 p11 hu p12)
   let p14:=fun hu=>k282 p13 hu
   let p15:=nn (fun hu=>k96 p10 p14 hu)
   let p16:=fun hu=>k206 hu p15
   let p17:=nn (fun hu=>k20 hu p6 p16)
   let p18:=fun hu=>k198 p17 hu
   let p19:=fun hu=>k386 hu
   let p20:=fun hu=>k103 hu p15
   let p21:=nn (fun hu=>k2 p19 hu p20)
   let p22:=fun hu=>k99 p21 hu
   let p23:=nn (fun hu=>k45 p18 p22 hu)
   let p24:=fun hu=>k185 hu p23
   let p25:=fun hu=>k328 a1 hu
   let p26:=fun hu=>k70 hu a2
   let p27:=fun hu=>k400 hu p26 p15
   let p28:=nn (fun hu=>k61 hu p25 p27)
   let p29:=fun hu=>k210 hu p28
   let p30:=fun hu=>k538 hu p24 p29
   let p31:=fun hu=>k341 hu a0
   let p32:=fun hu=>k273 hu a3
   let p33:=fun hu=>k73 a3 hu
   let p34:=fun hu=>k481 hu p32 p33
   let p35:=nn (fun hu=>k539 hu p30 p27 p5 p4 p31 a1 p34)
   let p36:=fun hu=>k138 p35 hu
   let p37:=nn (fun hu=>k52 p36 hu p30)
   let p38:=fun hu=>k208 hu p37
   let p39:=fun hu=>k59 hu a1
   let p40:=fun hu=>k430 hu p38 p39 p27
   let p41:=nn (fun hu=>k421 a1 p5 hu p40 p34)
   let p42:=fun hu=>k160 p41 hu
   let p43:=fun hu=>k114 hu a1
   let p44:=nn (fun hu=>k3 hu p43 p40)
   let p45:=fun hu=>k107 p44 hu
   let p46:=nn (fun hu=>k496 p37 hu)
   let p47:=fun hu=>k193 hu p46
   let p48:=nn (fun hu=>k17 p45 p47 hu)
   let p49:=fun hu=>k191 p48 hu
   k30 p4 p42 p49
  have k541:c 13 ≠ 0 → c 10 ≠ 2 → c 28 = 1 → c 28 ≠ 2 → c 7 ≠ 2 → c 1 ≠ 1 → c 24 = 2 → c 37 = 1 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k208 hu a2
   let p2:=nn (fun hu=>k23 a0 p1 hu)
   let p3:=fun hu=>k112 hu p2
   let p4:=nn (fun hu=>k3 hu a5 p3)
   let p5:=fun hu=>k107 p4 hu
   let p6:=nn (fun hu=>k496 a2 hu)
   let p7:=fun hu=>k193 hu p6
   let p8:=nn (fun hu=>k17 p5 p7 hu)
   let p9:=fun hu=>k212 p2 hu
   let p10:=fun hu=>k170 hu p8
   let p11:=fun hu=>k338 hu a7
   let p12:=nn (fun hu=>k61 hu p11 p9)
   let p13:=fun hu=>k293 hu p12
   let p14:=fun hu=>k530 hu a1
   let p15:=nn (fun hu=>k45 p13 p14 hu)
   let p16:=fun hu=>k202 hu a7
   let p17:=nn (fun hu=>k531 p15 hu p16)
   let p18:=nn (fun hu=>k470 a6 p8 p9 p10 a0 p5 a8 a3 p17 hu)
   let p19:=fun hu=>k267 p18 hu
   let p20:=nn (fun hu=>k93 hu p0 p19)
   let p21:=fun hu=>k176 hu p20
   let p22:=fun hu=>k104 p4 hu
   let p23:=nn (fun hu=>k11 p22 hu a4)
   let p24:=fun hu=>k160 p23 hu
   let p25:=fun hu=>k191 p8 hu
   let p26:=nn (fun hu=>k30 hu p24 p25)
   let p27:=fun hu=>k200 hu p15
   let p28:=nn (fun hu=>k20 hu p16 p27)
   let p29:=fun hu=>k195 p28 hu
   let p30:=fun hu=>k289 a6 hu
   let p31:=nn (fun hu=>k502 p18 hu p30)
   let p32:=fun hu=>k82 p31 hu
   let p33:=fun hu=>k428 hu p29 p32 p17
   let p34:=fun hu=>k241 hu p17
   let p35:=nn (fun hu=>k471 p26 hu p33 p32 p29 p34)
   let p36:=fun hu=>k172 hu p35
   k14 p21 p36 p10
  have k542:c 13 = 0 → c 28 ≠ 0 → c 24 = 2 → c 37 = 1 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k512 hu a2 a3 a4)
   let p1:=fun hu=>k540 hu p0 a3 a4
   let p2:=fun hu=>k110 hu a0
   let p3:=fun hu=>k210 a0 hu
   let p4:=fun hu=>k338 hu a3
   let p5:=nn (fun hu=>k61 p3 p4 hu)
   let p6:=fun hu=>k70 hu a3
   let p7:=fun hu=>k400 p5 p6 hu
   k508 p1 a1 p2 p7 a2 a4
  have k543:c 28 ≠ 0 → c 28 ≠ 2 → c 24 = 2 → c 37 = 1 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k542 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k52 a0 hu a1)
   let p2:=fun hu=>k208 hu p1
   let p3:=nn (fun hu=>k23 p0 p2 hu)
   let p4:=fun hu=>k182 hu p3
   let p5:=nn (fun hu=>k512 hu a2 a3 a4)
   let p6:=fun hu=>k114 hu p5
   let p7:=fun hu=>k292 a2 hu
   let p8:=nn (fun hu=>k541 p0 p4 p1 a1 hu p6 a2 a3 p7)
   let p9:=fun hu=>k273 hu a4
   let p10:=fun hu=>k271 hu p5
   let p11:=nn (fun hu=>k39 p9 p10 hu)
   k164 p8 p11
  have k544:c 34 = 1 → c 45 ≠ 1 → c 20 ≠ 0 → c 17 ≠ 2 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k172 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a4)
   let p2:=fun hu=>k176 p1 hu
   let p3:=fun hu=>k395 hu
   let p4:=nn (fun hu=>k450 a0 a1 a2 a3 hu)
   let p5:=fun hu=>k267 p4 hu
   k93 p2 p3 p5
  have k545:c 1 = 0 → c 18 ≠ 0 → c 34 ≠ 1 → c 8 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k104 a0 hu
   let p1:=nn (fun hu=>k11 p0 hu a4)
   let p2:=fun hu=>k107 a0 hu
   let p3:=fun hu=>k424 hu a2 p2 a3
   let p4:=nn (fun hu=>k30 a1 hu p3)
   k160 p1 p4
  have k546:c 28 = 0 → c 42 ≠ 1 → c 7 ≠ 2 → c 1 ≠ 1 → c 20 ≠ 2 → c 37 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k307 a0 hu
   let p1:=fun hu=>k202 hu a5
   let p2:=fun hu=>k338 hu a5
   let p3:=fun hu=>k500 a0 hu
   let p4:=nn (fun hu=>k61 hu p2 p3)
   let p5:=fun hu=>k293 hu p4
   let p6:=fun hu=>k312 a0 hu
   let p7:=fun hu=>k396 hu
   let p8:=nn (fun hu=>k95 p6 p7 hu)
   let p9:=fun hu=>k188 hu p8
   let p10:=fun hu=>k530 hu p9
   let p11:=nn (fun hu=>k45 p5 p10 hu)
   let p12:=fun hu=>k200 hu p11
   let p13:=nn (fun hu=>k20 hu p1 p12)
   let p14:=fun hu=>k195 p13 hu
   let p15:=nn (fun hu=>k35 p14 hu a4)
   let p16:=fun hu=>k258 p15 hu
   let p17:=nn (fun hu=>k531 p11 hu p1)
   let p18:=fun hu=>k241 hu p17
   let p19:=fun hu=>k310 a0 hu
   let p20:=fun hu=>k394 hu
   let p21:=nn (fun hu=>k89 p19 p20 hu)
   let p22:=fun hu=>k175 hu p21
   let p23:=fun hu=>k544 hu p16 p14 p18 p22
   let p24:=fun hu=>k231 hu p15
   let p25:=nn (fun hu=>k28 hu p24 p18)
   let p26:=fun hu=>k233 p25 hu
   let p27:=nn (fun hu=>k78 p26 a1 hu)
   let p28:=fun hu=>k342 hu p27
   let p29:=nn (fun hu=>k64 hu p23 p28)
   let p30:=fun hu=>k171 hu p29
   let p31:=nn (fun hu=>k14 p30 hu p22)
   let p32:=fun hu=>k169 p31 hu
   let p33:=fun hu=>k428 hu p14 p16 p17
   let p34:=fun hu=>k471 hu p23 p33 p16 p14 p18
   let p35:=fun hu=>k545 hu p34 p23 p22 a2
   let p36:=nn (fun hu=>k3 p35 a3 hu)
   let p37:=fun hu=>k109 p36 hu
   let p38:=nn (fun hu=>k17 hu p32 p37)
   let p39:=fun hu=>k192 p38 hu
   let p40:=fun hu=>k138 hu a0
   let p41:=fun hu=>k434 hu p39 p40
   let p42:=fun hu=>k410 hu p40 p39
   k87 p0 p41 p42
  have k547:c 57 = 2 → c 25 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k206 hu a0
   let p1:=nn (fun hu=>k20 hu a2 p0)
   let p2:=fun hu=>k198 p1 hu
   let p3:=fun hu=>k386 hu
   let p4:=fun hu=>k103 hu a0
   let p5:=nn (fun hu=>k2 p3 hu p4)
   let p6:=fun hu=>k99 p5 hu
   k45 p2 p6 a1
  have k548:c 34 = 0 → c 17 ≠ 0 → c 42 ≠ 1 → c 40 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k340 a0 hu
   let p1:=nn (fun hu=>k78 p0 a2 hu)
   let p2:=fun hu=>k235 hu p1
   let p3:=nn (fun hu=>k28 a1 hu p2)
   let p4:=fun hu=>k231 p3 hu
   let p5:=nn (fun hu=>k35 hu p4 a4)
   let p6:=fun hu=>k257 p5 hu
   let p7:=nn (fun hu=>k485 a0 a2 p6 hu)
   k502 p7 p6 a3
  have k549:c 45 = 0 → c 17 ≠ 0 → c 42 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 hu a0
   let p1:=nn (fun hu=>k35 p0 hu a3)
   let p2:=fun hu=>k231 hu p1
   let p3:=fun hu=>k376 hu a0
   let p4:=nn (fun hu=>k78 p3 a2 hu)
   let p5:=fun hu=>k235 hu p4
   k28 a1 p2 p5
  have k550:c 24 = 2 → c 37 = 1 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k512 hu a0 a1 a2)
   let p1:=fun hu=>k540 hu p0 a1 a2
   let p2:=fun hu=>k273 hu a2
   let p3:=fun hu=>k271 hu p0
   let p4:=nn (fun hu=>k39 p2 p3 hu)
   let p5:=fun hu=>k164 hu p4
   let p6:=fun hu=>k114 hu p0
   let p7:=fun hu=>k256 hu a0
   let p8:=fun hu=>k546 hu p1 p5 p6 p7 a1
   let p9:=nn (fun hu=>k543 p8 hu a0 a1 a2)
   let p10:=fun hu=>k542 hu p8 a0 a1 a2
   let p11:=nn (fun hu=>k538 p9 hu p10)
   let p12:=fun hu=>k185 p11 hu
   let p13:=fun hu=>k202 hu a1
   let p14:=fun hu=>k547 hu p12 p13
   let p15:=nn (fun hu=>k508 p1 p8 hu p14 a0 a2)
   let p16:=fun hu=>k107 p15 hu
   let p17:=fun hu=>k73 a2 hu
   let p18:=fun hu=>k481 hu p2 p17
   let p19:=fun hu=>k507 hu p1 p14 p18
   let p20:=fun hu=>k549 hu p19 p1 p7
   let p21:=fun hu=>k289 a0 hu
   let p22:=fun hu=>k502 hu p20 p21
   let p23:=fun hu=>k548 hu p19 p1 p21 p7
   let p24:=fun hu=>k497 hu p22 p23 p8
   let p25:=fun hu=>k523 hu p9
   let p26:=fun hu=>k140 hu p9
   let p27:=fun hu=>k54 hu p9
   let p28:=fun hu=>k532 hu p27 p22 p23 p16
   let p29:=fun hu=>k535 p26 hu p28
   let p30:=nn (fun hu=>k76 p25 p29 hu)
   let p31:=fun hu=>k194 hu p30
   k17 p16 p24 p31
  have k551:c 28 ≠ 1 → c 11 ≠ 0 → c 34 ≠ 0 → c 21 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k497 hu a3 a2 a4
   let p1:=nn (fun hu=>k17 a1 p0 hu)
   let p2:=nn (fun hu=>k52 a4 a0 hu)
   let p3:=fun hu=>k523 hu p2
   let p4:=fun hu=>k140 hu p2
   let p5:=fun hu=>k532 hu a0 a3 a2 a1
   let p6:=fun hu=>k535 p4 hu p5
   let p7:=nn (fun hu=>k76 p3 p6 hu)
   k194 p1 p7
  have k552:c 13 = 2 → c 25 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k182 hu a0
   let p1:=fun hu=>k530 hu p0
   let p2:=nn (fun hu=>k45 hu p1 a1)
   let p3:=fun hu=>k212 a0 hu
   let p4:=nn (fun hu=>k61 hu a2 p3)
   k293 p2 p4
  have k553:c 20 = 2 → c 17 ≠ 0 → c 57 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 hu a0
   let p1:=nn (fun hu=>k20 hu a3 p0)
   let p2:=fun hu=>k204 p1 hu
   let p3:=fun hu=>k232 hu a0
   let p4:=nn (fun hu=>k28 a1 hu p3)
   let p5:=fun hu=>k240 p4 hu
   k96 p2 p5 a2
  have k554:c 45 ≠ 0 → c 28 ≠ 0 → c 45 ≠ 1 → c 42 ≠ 1 → c 13 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k81 a0 a2 hu)
   let p1:=fun hu=>k265 hu p0
   let p2:=fun hu=>k485 hu a3 a0 p1
   let p3:=fun hu=>k497 hu p1 p2 a1
   let p4:=nn (fun hu=>k505 p3 a0 p1 a5 p2 a3 hu)
   let p5:=fun hu=>k110 p4 hu
   let p6:=nn (fun hu=>k23 p5 hu a4)
   let p7:=fun hu=>k107 p4 hu
   let p8:=nn (fun hu=>k551 hu p7 p2 p1 a1)
   k208 p6 p8
  have k555:c 28 = 0 → c 25 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k500 a0 hu
   let p1:=nn (fun hu=>k61 hu a2 p0)
   let p2:=fun hu=>k293 hu p1
   let p3:=fun hu=>k312 a0 hu
   let p4:=fun hu=>k396 hu
   let p5:=nn (fun hu=>k95 p3 p4 hu)
   let p6:=fun hu=>k188 hu p5
   let p7:=fun hu=>k530 hu p6
   k45 p2 p7 a1
  have k556:c 42 ≠ 1 → c 57 ≠ 2 → c 37 = 1 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k285 hu a2
   let p1:=fun hu=>k550 hu a2 a3
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k254 hu p2
   let p4:=fun hu=>k273 hu a3
   let p5:=fun hu=>k73 a3 hu
   let p6:=fun hu=>k481 hu p4 p5
   let p7:=fun hu=>k507 hu a0 a1 p6
   let p8:=fun hu=>k202 hu a2
   let p9:=fun hu=>k553 hu p7 a1 p8
   let p10:=nn (fun hu=>k35 p3 hu p9)
   let p11:=fun hu=>k549 hu p7 a0 p9
   let p12:=fun hu=>k531 hu a1 p8
   let p13:=fun hu=>k338 hu a2
   let p14:=fun hu=>k555 hu p12 p13
   let p15:=fun hu=>k552 hu p12 p13
   let p16:=nn (fun hu=>k554 p11 p14 hu a0 p15 a3)
   k258 p10 p16
  have k557:c 42 = 1 → c 37 = 1 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k540 a0 hu a1 a2
   let p1:=nn (fun hu=>k534 hu a0 a1 a2)
   k494 a0 p0 a2 p1
  have k558:c 41 ≠ 0 → c 28 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k307 a1 hu
   let p1:=fun hu=>k138 hu a1
   let p2:=fun hu=>k434 hu a0 p1
   let p3:=fun hu=>k410 hu p1 a0
   k87 p0 p2 p3
  have k559:c 21 = 2 → c 28 = 0 → c 7 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k267 a0 hu
   let p2:=nn (fun hu=>k93 hu p0 p1)
   let p3:=fun hu=>k176 hu p2
   let p4:=fun hu=>k310 a1 hu
   let p5:=fun hu=>k394 hu
   let p6:=nn (fun hu=>k89 p4 p5 hu)
   let p7:=fun hu=>k175 hu p6
   let p8:=nn (fun hu=>k14 p3 hu p7)
   let p9:=fun hu=>k172 p8 hu
   let p10:=fun hu=>k262 a0 hu
   let p11:=nn (fun hu=>k64 hu p9 p10)
   let p12:=fun hu=>k245 hu p11
   let p13:=fun hu=>k545 hu p12 p9 p7 a2
   let p14:=nn (fun hu=>k558 hu a1)
   let p15:=fun hu=>k192 hu p14
   let p16:=fun hu=>k169 p8 hu
   let p17:=nn (fun hu=>k17 p15 p16 hu)
   let p18:=fun hu=>k109 hu p17
   k3 p13 a3 p18
  have k560:c 45 = 1 → c 21 ≠ 2 → c 40 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k264 hu a0
   let p1:=nn (fun hu=>k37 hu p0 a1)
   let p2:=fun hu=>k268 p1 hu
   let p3:=fun hu=>k397 hu
   let p4:=fun hu=>k363 hu a0
   let p5:=nn (fun hu=>k74 a2 p4 hu)
   let p6:=fun hu=>k366 p5 hu
   k97 p2 p3 p6
  have k561:c 28 = 0 → c 37 = 1 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k273 hu a2
   let p1:=fun hu=>k349 hu a2
   let p2:=fun hu=>k347 hu a1
   let p3:=nn (fun hu=>k67 p1 p2 hu)
   let p4:=fun hu=>k70 hu a1
   let p5:=fun hu=>k500 a0 hu
   let p6:=nn (fun hu=>k472 p3 hu p4 p5)
   let p7:=fun hu=>k271 hu p6
   let p8:=nn (fun hu=>k39 p0 p7 hu)
   let p9:=fun hu=>k164 hu p8
   let p10:=fun hu=>k114 hu p6
   let p11:=fun hu=>k559 hu a0 p9 p10
   let p12:=fun hu=>k285 hu a1
   let p13:=fun hu=>k550 hu a1 a2
   let p14:=nn (fun hu=>k43 hu p12 p13)
   let p15:=fun hu=>k287 p14 hu
   let p16:=fun hu=>k560 hu p11 p15
   let p17:=fun hu=>k254 hu p14
   let p18:=fun hu=>k338 hu a1
   let p19:=nn (fun hu=>k555 a0 hu p18)
   let p20:=fun hu=>k202 hu a1
   let p21:=nn (fun hu=>k531 p19 hu p20)
   let p22:=fun hu=>k241 hu p21
   let p23:=fun hu=>k450 hu p16 p17 p22 p11
   let p24:=fun hu=>k428 hu p17 p16 p21
   let p25:=fun hu=>k471 hu p23 p24 p16 p17 p22
   let p26:=fun hu=>k310 a0 hu
   let p27:=fun hu=>k394 hu
   let p28:=nn (fun hu=>k89 p26 p27 hu)
   let p29:=fun hu=>k175 hu p28
   let p30:=fun hu=>k545 hu p25 p23 p29 p9
   let p31:=nn (fun hu=>k3 p30 p10 hu)
   let p32:=nn (fun hu=>k558 hu a0)
   let p33:=fun hu=>k192 hu p32
   let p34:=fun hu=>k451 p16 p17 hu p29 p33 p21 p11
   let p35:=nn (fun hu=>k17 p33 p34 hu)
   k109 p31 p35
  have k562:c 45 ≠ 1 → c 27 ≠ 2 → c 18 = 0 → c 8 ≠ 2 → c 17 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k471 a2 hu a1 a0 a5 a4)
   k544 p0 a0 a5 a4 a3
  have k563:c 21 = 2 → c 34 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k267 a0 hu
   let p2:=nn (fun hu=>k93 hu p0 p1)
   let p3:=fun hu=>k176 hu p2
   let p4:=fun hu=>k262 a0 hu
   let p5:=nn (fun hu=>k64 a1 hu p4)
   let p6:=fun hu=>k172 hu p5
   k14 p3 p6 a2
  have k564:c 37 = 1 → c 39 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k349 hu a1
   let p1:=fun hu=>k347 hu a0
   let p2:=nn (fun hu=>k67 p0 p1 hu)
   let p3:=fun hu=>k70 hu a0
   let p4:=fun hu=>k557 hu a0 a1
   let p5:=nn (fun hu=>k556 p4 hu a0 a1)
   let p6:=fun hu=>k400 hu p3 p5
   let p7:=nn (fun hu=>k472 p2 hu p3 p6)
   let p8:=fun hu=>k114 hu p7
   let p9:=fun hu=>k561 hu a0 a1
   let p10:=fun hu=>k202 hu a0
   let p11:=nn (fun hu=>k547 p5 hu p10)
   let p12:=fun hu=>k185 hu p11
   let p13:=fun hu=>k338 hu a0
   let p14:=nn (fun hu=>k61 hu p13 p6)
   let p15:=fun hu=>k210 hu p14
   let p16:=fun hu=>k538 hu p12 p15
   let p17:=nn (fun hu=>k52 p9 hu p16)
   let p18:=fun hu=>k208 hu p17
   let p19:=fun hu=>k59 hu p7
   let p20:=fun hu=>k430 hu p18 p19 p6
   let p21:=nn (fun hu=>k3 hu p8 p20)
   let p22:=fun hu=>k104 p21 hu
   let p23:=fun hu=>k273 hu a1
   let p24:=fun hu=>k271 hu p7
   let p25:=nn (fun hu=>k39 p23 p24 hu)
   let p26:=fun hu=>k164 hu p25
   let p27:=nn (fun hu=>k11 p22 hu p26)
   let p28:=fun hu=>k160 p27 hu
   let p29:=fun hu=>k107 p21 hu
   let p30:=nn (fun hu=>k496 p17 hu)
   let p31:=fun hu=>k193 hu p30
   let p32:=nn (fun hu=>k17 p29 p31 hu)
   let p33:=fun hu=>k191 p32 hu
   let p34:=nn (fun hu=>k30 hu p28 p33)
   let p35:=fun hu=>k397 hu
   let p36:=fun hu=>k488 p15 p6 p0 p31 p18 p16 p5 hu
   let p37:=nn (fun hu=>k97 hu p35 p36)
   let p38:=fun hu=>k268 hu p37
   let p39:=fun hu=>k245 p34 hu
   let p40:=fun hu=>k170 hu p32
   let p41:=fun hu=>k563 hu p39 p40
   let p42:=nn (fun hu=>k37 p38 hu p41)
   let p43:=fun hu=>k261 p42 hu
   let p44:=fun hu=>k285 hu a0
   let p45:=fun hu=>k550 hu a0 a1
   let p46:=nn (fun hu=>k43 hu p44 p45)
   let p47:=fun hu=>k254 hu p46
   let p48:=fun hu=>k264 p42 hu
   let p49:=fun hu=>k428 hu p47 p48 p5
   let p50:=fun hu=>k241 hu p5
   k471 p34 p43 p49 p48 p47 p50
  have k565:c 33 ≠ 2 → c 1 = 0 → c 18 = 0 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k73 a3 hu
   let p1:=fun hu=>k349 hu a3
   let p2:=fun hu=>k564 hu a3
   let p3:=fun hu=>k4 a1 hu
   let p4:=fun hu=>k110 a1 hu
   let p5:=nn (fun hu=>k456 a2 p0 p1 p2 p3 a0 p4 hu)
   let p6:=fun hu=>k273 hu a3
   let p7:=fun hu=>k481 hu p6 p0
   let p8:=nn (fun hu=>k490 p5 hu p7)
   let p9:=fun hu=>k113 a1 hu
   let p10:=fun hu=>k104 a1 hu
   let p11:=nn (fun hu=>k453 p9 a0 hu p10 p0 p1 p2)
   k56 p8 p11
  have k566:c 1 = 0 → c 18 = 0 → c 21 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=nn (fun hu=>k565 hu a0 a1 a3)
   let p2:=fun hu=>k212 hu p1
   let p3:=nn (fun hu=>k23 p0 hu p2)
   let p4:=fun hu=>k107 a0 hu
   let p5:=fun hu=>k245 a1 hu
   let p6:=fun hu=>k500 hu p1
   let p7:=nn (fun hu=>k551 hu p4 p5 a2 p6)
   k208 p3 p7
  have k567:c 18 = 0 → c 21 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k566 hu a0 a1 a2
   let p1:=fun hu=>k189 hu a0
   let p2:=fun hu=>k242 a0 hu
   let p3:=fun hu=>k501 hu p2 p0 a2
   let p4:=nn (fun hu=>k17 p1 hu p3)
   let p5:=fun hu=>k108 hu p4
   let p6:=nn (fun hu=>k3 p0 p5 hu)
   let p7:=fun hu=>k349 hu a2
   let p8:=fun hu=>k564 hu a2
   let p9:=fun hu=>k245 a0 hu
   let p10:=nn (fun hu=>k497 p4 a1 p9 hu)
   let p11:=fun hu=>k500 p10 hu
   let p12:=fun hu=>k207 hu p10
   k457 p6 p7 p8 p11 p12
  have k568:c 34 ≠ 0 → c 34 ≠ 1 → c 45 ≠ 1 → c 18 ≠ 0 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k564 hu a4
   let p1:=fun hu=>k349 hu a4
   let p2:=nn (fun hu=>k64 a0 a1 hu)
   let p3:=fun hu=>k247 hu p2
   let p4:=nn (fun hu=>k30 a3 hu p3)
   let p5:=fun hu=>k243 p4 hu
   let p6:=fun hu=>k160 hu p4
   let p7:=fun hu=>k464 hu p6 a4
   let p8:=fun hu=>k273 hu a4
   let p9:=fun hu=>k73 a4 hu
   let p10:=fun hu=>k481 hu p8 p9
   let p11:=fun hu=>k490 hu p7 p10
   let p12:=nn (fun hu=>k489 p11 hu p5 p6 p8 p10)
   let p13:=fun hu=>k306 hu p12
   let p14:=nn (fun hu=>k48 hu p5 p13)
   let p15:=nn (fun hu=>k462 p14 a0 hu p3)
   let p16:=nn (fun hu=>k494 p15 hu a4 p12)
   let p17:=fun hu=>k331 p16 hu
   let p18:=nn (fun hu=>k67 p1 p17 hu)
   let p19:=fun hu=>k348 p18 hu
   let p20:=nn (fun hu=>k69 hu p0 p19)
   let p21:=fun hu=>k284 hu p20
   let p22:=fun hu=>k234 hu p15
   let p23:=fun hu=>k238 hu p12
   let p24:=nn (fun hu=>k28 hu p22 p23)
   let p25:=fun hu=>k239 p24 hu
   let p26:=fun hu=>k387 hu
   let p27:=fun hu=>k281 hu p12
   let p28:=nn (fun hu=>k42 p26 hu p27)
   let p29:=fun hu=>k282 p28 hu
   let p30:=nn (fun hu=>k96 p25 p29 hu)
   let p31:=fun hu=>k206 hu p30
   let p32:=fun hu=>k230 p24 hu
   let p33:=fun hu=>k360 a4 hu
   let p34:=fun hu=>k392 hu
   let p35:=nn (fun hu=>k84 p33 p34 hu)
   let p36:=fun hu=>k385 p35 hu
   k493 p0 p21 p31 p32 a2 p36
  have k569:c 24 = 0 → c 39 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k284 a0 hu
   let p1:=fun hu=>k564 hu a1
   let p2:=nn (fun hu=>k69 p0 p1 hu)
   let p3:=fun hu=>k339 hu p2
   let p4:=fun hu=>k349 hu a1
   let p5:=fun hu=>k360 a1 hu
   let p6:=fun hu=>k392 hu
   let p7:=nn (fun hu=>k84 p5 p6 hu)
   let p8:=fun hu=>k385 p7 hu
   let p9:=nn (fun hu=>k478 a0 hu p3 p4 p8)
   let p10:=fun hu=>k348 hu p2
   let p11:=nn (fun hu=>k67 p4 hu p10)
   k331 p9 p11
  have k570:c 20 ≠ 0 → c 52 = 2 → c 45 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k281 hu a1
   let p2:=nn (fun hu=>k42 p0 hu p1)
   let p3:=fun hu=>k282 p2 hu
   let p4:=fun hu=>k564 hu a3
   let p5:=fun hu=>k569 hu a3
   let p6:=fun hu=>k360 a3 hu
   let p7:=fun hu=>k392 hu
   let p8:=nn (fun hu=>k84 p6 p7 hu)
   let p9:=fun hu=>k385 p8 hu
   let p10:=nn (fun hu=>k493 p4 p5 hu a0 a2 p9)
   let p11:=fun hu=>k206 p10 hu
   let p12:=nn (fun hu=>k96 hu p3 p11)
   let p13:=fun hu=>k239 hu p12
   let p14:=fun hu=>k197 p10 hu
   let p15:=nn (fun hu=>k35 a0 hu p14)
   let p16:=fun hu=>k231 hu p15
   let p17:=fun hu=>k238 hu a1
   k28 p13 p16 p17
  have k571:c 52 = 2 → c 34 = 0 → c 45 ≠ 1 → c 21 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k570 hu a0 a2 a4)
   let p1:=fun hu=>k230 hu p0
   let p2:=fun hu=>k238 hu a0
   let p3:=nn (fun hu=>k28 p1 hu p2)
   let p4:=fun hu=>k257 p0 hu
   let p5:=nn (fun hu=>k485 a1 hu p4 a3)
   k234 p3 p5
  have k572:c 27 ≠ 1 → c 52 ≠ 2 → c 18 ≠ 0 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 hu a3
   let p1:=fun hu=>k73 a3 hu
   let p2:=fun hu=>k481 hu p0 p1
   let p3:=fun hu=>k511 hu a1 p2
   let p4:=nn (fun hu=>k48 p3 a0 hu)
   let p5:=fun hu=>k300 p4 hu
   let p6:=fun hu=>k244 hu p4
   let p7:=nn (fun hu=>k30 a2 hu p6)
   let p8:=fun hu=>k160 hu p7
   let p9:=nn (fun hu=>k480 p2 p5 p0 p3 p8 hu)
   let p10:=fun hu=>k464 hu p8 a3
   k490 p9 p10 p2
  have k573:c 34 = 0 → c 45 ≠ 1 → c 21 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k571 hu a0 a1 a2 a3
   let p1:=fun hu=>k245 hu a0
   let p2:=nn (fun hu=>k572 hu p0 p1 a3)
   let p3:=fun hu=>k302 p2 hu
   let p4:=nn (fun hu=>k485 a0 p3 hu a2)
   let p5:=fun hu=>k273 hu a3
   let p6:=fun hu=>k73 a3 hu
   let p7:=fun hu=>k481 hu p5 p6
   let p8:=fun hu=>k495 hu p0 p3 p7
   let p9:=nn (fun hu=>k549 p4 p8 p3 hu)
   let p10:=fun hu=>k564 hu a3
   let p11:=fun hu=>k569 hu a3
   let p12:=fun hu=>k197 hu p9
   let p13:=fun hu=>k360 a3 hu
   let p14:=fun hu=>k392 hu
   let p15:=nn (fun hu=>k84 p13 p14 hu)
   let p16:=fun hu=>k385 p15 hu
   k492 p9 p10 p11 p12 a1 p16
  have k574:c 45 ≠ 1 → c 21 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k573 hu a0 a1 a2
   let p1:=fun hu=>k567 hu a1 a2
   let p2:=nn (fun hu=>k568 p0 hu a0 p1 a2)
   let p3:=fun hu=>k341 p2 hu
   let p4:=fun hu=>k261 hu p2
   let p5:=nn (fun hu=>k37 hu p4 a1)
   let p6:=fun hu=>k263 p5 hu
   let p7:=nn (fun hu=>k81 p6 a0 hu)
   let p8:=fun hu=>k378 hu p7
   let p9:=nn (fun hu=>k78 hu p3 p8)
   let p10:=fun hu=>k301 hu p9
   let p11:=fun hu=>k246 hu p2
   let p12:=nn (fun hu=>k30 p1 p11 hu)
   let p13:=fun hu=>k244 p12 hu
   let p14:=nn (fun hu=>k48 p10 hu p13)
   let p15:=fun hu=>k73 a2 hu
   let p16:=fun hu=>k564 hu a2
   let p17:=fun hu=>k349 hu a2
   let p18:=nn (fun hu=>k482 p2 hu a1)
   let p19:=fun hu=>k168 p18 hu
   let p20:=fun hu=>k191 hu p12
   let p21:=nn (fun hu=>k17 p19 hu p20)
   let p22:=nn (fun hu=>k497 p21 a1 p0 hu)
   let p23:=fun hu=>k500 p22 hu
   let p24:=fun hu=>k207 hu p22
   let p25:=nn (fun hu=>k459 p15 p16 p17 p21 p23 p24 hu)
   k305 p14 p25
  have k575:c 27 ≠ 1 → c 21 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k73 a2 hu
   let p1:=fun hu=>k564 hu a2
   let p2:=fun hu=>k349 hu a2
   let p3:=nn (fun hu=>k574 hu a1 a2)
   let p4:=fun hu=>k377 hu p3
   let p5:=fun hu=>k82 hu p3
   let p6:=fun hu=>k485 hu p4 p5 a1
   let p7:=fun hu=>k567 hu a1 a2
   let p8:=nn (fun hu=>k572 a0 hu p7 a2)
   let p9:=fun hu=>k306 hu p8
   let p10:=nn (fun hu=>k48 hu a0 p9)
   let p11:=nn (fun hu=>k462 p10 p6 p4 hu)
   let p12:=fun hu=>k247 p11 hu
   let p13:=nn (fun hu=>k64 p6 hu p12)
   let p14:=nn (fun hu=>k482 p13 hu a1)
   let p15:=fun hu=>k168 p14 hu
   let p16:=fun hu=>k191 hu p11
   let p17:=nn (fun hu=>k17 p15 hu p16)
   let p18:=nn (fun hu=>k497 p17 a1 p6 hu)
   let p19:=fun hu=>k500 p18 hu
   let p20:=fun hu=>k207 hu p18
   let p21:=fun hu=>k91 hu p8
   k459 p0 p1 p2 p17 p19 p20 p21
  have k576:c 21 ≠ 2 → c 39 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k73 a1 hu
   let p1:=fun hu=>k564 hu a1
   let p2:=fun hu=>k349 hu a1
   let p3:=nn (fun hu=>k575 hu a0 a1)
   let p4:=fun hu=>k302 p3 hu
   let p5:=nn (fun hu=>k574 hu a0 a1)
   let p6:=fun hu=>k82 hu p5
   let p7:=fun hu=>k485 hu p4 p6 a0
   let p8:=fun hu=>k567 hu a0 a1
   let p9:=fun hu=>k243 hu p3
   let p10:=nn (fun hu=>k30 p8 p9 hu)
   let p11:=fun hu=>k247 p10 hu
   let p12:=nn (fun hu=>k64 p7 hu p11)
   let p13:=nn (fun hu=>k482 p12 hu a0)
   let p14:=fun hu=>k168 p13 hu
   let p15:=fun hu=>k191 hu p10
   let p16:=nn (fun hu=>k17 p14 hu p15)
   let p17:=nn (fun hu=>k497 p16 a0 p7 hu)
   let p18:=fun hu=>k500 p17 hu
   let p19:=fun hu=>k207 hu p17
   let p20:=fun hu=>k305 p3 hu
   k459 p0 p1 p2 p16 p18 p19 p20
  have k577:c 40 = 2 → c 39 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k215 hu a0
   let p2:=nn (fun hu=>k25 hu p0 p1)
   let p3:=fun hu=>k216 p2 hu
   let p4:=fun hu=>k569 hu a1
   let p5:=fun hu=>k289 hu a0
   let p6:=nn (fun hu=>k43 p4 hu p5)
   let p7:=fun hu=>k291 p6 hu
   let p8:=fun hu=>k360 a1 hu
   let p9:=fun hu=>k392 hu
   let p10:=nn (fun hu=>k84 p8 p9 hu)
   let p11:=fun hu=>k385 p10 hu
   k94 p3 p7 p11
  have k578:c 42 ≠ 1 → c 39 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k576 hu a1)
   let p1:=fun hu=>k577 hu a1
   let p2:=nn (fun hu=>k502 p0 hu p1)
   let p3:=fun hu=>k257 hu p2
   let p4:=fun hu=>k82 p2 hu
   let p5:=fun hu=>k570 p3 hu p4 a1
   let p6:=fun hu=>k273 hu a1
   let p7:=fun hu=>k73 a1 hu
   let p8:=fun hu=>k481 hu p6 p7
   let p9:=fun hu=>k495 hu p5 a0 p8
   let p10:=fun hu=>k564 hu a1
   let p11:=fun hu=>k569 hu a1
   let p12:=nn (fun hu=>k479 p2 p10 p11 hu p1)
   let p13:=fun hu=>k197 p12 hu
   k549 p2 p9 a0 p13
  have k579:c 39 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k578 hu a0)
   let p1:=fun hu=>k302 hu p0
   let p2:=nn (fun hu=>k576 hu a0)
   let p3:=fun hu=>k577 hu a0
   let p4:=nn (fun hu=>k502 p2 hu p3)
   let p5:=fun hu=>k257 hu p4
   let p6:=fun hu=>k377 p0 hu
   let p7:=fun hu=>k570 p5 hu p6 a0
   let p8:=fun hu=>k341 hu p0
   let p9:=fun hu=>k262 p2 hu
   let p10:=nn (fun hu=>k64 hu p8 p9)
   let p11:=fun hu=>k245 hu p10
   k572 p1 p7 p11 a0
  have k580:c 52 ≠ 1 → c 39 ≠ 2 → c 36 ≠ 0 → c 37 ≠ 1 → c 18 = 1 → c 53 ≠ 2 → c 52 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k160 hu a4
   let p1:=nn (fun hu=>k90 hu a0 a6)
   let p2:=fun hu=>k304 hu p1
   let p3:=fun hu=>k33 a4 hu
   let p4:=fun hu=>k465 hu p0 p2 p3
   let p5:=nn (fun hu=>k483 a5 p4 p2 a3 p0 hu a1 a2 a0)
   let p6:=fun hu=>k500 hu p5
   let p7:=nn (fun hu=>k480 a5 p4 hu p2 p0 a0)
   let p8:=nn (fun hu=>k484 p7 hu a1 a2)
   let p9:=fun hu=>k114 hu p8
   let p10:=fun hu=>k162 hu p7
   let p11:=nn (fun hu=>k11 p10 p0 hu)
   let p12:=fun hu=>k106 hu p11
   let p13:=nn (fun hu=>k3 hu p9 p12)
   let p14:=fun hu=>k110 p13 hu
   let p15:=fun hu=>k212 hu p5
   let p16:=nn (fun hu=>k23 p14 hu p15)
   let p17:=fun hu=>k208 p16 hu
   let p18:=nn (fun hu=>k52 p6 p17 hu)
   let p19:=fun hu=>k140 hu p18
   let p20:=fun hu=>k523 hu p18
   let p21:=fun hu=>k107 p13 hu
   let p22:=fun hu=>k190 hu a4
   let p23:=nn (fun hu=>k17 p21 p22 hu)
   let p24:=fun hu=>k194 p23 hu
   let p25:=nn (fun hu=>k76 p20 hu p24)
   let p26:=fun hu=>k309 p18 hu
   let p27:=fun hu=>k529 p26 p25 hu
   k535 p19 p25 p27
  have k581:c 37 ≠ 1 → c 24 = 2 → c 18 = 1 → c 53 ≠ 2 → c 52 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k31 hu a2
   let p1:=fun hu=>k572 a5 a4 p0 hu
   let p2:=fun hu=>k286 a1 hu
   let p3:=nn (fun hu=>k69 hu a0 p2)
   let p4:=fun hu=>k346 hu p3
   let p5:=fun hu=>k292 a1 hu
   let p6:=fun hu=>k460 hu p4 p5
   let p7:=nn (fun hu=>k72 p1 hu p6)
   let p8:=fun hu=>k274 hu p7
   let p9:=nn (fun hu=>k580 hu p6 p4 a0 a2 a3 a4 a5)
   let p10:=nn (fun hu=>k490 p9 hu a3)
   let p11:=fun hu=>k165 hu p10
   let p12:=fun hu=>k160 hu a2
   let p13:=nn (fun hu=>k11 p11 p12 hu)
   let p14:=fun hu=>k164 p13 hu
   let p15:=nn (fun hu=>k39 hu p8 p14)
   let p16:=fun hu=>k270 p15 hu
   let p17:=fun hu=>k56 p10 hu
   let p18:=nn (fun hu=>k453 p16 hu p17 p11 p6 p4 a0)
   let p19:=fun hu=>k500 hu p18
   let p20:=nn (fun hu=>k484 p15 hu p6 p4)
   let p21:=fun hu=>k114 hu p20
   let p22:=fun hu=>k106 hu p13
   let p23:=nn (fun hu=>k3 hu p21 p22)
   let p24:=fun hu=>k110 p23 hu
   let p25:=fun hu=>k212 hu p18
   let p26:=nn (fun hu=>k23 p24 hu p25)
   let p27:=fun hu=>k208 p26 hu
   let p28:=nn (fun hu=>k52 p19 p27 hu)
   let p29:=fun hu=>k140 hu p28
   let p30:=fun hu=>k523 hu p28
   let p31:=fun hu=>k107 p23 hu
   let p32:=fun hu=>k190 hu a2
   let p33:=nn (fun hu=>k17 p31 p32 hu)
   let p34:=fun hu=>k194 p33 hu
   let p35:=nn (fun hu=>k76 p30 hu p34)
   let p36:=fun hu=>k309 p28 hu
   let p37:=fun hu=>k529 p36 p35 hu
   k535 p29 p35 p37
  have k582:c 1 = 0 → c 13 ≠ 2 → c 28 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=nn (fun hu=>k23 p0 hu a1)
   let p2:=fun hu=>k208 p1 hu
   let p3:=nn (fun hu=>k52 a2 p2 hu)
   let p4:=fun hu=>k140 hu p3
   let p5:=fun hu=>k523 hu p3
   let p6:=fun hu=>k107 a0 hu
   let p7:=nn (fun hu=>k17 p6 a3 hu)
   let p8:=fun hu=>k194 p7 hu
   let p9:=nn (fun hu=>k76 p5 hu p8)
   let p10:=fun hu=>k309 p3 hu
   let p11:=fun hu=>k529 p10 p9 hu
   k535 p4 p9 p11
  have k583:c 30 = 0 → c 1 ≠ 0 → c 13 ≠ 2 → c 33 ≠ 1 → c 7 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k165 hu a0
   let p1:=nn (fun hu=>k11 p0 a4 hu)
   let p2:=fun hu=>k106 hu p1
   let p3:=nn (fun hu=>k3 a1 hu p2)
   let p4:=fun hu=>k111 p3 hu
   let p5:=nn (fun hu=>k23 hu p4 a2)
   let p6:=fun hu=>k210 p5 hu
   let p7:=fun hu=>k324 a0 hu
   let p8:=nn (fun hu=>k92 p7 hu a5)
   let p9:=fun hu=>k277 hu p8
   let p10:=fun hu=>k164 p1 hu
   let p11:=nn (fun hu=>k39 hu p9 p10)
   let p12:=fun hu=>k270 p11 hu
   let p13:=fun hu=>k114 p3 hu
   let p14:=nn (fun hu=>k58 p12 p13 hu)
   let p15:=fun hu=>k329 p14 hu
   k61 p6 a3 p15
  have k584:c 30 ≠ 0 → c 30 ≠ 2 → c 27 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k55 a0 hu a1)
   let p1:=nn (fun hu=>k466 p0 a2 a3 hu)
   k490 p1 a0 a3
  have k585:c 33 = 1 → c 18 = 1 → c 25 ≠ 2 → c 24 ≠ 1 → c 12 ≠ 1 → c 53 ≠ 2 → c 52 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k294 hu a0
   let p1:=nn (fun hu=>k45 hu p0 a2)
   let p2:=fun hu=>k198 hu p1
   let p3:=nn (fun hu=>k20 p2 a4 hu)
   let p4:=fun hu=>k338 a0 hu
   let p5:=fun hu=>k581 p4 hu a1 a5 a6 a7
   let p6:=nn (fun hu=>k43 hu a3 p5)
   let p7:=fun hu=>k284 p6 hu
   let p8:=nn (fun hu=>k69 p7 p4 hu)
   k203 p3 p8
  have k586:c 18 = 1 → c 25 ≠ 2 → c 24 ≠ 1 → c 12 ≠ 1 → c 53 ≠ 2 → c 52 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k585 hu a0 a1 a2 a3 a4 a5 a6
   let p1:=fun hu=>k552 hu a1 p0
   let p2:=fun hu=>k555 hu a1 p0
   let p3:=fun hu=>k190 hu a0
   let p4:=fun hu=>k582 hu p1 p2 p3
   let p5:=fun hu=>k160 hu a0
   let p6:=fun hu=>k583 hu p4 p1 p0 p5 a4
   let p7:=fun hu=>k511 hu a5 a4
   let p8:=nn (fun hu=>k48 p7 a6 hu)
   let p9:=fun hu=>k300 p8 hu
   k584 p6 p9 p7 a4
  have k587:c 13 = 1 → c 21 ≠ 2 → c 34 ≠ 0 → c 11 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=nn (fun hu=>k551 p0 a3 a2 a1 hu)
   let p2:=fun hu=>k211 a0 hu
   k555 p1 a4 p2
  have k588:c 1 = 0 → c 13 ≠ 1 → c 25 ≠ 2 → c 24 ≠ 1 → c 12 ≠ 1 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k110 a0 hu
   let p2:=nn (fun hu=>k23 p1 a1 hu)
   let p3:=nn (fun hu=>k552 p2 a2 hu)
   let p4:=fun hu=>k328 hu p3
   let p5:=nn (fun hu=>k58 p0 p4 hu)
   let p6:=fun hu=>k272 hu p5
   let p7:=nn (fun hu=>k39 hu a5 p6)
   let p8:=fun hu=>k338 p3 hu
   let p9:=fun hu=>k182 hu p2
   let p10:=fun hu=>k530 hu p9
   let p11:=nn (fun hu=>k45 hu p10 a2)
   let p12:=fun hu=>k198 hu p11
   let p13:=nn (fun hu=>k20 p12 a4 hu)
   let p14:=fun hu=>k203 p13 hu
   let p15:=nn (fun hu=>k69 hu p8 p14)
   let p16:=fun hu=>k346 hu p15
   let p17:=nn (fun hu=>k484 p7 p4 hu p16)
   let p18:=fun hu=>k284 hu p15
   let p19:=nn (fun hu=>k43 p18 a3 hu)
   let p20:=fun hu=>k292 p19 hu
   k460 p17 p16 p20
  have k589:c 13 = 2 → c 1 ≠ 0 → c 25 ≠ 2 → c 24 ≠ 1 → c 12 ≠ 1 → c 22 ≠ 1 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k112 hu a0
   let p1:=nn (fun hu=>k3 a1 hu p0)
   let p2:=fun hu=>k105 p1 hu
   let p3:=nn (fun hu=>k11 a6 p2 hu)
   let p4:=fun hu=>k164 p3 hu
   let p5:=nn (fun hu=>k39 hu a5 p4)
   let p6:=fun hu=>k114 p1 hu
   let p7:=nn (fun hu=>k552 a0 a2 hu)
   let p8:=fun hu=>k338 p7 hu
   let p9:=fun hu=>k182 hu a0
   let p10:=fun hu=>k530 hu p9
   let p11:=nn (fun hu=>k45 hu p10 a2)
   let p12:=fun hu=>k198 hu p11
   let p13:=nn (fun hu=>k20 p12 a4 hu)
   let p14:=fun hu=>k203 p13 hu
   let p15:=nn (fun hu=>k69 hu p8 p14)
   let p16:=fun hu=>k346 hu p15
   let p17:=nn (fun hu=>k484 p5 p6 hu p16)
   let p18:=fun hu=>k284 hu p15
   let p19:=nn (fun hu=>k43 p18 a3 hu)
   let p20:=fun hu=>k292 p19 hu
   k460 p17 p16 p20
  have k590:c 20 = 1 → c 57 ≠ 2 → c 53 ≠ 2 → c 52 ≠ 2 → c 42 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k511 hu a3 a2
   let p1:=fun hu=>k302 hu a4
   let p2:=nn (fun hu=>k48 p0 p1 hu)
   let p3:=fun hu=>k300 p2 hu
   let p4:=nn (fun hu=>k584 hu p3 p0 a2)
   let p5:=fun hu=>k196 hu a0
   let p6:=fun hu=>k531 hu a1 p5
   let p7:=fun hu=>k255 a0 hu
   let p8:=fun hu=>k586 hu p6 p7 p5 a2 a3 p1
   let p9:=fun hu=>k244 hu p2
   let p10:=nn (fun hu=>k30 hu p8 p9)
   let p11:=fun hu=>k245 p10 hu
   let p12:=fun hu=>k341 hu a4
   let p13:=nn (fun hu=>k64 p11 p12 hu)
   let p14:=fun hu=>k262 hu p13
   let p15:=fun hu=>k189 hu p10
   let p16:=fun hu=>k587 hu p14 p11 p15 p6
   let p17:=fun hu=>k324 p4 hu
   let p18:=nn (fun hu=>k92 p17 hu a2)
   let p19:=fun hu=>k277 hu p18
   let p20:=fun hu=>k588 hu p16 p6 p7 p5 p19
   let p21:=fun hu=>k159 hu p10
   let p22:=fun hu=>k589 hu p20 p6 p7 p5 p19 p21
   let p23:=nn (fun hu=>k23 hu p16 p22)
   let p24:=fun hu=>k207 p23 hu
   let p25:=fun hu=>k497 hu p14 p11 p24
   let p26:=nn (fun hu=>k17 p15 p25 hu)
   let p27:=fun hu=>k109 hu p26
   let p28:=nn (fun hu=>k3 p20 hu p27)
   let p29:=fun hu=>k105 p28 hu
   let p30:=nn (fun hu=>k583 p4 p20 p22 hu p29 a2)
   let p31:=fun hu=>k338 p30 hu
   let p32:=fun hu=>k294 hu p30
   let p33:=nn (fun hu=>k45 hu p32 p6)
   let p34:=fun hu=>k198 hu p33
   let p35:=nn (fun hu=>k20 p34 p5 hu)
   let p36:=fun hu=>k203 p35 hu
   let p37:=nn (fun hu=>k69 hu p31 p36)
   let p38:=fun hu=>k284 hu p37
   let p39:=nn (fun hu=>k43 p38 p7 hu)
   let p40:=nn (fun hu=>k11 p21 p29 hu)
   let p41:=fun hu=>k164 p40 hu
   let p42:=nn (fun hu=>k39 hu p19 p41)
   let p43:=fun hu=>k270 p42 hu
   let p44:=fun hu=>k63 p30 hu
   let p45:=fun hu=>k56 p4 hu
   let p46:=fun hu=>k346 hu p37
   let p47:=nn (fun hu=>k453 p43 p44 p45 p21 hu p46 p31)
   let p48:=nn (fun hu=>k460 p47 p46 hu)
   k292 p39 p48
  have k591:c 1 ≠ 0 → c 13 ≠ 2 → c 28 ≠ 0 → c 33 ≠ 1 → c 30 = 0 → c 18 ≠ 2 → c 53 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k583 a4 a0 a1 a3 hu a6)
   let p1:=fun hu=>k160 p0 hu
   let p2:=nn (fun hu=>k30 hu p1 a5)
   let p3:=fun hu=>k189 hu p2
   let p4:=fun hu=>k105 hu p0
   let p5:=nn (fun hu=>k3 a0 p4 hu)
   let p6:=fun hu=>k109 p5 hu
   let p7:=nn (fun hu=>k17 p3 hu p6)
   let p8:=fun hu=>k245 p2 hu
   let p9:=nn (fun hu=>k64 p8 a7 hu)
   let p10:=fun hu=>k262 hu p9
   k497 p7 p10 p8 a2
  have k592:c 13 ≠ 2 → c 28 ≠ 0 → c 34 ≠ 1 → c 33 ≠ 1 → c 30 = 0 → c 18 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k591 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=nn (fun hu=>k582 p0 a0 a1 hu)
   let p2:=fun hu=>k190 p1 hu
   let p3:=nn (fun hu=>k30 hu p2 a5)
   let p4:=fun hu=>k245 p3 hu
   let p5:=nn (fun hu=>k497 p1 hu p4 a1)
   let p6:=nn (fun hu=>k563 p5 p4 hu)
   let p7:=nn (fun hu=>k64 p4 a2 hu)
   k173 p6 p7
  have k593:c 53 ≠ 2 → c 52 ≠ 2 → c 42 = 1 → c 45 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k511 hu a1 a0
   let p1:=fun hu=>k302 hu a2
   let p2:=nn (fun hu=>k48 p0 p1 hu)
   let p3:=fun hu=>k257 hu a3
   let p4:=fun hu=>k82 a3 hu
   let p5:=fun hu=>k428 p2 p3 p4 hu
   let p6:=fun hu=>k234 hu a2
   let p7:=fun hu=>k590 hu p5 a0 a1 a2
   let p8:=nn (fun hu=>k35 p3 p7 hu)
   let p9:=fun hu=>k232 hu p8
   let p10:=nn (fun hu=>k28 hu p6 p9)
   let p11:=fun hu=>k239 p10 hu
   let p12:=nn (fun hu=>k96 p11 hu p5)
   let p13:=fun hu=>k205 hu p12
   let p14:=fun hu=>k531 hu p5 p13
   let p15:=fun hu=>k197 hu p8
   let p16:=nn (fun hu=>k20 hu p13 p15)
   let p17:=fun hu=>k198 p16 hu
   let p18:=nn (fun hu=>k45 p17 hu p14)
   let p19:=fun hu=>k294 p18 hu
   let p20:=fun hu=>k552 hu p14 p19
   let p21:=fun hu=>k555 hu p14 p19
   let p22:=fun hu=>k341 hu a2
   let p23:=fun hu=>k300 p2 hu
   let p24:=nn (fun hu=>k584 hu p23 p0 a0)
   let p25:=fun hu=>k244 hu p2
   k592 p20 p21 p22 p19 p24 p25 a0
  have k594:c 11 = 1 → c 28 ≠ 0 → c 18 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=nn (fun hu=>k30 hu p0 a2)
   let p2:=fun hu=>k245 p1 hu
   let p3:=nn (fun hu=>k497 a0 hu p2 a1)
   let p4:=nn (fun hu=>k563 p3 p2 hu)
   let p5:=nn (fun hu=>k64 p2 a3 hu)
   k173 p4 p5
  have k595:c 1 = 1 → c 37 ≠ 0 → c 33 ≠ 1 → c 13 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k114 a0 hu
   let p1:=fun hu=>k111 a0 hu
   let p2:=nn (fun hu=>k23 hu p1 a3)
   let p3:=fun hu=>k210 p2 hu
   let p4:=nn (fun hu=>k61 p3 a2 hu)
   let p5:=fun hu=>k329 hu p4
   let p6:=nn (fun hu=>k58 hu p0 p5)
   let p7:=fun hu=>k330 p6 hu
   let p8:=fun hu=>k339 p4 hu
   let p9:=nn (fun hu=>k69 a1 hu p8)
   let p10:=fun hu=>k347 hu p9
   let p11:=nn (fun hu=>k67 p7 p10 hu)
   let p12:=fun hu=>k270 hu p6
   let p13:=nn (fun hu=>k481 a4 p12 hu)
   k351 p11 p13
  have k596:c 1 = 2 → c 11 ≠ 1 → c 18 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=nn (fun hu=>k17 hu a1 p0)
   let p2:=fun hu=>k189 p1 hu
   let p3:=fun hu=>k106 a0 hu
   let p4:=nn (fun hu=>k11 a3 hu p3)
   let p5:=fun hu=>k160 p4 hu
   k30 p2 p5 a2
  have k597:c 1 = 1 → c 57 ≠ 2 → c 33 ≠ 1 → c 13 ≠ 2 → c 53 = 2 → c 17 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k595 a0 hu a2 a3 a4)
   let p1:=fun hu=>k284 hu p0
   let p2:=fun hu=>k114 a0 hu
   let p3:=fun hu=>k111 a0 hu
   let p4:=nn (fun hu=>k23 hu p3 a3)
   let p5:=fun hu=>k210 p4 hu
   let p6:=nn (fun hu=>k61 p5 a2 hu)
   let p7:=fun hu=>k329 hu p6
   let p8:=nn (fun hu=>k58 hu p2 p7)
   let p9:=fun hu=>k270 hu p8
   let p10:=nn (fun hu=>k481 a4 p9 hu)
   let p11:=fun hu=>k346 hu p0
   let p12:=nn (fun hu=>k460 p10 p11 hu)
   let p13:=fun hu=>k292 hu p12
   let p14:=nn (fun hu=>k43 p1 hu p13)
   let p15:=fun hu=>k255 hu p14
   let p16:=nn (fun hu=>k35 a6 p15 hu)
   let p17:=fun hu=>k232 hu p16
   let p18:=nn (fun hu=>k28 hu a5 p17)
   let p19:=fun hu=>k239 p18 hu
   let p20:=fun hu=>k201 hu p0
   let p21:=fun hu=>k197 hu p16
   let p22:=nn (fun hu=>k20 p20 hu p21)
   let p23:=fun hu=>k205 p22 hu
   k96 p19 p23 a1
  have k598:c 12 = 1 → c 57 ≠ 2 → c 17 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=nn (fun hu=>k96 hu p0 a1)
   let p2:=fun hu=>k239 hu p1
   let p3:=fun hu=>k196 a0 hu
   let p4:=nn (fun hu=>k35 a3 p3 hu)
   let p5:=fun hu=>k232 hu p4
   k28 p2 a2 p5
  have k599:c 30 = 0 → c 33 ≠ 1 → c 13 ≠ 2 → c 53 = 2 → c 42 = 1 → c 45 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k298 hu a0
   let p1:=fun hu=>k302 hu a4
   let p2:=nn (fun hu=>k48 p0 p1 hu)
   let p3:=fun hu=>k257 hu a5
   let p4:=fun hu=>k82 a5 hu
   let p5:=fun hu=>k428 p2 p3 p4 hu
   let p6:=fun hu=>k234 hu a4
   let p7:=fun hu=>k597 hu p5 a1 a2 a3 p6 p3
   let p8:=fun hu=>k598 hu p5 p6 p3
   let p9:=fun hu=>k531 hu p5 p8
   let p10:=fun hu=>k555 hu p9 a1
   let p11:=fun hu=>k244 hu p2
   let p12:=fun hu=>k341 hu a4
   let p13:=fun hu=>k594 hu p10 p11 p12
   let p14:=fun hu=>k165 hu a0
   let p15:=fun hu=>k596 hu p13 p11 p14
   let p16:=nn (fun hu=>k3 hu p7 p15)
   k582 p16 a2 p10 p13
  have k600:c 27 = 2 → c 33 ≠ 1 → c 13 ≠ 2 → c 53 = 2 → c 42 = 1 → c 45 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k257 hu a5
   let p1:=fun hu=>k82 a5 hu
   let p2:=fun hu=>k428 a0 p0 p1 hu
   let p3:=fun hu=>k234 hu a4
   let p4:=fun hu=>k598 hu p2 p3 p0
   let p5:=fun hu=>k531 hu p2 p4
   let p6:=fun hu=>k555 hu p5 a1
   let p7:=fun hu=>k244 hu a0
   let p8:=fun hu=>k341 hu a4
   let p9:=fun hu=>k594 hu p6 p7 p8
   let p10:=fun hu=>k582 hu a2 p6 p9
   let p11:=fun hu=>k597 hu p2 a1 a2 a3 p3 p0
   let p12:=nn (fun hu=>k3 p10 p11 hu)
   let p13:=nn (fun hu=>k596 p12 p9 p7 hu)
   let p14:=fun hu=>k162 p13 hu
   let p15:=fun hu=>k278 hu a3
   let p16:=nn (fun hu=>k39 p14 hu p15)
   let p17:=fun hu=>k271 p16 hu
   let p18:=fun hu=>k115 p12 hu
   let p19:=nn (fun hu=>k58 hu p17 p18)
   let p20:=fun hu=>k330 p19 hu
   let p21:=nn (fun hu=>k481 a3 p14 hu)
   let p22:=fun hu=>k351 hu p21
   let p23:=nn (fun hu=>k67 p20 hu p22)
   let p24:=fun hu=>k347 p23 hu
   let p25:=fun hu=>k327 p19 hu
   let p26:=nn (fun hu=>k61 p25 a1 hu)
   let p27:=fun hu=>k339 p26 hu
   let p28:=nn (fun hu=>k69 hu p24 p27)
   let p29:=fun hu=>k284 hu p28
   let p30:=nn (fun hu=>k460 p21 p20 hu)
   let p31:=fun hu=>k292 hu p30
   let p32:=nn (fun hu=>k43 p29 hu p31)
   let p33:=fun hu=>k255 hu p32
   let p34:=fun hu=>k201 hu p28
   let p35:=nn (fun hu=>k20 p34 p4 hu)
   let p36:=fun hu=>k197 p35 hu
   k35 p0 p33 p36
  have k601:c 1 = 2 → c 12 ≠ 1 → c 7 ≠ 1 → c 33 ≠ 1 → c 53 = 2 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k106 a0 hu
   let p1:=nn (fun hu=>k11 hu a2 p0)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k278 hu a4
   let p4:=nn (fun hu=>k39 p2 hu p3)
   let p5:=fun hu=>k271 p4 hu
   let p6:=fun hu=>k115 a0 hu
   let p7:=nn (fun hu=>k58 hu p5 p6)
   let p8:=fun hu=>k330 p7 hu
   let p9:=nn (fun hu=>k481 a4 p2 hu)
   let p10:=fun hu=>k351 hu p9
   let p11:=nn (fun hu=>k67 p8 hu p10)
   let p12:=fun hu=>k347 p11 hu
   let p13:=fun hu=>k327 p7 hu
   let p14:=nn (fun hu=>k61 p13 a3 hu)
   let p15:=fun hu=>k339 p14 hu
   let p16:=nn (fun hu=>k69 hu p12 p15)
   let p17:=fun hu=>k284 hu p16
   let p18:=nn (fun hu=>k460 p9 p8 hu)
   let p19:=fun hu=>k292 hu p18
   let p20:=nn (fun hu=>k43 p17 hu p19)
   let p21:=fun hu=>k255 hu p20
   let p22:=fun hu=>k201 hu p16
   let p23:=nn (fun hu=>k20 p22 a1 hu)
   let p24:=fun hu=>k197 p23 hu
   k35 a5 p21 p24
  have k602:c 33 ≠ 1 → c 13 ≠ 2 → c 53 = 2 → c 42 = 1 → c 45 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k599 hu a0 a1 a2 a3 a4
   let p2:=fun hu=>k326 hu a2
   let p3:=nn (fun hu=>k55 p1 hu p2)
   let p4:=fun hu=>k390 hu
   let p5:=fun hu=>k336 hu a2
   let p6:=nn (fun hu=>k60 hu p4 p5)
   let p7:=fun hu=>k333 p6 hu
   let p8:=fun hu=>k600 hu a0 a1 a2 a3 a4
   let p9:=nn (fun hu=>k437 p3 p7 p8 hu)
   let p10:=fun hu=>k280 hu p9
   let p11:=nn (fun hu=>k42 p0 p10 hu)
   let p12:=fun hu=>k283 p11 hu
   let p13:=fun hu=>k234 hu a3
   let p14:=fun hu=>k257 hu a4
   let p15:=fun hu=>k597 hu p12 a0 a1 a2 p13 p14
   let p16:=fun hu=>k598 hu p12 p13 p14
   let p17:=fun hu=>k166 hu p3
   let p18:=fun hu=>k601 hu p16 p17 a0 a2 p14
   let p19:=nn (fun hu=>k3 hu p15 p18)
   let p20:=fun hu=>k104 p19 hu
   let p21:=nn (fun hu=>k11 p20 p17 hu)
   let p22:=fun hu=>k531 hu p12 p16
   let p23:=fun hu=>k555 hu p22 a0
   let p24:=nn (fun hu=>k582 p19 a1 p23 hu)
   let p25:=fun hu=>k341 hu a3
   let p26:=nn (fun hu=>k594 p24 p23 hu p25)
   k161 p21 p26
  have k603:c 12 = 2 → c 33 = 1 → c 53 = 2 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k338 a1 hu
   let p1:=fun hu=>k203 a0 hu
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=fun hu=>k346 hu p2
   let p4:=fun hu=>k284 hu p2
   let p5:=fun hu=>k197 a0 hu
   let p6:=nn (fun hu=>k35 a3 hu p5)
   let p7:=fun hu=>k255 p6 hu
   let p8:=nn (fun hu=>k43 p4 p7 hu)
   let p9:=fun hu=>k292 p8 hu
   let p10:=fun hu=>k460 hu p3 p9
   let p11:=nn (fun hu=>k481 a2 hu p10)
   let p12:=fun hu=>k328 hu a1
   k484 p11 p12 p10 p3
  have k604:c 57 = 2 → c 52 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k241 hu a0
   let p1:=nn (fun hu=>k28 hu a2 p0)
   let p2:=fun hu=>k236 p1 hu
   let p3:=fun hu=>k387 hu
   let p4:=fun hu=>k283 hu a0
   let p5:=nn (fun hu=>k42 p3 hu p4)
   let p6:=fun hu=>k280 p5 hu
   k90 p2 p6 a1
  have k605:c 33 = 1 → c 25 ≠ 2 → c 12 ≠ 1 → c 53 = 2 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k603 hu a0 a3 a4
   let p1:=nn (fun hu=>k20 hu a2 p0)
   let p2:=fun hu=>k294 hu a0
   let p3:=nn (fun hu=>k45 hu p2 a1)
   k198 p1 p3
  have k606:c 52 ≠ 2 → c 42 = 1 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k234 hu a1
   let p1:=fun hu=>k604 hu a0 p0
   let p2:=fun hu=>k257 hu a2
   let p3:=fun hu=>k598 hu p1 p0 p2
   let p4:=fun hu=>k531 hu p1 p3
   let p5:=nn (fun hu=>k593 hu a0 a1 a2)
   let p6:=fun hu=>k605 hu p4 p3 p5 p2
   let p7:=fun hu=>k552 hu p4 p6
   k602 p6 p7 p5 a1 a2
  have k607:c 53 = 2 → c 30 ≠ 0 → c 27 ≠ 2 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k326 hu a0
   let p1:=nn (fun hu=>k55 a1 hu p0)
   let p2:=fun hu=>k390 hu
   let p3:=fun hu=>k336 hu a0
   let p4:=nn (fun hu=>k60 hu p2 p3)
   let p5:=fun hu=>k333 p4 hu
   k437 p1 p5 a2 a3
  have k608:c 7 ≠ 1 → c 28 ≠ 2 → c 31 ≠ 0 → c 33 ≠ 2 → c 53 ≠ 2 → c 30 ≠ 0 → c 18 ≠ 0 → c 27 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k579 hu
   let p1:=nn (fun hu=>k431 hu a0 a6 a4 a7 p0)
   let p2:=fun hu=>k272 p1 hu
   let p3:=nn (fun hu=>k58 a2 hu p2)
   let p4:=nn (fun hu=>k539 hu a1 a3 a5 a6 a8 p3 a4)
   let p5:=fun hu=>k138 p4 hu
   let p6:=nn (fun hu=>k421 p3 a5 a0 hu a4)
   let p7:=nn (fun hu=>k430 p6 hu a2 a3)
   let p8:=fun hu=>k208 p7 hu
   k52 p5 p8 a1
  have k609:c 28 = 1 → c 11 ≠ 2 → c 1 ≠ 1 → c 31 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k208 hu a0
   let p1:=fun hu=>k430 hu p0 a3 a4
   let p2:=nn (fun hu=>k3 hu a2 p1)
   let p3:=fun hu=>k107 p2 hu
   let p4:=nn (fun hu=>k496 a0 hu)
   let p5:=fun hu=>k193 hu p4
   k17 p3 p5 a1
  have k610:c 33 = 0 → c 25 = 2 → c 42 = 1 → c 45 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k341 hu a2
   let p1:=nn (fun hu=>k606 hu a2 a3)
   let p2:=fun hu=>k306 hu p1
   let p3:=fun hu=>k82 a3 hu
   let p4:=fun hu=>k257 hu a3
   let p5:=fun hu=>k238 hu p1
   let p6:=fun hu=>k471 hu p0 p2 p3 p4 p5
   let p7:=fun hu=>k185 hu a1
   let p8:=fun hu=>k210 hu a0
   let p9:=fun hu=>k538 hu p7 p8
   let p10:=fun hu=>k327 hu a0
   let p11:=fun hu=>k62 a0 hu
   let p12:=fun hu=>k302 hu a2
   let p13:=nn (fun hu=>k48 hu p12 p2)
   let p14:=fun hu=>k298 p13 hu
   let p15:=fun hu=>k91 hu p1
   let p16:=fun hu=>k607 hu p14 p2 p15
   let p17:=nn (fun hu=>k608 hu p9 p10 p11 p16 p14 p6 p2 p0)
   let p18:=fun hu=>k160 p17 hu
   let p19:=nn (fun hu=>k30 p6 p18 hu)
   let p20:=fun hu=>k191 hu p19
   let p21:=fun hu=>k105 hu p17
   let p22:=fun hu=>k609 hu p20 p21 p10 p11
   let p23:=nn (fun hu=>k52 hu p22 p9)
   let p24:=nn (fun hu=>k558 hu p23)
   let p25:=fun hu=>k192 hu p24
   let p26:=fun hu=>k310 p23 hu
   let p27:=fun hu=>k394 hu
   let p28:=nn (fun hu=>k89 p26 p27 hu)
   let p29:=fun hu=>k175 hu p28
   k424 p19 p0 p25 p29
  have k611:c 31 = 0 → c 25 = 2 → c 42 = 1 → c 45 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k327 a0 hu
   let p1:=fun hu=>k295 a1 hu
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k338 p2 hu
   let p4:=fun hu=>k59 a0 hu
   let p5:=fun hu=>k330 a0 hu
   let p6:=fun hu=>k113 hu a0
   let p7:=fun hu=>k341 hu a2
   let p8:=nn (fun hu=>k606 hu a2 a3)
   let p9:=fun hu=>k306 hu p8
   let p10:=fun hu=>k82 a3 hu
   let p11:=fun hu=>k257 hu a3
   let p12:=fun hu=>k238 hu p8
   let p13:=fun hu=>k471 hu p7 p9 p10 p11 p12
   let p14:=fun hu=>k211 hu p2
   let p15:=fun hu=>k91 hu p8
   let p16:=fun hu=>k438 p6 p13 p14 p9 p1 hu p15
   let p17:=fun hu=>k478 hu p4 p1 p5 p16
   let p18:=fun hu=>k200 hu a1
   k493 p3 p17 p18 p11 p10 p16
  have k612:c 25 = 2 → c 42 = 1 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k341 hu a1
   let p1:=nn (fun hu=>k606 hu a1 a2)
   let p2:=fun hu=>k306 hu p1
   let p3:=fun hu=>k82 a2 hu
   let p4:=fun hu=>k257 hu a2
   let p5:=fun hu=>k238 hu p1
   let p6:=fun hu=>k471 hu p0 p2 p3 p4 p5
   let p7:=fun hu=>k611 hu a0 a1 a2
   let p8:=fun hu=>k302 hu a1
   let p9:=nn (fun hu=>k48 hu p8 p2)
   let p10:=fun hu=>k298 p9 hu
   let p11:=fun hu=>k91 hu p1
   let p12:=fun hu=>k607 hu p10 p2 p11
   let p13:=fun hu=>k579 hu
   let p14:=fun hu=>k432 hu p6 p7 p12 p2 p13
   let p15:=fun hu=>k610 hu a0 a1 a2
   let p16:=fun hu=>k295 a0 hu
   let p17:=nn (fun hu=>k61 p15 hu p16)
   let p18:=fun hu=>k211 hu p17
   let p19:=fun hu=>k430 hu p18 p7 p16
   let p20:=nn (fun hu=>k3 hu p14 p19)
   let p21:=fun hu=>k328 hu p17
   let p22:=nn (fun hu=>k58 p7 p21 hu)
   let p23:=fun hu=>k272 hu p22
   let p24:=nn (fun hu=>k431 p23 hu p6 p12 p2 p13)
   let p25:=fun hu=>k13 p24 hu
   let p26:=nn (fun hu=>k545 p20 p6 p0 hu p25)
   let p27:=fun hu=>k170 p26 hu
   let p28:=fun hu=>k609 hu p27 p14 p7 p16
   let p29:=fun hu=>k185 hu a0
   let p30:=fun hu=>k110 p20 hu
   let p31:=fun hu=>k538 hu p29 p30
   let p32:=nn (fun hu=>k52 hu p28 p31)
   let p33:=fun hu=>k394 hu
   let p34:=fun hu=>k175 p26 hu
   let p35:=nn (fun hu=>k89 hu p33 p34)
   k310 p32 p35
  have k613:c 33 ≠ 2 → c 31 ≠ 0 → c 33 ≠ 0 → c 53 ≠ 2 → c 18 ≠ 0 → c 27 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k579 hu
   let p1:=fun hu=>k432 hu a4 a1 a3 a5 p0
   let p2:=nn (fun hu=>k61 a2 hu a0)
   let p3:=fun hu=>k211 hu p2
   let p4:=fun hu=>k430 hu p3 a1 a0
   let p5:=nn (fun hu=>k3 hu p1 p4)
   let p6:=fun hu=>k328 hu p2
   let p7:=nn (fun hu=>k58 a1 p6 hu)
   let p8:=fun hu=>k272 hu p7
   let p9:=nn (fun hu=>k431 p8 hu a4 a3 a5 p0)
   let p10:=fun hu=>k13 p9 hu
   let p11:=nn (fun hu=>k545 p5 a4 a6 hu p10)
   let p12:=fun hu=>k170 p11 hu
   let p13:=fun hu=>k609 hu p12 p1 a1 a0
   let p14:=fun hu=>k110 p5 hu
   let p15:=nn (fun hu=>k23 p14 p3 hu)
   let p16:=fun hu=>k209 p15 hu
   let p17:=nn (fun hu=>k52 hu p13 p16)
   let p18:=fun hu=>k394 hu
   let p19:=fun hu=>k175 p11 hu
   let p20:=nn (fun hu=>k89 hu p18 p19)
   k310 p17 p20
  have k614:c 31 ≠ 0 → c 20 = 2 → c 33 ≠ 0 → c 37 ≠ 1 → c 53 ≠ 2 → c 57 = 2 → c 18 ≠ 0 → c 27 ≠ 2 → c 34 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k613 hu a0 a2 a4 a6 a7 a8)
   let p1:=nn (fun hu=>k400 p0 hu a5)
   let p2:=fun hu=>k346 hu p1
   let p3:=fun hu=>k329 hu p0
   let p4:=nn (fun hu=>k58 a0 hu p3)
   let p5:=fun hu=>k331 p4 hu
   let p6:=nn (fun hu=>k67 p2 p5 hu)
   let p7:=fun hu=>k284 hu p1
   let p8:=fun hu=>k197 hu a1
   let p9:=nn (fun hu=>k492 a1 a3 p7 p8 a9 hu)
   k354 p6 p9
  have k615:c 42 = 1 → c 45 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k257 hu a1
   let p1:=fun hu=>k234 hu a0
   let p2:=nn (fun hu=>k606 hu a0 a1)
   let p3:=fun hu=>k238 hu p2
   let p4:=nn (fun hu=>k28 hu p1 p3)
   let p5:=fun hu=>k239 p4 hu
   let p6:=fun hu=>k387 hu
   let p7:=fun hu=>k281 hu p2
   let p8:=nn (fun hu=>k42 p6 hu p7)
   let p9:=fun hu=>k282 p8 hu
   let p10:=nn (fun hu=>k96 p5 p9 hu)
   let p11:=fun hu=>k612 hu a0 a1
   let p12:=nn (fun hu=>k547 p10 p11 hu)
   let p13:=fun hu=>k196 p12 hu
   let p14:=nn (fun hu=>k35 p0 p13 hu)
   let p15:=fun hu=>k202 p12 hu
   let p16:=fun hu=>k206 hu p10
   let p17:=fun hu=>k82 a1 hu
   let p18:=fun hu=>k386 hu
   let p19:=fun hu=>k103 hu p10
   let p20:=nn (fun hu=>k2 p18 hu p19)
   let p21:=fun hu=>k99 p20 hu
   let p22:=nn (fun hu=>k45 hu p21 p11)
   let p23:=fun hu=>k293 p22 hu
   let p24:=fun hu=>k302 hu a0
   let p25:=fun hu=>k306 hu p2
   let p26:=nn (fun hu=>k48 hu p24 p25)
   let p27:=fun hu=>k298 p26 hu
   let p28:=fun hu=>k91 hu p2
   let p29:=fun hu=>k607 hu p27 p25 p28
   let p30:=fun hu=>k341 hu a0
   let p31:=fun hu=>k471 hu p30 p25 p17 p0 p3
   let p32:=nn (fun hu=>k614 hu p14 p23 p15 p29 p10 p31 p25 p30 p17)
   let p33:=fun hu=>k427 p32 p29 hu
   let p34:=nn (fun hu=>k492 p14 p15 hu p16 p17 p33)
   let p35:=fun hu=>k59 p32 hu
   let p36:=fun hu=>k284 p34 hu
   let p37:=fun hu=>k400 hu p36 p10
   let p38:=fun hu=>k330 p32 hu
   k478 p34 p35 p37 p38 p33
  have k616:c 12 = 1 → c 37 ≠ 2 → c 55 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k202 a0 hu
   let p1:=fun hu=>k22 a0 hu
   let p2:=fun hu=>k257 hu a3
   let p3:=fun hu=>k82 a3 hu
   let p4:=nn (fun hu=>k493 p0 hu p1 p2 p3 a2)
   let p5:=nn (fun hu=>k69 hu p0 a1)
   k284 p4 p5
  have k617:c 57 ≠ 2 → c 12 ≠ 1 → c 53 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k615 hu a3
   let p1:=fun hu=>k507 hu p0 a0 a2
   let p2:=nn (fun hu=>k549 a3 p1 p0 hu)
   k553 p2 p1 a0 a1
  have k618:c 31 = 0 → c 53 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k330 a0 hu
   let p1:=fun hu=>k579 hu
   let p2:=fun hu=>k427 a0 a1 hu
   let p3:=fun hu=>k460 hu p0 p2
   let p4:=nn (fun hu=>k72 p1 hu p3)
   let p5:=fun hu=>k350 hu p4
   let p6:=nn (fun hu=>k67 p0 p5 hu)
   let p7:=fun hu=>k59 a0 hu
   let p8:=fun hu=>k348 p6 hu
   let p9:=fun hu=>k616 hu p8 p2 a2
   let p10:=nn (fun hu=>k617 hu p9 a1 a2)
   let p11:=fun hu=>k206 hu p10
   let p12:=nn (fun hu=>k20 hu p9 p11)
   let p13:=fun hu=>k201 p12 hu
   let p14:=nn (fun hu=>k547 p10 hu p9)
   let p15:=fun hu=>k295 p14 hu
   k472 p6 p7 p13 p15
  have k619:c 30 ≠ 0 → c 34 ≠ 1 → c 18 ≠ 0 → c 31 = 1 → c 28 ≠ 2 → c 33 ≠ 2 → c 31 ≠ 0 → c 53 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k539 hu a4 a5 a0 a2 a1 a3 a7)
   let p1:=fun hu=>k138 p0 hu
   let p2:=nn (fun hu=>k52 p1 hu a4)
   let p3:=nn (fun hu=>k608 hu a4 a6 a5 a7 a0 a2 a8 a1)
   let p4:=fun hu=>k160 p3 hu
   let p5:=nn (fun hu=>k30 a2 p4 hu)
   let p6:=fun hu=>k191 hu p5
   let p7:=fun hu=>k114 hu a3
   k609 p2 p6 p7 a6 a5
  have k620:c 18 = 2 → c 1 ≠ 1 → c 28 ≠ 2 → c 12 ≠ 1 → c 53 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k376 hu a5
   let p1:=fun hu=>k615 hu a5
   let p2:=nn (fun hu=>k78 p0 p1 hu)
   let p3:=fun hu=>k263 hu a5
   let p4:=fun hu=>k191 hu a0
   let p5:=fun hu=>k618 hu a4 a5
   let p6:=nn (fun hu=>k617 hu a3 a4 a5)
   let p7:=nn (fun hu=>k547 p6 hu a3)
   let p8:=fun hu=>k295 p7 hu
   let p9:=fun hu=>k609 hu p4 a1 p5 p8
   let p10:=nn (fun hu=>k52 hu p9 a2)
   let p11:=fun hu=>k161 hu a0
   let p12:=fun hu=>k559 hu p10 p11 a1
   let p13:=nn (fun hu=>k37 p3 hu p12)
   let p14:=fun hu=>k261 p13 hu
   let p15:=nn (fun hu=>k558 hu p10)
   let p16:=fun hu=>k192 hu p15
   let p17:=fun hu=>k310 p10 hu
   let p18:=fun hu=>k394 hu
   let p19:=nn (fun hu=>k89 p17 p18 hu)
   let p20:=fun hu=>k175 hu p19
   let p21:=fun hu=>k579 hu
   k423 p2 p14 p5 p16 a4 p20 p21
  have k621:c 18 ≠ 0 → c 18 ≠ 2 → c 28 ≠ 2 → c 33 ≠ 2 → c 31 ≠ 0 → c 53 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k30 a0 hu a1)
   let p1:=fun hu=>k243 p0 hu
   let p2:=nn (fun hu=>k48 hu p1 a6)
   let p3:=fun hu=>k160 hu p0
   let p4:=fun hu=>k246 p0 hu
   let p5:=nn (fun hu=>k608 p3 a2 a4 a3 a5 hu a0 a6 p4)
   k298 p2 p5
  have k622:c 1 ≠ 1 → c 28 ≠ 2 → c 12 ≠ 1 → c 53 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k620 hu a0 a1 a2 a3 a4
   let p1:=nn (fun hu=>k617 hu a2 a3 a4)
   let p2:=nn (fun hu=>k547 p1 hu a2)
   let p3:=fun hu=>k295 p2 hu
   let p4:=fun hu=>k618 hu a3 a4
   let p5:=fun hu=>k376 hu a4
   let p6:=fun hu=>k615 hu a4
   let p7:=nn (fun hu=>k78 p5 p6 hu)
   let p8:=fun hu=>k303 hu p7
   let p9:=nn (fun hu=>k621 hu p0 a1 p3 p4 a3 p8)
   let p10:=fun hu=>k82 a4 hu
   let p11:=fun hu=>k257 hu a4
   let p12:=fun hu=>k235 hu p7
   let p13:=nn (fun hu=>k471 p9 hu p8 p10 p11 p12)
   let p14:=nn (fun hu=>k544 p13 p10 p11 p12 hu)
   let p15:=fun hu=>k170 p14 hu
   let p16:=fun hu=>k609 hu p15 a0 p4 p3
   let p17:=nn (fun hu=>k52 hu p16 a1)
   let p18:=fun hu=>k394 hu
   let p19:=fun hu=>k175 p14 hu
   let p20:=nn (fun hu=>k89 hu p18 p19)
   k310 p17 p20
  have k623:c 1 = 1 → c 53 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k618 hu a1 a2
   let p1:=fun hu=>k114 a0 hu
   let p2:=nn (fun hu=>k58 p0 p1 hu)
   let p3:=fun hu=>k272 hu p2
   let p4:=fun hu=>k105 a0 hu
   let p5:=fun hu=>k376 hu a2
   let p6:=fun hu=>k615 hu a2
   let p7:=nn (fun hu=>k78 p5 p6 hu)
   let p8:=fun hu=>k303 hu p7
   let p9:=fun hu=>k579 hu
   let p10:=nn (fun hu=>k431 p3 p4 hu a1 p8 p9)
   let p11:=fun hu=>k189 hu p10
   let p12:=fun hu=>k108 a0 hu
   let p13:=fun hu=>k82 a2 hu
   let p14:=fun hu=>k257 hu a2
   let p15:=fun hu=>k235 hu p7
   let p16:=nn (fun hu=>k471 p10 hu p8 p13 p14 p15)
   let p17:=nn (fun hu=>k544 p16 p13 p14 p15 hu)
   let p18:=fun hu=>k170 p17 hu
   k17 p11 p12 p18
  have k624:c 12 ≠ 1 → c 53 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k623 hu a1 a2
   let p1:=nn (fun hu=>k622 p0 hu a0 a1 a2)
   let p2:=nn (fun hu=>k617 hu a0 a1 a2)
   let p3:=nn (fun hu=>k547 p2 hu a0)
   let p4:=fun hu=>k185 hu p3
   let p5:=nn (fun hu=>k538 p1 p4 hu)
   let p6:=fun hu=>k110 hu p5
   let p7:=fun hu=>k24 p5 hu
   let p8:=fun hu=>k618 hu a1 a2
   let p9:=fun hu=>k295 p3 hu
   let p10:=fun hu=>k430 hu p7 p8 p9
   k3 p6 p0 p10
  have k625:c 13 = 0 → c 33 ≠ 2 → c 1 ≠ 1 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 hu a0
   let p1:=fun hu=>k24 a0 hu
   let p2:=fun hu=>k430 hu p1 a3 a1
   k3 p0 a2 p2
  have k626:c 33 ≠ 2 → c 28 = 2 → c 25 ≠ 1 → c 1 ≠ 1 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k625 hu a0 a3 a4
   let p1:=fun hu=>k209 hu a1
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k211 p2 hu
   let p4:=nn (fun hu=>k61 hu p3 a0)
   let p5:=fun hu=>k293 hu p4
   let p6:=nn (fun hu=>k538 a1 hu p0)
   let p7:=fun hu=>k185 p6 hu
   k45 p5 a2 p7
  have k627:c 33 = 2 → c 53 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k624 hu a1 a2)
   let p1:=fun hu=>k202 p0 hu
   let p2:=fun hu=>k339 a0 hu
   let p3:=nn (fun hu=>k69 hu p1 p2)
   let p4:=fun hu=>k346 hu p3
   let p5:=fun hu=>k618 hu a1 a2
   let p6:=fun hu=>k329 hu a0
   let p7:=nn (fun hu=>k58 p5 hu p6)
   let p8:=fun hu=>k331 p7 hu
   let p9:=nn (fun hu=>k616 p0 p2 hu a2)
   let p10:=fun hu=>k354 hu p9
   k67 p4 p8 p10
  have k628:c 28 = 0 → c 53 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k376 hu a2
   let p1:=fun hu=>k615 hu a2
   let p2:=nn (fun hu=>k78 p0 p1 hu)
   let p3:=fun hu=>k618 hu a1 a2
   let p4:=nn (fun hu=>k558 hu a0)
   let p5:=fun hu=>k192 hu p4
   let p6:=fun hu=>k310 a0 hu
   let p7:=fun hu=>k394 hu
   let p8:=nn (fun hu=>k89 p6 p7 hu)
   let p9:=fun hu=>k175 hu p8
   let p10:=fun hu=>k579 hu
   let p11:=nn (fun hu=>k423 p2 hu p3 p5 a1 p9 p10)
   let p12:=fun hu=>k82 a2 hu
   let p13:=fun hu=>k257 hu a2
   let p14:=fun hu=>k235 hu p2
   k544 p11 p12 p13 p14 p9
  have k629:c 53 ≠ 2 → c 45 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k376 hu a1
   let p1:=fun hu=>k615 hu a1
   let p2:=nn (fun hu=>k78 p0 p1 hu)
   let p3:=fun hu=>k618 hu a0 a1
   let p4:=fun hu=>k628 hu a0 a1
   let p5:=fun hu=>k627 hu a0 a1
   let p6:=nn (fun hu=>k624 hu a0 a1)
   let p7:=fun hu=>k199 p6 hu
   let p8:=fun hu=>k623 hu a0 a1
   let p9:=fun hu=>k626 p5 hu p7 p8 p3
   let p10:=nn (fun hu=>k52 p4 hu p9)
   let p11:=nn (fun hu=>k609 p10 hu p8 p3 p5)
   let p12:=fun hu=>k18 hu p11
   let p13:=fun hu=>k170 hu p11
   let p14:=fun hu=>k579 hu
   let p15:=nn (fun hu=>k423 p2 hu p3 p12 a0 p13 p14)
   let p16:=fun hu=>k82 a1 hu
   let p17:=fun hu=>k257 hu a1
   let p18:=fun hu=>k235 hu p2
   k544 p15 p16 p17 p18 p13
  have k630:c 11 ≠ 0 → c 8 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k629 hu a2)
   let p1:=fun hu=>k82 a2 hu
   let p2:=fun hu=>k376 hu a2
   let p3:=fun hu=>k615 hu a2
   let p4:=nn (fun hu=>k78 p2 p3 hu)
   let p5:=fun hu=>k303 hu p4
   let p6:=fun hu=>k235 hu p4
   let p7:=fun hu=>k257 hu a2
   let p8:=fun hu=>k562 p1 p5 hu a1 p6 p7
   let p9:=fun hu=>k544 hu p1 p7 p6 a1
   let p10:=fun hu=>k424 hu p9 a0 a1
   let p11:=nn (fun hu=>k30 p8 hu p10)
   let p12:=fun hu=>k243 p11 hu
   let p13:=nn (fun hu=>k48 hu p12 p5)
   let p14:=fun hu=>k298 p13 hu
   let p15:=nn (fun hu=>k607 p0 p14 p5 hu)
   let p16:=fun hu=>k91 p15 hu
   let p17:=fun hu=>k237 hu p15
   let p18:=fun hu=>k604 hu p16 p17
   let p19:=fun hu=>k598 hu p18 p17 p7
   let p20:=fun hu=>k531 hu p18 p19
   let p21:=fun hu=>k605 hu p20 p19 p0 p7
   let p22:=fun hu=>k552 hu p20 p21
   let p23:=fun hu=>k555 hu p20 p21
   let p24:=fun hu=>k342 hu p4
   let p25:=nn (fun hu=>k64 hu p9 p24)
   let p26:=fun hu=>k171 hu p25
   let p27:=nn (fun hu=>k14 p26 hu a1)
   let p28:=fun hu=>k169 p27 hu
   let p29:=fun hu=>k582 hu p22 p23 p28
   let p30:=fun hu=>k597 hu p18 p21 p22 p0 p17 p7
   let p31:=nn (fun hu=>k17 a0 p28 hu)
   let p32:=fun hu=>k109 hu p31
   k3 p29 p30 p32
  have k631:c 17 ≠ 0 → c 57 ≠ 2 → c 12 ≠ 1 → c 45 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k615 hu a3
   let p1:=fun hu=>k553 hu a0 a1 a2
   k549 a3 a0 p0 p1
  have k632:c 12 ≠ 1 → c 52 ≠ 1 → c 25 ≠ 2 → c 45 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k547 hu a2 a0
   let p2:=nn (fun hu=>k631 hu p1 a0 a3)
   let p3:=fun hu=>k239 p2 hu
   let p4:=nn (fun hu=>k96 p3 hu p1)
   let p5:=fun hu=>k282 hu p4
   let p6:=fun hu=>k236 p2 hu
   let p7:=nn (fun hu=>k90 p6 a1 hu)
   let p8:=fun hu=>k281 hu p7
   k42 p0 p5 p8
  have k633:c 1 ≠ 1 → c 28 = 1 → c 1 ≠ 0 → c 11 ≠ 2 → c 31 ≠ 0 → c 45 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k3 a2 a0 hu)
   let p1:=fun hu=>k115 p0 hu
   let p2:=nn (fun hu=>k58 a4 hu p1)
   let p3:=fun hu=>k271 hu p2
   let p4:=nn (fun hu=>k629 hu a5)
   let p5:=fun hu=>k278 hu p4
   let p6:=nn (fun hu=>k39 hu p3 p5)
   let p7:=fun hu=>k162 hu p6
   let p8:=fun hu=>k106 p0 hu
   let p9:=nn (fun hu=>k11 p7 hu p8)
   let p10:=fun hu=>k166 p9 hu
   let p11:=fun hu=>k326 hu p4
   let p12:=nn (fun hu=>k55 hu p10 p11)
   let p13:=fun hu=>k298 hu p12
   let p14:=fun hu=>k376 hu a5
   let p15:=fun hu=>k615 hu a5
   let p16:=nn (fun hu=>k78 p14 p15 hu)
   let p17:=fun hu=>k303 hu p16
   let p18:=nn (fun hu=>k48 p13 hu p17)
   let p19:=fun hu=>k305 p18 hu
   let p20:=fun hu=>k208 hu a1
   let p21:=nn (fun hu=>k430 p0 p20 a4 hu)
   let p22:=fun hu=>k295 hu p21
   let p23:=nn (fun hu=>k632 hu p19 p22 a5)
   let p24:=fun hu=>k202 p23 hu
   let p25:=fun hu=>k339 p21 hu
   let p26:=nn (fun hu=>k69 hu p24 p25)
   let p27:=fun hu=>k346 hu p26
   let p28:=fun hu=>k331 p2 hu
   let p29:=nn (fun hu=>k616 p23 p25 hu a5)
   let p30:=fun hu=>k354 hu p29
   k67 p27 p28 p30
  have k634:c 27 = 1 → c 7 ≠ 1 → c 18 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a3)
   let p2:=fun hu=>k165 hu p1
   let p3:=fun hu=>k243 hu a0
   let p4:=nn (fun hu=>k30 a2 p3 hu)
   let p5:=fun hu=>k161 hu p4
   k11 p2 a1 p5
  have k635:c 8 ≠ 2 → c 28 ≠ 2 → c 31 ≠ 0 → c 45 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k630 hu a0 a3)
   let p1:=fun hu=>k192 p0 hu
   let p2:=fun hu=>k558 p1 hu
   let p3:=nn (fun hu=>k52 p2 hu a1)
   let p4:=fun hu=>k107 hu p0
   let p5:=fun hu=>k18 p0 hu
   let p6:=nn (fun hu=>k633 hu p3 p4 p5 a2 a3)
   let p7:=nn (fun hu=>k629 hu a3)
   let p8:=fun hu=>k105 p6 hu
   let p9:=fun hu=>k189 p0 hu
   let p10:=fun hu=>k326 hu p7
   let p11:=fun hu=>k634 hu p8 p9 p10
   let p12:=fun hu=>k376 hu a3
   let p13:=fun hu=>k615 hu a3
   let p14:=nn (fun hu=>k78 p12 p13 hu)
   let p15:=fun hu=>k303 hu p14
   let p16:=nn (fun hu=>k48 hu p11 p15)
   let p17:=fun hu=>k298 p16 hu
   let p18:=nn (fun hu=>k607 p7 p17 p15 hu)
   let p19:=fun hu=>k91 p18 hu
   let p20:=fun hu=>k237 hu p18
   let p21:=fun hu=>k604 hu p19 p20
   let p22:=fun hu=>k257 hu a3
   let p23:=fun hu=>k598 hu p21 p20 p22
   let p24:=fun hu=>k531 hu p21 p23
   let p25:=fun hu=>k605 hu p24 p23 p7 p22
   let p26:=fun hu=>k114 p6 hu
   let p27:=nn (fun hu=>k58 a2 p26 hu)
   let p28:=fun hu=>k329 p27 hu
   let p29:=nn (fun hu=>k61 hu p25 p28)
   let p30:=fun hu=>k337 p29 hu
   let p31:=fun hu=>k552 hu p24 p25
   k595 p6 p30 p25 p31 p7
  have k636:c 28 ≠ 2 → c 31 ≠ 0 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k394 hu
   let p1:=nn (fun hu=>k635 hu a0 a1 a2)
   let p2:=fun hu=>k175 p1 hu
   let p3:=nn (fun hu=>k89 hu p0 p2)
   let p4:=fun hu=>k310 hu p3
   let p5:=nn (fun hu=>k52 p4 hu a0)
   let p6:=nn (fun hu=>k496 p5 hu)
   let p7:=fun hu=>k193 hu p6
   let p8:=fun hu=>k170 p1 hu
   let p9:=nn (fun hu=>k17 hu p7 p8)
   let p10:=fun hu=>k107 hu p9
   let p11:=nn (fun hu=>k633 hu p5 p10 p8 a1 a2)
   let p12:=nn (fun hu=>k629 hu a2)
   let p13:=fun hu=>k105 p11 hu
   let p14:=fun hu=>k189 p9 hu
   let p15:=fun hu=>k326 hu p12
   let p16:=fun hu=>k634 hu p13 p14 p15
   let p17:=fun hu=>k376 hu a2
   let p18:=fun hu=>k615 hu a2
   let p19:=nn (fun hu=>k78 p17 p18 hu)
   let p20:=fun hu=>k303 hu p19
   let p21:=nn (fun hu=>k48 hu p16 p20)
   let p22:=fun hu=>k298 p21 hu
   let p23:=nn (fun hu=>k607 p12 p22 p20 hu)
   let p24:=fun hu=>k91 p23 hu
   let p25:=fun hu=>k237 hu p23
   let p26:=fun hu=>k604 hu p24 p25
   let p27:=fun hu=>k257 hu a2
   let p28:=fun hu=>k598 hu p26 p25 p27
   let p29:=fun hu=>k531 hu p26 p28
   let p30:=fun hu=>k605 hu p29 p28 p12 p27
   let p31:=fun hu=>k114 p11 hu
   let p32:=nn (fun hu=>k58 a1 p31 hu)
   let p33:=fun hu=>k329 p32 hu
   let p34:=nn (fun hu=>k61 hu p30 p33)
   let p35:=fun hu=>k337 p34 hu
   let p36:=fun hu=>k552 hu p29 p30
   k595 p11 p35 p30 p36 p12
  have k637:c 27 = 0 → c 28 = 2 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k629 hu a2)
   let p2:=fun hu=>k298 a0 hu
   let p3:=fun hu=>k50 a0 hu
   let p4:=nn (fun hu=>k607 p1 p2 p3 hu)
   let p5:=fun hu=>k91 p4 hu
   let p6:=fun hu=>k237 hu p4
   let p7:=fun hu=>k604 hu p5 p6
   let p8:=fun hu=>k257 hu a2
   let p9:=fun hu=>k598 hu p7 p6 p8
   let p10:=fun hu=>k531 hu p7 p9
   let p11:=fun hu=>k605 hu p10 p9 p1 p8
   let p12:=fun hu=>k209 hu a1
   let p13:=fun hu=>k597 hu p7 p11 p12 p1 p6 p8
   let p14:=fun hu=>k326 hu p1
   let p15:=nn (fun hu=>k55 p2 hu p14)
   let p16:=fun hu=>k166 hu p15
   let p17:=fun hu=>k601 hu p9 p16 p11 p1 p8
   let p18:=nn (fun hu=>k3 hu p13 p17)
   let p19:=fun hu=>k53 hu a1
   let p20:=nn (fun hu=>k582 p18 p12 p19 hu)
   let p21:=fun hu=>k190 p20 hu
   let p22:=fun hu=>k104 p18 hu
   let p23:=nn (fun hu=>k11 p22 p16 hu)
   let p24:=fun hu=>k161 p23 hu
   k30 p0 p21 p24
  have k638:c 12 = 1 → c 1 ≠ 1 → c 31 ≠ 0 → c 45 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k202 a0 hu
   let p1:=nn (fun hu=>k636 hu a2 a3)
   let p2:=fun hu=>k199 a0 hu
   let p3:=nn (fun hu=>k626 hu p1 p2 a1 a2)
   let p4:=fun hu=>k339 p3 hu
   let p5:=nn (fun hu=>k69 hu p0 p4)
   let p6:=fun hu=>k346 hu p5
   let p7:=fun hu=>k329 hu p3
   let p8:=nn (fun hu=>k58 a2 hu p7)
   let p9:=fun hu=>k331 p8 hu
   let p10:=nn (fun hu=>k616 a0 p4 hu a3)
   let p11:=fun hu=>k354 hu p10
   k67 p6 p9 p11
  have k639:c 1 ≠ 1 → c 31 ≠ 0 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k636 hu a1 a2)
   let p1:=fun hu=>k638 hu a0 a1 a2
   let p2:=fun hu=>k637 hu p0 a2
   let p3:=fun hu=>k376 hu a2
   let p4:=fun hu=>k615 hu a2
   let p5:=nn (fun hu=>k78 p3 p4 hu)
   let p6:=fun hu=>k303 hu p5
   let p7:=nn (fun hu=>k48 p2 hu p6)
   let p8:=fun hu=>k305 p7 hu
   let p9:=nn (fun hu=>k632 p1 p8 hu a2)
   let p10:=fun hu=>k185 hu p9
   let p11:=nn (fun hu=>k538 p0 p10 hu)
   let p12:=fun hu=>k295 p9 hu
   k625 p11 p12 a0 a1
  have k640:c 31 ≠ 0 → c 45 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k636 hu a0 a1)
   let p1:=fun hu=>k637 hu p0 a1
   let p2:=fun hu=>k376 hu a1
   let p3:=fun hu=>k615 hu a1
   let p4:=nn (fun hu=>k78 p2 p3 hu)
   let p5:=fun hu=>k303 hu p4
   let p6:=nn (fun hu=>k48 p1 hu p5)
   let p7:=nn (fun hu=>k639 hu a0 a1)
   let p8:=fun hu=>k105 p7 hu
   let p9:=nn (fun hu=>k629 hu a1)
   let p10:=fun hu=>k326 hu p9
   let p11:=nn (fun hu=>k634 p6 p8 hu p10)
   let p12:=fun hu=>k82 a1 hu
   let p13:=fun hu=>k257 hu a1
   let p14:=fun hu=>k235 hu p4
   let p15:=nn (fun hu=>k471 p11 hu p5 p12 p13 p14)
   let p16:=nn (fun hu=>k544 p15 p12 p13 p14 hu)
   let p17:=fun hu=>k189 hu p11
   let p18:=fun hu=>k108 p7 hu
   let p19:=nn (fun hu=>k17 p17 p18 hu)
   k170 p16 p19
  have k641:c 18 = 0 → c 11 ≠ 1 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k189 hu a0
   let p1:=nn (fun hu=>k630 p0 hu a2)
   let p2:=nn (fun hu=>k17 p0 a1 hu)
   k170 p1 p2
  have k642:c 1 = 1 → c 45 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k629 hu a1)
   let p1:=fun hu=>k105 a0 hu
   let p2:=fun hu=>k108 a0 hu
   let p3:=fun hu=>k641 hu p2 a1
   let p4:=fun hu=>k326 hu p0
   let p5:=fun hu=>k634 hu p1 p3 p4
   let p6:=fun hu=>k376 hu a1
   let p7:=fun hu=>k615 hu a1
   let p8:=nn (fun hu=>k78 p6 p7 hu)
   let p9:=fun hu=>k303 hu p8
   let p10:=nn (fun hu=>k48 hu p5 p9)
   let p11:=fun hu=>k298 p10 hu
   let p12:=nn (fun hu=>k607 p0 p11 p9 hu)
   let p13:=fun hu=>k91 p12 hu
   let p14:=fun hu=>k237 hu p12
   let p15:=fun hu=>k604 hu p13 p14
   let p16:=fun hu=>k257 hu a1
   let p17:=fun hu=>k598 hu p15 p14 p16
   let p18:=fun hu=>k531 hu p15 p17
   let p19:=fun hu=>k605 hu p18 p17 p0 p16
   let p20:=nn (fun hu=>k640 hu a1)
   let p21:=fun hu=>k327 p20 hu
   let p22:=nn (fun hu=>k61 p21 p19 hu)
   let p23:=fun hu=>k212 hu p22
   k597 a0 p15 p19 p23 p0 p14 p16
  have k643:c 45 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k640 hu a0)
   let p1:=fun hu=>k113 hu p0
   let p2:=fun hu=>k642 hu a0
   let p3:=nn (fun hu=>k3 p1 p2 hu)
   let p4:=nn (fun hu=>k629 hu a0)
   let p5:=fun hu=>k270 hu p0
   let p6:=fun hu=>k278 hu p4
   let p7:=nn (fun hu=>k39 p5 hu p6)
   let p8:=fun hu=>k163 hu p7
   let p9:=fun hu=>k106 p3 hu
   let p10:=nn (fun hu=>k11 hu p8 p9)
   let p11:=fun hu=>k165 p10 hu
   let p12:=fun hu=>k376 hu a0
   let p13:=fun hu=>k615 hu a0
   let p14:=nn (fun hu=>k78 p12 p13 hu)
   let p15:=fun hu=>k303 hu p14
   let p16:=nn (fun hu=>k607 p4 p11 p15 hu)
   let p17:=fun hu=>k91 p16 hu
   let p18:=fun hu=>k237 hu p16
   let p19:=fun hu=>k604 hu p17 p18
   let p20:=fun hu=>k257 hu a0
   let p21:=fun hu=>k598 hu p19 p18 p20
   let p22:=nn (fun hu=>k601 p3 p21 p8 hu p4 p20)
   let p23:=nn (fun hu=>k605 p22 hu p21 p4 p20)
   k531 p23 p19 p21
  have k644:c 53 = 2 → c 25 ≠ 2 → c 12 ≠ 1 → c 11 ≠ 1 → c 20 ≠ 0 → c 7 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k605 hu a1 a2 a0 a4
   let p1:=fun hu=>k552 hu a1 p0
   let p2:=fun hu=>k555 hu a1 p0
   let p3:=fun hu=>k582 hu p1 p2 a3
   let p4:=fun hu=>k601 hu a2 a5 p0 a0 a4
   k3 p3 a6 p4
  have k645:c 25 ≠ 2 → c 12 ≠ 1 → c 11 ≠ 1 → c 20 ≠ 0 → c 7 ≠ 1 → c 27 = 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k644 hu a0 a1 a2 a3 a4 a6
   let p2:=nn (fun hu=>k511 a5 hu p1)
   let p3:=fun hu=>k281 hu p2
   let p4:=nn (fun hu=>k42 p0 hu p3)
   let p5:=fun hu=>k282 p4 hu
   let p6:=fun hu=>k547 hu a0 a1
   let p7:=nn (fun hu=>k96 hu p5 p6)
   let p8:=fun hu=>k239 hu p7
   let p9:=fun hu=>k238 hu p2
   let p10:=nn (fun hu=>k28 p8 hu p9)
   let p11:=fun hu=>k553 hu p8 p6 a1
   let p12:=nn (fun hu=>k35 a3 hu p11)
   k231 p10 p12
  have k646:c 33 = 0 → c 28 ≠ 0 → c 11 ≠ 2 → c 33 ≠ 2 → c 10 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k327 hu a0
   let p1:=fun hu=>k609 hu a2 a5 p0 a3
   let p2:=fun hu=>k210 hu a0
   let p3:=fun hu=>k538 hu a4 p2
   k52 a1 p1 p3
  have k647:c 12 ≠ 1 → c 11 ≠ 1 → c 20 ≠ 0 → c 7 ≠ 1 → c 27 = 0 → c 27 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k242 hu a4
   let p1:=fun hu=>k298 a4 hu
   let p2:=fun hu=>k387 hu
   let p3:=nn (fun hu=>k645 hu a0 a1 a2 a3 a4 a6)
   let p4:=nn (fun hu=>k531 p3 hu a0)
   let p5:=fun hu=>k283 hu p4
   let p6:=nn (fun hu=>k42 p2 hu p5)
   let p7:=fun hu=>k280 p6 hu
   let p8:=fun hu=>k607 hu p1 a5 p7
   let p9:=fun hu=>k579 hu
   let p10:=nn (fun hu=>k431 hu a3 p0 p8 a5 p9)
   let p11:=fun hu=>k164 hu p10
   let p12:=nn (fun hu=>k11 hu a3 p11)
   let p13:=fun hu=>k104 hu p12
   let p14:=nn (fun hu=>k3 p13 a6 hu)
   let p15:=fun hu=>k109 p14 hu
   let p16:=nn (fun hu=>k17 hu a1 p15)
   let p17:=fun hu=>k192 p16 hu
   let p18:=fun hu=>k558 p17 hu
   let p19:=fun hu=>k295 p3 hu
   let p20:=fun hu=>k185 hu p3
   let p21:=fun hu=>k646 hu p18 p15 p19 p20 a6
   let p22:=nn (fun hu=>k61 p21 hu p19)
   let p23:=fun hu=>k211 hu p22
   let p24:=nn (fun hu=>k430 p14 p23 hu p19)
   let p25:=fun hu=>k275 p10 hu
   let p26:=nn (fun hu=>k72 p9 hu p25)
   let p27:=fun hu=>k350 hu p26
   let p28:=fun hu=>k328 hu p22
   let p29:=fun hu=>k200 hu p3
   let p30:=nn (fun hu=>k20 hu a0 p29)
   let p31:=fun hu=>k201 p30 hu
   let p32:=fun hu=>k472 hu p28 p31 p19
   let p33:=nn (fun hu=>k67 hu p27 p32)
   k330 p24 p33
  have k648:c 53 ≠ 2 → c 8 ≠ 0 → c 36 ≠ 0 → c 22 ≠ 0 → c 1 ≠ 0 → c 33 = 1 → c 33 ≠ 2 → c 20 = 2 → c 7 ≠ 1 → c 30 ≠ 0 → c 18 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k338 a5 hu
   let p1:=fun hu=>k328 hu a5
   let p2:=fun hu=>k211 hu a5
   let p3:=fun hu=>k436 a0 a4 a10 p2 a11 a6 hu
   let p4:=fun hu=>k478 hu p1 a6 a2 p3
   let p5:=fun hu=>k197 hu a7
   let p6:=nn (fun hu=>k492 a7 p0 p4 p5 hu p3)
   let p7:=fun hu=>k377 hu p6
   let p8:=fun hu=>k629 a0 hu
   let p9:=fun hu=>k256 a7 hu
   let p10:=nn (fun hu=>k43 p4 hu p9)
   let p11:=fun hu=>k291 p10 hu
   let p12:=nn (fun hu=>k94 hu p11 p3)
   let p13:=fun hu=>k216 hu p12
   let p14:=fun hu=>k388 hu
   let p15:=nn (fun hu=>k25 p13 p14 hu)
   let p16:=fun hu=>k215 p15 hu
   let p17:=fun hu=>k502 hu p8 p16
   let p18:=fun hu=>k482 hu a1 p17
   let p19:=fun hu=>k490 hu a9 a0
   k486 p7 p8 a0 a3 p18 a8 p19 p17
  have k649:c 52 = 1 → c 12 = 1 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k237 hu a0
   let p1:=nn (fun hu=>k598 a1 hu p0 a2)
   let p2:=fun hu=>k91 a0 hu
   k604 p1 p2 p0
  have k650:c 25 = 2 → c 28 ≠ 0 → c 8 ≠ 0 → c 53 ≠ 2 → c 20 = 2 → c 7 ≠ 1 → c 30 ≠ 0 → c 18 ≠ 0 → c 27 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k579 hu
   let p1:=nn (fun hu=>k431 hu a5 a7 a3 a8 p0)
   let p2:=fun hu=>k164 hu p1
   let p3:=nn (fun hu=>k11 hu a5 p2)
   let p4:=fun hu=>k104 hu p3
   let p5:=nn (fun hu=>k3 p4 a9 hu)
   let p6:=fun hu=>k109 p5 hu
   let p7:=fun hu=>k295 a0 hu
   let p8:=fun hu=>k185 hu a0
   let p9:=fun hu=>k646 hu a1 p6 p7 p8 a9
   let p10:=nn (fun hu=>k61 p9 hu p7)
   let p11:=fun hu=>k211 hu p10
   let p12:=nn (fun hu=>k430 p5 p11 hu p7)
   let p13:=fun hu=>k41 hu p1
   let p14:=nn (fun hu=>k648 a3 a2 hu p13 p4 p10 p7 a4 a5 a6 a7 a8)
   k330 p12 p14
  have k651:c 33 = 1 → c 8 ≠ 0 → c 1 = 2 → c 53 ≠ 2 → c 20 = 2 → c 7 ≠ 1 → c 30 ≠ 0 → c 18 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k211 hu a0
   let p1:=fun hu=>k63 a0 hu
   let p2:=nn (fun hu=>k430 a2 p0 hu p1)
   let p3:=fun hu=>k330 p2 hu
   let p4:=fun hu=>k106 a2 hu
   let p5:=nn (fun hu=>k11 hu a5 p4)
   let p6:=fun hu=>k162 p5 hu
   let p7:=fun hu=>k5 hu a2
   k648 a3 a1 p3 p6 p7 a0 p1 a4 a5 a6 a7 a8
  have k652:c 11 ≠ 1 → c 20 ≠ 0 → c 7 ≠ 1 → c 27 = 0 → c 27 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k643 hu
   let p1:=nn (fun hu=>k647 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k196 p1 hu
   let p3:=nn (fun hu=>k35 a1 p2 hu)
   let p4:=fun hu=>k259 p3 hu
   let p5:=nn (fun hu=>k81 p0 hu p4)
   let p6:=fun hu=>k377 hu p5
   let p7:=fun hu=>k298 a3 hu
   let p8:=fun hu=>k649 hu p1 a1
   let p9:=fun hu=>k607 hu p7 a4 p8
   let p10:=fun hu=>k242 hu a3
   let p11:=fun hu=>k579 hu
   let p12:=nn (fun hu=>k431 hu a2 p10 p9 a4 p11)
   let p13:=fun hu=>k41 hu p12
   let p14:=fun hu=>k164 hu p12
   let p15:=nn (fun hu=>k11 hu a2 p14)
   let p16:=fun hu=>k104 hu p15
   let p17:=nn (fun hu=>k3 p16 a5 hu)
   let p18:=fun hu=>k109 p17 hu
   let p19:=nn (fun hu=>k17 hu a0 p18)
   let p20:=fun hu=>k168 hu p19
   let p21:=fun hu=>k202 p1 hu
   let p22:=fun hu=>k199 p1 hu
   let p23:=fun hu=>k192 p19 hu
   let p24:=fun hu=>k558 p23 hu
   let p25:=fun hu=>k650 hu p24 p20 p9 p3 a2 p7 p10 a4 a5
   let p26:=nn (fun hu=>k45 hu p22 p25)
   let p27:=fun hu=>k293 p26 hu
   let p28:=fun hu=>k651 hu p20 p17 p9 p3 a2 p7 p10 a4
   let p29:=nn (fun hu=>k61 p27 p28 hu)
   let p30:=fun hu=>k339 p29 hu
   let p31:=nn (fun hu=>k69 hu p21 p30)
   let p32:=fun hu=>k284 hu p31
   let p33:=fun hu=>k256 p3 hu
   let p34:=nn (fun hu=>k43 p32 hu p33)
   let p35:=fun hu=>k291 p34 hu
   let p36:=fun hu=>k346 hu p31
   let p37:=fun hu=>k275 p12 hu
   let p38:=nn (fun hu=>k72 p11 hu p37)
   let p39:=fun hu=>k350 hu p38
   let p40:=nn (fun hu=>k67 p36 p39 hu)
   let p41:=fun hu=>k354 p40 hu
   let p42:=nn (fun hu=>k94 hu p35 p41)
   let p43:=fun hu=>k216 hu p42
   let p44:=fun hu=>k388 hu
   let p45:=nn (fun hu=>k25 p43 p44 hu)
   let p46:=fun hu=>k215 p45 hu
   let p47:=fun hu=>k502 hu p0 p46
   let p48:=fun hu=>k482 hu p20 p47
   k486 p6 p0 p9 p13 p48 a2 p8 p47
  have k653:c 20 = 2 → c 55 ≠ 2 → c 21 ≠ 0 → c 33 = 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k629 a4 hu
   let p1:=fun hu=>k259 a0 hu
   let p2:=nn (fun hu=>k81 p0 hu p1)
   let p3:=fun hu=>k377 hu p2
   let p4:=fun hu=>k388 hu
   let p5:=fun hu=>k264 hu p2
   let p6:=nn (fun hu=>k37 a2 p5 hu)
   let p7:=nn (fun hu=>k502 p6 p0 hu)
   let p8:=fun hu=>k215 hu p7
   let p9:=nn (fun hu=>k25 hu p4 p8)
   let p10:=fun hu=>k216 p9 hu
   let p11:=nn (fun hu=>k94 p10 hu a1)
   let p12:=fun hu=>k291 hu p11
   let p13:=fun hu=>k256 a0 hu
   let p14:=nn (fun hu=>k43 hu p12 p13)
   let p15:=fun hu=>k284 p14 hu
   let p16:=fun hu=>k400 a3 p15 hu
   let p17:=fun hu=>k507 hu p3 p16 a4
   let p18:=nn (fun hu=>k553 a0 p17 p16 hu)
   let p19:=fun hu=>k339 a3 hu
   let p20:=nn (fun hu=>k69 p15 hu p19)
   k202 p18 p20
  have k654:c 20 = 1 → c 25 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k231 hu a0
   let p1:=fun hu=>k238 hu a2
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k239 p2 hu
   let p4:=fun hu=>k387 hu
   let p5:=fun hu=>k281 hu a2
   let p6:=nn (fun hu=>k42 p4 hu p5)
   let p7:=fun hu=>k282 p6 hu
   let p8:=fun hu=>k196 hu a0
   let p9:=fun hu=>k547 hu a1 p8
   k96 p3 p7 p9
  have k655:c 33 = 2 → c 36 ≠ 1 → c 52 = 2 → c 53 ≠ 2 → c 28 ≠ 1 → c 8 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k295 hu a0
   let p1:=fun hu=>k654 hu p0 a2
   let p2:=nn (fun hu=>k35 a6 p1 hu)
   let p3:=fun hu=>k629 a3 hu
   let p4:=fun hu=>k259 p2 hu
   let p5:=nn (fun hu=>k81 p3 hu p4)
   let p6:=fun hu=>k377 hu p5
   let p7:=fun hu=>k395 hu
   let p8:=fun hu=>k394 hu
   let p9:=fun hu=>k500 hu a0
   let p10:=nn (fun hu=>k52 p9 a4 hu)
   let p11:=fun hu=>k311 p10 hu
   let p12:=nn (fun hu=>k89 hu p8 p11)
   let p13:=fun hu=>k174 hu p12
   let p14:=nn (fun hu=>k14 p13 a5 hu)
   let p15:=fun hu=>k177 p14 hu
   let p16:=nn (fun hu=>k93 hu p7 p15)
   let p17:=fun hu=>k266 hu p16
   let p18:=nn (fun hu=>k653 p2 hu p17 a0 a3)
   let p19:=fun hu=>k354 hu p18
   let p20:=nn (fun hu=>k67 hu a1 p19)
   let p21:=fun hu=>k346 p20 hu
   let p22:=fun hu=>k400 a0 p21 hu
   let p23:=fun hu=>k507 hu p6 p22 a3
   let p24:=nn (fun hu=>k553 p2 p23 p22 hu)
   let p25:=fun hu=>k339 a0 hu
   let p26:=nn (fun hu=>k69 p21 hu p25)
   k202 p24 p26
  have k656:c 12 ≠ 1 → c 20 = 2 → c 33 = 0 → c 33 ≠ 2 → c 57 ≠ 1 → c 7 ≠ 2 → c 11 = 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k327 hu a2
   let p1:=fun hu=>k640 p0 hu
   let p2:=fun hu=>k259 a1 hu
   let p3:=nn (fun hu=>k81 p1 hu p2)
   let p4:=fun hu=>k19 a6 hu
   let p5:=fun hu=>k197 hu a1
   let p6:=nn (fun hu=>k20 hu a0 p5)
   let p7:=fun hu=>k204 p6 hu
   let p8:=nn (fun hu=>k96 p7 a4 hu)
   let p9:=nn (fun hu=>k547 p8 hu a0)
   let p10:=fun hu=>k185 hu p9
   let p11:=nn (fun hu=>k646 a2 hu p4 a3 p10 a7)
   let p12:=fun hu=>k559 hu p11 a5 a7
   let p13:=nn (fun hu=>k560 p3 p12 hu)
   let p14:=fun hu=>k287 hu p13
   let p15:=fun hu=>k256 a1 hu
   let p16:=nn (fun hu=>k43 p14 hu p15)
   let p17:=fun hu=>k210 hu a2
   let p18:=fun hu=>k214 hu p13
   let p19:=fun hu=>k388 hu
   let p20:=nn (fun hu=>k25 p18 p19 hu)
   let p21:=fun hu=>k217 p20 hu
   let p22:=fun hu=>k387 hu
   let p23:=fun hu=>k283 hu p8
   let p24:=nn (fun hu=>k42 p22 hu p23)
   let p25:=fun hu=>k280 p24 hu
   k458 p16 a6 a3 p17 p21 p25
  have k657:c 20 = 2 → c 33 = 0 → c 33 ≠ 2 → c 57 ≠ 1 → c 52 ≠ 1 → c 7 ≠ 2 → c 11 = 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k327 hu a1
   let p1:=fun hu=>k640 p0 hu
   let p2:=fun hu=>k259 a0 hu
   let p3:=nn (fun hu=>k81 p1 hu p2)
   let p4:=fun hu=>k193 a6 hu
   let p5:=fun hu=>k496 hu p4
   let p6:=nn (fun hu=>k656 hu a0 a1 a2 a3 a5 a6 a7)
   let p7:=fun hu=>k199 p6 hu
   let p8:=fun hu=>k626 a2 hu p7 a7 p0
   let p9:=nn (fun hu=>k52 hu p5 p8)
   let p10:=fun hu=>k559 hu p9 a5 a7
   let p11:=nn (fun hu=>k560 p3 p10 hu)
   let p12:=fun hu=>k287 hu p11
   let p13:=fun hu=>k256 a0 hu
   let p14:=nn (fun hu=>k43 p12 hu p13)
   let p15:=fun hu=>k210 hu a1
   let p16:=fun hu=>k214 hu p11
   let p17:=fun hu=>k388 hu
   let p18:=nn (fun hu=>k25 p16 p17 hu)
   let p19:=fun hu=>k217 p18 hu
   k458 p14 a6 a2 p15 p19 a4
  have k658:c 33 = 0 → c 52 = 2 → c 53 ≠ 2 → c 11 = 1 → c 20 ≠ 0 → c 7 ≠ 1 → c 30 ≠ 0 → c 18 ≠ 0 → c 27 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k62 a0 hu
   let p1:=fun hu=>k387 hu
   let p2:=fun hu=>k281 hu a1
   let p3:=nn (fun hu=>k42 p1 hu p2)
   let p4:=fun hu=>k282 p3 hu
   let p5:=fun hu=>k91 hu a1
   let p6:=fun hu=>k190 a3 hu
   let p7:=nn (fun hu=>k30 a7 p6 hu)
   let p8:=fun hu=>k161 hu p7
   let p9:=fun hu=>k657 hu a0 p0 p4 p5 p8 a3 a9
   let p10:=nn (fun hu=>k35 a4 hu p9)
   let p11:=nn (fun hu=>k654 p10 hu a1)
   let p12:=fun hu=>k185 hu p11
   let p13:=fun hu=>k210 hu a0
   let p14:=fun hu=>k538 hu p12 p13
   let p15:=fun hu=>k327 hu a0
   let p16:=fun hu=>k258 p10 hu
   let p17:=fun hu=>k238 hu a1
   let p18:=fun hu=>k629 a2 hu
   let p19:=nn (fun hu=>k81 p18 p16 hu)
   let p20:=fun hu=>k265 hu p19
   let p21:=fun hu=>k450 hu p16 a4 p17 p20
   k608 a5 p14 p15 p0 a2 a6 a7 a8 p21
  have k659:c 53 ≠ 2 → c 20 ≠ 0 → c 7 ≠ 1 → c 27 = 0 → c 27 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k511 a3 hu a0)
   let p1:=nn (fun hu=>k652 hu a1 a2 a3 a4 a5)
   let p2:=fun hu=>k298 a3 hu
   let p3:=fun hu=>k242 hu a3
   let p4:=fun hu=>k658 hu p0 a0 p1 a1 a2 p2 p3 a4 a5
   let p5:=fun hu=>k579 hu
   let p6:=nn (fun hu=>k431 hu a2 p3 a0 a4 p5)
   let p7:=fun hu=>k275 p6 hu
   let p8:=nn (fun hu=>k72 p5 hu p7)
   let p9:=fun hu=>k350 hu p8
   let p10:=fun hu=>k193 p1 hu
   let p11:=fun hu=>k496 hu p10
   let p12:=fun hu=>k169 hu p1
   let p13:=fun hu=>k655 hu p9 p0 a0 p11 p12 a1
   let p14:=nn (fun hu=>k61 p4 hu p13)
   let p15:=fun hu=>k338 p14 hu
   let p16:=fun hu=>k328 hu p14
   let p17:=fun hu=>k190 p1 hu
   let p18:=nn (fun hu=>k30 p3 p17 hu)
   let p19:=fun hu=>k161 hu p18
   let p20:=nn (fun hu=>k11 hu a2 p19)
   let p21:=fun hu=>k104 hu p20
   let p22:=nn (fun hu=>k3 p21 a5 hu)
   let p23:=fun hu=>k211 hu p14
   let p24:=nn (fun hu=>k430 p22 p23 hu p13)
   let p25:=fun hu=>k330 p24 hu
   let p26:=fun hu=>k436 a0 p21 p3 p23 a4 p13 hu
   let p27:=fun hu=>k478 hu p16 p13 p25 p26
   let p28:=fun hu=>k394 hu
   let p29:=fun hu=>k112 p22 hu
   let p30:=nn (fun hu=>k23 hu p23 p29)
   let p31:=fun hu=>k207 p30 hu
   let p32:=nn (fun hu=>k52 p31 p11 hu)
   let p33:=fun hu=>k311 p32 hu
   let p34:=nn (fun hu=>k89 hu p28 p33)
   let p35:=fun hu=>k174 hu p34
   let p36:=fun hu=>k41 hu p6
   let p37:=fun hu=>k648 a0 p35 p25 p36 p21 p14 p13 hu a2 p2 p3 a4
   let p38:=nn (fun hu=>k35 a1 hu p37)
   let p39:=fun hu=>k258 p38 hu
   let p40:=nn (fun hu=>k493 p15 p27 hu a1 p39 p26)
   let p41:=nn (fun hu=>k654 p38 hu p0)
   k200 p40 p41
  have k660:c 20 ≠ 0 → c 7 ≠ 1 → c 27 = 0 → c 27 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k242 hu a2
   let p1:=nn (fun hu=>k652 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k190 p1 hu
   let p3:=nn (fun hu=>k30 p0 p2 hu)
   let p4:=fun hu=>k161 hu p3
   let p5:=nn (fun hu=>k11 hu a1 p4)
   let p6:=fun hu=>k104 hu p5
   let p7:=nn (fun hu=>k3 p6 a4 hu)
   let p8:=nn (fun hu=>k659 hu a0 a1 a2 a3 a4)
   let p9:=fun hu=>k298 a2 hu
   let p10:=nn (fun hu=>k607 p8 p9 a3 hu)
   let p11:=fun hu=>k649 p10 hu a0
   let p12:=fun hu=>k91 p10 hu
   let p13:=fun hu=>k237 hu p10
   let p14:=fun hu=>k604 hu p12 p13
   let p15:=fun hu=>k531 hu p14 p11
   let p16:=fun hu=>k605 hu p15 p11 p8 a0
   k601 p7 p11 a1 p16 p8 a0
  have k661:c 55 = 2 → c 40 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k217 hu a0
   let p2:=nn (fun hu=>k25 hu p0 p1)
   let p3:=fun hu=>k214 p2 hu
   let p4:=fun hu=>k292 hu a0
   let p5:=nn (fun hu=>k43 a2 hu p4)
   let p6:=fun hu=>k288 p5 hu
   k74 p3 p6 a1
  have k662:c 33 = 2 → c 11 ≠ 1 → c 1 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k212 hu a0
   let p1:=fun hu=>k500 hu a0
   k582 a2 p0 p1 a1
  have k663:c 36 ≠ 0 → c 55 ≠ 2 → c 57 ≠ 2 → c 53 = 2 → c 7 ≠ 1 → c 18 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k460 hu a0 a1
   let p1:=nn (fun hu=>k481 a3 hu p0)
   let p2:=fun hu=>k162 hu p1
   let p3:=nn (fun hu=>k11 p2 a4 hu)
   let p4:=fun hu=>k106 hu p3
   let p5:=nn (fun hu=>k3 hu a6 p4)
   let p6:=nn (fun hu=>k484 p1 hu p0 a0)
   let p7:=fun hu=>k328 p6 hu
   let p8:=fun hu=>k161 p3 hu
   let p9:=nn (fun hu=>k30 a5 hu p8)
   let p10:=fun hu=>k190 hu p9
   let p11:=fun hu=>k662 hu p10 p5
   let p12:=nn (fun hu=>k61 hu p7 p11)
   let p13:=fun hu=>k337 p12 hu
   let p14:=fun hu=>k331 p6 hu
   let p15:=nn (fun hu=>k67 a0 p14 hu)
   let p16:=fun hu=>k348 p15 hu
   let p17:=nn (fun hu=>k69 p13 hu p16)
   let p18:=fun hu=>k202 hu p17
   let p19:=fun hu=>k531 hu a2 p18
   let p20:=fun hu=>k552 hu p19 p7
   let p21:=fun hu=>k555 hu p19 p7
   k582 p5 p20 p21 p10
  have k664:c 1 = 2 → c 31 ≠ 0 → c 22 ≠ 2 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k106 a0 hu
   let p1:=nn (fun hu=>k11 hu a3 p0)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k115 a0 hu
   let p4:=nn (fun hu=>k58 a1 hu p3)
   let p5:=fun hu=>k271 hu p4
   k39 p2 p5 a2
  have k665:c 53 = 2 → c 24 ≠ 0 → c 17 ≠ 0 → c 7 ≠ 1 → c 42 ≠ 0 → c 30 ≠ 0 → c 18 ≠ 0 → c 27 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k643 hu
   let p1:=nn (fun hu=>k607 a0 a5 a7 hu)
   let p2:=fun hu=>k237 hu p1
   let p3:=nn (fun hu=>k28 a2 p2 hu)
   let p4:=fun hu=>k235 p3 hu
   let p5:=nn (fun hu=>k78 a4 hu p4)
   let p6:=fun hu=>k377 p5 hu
   let p7:=nn (fun hu=>k81 p0 p6 hu)
   let p8:=fun hu=>k364 hu p7
   let p9:=fun hu=>k661 hu p8 a1
   let p10:=fun hu=>k91 p1 hu
   let p11:=fun hu=>k604 hu p10 p2
   let p12:=nn (fun hu=>k663 hu p9 p11 a0 a3 a6 a8)
   let p13:=fun hu=>k330 hu p12
   let p14:=fun hu=>k278 hu a0
   let p15:=fun hu=>k664 hu p13 p14 a3
   let p16:=nn (fun hu=>k3 hu a8 p15)
   let p17:=fun hu=>k346 p12 hu
   let p18:=fun hu=>k352 p12 hu
   let p19:=nn (fun hu=>k94 p18 hu p9)
   let p20:=fun hu=>k291 hu p19
   let p21:=nn (fun hu=>k43 a1 p20 hu)
   let p22:=fun hu=>k286 p21 hu
   let p23:=nn (fun hu=>k69 p17 hu p22)
   let p24:=fun hu=>k202 hu p23
   let p25:=fun hu=>k531 hu p11 p24
   let p26:=fun hu=>k338 hu p23
   let p27:=fun hu=>k552 hu p25 p26
   let p28:=fun hu=>k555 hu p25 p26
   let p29:=fun hu=>k104 p16 hu
   let p30:=nn (fun hu=>k11 p29 a3 hu)
   let p31:=fun hu=>k161 p30 hu
   let p32:=nn (fun hu=>k30 a6 hu p31)
   let p33:=fun hu=>k190 hu p32
   k582 p16 p27 p28 p33
  have k666:c 28 = 2 → c 8 ≠ 1 → c 36 = 0 → c 21 ≠ 1 → c 24 ≠ 0 → c 12 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k346 a2 hu
   let p1:=fun hu=>k395 hu
   let p2:=fun hu=>k394 hu
   let p3:=fun hu=>k311 a0 hu
   let p4:=nn (fun hu=>k89 hu p2 p3)
   let p5:=fun hu=>k174 hu p4
   let p6:=nn (fun hu=>k14 p5 a1 hu)
   let p7:=fun hu=>k177 p6 hu
   let p8:=nn (fun hu=>k93 hu p1 p7)
   let p9:=fun hu=>k266 hu p8
   let p10:=nn (fun hu=>k37 p9 a3 hu)
   let p11:=fun hu=>k330 hu a2
   let p12:=fun hu=>k640 p11 hu
   let p13:=nn (fun hu=>k502 p10 p12 hu)
   let p14:=fun hu=>k289 hu p13
   let p15:=nn (fun hu=>k43 a4 hu p14)
   let p16:=fun hu=>k285 p15 hu
   let p17:=nn (fun hu=>k69 p0 p16 hu)
   let p18:=fun hu=>k203 hu p17
   let p19:=nn (fun hu=>k20 a5 hu p18)
   let p20:=fun hu=>k339 hu p17
   let p21:=nn (fun hu=>k626 p20 a0 hu a6 p11)
   k199 p19 p21
  have k667:c 11 = 1 → c 36 = 0 → c 45 = 1 → c 42 ≠ 1 → c 7 ≠ 2 → c 52 ≠ 1 → c 24 ≠ 0 → c 12 ≠ 0 → c 20 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k346 a1 hu
   let p1:=fun hu=>k193 a0 hu
   let p2:=fun hu=>k496 hu p1
   let p3:=fun hu=>k169 hu a0
   let p4:=fun hu=>k264 hu a2
   let p5:=fun hu=>k666 hu p3 a1 p4 a6 a7 a9
   let p6:=nn (fun hu=>k52 hu p2 p5)
   let p7:=fun hu=>k546 p6 a3 a4 a9 a8 hu
   let p8:=nn (fun hu=>k69 p0 p7 hu)
   let p9:=fun hu=>k286 hu p8
   let p10:=nn (fun hu=>k43 a6 hu p9)
   let p11:=fun hu=>k352 a1 hu
   let p12:=fun hu=>k559 hu p6 a4 a9
   let p13:=nn (fun hu=>k560 a2 p12 hu)
   let p14:=fun hu=>k75 p13 hu
   let p15:=fun hu=>k661 hu p14 a6
   let p16:=nn (fun hu=>k94 p11 hu p15)
   k291 p10 p16
  have k668:c 21 ≠ 2 → c 8 ≠ 0 → c 42 ≠ 1 → c 22 ≠ 0 → c 52 ≠ 1 → c 53 ≠ 2 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k482 hu a1 a0
   let p1:=nn (fun hu=>k486 a2 hu a5 a3 p0 a6 a4 a0)
   k629 a5 p1
  have k669:c 36 = 0 → c 45 = 1 → c 42 ≠ 1 → c 7 ≠ 2 → c 22 ≠ 0 → c 52 ≠ 1 → c 53 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 0 → c 20 ≠ 2 → c 7 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k346 a0 hu
   let p1:=fun hu=>k667 hu a0 a1 a2 a3 a5 a7 a8 a9 a11
   let p2:=nn (fun hu=>k11 hu a10 a3)
   let p3:=fun hu=>k104 hu p2
   let p4:=nn (fun hu=>k3 p3 a11 hu)
   let p5:=fun hu=>k109 p4 hu
   let p6:=nn (fun hu=>k17 hu p1 p5)
   let p7:=fun hu=>k168 hu p6
   let p8:=nn (fun hu=>k668 hu p7 a2 a4 a5 a6 a10)
   let p9:=fun hu=>k82 hu a1
   let p10:=nn (fun hu=>k502 p8 p9 hu)
   let p11:=fun hu=>k289 hu p10
   let p12:=nn (fun hu=>k43 a7 hu p11)
   let p13:=fun hu=>k285 p12 hu
   let p14:=nn (fun hu=>k69 p0 p13 hu)
   let p15:=fun hu=>k339 hu p14
   let p16:=fun hu=>k192 p6 hu
   let p17:=fun hu=>k558 p16 hu
   let p18:=fun hu=>k330 hu a0
   let p19:=fun hu=>k609 hu p5 a11 p18 p15
   let p20:=nn (fun hu=>k52 p17 p19 hu)
   let p21:=fun hu=>k203 hu p14
   let p22:=nn (fun hu=>k20 a8 hu p21)
   let p23:=fun hu=>k199 p22 hu
   k626 p15 p20 p23 a11 p18
  have k670:c 40 = 2 → c 55 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k215 hu a0
   let p2:=nn (fun hu=>k25 hu p0 p1)
   let p3:=fun hu=>k216 p2 hu
   let p4:=fun hu=>k289 hu a0
   let p5:=nn (fun hu=>k43 a2 hu p4)
   let p6:=fun hu=>k291 p5 hu
   k94 p3 p6 a1
  have k671:c 7 ≠ 1 → c 27 = 0 → c 27 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 hu a1
   let p1:=nn (fun hu=>k660 hu a0 a1 a2 a3)
   let p2:=fun hu=>k254 p1 hu
   let p3:=fun hu=>k230 hu p1
   let p4:=fun hu=>k301 a1 hu
   let p5:=fun hu=>k298 a1 hu
   let p6:=fun hu=>k665 hu p2 p3 a0 p4 p5 p0 a2 a3
   let p7:=fun hu=>k579 hu
   let p8:=nn (fun hu=>k431 hu a0 p0 p6 a2 p7)
   let p9:=fun hu=>k164 hu p8
   let p10:=nn (fun hu=>k11 hu a0 p9)
   let p11:=fun hu=>k104 hu p10
   let p12:=nn (fun hu=>k3 p11 a3 hu)
   let p13:=fun hu=>k643 hu
   let p14:=nn (fun hu=>k511 a1 hu p6)
   let p15:=fun hu=>k238 hu p14
   let p16:=nn (fun hu=>k28 p3 hu p15)
   let p17:=fun hu=>k234 p16 hu
   let p18:=nn (fun hu=>k78 p4 p17 hu)
   let p19:=fun hu=>k378 p18 hu
   let p20:=nn (fun hu=>k81 p13 hu p19)
   let p21:=fun hu=>k41 hu p8
   let p22:=fun hu=>k490 hu p5 p6
   let p23:=fun hu=>k195 hu p1
   let p24:=fun hu=>k36 p1 hu
   let p25:=fun hu=>k669 hu p20 p17 p9 p21 p22 p6 p2 p23 p24 a0 a3
   let p26:=fun hu=>k275 p8 hu
   let p27:=nn (fun hu=>k72 p7 hu p26)
   let p28:=fun hu=>k350 hu p27
   let p29:=nn (fun hu=>k67 p25 p28 hu)
   let p30:=fun hu=>k354 p29 hu
   let p31:=fun hu=>k670 hu p30 p2
   let p32:=fun hu=>k502 hu p13 p31
   let p33:=nn (fun hu=>k668 p32 hu p17 p21 p22 p6 a0)
   let p34:=fun hu=>k168 p33 hu
   let p35:=fun hu=>k109 p12 hu
   let p36:=nn (fun hu=>k17 p34 hu p35)
   let p37:=fun hu=>k548 hu p3 p17 p31 p24
   let p38:=nn (fun hu=>k497 p36 p32 p37 hu)
   let p39:=fun hu=>k546 p38 p17 p9 a3 p24 hu
   let p40:=fun hu=>k500 p38 hu
   let p41:=fun hu=>k207 hu p38
   k457 p12 p25 p39 p40 p41
  have k672:c 20 = 0 → c 40 ≠ 2 → c 24 ≠ 0 → c 17 ≠ 2 → c 52 ≠ 1 → c 34 ≠ 2 → c 11 ≠ 2 → c 30 ≠ 1 → c 7 ≠ 2 → c 7 ≠ 0 → c 42 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k230 hu a0
   let p1:=nn (fun hu=>k28 p0 hu a3)
   let p2:=fun hu=>k234 p1 hu
   let p3:=fun hu=>k257 a0 hu
   let p4:=fun hu=>k502 hu p3 a1
   let p5:=fun hu=>k485 hu p2 p3 p4
   let p6:=nn (fun hu=>k64 p5 hu a5)
   let p7:=nn (fun hu=>k482 p6 hu p4)
   let p8:=fun hu=>k168 p7 hu
   let p9:=nn (fun hu=>k17 p8 hu a6)
   let p10:=nn (fun hu=>k497 p9 p4 p5 hu)
   let p11:=fun hu=>k500 p10 hu
   let p12:=nn (fun hu=>k78 a10 p2 hu)
   let p13:=fun hu=>k378 p12 hu
   let p14:=nn (fun hu=>k81 p3 hu p13)
   let p15:=fun hu=>k195 hu a0
   let p16:=fun hu=>k36 a0 hu
   let p17:=fun hu=>k667 p9 hu p14 p2 a8 a4 a2 p15 p16 a11
   let p18:=fun hu=>k546 p10 p2 a8 a11 p16 hu
   let p19:=fun hu=>k207 hu p10
   let p20:=nn (fun hu=>k454 p11 a7 a9 hu p17 p18 a11 p19)
   let p21:=fun hu=>k661 hu a1 a2
   k460 p20 p17 p21
  have k673:c 17 = 1 → c 20 ≠ 0 → c 55 ≠ 2 → c 21 ≠ 2 → c 24 ≠ 0 → c 34 ≠ 2 → c 11 ≠ 2 → c 30 ≠ 1 → c 7 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=fun hu=>k643 hu
   let p2:=fun hu=>k485 hu p0 p1 a3
   let p3:=nn (fun hu=>k64 p2 hu a5)
   let p4:=nn (fun hu=>k482 p3 hu a3)
   let p5:=fun hu=>k168 p4 hu
   let p6:=nn (fun hu=>k17 p5 hu a6)
   let p7:=nn (fun hu=>k497 p6 a3 p2 hu)
   let p8:=fun hu=>k500 p7 hu
   let p9:=fun hu=>k231 a0 hu
   let p10:=nn (fun hu=>k35 a1 p9 hu)
   let p11:=fun hu=>k256 p10 hu
   let p12:=nn (fun hu=>k43 a4 hu p11)
   let p13:=fun hu=>k291 p12 hu
   let p14:=nn (fun hu=>k94 hu p13 a2)
   let p15:=fun hu=>k352 hu p14
   let p16:=fun hu=>k460 hu p15 a2
   let p17:=fun hu=>k285 p12 hu
   let p18:=fun hu=>k207 hu p7
   k454 p8 a7 a8 p16 p15 p17 a9 p18
  have k674:c 42 ≠ 1 → c 57 = 2 → c 20 ≠ 0 → c 55 ≠ 2 → c 21 ≠ 2 → c 17 ≠ 2 → c 34 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k643 hu
   let p1:=fun hu=>k398 hu a0 a2 a5
   let p2:=nn (fun hu=>k81 p0 hu p1)
   let p3:=nn (fun hu=>k560 p2 a4 hu)
   let p4:=fun hu=>k287 hu p3
   let p5:=fun hu=>k258 hu p2
   let p6:=nn (fun hu=>k35 a2 p5 hu)
   let p7:=fun hu=>k256 p6 hu
   let p8:=nn (fun hu=>k43 p4 hu p7)
   let p9:=fun hu=>k485 hu a0 p0 a4
   let p10:=nn (fun hu=>k64 p9 hu a6)
   let p11:=nn (fun hu=>k482 p10 hu a4)
   let p12:=fun hu=>k168 p11 hu
   let p13:=nn (fun hu=>k17 p12 hu a7)
   let p14:=nn (fun hu=>k497 p13 a4 p9 hu)
   let p15:=fun hu=>k500 p14 hu
   let p16:=fun hu=>k207 hu p14
   let p17:=fun hu=>k387 hu
   let p18:=fun hu=>k283 hu a1
   let p19:=nn (fun hu=>k42 p17 hu p18)
   let p20:=fun hu=>k280 p19 hu
   k458 p8 p13 p15 p16 a3 p20
  have k675:c 40 ≠ 2 → c 24 ≠ 0 → c 57 ≠ 1 → c 17 ≠ 2 → c 52 ≠ 1 → c 18 = 2 → c 30 ≠ 1 → c 7 ≠ 2 → c 7 ≠ 0 → c 42 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k247 a5 hu
   let p1:=fun hu=>k191 hu a5
   let p2:=fun hu=>k672 hu a0 a1 a3 a4 p0 p1 a6 a7 a8 a9 a10
   let p3:=fun hu=>k661 hu a0 a1
   let p4:=fun hu=>k643 hu
   let p5:=fun hu=>k502 hu p4 a0
   let p6:=fun hu=>k673 hu p2 p3 p5 a1 p0 p1 a6 a8 a10
   let p7:=nn (fun hu=>k28 hu p6 a3)
   let p8:=fun hu=>k239 p7 hu
   let p9:=nn (fun hu=>k96 p8 a2 hu)
   let p10:=nn (fun hu=>k674 hu p9 p2 p3 p5 a3 p0 p1)
   let p11:=fun hu=>k341 hu p10
   let p12:=fun hu=>k206 hu p9
   let p13:=fun hu=>k377 p10 hu
   let p14:=nn (fun hu=>k493 hu a1 p12 p2 p13 p3)
   let p15:=fun hu=>k338 hu p14
   let p16:=fun hu=>k70 hu p14
   let p17:=fun hu=>k400 hu p16 p9
   let p18:=nn (fun hu=>k61 hu p15 p17)
   let p19:=fun hu=>k327 hu p18
   let p20:=fun hu=>k302 hu p10
   let p21:=fun hu=>k244 a5 hu
   let p22:=nn (fun hu=>k48 hu p20 p21)
   let p23:=fun hu=>k298 p22 hu
   let p24:=fun hu=>k32 hu a5
   let p25:=fun hu=>k202 hu p14
   let p26:=nn (fun hu=>k547 p9 hu p25)
   let p27:=fun hu=>k185 hu p26
   let p28:=fun hu=>k210 hu p18
   let p29:=fun hu=>k538 hu p27 p28
   let p30:=fun hu=>k607 hu p23 p21 a4
   let p31:=fun hu=>k619 p23 p11 p24 hu p29 p17 p19 p30 p21
   let p32:=nn (fun hu=>k58 p19 p31 hu)
   let p33:=fun hu=>k115 hu p32
   let p34:=nn (fun hu=>k3 hu a10 p33)
   let p35:=fun hu=>k107 p34 hu
   let p36:=nn (fun hu=>k646 p18 hu p1 p17 p27 a10)
   let p37:=fun hu=>k310 p36 hu
   let p38:=fun hu=>k394 hu
   let p39:=nn (fun hu=>k89 p37 p38 hu)
   let p40:=fun hu=>k175 hu p39
   k424 a5 p11 p35 p40
  have k676:c 33 ≠ 2 → c 28 = 2 → c 11 = 1 → c 20 = 2 → c 31 ≠ 0 → c 57 ≠ 1 → c 52 ≠ 1 → c 7 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k625 hu a0 a8 a4
   let p1:=fun hu=>k209 hu a1
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k657 a3 hu a0 a5 a6 a7 a2 a8
   let p4:=nn (fun hu=>k61 p3 hu a0)
   k211 p2 p4
  have k677:c 11 = 1 → c 20 = 2 → c 20 ≠ 0 → c 28 ≠ 0 → c 31 ≠ 0 → c 52 ≠ 1 → c 52 = 2 → c 53 ≠ 2 → c 7 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=fun hu=>k496 hu p0
   let p2:=nn (fun hu=>k52 a3 p1 hu)
   let p3:=fun hu=>k387 hu
   let p4:=fun hu=>k281 hu a6
   let p5:=nn (fun hu=>k42 p3 hu p4)
   let p6:=fun hu=>k282 p5 hu
   let p7:=nn (fun hu=>k676 hu p2 a0 a1 a4 p6 a5 a8 a9)
   let p8:=fun hu=>k329 hu p7
   let p9:=nn (fun hu=>k58 a4 hu p8)
   let p10:=fun hu=>k169 hu a0
   let p11:=nn (fun hu=>k655 p7 hu a6 a7 p1 p10 a2)
   k331 p9 p11
  have k678:c 20 ≠ 0 → c 28 ≠ 0 → c 37 ≠ 1 → c 20 ≠ 1 → c 31 ≠ 0 → c 36 ≠ 2 → c 52 ≠ 1 → c 52 = 2 → c 53 ≠ 2 → c 11 ≠ 2 → c 7 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k35 a0 a3 hu)
   let p1:=fun hu=>k677 hu p0 a0 a1 a4 a6 a7 a8 a10 a11
   let p2:=nn (fun hu=>k17 hu p1 a9)
   let p3:=fun hu=>k107 hu p2
   let p4:=nn (fun hu=>k3 p3 a11 hu)
   let p5:=fun hu=>k115 p4 hu
   let p6:=nn (fun hu=>k58 a4 hu p5)
   let p7:=fun hu=>k331 p6 hu
   let p8:=nn (fun hu=>k67 hu p7 a5)
   let p9:=fun hu=>k346 p8 hu
   let p10:=nn (fun hu=>k69 p9 a2 hu)
   let p11:=fun hu=>k339 hu p10
   let p12:=fun hu=>k609 hu a9 a11 a4 p11
   let p13:=nn (fun hu=>k52 a1 p12 hu)
   let p14:=nn (fun hu=>k626 p11 p13 hu a11 a4)
   let p15:=fun hu=>k199 hu p14
   let p16:=fun hu=>k197 hu p0
   let p17:=nn (fun hu=>k20 hu p15 p16)
   let p18:=fun hu=>k387 hu
   let p19:=fun hu=>k281 hu a7
   let p20:=nn (fun hu=>k42 p18 hu p19)
   let p21:=fun hu=>k282 p20 hu
   let p22:=fun hu=>k46 p14 hu
   let p23:=fun hu=>k547 hu p22 p15
   let p24:=nn (fun hu=>k96 hu p21 p23)
   k204 p17 p24
  have k679:c 37 = 2 → c 12 ≠ 0 → c 28 ≠ 0 → c 31 ≠ 0 → c 11 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k339 hu a0
   let p1:=fun hu=>k609 hu a4 a5 a3 p0
   let p2:=nn (fun hu=>k52 a2 p1 hu)
   let p3:=fun hu=>k203 hu a0
   let p4:=nn (fun hu=>k20 a1 hu p3)
   let p5:=fun hu=>k199 p4 hu
   k626 p0 p2 p5 a5 a3
  have k680:c 28 ≠ 0 → c 37 ≠ 1 → c 1 ≠ 1 → c 20 ≠ 1 → c 31 ≠ 0 → c 36 ≠ 2 → c 52 ≠ 1 → c 52 = 2 → c 53 ≠ 2 → c 11 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k678 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a2)
   let p1:=fun hu=>k195 hu p0
   let p2:=fun hu=>k679 hu p1 a0 a4 a9 a2
   let p3:=nn (fun hu=>k69 hu a1 p2)
   let p4:=fun hu=>k346 hu p3
   let p5:=nn (fun hu=>k67 p4 hu a5)
   let p6:=fun hu=>k331 hu p5
   let p7:=nn (fun hu=>k58 a4 p6 hu)
   let p8:=fun hu=>k329 p7 hu
   let p9:=fun hu=>k609 hu a9 a2 a4 p8
   let p10:=nn (fun hu=>k52 a0 p9 hu)
   let p11:=fun hu=>k337 hu p3
   let p12:=nn (fun hu=>k61 p11 hu p8)
   let p13:=fun hu=>k294 hu p12
   k626 p8 p10 p13 a2 a4
  have k681:c 24 ≠ 0 → c 52 ≠ 1 → c 52 = 2 → c 53 ≠ 2 → c 18 = 2 → c 30 ≠ 1 → c 7 ≠ 2 → c 7 ≠ 0 → c 42 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k629 a3 hu
   let p1:=fun hu=>k387 hu
   let p2:=fun hu=>k281 hu a2
   let p3:=nn (fun hu=>k42 p1 hu p2)
   let p4:=fun hu=>k282 p3 hu
   let p5:=fun hu=>k238 hu a2
   let p6:=nn (fun hu=>k675 hu a0 p4 p5 a1 a4 a5 a6 a7 a8 a9)
   let p7:=fun hu=>k364 p6 hu
   let p8:=nn (fun hu=>k81 p0 hu p7)
   let p9:=fun hu=>k75 hu p6
   let p10:=nn (fun hu=>k560 p8 hu p9)
   let p11:=fun hu=>k289 hu p6
   let p12:=nn (fun hu=>k43 a0 hu p11)
   let p13:=fun hu=>k285 p12 hu
   let p14:=fun hu=>k255 hu p12
   let p15:=nn (fun hu=>k670 p6 hu a0)
   let p16:=fun hu=>k427 hu a3 p15
   let p17:=fun hu=>k354 hu p15
   let p18:=fun hu=>k191 hu a4
   let p19:=nn (fun hu=>k680 hu p13 a9 p14 p16 p17 a1 a2 a3 p18 a6)
   k559 p10 p19 a6 a9
  have k682:c 37 ≠ 1 → c 31 ≠ 0 → c 28 ≠ 0 → c 37 ≠ 0 → c 52 ≠ 1 → c 52 = 2 → c 53 ≠ 2 → c 11 ≠ 2 → c 7 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k69 a3 a0 hu)
   let p1:=fun hu=>k339 hu p0
   let p2:=fun hu=>k609 hu a7 a9 a1 p1
   let p3:=nn (fun hu=>k52 a2 p2 hu)
   let p4:=nn (fun hu=>k626 p1 p3 hu a9 a1)
   let p5:=fun hu=>k348 hu p0
   let p6:=nn (fun hu=>k680 a2 a0 a9 hu a1 p5 a4 a5 a6 a7 a8)
   let p7:=nn (fun hu=>k654 p6 hu a5)
   k46 p4 p7
  have k683:c 25 = 2 → c 33 ≠ 1 → c 28 ≠ 0 → c 11 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k295 a0 hu
   let p1:=fun hu=>k185 hu a0
   let p2:=fun hu=>k646 hu a2 a3 p0 p1 a4
   k61 p2 a1 p0
  have k684:c 37 = 1 → c 28 ≠ 0 → c 20 ≠ 0 → c 52 = 2 → c 11 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k338 hu a0
   let p1:=fun hu=>k683 hu p0 a1 a4 a5
   let p2:=fun hu=>k654 hu p1 a3
   let p3:=nn (fun hu=>k35 a2 p2 hu)
   let p4:=fun hu=>k387 hu
   let p5:=fun hu=>k281 hu a3
   let p6:=nn (fun hu=>k42 p4 hu p5)
   let p7:=fun hu=>k282 p6 hu
   let p8:=fun hu=>k202 hu a0
   let p9:=fun hu=>k547 hu p1 p8
   let p10:=nn (fun hu=>k96 hu p7 p9)
   let p11:=fun hu=>k239 hu p10
   k553 p3 p11 p9 p8
  have k685:c 28 ≠ 0 → c 24 = 0 → c 52 ≠ 1 → c 52 = 2 → c 53 ≠ 2 → c 11 ≠ 2 → c 7 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k254 hu a1
   let p1:=fun hu=>k684 hu a0 p0 a3 a5 a7
   let p2:=fun hu=>k284 a1 hu
   let p3:=nn (fun hu=>k682 p1 hu a0 p2 a2 a3 a4 a5 a6 a7)
   let p4:=fun hu=>k59 p3 hu
   let p5:=nn (fun hu=>k69 p2 p1 hu)
   let p6:=fun hu=>k339 hu p5
   let p7:=fun hu=>k330 p3 hu
   let p8:=fun hu=>k427 p3 a4 hu
   k478 a1 p4 p6 p7 p8
  have k686:c 27 ≠ 2 → c 27 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k48 hu a1 a0)
   let p1:=fun hu=>k242 hu p0
   let p2:=nn (fun hu=>k671 hu p0 a0 a2)
   let p3:=fun hu=>k160 p2 hu
   let p4:=nn (fun hu=>k30 p1 p3 hu)
   let p5:=fun hu=>k298 p0 hu
   let p6:=fun hu=>k166 p2 hu
   let p7:=nn (fun hu=>k55 p5 p6 hu)
   let p8:=fun hu=>k326 p7 hu
   let p9:=fun hu=>k490 hu p5 p8
   let p10:=nn (fun hu=>k511 p0 hu p8)
   let p11:=fun hu=>k13 p2 hu
   let p12:=fun hu=>k12 hu p2
   let p13:=fun hu=>k301 p0 hu
   let p14:=nn (fun hu=>k681 hu p9 p10 p8 p4 p6 p11 p12 p13 a2)
   let p15:=fun hu=>k191 hu p4
   let p16:=nn (fun hu=>k685 hu p14 p9 p10 p8 p15 p11 a2)
   let p17:=nn (fun hu=>k558 hu p16)
   let p18:=fun hu=>k192 hu p17
   let p19:=fun hu=>k310 p16 hu
   let p20:=fun hu=>k394 hu
   let p21:=nn (fun hu=>k89 p19 p20 hu)
   let p22:=fun hu=>k175 hu p21
   let p23:=nn (fun hu=>k424 p4 hu p18 p22)
   let p24:=fun hu=>k559 hu p16 p11 a2
   let p25:=fun hu=>k287 p14 hu
   let p26:=fun hu=>k560 hu p24 p25
   let p27:=fun hu=>k254 hu p14
   let p28:=fun hu=>k238 hu p10
   k450 p23 p26 p27 p28 p24
  have k687:c 0 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k2 hu a0 a1)
   k386 p0
  have k688:c 14 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k25 a0 hu a1)
   k388 p0
  have k689:c 23 ≠ 1 → c 23 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k42 hu a0 a1)
   k387 p0
  have k690:c 39 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k72 hu a0 a1)
   k579 p0
  have k691:c 45 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k81 hu a0 a1)
   k643 p0
  have k692:c 51 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k89 a0 hu a1)
   k394 p0
  have k693:c 54 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k93 a0 hu a1)
   k395 p0
  have k694:c 56 ≠ 0 → c 56 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k95 a0 hu a1)
   k396 p0
  have k695:c 53 = 0 → c 22 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k422 a0 a1 hu)
   k579 p0
  have k696:c 22 ≠ 2 → c 53 ≠ 2 → c 7 ≠ 1 → c 27 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k431 a0 a2 a4 a1 a3 hu)
   k579 p0
  have k697:c 1 = 1 → c 18 ≠ 0 → c 27 ≠ 2 → c 31 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k432 a0 a1 a3 a4 a2 hu)
   k579 p0
  have k698:c 34 = 0 → c 42 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k485 a0 a1 hu a2)
   k643 p0
  have k699:c 40 ≠ 2 → c 21 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k502 a1 hu a0)
   k643 p0
  have k700:c 37 = 1 → c 57 ≠ 2 → c 28 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k202 hu a0
   let p1:=fun hu=>k531 hu a1 p0
   let p2:=fun hu=>k338 hu a0
   k555 a2 p1 p2
  have k701:c 36 ≠ 0 → c 36 ≠ 2 → c 55 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k67 a0 hu a1)
   let p1:=fun hu=>k350 p0 hu
   let p2:=fun hu=>k460 hu a0 a2
   k690 p1 p2
  have k702:c 36 = 0 → c 55 ≠ 2 → c 37 ≠ 1 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k352 a0 hu
   let p1:=nn (fun hu=>k94 p0 hu a1)
   let p2:=fun hu=>k291 hu p1
   let p3:=fun hu=>k346 a0 hu
   let p4:=nn (fun hu=>k69 p3 a2 hu)
   let p5:=fun hu=>k286 hu p4
   k43 a3 p2 p5
  have k703:c 55 ≠ 2 → c 37 ≠ 1 → c 24 ≠ 0 → c 28 = 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k702 hu a0 a1 a2
   let p1:=nn (fun hu=>k701 p0 hu a0)
   let p2:=fun hu=>k348 p1 hu
   let p3:=nn (fun hu=>k69 hu a1 p2)
   let p4:=fun hu=>k337 hu p3
   let p5:=fun hu=>k500 a3 hu
   let p6:=fun hu=>k207 hu a3
   let p7:=fun hu=>k457 hu p0 a1 p5 p6
   let p8:=nn (fun hu=>k3 hu a4 p7)
   let p9:=fun hu=>k113 p8 hu
   let p10:=fun hu=>k332 hu p1
   let p11:=nn (fun hu=>k58 p9 hu p10)
   let p12:=fun hu=>k328 p11 hu
   k61 p4 p12 p5
  have k704:c 45 = 1 → c 57 ≠ 2 → c 28 = 0 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k207 hu a2
   let p1:=fun hu=>k217 hu a3
   let p2:=nn (fun hu=>k688 hu p1)
   let p3:=fun hu=>k214 p2 hu
   let p4:=nn (fun hu=>k560 a0 hu p3)
   let p5:=fun hu=>k310 a2 hu
   let p6:=nn (fun hu=>k692 p5 hu)
   let p7:=fun hu=>k175 hu p6
   let p8:=nn (fun hu=>k563 p4 hu p7)
   let p9:=fun hu=>k340 p8 hu
   let p10:=fun hu=>k377 hu a0
   let p11:=nn (fun hu=>k78 p9 p10 hu)
   let p12:=fun hu=>k303 hu p11
   let p13:=fun hu=>k245 hu p8
   let p14:=fun hu=>k65 p8 hu
   let p15:=nn (fun hu=>k558 hu a2)
   let p16:=fun hu=>k192 hu p15
   let p17:=fun hu=>k424 hu p14 p16 p7
   let p18:=nn (fun hu=>k30 p13 hu p17)
   let p19:=fun hu=>k243 p18 hu
   let p20:=nn (fun hu=>k686 p12 p19 hu)
   let p21:=fun hu=>k111 p20 hu
   let p22:=nn (fun hu=>k23 p0 p21 hu)
   let p23:=fun hu=>k4 hu p20
   let p24:=fun hu=>k500 a2 hu
   let p25:=nn (fun hu=>k438 p23 p13 p21 p12 p24 a3 hu)
   let p26:=fun hu=>k237 hu p25
   let p27:=fun hu=>k235 hu p11
   let p28:=nn (fun hu=>k28 hu p26 p27)
   let p29:=fun hu=>k230 p28 hu
   let p30:=fun hu=>k598 hu a1 p26 p29
   let p31:=fun hu=>k531 hu a1 p30
   let p32:=nn (fun hu=>k552 p22 p31 hu)
   let p33:=nn (fun hu=>k436 hu p23 p13 p21 p12 p24 a3)
   k605 p32 p31 p30 p33 p29
  have k705:c 57 ≠ 2 → c 37 ≠ 1 → c 28 = 0 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k704 hu a0 a2 a3
   let p1:=nn (fun hu=>k691 p0 hu)
   let p2:=fun hu=>k364 hu p1
   let p3:=nn (fun hu=>k661 a3 p2 hu)
   let p4:=fun hu=>k254 hu p3
   let p5:=fun hu=>k259 hu p1
   let p6:=nn (fun hu=>k35 p4 hu p5)
   let p7:=fun hu=>k196 hu p6
   let p8:=fun hu=>k284 p3 hu
   let p9:=nn (fun hu=>k69 p8 a1 hu)
   let p10:=fun hu=>k203 hu p9
   let p11:=nn (fun hu=>k20 hu p7 p10)
   let p12:=fun hu=>k312 a2 hu
   let p13:=nn (fun hu=>k694 p12 hu)
   let p14:=fun hu=>k188 hu p13
   let p15:=fun hu=>k530 hu p14
   let p16:=fun hu=>k531 hu a0 p7
   let p17:=nn (fun hu=>k45 hu p15 p16)
   k198 p11 p17
  have k706:c 45 ≠ 1 → c 57 = 2 → c 28 = 0 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k310 a2 hu
   let p1:=nn (fun hu=>k692 p0 hu)
   let p2:=fun hu=>k175 hu p1
   let p3:=fun hu=>k500 a2 hu
   let p4:=fun hu=>k53 a2 hu
   let p5:=nn (fun hu=>k691 a0 hu)
   let p6:=fun hu=>k265 hu p5
   let p7:=nn (fun hu=>k435 p2 p3 hu a0 a3 p4 a1 p6)
   let p8:=fun hu=>k364 hu p5
   let p9:=nn (fun hu=>k661 a3 p8 hu)
   k254 p7 p9
  have k707:c 57 = 2 → c 28 = 0 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k706 hu a0 a1 a2)
   let p1:=fun hu=>k217 hu a2
   let p2:=nn (fun hu=>k688 hu p1)
   let p3:=fun hu=>k214 p2 hu
   let p4:=nn (fun hu=>k560 p0 hu p3)
   let p5:=fun hu=>k310 a1 hu
   let p6:=nn (fun hu=>k692 p5 hu)
   let p7:=fun hu=>k175 hu p6
   let p8:=nn (fun hu=>k563 p4 hu p7)
   let p9:=fun hu=>k340 p8 hu
   let p10:=fun hu=>k377 hu p0
   let p11:=nn (fun hu=>k78 p9 p10 hu)
   let p12:=fun hu=>k303 hu p11
   let p13:=fun hu=>k245 hu p8
   let p14:=fun hu=>k65 p8 hu
   let p15:=nn (fun hu=>k558 hu a1)
   let p16:=fun hu=>k192 hu p15
   let p17:=fun hu=>k424 hu p14 p16 p7
   let p18:=nn (fun hu=>k30 p13 hu p17)
   let p19:=fun hu=>k243 p18 hu
   let p20:=nn (fun hu=>k686 p12 p19 hu)
   let p21:=fun hu=>k4 hu p20
   let p22:=fun hu=>k111 p20 hu
   let p23:=fun hu=>k500 a1 hu
   let p24:=fun hu=>k283 hu a0
   let p25:=nn (fun hu=>k689 hu p24)
   let p26:=fun hu=>k280 p25 hu
   k438 p21 p13 p22 p12 p23 a2 p26
  have k708:c 28 = 0 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k707 hu a0 a1
   let p1:=fun hu=>k700 hu p0 a0
   k705 p0 p1 a0 a1
  have k709:c 27 = 1 → c 18 ≠ 0 → c 34 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 hu a0
   let p1:=nn (fun hu=>k30 a1 p0 hu)
   let p2:=fun hu=>k302 a0 hu
   let p3:=fun hu=>k698 hu p2 a3
   let p4:=nn (fun hu=>k64 p3 a2 hu)
   k247 p1 p4
  have k710:c 11 ≠ 1 → c 34 ≠ 1 → c 1 ≠ 1 → c 13 ≠ 2 → c 52 ≠ 2 → c 25 ≠ 2 → c 12 ≠ 1 → c 20 ≠ 0 → c 24 ≠ 1 → c 21 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k582 hu a3 a10 a0
   let p1:=nn (fun hu=>k3 p0 a2 hu)
   let p2:=fun hu=>k109 p1 hu
   let p3:=nn (fun hu=>k17 hu a0 p2)
   let p4:=fun hu=>k189 p3 hu
   let p5:=fun hu=>k709 hu p4 a1 a9
   let p6:=nn (fun hu=>k686 hu p5 a2)
   let p7:=fun hu=>k244 hu p6
   let p8:=nn (fun hu=>k596 p1 a0 p7 hu)
   let p9:=fun hu=>k12 p8 hu
   let p10:=fun hu=>k165 p8 hu
   let p11:=fun hu=>k300 p6 hu
   let p12:=fun hu=>k50 hu p6
   let p13:=nn (fun hu=>k584 p10 p11 p12 hu)
   let p14:=nn (fun hu=>k601 p1 a6 p9 hu p13 a7)
   k605 p14 a5 a6 p13 a7
  have k711:c 34 ≠ 1 → c 1 ≠ 1 → c 28 ≠ 0 → c 13 ≠ 2 → c 52 ≠ 2 → c 25 ≠ 2 → c 12 ≠ 1 → c 20 ≠ 0 → c 24 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k710 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a2)
   let p1:=nn (fun hu=>k594 p0 a2 hu a0)
   let p2:=fun hu=>k244 p1 hu
   let p3:=nn (fun hu=>k497 p0 a9 hu a2)
   let p4:=nn (fun hu=>k698 p3 hu a9)
   let p5:=fun hu=>k302 hu p4
   k686 p2 p5 a1
  have k712:c 45 = 2 → c 37 ≠ 1 → c 57 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k364 hu a0
   let p1:=nn (fun hu=>k661 a3 p0 hu)
   let p2:=fun hu=>k254 hu p1
   let p3:=fun hu=>k259 hu a0
   let p4:=nn (fun hu=>k35 p2 hu p3)
   let p5:=fun hu=>k196 hu p4
   let p6:=fun hu=>k284 p1 hu
   let p7:=nn (fun hu=>k69 p6 a1 hu)
   let p8:=fun hu=>k203 hu p7
   let p9:=nn (fun hu=>k20 hu p5 p8)
   let p10:=fun hu=>k198 p9 hu
   let p11:=fun hu=>k531 hu a2 p5
   let p12:=nn (fun hu=>k45 p10 hu p11)
   let p13:=fun hu=>k294 p12 hu
   let p14:=fun hu=>k339 hu p7
   let p15:=nn (fun hu=>k61 hu p13 p14)
   let p16:=fun hu=>k210 hu p15
   let p17:=fun hu=>k552 hu p11 p13
   let p18:=nn (fun hu=>k23 p16 hu p17)
   let p19:=fun hu=>k111 hu p18
   let p20:=fun hu=>k705 a2 a1 hu a3
   let p21:=fun hu=>k654 p4 p11 hu
   let p22:=fun hu=>k44 p1 hu
   let p23:=fun hu=>k265 hu a0
   let p24:=nn (fun hu=>k711 hu p19 p20 p17 p21 p11 p5 p2 p22 p23)
   let p25:=nn (fun hu=>k482 p24 hu p23)
   let p26:=fun hu=>k208 p18 hu
   let p27:=fun hu=>k65 hu p24
   let p28:=nn (fun hu=>k551 p26 hu p27 p23 p20)
   k168 p25 p28
  have k713:c 12 ≠ 1 → c 20 = 2 → c 52 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 hu a1
   let p1:=nn (fun hu=>k20 hu a0 p0)
   let p2:=fun hu=>k204 p1 hu
   let p3:=nn (fun hu=>k96 p2 hu a3)
   let p4:=fun hu=>k282 hu p3
   let p5:=nn (fun hu=>k553 a1 hu a3 a0)
   let p6:=fun hu=>k236 p5 hu
   let p7:=nn (fun hu=>k90 p6 a2 hu)
   let p8:=fun hu=>k281 hu p7
   k689 p4 p8
  have k714:c 37 = 2 → c 33 ≠ 0 → c 12 ≠ 0 → c 1 ≠ 1 → c 27 ≠ 2 → c 18 ≠ 0 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k708 hu a6
   let p1:=fun hu=>k339 hu a0
   let p2:=nn (fun hu=>k61 a1 hu p1)
   let p3:=fun hu=>k211 hu p2
   let p4:=nn (fun hu=>k686 a4 hu a3)
   let p5:=fun hu=>k305 p4 hu
   let p6:=nn (fun hu=>k438 hu a5 p3 a4 p1 a6 p5)
   let p7:=fun hu=>k113 p6 hu
   let p8:=fun hu=>k243 hu p4
   let p9:=nn (fun hu=>k30 a5 p8 hu)
   let p10:=fun hu=>k191 hu p9
   k679 a0 a2 p0 p7 p10 a3
  have k715:c 33 ≠ 2 → c 13 ≠ 1 → c 25 ≠ 1 → c 1 ≠ 1 → c 27 ≠ 2 → c 18 ≠ 0 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k708 hu a6
   let p1:=nn (fun hu=>k686 a4 hu a3)
   let p2:=fun hu=>k243 hu p1
   let p3:=nn (fun hu=>k30 a5 p2 hu)
   let p4:=fun hu=>k191 hu p3
   let p5:=fun hu=>k305 p1 hu
   let p6:=nn (fun hu=>k438 hu a5 a1 a4 a0 a6 p5)
   let p7:=fun hu=>k113 p6 hu
   let p8:=fun hu=>k609 hu p4 a3 p7 a0
   let p9:=fun hu=>k626 a0 hu a2 a3 p7
   k52 p0 p8 p9
  have k716:c 31 = 0 → c 22 ≠ 2 → c 27 = 1 → c 18 ≠ 0 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k270 hu a0
   let p1:=nn (fun hu=>k39 p0 hu a1)
   let p2:=fun hu=>k163 hu p1
   let p3:=nn (fun hu=>k427 a0 hu a4)
   let p4:=fun hu=>k51 a2 hu
   let p5:=fun hu=>k305 a2 hu
   let p6:=nn (fun hu=>k607 p3 hu p4 p5)
   let p7:=fun hu=>k57 p6 hu
   k634 a2 p2 a3 p7
  have k717:c 33 ≠ 0 → c 12 = 1 → c 1 ≠ 1 → c 27 ≠ 2 → c 18 ≠ 0 → c 37 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k708 hu a6
   let p1:=nn (fun hu=>k686 a3 hu a2)
   let p2:=fun hu=>k243 hu p1
   let p3:=nn (fun hu=>k30 a4 p2 hu)
   let p4:=fun hu=>k191 hu p3
   let p5:=fun hu=>k21 hu a1
   let p6:=fun hu=>k714 hu a0 p5 a2 a3 a4 a6
   let p7:=nn (fun hu=>k69 hu a5 p6)
   let p8:=fun hu=>k346 hu p7
   let p9:=fun hu=>k354 hu a6
   let p10:=nn (fun hu=>k67 p8 hu p9)
   let p11:=fun hu=>k350 p10 hu
   let p12:=nn (fun hu=>k690 p11 hu)
   let p13:=fun hu=>k275 hu p12
   let p14:=fun hu=>k716 hu p13 p1 a4 a6
   let p15:=fun hu=>k331 hu p10
   let p16:=nn (fun hu=>k58 p14 p15 hu)
   let p17:=fun hu=>k329 p16 hu
   let p18:=fun hu=>k609 hu p4 a2 p14 p17
   let p19:=fun hu=>k199 a1 hu
   let p20:=fun hu=>k626 p17 hu p19 a2 p14
   k52 p0 p18 p20
  have k718:c 12 = 1 → c 1 ≠ 1 → c 27 ≠ 2 → c 18 ≠ 0 → c 37 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k717 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k62 p0 hu
   let p2:=fun hu=>k199 a0 hu
   let p3:=nn (fun hu=>k715 p1 hu p2 a1 a2 a3 a5)
   let p4:=fun hu=>k708 hu a5
   let p5:=fun hu=>k327 hu p0
   let p6:=fun hu=>k626 p1 hu p2 a1 p5
   let p7:=nn (fun hu=>k52 p4 hu p6)
   k208 p3 p7
  have k719:c 52 ≠ 1 → c 18 ≠ 0 → c 27 ≠ 2 → c 1 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k114 a3 hu
   let p1:=fun hu=>k4 hu a3
   let p2:=fun hu=>k111 a3 hu
   let p3:=nn (fun hu=>k438 p1 a1 p2 a2 hu a4 a0)
   let p4:=fun hu=>k329 hu p3
   let p5:=nn (fun hu=>k58 hu p0 p4)
   let p6:=nn (fun hu=>k427 p5 hu a4)
   let p7:=nn (fun hu=>k607 p6 hu a2 a0)
   let p8:=fun hu=>k298 hu p7
   let p9:=fun hu=>k105 a3 hu
   let p10:=fun hu=>k57 p7 hu
   let p11:=fun hu=>k634 hu p9 a1 p10
   k48 p8 p11 a2
  have k720:c 20 ≠ 0 → c 12 ≠ 1 → c 53 = 2 → c 57 ≠ 2 → c 17 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k531 hu a3 a1
   let p1:=fun hu=>k605 hu p0 a1 a2 a0
   let p2:=fun hu=>k552 hu p0 p1
   k597 a5 a3 p1 p2 a2 a4 a0
  have k721:c 20 = 0 → c 42 ≠ 0 → c 17 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 hu a0
   let p1:=nn (fun hu=>k28 p0 a2 hu)
   let p2:=fun hu=>k235 p1 hu
   let p3:=nn (fun hu=>k78 a1 hu p2)
   let p4:=fun hu=>k254 a0 hu
   let p5:=nn (fun hu=>k661 a3 hu p4)
   let p6:=fun hu=>k364 p5 hu
   let p7:=nn (fun hu=>k691 hu p6)
   k377 p3 p7
  have k722:c 20 ≠ 0 → c 53 = 2 → c 52 = 1 → c 1 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k649 a2 hu a0
   let p1:=fun hu=>k91 a2 hu
   let p2:=fun hu=>k237 hu a2
   let p3:=fun hu=>k604 hu p1 p2
   k720 a0 p0 a1 p3 p2 a3
  have k723:c 52 = 1 → c 27 ≠ 2 → c 1 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k48 hu p0 a1)
   let p2:=fun hu=>k301 p1 hu
   let p3:=fun hu=>k237 hu a0
   let p4:=fun hu=>k721 hu p2 p3 a3
   let p5:=fun hu=>k298 p1 hu
   let p6:=nn (fun hu=>k490 a0 p5 hu)
   k722 p4 p6 a0 a2
  have k724:c 27 ≠ 2 → c 1 = 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k723 hu a0 a1 a2
   let p1:=nn (fun hu=>k719 p0 hu a0 a1 a2)
   let p2:=fun hu=>k242 p1 hu
   let p3:=nn (fun hu=>k48 p2 hu a0)
   let p4:=fun hu=>k299 p3 hu
   let p5:=fun hu=>k105 a1 hu
   let p6:=fun hu=>k32 p1 hu
   let p7:=fun hu=>k465 hu p5 p2 p6
   let p8:=nn (fun hu=>k55 hu p4 p7)
   let p9:=fun hu=>k4 hu a1
   let p10:=fun hu=>k245 p1 hu
   let p11:=fun hu=>k189 hu p1
   let p12:=fun hu=>k108 a1 hu
   let p13:=nn (fun hu=>k17 p11 p12 hu)
   let p14:=fun hu=>k170 hu p13
   let p15:=fun hu=>k563 hu p10 p14
   let p16:=fun hu=>k217 hu a2
   let p17:=nn (fun hu=>k688 hu p16)
   let p18:=fun hu=>k214 p17 hu
   let p19:=fun hu=>k560 hu p15 p18
   let p20:=nn (fun hu=>k691 p19 hu)
   let p21:=fun hu=>k302 p3 hu
   let p22:=fun hu=>k364 hu p20
   let p23:=nn (fun hu=>k661 a2 p22 hu)
   let p24:=fun hu=>k254 hu p23
   let p25:=nn (fun hu=>k398 p20 p21 p24 hu)
   let p26:=fun hu=>k241 p25 hu
   let p27:=fun hu=>k259 hu p20
   let p28:=nn (fun hu=>k35 p24 hu p27)
   let p29:=fun hu=>k196 hu p28
   let p30:=fun hu=>k531 hu p26 p29
   let p31:=nn (fun hu=>k712 p20 hu p26 a2)
   let p32:=fun hu=>k338 hu p31
   let p33:=fun hu=>k552 hu p30 p32
   let p34:=fun hu=>k29 hu p25
   let p35:=fun hu=>k720 p24 p29 hu p26 p34 a1
   k583 p8 p9 p33 p32 p5 p35
  have k725:c 55 = 2 → c 17 ≠ 1 → c 20 ≠ 0 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k724 hu a5 a0)
   let p1:=fun hu=>k300 p0 hu
   let p2:=fun hu=>k50 hu p0
   let p3:=nn (fun hu=>k584 hu p1 p2 a3)
   let p4:=fun hu=>k4 hu a5
   let p5:=fun hu=>k306 p0 hu
   let p6:=fun hu=>k604 hu p5 a1
   let p7:=fun hu=>k598 hu p6 a1 a2
   let p8:=fun hu=>k531 hu p6 p7
   let p9:=fun hu=>k713 p7 hu a4 p6
   let p10:=nn (fun hu=>k35 a2 hu p9)
   let p11:=fun hu=>k255 p10 hu
   let p12:=fun hu=>k105 a5 hu
   let p13:=nn (fun hu=>k480 a3 p1 hu p2 p12 a4)
   let p14:=fun hu=>k40 p13 hu
   let p15:=fun hu=>k162 hu p13
   let p16:=fun hu=>k589 hu p4 p8 p11 p7 p14 p15
   let p17:=fun hu=>k258 p10 hu
   let p18:=nn (fun hu=>k691 p17 hu)
   let p19:=nn (fun hu=>k712 p18 hu p6 a0)
   let p20:=fun hu=>k338 hu p19
   k583 p3 p4 p16 p20 p12 a3
  have k726:c 27 = 2 → c 27 ≠ 0 → c 17 ≠ 1 → c 20 ≠ 0 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=nn (fun hu=>k584 hu p0 a1 a4)
   let p2:=fun hu=>k4 hu a6
   let p3:=fun hu=>k306 a0 hu
   let p4:=fun hu=>k604 hu p3 a2
   let p5:=fun hu=>k598 hu p4 a2 a3
   let p6:=fun hu=>k531 hu p4 p5
   let p7:=fun hu=>k713 p5 hu a5 p4
   let p8:=nn (fun hu=>k35 a3 hu p7)
   let p9:=fun hu=>k255 p8 hu
   let p10:=fun hu=>k105 a6 hu
   let p11:=nn (fun hu=>k480 a4 p0 hu a1 p10 a5)
   let p12:=fun hu=>k40 p11 hu
   let p13:=fun hu=>k162 hu p11
   let p14:=fun hu=>k589 hu p2 p6 p9 p5 p12 p13
   let p15:=nn (fun hu=>k583 p1 p2 p14 hu p10 a4)
   let p16:=fun hu=>k294 hu p15
   let p17:=nn (fun hu=>k45 hu p16 p6)
   let p18:=fun hu=>k198 hu p17
   let p19:=fun hu=>k270 p11 hu
   let p20:=fun hu=>k114 a6 hu
   let p21:=nn (fun hu=>k58 p19 p20 hu)
   let p22:=fun hu=>k332 p21 hu
   let p23:=fun hu=>k725 hu a2 a3 a4 a5 a6
   let p24:=nn (fun hu=>k701 hu p22 p23)
   let p25:=fun hu=>k346 p24 hu
   let p26:=fun hu=>k338 p15 hu
   let p27:=nn (fun hu=>k69 p25 p26 hu)
   let p28:=fun hu=>k203 hu p27
   k20 p18 p5 p28
  have k727:c 36 ≠ 0 → c 21 ≠ 2 → c 34 ≠ 0 → c 42 ≠ 1 → c 55 ≠ 2 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k114 a7 hu
   let p1:=fun hu=>k460 hu a0 a4
   let p2:=fun hu=>k484 hu p0 p1 a0
   let p3:=fun hu=>k105 a7 hu
   let p4:=nn (fun hu=>k668 a1 hu a3 p2 a6 a5 p3)
   let p5:=fun hu=>k168 p4 hu
   let p6:=fun hu=>k108 a7 hu
   let p7:=nn (fun hu=>k690 hu p1)
   let p8:=fun hu=>k461 p7 a2 p0 a0 a3 hu a6
   k17 p5 p6 p8
  have k728:c 57 ≠ 2 → c 12 ≠ 1 → c 27 ≠ 0 → c 17 ≠ 1 → c 20 ≠ 0 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k105 a7 hu
   let p1:=fun hu=>k726 hu a2 a3 a4 a5 a6 a7
   let p2:=fun hu=>k713 a1 hu a6 a0
   let p3:=nn (fun hu=>k35 a4 hu p2)
   let p4:=fun hu=>k258 p3 hu
   let p5:=nn (fun hu=>k691 p4 hu)
   let p6:=fun hu=>k265 hu p5
   let p7:=nn (fun hu=>k48 a2 hu p1)
   let p8:=fun hu=>k302 p7 hu
   let p9:=fun hu=>k507 hu p8 a0 a5
   let p10:=fun hu=>k364 hu p5
   let p11:=fun hu=>k548 hu p9 p8 p10 p2
   let p12:=fun hu=>k725 hu a3 a4 a5 a6 a7
   let p13:=nn (fun hu=>k727 hu p6 p11 p8 p12 a5 a6 a7)
   let p14:=fun hu=>k330 hu p13
   let p15:=nn (fun hu=>k697 a7 hu p1 p14 a5)
   let p16:=fun hu=>k32 p15 hu
   let p17:=fun hu=>k465 hu p0 a2 p16
   let p18:=nn (fun hu=>k584 hu p17 a2 a5)
   let p19:=fun hu=>k4 hu a7
   let p20:=fun hu=>k531 hu a0 a1
   let p21:=fun hu=>k255 p3 hu
   let p22:=nn (fun hu=>k480 a5 p17 hu a2 p0 a6)
   let p23:=fun hu=>k40 p22 hu
   let p24:=fun hu=>k159 hu p15
   let p25:=fun hu=>k589 hu p19 p20 p21 a1 p23 p24
   let p26:=nn (fun hu=>k583 p18 p19 p25 hu p0 a5)
   let p27:=fun hu=>k294 hu p26
   let p28:=nn (fun hu=>k45 hu p27 p20)
   let p29:=fun hu=>k198 hu p28
   let p30:=fun hu=>k346 p13 hu
   let p31:=fun hu=>k338 p26 hu
   let p32:=nn (fun hu=>k69 p30 p31 hu)
   let p33:=fun hu=>k203 hu p32
   k20 p29 a1 p33
  have k729:c 12 ≠ 1 → c 27 ≠ 0 → c 17 ≠ 1 → c 20 ≠ 0 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k726 hu a1 a2 a3 a4 a5 a6
   let p1:=nn (fun hu=>k48 a1 hu p0)
   let p2:=fun hu=>k302 p1 hu
   let p3:=nn (fun hu=>k728 hu a0 a1 a2 a3 a4 a5 a6)
   let p4:=fun hu=>k241 hu p3
   let p5:=fun hu=>k398 hu p2 a3 p4
   let p6:=nn (fun hu=>k691 hu p5)
   let p7:=fun hu=>k114 a6 hu
   let p8:=fun hu=>k206 hu p3
   let p9:=nn (fun hu=>k20 hu a0 p8)
   let p10:=fun hu=>k201 p9 hu
   let p11:=nn (fun hu=>k547 p3 hu a0)
   let p12:=fun hu=>k295 p11 hu
   let p13:=fun hu=>k472 hu p7 p10 p12
   let p14:=fun hu=>k725 hu a2 a3 a4 a5 a6
   let p15:=nn (fun hu=>k701 hu p13 p14)
   let p16:=fun hu=>k352 p15 hu
   let p17:=nn (fun hu=>k94 p16 hu p14)
   let p18:=fun hu=>k291 hu p17
   let p19:=fun hu=>k258 hu p6
   let p20:=nn (fun hu=>k35 a3 p19 hu)
   let p21:=fun hu=>k256 p20 hu
   let p22:=nn (fun hu=>k43 hu p18 p21)
   let p23:=fun hu=>k287 p22 hu
   let p24:=nn (fun hu=>k560 p6 hu p23)
   let p25:=fun hu=>k330 hu p15
   let p26:=nn (fun hu=>k697 a6 hu p0 p25 a4)
   let p27:=fun hu=>k245 p26 hu
   let p28:=fun hu=>k189 hu p26
   let p29:=fun hu=>k108 a6 hu
   let p30:=nn (fun hu=>k17 p28 p29 hu)
   let p31:=fun hu=>k170 hu p30
   k563 p24 p27 p31
  have k730:c 36 = 0 → c 17 ≠ 1 → c 20 ≠ 0 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k330 hu a0
   let p1:=fun hu=>k114 a5 hu
   let p2:=nn (fun hu=>k58 p0 p1 hu)
   let p3:=fun hu=>k272 hu p2
   let p4:=fun hu=>k695 hu p3
   let p5:=nn (fun hu=>k92 p4 hu a3)
   let p6:=fun hu=>k325 hu p5
   let p7:=fun hu=>k277 hu p5
   let p8:=nn (fun hu=>k39 hu p7 p3)
   let p9:=fun hu=>k162 hu p8
   let p10:=fun hu=>k105 a5 hu
   let p11:=nn (fun hu=>k11 p9 p10 hu)
   let p12:=fun hu=>k167 p11 hu
   let p13:=nn (fun hu=>k55 hu p6 p12)
   let p14:=fun hu=>k298 hu p13
   let p15:=nn (fun hu=>k729 hu p14 a1 a2 a3 a4 a5)
   let p16:=fun hu=>k196 p15 hu
   let p17:=nn (fun hu=>k35 a2 p16 hu)
   let p18:=fun hu=>k259 p17 hu
   let p19:=nn (fun hu=>k691 hu p18)
   let p20:=fun hu=>k725 hu a1 a2 a3 a4 a5
   let p21:=fun hu=>k202 p15 hu
   let p22:=nn (fun hu=>k702 a0 p20 p21 hu)
   let p23:=fun hu=>k287 p22 hu
   let p24:=nn (fun hu=>k560 p19 hu p23)
   let p25:=fun hu=>k726 hu p14 a1 a2 a3 a4 a5
   let p26:=nn (fun hu=>k48 p14 hu p25)
   let p27:=nn (fun hu=>k634 p26 p10 hu p12)
   let p28:=fun hu=>k245 p27 hu
   let p29:=fun hu=>k189 hu p27
   let p30:=fun hu=>k108 a5 hu
   let p31:=nn (fun hu=>k17 p29 p30 hu)
   let p32:=fun hu=>k170 hu p31
   k563 p24 p28 p32
  have k731:c 37 ≠ 0 → c 17 ≠ 1 → c 20 ≠ 0 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k730 hu a1 a2 a3 a4 a5
   let p1:=fun hu=>k725 hu a1 a2 a3 a4 a5
   let p2:=nn (fun hu=>k701 p0 hu p1)
   let p3:=fun hu=>k348 p2 hu
   let p4:=nn (fun hu=>k69 a0 hu p3)
   let p5:=fun hu=>k202 hu p4
   let p6:=fun hu=>k114 a5 hu
   let p7:=nn (fun hu=>k472 p2 p6 a0 hu)
   let p8:=fun hu=>k400 p7 a0 hu
   let p9:=fun hu=>k713 p5 hu a4 p8
   let p10:=nn (fun hu=>k35 a2 hu p9)
   let p11:=fun hu=>k295 hu p7
   let p12:=nn (fun hu=>k729 p5 hu a1 a2 a3 a4 a5)
   let p13:=fun hu=>k49 p12 hu
   let p14:=fun hu=>k105 a5 hu
   let p15:=fun hu=>k460 hu p0 p1
   let p16:=fun hu=>k484 hu p6 p15 p0
   let p17:=nn (fun hu=>k489 a4 hu p13 p14 p16 a3)
   k654 p10 p11 p17
  have k732:c 42 ≠ 1 → c 21 ≠ 2 → c 36 ≠ 0 → c 55 ≠ 2 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k698 hu a0 a1
   k727 a2 a1 p0 a0 a3 a4 a5 a6
  have k733:c 17 ≠ 1 → c 20 ≠ 0 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k731 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k70 p0 hu
   let p2:=fun hu=>k284 hu p0
   let p3:=fun hu=>k725 hu a0 a1 a2 a3 a4
   let p4:=fun hu=>k670 hu p3 p2
   let p5:=fun hu=>k699 p4 hu
   let p6:=fun hu=>k730 hu a0 a1 a2 a3 a4
   let p7:=nn (fun hu=>k732 hu p5 p6 p3 a2 a3 a4)
   let p8:=fun hu=>k377 p7 hu
   let p9:=nn (fun hu=>k493 p1 p2 hu a1 p8 p3)
   let p10:=fun hu=>k200 p9 hu
   let p11:=fun hu=>k302 hu p7
   let p12:=fun hu=>k105 a4 hu
   let p13:=fun hu=>k114 a4 hu
   let p14:=fun hu=>k460 hu p6 p3
   let p15:=fun hu=>k484 hu p13 p14 p6
   let p16:=nn (fun hu=>k489 a3 hu p11 p12 p15 a2)
   let p17:=fun hu=>k654 hu p10 p16
   let p18:=fun hu=>k197 p9 hu
   k35 a1 p17 p18
  have k734:c 36 ≠ 0 → c 55 ≠ 2 → c 20 ≠ 0 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k733 hu a2 a3 a4 a5)
   let p1:=fun hu=>k234 p0 hu
   let p2:=nn (fun hu=>k732 p1 hu a0 a1 a3 a4 a5)
   let p3:=nn (fun hu=>k699 hu p2)
   let p4:=fun hu=>k114 a5 hu
   let p5:=fun hu=>k231 p0 hu
   let p6:=nn (fun hu=>k35 a2 p5 hu)
   let p7:=fun hu=>k38 hu p2
   let p8:=fun hu=>k653 p6 a1 p7 hu a3
   let p9:=fun hu=>k478 hu p4 p8 a0 a1
   k670 p3 a1 p9
  have k735:c 18 = 0 → c 21 = 2 → c 11 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k245 a0 hu
   let p1:=nn (fun hu=>k563 a1 p0 hu)
   let p2:=fun hu=>k189 hu a0
   let p3:=nn (fun hu=>k17 p2 a2 hu)
   k170 p1 p3
  have k736:c 55 ≠ 2 → c 20 ≠ 0 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k733 hu a1 a2 a3 a4)
   let p1:=fun hu=>k234 p0 hu
   let p2:=nn (fun hu=>k734 hu a0 a1 a2 a3 a4)
   let p3:=fun hu=>k330 hu p2
   let p4:=fun hu=>k114 a4 hu
   let p5:=nn (fun hu=>k58 p3 p4 hu)
   let p6:=fun hu=>k272 hu p5
   let p7:=fun hu=>k105 a4 hu
   let p8:=fun hu=>k29 p0 hu
   let p9:=fun hu=>k398 hu p1 a1 p8
   let p10:=nn (fun hu=>k691 hu p9)
   let p11:=fun hu=>k352 p2 hu
   let p12:=nn (fun hu=>k94 p11 hu a0)
   let p13:=fun hu=>k291 hu p12
   let p14:=fun hu=>k231 p0 hu
   let p15:=nn (fun hu=>k35 a1 p14 hu)
   let p16:=fun hu=>k256 p15 hu
   let p17:=nn (fun hu=>k43 hu p13 p16)
   let p18:=fun hu=>k287 p17 hu
   let p19:=nn (fun hu=>k560 p10 hu p18)
   let p20:=fun hu=>k108 a4 hu
   let p21:=fun hu=>k735 hu p19 p20
   let p22:=nn (fun hu=>k696 p6 a2 p7 hu p21)
   let p23:=fun hu=>k303 p22 hu
   let p24:=nn (fun hu=>k78 hu p1 p23)
   let p25:=fun hu=>k340 hu p24
   let p26:=fun hu=>k695 hu p6
   let p27:=nn (fun hu=>k92 p26 hu a2)
   let p28:=fun hu=>k277 hu p27
   let p29:=nn (fun hu=>k39 hu p28 p6)
   let p30:=fun hu=>k162 hu p29
   let p31:=nn (fun hu=>k11 p30 p7 hu)
   let p32:=fun hu=>k161 p31 hu
   let p33:=nn (fun hu=>k30 p21 hu p32)
   let p34:=fun hu=>k246 p33 hu
   let p35:=fun hu=>k262 p19 hu
   k64 p25 p34 p35
  have k737:c 20 ≠ 0 → c 53 ≠ 2 → c 52 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k733 hu a0 a1 a2 a3)
   let p1:=fun hu=>k234 p0 hu
   let p2:=nn (fun hu=>k736 hu a0 a1 a2 a3)
   let p3:=nn (fun hu=>k724 hu a3 p2)
   let p4:=fun hu=>k303 p3 hu
   let p5:=nn (fun hu=>k78 hu p1 p4)
   let p6:=fun hu=>k340 hu p5
   let p7:=fun hu=>k29 p0 hu
   let p8:=fun hu=>k398 hu p1 a0 p7
   let p9:=nn (fun hu=>k691 hu p8)
   let p10:=fun hu=>k217 hu p2
   let p11:=nn (fun hu=>k688 hu p10)
   let p12:=fun hu=>k214 p11 hu
   let p13:=nn (fun hu=>k560 p9 hu p12)
   let p14:=fun hu=>k108 a3 hu
   let p15:=fun hu=>k735 hu p13 p14
   let p16:=fun hu=>k244 hu p3
   let p17:=nn (fun hu=>k30 p15 hu p16)
   let p18:=fun hu=>k246 p17 hu
   let p19:=fun hu=>k262 p13 hu
   k64 p6 p18 p19
  have k738:c 18 = 2 → c 40 = 2 → c 53 ≠ 2 → c 1 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k105 a3 hu
   let p1:=fun hu=>k161 hu a0
   let p2:=nn (fun hu=>k11 hu p0 p1)
   let p3:=fun hu=>k165 p2 hu
   let p4:=fun hu=>k490 hu p3 a2
   let p5:=nn (fun hu=>k737 hu a2 p4 a3)
   let p6:=fun hu=>k244 a0 hu
   let p7:=fun hu=>k724 p6 a3 hu
   let p8:=nn (fun hu=>k670 a1 p7 hu)
   k254 p5 p8
  have k739:c 21 = 2 → c 53 ≠ 2 → c 1 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k108 a2 hu
   let p1:=fun hu=>k735 hu a0 p0
   let p2:=nn (fun hu=>k699 hu a0)
   let p3:=fun hu=>k738 hu p2 a1 a2
   let p4:=nn (fun hu=>k30 p1 hu p3)
   let p5:=fun hu=>k243 p4 hu
   let p6:=fun hu=>k246 p4 hu
   let p7:=fun hu=>k262 a0 hu
   let p8:=nn (fun hu=>k64 hu p6 p7)
   let p9:=fun hu=>k340 p8 hu
   let p10:=fun hu=>k265 a0 hu
   let p11:=nn (fun hu=>k691 hu p10)
   let p12:=fun hu=>k377 hu p11
   let p13:=nn (fun hu=>k78 p9 p12 hu)
   let p14:=fun hu=>k303 hu p13
   let p15:=nn (fun hu=>k48 hu p5 p14)
   let p16:=fun hu=>k298 p15 hu
   let p17:=fun hu=>k490 hu p16 a1
   let p18:=nn (fun hu=>k737 hu a1 p17 a2)
   let p19:=fun hu=>k724 p14 a2 hu
   let p20:=nn (fun hu=>k670 p2 p19 hu)
   k254 p18 p20
  have k740:c 18 ≠ 0 → c 27 ≠ 2 → c 53 ≠ 2 → c 1 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k105 a3 hu
   let p1:=nn (fun hu=>k696 hu a2 p0 a1 a0)
   let p2:=fun hu=>k164 hu p1
   let p3:=nn (fun hu=>k11 hu p0 p2)
   let p4:=fun hu=>k165 p3 hu
   let p5:=fun hu=>k490 hu p4 a2
   let p6:=nn (fun hu=>k737 hu a2 p5 a3)
   let p7:=fun hu=>k230 hu p6
   let p8:=fun hu=>k739 hu a2 a3
   let p9:=nn (fun hu=>k697 a3 a0 a1 hu a2)
   let p10:=fun hu=>k330 p9 hu
   let p11:=fun hu=>k724 a1 a3 hu
   let p12:=nn (fun hu=>k732 hu p8 p10 p11 a2 p5 a3)
   let p13:=fun hu=>k234 hu p12
   let p14:=nn (fun hu=>k28 p7 p13 hu)
   let p15:=fun hu=>k302 hu p12
   let p16:=fun hu=>k41 hu p1
   let p17:=nn (fun hu=>k489 p5 hu p15 p0 p16 a2)
   k238 p14 p17
  have k741:c 27 ≠ 2 → c 53 ≠ 2 → c 1 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k740 hu a0 a1 a2)
   let p1:=fun hu=>k242 p0 hu
   let p2:=nn (fun hu=>k48 p1 hu a0)
   let p3:=fun hu=>k305 p2 hu
   let p4:=nn (fun hu=>k737 hu a1 p3 a2)
   let p5:=fun hu=>k195 hu p4
   let p6:=fun hu=>k302 p2 hu
   let p7:=fun hu=>k739 hu a1 a2
   let p8:=fun hu=>k724 a0 a2 hu
   let p9:=nn (fun hu=>k732 p6 p7 hu p8 a1 p3 a2)
   let p10:=fun hu=>k254 p4 hu
   let p11:=nn (fun hu=>k702 p9 p8 hu p10)
   let p12:=fun hu=>k202 hu p11
   let p13:=nn (fun hu=>k20 p5 p12 hu)
   let p14:=fun hu=>k105 a2 hu
   let p15:=fun hu=>k32 p0 hu
   let p16:=fun hu=>k465 hu p14 p1 p15
   let p17:=nn (fun hu=>k584 hu p16 p1 a1)
   let p18:=fun hu=>k4 hu a2
   let p19:=fun hu=>k338 hu p11
   let p20:=nn (fun hu=>k583 p17 p18 hu p19 p14 a1)
   let p21:=fun hu=>k285 hu p11
   let p22:=nn (fun hu=>k480 a1 p16 hu p1 p14 p3)
   let p23:=fun hu=>k40 p22 hu
   let p24:=fun hu=>k159 hu p0
   let p25:=nn (fun hu=>k589 p20 p18 hu p21 p12 p23 p24)
   k200 p13 p25
  have k742:c 37 = 1 → c 12 ≠ 0 → c 53 ≠ 2 → c 1 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k4 hu a3
   let p1:=fun hu=>k202 hu a0
   let p2:=nn (fun hu=>k20 a1 p1 hu)
   let p3:=fun hu=>k200 p2 hu
   let p4:=fun hu=>k338 hu a0
   let p5:=fun hu=>k552 hu p3 p4
   let p6:=fun hu=>k105 a3 hu
   let p7:=fun hu=>k583 hu p0 p5 p4 p6 a2
   let p8:=nn (fun hu=>k741 hu a2 a3)
   let p9:=fun hu=>k300 p8 hu
   let p10:=fun hu=>k50 hu p8
   k584 p7 p9 p10 a2
  have k743:c 55 ≠ 2 → c 37 ≠ 1 → c 24 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k701 hu a3 a0)
   k702 p0 a0 a1 a2
  have k744:c 40 = 2 → c 21 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k75 hu a0
   let p1:=fun hu=>k560 hu a1 p0
   let p2:=fun hu=>k364 a0 hu
   k691 p1 p2
  have k745:c 55 = 2 → c 53 ≠ 2 → c 1 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k724 hu a2 a0)
   let p1:=fun hu=>k300 p0 hu
   let p2:=fun hu=>k50 hu p0
   let p3:=nn (fun hu=>k584 hu p1 p2 a1)
   let p4:=fun hu=>k4 hu a2
   let p5:=fun hu=>k739 hu a1 a2
   let p6:=fun hu=>k744 hu p5
   let p7:=nn (fun hu=>k661 a0 p6 hu)
   let p8:=fun hu=>k254 hu p7
   let p9:=fun hu=>k217 hu a0
   let p10:=nn (fun hu=>k688 hu p9)
   let p11:=fun hu=>k214 p10 hu
   let p12:=fun hu=>k560 hu p5 p11
   let p13:=fun hu=>k428 p0 p8 p12 hu
   let p14:=nn (fun hu=>k691 p12 hu)
   let p15:=nn (fun hu=>k712 p14 hu p13 a0)
   let p16:=nn (fun hu=>k742 p15 hu a1 a2)
   let p17:=fun hu=>k21 p16 hu
   let p18:=fun hu=>k531 hu p13 p17
   let p19:=fun hu=>k338 hu p15
   let p20:=fun hu=>k552 hu p18 p19
   let p21:=fun hu=>k105 a2 hu
   k583 p3 p4 p20 p19 p21 a1
  have k746:c 24 = 0 → c 53 ≠ 2 → c 1 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k254 hu a0
   let p1:=nn (fun hu=>k737 p0 a1 hu a2)
   let p2:=nn (fun hu=>k490 p1 hu a1)
   let p3:=fun hu=>k4 hu a2
   let p4:=nn (fun hu=>k741 hu a1 a2)
   let p5:=fun hu=>k287 a0 hu
   let p6:=fun hu=>k739 hu a1 a2
   let p7:=fun hu=>k744 hu p6
   let p8:=nn (fun hu=>k74 p5 hu p7)
   let p9:=fun hu=>k363 p8 hu
   let p10:=fun hu=>k428 p4 p0 p9 hu
   let p11:=fun hu=>k237 hu p1
   let p12:=fun hu=>k598 hu p10 p11 p0
   let p13:=fun hu=>k531 hu p10 p12
   let p14:=fun hu=>k44 a0 hu
   let p15:=fun hu=>k324 p2 hu
   let p16:=nn (fun hu=>k92 p15 hu a1)
   let p17:=fun hu=>k277 hu p16
   let p18:=fun hu=>k165 hu p2
   let p19:=fun hu=>k589 hu p3 p13 p14 p12 p17 p18
   let p20:=fun hu=>k105 a2 hu
   let p21:=nn (fun hu=>k583 p2 p3 p19 hu p20 a1)
   let p22:=fun hu=>k294 hu p21
   let p23:=nn (fun hu=>k45 hu p22 p13)
   let p24:=fun hu=>k198 hu p23
   let p25:=fun hu=>k284 a0 hu
   let p26:=fun hu=>k338 p21 hu
   let p27:=nn (fun hu=>k69 p25 p26 hu)
   let p28:=fun hu=>k203 hu p27
   k20 p24 p12 p28
  have k747:c 53 ≠ 2 → c 1 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k741 hu a0 a1)
   let p1:=fun hu=>k300 p0 hu
   let p2:=fun hu=>k50 hu p0
   let p3:=nn (fun hu=>k584 hu p1 p2 a0)
   let p4:=fun hu=>k4 hu a1
   let p5:=fun hu=>k324 p3 hu
   let p6:=nn (fun hu=>k92 p5 hu a0)
   let p7:=fun hu=>k277 hu p6
   let p8:=fun hu=>k165 hu p3
   let p9:=fun hu=>k105 a1 hu
   let p10:=nn (fun hu=>k11 p8 p9 hu)
   let p11:=fun hu=>k164 p10 hu
   let p12:=nn (fun hu=>k39 hu p7 p11)
   let p13:=fun hu=>k270 p12 hu
   let p14:=fun hu=>k114 a1 hu
   let p15:=nn (fun hu=>k58 p13 p14 hu)
   let p16:=fun hu=>k332 p15 hu
   let p17:=fun hu=>k745 hu a0 a1
   let p18:=nn (fun hu=>k701 hu p16 p17)
   let p19:=fun hu=>k746 hu a0 a1
   let p20:=nn (fun hu=>k702 p18 p17 hu p19)
   let p21:=fun hu=>k338 hu p20
   let p22:=nn (fun hu=>k583 p3 p4 hu p21 p9 a0)
   let p23:=fun hu=>k285 hu p20
   let p24:=nn (fun hu=>k742 p20 hu a0 a1)
   let p25:=fun hu=>k21 p24 hu
   let p26:=nn (fun hu=>k589 p22 p4 hu p23 p25 p7 p8)
   let p27:=nn (fun hu=>k531 p26 hu p25)
   let p28:=fun hu=>k306 p0 hu
   let p29:=fun hu=>k195 p24 hu
   let p30:=nn (fun hu=>k737 p29 a0 hu a1)
   let p31:=fun hu=>k237 hu p30
   k604 p27 p28 p31
  have k748:c 37 = 1 → c 20 ≠ 0 → c 24 ≠ 0 → c 1 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k105 a3 hu
   let p1:=fun hu=>k285 hu a0
   let p2:=nn (fun hu=>k43 a2 p1 hu)
   let p3:=fun hu=>k256 hu p2
   let p4:=nn (fun hu=>k35 a1 hu p3)
   let p5:=fun hu=>k258 p4 hu
   let p6:=fun hu=>k202 hu a0
   let p7:=nn (fun hu=>k747 hu a3)
   let p8:=fun hu=>k231 hu p4
   let p9:=nn (fun hu=>k720 a1 p6 p7 hu p8 a3)
   let p10:=fun hu=>k241 hu p9
   let p11:=fun hu=>k289 p2 hu
   let p12:=fun hu=>k699 p11 hu
   let p13:=fun hu=>k450 hu p5 a1 p10 p12
   let p14:=fun hu=>k428 hu a1 p5 p9
   let p15:=fun hu=>k471 hu p13 p14 p5 a1 p10
   let p16:=fun hu=>k326 hu p7
   let p17:=fun hu=>k634 hu p0 p15 p16
   let p18:=nn (fun hu=>k48 hu p17 p14)
   let p19:=fun hu=>k722 a1 p7 hu a3
   let p20:=nn (fun hu=>k607 p7 hu p14 p19)
   k298 p18 p20
  have k749:c 55 ≠ 2 → c 37 ≠ 1 → c 24 ≠ 0 → c 1 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k747 hu a3)
   let p1:=nn (fun hu=>k743 a0 a1 a2 hu)
   let p2:=fun hu=>k351 p1 hu
   let p3:=nn (fun hu=>k481 p0 hu p2)
   let p4:=fun hu=>k114 a3 hu
   let p5:=fun hu=>k702 hu a0 a1 a2
   k484 p3 p4 p2 p5
  have k750:c 55 = 2 → c 24 ≠ 0 → c 1 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k661 a0 hu a1)
   let p1:=nn (fun hu=>k744 p0 hu)
   let p2:=fun hu=>k108 a2 hu
   let p3:=fun hu=>k735 hu p1 p2
   let p4:=nn (fun hu=>k724 hu a2 a0)
   let p5:=fun hu=>k244 hu p4
   let p6:=nn (fun hu=>k30 p3 hu p5)
   let p7:=fun hu=>k246 p6 hu
   let p8:=fun hu=>k262 p1 hu
   let p9:=nn (fun hu=>k64 hu p7 p8)
   let p10:=fun hu=>k265 p1 hu
   let p11:=nn (fun hu=>k691 hu p10)
   let p12:=fun hu=>k377 hu p11
   let p13:=fun hu=>k303 p4 hu
   let p14:=nn (fun hu=>k78 hu p12 p13)
   k340 p9 p14
  have k751:c 24 ≠ 0 → c 1 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k750 hu a0 a1
   let p1:=nn (fun hu=>k749 p0 hu a0 a1)
   let p2:=nn (fun hu=>k748 p1 hu a0 a1)
   let p3:=fun hu=>k195 hu p2
   let p4:=fun hu=>k202 hu p1
   let p5:=nn (fun hu=>k20 p3 p4 hu)
   let p6:=fun hu=>k70 hu p1
   let p7:=fun hu=>k338 hu p1
   let p8:=nn (fun hu=>k747 hu a1)
   let p9:=nn (fun hu=>k595 a1 p6 p7 hu p8)
   let p10:=nn (fun hu=>k552 p9 hu p7)
   k200 p5 p10
  have k752:c 27 = 2 → c 57 = 2 → c 1 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 a0 hu
   let p1:=nn (fun hu=>k604 a1 p0 hu)
   let p2:=fun hu=>k234 p1 hu
   let p3:=fun hu=>k303 a0 hu
   let p4:=nn (fun hu=>k78 hu p2 p3)
   let p5:=fun hu=>k340 hu p4
   let p6:=nn (fun hu=>k751 hu a2)
   let p7:=fun hu=>k254 hu p6
   let p8:=nn (fun hu=>k428 a0 p7 hu a1)
   let p9:=fun hu=>k287 p6 hu
   let p10:=nn (fun hu=>k560 p8 hu p9)
   let p11:=fun hu=>k108 a2 hu
   let p12:=fun hu=>k735 hu p10 p11
   let p13:=fun hu=>k244 hu a0
   let p14:=nn (fun hu=>k30 p12 hu p13)
   let p15:=fun hu=>k246 p14 hu
   let p16:=fun hu=>k262 p10 hu
   k64 p5 p15 p16
  have k753:c 57 = 2 → c 1 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k751 hu a1)
   let p1:=fun hu=>k287 p0 hu
   let p2:=nn (fun hu=>k747 hu a1)
   let p3:=fun hu=>k752 hu a0 a1
   let p4:=fun hu=>k283 hu a0
   let p5:=nn (fun hu=>k689 hu p4)
   let p6:=fun hu=>k280 p5 hu
   let p7:=nn (fun hu=>k607 p2 hu p3 p6)
   let p8:=fun hu=>k298 hu p7
   let p9:=nn (fun hu=>k48 p8 hu p3)
   let p10:=fun hu=>k105 a1 hu
   let p11:=fun hu=>k326 hu p2
   let p12:=nn (fun hu=>k634 p9 p10 hu p11)
   let p13:=fun hu=>k108 a1 hu
   let p14:=fun hu=>k735 p12 hu p13
   let p15:=fun hu=>k744 hu p14
   let p16:=nn (fun hu=>k74 p1 hu p15)
   let p17:=fun hu=>k302 p9 hu
   let p18:=fun hu=>k254 hu p0
   let p19:=fun hu=>k241 hu a0
   let p20:=fun hu=>k398 hu p17 p18 p19
   let p21:=nn (fun hu=>k691 hu p20)
   k363 p16 p21
  have k754:c 27 ≠ 2 → c 27 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k751 hu a2)
   let p1:=fun hu=>k254 hu p0
   let p2:=nn (fun hu=>k747 hu a2)
   let p3:=nn (fun hu=>k48 hu a1 a0)
   let p4:=fun hu=>k298 p3 hu
   let p5:=nn (fun hu=>k607 p2 p4 a0 hu)
   k722 p1 p2 p5 a2
  have k755:c 12 = 1 → c 1 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k753 hu a1
   let p1:=nn (fun hu=>k751 hu a1)
   let p2:=fun hu=>k254 hu p1
   let p3:=nn (fun hu=>k598 a0 p0 hu p2)
   let p4:=fun hu=>k234 p3 hu
   let p5:=fun hu=>k105 a1 hu
   let p6:=fun hu=>k196 a0 hu
   let p7:=nn (fun hu=>k35 p2 p6 hu)
   let p8:=fun hu=>k259 p7 hu
   let p9:=nn (fun hu=>k691 hu p8)
   let p10:=fun hu=>k287 p1 hu
   let p11:=nn (fun hu=>k560 p9 hu p10)
   let p12:=fun hu=>k108 a1 hu
   let p13:=fun hu=>k735 hu p11 p12
   let p14:=nn (fun hu=>k747 hu a1)
   let p15:=fun hu=>k326 hu p14
   let p16:=fun hu=>k634 hu p5 p13 p15
   let p17:=nn (fun hu=>k754 hu p16 a1)
   let p18:=fun hu=>k303 p17 hu
   let p19:=nn (fun hu=>k78 hu p4 p18)
   let p20:=fun hu=>k340 hu p19
   let p21:=fun hu=>k244 hu p17
   let p22:=nn (fun hu=>k30 p13 hu p21)
   let p23:=fun hu=>k246 p22 hu
   let p24:=fun hu=>k262 p11 hu
   k64 p20 p23 p24
  have k756:c 20 ≠ 0 → c 1 = 1 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k755 hu a1
   let p1:=fun hu=>k753 hu a1
   let p2:=nn (fun hu=>k720 a0 p0 a2 p1 hu a1)
   let p3:=fun hu=>k722 a0 a2 hu a1
   let p4:=fun hu=>k713 p0 hu p3 p1
   let p5:=nn (fun hu=>k35 a0 hu p4)
   k231 p2 p5
  have k757:c 1 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k747 hu a0)
   let p1:=nn (fun hu=>k756 hu a0 p0)
   let p2:=nn (fun hu=>k751 hu a0)
   k254 p1 p2
  have k758:c 28 ≠ 0 → c 13 ≠ 2 → c 21 ≠ 2 → c 52 ≠ 2 → c 25 ≠ 2 → c 12 ≠ 1 → c 20 ≠ 0 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k757 hu
   let p1:=nn (fun hu=>k711 hu p0 a0 a1 a3 a4 a5 a6 a7 a2)
   let p2:=nn (fun hu=>k482 p1 hu a2)
   let p3:=fun hu=>k168 p2 hu
   let p4:=fun hu=>k65 hu p1
   let p5:=fun hu=>k497 hu a2 p4 a0
   let p6:=fun hu=>k582 hu a1 a0 p5
   let p7:=nn (fun hu=>k3 p6 p0 hu)
   let p8:=fun hu=>k109 p7 hu
   k17 p3 p5 p8
  have k759:c 33 ≠ 1 → c 20 = 1 → c 25 ≠ 2 → c 12 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k555 hu a2 a0
   let p1:=fun hu=>k552 hu a2 a0
   let p2:=fun hu=>k654 a1 a2 hu
   let p3:=fun hu=>k255 a1 hu
   let p4:=nn (fun hu=>k758 p0 p1 hu p2 a2 a3 a4 p3)
   let p5:=fun hu=>k258 a1 hu
   let p6:=nn (fun hu=>k691 p5 hu)
   k265 p4 p6
  have k760:c 20 = 1 → c 57 ≠ 2 → c 12 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k531 hu a1 a2
   let p1:=nn (fun hu=>k759 hu a0 p0 a2 a3)
   let p2:=fun hu=>k211 hu p1
   let p3:=fun hu=>k255 a0 hu
   let p4:=fun hu=>k338 p1 hu
   let p5:=fun hu=>k294 hu p1
   let p6:=nn (fun hu=>k45 hu p5 p0)
   let p7:=fun hu=>k198 hu p6
   let p8:=nn (fun hu=>k20 p7 a2 hu)
   let p9:=fun hu=>k203 p8 hu
   let p10:=nn (fun hu=>k69 hu p4 p9)
   let p11:=fun hu=>k346 hu p10
   let p12:=fun hu=>k258 a0 hu
   let p13:=nn (fun hu=>k691 p12 hu)
   let p14:=fun hu=>k712 p13 p4 a1 hu
   let p15:=fun hu=>k460 hu p11 p14
   let p16:=nn (fun hu=>k690 hu p15)
   let p17:=fun hu=>k274 hu p16
   let p18:=fun hu=>k588 hu p2 p0 p3 a2 p17
   let p19:=fun hu=>k757 hu
   let p20:=fun hu=>k284 hu p10
   let p21:=fun hu=>k703 p14 p4 p20 hu p19
   let p22:=fun hu=>k265 hu p13
   let p23:=fun hu=>k654 a0 p0 hu
   let p24:=nn (fun hu=>k758 p21 hu p22 p23 p0 a2 a3 p3)
   let p25:=fun hu=>k112 hu p24
   k3 p18 p19 p25
  have k761:c 57 ≠ 2 → c 12 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k760 hu a0 a1 a2
   let p1:=nn (fun hu=>k35 a2 p0 hu)
   let p2:=nn (fun hu=>k713 a1 p1 hu a0)
   let p3:=fun hu=>k305 hu p2
   let p4:=fun hu=>k757 hu
   let p5:=nn (fun hu=>k686 hu p3 p4)
   let p6:=nn (fun hu=>k553 p1 hu a0 a1)
   let p7:=fun hu=>k233 p6 hu
   let p8:=fun hu=>k259 p1 hu
   let p9:=nn (fun hu=>k691 hu p8)
   let p10:=fun hu=>k377 hu p9
   let p11:=nn (fun hu=>k78 p7 p10 hu)
   k303 p5 p11
  have k762:c 21 ≠ 2 → c 20 = 2 → c 37 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k744 hu a0
   let p1:=fun hu=>k259 a1 hu
   let p2:=nn (fun hu=>k691 hu p1)
   let p3:=nn (fun hu=>k560 p2 a0 hu)
   let p4:=fun hu=>k287 hu p3
   let p5:=fun hu=>k661 hu p0 p4
   let p6:=fun hu=>k256 a1 hu
   let p7:=nn (fun hu=>k43 p4 hu p6)
   let p8:=fun hu=>k285 p7 hu
   let p9:=nn (fun hu=>k743 p5 p8 p4 hu)
   let p10:=nn (fun hu=>k69 a2 p8 hu)
   k348 p9 p10
  have k763:c 27 = 2 → c 20 = 2 → c 37 ≠ 0 → c 25 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k762 hu a1 a2)
   let p1:=fun hu=>k259 a1 hu
   let p2:=nn (fun hu=>k691 hu p1)
   let p3:=fun hu=>k377 hu p2
   let p4:=fun hu=>k303 a0 hu
   let p5:=nn (fun hu=>k78 hu p3 p4)
   let p6:=fun hu=>k340 hu p5
   let p7:=nn (fun hu=>k563 p0 p6 hu)
   let p8:=fun hu=>k175 p7 hu
   let p9:=nn (fun hu=>k692 hu p8)
   let p10:=fun hu=>k310 hu p9
   let p11:=fun hu=>k262 p0 hu
   let p12:=nn (fun hu=>k64 p6 hu p11)
   let p13:=fun hu=>k246 hu p12
   let p14:=fun hu=>k244 hu a0
   let p15:=nn (fun hu=>k30 hu p13 p14)
   let p16:=nn (fun hu=>k735 p15 p0 hu)
   let p17:=fun hu=>k193 p16 hu
   let p18:=fun hu=>k496 hu p17
   let p19:=nn (fun hu=>k52 p10 p18 hu)
   let p20:=fun hu=>k185 hu a3
   let p21:=nn (fun hu=>k538 p19 p20 hu)
   let p22:=fun hu=>k295 a3 hu
   let p23:=fun hu=>k757 hu
   let p24:=nn (fun hu=>k625 p21 p22 p23 hu)
   let p25:=fun hu=>k270 hu p24
   let p26:=fun hu=>k159 hu p15
   let p27:=fun hu=>k110 hu p21
   let p28:=nn (fun hu=>k3 p27 p23 hu)
   let p29:=fun hu=>k106 p28 hu
   let p30:=nn (fun hu=>k11 p26 hu p29)
   let p31:=fun hu=>k163 p30 hu
   let p32:=fun hu=>k330 p24 hu
   let p33:=fun hu=>k170 p7 hu
   let p34:=nn (fun hu=>k683 a3 hu p10 p33 p23)
   let p35:=fun hu=>k328 hu p34
   let p36:=fun hu=>k472 hu p35 a2 p22
   let p37:=nn (fun hu=>k701 p32 p36 hu)
   let p38:=nn (fun hu=>k427 p24 hu p37)
   let p39:=nn (fun hu=>k481 p38 p25 hu)
   let p40:=fun hu=>k275 hu p39
   k39 p25 p31 p40
  have k764:c 18 = 0 → c 55 = 2 → c 21 = 2 → c 25 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k159 hu a0
   let p1:=fun hu=>k708 hu a1
   let p2:=nn (fun hu=>k735 a0 a2 hu)
   let p3:=fun hu=>k193 p2 hu
   let p4:=fun hu=>k496 hu p3
   let p5:=nn (fun hu=>k52 p1 p4 hu)
   let p6:=fun hu=>k185 hu a3
   let p7:=nn (fun hu=>k538 p5 p6 hu)
   let p8:=fun hu=>k110 hu p7
   let p9:=fun hu=>k757 hu
   let p10:=nn (fun hu=>k3 p8 p9 hu)
   let p11:=fun hu=>k106 p10 hu
   let p12:=nn (fun hu=>k11 p0 hu p11)
   let p13:=fun hu=>k295 a3 hu
   let p14:=nn (fun hu=>k625 p7 p13 p9 hu)
   let p15:=fun hu=>k270 hu p14
   let p16:=nn (fun hu=>k427 p14 hu a1)
   let p17:=nn (fun hu=>k481 p16 p15 hu)
   let p18:=fun hu=>k275 hu p17
   let p19:=nn (fun hu=>k39 p15 hu p18)
   k163 p12 p19
  have k765:c 55 = 2 → c 27 ≠ 2 → c 21 = 2 → c 25 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k708 hu a0
   let p1:=fun hu=>k295 a3 hu
   let p2:=fun hu=>k46 hu a3
   let p3:=fun hu=>k724 a1 hu a0
   let p4:=fun hu=>k764 hu a0 a2 a3
   let p5:=nn (fun hu=>k715 p1 hu p2 p3 a1 p4 a0)
   let p6:=fun hu=>k208 p5 hu
   let p7:=fun hu=>k185 hu a3
   let p8:=fun hu=>k24 hu p5
   let p9:=fun hu=>k538 hu p7 p8
   k52 p0 p6 p9
  have k766:c 11 ≠ 2 → c 28 ≠ 0 → c 24 = 0 → c 55 ≠ 2 → c 25 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k757 hu
   let p1:=nn (fun hu=>k683 a4 hu a1 a0 p0)
   let p2:=fun hu=>k328 hu p1
   let p3:=fun hu=>k295 a4 hu
   let p4:=nn (fun hu=>k478 a2 p2 p3 hu a3)
   let p5:=fun hu=>k330 hu p4
   let p6:=fun hu=>k609 hu a0 p0 p5 p3
   let p7:=fun hu=>k46 hu a4
   let p8:=fun hu=>k626 p3 hu p7 p0 p5
   k52 a1 p6 p8
  have k767:c 11 = 2 → c 18 ≠ 1 → c 21 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k19 hu a0
   let p1:=fun hu=>k735 hu a2 p0
   let p2:=fun hu=>k191 a0 hu
   k30 p1 a1 p2
  have k768:c 20 = 2 → c 37 ≠ 0 → c 25 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k762 hu a0 a1)
   let p1:=fun hu=>k267 p0 hu
   let p2:=nn (fun hu=>k693 hu p1)
   let p3:=fun hu=>k176 hu p2
   let p4:=fun hu=>k763 hu a0 a1 a2
   let p5:=fun hu=>k757 hu
   let p6:=nn (fun hu=>k686 p4 hu p5)
   let p7:=fun hu=>k243 hu p6
   let p8:=fun hu=>k767 hu p7 p0
   let p9:=nn (fun hu=>k699 hu p0)
   let p10:=fun hu=>k765 hu p4 p0 a2
   let p11:=nn (fun hu=>k670 p9 p10 hu)
   let p12:=nn (fun hu=>k766 p8 hu p11 p10 a2)
   let p13:=fun hu=>k310 p12 hu
   let p14:=nn (fun hu=>k692 p13 hu)
   let p15:=fun hu=>k175 hu p14
   let p16:=nn (fun hu=>k14 p3 hu p15)
   let p17:=nn (fun hu=>k559 p0 p12 hu p5)
   let p18:=fun hu=>k13 hu p17
   let p19:=fun hu=>k167 p17 hu
   let p20:=nn (fun hu=>k634 p6 p18 hu p19)
   let p21:=nn (fun hu=>k735 p20 p0 hu)
   k169 p16 p21
  have k769:c 12 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k761 hu a0 a1)
   let p1:=fun hu=>k206 hu p0
   let p2:=nn (fun hu=>k20 hu a0 p1)
   let p3:=fun hu=>k201 p2 hu
   let p4:=nn (fun hu=>k547 p0 hu a0)
   let p5:=fun hu=>k768 hu p3 p4
   let p6:=nn (fun hu=>k35 a1 hu p5)
   let p7:=fun hu=>k258 p6 hu
   let p8:=nn (fun hu=>k691 p7 hu)
   let p9:=fun hu=>k428 hu a1 p7 p0
   let p10:=fun hu=>k757 hu
   let p11:=nn (fun hu=>k686 p9 hu p10)
   let p12:=fun hu=>k302 p11 hu
   let p13:=fun hu=>k241 hu p0
   k398 p8 p12 a1 p13
  have k770:c 21 = 2 → c 27 ≠ 2 → c 24 ≠ 0 → c 25 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k699 hu a0)
   let p1:=fun hu=>k765 hu a1 a0 a3
   k670 p0 p1 a2
  have k771:c 27 = 1 → c 25 = 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k51 a0 hu
   let p1:=nn (fun hu=>k769 hu a2)
   let p2:=fun hu=>k196 p1 hu
   let p3:=nn (fun hu=>k35 a2 p2 hu)
   let p4:=nn (fun hu=>k768 p3 hu a1)
   let p5:=fun hu=>k284 hu p4
   let p6:=fun hu=>k770 hu p0 p5 a1
   let p7:=fun hu=>k259 p3 hu
   let p8:=nn (fun hu=>k691 hu p7)
   let p9:=fun hu=>k264 hu p8
   let p10:=nn (fun hu=>k37 hu p9 p6)
   let p11:=fun hu=>k260 p10 hu
   let p12:=fun hu=>k744 hu p6
   let p13:=fun hu=>k661 hu p12 p5
   let p14:=fun hu=>k202 p1 hu
   let p15:=fun hu=>k757 hu
   let p16:=fun hu=>k703 p13 p14 p5 hu p15
   let p17:=fun hu=>k497 hu p6 p11 p16
   let p18:=fun hu=>k346 hu p4
   let p19:=nn (fun hu=>k701 p18 hu p13)
   let p20:=fun hu=>k351 p19 hu
   let p21:=nn (fun hu=>k690 hu p20)
   let p22:=fun hu=>k337 hu p4
   let p23:=fun hu=>k295 a1 hu
   let p24:=nn (fun hu=>k61 p22 hu p23)
   let p25:=fun hu=>k328 hu p24
   let p26:=fun hu=>k302 a0 hu
   let p27:=fun hu=>k305 a0 hu
   let p28:=fun hu=>k461 p21 p11 p25 p18 p26 hu p27
   let p29:=nn (fun hu=>k17 hu p17 p28)
   let p30:=fun hu=>k189 p29 hu
   let p31:=fun hu=>k168 hu p29
   let p32:=fun hu=>k482 hu p31 p6
   k709 a0 p30 p32 p6
  have k772:c 21 ≠ 2 → c 25 = 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k769 hu a2)
   let p1:=fun hu=>k196 p0 hu
   let p2:=nn (fun hu=>k35 a2 p1 hu)
   let p3:=fun hu=>k259 p2 hu
   let p4:=nn (fun hu=>k691 hu p3)
   let p5:=fun hu=>k377 hu p4
   let p6:=fun hu=>k698 hu p5 a0
   let p7:=fun hu=>k744 hu a0
   let p8:=nn (fun hu=>k762 a0 p2 hu)
   let p9:=fun hu=>k284 hu p8
   let p10:=fun hu=>k661 hu p7 p9
   let p11:=fun hu=>k202 p0 hu
   let p12:=fun hu=>k757 hu
   let p13:=fun hu=>k703 p10 p11 p9 hu p12
   let p14:=fun hu=>k497 hu a0 p6 p13
   let p15:=fun hu=>k346 hu p8
   let p16:=nn (fun hu=>k701 p15 hu p10)
   let p17:=fun hu=>k351 p16 hu
   let p18:=nn (fun hu=>k690 hu p17)
   let p19:=fun hu=>k337 hu p8
   let p20:=fun hu=>k295 a1 hu
   let p21:=nn (fun hu=>k61 p19 hu p20)
   let p22:=fun hu=>k328 hu p21
   let p23:=fun hu=>k649 hu p0 a2
   let p24:=fun hu=>k461 p18 p6 p22 p15 p5 hu p23
   let p25:=nn (fun hu=>k17 hu p14 p24)
   let p26:=fun hu=>k484 hu p22 p17 p15
   let p27:=fun hu=>k481 hu p26 p17
   let p28:=fun hu=>k771 hu a1 a2
   let p29:=nn (fun hu=>k686 hu p28 p12)
   let p30:=fun hu=>k306 p29 hu
   let p31:=fun hu=>k580 p23 p17 p15 p11 hu p27 p30 p28
   let p32:=fun hu=>k244 hu p29
   let p33:=nn (fun hu=>k30 hu p31 p32)
   k189 p25 p33
  have k773:c 25 = 2 → c 20 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k772 hu a0 a1)
   let p1:=nn (fun hu=>k699 hu p0)
   let p2:=nn (fun hu=>k769 hu a1)
   let p3:=fun hu=>k196 p2 hu
   let p4:=nn (fun hu=>k35 a1 p3 hu)
   let p5:=nn (fun hu=>k768 p4 hu a0)
   let p6:=fun hu=>k284 hu p5
   let p7:=nn (fun hu=>k670 p1 hu p6)
   let p8:=fun hu=>k764 hu p7 p0 a0
   let p9:=fun hu=>k771 hu a0 a1
   let p10:=fun hu=>k757 hu
   let p11:=nn (fun hu=>k686 hu p9 p10)
   let p12:=fun hu=>k244 hu p11
   let p13:=nn (fun hu=>k30 p8 hu p12)
   let p14:=fun hu=>k265 p0 hu
   let p15:=nn (fun hu=>k691 hu p14)
   let p16:=fun hu=>k377 hu p15
   let p17:=fun hu=>k303 p11 hu
   let p18:=nn (fun hu=>k78 hu p16 p17)
   let p19:=fun hu=>k340 hu p18
   let p20:=fun hu=>k262 p0 hu
   let p21:=nn (fun hu=>k64 p19 hu p20)
   k246 p13 p21
  have k774:c 31 ≠ 0 → c 31 ≠ 1 → c 28 = 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k58 a0 a1 hu)
   let p1:=fun hu=>k329 p0 hu
   let p2:=nn (fun hu=>k626 p1 a2 a3 hu a0)
   k757 p2
  have k775:c 36 = 1 → c 28 = 2 → c 7 ≠ 0 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k331 hu a0
   let p1:=nn (fun hu=>k774 hu p0 a1 a3)
   let p2:=fun hu=>k270 hu p1
   let p3:=fun hu=>k350 a0 hu
   let p4:=nn (fun hu=>k690 p3 hu)
   let p5:=fun hu=>k275 hu p4
   let p6:=nn (fun hu=>k39 p2 hu p5)
   let p7:=fun hu=>k163 hu p6
   let p8:=fun hu=>k113 hu p1
   let p9:=fun hu=>k757 hu
   let p10:=nn (fun hu=>k3 p8 p9 hu)
   let p11:=fun hu=>k106 p10 hu
   k11 a2 p7 p11
  have k776:c 36 = 0 → c 8 = 2 → c 12 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k346 a0 hu
   let p1:=fun hu=>k202 a2 hu
   let p2:=nn (fun hu=>k69 p0 p1 hu)
   let p3:=fun hu=>k21 hu a2
   let p4:=fun hu=>k175 a1 hu
   let p5:=nn (fun hu=>k692 hu p4)
   let p6:=fun hu=>k310 hu p5
   let p7:=fun hu=>k330 hu a0
   let p8:=fun hu=>k170 a1 hu
   let p9:=fun hu=>k755 a2 hu
   k679 p2 p3 p6 p7 p8 p9
  have k777:c 21 = 2 → c 34 ≠ 0 → c 18 ≠ 2 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k699 hu a0)
   let p1:=nn (fun hu=>k563 a0 a1 hu)
   let p2:=fun hu=>k776 hu p1 a3
   let p3:=fun hu=>k175 p1 hu
   let p4:=nn (fun hu=>k692 hu p3)
   let p5:=fun hu=>k310 hu p4
   let p6:=fun hu=>k262 a0 hu
   let p7:=nn (fun hu=>k64 a1 hu p6)
   let p8:=fun hu=>k246 hu p7
   let p9:=nn (fun hu=>k30 hu p8 a2)
   let p10:=nn (fun hu=>k735 p9 a0 hu)
   let p11:=fun hu=>k193 p10 hu
   let p12:=fun hu=>k496 hu p11
   let p13:=nn (fun hu=>k52 p5 p12 hu)
   let p14:=fun hu=>k159 hu p9
   let p15:=fun hu=>k199 a3 hu
   let p16:=fun hu=>k775 hu p13 p14 p15
   let p17:=nn (fun hu=>k67 p2 p16 hu)
   let p18:=fun hu=>k354 p17 hu
   let p19:=nn (fun hu=>k670 p0 p18 hu)
   let p20:=fun hu=>k202 a3 hu
   let p21:=fun hu=>k348 p17 hu
   let p22:=nn (fun hu=>k69 hu p20 p21)
   k284 p19 p22
  have k778:c 22 = 0 → c 11 ≠ 1 → c 39 ≠ 2 → c 36 ≠ 0 → c 18 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k484 a0 hu a2 a3)
   let p1:=fun hu=>k328 p0 hu
   let p2:=fun hu=>k757 hu
   let p3:=fun hu=>k162 hu a0
   let p4:=fun hu=>k596 hu a1 a4 p3
   let p5:=nn (fun hu=>k3 hu p2 p4)
   let p6:=fun hu=>k662 hu a1 p5
   k61 a5 p1 p6
  have k779:c 27 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k757 hu
   let p1:=nn (fun hu=>k769 hu a1)
   let p2:=fun hu=>k196 p1 hu
   let p3:=nn (fun hu=>k35 a1 p2 hu)
   let p4:=fun hu=>k259 p3 hu
   let p5:=nn (fun hu=>k691 hu p4)
   let p6:=fun hu=>k377 hu p5
   let p7:=nn (fun hu=>k686 hu a0 p0)
   let p8:=fun hu=>k303 p7 hu
   let p9:=nn (fun hu=>k78 hu p6 p8)
   let p10:=fun hu=>k340 hu p9
   let p11:=fun hu=>k244 hu p7
   let p12:=fun hu=>k777 hu p10 p11 p1
   let p13:=fun hu=>k744 hu p12
   let p14:=nn (fun hu=>k762 p12 p3 hu)
   let p15:=fun hu=>k284 hu p14
   let p16:=fun hu=>k661 hu p13 p15
   let p17:=fun hu=>k202 p1 hu
   let p18:=fun hu=>k703 p16 p17 p15 hu p0
   let p19:=fun hu=>k497 hu p12 p10 p18
   let p20:=fun hu=>k649 hu p1 a1
   let p21:=fun hu=>k306 p7 hu
   let p22:=fun hu=>k346 hu p14
   let p23:=nn (fun hu=>k701 p22 hu p16)
   let p24:=fun hu=>k351 p23 hu
   let p25:=fun hu=>k199 p1 hu
   let p26:=fun hu=>k773 hu a1
   let p27:=nn (fun hu=>k45 hu p25 p26)
   let p28:=fun hu=>k293 p27 hu
   let p29:=fun hu=>k778 hu p19 p24 p22 p11 p28
   let p30:=fun hu=>k481 hu p29 p24
   let p31:=nn (fun hu=>k489 p20 p21 a0 hu p29 p30)
   let p32:=fun hu=>k12 hu p31
   let p33:=fun hu=>k596 hu p19 p11 p32
   let p34:=nn (fun hu=>k3 hu p0 p33)
   let p35:=fun hu=>k113 p34 hu
   let p36:=fun hu=>k300 p7 hu
   let p37:=fun hu=>k50 hu p7
   let p38:=nn (fun hu=>k584 hu p36 p37 p30)
   let p39:=fun hu=>k56 p38 hu
   let p40:=nn (fun hu=>k453 p35 hu p39 p32 p24 p22 p17)
   k662 p40 p19 p34
  have k780:c 18 ≠ 2 → c 7 ≠ 0 → c 39 ≠ 2 → c 11 ≠ 1 → c 36 ≠ 0 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k757 hu
   let p1:=fun hu=>k596 hu a3 a0 a1
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k113 p2 hu
   let p4:=nn (fun hu=>k779 hu a5)
   let p5:=fun hu=>k299 p4 hu
   let p6:=nn (fun hu=>k769 hu a5)
   let p7:=fun hu=>k202 p6 hu
   let p8:=nn (fun hu=>k453 p3 hu p5 a1 a2 a4 p7)
   k662 p8 a3 p2
  have k781:c 18 = 2 → c 11 ≠ 1 → c 21 ≠ 2 → c 27 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k32 hu a0
   let p1:=nn (fun hu=>k709 a3 p0 hu a2)
   let p2:=fun hu=>k191 hu a0
   let p3:=nn (fun hu=>k17 hu a1 p2)
   let p4:=fun hu=>k168 hu p3
   k482 p1 p4 a2
  have k782:c 21 ≠ 2 → c 36 ≠ 0 → c 28 ≠ 0 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k744 hu a0
   let p1:=nn (fun hu=>k769 hu a3)
   let p2:=fun hu=>k196 p1 hu
   let p3:=nn (fun hu=>k35 a3 p2 hu)
   let p4:=nn (fun hu=>k762 a0 p3 hu)
   let p5:=fun hu=>k284 hu p4
   let p6:=fun hu=>k661 hu p0 p5
   let p7:=nn (fun hu=>k701 a1 hu p6)
   let p8:=nn (fun hu=>k779 hu a3)
   let p9:=fun hu=>k302 p8 hu
   let p10:=fun hu=>k698 hu p9 a0
   let p11:=fun hu=>k497 hu a0 p10 a2
   let p12:=fun hu=>k781 hu p11 a0 p8
   let p13:=fun hu=>k243 hu p8
   let p14:=nn (fun hu=>k30 hu p13 p12)
   let p15:=fun hu=>k159 hu p14
   let p16:=nn (fun hu=>k780 p12 p15 hu p11 a1 a3)
   k351 p7 p16
  have k783:c 55 ≠ 2 → c 40 = 2 → c 36 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k670 a1 a0 hu)
   let p1:=fun hu=>k284 p0 hu
   let p2:=nn (fun hu=>k701 a2 hu a0)
   let p3:=fun hu=>k348 p2 hu
   k69 p1 a3 p3
  have k784:c 36 ≠ 0 → c 28 ≠ 0 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k782 hu a0 a1 a2)
   let p1:=nn (fun hu=>k769 hu a2)
   let p2:=fun hu=>k757 hu
   let p3:=nn (fun hu=>k779 hu a2)
   let p4:=fun hu=>k51 p3 hu
   let p5:=fun hu=>k202 p1 hu
   let p6:=nn (fun hu=>k699 hu p0)
   let p7:=nn (fun hu=>k783 hu p6 a0 p5)
   let p8:=nn (fun hu=>k718 p1 p2 p4 hu p5 p7)
   let p9:=fun hu=>k245 p8 hu
   let p10:=fun hu=>k32 p8 hu
   k777 p0 p9 p10 p1
  have k785:c 28 ≠ 0 → c 20 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k784 hu a0 a1)
   let p1:=fun hu=>k346 p0 hu
   let p2:=nn (fun hu=>k769 hu a1)
   let p3:=fun hu=>k202 p2 hu
   let p4:=nn (fun hu=>k69 p1 p3 hu)
   let p5:=fun hu=>k21 hu p2
   let p6:=fun hu=>k330 hu p0
   let p7:=fun hu=>k757 hu
   let p8:=nn (fun hu=>k679 p4 p5 a0 p6 hu p7)
   let p9:=nn (fun hu=>k779 hu a1)
   let p10:=fun hu=>k243 hu p9
   let p11:=fun hu=>k196 p2 hu
   let p12:=nn (fun hu=>k35 a1 p11 hu)
   let p13:=nn (fun hu=>k762 hu p12 p1)
   k767 p8 p10 p13
  have k786:c 20 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k769 hu a0)
   let p1:=fun hu=>k196 p0 hu
   let p2:=nn (fun hu=>k35 a0 p1 hu)
   let p3:=fun hu=>k259 p2 hu
   let p4:=nn (fun hu=>k691 hu p3)
   let p5:=nn (fun hu=>k785 hu a0)
   let p6:=fun hu=>k708 p5 hu
   let p7:=fun hu=>k202 p0 hu
   let p8:=fun hu=>k757 hu
   let p9:=nn (fun hu=>k703 p6 p7 hu p5 p8)
   let p10:=fun hu=>k287 p9 hu
   let p11:=nn (fun hu=>k560 p4 hu p10)
   let p12:=fun hu=>k310 p5 hu
   let p13:=nn (fun hu=>k692 p12 hu)
   let p14:=fun hu=>k175 hu p13
   let p15:=nn (fun hu=>k563 p11 hu p14)
   let p16:=fun hu=>k171 hu p15
   let p17:=nn (fun hu=>k558 hu p5)
   let p18:=fun hu=>k192 hu p17
   let p19:=nn (fun hu=>k779 hu a0)
   let p20:=fun hu=>k243 hu p19
   let p21:=fun hu=>k767 hu p20 p11
   let p22:=nn (fun hu=>k17 p18 hu p21)
   let p23:=fun hu=>k169 hu p22
   k14 p16 p23 p14
  have k787:c 12 = 0 → False :=fun a0=>
   let p0:=fun hu=>k21 a0 hu
   let p1:=fun hu=>k195 a0 hu
   k769 p0 p1
  have k788:c 24 = 0 → False :=fun a0=>
   let p0:=fun hu=>k254 hu a0
   k786 p0
  have k789:c 21 = 2 → c 36 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k346 a1 hu
   let p1:=fun hu=>k788 hu
   let p2:=nn (fun hu=>k699 hu a0)
   let p3:=fun hu=>k289 hu p2
   let p4:=nn (fun hu=>k43 p1 hu p3)
   let p5:=fun hu=>k285 p4 hu
   let p6:=nn (fun hu=>k69 p0 p5 hu)
   let p7:=fun hu=>k787 hu
   let p8:=nn (fun hu=>k670 p2 hu p1)
   let p9:=fun hu=>k708 hu p8
   let p10:=fun hu=>k330 hu a1
   let p11:=fun hu=>k757 hu
   let p12:=nn (fun hu=>k679 p6 p7 p9 p10 hu p11)
   let p13:=fun hu=>k170 hu p12
   let p14:=nn (fun hu=>k563 a0 hu p13)
   let p15:=fun hu=>k340 p14 hu
   let p16:=fun hu=>k265 a0 hu
   let p17:=nn (fun hu=>k691 hu p16)
   let p18:=fun hu=>k377 hu p17
   let p19:=nn (fun hu=>k767 p12 hu a0)
   let p20:=fun hu=>k243 p19 hu
   let p21:=nn (fun hu=>k686 hu p20 p11)
   let p22:=fun hu=>k303 p21 hu
   k78 p15 p18 p22
  have k790:c 11 = 2 → c 37 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k757 hu
   let p1:=fun hu=>k109 hu a0
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k787 hu
   let p4:=fun hu=>k202 hu a1
   let p5:=nn (fun hu=>k20 p3 p4 hu)
   let p6:=fun hu=>k200 p5 hu
   let p7:=fun hu=>k338 hu a1
   let p8:=fun hu=>k552 hu p6 p7
   let p9:=fun hu=>k555 hu p6 p7
   let p10:=fun hu=>k19 hu a0
   k582 p2 p8 p9 p10
  have k791:c 11 ≠ 1 → c 36 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k789 hu a1
   let p1:=fun hu=>k744 hu p0
   let p2:=fun hu=>k788 hu
   let p3:=fun hu=>k661 hu p1 p2
   let p4:=nn (fun hu=>k702 a1 p3 hu p2)
   let p5:=fun hu=>k790 hu p4
   let p6:=nn (fun hu=>k17 hu a0 p5)
   let p7:=fun hu=>k107 hu p6
   let p8:=fun hu=>k757 hu
   let p9:=nn (fun hu=>k3 p7 p8 hu)
   let p10:=fun hu=>k330 hu a1
   let p11:=fun hu=>k189 p6 hu
   let p12:=fun hu=>k168 hu p6
   let p13:=fun hu=>k482 hu p12 p0
   let p14:=fun hu=>k709 hu p11 p13 p0
   let p15:=nn (fun hu=>k686 hu p14 p8)
   let p16:=fun hu=>k244 hu p15
   let p17:=nn (fun hu=>k596 p9 a0 p16 hu)
   let p18:=fun hu=>k12 p17 hu
   let p19:=nn (fun hu=>k664 p9 p10 hu p18)
   let p20:=fun hu=>k165 p17 hu
   let p21:=fun hu=>k300 p15 hu
   let p22:=fun hu=>k50 hu p15
   let p23:=nn (fun hu=>k584 p20 p21 p22 hu)
   k278 p19 p23
  have k792:c 11 = 1 → c 21 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k497 a0 a1 hu a2)
   let p1:=fun hu=>k65 p0 hu
   let p2:=nn (fun hu=>k594 a0 a2 hu p1)
   let p3:=nn (fun hu=>k698 p0 hu a1)
   let p4:=fun hu=>k302 hu p3
   let p5:=fun hu=>k108 hu a0
   let p6:=nn (fun hu=>k686 hu p4 p5)
   k244 p2 p6
  have k793:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k787 hu
   let p1:=nn (fun hu=>k791 hu a0)
   let p2:=fun hu=>k789 hu a0
   let p3:=nn (fun hu=>k792 p1 p2 hu)
   let p4:=fun hu=>k708 p3 hu
   let p5:=fun hu=>k788 hu
   let p6:=fun hu=>k68 a0 hu
   let p7:=nn (fun hu=>k743 p4 hu p5 p6)
   let p8:=fun hu=>k202 hu p7
   let p9:=nn (fun hu=>k20 p0 p8 hu)
   let p10:=fun hu=>k338 hu p7
   let p11:=nn (fun hu=>k555 p3 hu p10)
   k200 p9 p11
  have k794:c 31 ≠ 0 → c 11 = 1 → c 28 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k788 hu
   let p1:=nn (fun hu=>k792 a1 hu a2)
   let p2:=nn (fun hu=>k699 hu p1)
   let p3:=fun hu=>k289 hu p2
   let p4:=nn (fun hu=>k43 p0 hu p3)
   let p5:=fun hu=>k285 p4 hu
   let p6:=fun hu=>k787 hu
   let p7:=fun hu=>k19 a1 hu
   let p8:=fun hu=>k108 hu a1
   let p9:=fun hu=>k679 hu p6 a2 a0 p7 p8
   let p10:=nn (fun hu=>k69 hu p5 p9)
   let p11:=fun hu=>k337 hu p10
   let p12:=fun hu=>k793 hu
   let p13:=nn (fun hu=>k670 p2 hu p0)
   let p14:=fun hu=>k354 hu p13
   let p15:=nn (fun hu=>k67 p12 hu p14)
   let p16:=fun hu=>k331 hu p15
   let p17:=fun hu=>k193 a1 hu
   let p18:=fun hu=>k496 hu p17
   let p19:=nn (fun hu=>k52 a2 p18 hu)
   let p20:=nn (fun hu=>k774 a0 p16 p19 hu)
   let p21:=fun hu=>k294 p20 hu
   let p22:=nn (fun hu=>k58 a0 p16 hu)
   let p23:=fun hu=>k329 p22 hu
   k61 p11 p21 p23
  have k795:c 11 = 1 → c 28 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k794 hu a0 a1)
   let p1:=fun hu=>k270 hu p0
   let p2:=nn (fun hu=>k792 a0 hu a1)
   let p3:=nn (fun hu=>k699 hu p2)
   let p4:=fun hu=>k788 hu
   let p5:=nn (fun hu=>k670 p3 hu p4)
   let p6:=nn (fun hu=>k427 p0 hu p5)
   let p7:=nn (fun hu=>k481 p6 p1 hu)
   let p8:=fun hu=>k275 hu p7
   let p9:=nn (fun hu=>k39 p1 hu p8)
   let p10:=fun hu=>k163 hu p9
   let p11:=fun hu=>k113 hu p0
   let p12:=fun hu=>k108 hu a0
   let p13:=nn (fun hu=>k3 p11 p12 hu)
   let p14:=fun hu=>k106 p13 hu
   let p15:=nn (fun hu=>k11 hu p10 p14)
   let p16:=fun hu=>k159 p15 hu
   let p17:=fun hu=>k190 a0 hu
   let p18:=nn (fun hu=>k30 p16 p17 hu)
   let p19:=fun hu=>k326 hu p6
   let p20:=fun hu=>k634 hu p10 p16 p19
   let p21:=nn (fun hu=>k686 hu p20 p12)
   k244 p18 p21
  have k796:c 40 = 2 → c 34 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k744 a0 hu)
   let p1:=fun hu=>k262 p0 hu
   let p2:=nn (fun hu=>k64 hu a1 p1)
   let p3:=fun hu=>k364 a0 hu
   let p4:=nn (fun hu=>k691 hu p3)
   let p5:=fun hu=>k377 hu p4
   let p6:=nn (fun hu=>k78 hu p5 a2)
   k340 p2 p6
  have k797:c 30 = 0 → c 39 ≠ 2 → c 18 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k757 hu
   let p1:=fun hu=>k165 hu a0
   let p2:=fun hu=>k596 hu a3 a2 p1
   let p3:=nn (fun hu=>k3 hu p0 p2)
   let p4:=fun hu=>k107 p3 hu
   let p5:=nn (fun hu=>k17 p4 a3 hu)
   let p6:=fun hu=>k113 p3 hu
   let p7:=fun hu=>k662 hu a3 p3
   let p8:=fun hu=>k56 a0 hu
   let p9:=fun hu=>k791 a3 hu
   let p10:=nn (fun hu=>k453 p6 p7 p8 p1 a1 p9 hu)
   k790 p5 p10
  have k798:c 27 = 2 → c 18 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k244 hu a0
   let p1:=nn (fun hu=>k30 a1 hu p0)
   let p2:=fun hu=>k246 p1 hu
   let p3:=fun hu=>k303 a0 hu
   let p4:=fun hu=>k796 hu p2 p3
   let p5:=fun hu=>k788 hu
   let p6:=fun hu=>k661 hu p4 p5
   let p7:=fun hu=>k787 hu
   let p8:=fun hu=>k791 a2 hu
   let p9:=nn (fun hu=>k701 p8 hu p6)
   let p10:=fun hu=>k351 p9 hu
   let p11:=fun hu=>k797 hu p10 p0 a2
   let p12:=fun hu=>k300 a0 hu
   let p13:=fun hu=>k50 hu a0
   let p14:=nn (fun hu=>k584 p11 p12 p13 hu)
   let p15:=fun hu=>k160 hu p1
   let p16:=fun hu=>k757 hu
   let p17:=nn (fun hu=>k663 p8 p6 hu p14 p15 a1 p16)
   let p18:=fun hu=>k206 hu p17
   let p19:=nn (fun hu=>k20 p7 hu p18)
   let p20:=fun hu=>k202 p19 hu
   let p21:=fun hu=>k703 p6 p20 p5 hu p16
   let p22:=fun hu=>k51 hu a0
   let p23:=nn (fun hu=>k779 p22 hu)
   let p24:=fun hu=>k348 p9 hu
   let p25:=nn (fun hu=>k481 p14 hu p10)
   let p26:=nn (fun hu=>k778 p25 a2 p10 p8 p0 hu)
   let p27:=fun hu=>k62 p26 hu
   let p28:=fun hu=>k210 hu p26
   let p29:=fun hu=>k699 p4 hu
   let p30:=fun hu=>k469 p23 p24 hu p27 p28 p6 p17 p29
   let p31:=nn (fun hu=>k484 p25 hu p10 p8)
   let p32:=fun hu=>k59 hu p31
   let p33:=fun hu=>k609 hu p30 p16 p32 p27
   let p34:=fun hu=>k103 hu p17
   let p35:=nn (fun hu=>k687 hu p34)
   let p36:=fun hu=>k99 p35 hu
   let p37:=fun hu=>k626 p27 hu p36 p16 p32
   k52 p21 p33 p37
  have k799:c 18 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k791 a1 hu
   let p1:=fun hu=>k798 hu a0 a1
   let p2:=fun hu=>k757 hu
   let p3:=nn (fun hu=>k686 p1 hu p2)
   let p4:=fun hu=>k243 hu p3
   let p5:=nn (fun hu=>k30 a0 p4 hu)
   let p6:=nn (fun hu=>k781 p5 a1 hu p3)
   let p7:=nn (fun hu=>k699 hu p6)
   let p8:=fun hu=>k788 hu
   let p9:=nn (fun hu=>k670 p7 hu p8)
   let p10:=fun hu=>k354 hu p9
   let p11:=nn (fun hu=>k67 p0 hu p10)
   let p12:=fun hu=>k331 hu p11
   let p13:=fun hu=>k191 hu p5
   let p14:=nn (fun hu=>k17 hu a1 p13)
   let p15:=fun hu=>k107 hu p14
   let p16:=nn (fun hu=>k3 p15 p2 hu)
   let p17:=fun hu=>k115 p16 hu
   let p18:=nn (fun hu=>k58 hu p12 p17)
   let p19:=fun hu=>k350 p11 hu
   let p20:=nn (fun hu=>k690 p19 hu)
   let p21:=fun hu=>k275 hu p20
   k716 p18 p21 p3 a0 p9
  have k800:c 11 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k757 hu
   let p1:=nn (fun hu=>k799 hu a0)
   let p2:=fun hu=>k32 p1 hu
   let p3:=fun hu=>k159 hu p1
   let p4:=fun hu=>k596 hu a0 p2 p3
   let p5:=nn (fun hu=>k3 hu p0 p4)
   let p6:=fun hu=>k113 p5 hu
   let p7:=fun hu=>k791 a0 hu
   let p8:=fun hu=>k735 p1 hu a0
   let p9:=fun hu=>k744 hu p8
   let p10:=fun hu=>k788 hu
   let p11:=fun hu=>k661 hu p9 p10
   let p12:=nn (fun hu=>k701 p7 hu p11)
   let p13:=fun hu=>k332 hu p12
   let p14:=nn (fun hu=>k58 p6 hu p13)
   let p15:=fun hu=>k351 p12 hu
   let p16:=fun hu=>k797 hu p15 p2 a0
   let p17:=fun hu=>k662 hu a0 p5
   let p18:=fun hu=>k189 hu p1
   let p19:=nn (fun hu=>k17 p18 a0 hu)
   let p20:=fun hu=>k790 p19 hu
   let p21:=nn (fun hu=>k453 p6 p17 hu p3 p15 p7 p20)
   let p22:=fun hu=>k166 hu p21
   let p23:=nn (fun hu=>k421 p14 p16 p22 p4 hu)
   let p24:=nn (fun hu=>k481 p23 hu p15)
   let p25:=fun hu=>k348 p12 hu
   let p26:=nn (fun hu=>k69 hu p20 p25)
   let p27:=fun hu=>k337 hu p26
   k778 p24 a0 p15 p7 p2 p27
  have k801:c 28 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k795 hu a0
   k800 p0
  have k802:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=fun hu=>k795 hu p0
   k800 p1
  have k803:c 33 = 2 → False :=fun a0=>
   let p0:=fun hu=>k500 hu a0
   let p1:=fun hu=>k795 hu p0
   k800 p1
  have k804:c 55 = 2 → False :=fun a0=>
   let p0:=fun hu=>k708 hu a0
   let p1:=fun hu=>k795 hu p0
   k800 p1
  have k805:c 52 = 1 → False :=fun a0=>
   let p0:=fun hu=>k804 hu
   let p1:=fun hu=>k91 a0 hu
   let p2:=fun hu=>k237 hu a0
   let p3:=fun hu=>k604 hu p1 p2
   let p4:=nn (fun hu=>k801 hu)
   let p5:=fun hu=>k700 hu p3 p4
   let p6:=fun hu=>k788 hu
   let p7:=fun hu=>k757 hu
   k703 p0 p5 p6 p4 p7
  have k806:c 37 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k793 hu
   let p1:=nn (fun hu=>k800 hu)
   let p2:=fun hu=>k803 hu
   let p3:=fun hu=>k802 hu
   let p4:=fun hu=>k805 hu
   let p5:=nn (fun hu=>k459 hu a0 p0 p1 p2 p3 p4)
   let p6:=fun hu=>k804 hu
   k460 p5 p0 p6
  have k807:c 12 = 1 → False :=fun a0=>
   let p0:=fun hu=>k202 a0 hu
   k806 p0
  have k808:c 33 = 1 → False :=fun a0=>
   let p0:=fun hu=>k338 a0 hu
   k806 p0
  have k809:c 57 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k801 hu)
   let p1:=fun hu=>k787 hu
   let p2:=fun hu=>k807 hu
   let p3:=nn (fun hu=>k20 p1 p2 hu)
   let p4:=fun hu=>k200 p3 hu
   let p5:=fun hu=>k808 hu
   k555 p0 p4 p5
  have k810:c 12 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k787 hu
   let p1:=fun hu=>k807 hu
   k20 p0 p1 a0
  have k811:c 25 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k810 hu)
   let p1:=nn (fun hu=>k809 hu)
   k206 p0 p1
  have k812:False :=
   let p0:=nn (fun hu=>k810 hu)
   let p1:=nn (fun hu=>k811 hu)
   k200 p0 p1
  exact k812
