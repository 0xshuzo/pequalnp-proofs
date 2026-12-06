import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27685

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

end PEqualNP.Outside.L_lib_27685

open PEqualNP.Outside.L_lib_27685 in
theorem PEqualNP.Outside.L_lib_27685 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 11), (0, 15), (0, 36), (0, 53), (0, 54), (1, 15), (1, 18), (1, 36), (2, 7), (2, 11), (2, 53), (2, 55), (3, 4), (3, 15), (3, 27), (3, 42), (4, 35), (4, 38), (4, 56), (5, 10), (5, 43), (5, 46), (5, 50), (6, 16), (6, 18), (6, 36), (7, 22), (7, 53), (7, 55), (8, 19), (8, 37), (8, 46), (8, 50), (9, 16), (9, 17), (9, 18), (9, 19), (10, 27), (10, 39), (10, 42), (11, 25), (11, 55), (12, 32), (12, 36), (12, 40), (12, 41), (13, 23), (13, 36), (13, 49), (14, 20), (14, 24), (14, 44), (15, 56), (16, 29), (16, 30), (17, 33), (17, 35), (17, 56), (18, 56), (19, 29), (19, 33), (20, 25), (20, 28), (20, 47), (21, 31), (21, 36), (21, 41), (21, 51), (22, 25), (22, 28), (22, 55), (23, 29), (23, 30), (23, 39), (24, 45), (24, 47), (25, 54), (26, 32), (26, 40), (26, 48), (27, 43), (27, 44), (28, 44), (28, 53), (29, 50), (30, 36), (31, 40), (31, 48), (32, 41), (32, 51), (33, 37), (33, 57), (34, 35), (34, 36), (34, 38), (35, 57), (36, 37), (36, 40), (36, 43), (36, 46), (36, 57), (38, 42), (38, 52), (39, 49), (39, 50), (41, 52), (42, 49), (44, 45), (45, 54), (47, 54), (48, 51), (49, 52)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 2) (col0 7) (col0 n)
  have h : ∀ e ∈ [(0, 11), (0, 15), (0, 36), (0, 53), (0, 54), (1, 15), (1, 18), (1, 36), (2, 7), (2, 11), (2, 53), (2, 55), (3, 4), (3, 15), (3, 27), (3, 42), (4, 35), (4, 38), (4, 56), (5, 10), (5, 43), (5, 46), (5, 50), (6, 16), (6, 18), (6, 36), (7, 22), (7, 53), (7, 55), (8, 19), (8, 37), (8, 46), (8, 50), (9, 16), (9, 17), (9, 18), (9, 19), (10, 27), (10, 39), (10, 42), (11, 25), (11, 55), (12, 32), (12, 36), (12, 40), (12, 41), (13, 23), (13, 36), (13, 49), (14, 20), (14, 24), (14, 44), (15, 56), (16, 29), (16, 30), (17, 33), (17, 35), (17, 56), (18, 56), (19, 29), (19, 33), (20, 25), (20, 28), (20, 47), (21, 31), (21, 36), (21, 41), (21, 51), (22, 25), (22, 28), (22, 55), (23, 29), (23, 30), (23, 39), (24, 45), (24, 47), (25, 54), (26, 32), (26, 40), (26, 48), (27, 43), (27, 44), (28, 44), (28, 53), (29, 50), (30, 36), (31, 40), (31, 48), (32, 41), (32, 51), (33, 37), (33, 57), (34, 35), (34, 36), (34, 38), (35, 57), (36, 37), (36, 40), (36, 43), (36, 46), (36, 57), (38, 42), (38, 52), (39, 49), (39, 50), (41, 52), (42, 49), (44, 45), (45, 54), (47, 54), (48, 51), (49, 52)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 2) (col0 7) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 2 = 0 := perm_left (col0 2) (col0 7)
  have cv0 : c 7 = 1 := perm_right (col0 2) (col0 7) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨e7, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e111 := (peel h).1
  have k0 : c 2 ≠ 0 → False := fun h => h cu0
  have k1 : c 7 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k5 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k6 : c 4 = 0 → c 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k7 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k8 : c 4 = 1 → c 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 6 = 0 → c 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k12 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k13 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k14 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k18 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k19 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k20 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k21 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k22 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k23 : c 16 = 1 → c 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k24 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k25 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 17 = 1 → c 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k27 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k28 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k30 : c 19 = 0 → c 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k31 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k33 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k34 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k35 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k36 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k37 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k38 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k39 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k40 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k41 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k42 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k43 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k44 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k45 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k46 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k47 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k48 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k49 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k50 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k51 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k52 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k53 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k54 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k55 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k56 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k57 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k58 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k59 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k60 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k61 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k62 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k63 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k64 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k65 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k66 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k67 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k68 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k69 : c 52 = 0 → c 52 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k70 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k71 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k72 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k73 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k74 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k75 : c 0 = 1 → c 11 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k76 : c 0 = 0 → c 15 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k77 : c 0 = 0 → c 36 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k78 : c 0 = 2 → c 53 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k79 : c 0 = 0 → c 54 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k80 : c 1 = 1 → c 15 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k81 : c 1 = 2 → c 15 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k82 : c 1 = 0 → c 18 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k83 : c 1 = 1 → c 18 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k84 : c 1 = 1 → c 36 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k85 : c 1 = 2 → c 36 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k86 : c 2 = 0 → c 11 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k87 : c 2 = 0 → c 53 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k88 : c 2 = 0 → c 55 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k89 : c 3 = 0 → c 4 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k90 : c 3 = 1 → c 4 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k91 : c 3 = 2 → c 4 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k92 : c 3 = 1 → c 15 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k93 : c 3 = 2 → c 15 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k94 : c 3 = 0 → c 27 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k95 : c 3 = 1 → c 27 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k96 : c 3 = 2 → c 27 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k97 : c 3 = 0 → c 42 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k98 : c 3 = 1 → c 42 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k99 : c 3 = 2 → c 42 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k100 : c 4 = 0 → c 35 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k101 : c 4 = 1 → c 35 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k102 : c 4 = 2 → c 35 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k103 : c 4 = 0 → c 38 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k104 : c 4 = 1 → c 38 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k105 : c 4 = 2 → c 38 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k106 : c 4 = 0 → c 56 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k107 : c 4 = 1 → c 56 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k108 : c 4 = 2 → c 56 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k109 : c 5 = 0 → c 10 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k110 : c 5 = 1 → c 10 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k111 : c 5 = 2 → c 10 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k112 : c 5 = 0 → c 43 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k113 : c 5 = 0 → c 46 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k114 : c 5 = 1 → c 46 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k115 : c 5 = 2 → c 46 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k116 : c 5 = 1 → c 50 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k117 : c 5 = 2 → c 50 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k118 : c 6 = 0 → c 16 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k119 : c 6 = 1 → c 16 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k120 : c 6 = 2 → c 16 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k121 : c 6 = 0 → c 18 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k122 : c 6 = 1 → c 18 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k123 : c 6 = 2 → c 18 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k124 : c 6 = 1 → c 36 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k125 : c 6 = 2 → c 36 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k126 : c 7 = 1 → c 22 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k127 : c 7 = 1 → c 53 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k128 : c 7 = 1 → c 55 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k129 : c 8 = 0 → c 19 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k130 : c 8 = 1 → c 19 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k131 : c 8 = 2 → c 19 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k132 : c 8 = 0 → c 37 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k133 : c 8 = 1 → c 37 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k134 : c 8 = 2 → c 37 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k135 : c 8 = 0 → c 46 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k136 : c 8 = 1 → c 46 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k137 : c 8 = 2 → c 46 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k138 : c 8 = 0 → c 50 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k139 : c 8 = 1 → c 50 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k140 : c 8 = 2 → c 50 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k141 : c 9 = 0 → c 16 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k142 : c 9 = 1 → c 16 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k143 : c 9 = 2 → c 16 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k144 : c 9 = 0 → c 17 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k145 : c 9 = 1 → c 17 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k146 : c 9 = 2 → c 17 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k147 : c 9 = 1 → c 18 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k148 : c 9 = 2 → c 18 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k149 : c 9 = 0 → c 19 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k150 : c 9 = 1 → c 19 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k151 : c 9 = 2 → c 19 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k152 : c 10 = 1 → c 27 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k153 : c 10 = 2 → c 27 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k154 : c 10 = 0 → c 39 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k155 : c 10 = 1 → c 39 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k156 : c 10 = 2 → c 39 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k157 : c 10 = 0 → c 42 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k158 : c 10 = 1 → c 42 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k159 : c 10 = 2 → c 42 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k160 : c 11 = 1 → c 25 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k161 : c 11 = 2 → c 55 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k162 : c 12 = 0 → c 32 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k163 : c 12 = 1 → c 32 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k164 : c 12 = 2 → c 32 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k165 : c 12 = 1 → c 36 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k166 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k167 : c 12 = 0 → c 40 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k168 : c 12 = 1 → c 40 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k169 : c 12 = 2 → c 40 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k170 : c 12 = 0 → c 41 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k171 : c 12 = 1 → c 41 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k172 : c 12 = 2 → c 41 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k173 : c 13 = 0 → c 23 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k174 : c 13 = 1 → c 23 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k175 : c 13 = 2 → c 23 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k176 : c 13 = 1 → c 36 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k177 : c 13 = 2 → c 36 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k178 : c 13 = 0 → c 49 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k179 : c 13 = 1 → c 49 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k180 : c 13 = 2 → c 49 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k181 : c 14 = 0 → c 20 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k182 : c 14 = 1 → c 24 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k183 : c 14 = 2 → c 44 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k184 : c 15 = 1 → c 56 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k185 : c 15 = 2 → c 56 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k186 : c 16 = 0 → c 29 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k187 : c 16 = 1 → c 29 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k188 : c 16 = 2 → c 29 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k189 : c 16 = 0 → c 30 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k190 : c 16 = 1 → c 30 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k191 : c 16 = 2 → c 30 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k192 : c 17 = 0 → c 33 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k193 : c 17 = 1 → c 33 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k194 : c 17 = 2 → c 33 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k195 : c 17 = 0 → c 35 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k196 : c 17 = 1 → c 35 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k197 : c 17 = 2 → c 35 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k198 : c 17 = 0 → c 56 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k199 : c 17 = 1 → c 56 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k200 : c 17 = 2 → c 56 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k201 : c 18 = 0 → c 56 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k202 : c 18 = 1 → c 56 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k203 : c 18 = 2 → c 56 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k204 : c 19 = 0 → c 29 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k205 : c 19 = 1 → c 29 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k206 : c 19 = 2 → c 29 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k207 : c 19 = 0 → c 33 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k208 : c 19 = 1 → c 33 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k209 : c 19 = 2 → c 33 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k210 : c 20 = 2 → c 25 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k211 : c 20 = 1 → c 28 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k212 : c 20 = 0 → c 47 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k213 : c 21 = 0 → c 31 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k214 : c 21 = 1 → c 31 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k215 : c 21 = 2 → c 31 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k216 : c 21 = 1 → c 36 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k217 : c 21 = 2 → c 36 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k218 : c 21 = 0 → c 41 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k219 : c 21 = 1 → c 41 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k220 : c 21 = 2 → c 41 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k221 : c 21 = 0 → c 51 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k222 : c 21 = 1 → c 51 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k223 : c 21 = 2 → c 51 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k224 : c 22 = 0 → c 25 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k225 : c 22 = 0 → c 28 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k226 : c 22 = 2 → c 55 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k227 : c 23 = 0 → c 29 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k228 : c 23 = 1 → c 29 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k229 : c 23 = 2 → c 29 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k230 : c 23 = 0 → c 30 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k231 : c 23 = 1 → c 30 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k232 : c 23 = 2 → c 30 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k233 : c 23 = 0 → c 39 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k234 : c 23 = 1 → c 39 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k235 : c 23 = 2 → c 39 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k236 : c 24 = 0 → c 45 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k237 : c 24 = 2 → c 47 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k238 : c 25 = 2 → c 54 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k239 : c 26 = 1 → c 32 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k240 : c 26 = 2 → c 32 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k241 : c 26 = 0 → c 40 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k242 : c 26 = 1 → c 40 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k243 : c 26 = 2 → c 40 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k244 : c 26 = 0 → c 48 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k245 : c 26 = 1 → c 48 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k246 : c 26 = 2 → c 48 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k247 : c 27 = 1 → c 43 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k248 : c 27 = 2 → c 43 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k249 : c 27 = 0 → c 44 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k250 : c 28 = 1 → c 44 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k251 : c 28 = 2 → c 53 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k252 : c 29 = 0 → c 50 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k253 : c 29 = 1 → c 50 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k254 : c 29 = 2 → c 50 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k255 : c 30 = 1 → c 36 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k256 : c 30 = 2 → c 36 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k257 : c 31 = 0 → c 40 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k258 : c 31 = 1 → c 40 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k259 : c 31 = 2 → c 40 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k260 : c 31 = 1 → c 48 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k261 : c 31 = 2 → c 48 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k262 : c 32 = 0 → c 41 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k263 : c 32 = 1 → c 41 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k264 : c 32 = 2 → c 41 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k265 : c 32 = 1 → c 51 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k266 : c 32 = 2 → c 51 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k267 : c 33 = 0 → c 37 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k268 : c 33 = 1 → c 37 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k269 : c 33 = 2 → c 37 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k270 : c 33 = 0 → c 57 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k271 : c 33 = 1 → c 57 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k272 : c 33 = 2 → c 57 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k273 : c 34 = 0 → c 35 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k274 : c 34 = 1 → c 35 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k275 : c 34 = 2 → c 35 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k276 : c 34 = 1 → c 36 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k277 : c 34 = 2 → c 36 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k278 : c 34 = 0 → c 38 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k279 : c 34 = 1 → c 38 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k280 : c 34 = 2 → c 38 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k281 : c 35 = 0 → c 57 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k282 : c 35 = 1 → c 57 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k283 : c 35 = 2 → c 57 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k284 : c 36 = 1 → c 37 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k285 : c 36 = 2 → c 37 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k286 : c 36 = 1 → c 40 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k287 : c 36 = 2 → c 40 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k288 : c 36 = 1 → c 43 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k289 : c 36 = 2 → c 43 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k290 : c 36 = 1 → c 46 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k291 : c 36 = 2 → c 46 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k292 : c 36 = 1 → c 57 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k293 : c 36 = 2 → c 57 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k294 : c 38 = 0 → c 42 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k295 : c 38 = 1 → c 42 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k296 : c 38 = 2 → c 42 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k297 : c 38 = 0 → c 52 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k298 : c 38 = 1 → c 52 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k299 : c 38 = 2 → c 52 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k300 : c 39 = 0 → c 49 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k301 : c 39 = 1 → c 49 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k302 : c 39 = 2 → c 49 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k303 : c 39 = 0 → c 50 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k304 : c 39 = 1 → c 50 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k305 : c 39 = 2 → c 50 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k306 : c 41 = 1 → c 52 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k307 : c 41 = 2 → c 52 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k308 : c 42 = 0 → c 49 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k309 : c 42 = 1 → c 49 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k310 : c 42 = 2 → c 49 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k311 : c 44 = 2 → c 45 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k312 : c 45 = 1 → c 54 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k313 : c 47 = 1 → c 54 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k314 : c 48 = 0 → c 51 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k315 : c 48 = 1 → c 51 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k316 : c 48 = 2 → c 51 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k317 : c 49 = 0 → c 52 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k318 : c 49 = 1 → c 52 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k319 : c 49 = 2 → c 52 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k320:c 11 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k86 p0 a0
  have k321:c 53 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k87 p0 a0
  have k322:c 55 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k88 p0 a0
  have k323:c 22 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k126 p0 a0
  have k324:c 53 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k127 p0 a0
  have k325:c 53 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k321 hu
   let p1:=fun hu=>k324 hu
   k70 p0 p1 a0
  have k326:c 0 = 2 → False :=fun a0=>
   let p0:=fun hu=>k78 a0 hu
   k325 p0
  have k327:c 55 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k128 p0 a0
  have k328:c 55 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k327 hu
   k72 p0 p1 a0
  have k329:c 11 = 2 → False :=fun a0=>
   let p0:=fun hu=>k161 a0 hu
   k328 p0
  have k330:c 11 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k320 hu
   let p1:=fun hu=>k329 hu
   k16 p0 a0 p1
  have k331:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k75 a0 hu
   k330 p0
  have k332:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k160 hu a0
   k330 p0
  have k333:c 0 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k331 hu
   let p1:=fun hu=>k326 hu
   k2 a0 p0 p1
  have k334:c 15 = 0 → False :=fun a0=>
   let p0:=fun hu=>k76 hu a0
   k333 p0
  have k335:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k77 hu a0
   k333 p0
  have k336:c 54 = 0 → False :=fun a0=>
   let p0:=fun hu=>k79 hu a0
   k333 p0
  have k337:c 22 = 2 → False :=fun a0=>
   let p0:=fun hu=>k226 a0 hu
   k328 p0
  have k338:c 22 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k323 hu
   let p1:=fun hu=>k337 hu
   k34 a0 p0 p1
  have k339:c 25 = 0 → False :=fun a0=>
   let p0:=fun hu=>k224 hu a0
   k338 p0
  have k340:c 28 = 0 → False :=fun a0=>
   let p0:=fun hu=>k225 hu a0
   k338 p0
  have k341:c 25 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k339 hu
   let p1:=fun hu=>k332 hu
   k37 p0 p1 a0
  have k342:c 20 = 2 → False :=fun a0=>
   let p0:=fun hu=>k210 a0 hu
   k341 p0
  have k343:c 54 = 2 → False :=fun a0=>
   let p0:=fun hu=>k238 hu a0
   k341 p0
  have k344:c 54 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k336 hu
   let p1:=fun hu=>k343 hu
   k71 p0 a0 p1
  have k345:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k251 a0 hu
   k325 p0
  have k346:c 28 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k340 hu
   let p1:=fun hu=>k345 hu
   k40 p0 a0 p1
  have k347:c 20 = 1 → False :=fun a0=>
   let p0:=fun hu=>k211 a0 hu
   k346 p0
  have k348:c 44 = 1 → False :=fun a0=>
   let p0:=fun hu=>k250 hu a0
   k346 p0
  have k349:c 20 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k342 hu
   k32 a0 p0 p1
  have k350:c 14 = 0 → False :=fun a0=>
   let p0:=fun hu=>k181 a0 hu
   k349 p0
  have k351:c 47 = 0 → False :=fun a0=>
   let p0:=fun hu=>k212 hu a0
   k349 p0
  have k352:c 45 = 1 → False :=fun a0=>
   let p0:=fun hu=>k312 a0 hu
   k344 p0
  have k353:c 47 = 1 → False :=fun a0=>
   let p0:=fun hu=>k313 a0 hu
   k344 p0
  have k354:c 47 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k351 hu
   let p1:=fun hu=>k353 hu
   k63 p0 p1 a0
  have k355:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k237 a0 hu
   k354 p0
  have k356:c 30 = 2 → c 19 ≠ 1 → c 9 ≠ 0 → c 23 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k232 hu a0
   let p1:=nn (fun hu=>k35 a3 hu p0)
   let p2:=fun hu=>k228 p1 hu
   let p3:=nn (fun hu=>k41 hu p2 a4)
   let p4:=fun hu=>k186 hu p3
   let p5:=fun hu=>k191 hu a0
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k142 hu p6
   let p8:=fun hu=>k204 hu p3
   let p9:=nn (fun hu=>k29 p8 a1 hu)
   let p10:=fun hu=>k151 hu p9
   k13 a2 p7 p10
  have k357:c 9 = 1 → c 16 ≠ 0 → c 18 ≠ 2 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k27 hu p0 a2)
   let p2:=fun hu=>k121 hu p1
   let p3:=fun hu=>k142 a0 hu
   let p4:=nn (fun hu=>k21 a1 p3 hu)
   let p5:=fun hu=>k120 hu p4
   k10 p2 a3 p5
  have k358:c 17 = 0 → c 23 ≠ 0 → c 29 ≠ 2 → c 18 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k192 a0 hu
   let p1:=fun hu=>k272 hu a4
   let p2:=nn (fun hu=>k46 p0 hu p1)
   let p3:=fun hu=>k208 hu p2
   let p4:=fun hu=>k144 hu a0
   let p5:=fun hu=>k335 hu
   let p6:=fun hu=>k293 hu a4
   let p7:=nn (fun hu=>k50 p5 hu p6)
   let p8:=fun hu=>k255 hu p7
   let p9:=fun hu=>k356 hu p3 p4 a1 a2
   let p10:=nn (fun hu=>k43 hu p8 p9)
   let p11:=fun hu=>k189 hu p10
   let p12:=fun hu=>k124 hu p7
   let p13:=fun hu=>k357 hu p11 a3 p12
   let p14:=nn (fun hu=>k13 p4 p13 hu)
   let p15:=fun hu=>k151 p14 hu
   let p16:=nn (fun hu=>k29 hu p3 p15)
   let p17:=fun hu=>k204 p16 hu
   let p18:=fun hu=>k143 p14 hu
   let p19:=nn (fun hu=>k21 p11 hu p18)
   let p20:=fun hu=>k187 p19 hu
   k41 p17 p20 a2
  have k359:c 49 = 1 → c 50 = 2 → c 38 ≠ 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k301 hu a0
   let p1:=fun hu=>k305 hu a1
   let p2:=nn (fun hu=>k54 hu p0 p1)
   let p3:=fun hu=>k154 hu p2
   let p4:=fun hu=>k233 hu p2
   let p5:=fun hu=>k254 hu a1
   let p6:=fun hu=>k203 hu a3
   let p7:=fun hu=>k358 hu p4 p5 p6 a4
   let p8:=fun hu=>k200 hu a3
   let p9:=nn (fun hu=>k24 p7 hu p8)
   let p10:=fun hu=>k196 p9 hu
   let p11:=fun hu=>k283 hu a4
   let p12:=nn (fun hu=>k49 hu p10 p11)
   let p13:=fun hu=>k100 hu p12
   let p14:=fun hu=>k108 hu a3
   let p15:=nn (fun hu=>k5 p13 hu p14)
   let p16:=fun hu=>k104 p15 hu
   let p17:=nn (fun hu=>k52 hu p16 a2)
   let p18:=fun hu=>k294 p17 hu
   let p19:=fun hu=>k309 hu a0
   let p20:=nn (fun hu=>k57 p18 p19 hu)
   let p21:=fun hu=>k159 hu p20
   let p22:=nn (fun hu=>k15 p3 hu p21)
   let p23:=fun hu=>k110 hu p22
   let p24:=fun hu=>k117 hu a1
   let p25:=nn (fun hu=>k9 hu p23 p24)
   let p26:=fun hu=>k112 p25 hu
   let p27:=fun hu=>k335 hu
   let p28:=fun hu=>k293 hu a4
   let p29:=nn (fun hu=>k50 p27 hu p28)
   let p30:=fun hu=>k288 p29 hu
   let p31:=fun hu=>k334 hu
   let p32:=fun hu=>k185 hu a3
   let p33:=nn (fun hu=>k20 p31 hu p32)
   let p34:=fun hu=>k92 hu p33
   let p35:=fun hu=>k99 hu p20
   let p36:=nn (fun hu=>k4 hu p34 p35)
   let p37:=fun hu=>k94 p36 hu
   let p38:=fun hu=>k152 p22 hu
   let p39:=nn (fun hu=>k39 p37 p38 hu)
   let p40:=fun hu=>k248 p39 hu
   k59 p26 p30 p40
  have k360:c 17 = 1 → c 9 ≠ 0 → c 19 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a3)
   let p2:=fun hu=>k207 hu p1
   let p3:=fun hu=>k145 hu a0
   let p4:=nn (fun hu=>k13 a1 p3 hu)
   let p5:=fun hu=>k151 p4 hu
   k29 p2 a2 p5
  have k361:c 50 = 2 → c 52 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu a1
   let p1:=fun hu=>k359 hu a0 p0 a2 a3
   let p2:=fun hu=>k319 hu a1
   let p3:=nn (fun hu=>k65 hu p1 p2)
   let p4:=fun hu=>k308 hu p3
   let p5:=fun hu=>k300 hu p3
   let p6:=fun hu=>k305 hu a0
   let p7:=nn (fun hu=>k54 p5 hu p6)
   let p8:=fun hu=>k234 hu p7
   let p9:=fun hu=>k178 hu p3
   let p10:=fun hu=>k335 hu
   let p11:=fun hu=>k293 hu a3
   let p12:=nn (fun hu=>k50 p10 hu p11)
   let p13:=fun hu=>k176 hu p12
   let p14:=nn (fun hu=>k18 p9 p13 hu)
   let p15:=fun hu=>k175 p14 hu
   let p16:=nn (fun hu=>k35 hu p8 p15)
   let p17:=fun hu=>k227 p16 hu
   let p18:=fun hu=>k254 hu a0
   let p19:=nn (fun hu=>k41 p17 hu p18)
   let p20:=fun hu=>k187 hu p19
   let p21:=fun hu=>k230 p16 hu
   let p22:=fun hu=>k255 hu p12
   let p23:=nn (fun hu=>k43 p21 p22 hu)
   let p24:=fun hu=>k191 hu p23
   let p25:=nn (fun hu=>k21 hu p20 p24)
   let p26:=fun hu=>k141 hu p25
   let p27:=fun hu=>k205 hu p19
   let p28:=fun hu=>k272 hu a3
   let p29:=fun hu=>k360 hu p26 p27 p28
   let p30:=fun hu=>k200 hu a2
   let p31:=nn (fun hu=>k24 hu p29 p30)
   let p32:=fun hu=>k195 p31 hu
   let p33:=fun hu=>k283 hu a3
   let p34:=nn (fun hu=>k49 p32 hu p33)
   let p35:=fun hu=>k101 hu p34
   let p36:=fun hu=>k108 hu a2
   let p37:=nn (fun hu=>k5 hu p35 p36)
   let p38:=fun hu=>k103 p37 hu
   let p39:=nn (fun hu=>k52 p38 hu p0)
   let p40:=fun hu=>k295 p39 hu
   let p41:=fun hu=>k89 hu p37
   let p42:=fun hu=>k334 hu
   let p43:=fun hu=>k185 hu a2
   let p44:=nn (fun hu=>k20 p42 hu p43)
   let p45:=fun hu=>k92 hu p44
   let p46:=nn (fun hu=>k4 p41 p45 hu)
   let p47:=fun hu=>k99 p46 hu
   k57 p4 p40 p47
  have k362:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k352 hu
   let p1:=fun hu=>k311 a0 hu
   let p2:=nn (fun hu=>k61 hu p0 p1)
   let p3:=fun hu=>k236 hu p2
   let p4:=fun hu=>k350 hu
   let p5:=fun hu=>k183 hu a0
   let p6:=nn (fun hu=>k19 p4 hu p5)
   let p7:=fun hu=>k182 p6 hu
   let p8:=fun hu=>k355 hu
   k36 p3 p7 p8
  have k363:c 44 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k348 hu
   let p1:=fun hu=>k362 hu
   k60 a0 p0 p1
  have k364:c 27 = 0 → False :=fun a0=>
   let p0:=fun hu=>k249 a0 hu
   k363 p0
  have k365:c 17 = 0 → c 52 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k192 a0 hu
   let p1:=fun hu=>k272 hu a3
   let p2:=nn (fun hu=>k46 p0 hu p1)
   let p3:=fun hu=>k208 hu p2
   let p4:=fun hu=>k195 a0 hu
   let p5:=fun hu=>k283 hu a3
   let p6:=nn (fun hu=>k49 p4 hu p5)
   let p7:=fun hu=>k101 hu p6
   let p8:=fun hu=>k108 hu a2
   let p9:=nn (fun hu=>k5 hu p7 p8)
   let p10:=fun hu=>k103 p9 hu
   let p11:=fun hu=>k299 hu a1
   let p12:=nn (fun hu=>k52 p10 hu p11)
   let p13:=fun hu=>k295 p12 hu
   let p14:=fun hu=>k89 hu p9
   let p15:=fun hu=>k334 hu
   let p16:=fun hu=>k185 hu a2
   let p17:=nn (fun hu=>k20 p15 hu p16)
   let p18:=fun hu=>k92 hu p17
   let p19:=nn (fun hu=>k4 p14 p18 hu)
   let p20:=fun hu=>k99 p19 hu
   let p21:=nn (fun hu=>k57 hu p13 p20)
   let p22:=fun hu=>k308 p21 hu
   let p23:=fun hu=>k319 hu a1
   let p24:=nn (fun hu=>k65 p22 hu p23)
   let p25:=fun hu=>k301 hu p24
   let p26:=fun hu=>k157 hu p21
   let p27:=fun hu=>k364 hu
   let p28:=fun hu=>k96 p19 hu
   let p29:=nn (fun hu=>k39 p27 hu p28)
   let p30:=fun hu=>k152 hu p29
   let p31:=nn (fun hu=>k15 p26 p30 hu)
   let p32:=fun hu=>k156 p31 hu
   let p33:=nn (fun hu=>k54 hu p25 p32)
   let p34:=fun hu=>k233 hu p33
   let p35:=fun hu=>k203 hu a2
   let p36:=nn (fun hu=>k358 a0 p34 hu p35 a3)
   let p37:=fun hu=>k206 hu p36
   let p38:=nn (fun hu=>k29 hu p3 p37)
   let p39:=fun hu=>k129 hu p38
   let p40:=fun hu=>k303 p33 hu
   let p41:=fun hu=>k361 hu a1 a2 a3
   let p42:=nn (fun hu=>k66 p40 hu p41)
   let p43:=fun hu=>k139 hu p42
   let p44:=nn (fun hu=>k12 p39 p43 hu)
   let p45:=fun hu=>k116 hu p42
   let p46:=fun hu=>k111 hu p31
   let p47:=nn (fun hu=>k9 hu p45 p46)
   let p48:=fun hu=>k113 p47 hu
   let p49:=fun hu=>k335 hu
   let p50:=fun hu=>k293 hu a3
   let p51:=nn (fun hu=>k50 p49 hu p50)
   let p52:=fun hu=>k290 p51 hu
   let p53:=nn (fun hu=>k62 p48 p52 hu)
   k137 p44 p53
  have k366:c 39 = 0 → c 42 ≠ 0 → c 8 ≠ 2 → c 50 ≠ 2 → c 49 ≠ 2 → c 36 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=nn (fun hu=>k66 p0 hu a3)
   let p2:=fun hu=>k116 hu p1
   let p3:=fun hu=>k139 hu p1
   let p4:=nn (fun hu=>k12 hu p3 a2)
   let p5:=fun hu=>k135 p4 hu
   let p6:=fun hu=>k290 a5 hu
   let p7:=nn (fun hu=>k62 p5 p6 hu)
   let p8:=fun hu=>k115 hu p7
   let p9:=nn (fun hu=>k9 hu p2 p8)
   let p10:=fun hu=>k112 p9 hu
   let p11:=fun hu=>k288 a5 hu
   let p12:=fun hu=>k364 hu
   let p13:=fun hu=>k154 hu a0
   let p14:=fun hu=>k300 a0 hu
   let p15:=nn (fun hu=>k65 p14 hu a4)
   let p16:=fun hu=>k309 hu p15
   let p17:=nn (fun hu=>k57 a1 p16 hu)
   let p18:=fun hu=>k159 hu p17
   let p19:=nn (fun hu=>k15 p13 hu p18)
   let p20:=fun hu=>k152 p19 hu
   let p21:=nn (fun hu=>k39 p12 p20 hu)
   let p22:=fun hu=>k248 p21 hu
   k59 p10 p11 p22
  have k367:c 8 = 1 → c 23 ≠ 2 → c 17 = 1 → c 50 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=nn (fun hu=>k66 hu p0 a3)
   let p2:=fun hu=>k252 hu p1
   let p3:=fun hu=>k130 a0 hu
   let p4:=fun hu=>k272 hu a4
   let p5:=nn (fun hu=>k360 a2 hu p3 p4)
   let p6:=fun hu=>k149 p5 hu
   let p7:=nn (fun hu=>k29 p6 p3 hu)
   let p8:=fun hu=>k206 p7 hu
   let p9:=nn (fun hu=>k41 p2 hu p8)
   let p10:=fun hu=>k228 hu p9
   let p11:=nn (fun hu=>k35 hu p10 a1)
   let p12:=fun hu=>k230 p11 hu
   let p13:=fun hu=>k335 hu
   let p14:=fun hu=>k293 hu a4
   let p15:=nn (fun hu=>k50 p13 hu p14)
   let p16:=fun hu=>k255 hu p15
   let p17:=fun hu=>k141 p5 hu
   let p18:=fun hu=>k187 hu p9
   let p19:=nn (fun hu=>k21 p17 p18 hu)
   let p20:=fun hu=>k191 p19 hu
   k43 p12 p16 p20
  have k368:c 39 = 2 → c 17 = 1 → c 50 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k235 hu a0
   let p2:=fun hu=>k367 hu p1 a1 a2 a3
   let p3:=fun hu=>k193 a1 hu
   let p4:=fun hu=>k272 hu a3
   let p5:=nn (fun hu=>k46 hu p3 p4)
   let p6:=fun hu=>k267 p5 hu
   let p7:=fun hu=>k335 hu
   let p8:=fun hu=>k293 hu a3
   let p9:=nn (fun hu=>k50 p7 hu p8)
   let p10:=fun hu=>k284 p9 hu
   let p11:=nn (fun hu=>k51 p6 p10 hu)
   let p12:=fun hu=>k134 hu p11
   let p13:=nn (fun hu=>k12 hu p2 p12)
   let p14:=fun hu=>k138 p13 hu
   let p15:=nn (fun hu=>k66 p14 hu a2)
   let p16:=fun hu=>k116 hu p15
   let p17:=fun hu=>k135 p13 hu
   let p18:=fun hu=>k290 p9 hu
   let p19:=nn (fun hu=>k62 p17 p18 hu)
   let p20:=fun hu=>k115 hu p19
   let p21:=nn (fun hu=>k9 hu p16 p20)
   let p22:=fun hu=>k109 p21 hu
   let p23:=fun hu=>k156 hu a0
   let p24:=nn (fun hu=>k15 p22 hu p23)
   let p25:=fun hu=>k152 p24 hu
   let p26:=fun hu=>k112 p21 hu
   let p27:=fun hu=>k288 p9 hu
   let p28:=nn (fun hu=>k59 p26 p27 hu)
   let p29:=fun hu=>k248 hu p28
   k39 p0 p25 p29
  have k369:c 52 = 2 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k365 hu a0 a1 a2
   let p1:=fun hu=>k200 hu a1
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k196 p2 hu
   let p4:=fun hu=>k283 hu a2
   let p5:=nn (fun hu=>k49 hu p3 p4)
   let p6:=fun hu=>k100 hu p5
   let p7:=fun hu=>k108 hu a1
   let p8:=nn (fun hu=>k5 p6 hu p7)
   let p9:=fun hu=>k104 p8 hu
   let p10:=fun hu=>k299 hu a0
   let p11:=nn (fun hu=>k52 hu p9 p10)
   let p12:=fun hu=>k294 p11 hu
   let p13:=fun hu=>k193 p2 hu
   let p14:=fun hu=>k272 hu a2
   let p15:=nn (fun hu=>k46 hu p13 p14)
   let p16:=fun hu=>k267 p15 hu
   let p17:=fun hu=>k335 hu
   let p18:=fun hu=>k293 hu a2
   let p19:=nn (fun hu=>k50 p17 hu p18)
   let p20:=fun hu=>k284 p19 hu
   let p21:=nn (fun hu=>k51 p16 p20 hu)
   let p22:=fun hu=>k134 hu p21
   let p23:=fun hu=>k361 hu a0 a1 a2
   let p24:=fun hu=>k319 hu a0
   let p25:=fun hu=>k366 hu p12 p22 p23 p24 p19
   let p26:=fun hu=>k368 hu p2 p23 a2
   let p27:=nn (fun hu=>k54 p25 hu p26)
   let p28:=fun hu=>k304 p27 hu
   let p29:=nn (fun hu=>k66 hu p28 p23)
   let p30:=fun hu=>k138 hu p29
   let p31:=nn (fun hu=>k12 p30 hu p22)
   let p32:=fun hu=>k301 p27 hu
   let p33:=nn (fun hu=>k65 hu p32 p24)
   let p34:=fun hu=>k178 hu p33
   let p35:=fun hu=>k176 hu p19
   let p36:=nn (fun hu=>k18 p34 p35 hu)
   let p37:=fun hu=>k175 p36 hu
   k367 p31 p37 p2 p23 a2
  have k370:c 51 = 2 → c 41 ≠ 1 → c 36 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k165 hu a2
   let p1:=fun hu=>k216 hu a2
   let p2:=fun hu=>k223 hu a0
   let p3:=nn (fun hu=>k33 hu p1 p2)
   let p4:=fun hu=>k218 p3 hu
   let p5:=nn (fun hu=>k56 p4 a1 hu)
   let p6:=fun hu=>k172 hu p5
   let p7:=nn (fun hu=>k17 hu p0 p6)
   let p8:=fun hu=>k162 p7 hu
   let p9:=fun hu=>k266 hu a0
   let p10:=nn (fun hu=>k45 p8 hu p9)
   let p11:=fun hu=>k239 hu p10
   let p12:=fun hu=>k167 p7 hu
   let p13:=fun hu=>k286 a2 hu
   let p14:=nn (fun hu=>k55 p12 p13 hu)
   let p15:=fun hu=>k243 hu p14
   let p16:=nn (fun hu=>k38 hu p11 p15)
   let p17:=fun hu=>k244 p16 hu
   let p18:=fun hu=>k213 p3 hu
   let p19:=fun hu=>k259 hu p14
   let p20:=nn (fun hu=>k44 p18 hu p19)
   let p21:=fun hu=>k260 p20 hu
   let p22:=fun hu=>k316 hu a0
   k64 p17 p21 p22
  have k371:c 41 = 2 → c 32 ≠ 1 → c 12 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k172 hu a0
   let p1:=nn (fun hu=>k17 hu a2 p0)
   let p2:=fun hu=>k264 hu a0
   let p3:=nn (fun hu=>k45 hu a1 p2)
   k162 p1 p3
  have k372:c 32 ≠ 1 → c 41 ≠ 1 → c 12 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k371 hu a0 a2
   let p1:=nn (fun hu=>k56 hu a1 p0)
   let p2:=fun hu=>k170 hu p1
   let p3:=nn (fun hu=>k17 p2 a2 hu)
   let p4:=fun hu=>k262 hu p1
   let p5:=nn (fun hu=>k45 p4 a0 hu)
   k164 p3 p5
  have k373:c 41 ≠ 1 → c 36 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k165 hu a1
   let p1:=nn (fun hu=>k372 hu a0 p0)
   let p2:=fun hu=>k265 p1 hu
   let p3:=fun hu=>k370 hu a0 a1
   let p4:=nn (fun hu=>k67 hu p2 p3)
   let p5:=fun hu=>k314 hu p4
   let p6:=fun hu=>k286 a1 hu
   let p7:=fun hu=>k221 hu p4
   let p8:=fun hu=>k216 hu a1
   let p9:=nn (fun hu=>k33 p7 p8 hu)
   let p10:=fun hu=>k220 p9 hu
   let p11:=nn (fun hu=>k56 hu a0 p10)
   let p12:=fun hu=>k170 hu p11
   let p13:=nn (fun hu=>k17 p12 p0 hu)
   let p14:=fun hu=>k169 p13 hu
   let p15:=nn (fun hu=>k55 hu p6 p14)
   let p16:=fun hu=>k257 hu p15
   let p17:=fun hu=>k215 p9 hu
   let p18:=nn (fun hu=>k44 p16 hu p17)
   let p19:=fun hu=>k260 p18 hu
   let p20:=fun hu=>k241 hu p15
   let p21:=fun hu=>k239 hu p1
   let p22:=nn (fun hu=>k38 p20 p21 hu)
   let p23:=fun hu=>k246 p22 hu
   k64 p5 p19 p23
  have k374:c 35 = 0 → c 38 ≠ 0 → c 4 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k100 hu a0
   let p1:=nn (fun hu=>k5 p0 hu a2)
   let p2:=fun hu=>k104 p1 hu
   let p3:=fun hu=>k273 hu a0
   let p4:=nn (fun hu=>k48 p3 a3 hu)
   let p5:=fun hu=>k280 p4 hu
   k52 a1 p2 p5
  have k375:c 39 = 1 → c 56 = 2 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k293 hu a2
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k176 hu p2
   let p4:=nn (fun hu=>k373 hu p2)
   let p5:=fun hu=>k306 p4 hu
   let p6:=fun hu=>k369 hu a1 a2
   let p7:=nn (fun hu=>k68 hu p5 p6)
   let p8:=fun hu=>k317 hu p7
   let p9:=fun hu=>k301 a0 hu
   let p10:=nn (fun hu=>k65 p8 p9 hu)
   let p11:=fun hu=>k180 hu p10
   let p12:=nn (fun hu=>k18 hu p3 p11)
   let p13:=fun hu=>k173 p12 hu
   let p14:=fun hu=>k234 hu a0
   let p15:=nn (fun hu=>k35 p13 p14 hu)
   let p16:=fun hu=>k297 hu p7
   let p17:=fun hu=>k108 hu a1
   let p18:=fun hu=>k276 hu p2
   let p19:=fun hu=>k374 hu p16 p17 p18
   let p20:=fun hu=>k283 hu a2
   let p21:=nn (fun hu=>k49 p19 hu p20)
   let p22:=fun hu=>k196 hu p21
   let p23:=fun hu=>k200 hu a1
   let p24:=nn (fun hu=>k24 hu p22 p23)
   let p25:=fun hu=>k203 hu a1
   let p26:=nn (fun hu=>k358 p24 p13 hu p25 a2)
   k229 p15 p26
  have k376:c 39 = 2 → c 10 ≠ 1 → c 42 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k156 hu a0
   let p1:=nn (fun hu=>k15 hu a1 p0)
   let p2:=fun hu=>k157 p1 hu
   let p3:=fun hu=>k302 a0 hu
   let p4:=nn (fun hu=>k65 a3 hu p3)
   let p5:=fun hu=>k309 hu p4
   k57 p2 p5 a2
  have k377:c 50 = 1 → c 8 ≠ 0 → c 5 ≠ 2 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 hu a0
   let p1:=nn (fun hu=>k9 hu p0 a2)
   let p2:=fun hu=>k113 p1 hu
   let p3:=fun hu=>k139 hu a0
   let p4:=nn (fun hu=>k12 a1 p3 hu)
   let p5:=fun hu=>k137 p4 hu
   k62 p2 a3 p5
  have k378:c 56 = 2 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k375 hu a0 a1
   let p1:=fun hu=>k364 hu
   let p2:=fun hu=>k335 hu
   let p3:=fun hu=>k293 hu a1
   let p4:=nn (fun hu=>k50 p2 hu p3)
   let p5:=nn (fun hu=>k373 hu p4)
   let p6:=fun hu=>k306 p5 hu
   let p7:=fun hu=>k369 hu a0 a1
   let p8:=nn (fun hu=>k68 hu p6 p7)
   let p9:=fun hu=>k297 hu p8
   let p10:=fun hu=>k108 hu a0
   let p11:=fun hu=>k276 hu p4
   let p12:=fun hu=>k374 hu p9 p10 p11
   let p13:=fun hu=>k283 hu a1
   let p14:=nn (fun hu=>k49 p12 hu p13)
   let p15:=fun hu=>k101 hu p14
   let p16:=nn (fun hu=>k5 hu p15 p10)
   let p17:=fun hu=>k89 hu p16
   let p18:=fun hu=>k334 hu
   let p19:=fun hu=>k185 hu a0
   let p20:=nn (fun hu=>k20 p18 hu p19)
   let p21:=fun hu=>k92 hu p20
   let p22:=nn (fun hu=>k4 p17 p21 hu)
   let p23:=fun hu=>k96 p22 hu
   let p24:=nn (fun hu=>k39 p1 hu p23)
   let p25:=fun hu=>k152 hu p24
   let p26:=fun hu=>k99 p22 hu
   let p27:=fun hu=>k317 hu p8
   let p28:=fun hu=>k376 hu p25 p26 p27
   let p29:=nn (fun hu=>k54 hu p0 p28)
   let p30:=fun hu=>k303 p29 hu
   let p31:=fun hu=>k196 hu p14
   let p32:=fun hu=>k200 hu a0
   let p33:=nn (fun hu=>k24 hu p31 p32)
   let p34:=fun hu=>k233 hu p29
   let p35:=fun hu=>k203 hu a0
   let p36:=nn (fun hu=>k358 p33 p34 hu p35 a1)
   let p37:=fun hu=>k254 p36 hu
   let p38:=nn (fun hu=>k66 p30 hu p37)
   let p39:=fun hu=>k192 p33 hu
   let p40:=fun hu=>k272 hu a1
   let p41:=nn (fun hu=>k46 p39 hu p40)
   let p42:=fun hu=>k208 hu p41
   let p43:=fun hu=>k206 hu p36
   let p44:=nn (fun hu=>k29 hu p42 p43)
   let p45:=fun hu=>k129 hu p44
   let p46:=fun hu=>k154 hu p29
   let p47:=nn (fun hu=>k15 p46 p25 hu)
   let p48:=fun hu=>k111 hu p47
   let p49:=fun hu=>k290 p4 hu
   k377 p38 p45 p48 p49
  have k379:c 3 = 2 → c 38 ≠ 0 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k93 a0 hu
   let p2:=nn (fun hu=>k20 p0 hu p1)
   let p3:=fun hu=>k184 p2 hu
   let p4:=fun hu=>k378 hu a2
   let p5:=nn (fun hu=>k73 hu p3 p4)
   let p6:=fun hu=>k106 hu p5
   let p7:=fun hu=>k91 a0 hu
   let p8:=fun hu=>k335 hu
   let p9:=fun hu=>k293 hu a2
   let p10:=nn (fun hu=>k50 p8 hu p9)
   let p11:=fun hu=>k276 hu p10
   let p12:=fun hu=>k374 hu a1 p7 p11
   let p13:=fun hu=>k283 hu a2
   let p14:=nn (fun hu=>k49 p12 hu p13)
   let p15:=fun hu=>k101 hu p14
   k5 p6 p15 p7
  have k380:c 38 ≠ 0 → c 10 = 2 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k153 a1 hu
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k95 hu p2
   let p4:=fun hu=>k379 hu a0 a2
   let p5:=nn (fun hu=>k4 hu p3 p4)
   let p6:=fun hu=>k89 p5 hu
   let p7:=fun hu=>k97 p5 hu
   let p8:=fun hu=>k159 a1 hu
   let p9:=nn (fun hu=>k57 p7 hu p8)
   let p10:=fun hu=>k295 hu p9
   let p11:=nn (fun hu=>k52 a0 p10 hu)
   let p12:=fun hu=>k105 hu p11
   let p13:=nn (fun hu=>k5 p6 hu p12)
   let p14:=fun hu=>k335 hu
   let p15:=fun hu=>k293 hu a2
   let p16:=nn (fun hu=>k50 p14 hu p15)
   let p17:=fun hu=>k276 hu p16
   let p18:=fun hu=>k374 hu a0 p12 p17
   let p19:=fun hu=>k283 hu a2
   let p20:=nn (fun hu=>k49 p18 hu p19)
   k101 p13 p20
  have k381:c 56 = 0 → c 17 ≠ 1 → c 9 ≠ 0 → c 16 ≠ 2 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k198 hu a0
   let p1:=nn (fun hu=>k24 p0 a1 hu)
   let p2:=fun hu=>k146 hu p1
   let p3:=nn (fun hu=>k13 a2 hu p2)
   let p4:=fun hu=>k142 p3 hu
   let p5:=nn (fun hu=>k21 hu p4 a3)
   let p6:=fun hu=>k118 hu p5
   let p7:=fun hu=>k201 hu a0
   let p8:=fun hu=>k147 p3 hu
   let p9:=nn (fun hu=>k27 p7 p8 hu)
   let p10:=fun hu=>k123 hu p9
   k10 p6 a4 p10
  have k382:c 19 = 0 → c 16 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k293 hu a2
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k124 hu p2
   let p4:=fun hu=>k84 hu p2
   let p5:=fun hu=>k334 hu
   let p6:=fun hu=>k149 hu a0
   let p7:=fun hu=>k30 a0 hu
   let p8:=fun hu=>k272 hu a2
   let p9:=fun hu=>k360 hu p6 p7 p8
   let p10:=fun hu=>k381 hu p9 p6 a1 p3
   let p11:=fun hu=>k378 hu a2
   let p12:=nn (fun hu=>k73 p10 hu p11)
   let p13:=fun hu=>k184 hu p12
   let p14:=nn (fun hu=>k20 p5 p13 hu)
   let p15:=fun hu=>k81 hu p14
   let p16:=nn (fun hu=>k3 hu p4 p15)
   let p17:=fun hu=>k82 p16 hu
   let p18:=fun hu=>k202 hu p12
   let p19:=nn (fun hu=>k27 p17 p18 hu)
   let p20:=fun hu=>k123 hu p19
   let p21:=nn (fun hu=>k10 hu p3 p20)
   let p22:=fun hu=>k118 p21 hu
   let p23:=fun hu=>k148 hu p19
   let p24:=nn (fun hu=>k13 p6 hu p23)
   let p25:=fun hu=>k142 p24 hu
   k21 p22 p25 a1
  have k383:c 19 = 1 → c 8 ≠ 0 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=fun hu=>k272 hu a2
   let p2:=nn (fun hu=>k46 hu p0 p1)
   let p3:=fun hu=>k267 p2 hu
   let p4:=fun hu=>k335 hu
   let p5:=fun hu=>k293 hu a2
   let p6:=nn (fun hu=>k50 p4 hu p5)
   let p7:=fun hu=>k284 p6 hu
   let p8:=fun hu=>k130 hu a0
   let p9:=nn (fun hu=>k12 a1 p8 hu)
   let p10:=fun hu=>k134 p9 hu
   k51 p3 p7 p10
  have k384:c 19 ≠ 1 → c 23 = 0 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k227 a1 hu
   let p1:=fun hu=>k230 a1 hu
   let p2:=fun hu=>k335 hu
   let p3:=fun hu=>k293 hu a2
   let p4:=nn (fun hu=>k50 p2 hu p3)
   let p5:=fun hu=>k255 hu p4
   let p6:=nn (fun hu=>k43 p1 p5 hu)
   let p7:=fun hu=>k191 hu p6
   let p8:=fun hu=>k382 hu p7 a2
   let p9:=nn (fun hu=>k29 p8 a0 hu)
   let p10:=fun hu=>k206 p9 hu
   let p11:=nn (fun hu=>k41 p0 hu p10)
   let p12:=fun hu=>k187 hu p11
   let p13:=nn (fun hu=>k21 hu p12 p7)
   let p14:=fun hu=>k141 hu p13
   let p15:=fun hu=>k151 hu p9
   let p16:=nn (fun hu=>k13 p14 hu p15)
   let p17:=fun hu=>k147 p16 hu
   let p18:=fun hu=>k118 hu p13
   let p19:=fun hu=>k124 hu p4
   let p20:=nn (fun hu=>k10 p18 p19 hu)
   let p21:=fun hu=>k123 p20 hu
   let p22:=nn (fun hu=>k27 hu p17 p21)
   let p23:=fun hu=>k82 hu p22
   let p24:=fun hu=>k84 hu p4
   let p25:=fun hu=>k334 hu
   let p26:=fun hu=>k272 hu a2
   let p27:=fun hu=>k360 hu p14 a0 p26
   let p28:=fun hu=>k381 hu p27 p14 p7 p19
   let p29:=fun hu=>k378 hu a2
   let p30:=nn (fun hu=>k73 p28 hu p29)
   let p31:=fun hu=>k184 hu p30
   let p32:=nn (fun hu=>k20 p25 p31 hu)
   let p33:=fun hu=>k81 hu p32
   k3 p23 p24 p33
  have k385:c 10 = 2 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k380 hu a0 a1)
   let p1:=fun hu=>k294 p0 hu
   let p2:=fun hu=>k159 a0 hu
   let p3:=nn (fun hu=>k57 p1 hu p2)
   let p4:=fun hu=>k309 p3 hu
   let p5:=fun hu=>k297 p0 hu
   let p6:=fun hu=>k335 hu
   let p7:=fun hu=>k293 hu a1
   let p8:=nn (fun hu=>k50 p6 hu p7)
   let p9:=nn (fun hu=>k373 hu p8)
   let p10:=fun hu=>k306 p9 hu
   let p11:=nn (fun hu=>k68 p5 p10 hu)
   let p12:=fun hu=>k319 hu p11
   let p13:=nn (fun hu=>k65 hu p4 p12)
   let p14:=fun hu=>k300 hu p13
   let p15:=fun hu=>k156 a0 hu
   let p16:=nn (fun hu=>k54 p14 hu p15)
   let p17:=fun hu=>k234 hu p16
   let p18:=fun hu=>k178 hu p13
   let p19:=fun hu=>k176 hu p8
   let p20:=nn (fun hu=>k18 p18 p19 hu)
   let p21:=fun hu=>k175 p20 hu
   let p22:=nn (fun hu=>k35 hu p17 p21)
   let p23:=nn (fun hu=>k384 hu p22 a1)
   let p24:=nn (fun hu=>k383 p23 hu a1)
   let p25:=fun hu=>k138 p24 hu
   let p26:=fun hu=>k304 p16 hu
   let p27:=fun hu=>k227 p22 hu
   let p28:=fun hu=>k205 p23 hu
   let p29:=nn (fun hu=>k41 p27 p28 hu)
   let p30:=fun hu=>k254 p29 hu
   k66 p25 p26 p30
  have k386:c 5 = 0 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k109 a0 hu
   let p2:=fun hu=>k385 hu a1
   let p3:=nn (fun hu=>k15 p1 hu p2)
   let p4:=fun hu=>k152 p3 hu
   let p5:=nn (fun hu=>k39 p0 p4 hu)
   let p6:=fun hu=>k112 a0 hu
   let p7:=fun hu=>k335 hu
   let p8:=fun hu=>k293 hu a1
   let p9:=nn (fun hu=>k50 p7 hu p8)
   let p10:=fun hu=>k288 p9 hu
   let p11:=nn (fun hu=>k59 p6 p10 hu)
   k248 p5 p11
  have k387:c 19 = 1 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k386 hu a1
   let p1:=nn (fun hu=>k383 a0 hu a1)
   let p2:=fun hu=>k135 p1 hu
   let p3:=fun hu=>k335 hu
   let p4:=fun hu=>k293 hu a1
   let p5:=nn (fun hu=>k50 p3 hu p4)
   let p6:=fun hu=>k290 p5 hu
   let p7:=nn (fun hu=>k62 p2 p6 hu)
   let p8:=fun hu=>k115 hu p7
   let p9:=nn (fun hu=>k9 p0 hu p8)
   let p10:=fun hu=>k110 p9 hu
   let p11:=fun hu=>k385 hu a1
   let p12:=nn (fun hu=>k15 hu p10 p11)
   let p13:=fun hu=>k157 p12 hu
   let p14:=fun hu=>k176 hu p5
   let p15:=fun hu=>k205 a0 hu
   let p16:=fun hu=>k138 p1 hu
   let p17:=fun hu=>k116 p9 hu
   let p18:=nn (fun hu=>k66 p16 p17 hu)
   let p19:=fun hu=>k254 hu p18
   let p20:=nn (fun hu=>k41 hu p15 p19)
   let p21:=fun hu=>k227 hu p20
   let p22:=fun hu=>k154 p12 hu
   let p23:=fun hu=>k305 hu p18
   let p24:=nn (fun hu=>k54 p22 hu p23)
   let p25:=fun hu=>k234 hu p24
   let p26:=nn (fun hu=>k35 p21 p25 hu)
   let p27:=fun hu=>k175 hu p26
   let p28:=nn (fun hu=>k18 hu p14 p27)
   let p29:=fun hu=>k178 p28 hu
   let p30:=fun hu=>k301 p24 hu
   let p31:=nn (fun hu=>k65 p29 p30 hu)
   let p32:=fun hu=>k310 hu p31
   let p33:=nn (fun hu=>k57 p13 hu p32)
   let p34:=fun hu=>k98 hu p33
   let p35:=nn (fun hu=>k373 hu p5)
   let p36:=fun hu=>k306 p35 hu
   let p37:=fun hu=>k319 p31 hu
   let p38:=nn (fun hu=>k68 hu p36 p37)
   let p39:=fun hu=>k297 hu p38
   let p40:=fun hu=>k379 hu p39 a1
   let p41:=nn (fun hu=>k4 hu p34 p40)
   let p42:=fun hu=>k89 p41 hu
   let p43:=fun hu=>k295 hu p33
   let p44:=nn (fun hu=>k52 p39 p43 hu)
   let p45:=fun hu=>k105 hu p44
   let p46:=nn (fun hu=>k5 p42 hu p45)
   let p47:=fun hu=>k276 hu p5
   let p48:=fun hu=>k374 hu p39 p45 p47
   let p49:=fun hu=>k283 hu a1
   let p50:=nn (fun hu=>k49 p48 hu p49)
   k101 p46 p50
  have k388:c 49 = 2 → c 42 ≠ 0 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k310 hu a0
   let p1:=nn (fun hu=>k57 a1 hu p0)
   let p2:=fun hu=>k98 hu p1
   let p3:=fun hu=>k335 hu
   let p4:=fun hu=>k293 hu a2
   let p5:=nn (fun hu=>k50 p3 hu p4)
   let p6:=nn (fun hu=>k373 hu p5)
   let p7:=fun hu=>k306 p6 hu
   let p8:=fun hu=>k319 a0 hu
   let p9:=nn (fun hu=>k68 hu p7 p8)
   let p10:=fun hu=>k297 hu p9
   let p11:=fun hu=>k379 hu p10 a2
   let p12:=nn (fun hu=>k4 hu p2 p11)
   let p13:=fun hu=>k89 p12 hu
   let p14:=fun hu=>k295 hu p1
   let p15:=nn (fun hu=>k52 p10 p14 hu)
   let p16:=fun hu=>k105 hu p15
   let p17:=nn (fun hu=>k5 p13 hu p16)
   let p18:=fun hu=>k276 hu p5
   let p19:=fun hu=>k374 hu p10 p16 p18
   let p20:=fun hu=>k283 hu a2
   let p21:=nn (fun hu=>k49 p19 hu p20)
   k101 p17 p21
  have k389:c 39 = 2 → c 29 ≠ 2 → c 50 ≠ 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 a0 hu
   let p1:=nn (fun hu=>k66 hu a2 p0)
   let p2:=fun hu=>k252 hu p1
   let p3:=fun hu=>k235 hu a0
   let p4:=nn (fun hu=>k35 a3 hu p3)
   let p5:=fun hu=>k228 p4 hu
   k41 p2 p5 a1
  have k390:c 39 = 1 → c 49 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k301 a0 hu
   let p1:=nn (fun hu=>k65 hu p0 a1)
   let p2:=fun hu=>k178 hu p1
   let p3:=fun hu=>k335 hu
   let p4:=fun hu=>k293 hu a2
   let p5:=nn (fun hu=>k50 p3 hu p4)
   let p6:=fun hu=>k176 hu p5
   let p7:=nn (fun hu=>k18 p2 p6 hu)
   let p8:=fun hu=>k387 hu a2
   let p9:=fun hu=>k384 p8 hu a2
   let p10:=fun hu=>k234 hu a0
   let p11:=nn (fun hu=>k35 p9 p10 hu)
   k175 p7 p11
  have k391:c 29 = 2 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k188 hu a0
   let p1:=fun hu=>k382 hu p0 a1
   let p2:=fun hu=>k387 hu a1
   let p3:=fun hu=>k206 hu a0
   k29 p1 p2 p3
  have k392:c 50 = 1 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k293 hu a1
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k290 p2 hu
   let p4:=fun hu=>k386 hu a1
   let p5:=fun hu=>k116 hu a0
   let p6:=nn (fun hu=>k9 p4 p5 hu)
   let p7:=fun hu=>k115 p6 hu
   let p8:=nn (fun hu=>k62 hu p3 p7)
   let p9:=fun hu=>k135 hu p8
   let p10:=fun hu=>k139 hu a0
   let p11:=fun hu=>k253 hu a0
   let p12:=fun hu=>k391 hu a1
   let p13:=nn (fun hu=>k41 hu p11 p12)
   let p14:=fun hu=>k204 hu p13
   let p15:=fun hu=>k387 hu a1
   let p16:=nn (fun hu=>k29 p14 p15 hu)
   let p17:=fun hu=>k131 hu p16
   k12 p9 p10 p17
  have k393:c 39 = 1 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k390 a0 hu a1)
   let p1:=fun hu=>k155 hu a0
   let p2:=fun hu=>k385 hu a1
   let p3:=nn (fun hu=>k15 hu p1 p2)
   let p4:=fun hu=>k157 p3 hu
   k388 p0 p4 a1
  have k394:c 57 = 2 → False :=fun a0=>
   let p0:=fun hu=>k386 hu a0
   let p1:=fun hu=>k393 hu a0
   let p2:=fun hu=>k391 hu a0
   let p3:=fun hu=>k392 hu a0
   let p4:=fun hu=>k387 hu a0
   let p5:=fun hu=>k384 p4 hu a0
   let p6:=fun hu=>k389 hu p2 p3 p5
   let p7:=nn (fun hu=>k54 hu p1 p6)
   let p8:=fun hu=>k154 hu p7
   let p9:=fun hu=>k385 hu a0
   let p10:=nn (fun hu=>k15 p8 hu p9)
   let p11:=fun hu=>k110 hu p10
   let p12:=fun hu=>k303 p7 hu
   let p13:=nn (fun hu=>k66 p12 p3 hu)
   let p14:=fun hu=>k117 hu p13
   k9 p0 p11 p14
  have k395:c 35 = 0 → c 34 ≠ 2 → c 4 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 hu a0
   let p1:=nn (fun hu=>k48 p0 hu a1)
   let p2:=fun hu=>k279 p1 hu
   let p3:=fun hu=>k100 hu a0
   let p4:=nn (fun hu=>k5 p3 a2 hu)
   let p5:=fun hu=>k105 p4 hu
   k52 a3 p2 p5
  have k396:c 50 = 2 → c 19 ≠ 1 → c 56 ≠ 2 → c 4 ≠ 1 → c 43 ≠ 2 → c 5 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k117 hu a0
   let p2:=nn (fun hu=>k9 hu a5 p1)
   let p3:=fun hu=>k112 p2 hu
   let p4:=nn (fun hu=>k59 p3 hu a4)
   let p5:=fun hu=>k288 hu p4
   let p6:=nn (fun hu=>k50 p0 p5 hu)
   let p7:=fun hu=>k277 hu p6
   let p8:=fun hu=>k395 hu p7 a3 a6
   let p9:=fun hu=>k113 p2 hu
   let p10:=fun hu=>k291 p6 hu
   let p11:=nn (fun hu=>k62 p9 hu p10)
   let p12:=fun hu=>k136 hu p11
   let p13:=fun hu=>k140 hu a0
   let p14:=nn (fun hu=>k12 hu p12 p13)
   let p15:=fun hu=>k132 p14 hu
   let p16:=fun hu=>k285 p6 hu
   let p17:=nn (fun hu=>k51 p15 hu p16)
   let p18:=fun hu=>k268 hu p17
   let p19:=fun hu=>k129 p14 hu
   let p20:=nn (fun hu=>k29 p19 a1 hu)
   let p21:=fun hu=>k209 p20 hu
   let p22:=nn (fun hu=>k46 hu p18 p21)
   let p23:=fun hu=>k270 p22 hu
   let p24:=fun hu=>k394 hu
   let p25:=nn (fun hu=>k74 p23 hu p24)
   let p26:=fun hu=>k282 hu p25
   let p27:=nn (fun hu=>k49 p8 p26 hu)
   let p28:=fun hu=>k102 hu p27
   let p29:=nn (fun hu=>k5 hu a3 p28)
   let p30:=fun hu=>k106 p29 hu
   let p31:=fun hu=>k192 hu p22
   let p32:=fun hu=>k197 hu p27
   let p33:=nn (fun hu=>k24 p31 hu p32)
   let p34:=fun hu=>k199 p33 hu
   k73 p30 p34 a2
  have k397:c 36 = 1 → c 46 ≠ 0 → c 10 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k110 hu a2
   let p1:=fun hu=>k290 a0 hu
   let p2:=nn (fun hu=>k62 a1 p1 hu)
   let p3:=fun hu=>k115 hu p2
   let p4:=nn (fun hu=>k9 hu p0 p3)
   let p5:=fun hu=>k288 a0 hu
   let p6:=fun hu=>k364 hu
   let p7:=fun hu=>k152 a2 hu
   let p8:=nn (fun hu=>k39 p6 p7 hu)
   let p9:=fun hu=>k248 p8 hu
   let p10:=nn (fun hu=>k59 hu p5 p9)
   k112 p4 p10
  have k398:c 19 = 2 → c 8 ≠ 1 → c 56 ≠ 2 → c 4 ≠ 1 → c 10 = 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k131 hu a0
   let p2:=nn (fun hu=>k12 hu a1 p1)
   let p3:=fun hu=>k135 p2 hu
   let p4:=fun hu=>k397 hu p3 a4
   let p5:=nn (fun hu=>k50 p0 p4 hu)
   let p6:=fun hu=>k277 hu p5
   let p7:=fun hu=>k395 hu p6 a3 a5
   let p8:=fun hu=>k132 p2 hu
   let p9:=fun hu=>k285 p5 hu
   let p10:=nn (fun hu=>k51 p8 hu p9)
   let p11:=fun hu=>k268 hu p10
   let p12:=fun hu=>k209 a0 hu
   let p13:=nn (fun hu=>k46 hu p11 p12)
   let p14:=fun hu=>k270 p13 hu
   let p15:=fun hu=>k394 hu
   let p16:=nn (fun hu=>k74 p14 hu p15)
   let p17:=fun hu=>k282 hu p16
   let p18:=nn (fun hu=>k49 p7 p17 hu)
   let p19:=fun hu=>k102 hu p18
   let p20:=nn (fun hu=>k5 hu a3 p19)
   let p21:=fun hu=>k106 p20 hu
   let p22:=fun hu=>k192 hu p13
   let p23:=fun hu=>k197 hu p18
   let p24:=nn (fun hu=>k24 p22 hu p23)
   let p25:=fun hu=>k199 p24 hu
   k73 p21 p25 a2
  have k399:c 36 = 2 → c 30 ≠ 1 → c 16 ≠ 2 → c 9 ≠ 0 → c 3 = 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k277 hu a0
   let p1:=fun hu=>k90 a4 hu
   let p2:=fun hu=>k395 hu p0 p1 a5
   let p3:=fun hu=>k256 hu a0
   let p4:=nn (fun hu=>k43 hu a1 p3)
   let p5:=fun hu=>k189 hu p4
   let p6:=nn (fun hu=>k21 p5 hu a2)
   let p7:=fun hu=>k119 hu p6
   let p8:=fun hu=>k125 hu a0
   let p9:=nn (fun hu=>k10 hu p7 p8)
   let p10:=fun hu=>k121 p9 hu
   let p11:=fun hu=>k142 hu p6
   let p12:=nn (fun hu=>k13 a3 p11 hu)
   let p13:=fun hu=>k148 p12 hu
   let p14:=nn (fun hu=>k27 p10 hu p13)
   let p15:=fun hu=>k202 p14 hu
   let p16:=fun hu=>k334 hu
   let p17:=fun hu=>k92 a4 hu
   let p18:=nn (fun hu=>k20 p16 p17 hu)
   let p19:=fun hu=>k185 p18 hu
   let p20:=nn (fun hu=>k73 hu p15 p19)
   let p21:=nn (fun hu=>k381 p20 hu a3 a2 p7)
   let p22:=fun hu=>k196 p21 hu
   let p23:=fun hu=>k106 hu p20
   let p24:=nn (fun hu=>k5 p23 p1 hu)
   let p25:=fun hu=>k102 p24 hu
   k49 p2 p22 p25
  have k400:c 18 = 2 → c 6 ≠ 1 → c 16 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 hu a0
   let p1:=nn (fun hu=>k10 hu a1 p0)
   let p2:=fun hu=>k118 p1 hu
   let p3:=fun hu=>k148 hu a0
   let p4:=nn (fun hu=>k13 a3 hu p3)
   let p5:=fun hu=>k142 p4 hu
   k21 p2 p5 a2
  have k401:c 19 ≠ 1 → c 3 = 1 → c 10 = 1 → c 38 ≠ 0 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k233 hu a4
   let p2:=fun hu=>k303 a4 hu
   let p3:=fun hu=>k334 hu
   let p4:=fun hu=>k92 a1 hu
   let p5:=nn (fun hu=>k20 p3 p4 hu)
   let p6:=fun hu=>k185 p5 hu
   let p7:=fun hu=>k90 a1 hu
   let p8:=fun hu=>k364 hu
   let p9:=fun hu=>k95 a1 hu
   let p10:=nn (fun hu=>k39 p8 p9 hu)
   let p11:=fun hu=>k248 p10 hu
   let p12:=fun hu=>k110 hu a2
   let p13:=fun hu=>k396 hu a0 p6 p7 p11 p12 a3
   let p14:=nn (fun hu=>k66 p2 hu p13)
   let p15:=fun hu=>k139 hu p14
   let p16:=fun hu=>k398 hu p15 p6 p7 a2 a3
   let p17:=nn (fun hu=>k29 hu a0 p16)
   let p18:=fun hu=>k204 p17 hu
   let p19:=fun hu=>k253 hu p14
   let p20:=nn (fun hu=>k41 p18 p19 hu)
   let p21:=fun hu=>k229 hu p20
   let p22:=nn (fun hu=>k35 p1 hu p21)
   let p23:=fun hu=>k231 p22 hu
   let p24:=fun hu=>k188 hu p20
   let p25:=fun hu=>k149 hu p17
   let p26:=fun hu=>k399 hu p23 p24 p25 a1 a3
   let p27:=nn (fun hu=>k50 p0 hu p26)
   let p28:=fun hu=>k292 p27 hu
   let p29:=fun hu=>k394 hu
   let p30:=nn (fun hu=>k74 hu p28 p29)
   let p31:=fun hu=>k281 hu p30
   let p32:=fun hu=>k84 hu p27
   let p33:=fun hu=>k81 hu p5
   let p34:=nn (fun hu=>k3 hu p32 p33)
   let p35:=fun hu=>k82 p34 hu
   let p36:=fun hu=>k124 hu p27
   let p37:=fun hu=>k400 hu p36 p24 p25
   let p38:=nn (fun hu=>k27 p35 hu p37)
   let p39:=fun hu=>k202 p38 hu
   let p40:=nn (fun hu=>k73 hu p39 p6)
   let p41:=nn (fun hu=>k381 p40 hu p25 p24 p36)
   let p42:=fun hu=>k196 p41 hu
   let p43:=fun hu=>k106 hu p40
   let p44:=nn (fun hu=>k5 p43 p7 hu)
   let p45:=fun hu=>k102 p44 hu
   k49 p31 p42 p45
  have k402:c 9 ≠ 0 → c 18 ≠ 2 → c 30 ≠ 1 → c 16 ≠ 2 → c 3 = 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k399 hu a2 a3 a0 a4 a5
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k292 p2 hu
   let p4:=fun hu=>k394 hu
   let p5:=nn (fun hu=>k74 hu p3 p4)
   let p6:=fun hu=>k281 hu p5
   let p7:=fun hu=>k84 hu p2
   let p8:=fun hu=>k334 hu
   let p9:=fun hu=>k92 a4 hu
   let p10:=nn (fun hu=>k20 p8 p9 hu)
   let p11:=fun hu=>k81 hu p10
   let p12:=nn (fun hu=>k3 hu p7 p11)
   let p13:=fun hu=>k82 p12 hu
   let p14:=nn (fun hu=>k27 p13 hu a1)
   let p15:=fun hu=>k202 p14 hu
   let p16:=fun hu=>k185 p10 hu
   let p17:=nn (fun hu=>k73 hu p15 p16)
   let p18:=fun hu=>k124 hu p2
   let p19:=nn (fun hu=>k381 p17 hu a0 a3 p18)
   let p20:=fun hu=>k196 p19 hu
   let p21:=fun hu=>k106 hu p17
   let p22:=fun hu=>k90 a4 hu
   let p23:=nn (fun hu=>k5 p21 p22 hu)
   let p24:=fun hu=>k102 p23 hu
   k49 p6 p20 p24
  have k403:c 57 = 0 → c 35 ≠ 2 → c 17 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu a0
   let p1:=nn (fun hu=>k49 p0 hu a1)
   let p2:=fun hu=>k196 hu p1
   let p3:=fun hu=>k270 hu a0
   let p4:=nn (fun hu=>k46 p3 a3 hu)
   let p5:=fun hu=>k194 hu p4
   k24 a2 p2 p5
  have k404:c 35 ≠ 2 → c 17 ≠ 0 → c 33 ≠ 1 → c 4 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k403 hu a0 a1 a2
   let p1:=fun hu=>k394 hu
   let p2:=nn (fun hu=>k74 p0 hu p1)
   let p3:=fun hu=>k282 hu p2
   let p4:=nn (fun hu=>k49 hu p3 a0)
   let p5:=fun hu=>k335 hu
   let p6:=fun hu=>k292 hu p2
   let p7:=nn (fun hu=>k50 p5 p6 hu)
   let p8:=fun hu=>k277 hu p7
   k395 p4 p8 a3 a4
  have k405:c 17 ≠ 0 → c 33 ≠ 1 → c 56 ≠ 2 → c 4 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k404 hu a0 a1 a3 a4)
   let p1:=fun hu=>k102 hu p0
   let p2:=nn (fun hu=>k5 hu a3 p1)
   let p3:=fun hu=>k106 p2 hu
   let p4:=fun hu=>k197 hu p0
   let p5:=nn (fun hu=>k24 a0 hu p4)
   let p6:=fun hu=>k199 p5 hu
   k73 p3 p6 a2
  have k406:c 10 = 1 → c 42 = 0 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k97 hu a1
   let p1:=fun hu=>k364 hu
   let p2:=fun hu=>k152 a0 hu
   let p3:=nn (fun hu=>k39 p1 p2 hu)
   let p4:=fun hu=>k96 hu p3
   let p5:=nn (fun hu=>k4 p0 hu p4)
   let p6:=fun hu=>k294 hu a1
   let p7:=nn (fun hu=>k401 hu p5 a0 p6 a2)
   let p8:=fun hu=>k208 p7 hu
   let p9:=fun hu=>k334 hu
   let p10:=fun hu=>k92 p5 hu
   let p11:=nn (fun hu=>k20 p9 p10 hu)
   let p12:=fun hu=>k185 p11 hu
   let p13:=fun hu=>k90 p5 hu
   let p14:=nn (fun hu=>k405 hu p8 p12 p13 p6)
   let p15:=fun hu=>k144 hu p14
   let p16:=fun hu=>k150 hu p7
   let p17:=nn (fun hu=>k13 p15 p16 hu)
   let p18:=fun hu=>k148 p17 hu
   let p19:=fun hu=>k143 p17 hu
   let p20:=nn (fun hu=>k402 p15 p18 hu p19 p5 p6)
   let p21:=fun hu=>k190 hu p20
   let p22:=nn (fun hu=>k21 hu p21 p19)
   let p23:=fun hu=>k186 p22 hu
   let p24:=fun hu=>k205 p7 hu
   let p25:=fun hu=>k233 hu a2
   let p26:=fun hu=>k231 hu p20
   let p27:=nn (fun hu=>k35 p25 p26 hu)
   let p28:=fun hu=>k229 p27 hu
   k41 p23 p24 p28
  have k407:c 36 = 2 → c 8 ≠ 1 → c 10 = 2 → c 50 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k153 a2 hu
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k247 p2 hu
   let p4:=fun hu=>k289 a0 hu
   let p5:=nn (fun hu=>k59 hu p3 p4)
   let p6:=fun hu=>k112 hu p5
   let p7:=fun hu=>k111 hu a2
   let p8:=nn (fun hu=>k9 p6 hu p7)
   let p9:=fun hu=>k114 p8 hu
   let p10:=fun hu=>k291 a0 hu
   let p11:=nn (fun hu=>k62 hu p9 p10)
   let p12:=fun hu=>k135 hu p11
   let p13:=fun hu=>k116 p8 hu
   let p14:=nn (fun hu=>k66 a3 p13 hu)
   let p15:=fun hu=>k140 hu p14
   k12 p12 a1 p15
  have k408:c 8 ≠ 0 → c 46 ≠ 1 → c 8 ≠ 1 → c 5 ≠ 2 → c 50 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k377 hu a0 a3 a1
   let p1:=nn (fun hu=>k12 a0 a2 hu)
   let p2:=fun hu=>k140 p1 hu
   k66 a4 p0 p2
  have k409:c 19 = 1 → c 10 = 2 → c 50 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k130 hu a0
   let p2:=fun hu=>k407 hu p1 a1 a2
   let p3:=nn (fun hu=>k50 p0 hu p2)
   let p4:=fun hu=>k292 p3 hu
   let p5:=fun hu=>k385 a1 hu
   let p6:=nn (fun hu=>k74 hu p4 p5)
   let p7:=fun hu=>k270 hu p6
   let p8:=fun hu=>k208 a0 hu
   let p9:=nn (fun hu=>k46 p7 p8 hu)
   let p10:=fun hu=>k290 p3 hu
   let p11:=fun hu=>k111 hu a1
   let p12:=nn (fun hu=>k408 hu p10 p1 p11 a2)
   let p13:=fun hu=>k132 p12 hu
   let p14:=fun hu=>k284 p3 hu
   let p15:=nn (fun hu=>k51 p13 p14 hu)
   k269 p9 p15
  have k410:c 19 = 2 → c 35 ≠ 0 → c 30 ≠ 1 → c 6 ≠ 1 → c 9 ≠ 0 → c 19 ≠ 1 → c 56 ≠ 1 → c 4 ≠ 2 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k151 hu a0
   let p1:=nn (fun hu=>k13 a4 hu p0)
   let p2:=fun hu=>k206 a0 hu
   let p3:=fun hu=>k356 hu a5 a4 a8 p2
   let p4:=nn (fun hu=>k43 hu a2 p3)
   let p5:=fun hu=>k189 hu p4
   let p6:=nn (fun hu=>k357 p1 p5 hu a3)
   let p7:=fun hu=>k203 p6 hu
   let p8:=nn (fun hu=>k73 hu a6 p7)
   let p9:=fun hu=>k106 hu p8
   let p10:=nn (fun hu=>k5 p9 hu a7)
   let p11:=fun hu=>k101 p10 hu
   let p12:=fun hu=>k198 hu p8
   let p13:=fun hu=>k209 a0 hu
   let p14:=fun hu=>k360 hu a4 a5 p13
   let p15:=nn (fun hu=>k24 p12 p14 hu)
   let p16:=fun hu=>k197 p15 hu
   k49 a1 p11 p16
  have k411:c 36 = 1 → c 9 ≠ 0 → c 42 = 0 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=fun hu=>k394 hu
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k281 hu p2
   let p4:=fun hu=>k334 hu
   let p5:=fun hu=>k97 hu a2
   let p6:=fun hu=>k364 hu
   let p7:=fun hu=>k154 hu a3
   let p8:=fun hu=>k406 hu a2 a3
   let p9:=nn (fun hu=>k15 p7 p8 hu)
   let p10:=fun hu=>k153 p9 hu
   let p11:=nn (fun hu=>k39 p6 hu p10)
   let p12:=fun hu=>k95 hu p11
   let p13:=nn (fun hu=>k4 p5 p12 hu)
   let p14:=fun hu=>k93 p13 hu
   let p15:=nn (fun hu=>k20 p4 hu p14)
   let p16:=fun hu=>k184 p15 hu
   let p17:=fun hu=>k255 hu a0
   let p18:=fun hu=>k303 a3 hu
   let p19:=fun hu=>k409 hu p9 p18
   let p20:=fun hu=>k233 hu a3
   let p21:=fun hu=>k124 hu a0
   let p22:=fun hu=>k91 p13 hu
   let p23:=fun hu=>k410 hu p3 p17 p21 a1 p19 p16 p22 p20
   let p24:=nn (fun hu=>k29 hu p19 p23)
   let p25:=fun hu=>k129 hu p24
   let p26:=fun hu=>k111 hu p9
   let p27:=fun hu=>k290 a0 hu
   let p28:=fun hu=>k377 hu p25 p26 p27
   let p29:=nn (fun hu=>k66 p18 p28 hu)
   let p30:=fun hu=>k254 hu p29
   let p31:=fun hu=>k356 hu p19 a1 p20 p30
   let p32:=nn (fun hu=>k43 hu p17 p31)
   let p33:=fun hu=>k189 hu p32
   let p34:=fun hu=>k204 p24 hu
   let p35:=nn (fun hu=>k41 p34 hu p30)
   let p36:=fun hu=>k187 hu p35
   let p37:=nn (fun hu=>k21 p33 p36 hu)
   let p38:=fun hu=>k143 hu p37
   let p39:=nn (fun hu=>k13 a1 hu p38)
   let p40:=nn (fun hu=>k357 p39 p33 hu p21)
   let p41:=fun hu=>k203 p40 hu
   let p42:=nn (fun hu=>k73 hu p16 p41)
   let p43:=fun hu=>k106 hu p42
   let p44:=nn (fun hu=>k5 p43 hu p22)
   let p45:=fun hu=>k101 p44 hu
   let p46:=fun hu=>k198 hu p42
   let p47:=fun hu=>k145 p39 hu
   let p48:=nn (fun hu=>k24 p46 p47 hu)
   let p49:=fun hu=>k197 p48 hu
   k49 p3 p45 p49
  have k412:c 17 = 2 → c 35 ≠ 1 → c 33 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=nn (fun hu=>k49 hu a1 p0)
   let p2:=fun hu=>k281 p1 hu
   let p3:=fun hu=>k194 a0 hu
   let p4:=nn (fun hu=>k46 a2 hu p3)
   let p5:=fun hu=>k271 p4 hu
   let p6:=fun hu=>k394 hu
   k74 p2 p5 p6
  have k413:c 17 = 1 → c 29 ≠ 2 → c 18 ≠ 0 → c 6 ≠ 2 → c 9 ≠ 0 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k145 hu a0
   let p1:=nn (fun hu=>k13 a4 p0 hu)
   let p2:=fun hu=>k148 p1 hu
   let p3:=nn (fun hu=>k27 a2 hu p2)
   let p4:=fun hu=>k122 hu p3
   let p5:=nn (fun hu=>k10 hu p4 a3)
   let p6:=fun hu=>k118 p5 hu
   let p7:=fun hu=>k151 p1 hu
   let p8:=nn (fun hu=>k29 hu a5 p7)
   let p9:=fun hu=>k204 p8 hu
   let p10:=nn (fun hu=>k41 p9 hu a1)
   let p11:=fun hu=>k187 hu p10
   let p12:=fun hu=>k143 p1 hu
   k21 p6 p11 p12
  have k414:c 17 = 2 → c 33 ≠ 0 → c 3 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k412 a0 hu a1)
   let p1:=fun hu=>k101 hu p0
   let p2:=fun hu=>k91 a2 hu
   let p3:=nn (fun hu=>k5 hu p1 p2)
   let p4:=fun hu=>k334 hu
   let p5:=fun hu=>k93 a2 hu
   let p6:=nn (fun hu=>k20 p4 hu p5)
   let p7:=fun hu=>k184 p6 hu
   let p8:=fun hu=>k200 a0 hu
   let p9:=nn (fun hu=>k73 hu p7 p8)
   k106 p3 p9
  have k415:c 9 ≠ 0 → c 42 = 0 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 hu a2
   let p1:=fun hu=>k406 hu a1 a2
   let p2:=nn (fun hu=>k15 p0 p1 hu)
   let p3:=fun hu=>k303 a2 hu
   let p4:=fun hu=>k409 hu p2 p3
   let p5:=fun hu=>k334 hu
   let p6:=fun hu=>k97 hu a1
   let p7:=fun hu=>k364 hu
   let p8:=fun hu=>k153 p2 hu
   let p9:=nn (fun hu=>k39 p7 hu p8)
   let p10:=fun hu=>k95 hu p9
   let p11:=nn (fun hu=>k4 p6 p10 hu)
   let p12:=fun hu=>k93 p11 hu
   let p13:=nn (fun hu=>k20 p5 hu p12)
   let p14:=fun hu=>k80 hu p13
   let p15:=fun hu=>k335 hu
   let p16:=fun hu=>k411 hu a0 a1 a2
   let p17:=nn (fun hu=>k50 p15 p16 hu)
   let p18:=fun hu=>k85 hu p17
   let p19:=nn (fun hu=>k3 hu p14 p18)
   let p20:=fun hu=>k82 p19 hu
   let p21:=nn (fun hu=>k407 p17 hu p2 p3)
   let p22:=fun hu=>k139 p21 hu
   let p23:=nn (fun hu=>k66 p3 p22 hu)
   let p24:=fun hu=>k254 hu p23
   let p25:=fun hu=>k125 hu p17
   let p26:=fun hu=>k413 hu p24 p20 p25 a0 p4
   let p27:=fun hu=>k133 p21 hu
   let p28:=fun hu=>k285 p17 hu
   let p29:=nn (fun hu=>k51 hu p27 p28)
   let p30:=fun hu=>k267 hu p29
   let p31:=fun hu=>k414 hu p30 p11
   let p32:=nn (fun hu=>k24 hu p26 p31)
   let p33:=fun hu=>k198 p32 hu
   let p34:=fun hu=>k184 p13 hu
   let p35:=nn (fun hu=>k73 p33 p34 hu)
   let p36:=fun hu=>k203 hu p35
   let p37:=nn (fun hu=>k27 p20 hu p36)
   let p38:=fun hu=>k147 hu p37
   let p39:=nn (fun hu=>k13 a0 p38 hu)
   let p40:=fun hu=>k151 p39 hu
   let p41:=nn (fun hu=>k29 hu p4 p40)
   let p42:=fun hu=>k204 p41 hu
   let p43:=fun hu=>k122 hu p37
   let p44:=nn (fun hu=>k10 hu p43 p25)
   let p45:=fun hu=>k118 p44 hu
   let p46:=fun hu=>k143 p39 hu
   let p47:=nn (fun hu=>k21 p45 hu p46)
   let p48:=fun hu=>k187 p47 hu
   k41 p42 p48 p24
  have k416:c 33 = 0 → c 10 = 2 → c 50 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k270 a0 hu
   let p2:=fun hu=>k385 a1 hu
   let p3:=nn (fun hu=>k74 p1 hu p2)
   let p4:=fun hu=>k292 hu p3
   let p5:=nn (fun hu=>k50 p0 p4 hu)
   let p6:=nn (fun hu=>k407 p5 hu a1 a2)
   let p7:=fun hu=>k267 a0 hu
   let p8:=fun hu=>k285 p5 hu
   let p9:=nn (fun hu=>k51 p7 hu p8)
   k133 p6 p9
  have k417:c 42 = 0 → c 39 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k415 hu a0 a1)
   let p1:=fun hu=>k144 p0 hu
   let p2:=fun hu=>k154 hu a1
   let p3:=fun hu=>k406 hu a0 a1
   let p4:=nn (fun hu=>k15 p2 p3 hu)
   let p5:=fun hu=>k303 a1 hu
   let p6:=fun hu=>k416 hu p4 p5
   let p7:=fun hu=>k149 p0 hu
   let p8:=fun hu=>k409 hu p4 p5
   let p9:=nn (fun hu=>k29 p7 p8 hu)
   let p10:=fun hu=>k209 p9 hu
   let p11:=nn (fun hu=>k46 p6 hu p10)
   let p12:=fun hu=>k193 hu p11
   let p13:=fun hu=>k97 hu a0
   let p14:=fun hu=>k364 hu
   let p15:=fun hu=>k153 p4 hu
   let p16:=nn (fun hu=>k39 p14 hu p15)
   let p17:=fun hu=>k95 hu p16
   let p18:=nn (fun hu=>k4 p13 p17 hu)
   let p19:=fun hu=>k414 hu p6 p18
   k24 p1 p12 p19
  have k418:c 36 = 1 → c 17 = 1 → c 10 = 2 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k255 hu a0
   let p1:=fun hu=>k303 a3 hu
   let p2:=fun hu=>k409 hu a2 p1
   let p3:=fun hu=>k416 hu a2 p1
   let p4:=fun hu=>k193 a1 hu
   let p5:=nn (fun hu=>k46 p3 p4 hu)
   let p6:=fun hu=>k209 hu p5
   let p7:=nn (fun hu=>k29 hu p2 p6)
   let p8:=fun hu=>k149 hu p7
   let p9:=fun hu=>k233 hu a3
   let p10:=fun hu=>k129 hu p7
   let p11:=fun hu=>k111 hu a2
   let p12:=fun hu=>k290 a0 hu
   let p13:=fun hu=>k377 hu p10 p11 p12
   let p14:=nn (fun hu=>k66 p1 p13 hu)
   let p15:=fun hu=>k254 hu p14
   let p16:=fun hu=>k356 hu p2 p8 p9 p15
   let p17:=nn (fun hu=>k43 hu p0 p16)
   let p18:=fun hu=>k189 hu p17
   let p19:=fun hu=>k204 p7 hu
   let p20:=nn (fun hu=>k41 p19 hu p15)
   let p21:=fun hu=>k187 hu p20
   let p22:=fun hu=>k145 hu a1
   let p23:=nn (fun hu=>k13 p8 p22 hu)
   let p24:=fun hu=>k143 p23 hu
   k21 p18 p21 p24
  have k419:c 17 = 1 → c 1 ≠ 1 → c 10 = 2 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k418 hu a0 a2 a3
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k85 hu p2
   let p4:=nn (fun hu=>k3 hu a1 p3)
   let p5:=fun hu=>k82 p4 hu
   let p6:=fun hu=>k125 hu p2
   let p7:=fun hu=>k303 a3 hu
   let p8:=fun hu=>k409 hu a2 p7
   let p9:=fun hu=>k416 hu a2 p7
   let p10:=fun hu=>k193 a0 hu
   let p11:=nn (fun hu=>k46 p9 p10 hu)
   let p12:=fun hu=>k209 hu p11
   let p13:=nn (fun hu=>k29 hu p8 p12)
   let p14:=fun hu=>k149 hu p13
   let p15:=nn (fun hu=>k413 a0 hu p5 p6 p14 p8)
   let p16:=nn (fun hu=>k407 p2 hu a2 p7)
   let p17:=fun hu=>k139 p16 hu
   let p18:=nn (fun hu=>k66 p7 p17 hu)
   k254 p15 p18
  have k420:c 36 = 2 → c 18 ≠ 2 → c 9 ≠ 0 → c 1 ≠ 1 → c 10 = 2 → c 50 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k409 hu a4 a5
   let p1:=fun hu=>k85 hu a0
   let p2:=nn (fun hu=>k3 hu a3 p1)
   let p3:=fun hu=>k82 p2 hu
   let p4:=nn (fun hu=>k27 p3 hu a1)
   let p5:=fun hu=>k147 hu p4
   let p6:=nn (fun hu=>k13 a2 p5 hu)
   let p7:=fun hu=>k151 p6 hu
   let p8:=nn (fun hu=>k29 hu p0 p7)
   let p9:=fun hu=>k204 p8 hu
   let p10:=fun hu=>k122 hu p4
   let p11:=fun hu=>k125 hu a0
   let p12:=nn (fun hu=>k10 hu p10 p11)
   let p13:=fun hu=>k118 p12 hu
   let p14:=fun hu=>k143 p6 hu
   let p15:=nn (fun hu=>k21 p13 hu p14)
   let p16:=fun hu=>k187 p15 hu
   let p17:=nn (fun hu=>k407 a0 hu a4 a5)
   let p18:=fun hu=>k139 p17 hu
   let p19:=nn (fun hu=>k66 a5 p18 hu)
   let p20:=fun hu=>k254 hu p19
   k41 p9 p16 p20
  have k421:c 3 = 2 → c 17 ≠ 2 → c 10 = 2 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k93 a0 hu
   let p2:=nn (fun hu=>k20 p0 hu p1)
   let p3:=fun hu=>k80 hu p2
   let p4:=fun hu=>k419 hu p3 a2 a3
   let p5:=nn (fun hu=>k24 hu p4 a1)
   let p6:=fun hu=>k144 hu p5
   let p7:=fun hu=>k335 hu
   let p8:=fun hu=>k198 p5 hu
   let p9:=fun hu=>k184 p2 hu
   let p10:=nn (fun hu=>k73 p8 p9 hu)
   let p11:=fun hu=>k203 hu p10
   let p12:=fun hu=>k303 a3 hu
   let p13:=fun hu=>k420 hu p11 p6 p3 a2 p12
   let p14:=nn (fun hu=>k50 p7 hu p13)
   let p15:=fun hu=>k255 hu p14
   let p16:=fun hu=>k409 hu a2 p12
   let p17:=fun hu=>k233 hu a3
   let p18:=fun hu=>k195 p5 hu
   let p19:=fun hu=>k124 hu p14
   let p20:=fun hu=>k91 a0 hu
   let p21:=fun hu=>k410 hu p18 p15 p19 p6 p16 p9 p20 p17
   let p22:=nn (fun hu=>k29 hu p16 p21)
   let p23:=fun hu=>k129 hu p22
   let p24:=fun hu=>k111 hu a2
   let p25:=fun hu=>k290 p14 hu
   let p26:=fun hu=>k377 hu p23 p24 p25
   let p27:=nn (fun hu=>k66 p12 p26 hu)
   let p28:=fun hu=>k254 hu p27
   let p29:=fun hu=>k356 hu p16 p6 p17 p28
   let p30:=nn (fun hu=>k43 hu p15 p29)
   let p31:=fun hu=>k189 hu p30
   let p32:=fun hu=>k357 hu p31 p11 p19
   let p33:=nn (fun hu=>k13 p6 p32 hu)
   let p34:=fun hu=>k204 p22 hu
   let p35:=nn (fun hu=>k41 p34 hu p28)
   let p36:=fun hu=>k187 hu p35
   let p37:=nn (fun hu=>k21 p31 p36 hu)
   k143 p33 p37
  have k422:c 36 = 1 → c 17 ≠ 2 → c 49 = 2 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k154 hu a3
   let p1:=fun hu=>k417 hu a3
   let p2:=fun hu=>k310 hu a2
   let p3:=nn (fun hu=>k57 p1 hu p2)
   let p4:=fun hu=>k158 hu p3
   let p5:=nn (fun hu=>k15 p0 p4 hu)
   let p6:=fun hu=>k418 a0 hu p5 a3
   let p7:=nn (fun hu=>k24 hu p6 a1)
   let p8:=fun hu=>k144 hu p7
   let p9:=fun hu=>k255 hu a0
   let p10:=fun hu=>k303 a3 hu
   let p11:=fun hu=>k409 hu p5 p10
   let p12:=fun hu=>k233 hu a3
   let p13:=fun hu=>k292 a0 hu
   let p14:=fun hu=>k394 hu
   let p15:=nn (fun hu=>k74 hu p13 p14)
   let p16:=fun hu=>k281 hu p15
   let p17:=fun hu=>k124 hu a0
   let p18:=fun hu=>k98 hu p3
   let p19:=fun hu=>k421 hu a1 p5 a3
   let p20:=nn (fun hu=>k4 hu p18 p19)
   let p21:=fun hu=>k89 p20 hu
   let p22:=nn (fun hu=>k373 hu a0)
   let p23:=fun hu=>k306 p22 hu
   let p24:=fun hu=>k319 a2 hu
   let p25:=nn (fun hu=>k68 hu p23 p24)
   let p26:=fun hu=>k297 hu p25
   let p27:=fun hu=>k295 hu p3
   let p28:=nn (fun hu=>k52 p26 p27 hu)
   let p29:=fun hu=>k105 hu p28
   let p30:=nn (fun hu=>k5 p21 hu p29)
   let p31:=fun hu=>k107 p30 hu
   let p32:=fun hu=>k410 hu p16 p9 p17 p8 p11 p31 p29 p12
   let p33:=nn (fun hu=>k29 hu p11 p32)
   let p34:=fun hu=>k129 hu p33
   let p35:=fun hu=>k111 hu p5
   let p36:=fun hu=>k290 a0 hu
   let p37:=fun hu=>k377 hu p34 p35 p36
   let p38:=nn (fun hu=>k66 p10 p37 hu)
   let p39:=fun hu=>k254 hu p38
   let p40:=fun hu=>k356 hu p11 p8 p12 p39
   let p41:=nn (fun hu=>k43 hu p9 p40)
   let p42:=fun hu=>k189 hu p41
   let p43:=fun hu=>k198 p7 hu
   let p44:=nn (fun hu=>k73 p43 p31 hu)
   let p45:=fun hu=>k203 hu p44
   let p46:=fun hu=>k357 hu p42 p45 p17
   let p47:=nn (fun hu=>k13 p8 p46 hu)
   let p48:=fun hu=>k204 p33 hu
   let p49:=nn (fun hu=>k41 p48 hu p39)
   let p50:=fun hu=>k187 hu p49
   let p51:=nn (fun hu=>k21 p42 p50 hu)
   k143 p47 p51
  have k423:c 56 = 2 → c 9 ≠ 0 → c 36 = 2 → c 10 = 2 → c 50 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k203 hu a0
   let p1:=nn (fun hu=>k420 a2 p0 a1 hu a3 a4)
   let p2:=fun hu=>k334 hu
   let p3:=fun hu=>k185 hu a0
   let p4:=nn (fun hu=>k20 p2 hu p3)
   k80 p1 p4
  have k424:c 17 = 0 → c 36 = 2 → c 4 ≠ 0 → c 10 = 2 → c 38 ≠ 1 → c 50 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=fun hu=>k144 hu a0
   let p2:=fun hu=>k423 hu p1 a1 a3 a5
   let p3:=nn (fun hu=>k73 p0 hu p2)
   let p4:=fun hu=>k107 hu p3
   let p5:=nn (fun hu=>k5 a2 p4 hu)
   let p6:=fun hu=>k105 p5 hu
   let p7:=nn (fun hu=>k52 hu a4 p6)
   let p8:=fun hu=>k278 hu p7
   let p9:=fun hu=>k195 a0 hu
   let p10:=fun hu=>k102 p5 hu
   let p11:=nn (fun hu=>k49 p9 hu p10)
   let p12:=fun hu=>k274 hu p11
   let p13:=fun hu=>k277 hu a1
   k48 p8 p12 p13
  have k425:c 17 ≠ 2 → c 49 = 2 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k422 hu a0 a1 a2
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k417 hu a2
   let p4:=fun hu=>k310 hu a1
   let p5:=nn (fun hu=>k57 p3 hu p4)
   let p6:=fun hu=>k98 hu p5
   let p7:=fun hu=>k154 hu a2
   let p8:=fun hu=>k158 hu p5
   let p9:=nn (fun hu=>k15 p7 p8 hu)
   let p10:=fun hu=>k421 hu a0 p9 a2
   let p11:=nn (fun hu=>k4 hu p6 p10)
   let p12:=fun hu=>k89 p11 hu
   let p13:=fun hu=>k295 hu p5
   let p14:=fun hu=>k303 a2 hu
   let p15:=fun hu=>k424 hu p2 p12 p9 p13 p14
   let p16:=nn (fun hu=>k24 p15 hu a0)
   let p17:=nn (fun hu=>k407 p2 hu p9 p14)
   let p18:=fun hu=>k139 p17 hu
   let p19:=nn (fun hu=>k66 p14 p18 hu)
   let p20:=fun hu=>k254 hu p19
   let p21:=fun hu=>k125 hu p2
   let p22:=fun hu=>k409 hu p9 p14
   let p23:=fun hu=>k416 hu p9 p14
   let p24:=fun hu=>k193 p16 hu
   let p25:=nn (fun hu=>k46 p23 p24 hu)
   let p26:=fun hu=>k209 hu p25
   let p27:=nn (fun hu=>k29 hu p22 p26)
   let p28:=fun hu=>k149 hu p27
   let p29:=nn (fun hu=>k413 p16 p20 hu p21 p28 p22)
   let p30:=fun hu=>k199 p16 hu
   let p31:=fun hu=>k334 hu
   let p32:=nn (fun hu=>k419 p16 hu p9 a2)
   let p33:=fun hu=>k80 p32 hu
   let p34:=nn (fun hu=>k20 p31 p33 hu)
   let p35:=fun hu=>k185 p34 hu
   let p36:=nn (fun hu=>k73 hu p30 p35)
   k201 p29 p36
  have k426:c 49 = 2 → c 39 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k417 hu a1
   let p2:=fun hu=>k310 hu a0
   let p3:=nn (fun hu=>k57 p1 hu p2)
   let p4:=fun hu=>k295 hu p3
   let p5:=fun hu=>k98 hu p3
   let p6:=nn (fun hu=>k425 hu a0 a1)
   let p7:=fun hu=>k154 hu a1
   let p8:=fun hu=>k158 hu p3
   let p9:=nn (fun hu=>k15 p7 p8 hu)
   let p10:=fun hu=>k303 a1 hu
   let p11:=fun hu=>k416 hu p9 p10
   let p12:=fun hu=>k414 p6 p11 hu
   let p13:=nn (fun hu=>k4 hu p5 p12)
   let p14:=fun hu=>k89 p13 hu
   let p15:=nn (fun hu=>k412 p6 hu p11)
   let p16:=fun hu=>k101 hu p15
   let p17:=nn (fun hu=>k5 p14 p16 hu)
   let p18:=fun hu=>k105 p17 hu
   let p19:=nn (fun hu=>k52 hu p4 p18)
   let p20:=fun hu=>k297 p19 hu
   let p21:=fun hu=>k319 a0 hu
   let p22:=nn (fun hu=>k68 p20 hu p21)
   let p23:=fun hu=>k306 hu p22
   let p24:=fun hu=>k373 p23 hu
   let p25:=fun hu=>k278 hu p19
   let p26:=fun hu=>k274 hu p15
   let p27:=nn (fun hu=>k48 p25 p26 hu)
   let p28:=fun hu=>k277 p27 hu
   k50 p0 p24 p28
  have k427:c 17 = 2 → c 56 ≠ 2 → c 35 ≠ 2 → c 19 ≠ 2 → c 29 ≠ 1 → c 57 = 0 → c 6 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k25 hu a0
   let p1:=nn (fun hu=>k403 a5 a2 p0 hu)
   let p2:=fun hu=>k208 hu p1
   let p3:=nn (fun hu=>k29 hu p2 a3)
   let p4:=fun hu=>k149 hu p3
   let p5:=fun hu=>k146 hu a0
   let p6:=nn (fun hu=>k13 p4 hu p5)
   let p7:=fun hu=>k147 p6 hu
   let p8:=fun hu=>k204 p3 hu
   let p9:=nn (fun hu=>k41 p8 a4 hu)
   let p10:=fun hu=>k188 hu p9
   let p11:=fun hu=>k400 hu a6 p10 p4
   let p12:=nn (fun hu=>k27 hu p7 p11)
   let p13:=fun hu=>k82 hu p12
   let p14:=nn (fun hu=>k3 p13 a7 hu)
   let p15:=fun hu=>k334 hu
   let p16:=fun hu=>k26 hu a0
   let p17:=fun hu=>k381 hu p16 p4 p10 a6
   let p18:=nn (fun hu=>k73 p17 hu a1)
   let p19:=fun hu=>k184 hu p18
   let p20:=nn (fun hu=>k20 p15 p19 hu)
   k81 p14 p20
  have k428:c 35 ≠ 2 → c 4 ≠ 0 → c 19 ≠ 2 → c 29 ≠ 1 → c 57 = 0 → c 6 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k281 hu a4
   let p1:=nn (fun hu=>k49 p0 hu a0)
   let p2:=fun hu=>k196 hu p1
   let p3:=fun hu=>k101 hu p1
   let p4:=nn (fun hu=>k5 a1 p3 hu)
   let p5:=fun hu=>k108 p4 hu
   let p6:=fun hu=>k427 hu p5 a0 a2 a3 a4 a5 a6
   let p7:=nn (fun hu=>k24 hu p2 p6)
   let p8:=fun hu=>k144 hu p7
   let p9:=fun hu=>k334 hu
   let p10:=fun hu=>k198 p7 hu
   let p11:=nn (fun hu=>k73 p10 hu p5)
   let p12:=fun hu=>k184 hu p11
   let p13:=nn (fun hu=>k20 p9 p12 hu)
   let p14:=fun hu=>k81 hu p13
   let p15:=nn (fun hu=>k3 hu a6 p14)
   let p16:=fun hu=>k82 p15 hu
   let p17:=fun hu=>k202 hu p11
   let p18:=nn (fun hu=>k27 p16 p17 hu)
   let p19:=fun hu=>k148 hu p18
   let p20:=nn (fun hu=>k13 p8 hu p19)
   let p21:=fun hu=>k150 p20 hu
   let p22:=nn (fun hu=>k29 hu p21 a2)
   let p23:=nn (fun hu=>k400 p18 a5 hu p8)
   let p24:=fun hu=>k188 p23 hu
   let p25:=nn (fun hu=>k41 hu a3 p24)
   k204 p22 p25
  have k429:c 4 ≠ 0 → c 19 ≠ 2 → c 29 ≠ 1 → c 57 = 0 → c 34 ≠ 1 → c 6 ≠ 1 → c 1 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k428 hu a0 a1 a2 a3 a5 a6)
   let p1:=fun hu=>k275 hu p0
   let p2:=nn (fun hu=>k48 hu a4 p1)
   let p3:=fun hu=>k278 p2 hu
   let p4:=fun hu=>k102 hu p0
   let p5:=nn (fun hu=>k5 a0 hu p4)
   let p6:=fun hu=>k104 p5 hu
   k52 p3 p6 a7
  have k430:c 36 = 1 → c 39 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k417 hu a1
   let p1:=fun hu=>k154 hu a1
   let p2:=fun hu=>k300 a1 hu
   let p3:=fun hu=>k426 hu a1
   let p4:=nn (fun hu=>k65 p2 hu p3)
   let p5:=fun hu=>k309 hu p4
   let p6:=nn (fun hu=>k57 p0 p5 hu)
   let p7:=fun hu=>k159 hu p6
   let p8:=nn (fun hu=>k15 p1 hu p7)
   let p9:=nn (fun hu=>k397 a0 hu p8)
   let p10:=fun hu=>k113 hu p9
   let p11:=fun hu=>k110 hu p8
   let p12:=nn (fun hu=>k9 p10 p11 hu)
   let p13:=fun hu=>k117 p12 hu
   let p14:=nn (fun hu=>k366 a1 p0 hu p13 p3 a0)
   let p15:=fun hu=>k131 p14 hu
   let p16:=fun hu=>k303 a1 hu
   let p17:=nn (fun hu=>k66 p16 hu p13)
   let p18:=fun hu=>k253 hu p17
   let p19:=fun hu=>k292 a0 hu
   let p20:=fun hu=>k394 hu
   let p21:=nn (fun hu=>k74 hu p19 p20)
   let p22:=fun hu=>k276 hu a0
   let p23:=fun hu=>k124 hu a0
   let p24:=fun hu=>k84 hu a0
   let p25:=fun hu=>k296 hu p6
   let p26:=nn (fun hu=>k429 hu p15 p18 p21 p22 p23 p24 p25)
   let p27:=fun hu=>k89 hu p26
   let p28:=fun hu=>k99 hu p6
   let p29:=nn (fun hu=>k4 p27 hu p28)
   let p30:=fun hu=>k103 p26 hu
   let p31:=nn (fun hu=>k401 hu p29 p8 p30 a1)
   let p32:=fun hu=>k208 p31 hu
   let p33:=fun hu=>k334 hu
   let p34:=fun hu=>k92 p29 hu
   let p35:=nn (fun hu=>k20 p33 p34 hu)
   let p36:=fun hu=>k185 p35 hu
   let p37:=fun hu=>k6 p26 hu
   let p38:=nn (fun hu=>k405 hu p32 p36 p37 p30)
   let p39:=fun hu=>k144 hu p38
   let p40:=fun hu=>k150 hu p31
   let p41:=nn (fun hu=>k13 p39 p40 hu)
   let p42:=fun hu=>k81 hu p35
   let p43:=nn (fun hu=>k3 hu p24 p42)
   let p44:=fun hu=>k82 p43 hu
   let p45:=fun hu=>k106 p26 hu
   let p46:=nn (fun hu=>k73 p45 hu p36)
   let p47:=fun hu=>k202 hu p46
   let p48:=nn (fun hu=>k27 p44 p47 hu)
   k148 p41 p48
  have k431:c 4 = 0 → c 18 ≠ 0 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k89 hu a0
   let p1:=fun hu=>k417 hu a2
   let p2:=fun hu=>k300 a2 hu
   let p3:=fun hu=>k426 hu a2
   let p4:=nn (fun hu=>k65 p2 hu p3)
   let p5:=fun hu=>k309 hu p4
   let p6:=nn (fun hu=>k57 p1 p5 hu)
   let p7:=fun hu=>k99 hu p6
   let p8:=nn (fun hu=>k4 p0 hu p7)
   let p9:=fun hu=>k154 hu a2
   let p10:=fun hu=>k159 hu p6
   let p11:=nn (fun hu=>k15 p9 hu p10)
   let p12:=fun hu=>k103 a0 hu
   let p13:=nn (fun hu=>k401 hu p8 p11 p12 a2)
   let p14:=fun hu=>k208 p13 hu
   let p15:=fun hu=>k334 hu
   let p16:=fun hu=>k92 p8 hu
   let p17:=nn (fun hu=>k20 p15 p16 hu)
   let p18:=fun hu=>k185 p17 hu
   let p19:=fun hu=>k6 a0 hu
   let p20:=nn (fun hu=>k405 hu p14 p18 p19 p12)
   let p21:=fun hu=>k144 hu p20
   let p22:=fun hu=>k150 hu p13
   let p23:=nn (fun hu=>k13 p21 p22 hu)
   let p24:=fun hu=>k106 a0 hu
   let p25:=nn (fun hu=>k73 p24 hu p18)
   let p26:=fun hu=>k202 hu p25
   let p27:=nn (fun hu=>k27 a1 p26 hu)
   k148 p23 p27
  have k432:c 41 = 1 → c 36 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k171 hu a0
   let p1:=fun hu=>k166 hu a1
   let p2:=nn (fun hu=>k17 hu p0 p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k287 a1 hu
   let p5:=nn (fun hu=>k55 p3 hu p4)
   let p6:=fun hu=>k242 hu p5
   let p7:=fun hu=>k162 p2 hu
   let p8:=fun hu=>k263 hu a0
   let p9:=nn (fun hu=>k45 p7 p8 hu)
   let p10:=fun hu=>k240 hu p9
   let p11:=nn (fun hu=>k38 hu p6 p10)
   let p12:=fun hu=>k244 p11 hu
   let p13:=fun hu=>k219 hu a0
   let p14:=fun hu=>k217 hu a1
   let p15:=nn (fun hu=>k33 hu p13 p14)
   let p16:=fun hu=>k221 p15 hu
   let p17:=fun hu=>k266 p9 hu
   let p18:=nn (fun hu=>k67 p16 hu p17)
   let p19:=fun hu=>k315 hu p18
   let p20:=fun hu=>k213 p15 hu
   let p21:=fun hu=>k258 hu p5
   let p22:=nn (fun hu=>k44 p20 p21 hu)
   let p23:=fun hu=>k261 p22 hu
   k64 p12 p19 p23
  have k433:c 41 = 0 → c 36 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k218 hu a0
   let p1:=fun hu=>k217 hu a1
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k222 p2 hu
   let p4:=fun hu=>k262 hu a0
   let p5:=fun hu=>k170 hu a0
   let p6:=fun hu=>k166 hu a1
   let p7:=nn (fun hu=>k17 p5 hu p6)
   let p8:=fun hu=>k163 p7 hu
   let p9:=nn (fun hu=>k45 p4 p8 hu)
   let p10:=fun hu=>k266 p9 hu
   let p11:=nn (fun hu=>k67 hu p3 p10)
   let p12:=fun hu=>k314 hu p11
   let p13:=fun hu=>k168 p7 hu
   let p14:=fun hu=>k287 a1 hu
   let p15:=nn (fun hu=>k55 hu p13 p14)
   let p16:=fun hu=>k241 hu p15
   let p17:=fun hu=>k240 hu p9
   let p18:=nn (fun hu=>k38 p16 hu p17)
   let p19:=fun hu=>k245 p18 hu
   let p20:=fun hu=>k257 hu p15
   let p21:=fun hu=>k214 p2 hu
   let p22:=nn (fun hu=>k44 p20 p21 hu)
   let p23:=fun hu=>k261 p22 hu
   k64 p12 p19 p23
  have k434:c 29 = 2 → c 16 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k188 hu a0
   let p1:=nn (fun hu=>k21 hu a1 p0)
   let p2:=fun hu=>k189 p1 hu
   let p3:=fun hu=>k233 hu a2
   let p4:=fun hu=>k229 hu a0
   let p5:=nn (fun hu=>k35 p3 hu p4)
   let p6:=fun hu=>k231 p5 hu
   let p7:=fun hu=>k335 hu
   let p8:=fun hu=>k430 hu a2
   let p9:=nn (fun hu=>k50 p7 p8 hu)
   let p10:=fun hu=>k256 hu p9
   k43 p2 p6 p10
  have k435:c 19 ≠ 2 → c 29 ≠ 1 → c 1 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k430 hu a3
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k85 hu p2
   let p4:=nn (fun hu=>k3 hu a2 p3)
   let p5:=fun hu=>k82 p4 hu
   let p6:=fun hu=>k431 hu p5 a3
   let p7:=fun hu=>k300 a3 hu
   let p8:=fun hu=>k426 hu a3
   let p9:=nn (fun hu=>k65 p7 hu p8)
   let p10:=fun hu=>k318 p9 hu
   let p11:=fun hu=>k433 hu p2
   let p12:=fun hu=>k432 hu p2
   let p13:=nn (fun hu=>k56 p11 p12 hu)
   let p14:=fun hu=>k307 p13 hu
   let p15:=nn (fun hu=>k68 hu p10 p14)
   let p16:=fun hu=>k297 hu p15
   let p17:=fun hu=>k417 hu a3
   let p18:=fun hu=>k309 hu p9
   let p19:=nn (fun hu=>k57 p17 p18 hu)
   let p20:=fun hu=>k296 hu p19
   let p21:=nn (fun hu=>k52 p16 hu p20)
   let p22:=fun hu=>k104 hu p21
   let p23:=nn (fun hu=>k5 p6 p22 hu)
   let p24:=fun hu=>k102 p23 hu
   let p25:=fun hu=>k277 hu p2
   let p26:=fun hu=>k395 hu p25 p22 p16
   let p27:=nn (fun hu=>k49 p26 hu p24)
   let p28:=fun hu=>k282 p27 hu
   let p29:=fun hu=>k394 hu
   let p30:=nn (fun hu=>k74 hu p28 p29)
   let p31:=nn (fun hu=>k428 p24 p6 a0 a1 p30 hu a2)
   let p32:=fun hu=>k119 p31 hu
   let p33:=fun hu=>k434 hu p32 a3
   let p34:=nn (fun hu=>k41 hu a1 p33)
   let p35:=fun hu=>k204 hu p34
   let p36:=nn (fun hu=>k29 p35 hu a0)
   let p37:=fun hu=>k150 hu p36
   let p38:=fun hu=>k122 p31 hu
   let p39:=nn (fun hu=>k27 p5 p38 hu)
   let p40:=fun hu=>k148 hu p39
   let p41:=nn (fun hu=>k13 hu p37 p40)
   let p42:=fun hu=>k208 p36 hu
   let p43:=nn (fun hu=>k403 p30 p24 hu p42)
   k144 p41 p43
  have k436:c 50 = 1 → c 1 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k430 hu a2
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k85 hu p2
   let p4:=nn (fun hu=>k3 hu a1 p3)
   let p5:=fun hu=>k82 p4 hu
   let p6:=fun hu=>k431 hu p5 a2
   let p7:=fun hu=>k300 a2 hu
   let p8:=fun hu=>k426 hu a2
   let p9:=nn (fun hu=>k65 p7 hu p8)
   let p10:=fun hu=>k318 p9 hu
   let p11:=fun hu=>k433 hu p2
   let p12:=fun hu=>k432 hu p2
   let p13:=nn (fun hu=>k56 p11 p12 hu)
   let p14:=fun hu=>k307 p13 hu
   let p15:=nn (fun hu=>k68 hu p10 p14)
   let p16:=fun hu=>k297 hu p15
   let p17:=fun hu=>k417 hu a2
   let p18:=fun hu=>k309 hu p9
   let p19:=nn (fun hu=>k57 p17 p18 hu)
   let p20:=fun hu=>k296 hu p19
   let p21:=nn (fun hu=>k52 p16 hu p20)
   let p22:=fun hu=>k104 hu p21
   let p23:=nn (fun hu=>k5 p6 p22 hu)
   let p24:=fun hu=>k139 hu a0
   let p25:=fun hu=>k253 hu a0
   let p26:=nn (fun hu=>k435 hu p25 a1 a2)
   let p27:=fun hu=>k131 hu p26
   let p28:=nn (fun hu=>k12 hu p24 p27)
   let p29:=fun hu=>k132 p28 hu
   let p30:=fun hu=>k285 p2 hu
   let p31:=nn (fun hu=>k51 p29 hu p30)
   let p32:=fun hu=>k268 hu p31
   let p33:=fun hu=>k209 p26 hu
   let p34:=nn (fun hu=>k46 hu p32 p33)
   let p35:=fun hu=>k192 hu p34
   let p36:=nn (fun hu=>k404 hu p35 p32 p22 p16)
   k102 p23 p36
  have k437:c 1 ≠ 1 → c 39 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k303 a1 hu
   let p1:=fun hu=>k436 hu a0 a1
   let p2:=nn (fun hu=>k66 p0 p1 hu)
   let p3:=fun hu=>k335 hu
   let p4:=fun hu=>k430 hu a1
   let p5:=nn (fun hu=>k50 p3 p4 hu)
   let p6:=fun hu=>k85 hu p5
   let p7:=nn (fun hu=>k3 hu a0 p6)
   let p8:=fun hu=>k82 p7 hu
   let p9:=fun hu=>k431 hu p8 a1
   let p10:=fun hu=>k300 a1 hu
   let p11:=fun hu=>k426 hu a1
   let p12:=nn (fun hu=>k65 p10 hu p11)
   let p13:=fun hu=>k318 p12 hu
   let p14:=fun hu=>k433 hu p5
   let p15:=fun hu=>k432 hu p5
   let p16:=nn (fun hu=>k56 p14 p15 hu)
   let p17:=fun hu=>k307 p16 hu
   let p18:=nn (fun hu=>k68 hu p13 p17)
   let p19:=fun hu=>k297 hu p18
   let p20:=fun hu=>k417 hu a1
   let p21:=fun hu=>k309 hu p12
   let p22:=nn (fun hu=>k57 p20 p21 hu)
   let p23:=fun hu=>k296 hu p22
   let p24:=nn (fun hu=>k52 p19 hu p23)
   let p25:=fun hu=>k104 hu p24
   let p26:=nn (fun hu=>k5 p9 p25 hu)
   let p27:=fun hu=>k108 p26 hu
   let p28:=fun hu=>k289 p5 hu
   let p29:=fun hu=>k154 hu a1
   let p30:=fun hu=>k159 hu p22
   let p31:=nn (fun hu=>k15 p29 hu p30)
   let p32:=fun hu=>k110 hu p31
   let p33:=nn (fun hu=>k396 p2 hu p27 p25 p28 p32 p19)
   let p34:=fun hu=>k117 hu p2
   let p35:=nn (fun hu=>k9 hu p32 p34)
   let p36:=fun hu=>k113 p35 hu
   let p37:=fun hu=>k291 p5 hu
   let p38:=nn (fun hu=>k62 p36 hu p37)
   let p39:=fun hu=>k136 hu p38
   let p40:=fun hu=>k398 hu p39 p27 p25 p31 p19
   let p41:=nn (fun hu=>k435 p40 hu a0 a1)
   k205 p33 p41
  have k438:c 50 = 2 → c 29 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k437 hu a2)
   let p1:=fun hu=>k83 p0 hu
   let p2:=fun hu=>k334 hu
   let p3:=fun hu=>k80 p0 hu
   let p4:=nn (fun hu=>k20 p2 p3 hu)
   let p5:=fun hu=>k185 p4 hu
   let p6:=fun hu=>k300 a2 hu
   let p7:=fun hu=>k426 hu a2
   let p8:=nn (fun hu=>k65 p6 hu p7)
   let p9:=fun hu=>k318 p8 hu
   let p10:=fun hu=>k335 hu
   let p11:=fun hu=>k430 hu a2
   let p12:=nn (fun hu=>k50 p10 p11 hu)
   let p13:=fun hu=>k433 hu p12
   let p14:=fun hu=>k432 hu p12
   let p15:=nn (fun hu=>k56 p13 p14 hu)
   let p16:=fun hu=>k307 p15 hu
   let p17:=nn (fun hu=>k68 hu p9 p16)
   let p18:=fun hu=>k297 hu p17
   let p19:=fun hu=>k417 hu a2
   let p20:=fun hu=>k309 hu p8
   let p21:=nn (fun hu=>k57 p19 p20 hu)
   let p22:=fun hu=>k296 hu p21
   let p23:=nn (fun hu=>k52 p18 hu p22)
   let p24:=fun hu=>k104 hu p23
   let p25:=fun hu=>k289 p12 hu
   let p26:=fun hu=>k154 hu a2
   let p27:=fun hu=>k159 hu p21
   let p28:=nn (fun hu=>k15 p26 hu p27)
   let p29:=fun hu=>k110 hu p28
   let p30:=nn (fun hu=>k396 a0 hu p5 p24 p25 p29 p18)
   let p31:=fun hu=>k208 p30 hu
   let p32:=nn (fun hu=>k405 hu p31 p5 p24 p18)
   let p33:=fun hu=>k144 hu p32
   let p34:=fun hu=>k150 hu p30
   let p35:=nn (fun hu=>k13 p33 p34 hu)
   let p36:=fun hu=>k148 p35 hu
   let p37:=nn (fun hu=>k27 hu p1 p36)
   let p38:=fun hu=>k121 hu p37
   let p39:=fun hu=>k254 hu a0
   let p40:=nn (fun hu=>k41 hu a1 p39)
   let p41:=fun hu=>k186 hu p40
   let p42:=fun hu=>k143 p35 hu
   let p43:=nn (fun hu=>k21 p41 hu p42)
   let p44:=fun hu=>k119 hu p43
   let p45:=fun hu=>k125 hu p12
   k10 p38 p44 p45
  have k439:c 9 = 2 → c 29 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k437 hu a2)
   let p1:=fun hu=>k83 p0 hu
   let p2:=fun hu=>k148 a0 hu
   let p3:=nn (fun hu=>k27 hu p1 p2)
   let p4:=fun hu=>k121 hu p3
   let p5:=fun hu=>k335 hu
   let p6:=fun hu=>k430 hu a2
   let p7:=nn (fun hu=>k50 p5 p6 hu)
   let p8:=fun hu=>k125 hu p7
   let p9:=nn (fun hu=>k10 p4 hu p8)
   let p10:=fun hu=>k119 p9 hu
   let p11:=fun hu=>k143 a0 hu
   let p12:=nn (fun hu=>k21 hu p10 p11)
   let p13:=fun hu=>k434 hu p10 a2
   let p14:=nn (fun hu=>k41 hu a1 p13)
   k186 p12 p14
  have k440:c 19 = 1 → c 9 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k150 hu a0
   let p1:=nn (fun hu=>k13 hu p0 a1)
   let p2:=fun hu=>k144 p1 hu
   let p3:=fun hu=>k208 a0 hu
   let p4:=fun hu=>k334 hu
   let p5:=nn (fun hu=>k437 hu a2)
   let p6:=fun hu=>k80 p5 hu
   let p7:=nn (fun hu=>k20 p4 p6 hu)
   let p8:=fun hu=>k185 p7 hu
   let p9:=fun hu=>k300 a2 hu
   let p10:=fun hu=>k426 hu a2
   let p11:=nn (fun hu=>k65 p9 hu p10)
   let p12:=fun hu=>k318 p11 hu
   let p13:=fun hu=>k335 hu
   let p14:=fun hu=>k430 hu a2
   let p15:=nn (fun hu=>k50 p13 p14 hu)
   let p16:=fun hu=>k433 hu p15
   let p17:=fun hu=>k432 hu p15
   let p18:=nn (fun hu=>k56 p16 p17 hu)
   let p19:=fun hu=>k307 p18 hu
   let p20:=nn (fun hu=>k68 hu p12 p19)
   let p21:=fun hu=>k297 hu p20
   let p22:=nn (fun hu=>k405 p2 p3 p8 hu p21)
   let p23:=fun hu=>k417 hu a2
   let p24:=fun hu=>k154 hu a2
   let p25:=fun hu=>k303 a2 hu
   let p26:=fun hu=>k409 a0 hu p25
   let p27:=nn (fun hu=>k15 p24 hu p26)
   let p28:=fun hu=>k158 p27 hu
   let p29:=nn (fun hu=>k57 p23 p28 hu)
   let p30:=fun hu=>k296 hu p29
   let p31:=nn (fun hu=>k52 p21 hu p30)
   k104 p22 p31
  have k441:c 29 ≠ 1 → c 39 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k439 hu a0 a1
   let p1:=fun hu=>k440 hu p0 a1
   let p2:=fun hu=>k303 a1 hu
   let p3:=fun hu=>k438 hu a0 a1
   let p4:=nn (fun hu=>k66 p2 hu p3)
   let p5:=fun hu=>k139 hu p4
   let p6:=fun hu=>k334 hu
   let p7:=nn (fun hu=>k437 hu a1)
   let p8:=fun hu=>k80 p7 hu
   let p9:=nn (fun hu=>k20 p6 p8 hu)
   let p10:=fun hu=>k185 p9 hu
   let p11:=fun hu=>k300 a1 hu
   let p12:=fun hu=>k426 hu a1
   let p13:=nn (fun hu=>k65 p11 hu p12)
   let p14:=fun hu=>k318 p13 hu
   let p15:=fun hu=>k335 hu
   let p16:=fun hu=>k430 hu a1
   let p17:=nn (fun hu=>k50 p15 p16 hu)
   let p18:=fun hu=>k433 hu p17
   let p19:=fun hu=>k432 hu p17
   let p20:=nn (fun hu=>k56 p18 p19 hu)
   let p21:=fun hu=>k307 p20 hu
   let p22:=nn (fun hu=>k68 hu p14 p21)
   let p23:=fun hu=>k297 hu p22
   let p24:=fun hu=>k417 hu a1
   let p25:=fun hu=>k309 hu p13
   let p26:=nn (fun hu=>k57 p24 p25 hu)
   let p27:=fun hu=>k296 hu p26
   let p28:=nn (fun hu=>k52 p23 hu p27)
   let p29:=fun hu=>k104 hu p28
   let p30:=fun hu=>k154 hu a1
   let p31:=fun hu=>k407 p17 p5 hu p2
   let p32:=nn (fun hu=>k15 p30 hu p31)
   let p33:=fun hu=>k398 hu p5 p10 p29 p32 p23
   let p34:=nn (fun hu=>k29 hu p1 p33)
   let p35:=fun hu=>k204 p34 hu
   let p36:=nn (fun hu=>k41 p35 a0 hu)
   let p37:=fun hu=>k149 hu p34
   let p38:=nn (fun hu=>k13 p37 hu p0)
   let p39:=fun hu=>k142 p38 hu
   k434 p36 p39 a1
  have k442:c 39 = 0 → False :=fun a0=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=nn (fun hu=>k441 hu a0)
   let p2:=fun hu=>k253 p1 hu
   let p3:=nn (fun hu=>k66 p0 p2 hu)
   let p4:=fun hu=>k205 hu p1
   let p5:=fun hu=>k334 hu
   let p6:=nn (fun hu=>k437 hu a0)
   let p7:=fun hu=>k80 p6 hu
   let p8:=nn (fun hu=>k20 p5 p7 hu)
   let p9:=fun hu=>k185 p8 hu
   let p10:=fun hu=>k335 hu
   let p11:=fun hu=>k430 hu a0
   let p12:=nn (fun hu=>k50 p10 p11 hu)
   let p13:=fun hu=>k289 p12 hu
   let p14:=fun hu=>k154 hu a0
   let p15:=fun hu=>k417 hu a0
   let p16:=fun hu=>k300 a0 hu
   let p17:=fun hu=>k426 hu a0
   let p18:=nn (fun hu=>k65 p16 hu p17)
   let p19:=fun hu=>k309 hu p18
   let p20:=nn (fun hu=>k57 p15 p19 hu)
   let p21:=fun hu=>k159 hu p20
   let p22:=nn (fun hu=>k15 p14 hu p21)
   let p23:=fun hu=>k110 hu p22
   let p24:=fun hu=>k318 p18 hu
   let p25:=fun hu=>k433 hu p12
   let p26:=fun hu=>k432 hu p12
   let p27:=nn (fun hu=>k56 p25 p26 hu)
   let p28:=fun hu=>k307 p27 hu
   let p29:=nn (fun hu=>k68 hu p24 p28)
   let p30:=fun hu=>k297 hu p29
   let p31:=nn (fun hu=>k396 p3 p4 p9 hu p13 p23 p30)
   let p32:=fun hu=>k296 hu p20
   let p33:=nn (fun hu=>k52 p30 hu p32)
   k104 p31 p33
  have k443:c 42 = 0 → c 3 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k97 hu a0
   let p2:=nn (fun hu=>k4 p1 hu a1)
   let p3:=fun hu=>k95 p2 hu
   let p4:=fun hu=>k157 hu a0
   let p5:=nn (fun hu=>k15 p4 a2 hu)
   let p6:=fun hu=>k153 p5 hu
   k39 p0 p3 p6
  have k444:c 42 = 2 → c 52 ≠ 2 → c 38 ≠ 0 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k310 a0 hu
   let p1:=nn (fun hu=>k65 hu a3 p0)
   let p2:=fun hu=>k317 p1 hu
   let p3:=fun hu=>k296 hu a0
   let p4:=nn (fun hu=>k52 a2 hu p3)
   let p5:=fun hu=>k298 p4 hu
   k68 p2 p5 a1
  have k445:c 42 = 1 → c 3 ≠ 2 → c 38 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k98 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a1)
   let p2:=fun hu=>k89 p1 hu
   let p3:=fun hu=>k295 hu a0
   let p4:=nn (fun hu=>k52 a2 p3 hu)
   let p5:=fun hu=>k105 hu p4
   k5 p2 a3 p5
  have k446:c 36 = 2 → c 41 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k433 hu a0
   let p1:=fun hu=>k432 hu a0
   k56 p0 p1 a1
  have k447:c 15 = 2 → c 38 ≠ 0 → c 4 ≠ 1 → c 18 ≠ 1 → c 9 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k93 hu a0
   let p2:=fun hu=>k155 hu a5
   let p3:=fun hu=>k443 hu p1 p2
   let p4:=fun hu=>k445 hu p1 a1 a2
   let p5:=nn (fun hu=>k57 p3 p4 hu)
   let p6:=fun hu=>k301 a5 hu
   let p7:=nn (fun hu=>k444 p5 hu a1 p6)
   let p8:=fun hu=>k307 hu p7
   let p9:=fun hu=>k446 hu p8
   let p10:=nn (fun hu=>k50 p0 hu p9)
   let p11:=fun hu=>k84 hu p10
   let p12:=fun hu=>k81 hu a0
   let p13:=nn (fun hu=>k3 hu p11 p12)
   let p14:=fun hu=>k82 p13 hu
   let p15:=nn (fun hu=>k27 p14 a3 hu)
   let p16:=fun hu=>k124 hu p10
   let p17:=nn (fun hu=>k400 p15 p16 hu a4)
   let p18:=fun hu=>k234 hu a5
   let p19:=fun hu=>k310 p5 hu
   let p20:=nn (fun hu=>k65 hu p6 p19)
   let p21:=fun hu=>k178 hu p20
   let p22:=fun hu=>k176 hu p10
   let p23:=nn (fun hu=>k18 p21 p22 hu)
   let p24:=fun hu=>k175 p23 hu
   let p25:=nn (fun hu=>k35 hu p18 p24)
   let p26:=fun hu=>k230 p25 hu
   let p27:=fun hu=>k255 hu p10
   let p28:=nn (fun hu=>k43 p26 p27 hu)
   k191 p17 p28
  have k448:c 56 = 0 → c 38 ≠ 0 → c 4 ≠ 1 → c 17 ≠ 1 → c 9 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k234 hu a5
   let p1:=fun hu=>k301 a5 hu
   let p2:=fun hu=>k106 hu a0
   let p3:=nn (fun hu=>k5 p2 a2 hu)
   let p4:=fun hu=>k91 hu p3
   let p5:=fun hu=>k155 hu a5
   let p6:=fun hu=>k443 hu p4 p5
   let p7:=fun hu=>k445 hu p4 a1 a2
   let p8:=nn (fun hu=>k57 p6 p7 hu)
   let p9:=fun hu=>k310 p8 hu
   let p10:=nn (fun hu=>k65 hu p1 p9)
   let p11:=fun hu=>k178 hu p10
   let p12:=fun hu=>k335 hu
   let p13:=nn (fun hu=>k444 p8 hu a1 p1)
   let p14:=fun hu=>k307 hu p13
   let p15:=fun hu=>k446 hu p14
   let p16:=nn (fun hu=>k50 p12 hu p15)
   let p17:=fun hu=>k176 hu p16
   let p18:=nn (fun hu=>k18 p11 p17 hu)
   let p19:=fun hu=>k175 p18 hu
   let p20:=nn (fun hu=>k35 hu p0 p19)
   let p21:=fun hu=>k255 hu p16
   let p22:=fun hu=>k124 hu p16
   let p23:=nn (fun hu=>k381 a0 a3 a4 hu p22)
   let p24:=fun hu=>k191 p23 hu
   let p25:=nn (fun hu=>k43 hu p21 p24)
   k230 p20 p25
  have k449:c 38 ≠ 0 → c 4 ≠ 1 → c 9 = 1 → c 9 ≠ 0 → c 29 = 1 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k301 a5 hu
   let p1:=fun hu=>k145 a2 hu
   let p2:=fun hu=>k448 hu a0 a1 p1 a3 a5
   let p3:=fun hu=>k334 hu
   let p4:=fun hu=>k147 a2 hu
   let p5:=fun hu=>k447 hu a0 a1 p4 a3 a5
   let p6:=nn (fun hu=>k20 p3 hu p5)
   let p7:=fun hu=>k184 p6 hu
   let p8:=nn (fun hu=>k73 p2 p7 hu)
   let p9:=fun hu=>k203 hu p8
   let p10:=fun hu=>k335 hu
   let p11:=nn (fun hu=>k27 hu p4 p9)
   let p12:=fun hu=>k82 hu p11
   let p13:=fun hu=>k80 hu p6
   let p14:=nn (fun hu=>k3 p12 p13 hu)
   let p15:=fun hu=>k85 p14 hu
   let p16:=nn (fun hu=>k50 p10 hu p15)
   let p17:=fun hu=>k124 hu p16
   let p18:=nn (fun hu=>k357 a2 hu p9 p17)
   let p19:=fun hu=>k189 p18 hu
   let p20:=fun hu=>k255 hu p16
   let p21:=nn (fun hu=>k43 p19 p20 hu)
   let p22:=fun hu=>k150 a2 hu
   let p23:=fun hu=>k42 a4 hu
   let p24:=nn (fun hu=>k356 p21 p22 a3 hu p23)
   let p25:=fun hu=>k173 hu p24
   let p26:=fun hu=>k176 hu p16
   let p27:=nn (fun hu=>k18 p25 p26 hu)
   let p28:=fun hu=>k180 p27 hu
   let p29:=nn (fun hu=>k65 hu p0 p28)
   let p30:=fun hu=>k308 hu p29
   let p31:=fun hu=>k108 hu p8
   let p32:=nn (fun hu=>k5 hu a1 p31)
   let p33:=fun hu=>k89 hu p32
   let p34:=fun hu=>k92 hu p6
   let p35:=nn (fun hu=>k4 p33 p34 hu)
   let p36:=fun hu=>k99 p35 hu
   let p37:=nn (fun hu=>k57 p30 hu p36)
   let p38:=fun hu=>k295 hu p37
   let p39:=fun hu=>k317 p29 hu
   let p40:=nn (fun hu=>k373 hu p16)
   let p41:=fun hu=>k306 p40 hu
   let p42:=nn (fun hu=>k68 p39 p41 hu)
   let p43:=fun hu=>k299 hu p42
   k52 a0 p38 p43
  have k450:c 52 = 2 → c 56 ≠ 2 → c 9 = 1 → c 9 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k147 a2 hu
   let p1:=fun hu=>k335 hu
   let p2:=fun hu=>k307 hu a0
   let p3:=fun hu=>k446 hu p2
   let p4:=nn (fun hu=>k50 p1 hu p3)
   let p5:=fun hu=>k124 hu p4
   let p6:=fun hu=>k234 hu a4
   let p7:=fun hu=>k301 a4 hu
   let p8:=fun hu=>k319 hu a0
   let p9:=nn (fun hu=>k65 hu p7 p8)
   let p10:=fun hu=>k178 hu p9
   let p11:=fun hu=>k176 hu p4
   let p12:=nn (fun hu=>k18 p10 p11 hu)
   let p13:=fun hu=>k175 p12 hu
   let p14:=nn (fun hu=>k35 hu p6 p13)
   let p15:=fun hu=>k230 p14 hu
   let p16:=fun hu=>k255 hu p4
   let p17:=nn (fun hu=>k43 p15 p16 hu)
   let p18:=fun hu=>k191 hu p17
   let p19:=fun hu=>k400 hu p5 p18 a3
   let p20:=nn (fun hu=>k27 hu p0 p19)
   let p21:=fun hu=>k82 hu p20
   let p22:=fun hu=>k84 hu p4
   let p23:=nn (fun hu=>k3 p21 p22 hu)
   let p24:=fun hu=>k334 hu
   let p25:=fun hu=>k145 a2 hu
   let p26:=fun hu=>k381 hu p25 a3 p18 p5
   let p27:=nn (fun hu=>k73 p26 hu a1)
   let p28:=fun hu=>k184 hu p27
   let p29:=nn (fun hu=>k20 p24 p28 hu)
   k81 p23 p29
  have k451:c 4 ≠ 1 → c 33 ≠ 0 → c 9 = 1 → c 9 ≠ 0 → c 29 = 1 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k145 a2 hu
   let p1:=nn (fun hu=>k449 hu a0 a2 a3 a4 a5)
   let p2:=fun hu=>k278 hu p1
   let p3:=fun hu=>k335 hu
   let p4:=fun hu=>k297 p1 hu
   let p5:=fun hu=>k103 hu p1
   let p6:=nn (fun hu=>k5 p5 a0 hu)
   let p7:=fun hu=>k108 p6 hu
   let p8:=fun hu=>k450 hu p7 a2 a3 a5
   let p9:=nn (fun hu=>k68 p4 hu p8)
   let p10:=fun hu=>k306 hu p9
   let p11:=fun hu=>k373 p10 hu
   let p12:=nn (fun hu=>k50 p3 p11 hu)
   let p13:=fun hu=>k277 hu p12
   let p14:=nn (fun hu=>k48 p2 hu p13)
   let p15:=fun hu=>k274 p14 hu
   let p16:=fun hu=>k412 hu p15 a1
   let p17:=nn (fun hu=>k24 hu p0 p16)
   let p18:=fun hu=>k102 p6 hu
   let p19:=nn (fun hu=>k49 hu p15 p18)
   k195 p17 p19
  have k452:c 33 ≠ 0 → c 9 = 1 → c 9 ≠ 0 → c 29 = 1 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k145 a1 hu
   let p1:=nn (fun hu=>k451 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k101 p1 hu
   let p3:=fun hu=>k412 hu p2 a0
   let p4:=nn (fun hu=>k24 hu p0 p3)
   let p5:=fun hu=>k198 p4 hu
   let p6:=fun hu=>k107 p1 hu
   let p7:=nn (fun hu=>k73 p5 p6 hu)
   let p8:=fun hu=>k203 hu p7
   let p9:=fun hu=>k335 hu
   let p10:=fun hu=>k147 a1 hu
   let p11:=nn (fun hu=>k27 hu p10 p8)
   let p12:=fun hu=>k82 hu p11
   let p13:=fun hu=>k334 hu
   let p14:=fun hu=>k185 hu p7
   let p15:=nn (fun hu=>k20 p13 hu p14)
   let p16:=fun hu=>k80 hu p15
   let p17:=nn (fun hu=>k3 p12 p16 hu)
   let p18:=fun hu=>k85 p17 hu
   let p19:=nn (fun hu=>k50 p9 hu p18)
   let p20:=fun hu=>k124 hu p19
   let p21:=nn (fun hu=>k357 a1 hu p8 p20)
   let p22:=fun hu=>k189 p21 hu
   let p23:=fun hu=>k255 hu p19
   let p24:=nn (fun hu=>k43 p22 p23 hu)
   let p25:=fun hu=>k150 a1 hu
   let p26:=fun hu=>k42 a3 hu
   let p27:=nn (fun hu=>k356 p24 p25 a2 hu p26)
   let p28:=fun hu=>k173 hu p27
   let p29:=fun hu=>k176 hu p19
   let p30:=nn (fun hu=>k18 p28 p29 hu)
   let p31:=nn (fun hu=>k373 hu p19)
   let p32:=fun hu=>k306 p31 hu
   let p33:=fun hu=>k276 hu p19
   let p34:=fun hu=>k195 p4 hu
   let p35:=nn (fun hu=>k49 p34 p2 hu)
   let p36:=fun hu=>k275 hu p35
   let p37:=nn (fun hu=>k48 hu p33 p36)
   let p38:=fun hu=>k278 p37 hu
   let p39:=fun hu=>k104 p1 hu
   let p40:=nn (fun hu=>k52 p38 p39 hu)
   let p41:=fun hu=>k299 p40 hu
   let p42:=nn (fun hu=>k68 hu p32 p41)
   let p43:=fun hu=>k317 hu p42
   let p44:=fun hu=>k301 a4 hu
   let p45:=nn (fun hu=>k65 p43 p44 hu)
   k180 p30 p45
  have k453:c 33 = 0 → c 19 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k155 hu a2
   let p1:=fun hu=>k335 hu
   let p2:=fun hu=>k270 a0 hu
   let p3:=fun hu=>k393 a2 hu
   let p4:=nn (fun hu=>k74 p2 hu p3)
   let p5:=fun hu=>k292 hu p4
   let p6:=nn (fun hu=>k50 p1 p5 hu)
   let p7:=fun hu=>k267 a0 hu
   let p8:=fun hu=>k285 p6 hu
   let p9:=nn (fun hu=>k51 p7 hu p8)
   let p10:=fun hu=>k133 hu p9
   let p11:=fun hu=>k207 hu a0
   let p12:=nn (fun hu=>k29 p11 a1 hu)
   let p13:=fun hu=>k131 hu p12
   let p14:=nn (fun hu=>k12 hu p10 p13)
   let p15:=fun hu=>k138 p14 hu
   let p16:=fun hu=>k407 p6 p10 hu p15
   let p17:=nn (fun hu=>k15 hu p0 p16)
   let p18:=fun hu=>k109 hu p17
   let p19:=fun hu=>k135 p14 hu
   let p20:=fun hu=>k291 p6 hu
   let p21:=nn (fun hu=>k62 p19 hu p20)
   let p22:=fun hu=>k114 hu p21
   let p23:=fun hu=>k304 a2 hu
   let p24:=nn (fun hu=>k66 p15 p23 hu)
   let p25:=fun hu=>k117 hu p24
   k9 p18 p22 p25
  have k454:c 36 = 2 → c 6 ≠ 0 → c 18 ≠ 2 → c 17 ≠ 2 → c 9 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k125 hu a0
   let p1:=nn (fun hu=>k10 a1 hu p0)
   let p2:=fun hu=>k122 p1 hu
   let p3:=nn (fun hu=>k27 hu p2 a2)
   let p4:=fun hu=>k201 p3 hu
   let p5:=fun hu=>k334 hu
   let p6:=fun hu=>k82 hu p3
   let p7:=fun hu=>k85 hu a0
   let p8:=nn (fun hu=>k3 p6 hu p7)
   let p9:=fun hu=>k80 p8 hu
   let p10:=nn (fun hu=>k20 p5 p9 hu)
   let p11:=fun hu=>k185 p10 hu
   let p12:=nn (fun hu=>k73 p4 hu p11)
   let p13:=fun hu=>k199 hu p12
   let p14:=nn (fun hu=>k24 hu p13 a3)
   let p15:=fun hu=>k195 p14 hu
   let p16:=fun hu=>k107 hu p12
   let p17:=nn (fun hu=>k447 p10 hu p16 p2 a4 a5)
   let p18:=fun hu=>k278 hu p17
   let p19:=fun hu=>k277 hu a0
   let p20:=nn (fun hu=>k48 p18 hu p19)
   let p21:=fun hu=>k274 p20 hu
   let p22:=fun hu=>k103 hu p17
   let p23:=nn (fun hu=>k5 p22 p16 hu)
   let p24:=fun hu=>k102 p23 hu
   k49 p15 p21 p24
  have k455:c 56 = 1 → c 1 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k202 hu a0
   let p1:=nn (fun hu=>k27 hu p0 a2)
   let p2:=fun hu=>k82 hu p1
   let p3:=fun hu=>k334 hu
   let p4:=fun hu=>k184 hu a0
   let p5:=nn (fun hu=>k20 p3 p4 hu)
   let p6:=fun hu=>k81 hu p5
   k3 p2 a1 p6
  have k456:c 56 = 0 → c 38 ≠ 2 → c 57 = 0 → c 34 ≠ 1 → c 6 ≠ 1 → c 16 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k198 hu a0
   let p1:=nn (fun hu=>k381 a0 hu a6 a5 a4)
   let p2:=fun hu=>k193 p1 hu
   let p3:=nn (fun hu=>k403 a2 hu p0 p2)
   let p4:=fun hu=>k275 hu p3
   let p5:=nn (fun hu=>k48 hu a3 p4)
   let p6:=fun hu=>k278 p5 hu
   let p7:=fun hu=>k106 hu a0
   let p8:=fun hu=>k102 hu p3
   let p9:=nn (fun hu=>k5 p7 hu p8)
   let p10:=fun hu=>k104 p9 hu
   k52 p6 p10 a1
  have k457:c 38 = 1 → c 3 ≠ 1 → c 4 ≠ 2 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k104 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a2)
   let p2:=fun hu=>k89 hu p1
   let p3:=fun hu=>k295 a0 hu
   let p4:=nn (fun hu=>k57 a3 p3 hu)
   let p5:=fun hu=>k99 hu p4
   k4 p2 a1 p5
  have k458:c 9 ≠ 0 → c 29 = 1 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k187 hu a1
   let p2:=fun hu=>k205 hu a1
   let p3:=fun hu=>k453 hu p2 a2
   let p4:=fun hu=>k452 p3 hu a0 a1 a2
   let p5:=nn (fun hu=>k13 a0 p4 hu)
   let p6:=fun hu=>k143 p5 hu
   let p7:=nn (fun hu=>k21 hu p1 p6)
   let p8:=fun hu=>k118 hu p7
   let p9:=fun hu=>k148 p5 hu
   let p10:=fun hu=>k146 p5 hu
   let p11:=fun hu=>k454 hu p8 p9 p10 a0 a2
   let p12:=nn (fun hu=>k50 p0 hu p11)
   let p13:=fun hu=>k292 p12 hu
   let p14:=fun hu=>k393 a2 hu
   let p15:=nn (fun hu=>k74 hu p13 p14)
   let p16:=fun hu=>k281 hu p15
   let p17:=fun hu=>k334 hu
   let p18:=fun hu=>k301 a2 hu
   let p19:=fun hu=>k189 p7 hu
   let p20:=fun hu=>k255 hu p12
   let p21:=nn (fun hu=>k43 p19 p20 hu)
   let p22:=fun hu=>k42 a1 hu
   let p23:=nn (fun hu=>k356 p21 p2 a0 hu p22)
   let p24:=fun hu=>k173 hu p23
   let p25:=fun hu=>k176 hu p12
   let p26:=nn (fun hu=>k18 p24 p25 hu)
   let p27:=fun hu=>k180 p26 hu
   let p28:=nn (fun hu=>k65 hu p18 p27)
   let p29:=fun hu=>k317 p28 hu
   let p30:=nn (fun hu=>k373 hu p12)
   let p31:=fun hu=>k306 p30 hu
   let p32:=nn (fun hu=>k68 p29 p31 hu)
   let p33:=fun hu=>k299 hu p32
   let p34:=fun hu=>k276 hu p12
   let p35:=fun hu=>k124 hu p12
   let p36:=fun hu=>k456 hu p33 p15 p34 p35 p6 a0
   let p37:=fun hu=>k84 hu p12
   let p38:=fun hu=>k455 hu p37 p9
   let p39:=nn (fun hu=>k73 p36 p38 hu)
   let p40:=fun hu=>k185 hu p39
   let p41:=nn (fun hu=>k20 p17 hu p40)
   let p42:=fun hu=>k92 hu p41
   let p43:=fun hu=>k108 hu p39
   let p44:=fun hu=>k308 hu p28
   let p45:=fun hu=>k457 hu p42 p43 p44
   let p46:=nn (fun hu=>k52 hu p45 p33)
   let p47:=fun hu=>k103 hu p46
   let p48:=nn (fun hu=>k5 p47 hu p43)
   let p49:=fun hu=>k101 p48 hu
   let p50:=fun hu=>k278 hu p46
   let p51:=nn (fun hu=>k48 p50 p34 hu)
   let p52:=fun hu=>k275 p51 hu
   k49 p16 p49 p52
  have k459:c 38 = 0 → c 29 = 1 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k278 hu a0
   let p2:=nn (fun hu=>k458 hu a1 a2)
   let p3:=fun hu=>k144 p2 hu
   let p4:=fun hu=>k205 hu a1
   let p5:=fun hu=>k453 hu p4 a2
   let p6:=fun hu=>k149 p2 hu
   let p7:=nn (fun hu=>k29 p6 p4 hu)
   let p8:=fun hu=>k209 p7 hu
   let p9:=nn (fun hu=>k46 p5 hu p8)
   let p10:=fun hu=>k193 hu p9
   let p11:=nn (fun hu=>k24 p3 p10 hu)
   let p12:=nn (fun hu=>k412 p11 hu p5)
   let p13:=fun hu=>k274 hu p12
   let p14:=nn (fun hu=>k48 p1 p13 hu)
   let p15:=fun hu=>k277 p14 hu
   let p16:=nn (fun hu=>k50 p0 hu p15)
   let p17:=fun hu=>k176 hu p16
   let p18:=fun hu=>k255 hu p16
   let p19:=fun hu=>k141 p2 hu
   let p20:=fun hu=>k187 hu a1
   let p21:=nn (fun hu=>k21 p19 p20 hu)
   let p22:=fun hu=>k191 p21 hu
   let p23:=nn (fun hu=>k43 hu p18 p22)
   let p24:=fun hu=>k230 hu p23
   let p25:=fun hu=>k228 hu a1
   let p26:=nn (fun hu=>k35 p24 p25 hu)
   let p27:=fun hu=>k175 hu p26
   let p28:=nn (fun hu=>k18 hu p17 p27)
   let p29:=fun hu=>k301 a2 hu
   let p30:=fun hu=>k297 a0 hu
   let p31:=nn (fun hu=>k373 hu p16)
   let p32:=fun hu=>k306 p31 hu
   let p33:=nn (fun hu=>k68 p30 p32 hu)
   let p34:=fun hu=>k319 hu p33
   let p35:=nn (fun hu=>k65 hu p29 p34)
   k178 p28 p35
  have k460:c 29 = 1 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k335 hu
   let p1:=nn (fun hu=>k458 hu a0 a1)
   let p2:=fun hu=>k144 p1 hu
   let p3:=fun hu=>k205 hu a0
   let p4:=fun hu=>k453 hu p3 a1
   let p5:=fun hu=>k149 p1 hu
   let p6:=nn (fun hu=>k29 p5 p3 hu)
   let p7:=fun hu=>k209 p6 hu
   let p8:=nn (fun hu=>k46 p4 hu p7)
   let p9:=fun hu=>k193 hu p8
   let p10:=nn (fun hu=>k24 p2 p9 hu)
   let p11:=fun hu=>k414 p10 p4 hu
   let p12:=fun hu=>k155 hu a1
   let p13:=fun hu=>k443 hu p11 p12
   let p14:=fun hu=>k459 hu a0 a1
   let p15:=nn (fun hu=>k412 p10 hu p4)
   let p16:=fun hu=>k101 hu p15
   let p17:=fun hu=>k445 hu p11 p14 p16
   let p18:=nn (fun hu=>k57 p13 p17 hu)
   let p19:=fun hu=>k301 a1 hu
   let p20:=nn (fun hu=>k444 p18 hu p14 p19)
   let p21:=fun hu=>k307 hu p20
   let p22:=fun hu=>k446 hu p21
   let p23:=nn (fun hu=>k50 p0 hu p22)
   let p24:=fun hu=>k255 hu p23
   let p25:=fun hu=>k141 p1 hu
   let p26:=fun hu=>k187 hu a0
   let p27:=nn (fun hu=>k21 p25 p26 hu)
   let p28:=fun hu=>k191 p27 hu
   let p29:=nn (fun hu=>k43 hu p24 p28)
   let p30:=fun hu=>k230 hu p29
   let p31:=fun hu=>k228 hu a0
   let p32:=fun hu=>k310 p18 hu
   let p33:=nn (fun hu=>k65 hu p19 p32)
   let p34:=fun hu=>k178 hu p33
   let p35:=fun hu=>k176 hu p23
   let p36:=nn (fun hu=>k18 p34 p35 hu)
   let p37:=fun hu=>k175 p36 hu
   k35 p30 p31 p37
  have k461:c 36 = 1 → c 49 = 0 → c 38 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k317 a1 hu
   let p2:=nn (fun hu=>k373 hu a0)
   let p3:=fun hu=>k306 p2 hu
   let p4:=nn (fun hu=>k68 p1 p3 hu)
   let p5:=fun hu=>k299 hu p4
   let p6:=nn (fun hu=>k52 a2 hu p5)
   let p7:=fun hu=>k234 hu a3
   let p8:=fun hu=>k178 hu a1
   let p9:=fun hu=>k176 hu a0
   let p10:=nn (fun hu=>k18 p8 p9 hu)
   let p11:=fun hu=>k175 p10 hu
   let p12:=nn (fun hu=>k35 hu p7 p11)
   let p13:=fun hu=>k227 p12 hu
   let p14:=fun hu=>k460 hu a3
   let p15:=nn (fun hu=>k41 p13 p14 hu)
   let p16:=fun hu=>k206 hu p15
   let p17:=fun hu=>k292 a0 hu
   let p18:=fun hu=>k393 a3 hu
   let p19:=nn (fun hu=>k74 hu p17 p18)
   let p20:=fun hu=>k276 hu a0
   let p21:=fun hu=>k124 hu a0
   let p22:=fun hu=>k84 hu a0
   let p23:=nn (fun hu=>k429 hu p16 p14 p19 p20 p21 p22 p5)
   let p24:=fun hu=>k7 p23 hu
   let p25:=fun hu=>k308 hu a1
   let p26:=nn (fun hu=>k457 p6 hu p24 p25)
   let p27:=fun hu=>k92 p26 hu
   let p28:=nn (fun hu=>k20 p0 p27 hu)
   let p29:=fun hu=>k104 hu p6
   let p30:=fun hu=>k106 p23 hu
   let p31:=fun hu=>k185 p28 hu
   let p32:=nn (fun hu=>k73 p30 hu p31)
   let p33:=fun hu=>k202 hu p32
   let p34:=nn (fun hu=>k447 p28 a2 p29 p33 hu a3)
   let p35:=fun hu=>k149 p34 hu
   let p36:=nn (fun hu=>k29 p35 hu p16)
   let p37:=fun hu=>k144 p34 hu
   let p38:=nn (fun hu=>k405 p37 hu p31 p29 a2)
   k208 p36 p38
  have k462:c 56 = 2 → c 16 = 0 → c 36 = 2 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 hu a1
   let p1:=fun hu=>k203 hu a0
   let p2:=fun hu=>k200 hu a0
   let p3:=fun hu=>k141 hu a1
   k454 a2 p0 p1 p2 p3 a3
  have k463:c 56 = 1 → c 18 ≠ 1 → c 9 ≠ 0 → c 38 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k184 hu a0
   let p2:=fun hu=>k107 hu a0
   let p3:=fun hu=>k447 hu a3 p2 a1 a2 a4
   k20 p0 p1 p3
  have k464:c 19 = 1 → c 8 ≠ 2 → c 5 ≠ 2 → c 50 ≠ 0 → c 46 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k409 a0 hu a3
   let p1:=nn (fun hu=>k15 hu a5 p0)
   let p2:=fun hu=>k109 hu p1
   let p3:=nn (fun hu=>k9 p2 hu a2)
   let p4:=fun hu=>k130 hu a0
   let p5:=nn (fun hu=>k12 hu p4 a1)
   let p6:=fun hu=>k135 p5 hu
   let p7:=nn (fun hu=>k62 p6 hu a4)
   k114 p3 p7
  have k465:c 19 ≠ 1 → c 33 ≠ 1 → c 19 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k453 hu a0 a3
   let p1:=nn (fun hu=>k29 a2 a0 hu)
   let p2:=fun hu=>k209 p1 hu
   k46 p0 a1 p2
  have k466:c 50 ≠ 0 → c 46 ≠ 2 → c 19 = 1 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k304 a3 hu
   let p1:=nn (fun hu=>k66 a0 p0 hu)
   let p2:=fun hu=>k140 hu p1
   let p3:=fun hu=>k117 hu p1
   let p4:=fun hu=>k155 hu a3
   k464 a2 p2 p3 a0 a1 p4
  have k467:c 36 = 2 → c 19 = 1 → c 16 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 hu a3
   let p1:=fun hu=>k291 a0 hu
   let p2:=nn (fun hu=>k466 hu p1 a1 a3)
   let p3:=fun hu=>k252 hu p2
   let p4:=fun hu=>k205 a1 hu
   let p5:=nn (fun hu=>k41 p3 p4 hu)
   let p6:=fun hu=>k229 hu p5
   let p7:=nn (fun hu=>k35 hu p0 p6)
   let p8:=fun hu=>k230 p7 hu
   let p9:=fun hu=>k188 hu p5
   let p10:=nn (fun hu=>k21 a2 hu p9)
   let p11:=fun hu=>k190 p10 hu
   let p12:=fun hu=>k256 hu a0
   k43 p8 p11 p12
  have k468:c 33 ≠ 1 → c 9 = 0 → c 38 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k460 hu a3
   let p1:=fun hu=>k335 hu
   let p2:=fun hu=>k149 a1 hu
   let p3:=nn (fun hu=>k465 hu a0 p2 a3)
   let p4:=fun hu=>k141 a1 hu
   let p5:=fun hu=>k467 hu p3 p4 a3
   let p6:=nn (fun hu=>k50 p1 hu p5)
   let p7:=fun hu=>k176 hu p6
   let p8:=fun hu=>k461 p6 hu a2 a3
   let p9:=fun hu=>k301 a3 hu
   let p10:=nn (fun hu=>k65 p8 p9 hu)
   let p11:=fun hu=>k180 hu p10
   let p12:=nn (fun hu=>k18 hu p7 p11)
   let p13:=fun hu=>k173 p12 hu
   let p14:=fun hu=>k234 hu a3
   let p15:=nn (fun hu=>k35 p13 p14 hu)
   let p16:=fun hu=>k229 p15 hu
   let p17:=nn (fun hu=>k41 hu p0 p16)
   let p18:=fun hu=>k252 p17 hu
   let p19:=fun hu=>k284 p6 hu
   let p20:=fun hu=>k292 p6 hu
   let p21:=fun hu=>k393 a3 hu
   let p22:=nn (fun hu=>k74 hu p20 p21)
   let p23:=fun hu=>k270 hu p22
   let p24:=nn (fun hu=>k46 p23 a0 hu)
   let p25:=fun hu=>k269 p24 hu
   let p26:=nn (fun hu=>k51 hu p19 p25)
   let p27:=fun hu=>k132 hu p26
   let p28:=fun hu=>k130 hu p3
   let p29:=nn (fun hu=>k12 p27 p28 hu)
   let p30:=fun hu=>k137 p29 hu
   k466 p18 p30 p3 a3
  have k469:c 42 = 2 → c 38 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k301 a2 hu
   let p2:=fun hu=>k310 a0 hu
   let p3:=nn (fun hu=>k65 hu p1 p2)
   let p4:=fun hu=>k461 hu p3 a1 a2
   let p5:=nn (fun hu=>k444 a0 hu a1 p1)
   let p6:=fun hu=>k307 hu p5
   let p7:=fun hu=>k446 hu p6
   k50 p0 p4 p7
  have k470:c 42 = 0 → c 23 ≠ 0 → c 36 = 1 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k460 hu a3
   let p1:=fun hu=>k234 hu a3
   let p2:=nn (fun hu=>k35 a1 p1 hu)
   let p3:=fun hu=>k229 p2 hu
   let p4:=nn (fun hu=>k41 hu p0 p3)
   let p5:=fun hu=>k204 hu p4
   let p6:=fun hu=>k157 hu a0
   let p7:=fun hu=>k155 hu a3
   let p8:=nn (fun hu=>k15 p6 p7 hu)
   let p9:=fun hu=>k252 p4 hu
   let p10:=fun hu=>k409 hu p8 p9
   let p11:=nn (fun hu=>k29 p5 p10 hu)
   let p12:=fun hu=>k292 a2 hu
   let p13:=fun hu=>k393 a3 hu
   let p14:=nn (fun hu=>k74 hu p12 p13)
   let p15:=fun hu=>k281 hu p14
   let p16:=fun hu=>k255 hu a2
   let p17:=fun hu=>k124 hu a2
   let p18:=fun hu=>k334 hu
   let p19:=nn (fun hu=>k443 a0 hu p7)
   let p20:=fun hu=>k93 p19 hu
   let p21:=nn (fun hu=>k20 p18 hu p20)
   let p22:=fun hu=>k184 p21 hu
   let p23:=fun hu=>k91 p19 hu
   let p24:=nn (fun hu=>k410 p11 p15 p16 p17 hu p10 p22 p23 a1)
   let p25:=nn (fun hu=>k465 p10 hu p5 a3)
   let p26:=fun hu=>k193 hu p25
   let p27:=fun hu=>k270 hu p14
   let p28:=fun hu=>k414 hu p27 p19
   let p29:=nn (fun hu=>k24 hu p26 p28)
   k144 p24 p29
  have k471:c 17 = 2 → c 42 = 1 → c 38 ≠ 0 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k414 a0 a3 hu
   let p1:=nn (fun hu=>k445 a1 p0 a2 hu)
   let p2:=nn (fun hu=>k412 a0 hu a3)
   k101 p1 p2
  have k472:c 19 ≠ 1 → c 38 ≠ 0 → c 36 = 1 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k460 hu a3
   let p1:=fun hu=>k176 hu a2
   let p2:=fun hu=>k461 a2 hu a1 a3
   let p3:=fun hu=>k301 a3 hu
   let p4:=nn (fun hu=>k65 p2 p3 hu)
   let p5:=fun hu=>k180 hu p4
   let p6:=nn (fun hu=>k18 hu p1 p5)
   let p7:=fun hu=>k173 p6 hu
   let p8:=fun hu=>k234 hu a3
   let p9:=nn (fun hu=>k35 p7 p8 hu)
   let p10:=fun hu=>k229 p9 hu
   let p11:=nn (fun hu=>k41 hu p0 p10)
   let p12:=fun hu=>k204 hu p11
   let p13:=nn (fun hu=>k29 p12 a0 hu)
   let p14:=fun hu=>k292 a2 hu
   let p15:=fun hu=>k393 a3 hu
   let p16:=nn (fun hu=>k74 hu p14 p15)
   let p17:=fun hu=>k281 hu p16
   let p18:=fun hu=>k255 hu a2
   let p19:=fun hu=>k124 hu a2
   let p20:=nn (fun hu=>k465 a0 hu p12 a3)
   let p21:=fun hu=>k193 hu p20
   let p22:=fun hu=>k470 hu p7 a2 a3
   let p23:=fun hu=>k469 hu a1 a3
   let p24:=nn (fun hu=>k57 p22 hu p23)
   let p25:=fun hu=>k453 hu a0 a3
   let p26:=fun hu=>k471 hu p24 a1 p25
   let p27:=nn (fun hu=>k24 hu p21 p26)
   let p28:=fun hu=>k144 hu p27
   let p29:=fun hu=>k295 hu p24
   let p30:=nn (fun hu=>k52 a1 p29 hu)
   let p31:=fun hu=>k105 hu p30
   let p32:=nn (fun hu=>k410 p13 p17 p18 p19 p28 a0 hu p31 p7)
   let p33:=nn (fun hu=>k463 p32 hu p28 a1 a3)
   let p34:=fun hu=>k84 hu a2
   let p35:=nn (fun hu=>k455 p32 p34 hu)
   k28 p33 p35
  have k473:c 38 ≠ 0 → c 36 = 1 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k460 hu a2
   let p1:=fun hu=>k176 hu a1
   let p2:=fun hu=>k461 a1 hu a0 a2
   let p3:=fun hu=>k301 a2 hu
   let p4:=nn (fun hu=>k65 p2 p3 hu)
   let p5:=fun hu=>k180 hu p4
   let p6:=nn (fun hu=>k18 hu p1 p5)
   let p7:=fun hu=>k173 p6 hu
   let p8:=fun hu=>k234 hu a2
   let p9:=nn (fun hu=>k35 p7 p8 hu)
   let p10:=fun hu=>k229 p9 hu
   let p11:=nn (fun hu=>k41 hu p0 p10)
   let p12:=fun hu=>k252 p11 hu
   let p13:=fun hu=>k284 a1 hu
   let p14:=fun hu=>k292 a1 hu
   let p15:=fun hu=>k393 a2 hu
   let p16:=nn (fun hu=>k74 hu p14 p15)
   let p17:=fun hu=>k270 hu p16
   let p18:=nn (fun hu=>k472 hu a0 a1 a2)
   let p19:=fun hu=>k208 p18 hu
   let p20:=nn (fun hu=>k46 p17 p19 hu)
   let p21:=fun hu=>k269 p20 hu
   let p22:=nn (fun hu=>k51 hu p13 p21)
   let p23:=fun hu=>k132 hu p22
   let p24:=fun hu=>k130 hu p18
   let p25:=nn (fun hu=>k12 p23 p24 hu)
   let p26:=fun hu=>k137 p25 hu
   k466 p12 p26 p18 a2
  have k474:c 36 = 1 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k301 a1 hu
   let p1:=nn (fun hu=>k473 hu a0 a1)
   let p2:=fun hu=>k297 p1 hu
   let p3:=nn (fun hu=>k373 hu a0)
   let p4:=fun hu=>k306 p3 hu
   let p5:=nn (fun hu=>k68 p2 p4 hu)
   let p6:=fun hu=>k319 hu p5
   let p7:=nn (fun hu=>k65 hu p0 p6)
   let p8:=fun hu=>k178 hu p7
   let p9:=fun hu=>k176 hu a0
   let p10:=nn (fun hu=>k18 p8 p9 hu)
   let p11:=fun hu=>k460 hu a1
   let p12:=fun hu=>k103 hu p1
   let p13:=fun hu=>k292 a0 hu
   let p14:=fun hu=>k393 a1 hu
   let p15:=nn (fun hu=>k74 hu p13 p14)
   let p16:=fun hu=>k276 hu a0
   let p17:=fun hu=>k124 hu a0
   let p18:=fun hu=>k84 hu a0
   let p19:=fun hu=>k53 p1 hu
   let p20:=nn (fun hu=>k429 p12 hu p11 p15 p16 p17 p18 p19)
   let p21:=fun hu=>k206 p20 hu
   let p22:=nn (fun hu=>k41 hu p11 p21)
   let p23:=fun hu=>k227 hu p22
   let p24:=fun hu=>k234 hu a1
   let p25:=nn (fun hu=>k35 p23 p24 hu)
   k175 p10 p25
  have k475:c 29 = 0 → c 38 = 0 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k474 hu a2
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k252 a0 hu
   let p4:=fun hu=>k304 a2 hu
   let p5:=nn (fun hu=>k66 p3 p4 hu)
   let p6:=fun hu=>k140 hu p5
   let p7:=fun hu=>k117 hu p5
   let p8:=fun hu=>k291 p2 hu
   let p9:=fun hu=>k155 hu a2
   let p10:=fun hu=>k464 hu p6 p7 p3 p8 p9
   let p11:=fun hu=>k204 hu a0
   let p12:=nn (fun hu=>k465 p10 hu p11 a2)
   let p13:=fun hu=>k193 hu p12
   let p14:=fun hu=>k278 hu a1
   let p15:=fun hu=>k277 hu p2
   let p16:=nn (fun hu=>k48 p14 hu p15)
   let p17:=fun hu=>k274 p16 hu
   let p18:=fun hu=>k47 hu p12
   let p19:=fun hu=>k412 hu p17 p18
   let p20:=nn (fun hu=>k24 hu p13 p19)
   let p21:=fun hu=>k198 p20 hu
   let p22:=fun hu=>k103 hu a1
   let p23:=fun hu=>k195 p20 hu
   let p24:=nn (fun hu=>k49 p23 p17 hu)
   let p25:=fun hu=>k102 hu p24
   let p26:=nn (fun hu=>k5 p22 hu p25)
   let p27:=fun hu=>k107 p26 hu
   let p28:=nn (fun hu=>k73 p21 p27 hu)
   let p29:=fun hu=>k203 hu p28
   let p30:=fun hu=>k144 hu p20
   let p31:=nn (fun hu=>k454 p2 hu p29 p19 p30 a2)
   let p32:=nn (fun hu=>k29 p11 p10 hu)
   let p33:=fun hu=>k151 hu p32
   let p34:=nn (fun hu=>k13 p30 hu p33)
   let p35:=fun hu=>k186 hu a0
   let p36:=nn (fun hu=>k357 p34 p35 p29 hu)
   k11 p31 p36
  have k476:c 17 = 0 → c 56 ≠ 2 → c 35 ≠ 1 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=nn (fun hu=>k73 p0 hu a1)
   let p2:=fun hu=>k107 hu p1
   let p3:=fun hu=>k195 a0 hu
   let p4:=nn (fun hu=>k49 p3 a2 hu)
   let p5:=fun hu=>k102 hu p4
   k5 a3 p2 p5
  have k477:c 17 = 2 → c 38 = 0 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k474 hu a2
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k278 hu a1
   let p4:=fun hu=>k277 hu p2
   let p5:=nn (fun hu=>k48 p3 hu p4)
   let p6:=fun hu=>k274 p5 hu
   let p7:=nn (fun hu=>k412 a0 p6 hu)
   let p8:=nn (fun hu=>k453 p7 hu a2)
   let p9:=nn (fun hu=>k467 p2 p8 hu a2)
   let p10:=fun hu=>k141 hu p9
   let p11:=fun hu=>k150 hu p8
   let p12:=fun hu=>k146 hu a0
   k13 p10 p11 p12
  have k478:c 38 = 0 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k234 hu a1
   let p1:=fun hu=>k475 hu a0 a1
   let p2:=fun hu=>k460 hu a1
   let p3:=nn (fun hu=>k41 p1 p2 hu)
   let p4:=fun hu=>k229 hu p3
   let p5:=nn (fun hu=>k35 hu p0 p4)
   let p6:=fun hu=>k230 p5 hu
   let p7:=fun hu=>k335 hu
   let p8:=fun hu=>k474 hu a1
   let p9:=nn (fun hu=>k50 p7 p8 hu)
   let p10:=fun hu=>k256 hu p9
   let p11:=nn (fun hu=>k43 p6 hu p10)
   let p12:=fun hu=>k190 hu p11
   let p13:=fun hu=>k188 hu p3
   let p14:=nn (fun hu=>k21 hu p12 p13)
   let p15:=fun hu=>k141 hu p14
   let p16:=fun hu=>k462 hu p14 p9 a1
   let p17:=fun hu=>k278 hu a0
   let p18:=fun hu=>k277 hu p9
   let p19:=nn (fun hu=>k48 p17 hu p18)
   let p20:=fun hu=>k274 p19 hu
   let p21:=fun hu=>k103 hu a0
   let p22:=fun hu=>k476 hu p16 p20 p21
   let p23:=fun hu=>k477 hu a0 a1
   let p24:=nn (fun hu=>k24 p22 hu p23)
   let p25:=fun hu=>k145 hu p24
   let p26:=fun hu=>k118 hu p14
   let p27:=nn (fun hu=>k454 p9 p26 hu p23 p15 a1)
   let p28:=fun hu=>k148 hu p27
   k13 p15 p25 p28
  have k479:c 17 = 1 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k474 hu a1
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k193 a0 hu
   let p4:=fun hu=>k478 hu a1
   let p5:=fun hu=>k468 p3 hu p4 a1
   let p6:=fun hu=>k145 hu a0
   let p7:=nn (fun hu=>k13 p5 p6 hu)
   let p8:=fun hu=>k148 p7 hu
   let p9:=fun hu=>k26 a0 hu
   let p10:=nn (fun hu=>k454 p2 hu p8 p9 p5 a1)
   let p11:=fun hu=>k118 p10 hu
   let p12:=fun hu=>k143 p7 hu
   let p13:=nn (fun hu=>k21 p11 hu p12)
   let p14:=fun hu=>k190 p13 hu
   let p15:=fun hu=>k256 hu p2
   let p16:=nn (fun hu=>k43 hu p14 p15)
   let p17:=fun hu=>k230 hu p16
   let p18:=fun hu=>k234 hu a1
   let p19:=fun hu=>k121 p10 hu
   let p20:=fun hu=>k125 hu p2
   let p21:=fun hu=>k467 p2 hu p11 a1
   let p22:=nn (fun hu=>k413 a0 hu p19 p20 p5 p21)
   let p23:=fun hu=>k229 hu p22
   k35 p17 p18 p23
  have k480:c 9 = 2 → c 17 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k474 hu a2
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k148 a0 hu
   let p4:=fun hu=>k14 hu a0
   let p5:=nn (fun hu=>k454 p2 hu p3 a1 p4 a2)
   let p6:=fun hu=>k118 p5 hu
   let p7:=fun hu=>k143 a0 hu
   let p8:=nn (fun hu=>k21 p6 hu p7)
   let p9:=fun hu=>k190 p8 hu
   let p10:=fun hu=>k256 hu p2
   let p11:=nn (fun hu=>k43 hu p9 p10)
   let p12:=fun hu=>k230 hu p11
   let p13:=fun hu=>k234 hu a2
   let p14:=fun hu=>k467 p2 hu p6 a2
   let p15:=fun hu=>k151 a0 hu
   let p16:=nn (fun hu=>k29 hu p14 p15)
   let p17:=fun hu=>k204 p16 hu
   let p18:=fun hu=>k460 hu a2
   let p19:=nn (fun hu=>k41 p17 p18 hu)
   let p20:=fun hu=>k229 hu p19
   k35 p12 p13 p20
  have k481:c 17 ≠ 2 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k474 hu a1
   let p2:=nn (fun hu=>k50 p0 p1 hu)
   let p3:=fun hu=>k479 hu a1
   let p4:=nn (fun hu=>k24 hu p3 a0)
   let p5:=fun hu=>k198 p4 hu
   let p6:=fun hu=>k144 hu p4
   let p7:=fun hu=>k480 hu a0 a1
   let p8:=nn (fun hu=>k13 p6 hu p7)
   let p9:=fun hu=>k147 p8 hu
   let p10:=fun hu=>k478 hu a1
   let p11:=fun hu=>k463 hu p9 p6 p10 a1
   let p12:=nn (fun hu=>k73 p5 p11 hu)
   let p13:=fun hu=>k203 hu p12
   let p14:=nn (fun hu=>k454 p2 hu p13 a0 p6 a1)
   let p15:=nn (fun hu=>k27 hu p9 p13)
   k121 p14 p15
  have k482:c 9 ≠ 0 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k481 hu a1)
   let p1:=fun hu=>k478 hu a1
   let p2:=fun hu=>k146 hu p0
   let p3:=nn (fun hu=>k13 a0 hu p2)
   let p4:=fun hu=>k150 p3 hu
   let p5:=fun hu=>k453 hu p4 a1
   let p6:=fun hu=>k471 p0 hu p1 p5
   let p7:=fun hu=>k469 hu p1 a1
   let p8:=nn (fun hu=>k57 hu p6 p7)
   let p9:=fun hu=>k414 p0 p5 hu
   let p10:=fun hu=>k155 hu a1
   k443 p8 p9 p10
  have k483:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k481 hu a0)
   let p1:=nn (fun hu=>k482 hu a0)
   let p2:=fun hu=>k478 hu a0
   let p3:=nn (fun hu=>k468 hu p1 p2 a0)
   let p4:=fun hu=>k47 hu p3
   let p5:=fun hu=>k414 p0 p4 hu
   let p6:=fun hu=>k155 hu a0
   let p7:=fun hu=>k443 hu p5 p6
   let p8:=fun hu=>k471 p0 hu p2 p4
   let p9:=fun hu=>k469 hu p2 a0
   k57 p7 p8 p9
  have k484:c 39 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k442 hu
   let p1:=fun hu=>k483 hu
   k54 p0 p1 a0
  have k485:c 10 = 2 → False :=fun a0=>
   let p0:=fun hu=>k156 a0 hu
   k484 p0
  have k486:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k235 a0 hu
   k484 p0
  have k487:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k302 hu a0
   k484 p0
  have k488:c 50 = 2 → False :=fun a0=>
   let p0:=fun hu=>k305 hu a0
   k484 p0
  have k489:c 36 = 2 → c 52 ≠ 1 → c 37 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k484 hu)
   let p1:=fun hu=>k206 a3 hu
   let p2:=fun hu=>k285 a0 hu
   let p3:=nn (fun hu=>k51 hu a2 p2)
   let p4:=fun hu=>k132 hu p3
   let p5:=fun hu=>k131 hu a3
   let p6:=nn (fun hu=>k12 p4 hu p5)
   let p7:=fun hu=>k139 p6 hu
   let p8:=nn (fun hu=>k389 p0 p1 p7 hu)
   let p9:=fun hu=>k173 hu p8
   let p10:=nn (fun hu=>k446 a0 hu)
   let p11:=fun hu=>k307 p10 hu
   let p12:=nn (fun hu=>k68 hu a1 p11)
   let p13:=fun hu=>k317 hu p12
   let p14:=fun hu=>k487 hu
   let p15:=nn (fun hu=>k65 p13 hu p14)
   let p16:=fun hu=>k179 hu p15
   let p17:=fun hu=>k177 hu a0
   k18 p9 p16 p17
  have k490:c 23 = 0 → c 30 ≠ 1 → c 29 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k227 a0 hu
   let p1:=nn (fun hu=>k41 p0 hu a2)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k230 a0 hu
   let p4:=nn (fun hu=>k43 p3 a1 hu)
   let p5:=fun hu=>k191 hu p4
   k21 a3 p2 p5
  have k491:c 4 ≠ 1 → c 19 = 2 → c 4 ≠ 0 → c 38 ≠ 0 → c 16 ≠ 0 → c 17 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k484 hu)
   let p1:=fun hu=>k206 a1 hu
   let p2:=fun hu=>k335 hu
   let p3:=nn (fun hu=>k5 a2 a0 hu)
   let p4:=fun hu=>k105 p3 hu
   let p5:=nn (fun hu=>k52 a3 hu p4)
   let p6:=fun hu=>k298 p5 hu
   let p7:=fun hu=>k102 p3 hu
   let p8:=fun hu=>k25 hu a5
   let p9:=nn (fun hu=>k404 p7 p8 hu a0 a3)
   let p10:=fun hu=>k268 p9 hu
   let p11:=fun hu=>k489 hu p6 p10 a1
   let p12:=nn (fun hu=>k50 p2 hu p11)
   let p13:=fun hu=>k255 hu p12
   let p14:=fun hu=>k490 hu p13 p1 a4
   let p15:=nn (fun hu=>k389 p0 p1 hu p14)
   let p16:=fun hu=>k139 hu p15
   let p17:=fun hu=>k108 p3 hu
   let p18:=fun hu=>k398 a1 p16 p17 a0 hu a3
   let p19:=fun hu=>k485 hu
   let p20:=nn (fun hu=>k15 hu p18 p19)
   let p21:=fun hu=>k109 hu p20
   let p22:=fun hu=>k116 hu p15
   let p23:=nn (fun hu=>k9 p21 p22 hu)
   let p24:=fun hu=>k131 hu a1
   let p25:=nn (fun hu=>k12 hu p16 p24)
   let p26:=fun hu=>k135 p25 hu
   let p27:=fun hu=>k290 p12 hu
   let p28:=nn (fun hu=>k62 p26 p27 hu)
   k115 p23 p28
  have k492:c 19 = 2 → c 4 ≠ 0 → c 38 ≠ 0 → c 16 ≠ 0 → c 17 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k484 hu)
   let p1:=nn (fun hu=>k491 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k104 p1 hu
   let p3:=nn (fun hu=>k52 a2 p2 hu)
   let p4:=fun hu=>k296 p3 hu
   let p5:=fun hu=>k101 p1 hu
   let p6:=nn (fun hu=>k412 a4 p5 hu)
   let p7:=fun hu=>k267 p6 hu
   let p8:=fun hu=>k335 hu
   let p9:=fun hu=>k197 a4 hu
   let p10:=nn (fun hu=>k49 hu p5 p9)
   let p11:=fun hu=>k8 p1 hu
   let p12:=nn (fun hu=>k374 p10 a2 p11 hu)
   let p13:=fun hu=>k276 p12 hu
   let p14:=nn (fun hu=>k50 p8 p13 hu)
   let p15:=fun hu=>k285 p14 hu
   let p16:=nn (fun hu=>k51 p7 hu p15)
   let p17:=fun hu=>k133 hu p16
   let p18:=fun hu=>k131 hu a0
   let p19:=nn (fun hu=>k12 hu p17 p18)
   let p20:=fun hu=>k138 p19 hu
   let p21:=fun hu=>k488 hu
   let p22:=nn (fun hu=>k66 p20 hu p21)
   let p23:=fun hu=>k253 hu p22
   let p24:=fun hu=>k206 a0 hu
   let p25:=nn (fun hu=>k41 hu p23 p24)
   let p26:=fun hu=>k227 hu p25
   let p27:=fun hu=>k486 hu
   let p28:=nn (fun hu=>k35 p26 hu p27)
   let p29:=fun hu=>k174 hu p28
   let p30:=fun hu=>k177 hu p14
   let p31:=nn (fun hu=>k18 hu p29 p30)
   let p32:=fun hu=>k178 p31 hu
   let p33:=nn (fun hu=>k376 p0 hu p4 p32)
   let p34:=fun hu=>k158 p33 hu
   let p35:=nn (fun hu=>k57 hu p34 p4)
   let p36:=fun hu=>k97 hu p35
   let p37:=fun hu=>k90 hu p1
   let p38:=fun hu=>k364 hu
   let p39:=fun hu=>k152 p33 hu
   let p40:=nn (fun hu=>k39 p38 p39 hu)
   let p41:=fun hu=>k96 hu p40
   k4 p36 p37 p41
  have k493:c 49 ≠ 0 → c 42 ≠ 2 → c 3 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k487 hu
   let p1:=nn (fun hu=>k65 a0 hu p0)
   let p2:=fun hu=>k309 hu p1
   let p3:=nn (fun hu=>k57 hu p2 a1)
   let p4:=fun hu=>k97 hu p3
   let p5:=nn (fun hu=>k4 p4 a2 hu)
   let p6:=fun hu=>k364 hu
   let p7:=nn (fun hu=>k484 hu)
   let p8:=nn (fun hu=>k376 p7 hu a1 a0)
   let p9:=fun hu=>k152 p8 hu
   let p10:=nn (fun hu=>k39 p6 p9 hu)
   k96 p5 p10
  have k494:c 19 = 1 → c 38 ≠ 0 → c 16 ≠ 0 → c 17 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 a3 hu
   let p1:=fun hu=>k25 hu a3
   let p2:=fun hu=>k208 a0 hu
   let p3:=nn (fun hu=>k404 p0 p1 p2 hu a1)
   let p4:=fun hu=>k104 p3 hu
   let p5:=nn (fun hu=>k52 a1 p4 hu)
   let p6:=fun hu=>k296 p5 hu
   let p7:=fun hu=>k90 hu p3
   let p8:=nn (fun hu=>k493 hu p6 p7)
   let p9:=fun hu=>k178 hu p8
   let p10:=fun hu=>k335 hu
   let p11:=fun hu=>k403 hu p0 p1 p2
   let p12:=fun hu=>k387 a0 hu
   let p13:=nn (fun hu=>k74 p11 hu p12)
   let p14:=fun hu=>k292 hu p13
   let p15:=nn (fun hu=>k50 p10 p14 hu)
   let p16:=fun hu=>k177 hu p15
   let p17:=nn (fun hu=>k18 p9 hu p16)
   let p18:=fun hu=>k174 p17 hu
   let p19:=fun hu=>k486 hu
   let p20:=nn (fun hu=>k35 hu p18 p19)
   let p21:=fun hu=>k230 p20 hu
   let p22:=fun hu=>k256 hu p15
   let p23:=nn (fun hu=>k43 p21 hu p22)
   let p24:=fun hu=>k190 hu p23
   let p25:=fun hu=>k227 p20 hu
   let p26:=fun hu=>k205 a0 hu
   let p27:=nn (fun hu=>k41 p25 p26 hu)
   let p28:=fun hu=>k188 hu p27
   k21 a2 p24 p28
  have k495:c 42 = 0 → c 3 ≠ 2 → c 37 ≠ 1 → c 4 ≠ 1 → c 19 = 2 → c 38 ≠ 0 → c 16 ≠ 0 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k484 hu)
   let p1:=fun hu=>k206 a4 hu
   let p2:=nn (fun hu=>k443 a0 a1 hu)
   let p3:=nn (fun hu=>k398 a4 hu a7 a3 p2 a5)
   let p4:=fun hu=>k139 p3 hu
   let p5:=nn (fun hu=>k389 p0 p1 p4 hu)
   let p6:=fun hu=>k335 hu
   let p7:=fun hu=>k308 a0 hu
   let p8:=fun hu=>k487 hu
   let p9:=nn (fun hu=>k65 p7 hu p8)
   let p10:=fun hu=>k318 p9 hu
   let p11:=fun hu=>k489 hu p10 a2 a4
   let p12:=nn (fun hu=>k50 p6 hu p11)
   let p13:=fun hu=>k255 hu p12
   k490 p5 p13 p1 a6
  have k496:c 38 ≠ 0 → c 9 = 0 → c 17 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k484 hu)
   let p1:=fun hu=>k149 a1 hu
   let p2:=fun hu=>k141 a1 hu
   let p3:=fun hu=>k494 hu a0 p2 a2
   let p4:=nn (fun hu=>k29 p1 p3 hu)
   let p5:=fun hu=>k206 p4 hu
   let p6:=fun hu=>k335 hu
   let p7:=fun hu=>k197 a2 hu
   let p8:=fun hu=>k25 hu a2
   let p9:=nn (fun hu=>k492 p4 hu a0 p2 a2)
   let p10:=fun hu=>k6 p9 hu
   let p11:=nn (fun hu=>k404 p7 p8 hu p10 a0)
   let p12:=fun hu=>k47 hu p11
   let p13:=fun hu=>k414 a2 p12 hu
   let p14:=fun hu=>k268 p11 hu
   let p15:=fun hu=>k200 a2 hu
   let p16:=fun hu=>k495 hu p13 p14 p10 p4 a0 p2 p15
   let p17:=fun hu=>k445 hu p13 a0 p10
   let p18:=nn (fun hu=>k57 p16 p17 hu)
   let p19:=fun hu=>k296 hu p18
   let p20:=nn (fun hu=>k52 a0 hu p19)
   let p21:=fun hu=>k298 p20 hu
   let p22:=fun hu=>k489 hu p21 p14 p4
   let p23:=nn (fun hu=>k50 p6 hu p22)
   let p24:=fun hu=>k255 hu p23
   let p25:=fun hu=>k490 hu p24 p5 p2
   let p26:=nn (fun hu=>k389 p0 p5 hu p25)
   let p27:=fun hu=>k139 hu p26
   let p28:=fun hu=>k131 hu p4
   let p29:=nn (fun hu=>k12 hu p27 p28)
   let p30:=fun hu=>k135 p29 hu
   let p31:=fun hu=>k290 p23 hu
   let p32:=fun hu=>k288 p23 hu
   let p33:=fun hu=>k364 hu
   let p34:=fun hu=>k89 hu p9
   let p35:=nn (fun hu=>k4 p34 hu p13)
   let p36:=fun hu=>k95 p35 hu
   let p37:=nn (fun hu=>k39 p33 p36 hu)
   let p38:=fun hu=>k248 p37 hu
   let p39:=nn (fun hu=>k59 hu p32 p38)
   let p40:=fun hu=>k112 hu p39
   let p41:=fun hu=>k116 hu p26
   let p42:=nn (fun hu=>k9 p40 p41 hu)
   let p43:=fun hu=>k115 p42 hu
   k62 p30 p31 p43
  have k497:c 36 = 1 → c 46 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k397 a0 a1 hu
   let p1:=fun hu=>k485 hu
   let p2:=nn (fun hu=>k15 hu p0 p1)
   let p3:=fun hu=>k109 hu p2
   let p4:=fun hu=>k290 a0 hu
   let p5:=nn (fun hu=>k62 a1 p4 hu)
   let p6:=fun hu=>k115 hu p5
   k9 p3 a2 p6
  have k498:c 36 = 2 → c 13 ≠ 1 → c 52 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k177 hu a0
   let p1:=nn (fun hu=>k18 hu a1 p0)
   let p2:=fun hu=>k178 p1 hu
   let p3:=fun hu=>k487 hu
   let p4:=nn (fun hu=>k65 p2 hu p3)
   let p5:=nn (fun hu=>k446 a0 hu)
   let p6:=fun hu=>k307 p5 hu
   let p7:=nn (fun hu=>k68 a2 hu p6)
   k318 p4 p7
  have k499:c 23 ≠ 0 → c 29 ≠ 2 → c 52 ≠ 0 → c 17 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k486 hu
   let p2:=nn (fun hu=>k35 a0 hu p1)
   let p3:=fun hu=>k174 hu p2
   let p4:=fun hu=>k498 hu p3 a2
   let p5:=nn (fun hu=>k50 p0 hu p4)
   let p6:=nn (fun hu=>k484 hu)
   let p7:=nn (fun hu=>k389 p6 a1 hu a0)
   let p8:=fun hu=>k116 hu p7
   let p9:=nn (fun hu=>k497 p5 hu p8)
   let p10:=fun hu=>k135 hu p9
   let p11:=fun hu=>k139 hu p7
   let p12:=nn (fun hu=>k12 p10 p11 hu)
   let p13:=fun hu=>k200 a3 hu
   let p14:=fun hu=>k197 a3 hu
   let p15:=fun hu=>k228 p2 hu
   let p16:=fun hu=>k292 p5 hu
   let p17:=fun hu=>k394 hu
   let p18:=nn (fun hu=>k74 hu p16 p17)
   let p19:=fun hu=>k124 hu p5
   let p20:=fun hu=>k84 hu p5
   let p21:=nn (fun hu=>k427 a3 p13 p14 hu p15 p18 p19 p20)
   k131 p12 p21
  have k500:c 29 ≠ 2 → c 9 = 0 → c 17 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k496 hu a1 a2)
   let p1:=fun hu=>k278 hu p0
   let p2:=fun hu=>k335 hu
   let p3:=fun hu=>k297 p0 hu
   let p4:=nn (fun hu=>k499 hu a0 p3 a2)
   let p5:=fun hu=>k141 a1 hu
   let p6:=nn (fun hu=>k490 p4 hu a0 p5)
   let p7:=fun hu=>k255 p6 hu
   let p8:=nn (fun hu=>k50 p2 p7 hu)
   let p9:=fun hu=>k277 hu p8
   let p10:=nn (fun hu=>k48 p1 hu p9)
   let p11:=fun hu=>k274 p10 hu
   let p12:=nn (fun hu=>k412 a2 p11 hu)
   let p13:=fun hu=>k227 p4 hu
   let p14:=nn (fun hu=>k41 p13 hu a0)
   let p15:=fun hu=>k253 p14 hu
   let p16:=fun hu=>k488 hu
   let p17:=nn (fun hu=>k66 hu p15 p16)
   let p18:=fun hu=>k138 hu p17
   let p19:=fun hu=>k149 a1 hu
   let p20:=fun hu=>k205 hu p14
   let p21:=nn (fun hu=>k29 p19 p20 hu)
   let p22:=fun hu=>k131 hu p21
   let p23:=nn (fun hu=>k12 p18 hu p22)
   let p24:=fun hu=>k133 p23 hu
   let p25:=fun hu=>k285 p8 hu
   let p26:=nn (fun hu=>k51 hu p24 p25)
   k267 p12 p26
  have k501:c 9 = 0 → c 17 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k141 a0 hu
   let p1:=nn (fun hu=>k500 hu a0 a1)
   let p2:=fun hu=>k188 hu p1
   let p3:=nn (fun hu=>k21 p0 hu p2)
   let p4:=fun hu=>k190 p3 hu
   let p5:=fun hu=>k335 hu
   let p6:=fun hu=>k197 a1 hu
   let p7:=fun hu=>k25 hu a1
   let p8:=fun hu=>k149 a0 hu
   let p9:=fun hu=>k206 hu p1
   let p10:=nn (fun hu=>k29 p8 hu p9)
   let p11:=fun hu=>k208 p10 hu
   let p12:=fun hu=>k403 hu p6 p7 p11
   let p13:=fun hu=>k394 hu
   let p14:=nn (fun hu=>k74 p12 hu p13)
   let p15:=fun hu=>k292 hu p14
   let p16:=nn (fun hu=>k50 p5 p15 hu)
   let p17:=fun hu=>k256 hu p16
   let p18:=nn (fun hu=>k43 hu p4 p17)
   let p19:=fun hu=>k230 hu p18
   let p20:=nn (fun hu=>k496 hu a0 a1)
   let p21:=fun hu=>k297 p20 hu
   let p22:=nn (fun hu=>k498 p16 hu p21)
   let p23:=fun hu=>k174 p22 hu
   let p24:=fun hu=>k486 hu
   k35 p19 p23 p24
  have k502:c 33 ≠ 0 → c 49 ≠ 1 → c 36 = 2 → c 17 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k487 hu
   let p1:=nn (fun hu=>k65 hu a1 p0)
   let p2:=fun hu=>k308 hu p1
   let p3:=fun hu=>k414 a3 a0 hu
   let p4:=nn (fun hu=>k412 a3 hu a0)
   let p5:=fun hu=>k274 hu p4
   let p6:=fun hu=>k277 hu a2
   let p7:=nn (fun hu=>k48 hu p5 p6)
   let p8:=fun hu=>k278 p7 hu
   let p9:=fun hu=>k101 hu p4
   let p10:=fun hu=>k445 hu p3 p8 p9
   let p11:=nn (fun hu=>k446 a2 hu)
   let p12:=fun hu=>k307 p11 hu
   let p13:=fun hu=>k444 hu p12 p8 a1
   k57 p2 p10 p13
  have k503:c 13 = 1 → c 36 = 2 → c 17 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k179 a0 hu
   let p1:=nn (fun hu=>k502 hu p0 a1 a2)
   let p2:=fun hu=>k267 p1 hu
   let p3:=fun hu=>k285 a1 hu
   let p4:=nn (fun hu=>k51 p2 hu p3)
   let p5:=fun hu=>k133 hu p4
   let p6:=fun hu=>k207 hu p1
   let p7:=fun hu=>k501 hu a2
   let p8:=fun hu=>k146 hu a2
   let p9:=nn (fun hu=>k13 p7 hu p8)
   let p10:=fun hu=>k150 p9 hu
   let p11:=nn (fun hu=>k29 p6 p10 hu)
   let p12:=fun hu=>k131 hu p11
   let p13:=nn (fun hu=>k12 hu p5 p12)
   let p14:=fun hu=>k138 p13 hu
   let p15:=fun hu=>k174 a0 hu
   let p16:=fun hu=>k486 hu
   let p17:=nn (fun hu=>k35 hu p15 p16)
   let p18:=fun hu=>k227 p17 hu
   let p19:=fun hu=>k206 p11 hu
   let p20:=nn (fun hu=>k41 p18 hu p19)
   let p21:=fun hu=>k253 p20 hu
   let p22:=fun hu=>k488 hu
   k66 p14 p21 p22
  have k504:c 36 = 2 → c 17 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k197 a1 hu
   let p1:=fun hu=>k25 hu a1
   let p2:=fun hu=>k503 hu a0 a1
   let p3:=nn (fun hu=>k498 a0 p2 hu)
   let p4:=fun hu=>k69 p3 hu
   let p5:=fun hu=>k177 hu a0
   let p6:=nn (fun hu=>k18 hu p2 p5)
   let p7:=fun hu=>k173 p6 hu
   let p8:=fun hu=>k486 hu
   let p9:=nn (fun hu=>k35 p7 hu p8)
   let p10:=fun hu=>k228 p9 hu
   let p11:=fun hu=>k231 p9 hu
   let p12:=fun hu=>k256 hu a0
   let p13:=nn (fun hu=>k43 hu p11 p12)
   let p14:=fun hu=>k189 hu p13
   let p15:=fun hu=>k501 hu a1
   let p16:=fun hu=>k146 hu a1
   let p17:=nn (fun hu=>k13 p15 hu p16)
   let p18:=fun hu=>k142 p17 hu
   let p19:=nn (fun hu=>k21 p14 p18 hu)
   let p20:=fun hu=>k188 p19 hu
   let p21:=nn (fun hu=>k41 hu p10 p20)
   let p22:=fun hu=>k204 hu p21
   let p23:=fun hu=>k150 p17 hu
   let p24:=nn (fun hu=>k29 p22 p23 hu)
   let p25:=nn (fun hu=>k489 a0 p4 hu p24)
   let p26:=fun hu=>k268 hu p25
   let p27:=fun hu=>k297 hu p3
   let p28:=nn (fun hu=>k492 p24 hu p27 p14 a1)
   let p29:=fun hu=>k6 p28 hu
   k404 p0 p1 p26 p29 p27
  have k505:c 50 = 1 → c 8 ≠ 2 → c 36 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k139 hu a0
   let p1:=nn (fun hu=>k12 hu p0 a1)
   let p2:=fun hu=>k116 hu a0
   let p3:=nn (fun hu=>k497 a2 hu p2)
   k135 p1 p3
  have k506:c 16 ≠ 2 → c 17 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k26 hu a1
   let p1:=fun hu=>k501 hu a1
   let p2:=fun hu=>k335 hu
   let p3:=fun hu=>k504 hu a1
   let p4:=nn (fun hu=>k50 p2 hu p3)
   let p5:=fun hu=>k124 hu p4
   let p6:=fun hu=>k381 hu p0 p1 a0 p5
   let p7:=fun hu=>k84 hu p4
   let p8:=fun hu=>k400 hu p5 a0 p1
   let p9:=fun hu=>k455 hu p7 p8
   let p10:=fun hu=>k200 a1 hu
   k73 p6 p9 p10
  have k507:c 17 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k484 hu)
   let p1:=nn (fun hu=>k506 hu a0)
   let p2:=fun hu=>k188 p1 hu
   let p3:=fun hu=>k335 hu
   let p4:=fun hu=>k504 hu a0
   let p5:=nn (fun hu=>k50 p3 hu p4)
   let p6:=fun hu=>k255 hu p5
   let p7:=fun hu=>k22 hu p1
   let p8:=fun hu=>k490 hu p6 p2 p7
   let p9:=nn (fun hu=>k389 p0 p2 hu p8)
   let p10:=nn (fun hu=>k505 p9 hu p5)
   let p11:=fun hu=>k200 a0 hu
   let p12:=fun hu=>k197 a0 hu
   let p13:=fun hu=>k486 hu
   let p14:=nn (fun hu=>k35 p8 hu p13)
   let p15:=fun hu=>k228 p14 hu
   let p16:=fun hu=>k292 p5 hu
   let p17:=fun hu=>k394 hu
   let p18:=nn (fun hu=>k74 hu p16 p17)
   let p19:=fun hu=>k124 hu p5
   let p20:=fun hu=>k84 hu p5
   let p21:=nn (fun hu=>k427 a0 p11 p12 hu p15 p18 p19 p20)
   k131 p10 p21
  have k508:c 36 = 1 → c 19 ≠ 1 → c 29 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k255 hu a0
   let p1:=fun hu=>k490 hu p0 a2 a3
   let p2:=fun hu=>k486 hu
   let p3:=nn (fun hu=>k35 p1 hu p2)
   let p4:=fun hu=>k228 p3 hu
   let p5:=nn (fun hu=>k41 hu p4 a2)
   let p6:=fun hu=>k204 hu p5
   let p7:=nn (fun hu=>k484 hu)
   let p8:=nn (fun hu=>k389 p7 a2 hu p1)
   let p9:=nn (fun hu=>k505 p8 hu a0)
   let p10:=fun hu=>k131 p9 hu
   k29 p6 a1 p10
  have k509:c 23 = 1 → c 36 = 2 → c 33 ≠ 0 → c 19 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k228 a0 hu
   let p1:=nn (fun hu=>k41 hu p0 a4)
   let p2:=fun hu=>k204 hu p1
   let p3:=nn (fun hu=>k29 p2 a3 hu)
   let p4:=fun hu=>k209 p3 hu
   let p5:=nn (fun hu=>k46 a2 hu p4)
   let p6:=fun hu=>k174 hu a0
   let p7:=nn (fun hu=>k498 a1 p6 hu)
   let p8:=fun hu=>k69 p7 hu
   let p9:=nn (fun hu=>k489 a1 p8 hu p3)
   k268 p5 p9
  have k510:c 38 ≠ 0 → c 56 = 1 → c 49 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k487 hu
   let p1:=nn (fun hu=>k65 hu a2 p0)
   let p2:=fun hu=>k308 hu p1
   let p3:=fun hu=>k334 hu
   let p4:=fun hu=>k184 hu a1
   let p5:=nn (fun hu=>k20 p3 p4 hu)
   let p6:=fun hu=>k93 hu p5
   let p7:=fun hu=>k107 hu a1
   let p8:=fun hu=>k445 hu p6 a0 p7
   let p9:=fun hu=>k444 hu a3 a0 a2
   k57 p2 p8 p9
  have k511:c 56 ≠ 2 → c 49 ≠ 1 → c 52 ≠ 2 → c 34 ≠ 2 → c 17 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k198 a4 hu
   let p1:=nn (fun hu=>k73 p0 hu a0)
   let p2:=nn (fun hu=>k510 hu p1 a1 a2)
   let p3:=fun hu=>k278 hu p2
   let p4:=nn (fun hu=>k48 p3 hu a3)
   let p5:=fun hu=>k103 hu p2
   let p6:=nn (fun hu=>k476 a4 a0 hu p5)
   k274 p4 p6
  have k512:c 9 = 1 → c 29 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=fun hu=>k335 hu
   let p2:=fun hu=>k150 a0 hu
   let p3:=fun hu=>k508 hu p2 a1 a2
   let p4:=nn (fun hu=>k50 p1 p3 hu)
   let p5:=fun hu=>k145 a0 hu
   let p6:=fun hu=>k507 hu
   let p7:=nn (fun hu=>k24 hu p5 p6)
   let p8:=fun hu=>k192 p7 hu
   let p9:=fun hu=>k509 hu p4 p8 p2 a1
   let p10:=fun hu=>k486 hu
   let p11:=nn (fun hu=>k35 hu p9 p10)
   let p12:=fun hu=>k173 hu p11
   let p13:=fun hu=>k177 hu p4
   let p14:=nn (fun hu=>k18 p12 hu p13)
   let p15:=fun hu=>k179 p14 hu
   let p16:=nn (fun hu=>k446 p4 hu)
   let p17:=fun hu=>k307 p16 hu
   let p18:=fun hu=>k277 hu p4
   let p19:=nn (fun hu=>k511 hu p15 p17 p18 p7)
   let p20:=fun hu=>k203 hu p19
   let p21:=nn (fun hu=>k27 hu p0 p20)
   let p22:=fun hu=>k82 hu p21
   let p23:=fun hu=>k334 hu
   let p24:=fun hu=>k185 hu p19
   let p25:=nn (fun hu=>k20 p23 hu p24)
   let p26:=fun hu=>k80 hu p25
   let p27:=fun hu=>k85 hu p4
   k3 p22 p26 p27
  have k513:c 13 = 1 → c 33 ≠ 1 → c 19 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=fun hu=>k486 hu
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k227 p2 hu
   let p4:=nn (fun hu=>k41 p3 hu a3)
   let p5:=fun hu=>k205 hu p4
   let p6:=nn (fun hu=>k29 a2 p5 hu)
   let p7:=fun hu=>k209 p6 hu
   let p8:=nn (fun hu=>k46 hu a1 p7)
   let p9:=fun hu=>k267 p8 hu
   let p10:=fun hu=>k253 p4 hu
   let p11:=fun hu=>k488 hu
   let p12:=nn (fun hu=>k66 hu p10 p11)
   let p13:=fun hu=>k138 hu p12
   let p14:=fun hu=>k131 hu p6
   let p15:=nn (fun hu=>k12 p13 hu p14)
   let p16:=fun hu=>k133 p15 hu
   let p17:=fun hu=>k335 hu
   let p18:=fun hu=>k176 a0 hu
   let p19:=nn (fun hu=>k50 p17 p18 hu)
   let p20:=fun hu=>k285 p19 hu
   k51 p9 p16 p20
  have k514:c 56 = 2 → c 52 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k297 hu a1
   let p1:=fun hu=>k334 hu
   let p2:=fun hu=>k185 hu a0
   let p3:=nn (fun hu=>k20 p1 hu p2)
   let p4:=fun hu=>k92 hu p3
   let p5:=fun hu=>k108 hu a0
   let p6:=fun hu=>k317 hu a1
   let p7:=nn (fun hu=>k493 p6 hu p4)
   let p8:=fun hu=>k58 hu p7
   let p9:=fun hu=>k457 hu p4 p5 p8
   let p10:=fun hu=>k296 hu p7
   k52 p0 p9 p10
  have k515:c 52 = 0 → c 17 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k297 hu a0
   let p1:=fun hu=>k507 hu
   let p2:=nn (fun hu=>k24 a1 hu p1)
   let p3:=fun hu=>k193 p2 hu
   let p4:=fun hu=>k514 hu a0
   let p5:=nn (fun hu=>k405 a1 p3 p4 hu p0)
   let p6:=fun hu=>k104 p5 hu
   let p7:=nn (fun hu=>k52 p0 p6 hu)
   let p8:=fun hu=>k317 hu a0
   let p9:=fun hu=>k90 hu p5
   let p10:=nn (fun hu=>k493 p8 hu p9)
   k296 p7 p10
  have k516:c 16 = 2 → c 16 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k188 a0 hu
   let p2:=fun hu=>k512 hu p1 a1
   let p3:=fun hu=>k143 hu a0
   let p4:=nn (fun hu=>k13 hu p2 p3)
   let p5:=fun hu=>k144 p4 hu
   let p6:=fun hu=>k507 hu
   let p7:=nn (fun hu=>k24 p5 hu p6)
   let p8:=fun hu=>k193 p7 hu
   let p9:=fun hu=>k149 p4 hu
   let p10:=fun hu=>k513 hu p8 p9 p1
   let p11:=fun hu=>k515 hu p5
   let p12:=fun hu=>k498 hu p10 p11
   let p13:=nn (fun hu=>k50 p0 hu p12)
   let p14:=nn (fun hu=>k508 p13 hu p1 a1)
   let p15:=fun hu=>k31 p14 hu
   let p16:=fun hu=>k205 p14 hu
   let p17:=fun hu=>k292 p13 hu
   let p18:=fun hu=>k394 hu
   let p19:=nn (fun hu=>k74 hu p17 p18)
   let p20:=fun hu=>k276 hu p13
   let p21:=fun hu=>k124 hu p13
   let p22:=fun hu=>k84 hu p13
   let p23:=nn (fun hu=>k373 hu p13)
   let p24:=fun hu=>k306 p23 hu
   let p25:=nn (fun hu=>k68 p11 p24 hu)
   let p26:=fun hu=>k299 hu p25
   let p27:=nn (fun hu=>k429 hu p15 p16 p19 p20 p21 p22 p26)
   let p28:=fun hu=>k103 p27 hu
   let p29:=nn (fun hu=>k52 p28 hu p26)
   let p30:=fun hu=>k334 hu
   let p31:=fun hu=>k6 p27 hu
   let p32:=nn (fun hu=>k405 p5 p8 hu p31 p28)
   let p33:=fun hu=>k185 hu p32
   let p34:=nn (fun hu=>k20 p30 hu p33)
   let p35:=fun hu=>k92 hu p34
   let p36:=nn (fun hu=>k403 p19 hu p5 p8)
   let p37:=fun hu=>k102 hu p36
   let p38:=nn (fun hu=>k457 p29 p35 p37 hu)
   let p39:=fun hu=>k308 p38 hu
   let p40:=fun hu=>k58 p38 hu
   k493 p39 p40 p35
  have k517:c 42 = 0 → c 3 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k308 a0 hu
   let p1:=fun hu=>k58 a0 hu
   k493 p0 p1 a1
  have k518:c 56 = 2 → c 36 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k292 a1 hu
   let p1:=fun hu=>k378 a0 hu
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k281 hu p2
   let p4:=fun hu=>k334 hu
   let p5:=fun hu=>k185 hu a0
   let p6:=nn (fun hu=>k20 p4 hu p5)
   let p7:=fun hu=>k92 hu p6
   let p8:=fun hu=>k108 hu a0
   let p9:=fun hu=>k517 hu p7
   let p10:=fun hu=>k457 hu p7 p8 p9
   let p11:=fun hu=>k514 a0 hu
   let p12:=nn (fun hu=>k373 hu a1)
   let p13:=fun hu=>k306 p12 hu
   let p14:=nn (fun hu=>k68 p11 p13 hu)
   let p15:=fun hu=>k299 hu p14
   let p16:=nn (fun hu=>k52 hu p10 p15)
   let p17:=fun hu=>k103 hu p16
   let p18:=nn (fun hu=>k5 p17 hu p8)
   let p19:=fun hu=>k101 p18 hu
   let p20:=fun hu=>k278 hu p16
   let p21:=fun hu=>k276 hu a1
   let p22:=nn (fun hu=>k48 p20 p21 hu)
   let p23:=fun hu=>k275 p22 hu
   k49 p3 p19 p23
  have k519:c 56 = 0 → c 36 = 1 → c 16 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k106 hu a0
   let p1:=fun hu=>k292 a1 hu
   let p2:=fun hu=>k394 hu
   let p3:=nn (fun hu=>k74 hu p1 p2)
   let p4:=fun hu=>k270 hu p3
   let p5:=fun hu=>k198 hu a0
   let p6:=fun hu=>k23 a2 hu
   let p7:=fun hu=>k506 p6 hu
   let p8:=nn (fun hu=>k24 p5 hu p7)
   let p9:=fun hu=>k193 p8 hu
   let p10:=nn (fun hu=>k46 p4 p9 hu)
   let p11:=fun hu=>k209 hu p10
   let p12:=fun hu=>k187 a2 hu
   let p13:=fun hu=>k276 hu a1
   let p14:=fun hu=>k119 hu a2
   let p15:=fun hu=>k84 hu a1
   let p16:=fun hu=>k515 hu p5
   let p17:=nn (fun hu=>k373 hu a1)
   let p18:=fun hu=>k306 p17 hu
   let p19:=nn (fun hu=>k68 p16 p18 hu)
   let p20:=fun hu=>k299 hu p19
   k429 p0 p11 p12 p3 p13 p14 p15 p20
  have k520:c 36 = 1 → c 16 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k516 hu a1
   let p1:=nn (fun hu=>k21 a1 hu p0)
   let p2:=fun hu=>k519 hu a0 p1
   let p3:=fun hu=>k518 hu a0
   let p4:=nn (fun hu=>k73 p2 hu p3)
   let p5:=fun hu=>k84 hu a0
   let p6:=nn (fun hu=>k455 p4 p5 hu)
   let p7:=fun hu=>k124 hu a0
   let p8:=fun hu=>k199 hu p4
   let p9:=fun hu=>k507 hu
   let p10:=nn (fun hu=>k24 hu p8 p9)
   let p11:=fun hu=>k144 hu p10
   k400 p6 p7 p0 p11
  have k521:c 52 = 0 → c 16 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k516 hu a1
   let p1:=nn (fun hu=>k21 a1 hu p0)
   let p2:=fun hu=>k119 hu p1
   let p3:=fun hu=>k335 hu
   let p4:=fun hu=>k520 hu a1
   let p5:=nn (fun hu=>k50 p3 p4 hu)
   let p6:=fun hu=>k125 hu p5
   let p7:=nn (fun hu=>k10 hu p2 p6)
   let p8:=fun hu=>k121 p7 hu
   let p9:=nn (fun hu=>k515 a0 hu)
   let p10:=fun hu=>k198 p9 hu
   let p11:=fun hu=>k514 hu a0
   let p12:=nn (fun hu=>k73 p10 hu p11)
   let p13:=fun hu=>k202 hu p12
   let p14:=fun hu=>k144 hu p9
   let p15:=fun hu=>k400 hu p2 p0 p14
   k27 p8 p13 p15
  have k522:c 16 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k21 a1 hu a0)
   let p1:=fun hu=>k190 p0 hu
   let p2:=fun hu=>k335 hu
   let p3:=fun hu=>k520 hu a1
   let p4:=nn (fun hu=>k50 p2 p3 hu)
   let p5:=fun hu=>k256 hu p4
   let p6:=nn (fun hu=>k43 hu p1 p5)
   let p7:=fun hu=>k230 hu p6
   let p8:=fun hu=>k521 hu a1
   let p9:=nn (fun hu=>k498 p4 hu p8)
   let p10:=fun hu=>k174 p9 hu
   let p11:=fun hu=>k486 hu
   k35 p7 p10 p11
  have k523:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k22 hu a0
   k516 a0 p0
  have k524:c 6 = 0 → False :=fun a0=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=fun hu=>k516 hu p0
   k522 p1 p0
  have k525:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k141 a0 hu
   let p1:=fun hu=>k516 hu p0
   k522 p1 p0
  have k526:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k189 hu a0
   let p1:=fun hu=>k516 hu p0
   k522 p1 p0
  have k527:c 56 ≠ 2 → c 36 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k526 hu
   let p1:=fun hu=>k256 hu a1
   let p2:=nn (fun hu=>k43 p0 hu p1)
   let p3:=fun hu=>k231 hu p2
   let p4:=fun hu=>k486 hu
   let p5:=nn (fun hu=>k35 hu p3 p4)
   let p6:=fun hu=>k173 hu p5
   let p7:=fun hu=>k177 hu a1
   let p8:=nn (fun hu=>k18 p6 hu p7)
   let p9:=fun hu=>k179 p8 hu
   let p10:=nn (fun hu=>k446 a1 hu)
   let p11:=fun hu=>k307 p10 hu
   let p12:=fun hu=>k277 hu a1
   let p13:=fun hu=>k511 a0 p9 p11 p12 hu
   let p14:=fun hu=>k504 a1 hu
   let p15:=nn (fun hu=>k24 p13 hu p14)
   let p16:=fun hu=>k199 p15 hu
   let p17:=nn (fun hu=>k73 hu p16 a0)
   let p18:=fun hu=>k201 hu p17
   let p19:=fun hu=>k524 hu
   let p20:=fun hu=>k125 hu a1
   let p21:=nn (fun hu=>k10 p19 hu p20)
   let p22:=fun hu=>k122 p21 hu
   let p23:=fun hu=>k525 hu
   let p24:=fun hu=>k145 hu p15
   let p25:=nn (fun hu=>k13 p23 p24 hu)
   let p26:=fun hu=>k148 p25 hu
   k27 p18 p22 p26
  have k528:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k524 hu
   let p1:=fun hu=>k125 hu a0
   let p2:=nn (fun hu=>k10 p0 hu p1)
   let p3:=fun hu=>k122 p2 hu
   let p4:=nn (fun hu=>k527 hu a0)
   let p5:=fun hu=>k203 hu p4
   let p6:=nn (fun hu=>k27 hu p3 p5)
   let p7:=fun hu=>k82 hu p6
   let p8:=fun hu=>k334 hu
   let p9:=fun hu=>k185 hu p4
   let p10:=nn (fun hu=>k20 p8 hu p9)
   let p11:=fun hu=>k80 hu p10
   let p12:=fun hu=>k85 hu a0
   k3 p7 p11 p12
  have k529:c 36 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k528 hu
   k50 p0 a0 p1
  have k530:c 1 = 1 → False :=fun a0=>
   let p0:=fun hu=>k84 a0 hu
   k529 p0
  have k531:c 6 = 1 → False :=fun a0=>
   let p0:=fun hu=>k124 a0 hu
   k529 p0
  have k532:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k276 a0 hu
   k529 p0
  have k533:c 57 = 1 → False :=fun a0=>
   let p0:=fun hu=>k292 hu a0
   k529 p0
  have k534:c 56 = 2 → False :=fun a0=>
   let p0:=fun hu=>k518 a0 hu
   k529 p0
  have k535:c 6 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k524 hu
   let p1:=fun hu=>k531 hu
   k10 p0 p1 a0
  have k536:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k123 hu a0
   k535 p0
  have k537:c 57 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k533 hu
   let p1:=fun hu=>k394 hu
   k74 a0 p0 p1
  have k538:c 52 = 1 → False :=fun a0=>
   let p0:=fun hu=>k306 hu a0
   let p1:=fun hu=>k373 p0 hu
   k529 p1
  have k539:c 56 = 1 → False :=fun a0=>
   let p0:=fun hu=>k530 hu
   let p1:=fun hu=>k536 hu
   k455 a0 p0 p1
  have k540:c 56 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k539 hu
   let p1:=fun hu=>k534 hu
   k73 a0 p0 p1
  have k541:c 17 = 0 → False :=fun a0=>
   let p0:=fun hu=>k198 a0 hu
   k540 p0
  have k542:c 38 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k540 hu)
   let p1:=nn (fun hu=>k537 hu)
   let p2:=fun hu=>k532 hu
   let p3:=fun hu=>k531 hu
   let p4:=fun hu=>k523 hu
   let p5:=fun hu=>k525 hu
   k456 p0 a0 p1 p2 p3 p4 p5
  have k543:c 52 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k515 a0 hu)
   k541 p0
  have k544:c 52 = 2 → False :=fun a0=>
   let p0:=fun hu=>k299 hu a0
   k542 p0
  have k545:False :=
   let p0:=fun hu=>k543 hu
   let p1:=fun hu=>k538 hu
   let p2:=fun hu=>k544 hu
   k68 p0 p1 p2
  exact k545
