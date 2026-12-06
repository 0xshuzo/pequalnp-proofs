import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27824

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

end PEqualNP.Outside.L_lib_27824

open PEqualNP.Outside.L_lib_27824 in
theorem PEqualNP.Outside.L_lib_27824 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 16), (0, 24), (0, 55), (0, 56), (1, 18), (1, 48), (1, 54), (2, 30), (2, 32), (2, 37), (2, 40), (3, 25), (3, 30), (3, 40), (4, 11), (4, 26), (4, 56), (5, 10), (5, 43), (5, 47), (5, 52), (6, 11), (6, 36), (6, 49), (7, 30), (7, 37), (7, 54), (8, 12), (8, 17), (8, 49), (8, 57), (9, 21), (9, 25), (9, 54), (10, 18), (10, 32), (10, 37), (11, 14), (11, 20), (11, 38), (11, 46), (11, 52), (12, 18), (12, 46), (12, 51), (13, 22), (13, 23), (13, 31), (13, 35), (14, 33), (14, 56), (15, 27), (15, 39), (15, 43), (15, 45), (16, 22), (16, 35), (16, 40), (17, 33), (17, 50), (17, 51), (18, 29), (19, 27), (19, 45), (19, 54), (20, 36), (20, 50), (21, 24), (21, 34), (21, 44), (22, 48), (22, 55), (23, 45), (23, 54), (24, 25), (24, 47), (25, 41), (26, 28), (26, 51), (26, 52), (27, 34), (27, 44), (28, 42), (28, 53), (28, 56), (29, 37), (29, 54), (30, 41), (31, 48), (31, 54), (32, 39), (32, 43), (33, 38), (33, 57), (34, 54), (35, 39), (35, 45), (36, 42), (36, 53), (38, 50), (39, 40), (41, 54), (42, 50), (42, 51), (43, 44), (44, 47), (46, 49), (47, 55), (47, 56), (48, 52), (49, 53), (52, 55), (53, 57), (56, 57)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 1) (col0 54) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 16), (0, 24), (0, 55), (0, 56), (1, 18), (1, 48), (1, 54), (2, 30), (2, 32), (2, 37), (2, 40), (3, 25), (3, 30), (3, 40), (4, 11), (4, 26), (4, 56), (5, 10), (5, 43), (5, 47), (5, 52), (6, 11), (6, 36), (6, 49), (7, 30), (7, 37), (7, 54), (8, 12), (8, 17), (8, 49), (8, 57), (9, 21), (9, 25), (9, 54), (10, 18), (10, 32), (10, 37), (11, 14), (11, 20), (11, 38), (11, 46), (11, 52), (12, 18), (12, 46), (12, 51), (13, 22), (13, 23), (13, 31), (13, 35), (14, 33), (14, 56), (15, 27), (15, 39), (15, 43), (15, 45), (16, 22), (16, 35), (16, 40), (17, 33), (17, 50), (17, 51), (18, 29), (19, 27), (19, 45), (19, 54), (20, 36), (20, 50), (21, 24), (21, 34), (21, 44), (22, 48), (22, 55), (23, 45), (23, 54), (24, 25), (24, 47), (25, 41), (26, 28), (26, 51), (26, 52), (27, 34), (27, 44), (28, 42), (28, 53), (28, 56), (29, 37), (29, 54), (30, 41), (31, 48), (31, 54), (32, 39), (32, 43), (33, 38), (33, 57), (34, 54), (35, 39), (35, 45), (36, 42), (36, 53), (38, 50), (39, 40), (41, 54), (42, 50), (42, 51), (43, 44), (44, 47), (46, 49), (47, 55), (47, 56), (48, 52), (49, 53), (52, 55), (53, 57), (56, 57)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 1) (col0 54) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 1 = 0 := perm_left (col0 1) (col0 54)
  have cv0 : c 54 = 1 := perm_right (col0 1) (col0 54) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have k0 : c 1 ≠ 0 → False := fun h => h cu0
  have k1 : c 54 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 0 = 1 → c 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k9 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k10 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k13 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k14 : c 8 = 0 → c 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k16 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k17 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k18 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k20 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k21 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k22 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k23 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k24 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k25 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k26 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k27 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k28 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k29 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k30 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k31 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k32 : c 17 = 1 → c 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k33 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k34 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k35 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k36 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k37 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k38 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k39 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k40 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k41 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k42 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k43 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k45 : c 26 = 0 → c 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k47 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k48 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k49 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k50 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k51 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k52 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k53 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k54 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k55 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k56 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k57 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k58 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k59 : c 36 = 0 → c 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k60 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k61 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k62 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k63 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k64 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k65 : c 40 = 0 → c 40 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k66 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k67 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k68 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k69 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k70 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k71 : c 43 = 1 → c 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k73 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k74 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k75 : c 45 = 0 → c 45 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k76 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k77 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k78 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k79 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k80 : c 49 = 1 → c 49 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k81 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k82 : c 50 = 0 → c 50 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k83 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k84 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k85 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k86 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k87 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k88 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k89 : c 57 = 0 → c 57 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k90 : c 0 = 0 → c 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k91 : c 0 = 1 → c 3 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k92 : c 0 = 2 → c 3 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k93 : c 0 = 0 → c 16 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k94 : c 0 = 1 → c 16 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k95 : c 0 = 2 → c 16 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k96 : c 0 = 0 → c 24 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k97 : c 0 = 1 → c 24 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k98 : c 0 = 2 → c 24 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k99 : c 0 = 0 → c 55 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k100 : c 0 = 1 → c 55 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k101 : c 0 = 2 → c 55 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k102 : c 0 = 0 → c 56 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k103 : c 0 = 1 → c 56 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k104 : c 0 = 2 → c 56 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k105 : c 1 = 0 → c 18 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k106 : c 1 = 0 → c 48 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k107 : c 2 = 0 → c 30 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k108 : c 2 = 1 → c 30 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k109 : c 2 = 2 → c 30 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k110 : c 2 = 0 → c 32 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k111 : c 2 = 1 → c 32 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k112 : c 2 = 2 → c 32 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k113 : c 2 = 0 → c 37 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k114 : c 2 = 1 → c 37 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k115 : c 2 = 2 → c 37 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k116 : c 2 = 0 → c 40 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k117 : c 2 = 1 → c 40 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k118 : c 2 = 2 → c 40 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k119 : c 3 = 0 → c 25 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k120 : c 3 = 1 → c 25 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k121 : c 3 = 2 → c 25 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k122 : c 3 = 0 → c 30 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k123 : c 3 = 1 → c 30 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k124 : c 3 = 2 → c 30 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k125 : c 3 = 0 → c 40 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k126 : c 3 = 1 → c 40 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k127 : c 3 = 2 → c 40 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k128 : c 4 = 0 → c 11 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k129 : c 4 = 1 → c 11 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k130 : c 4 = 2 → c 11 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k131 : c 4 = 0 → c 26 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k132 : c 4 = 1 → c 26 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k133 : c 4 = 2 → c 26 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k134 : c 4 = 0 → c 56 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k135 : c 4 = 1 → c 56 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k136 : c 4 = 2 → c 56 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k137 : c 5 = 0 → c 10 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k138 : c 5 = 1 → c 10 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k139 : c 5 = 2 → c 10 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k140 : c 5 = 0 → c 43 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k141 : c 5 = 1 → c 43 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k142 : c 5 = 2 → c 43 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k143 : c 5 = 0 → c 47 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k144 : c 5 = 1 → c 47 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k145 : c 5 = 2 → c 47 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k146 : c 5 = 0 → c 52 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k147 : c 5 = 1 → c 52 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k148 : c 5 = 2 → c 52 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k149 : c 6 = 0 → c 11 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k150 : c 6 = 1 → c 11 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k151 : c 6 = 2 → c 11 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k152 : c 6 = 0 → c 36 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k153 : c 6 = 1 → c 36 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k154 : c 6 = 2 → c 36 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k155 : c 6 = 0 → c 49 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k156 : c 6 = 1 → c 49 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k157 : c 6 = 2 → c 49 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k158 : c 7 = 0 → c 30 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k159 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k160 : c 7 = 0 → c 37 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k161 : c 7 = 2 → c 37 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k162 : c 7 = 1 → c 54 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k163 : c 8 = 0 → c 12 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k164 : c 8 = 1 → c 12 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k165 : c 8 = 2 → c 12 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k166 : c 8 = 0 → c 17 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k167 : c 8 = 1 → c 17 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k168 : c 8 = 2 → c 17 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k169 : c 8 = 0 → c 49 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k170 : c 8 = 1 → c 49 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k171 : c 8 = 2 → c 49 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k172 : c 8 = 0 → c 57 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k173 : c 8 = 1 → c 57 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k174 : c 8 = 2 → c 57 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k175 : c 9 = 0 → c 21 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k176 : c 9 = 2 → c 21 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k177 : c 9 = 0 → c 25 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k178 : c 9 = 2 → c 25 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k179 : c 9 = 1 → c 54 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k180 : c 10 = 1 → c 18 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k181 : c 10 = 2 → c 18 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k182 : c 10 = 0 → c 32 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k183 : c 10 = 1 → c 32 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k184 : c 10 = 2 → c 32 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k185 : c 10 = 0 → c 37 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k186 : c 10 = 1 → c 37 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k187 : c 10 = 2 → c 37 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k188 : c 11 = 0 → c 14 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k189 : c 11 = 1 → c 14 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k190 : c 11 = 2 → c 14 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k191 : c 11 = 0 → c 20 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k192 : c 11 = 1 → c 20 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k193 : c 11 = 2 → c 20 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k194 : c 11 = 0 → c 38 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k195 : c 11 = 1 → c 38 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k196 : c 11 = 2 → c 38 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k197 : c 11 = 0 → c 46 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k198 : c 11 = 1 → c 46 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k199 : c 11 = 2 → c 46 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k200 : c 11 = 0 → c 52 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k201 : c 11 = 1 → c 52 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k202 : c 11 = 2 → c 52 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k203 : c 12 = 1 → c 18 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k204 : c 12 = 2 → c 18 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k205 : c 12 = 0 → c 46 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k206 : c 12 = 1 → c 46 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k207 : c 12 = 2 → c 46 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k208 : c 12 = 0 → c 51 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k209 : c 12 = 1 → c 51 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k210 : c 12 = 2 → c 51 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k211 : c 13 = 0 → c 22 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k212 : c 13 = 1 → c 22 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k213 : c 13 = 2 → c 22 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k214 : c 13 = 0 → c 23 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k215 : c 13 = 2 → c 23 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k216 : c 13 = 0 → c 31 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k217 : c 13 = 0 → c 35 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k218 : c 13 = 1 → c 35 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k219 : c 13 = 2 → c 35 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k220 : c 14 = 0 → c 33 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k221 : c 14 = 1 → c 33 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k222 : c 14 = 2 → c 33 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k223 : c 14 = 0 → c 56 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k224 : c 14 = 1 → c 56 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k225 : c 14 = 2 → c 56 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k226 : c 15 = 0 → c 27 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k227 : c 15 = 1 → c 27 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k228 : c 15 = 2 → c 27 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k229 : c 15 = 0 → c 39 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k230 : c 15 = 1 → c 39 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k231 : c 15 = 2 → c 39 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k232 : c 15 = 0 → c 43 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k233 : c 15 = 1 → c 43 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k234 : c 15 = 2 → c 43 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k235 : c 15 = 0 → c 45 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k236 : c 15 = 1 → c 45 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k237 : c 15 = 2 → c 45 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k238 : c 16 = 0 → c 22 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k239 : c 16 = 1 → c 22 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k240 : c 16 = 2 → c 22 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k241 : c 16 = 0 → c 35 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k242 : c 16 = 1 → c 35 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k243 : c 16 = 2 → c 35 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k244 : c 16 = 0 → c 40 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k245 : c 16 = 1 → c 40 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k246 : c 16 = 2 → c 40 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k247 : c 17 = 0 → c 33 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k248 : c 17 = 1 → c 33 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k249 : c 17 = 2 → c 33 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k250 : c 17 = 0 → c 50 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k251 : c 17 = 1 → c 50 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k252 : c 17 = 2 → c 50 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k253 : c 17 = 0 → c 51 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k254 : c 17 = 1 → c 51 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k255 : c 17 = 2 → c 51 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k256 : c 18 = 2 → c 29 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k257 : c 19 = 0 → c 27 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k258 : c 19 = 2 → c 27 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k259 : c 19 = 0 → c 45 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k260 : c 19 = 2 → c 45 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k261 : c 19 = 1 → c 54 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k262 : c 20 = 0 → c 36 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k263 : c 20 = 1 → c 36 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k264 : c 20 = 2 → c 36 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k265 : c 20 = 0 → c 50 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k266 : c 20 = 1 → c 50 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k267 : c 20 = 2 → c 50 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k268 : c 21 = 0 → c 24 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k269 : c 21 = 1 → c 24 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k270 : c 21 = 2 → c 24 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k271 : c 21 = 0 → c 34 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k272 : c 21 = 2 → c 34 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k273 : c 21 = 0 → c 44 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k274 : c 21 = 1 → c 44 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k275 : c 21 = 2 → c 44 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k276 : c 22 = 1 → c 48 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k277 : c 22 = 2 → c 48 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k278 : c 22 = 0 → c 55 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k279 : c 22 = 1 → c 55 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k280 : c 22 = 2 → c 55 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k281 : c 23 = 0 → c 45 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k282 : c 23 = 2 → c 45 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k283 : c 23 = 1 → c 54 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k284 : c 24 = 0 → c 25 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k285 : c 24 = 1 → c 25 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k286 : c 24 = 2 → c 25 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k287 : c 24 = 0 → c 47 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k288 : c 24 = 1 → c 47 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k289 : c 24 = 2 → c 47 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k290 : c 25 = 0 → c 41 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k291 : c 25 = 2 → c 41 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k292 : c 26 = 0 → c 28 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k293 : c 26 = 1 → c 28 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k294 : c 26 = 2 → c 28 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k295 : c 26 = 0 → c 51 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k296 : c 26 = 1 → c 51 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k297 : c 26 = 2 → c 51 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k298 : c 26 = 0 → c 52 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k299 : c 26 = 1 → c 52 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k300 : c 26 = 2 → c 52 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k301 : c 27 = 0 → c 34 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k302 : c 27 = 2 → c 34 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k303 : c 27 = 0 → c 44 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k304 : c 27 = 1 → c 44 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k305 : c 27 = 2 → c 44 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k306 : c 28 = 0 → c 42 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k307 : c 28 = 1 → c 42 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k308 : c 28 = 2 → c 42 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k309 : c 28 = 0 → c 53 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k310 : c 28 = 1 → c 53 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k311 : c 28 = 2 → c 53 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k312 : c 28 = 0 → c 56 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k313 : c 28 = 1 → c 56 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k314 : c 28 = 2 → c 56 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k315 : c 29 = 0 → c 37 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k316 : c 29 = 1 → c 54 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k317 : c 30 = 0 → c 41 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k318 : c 30 = 2 → c 41 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k319 : c 31 = 2 → c 48 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k320 : c 31 = 1 → c 54 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k321 : c 32 = 0 → c 39 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k322 : c 32 = 1 → c 39 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k323 : c 32 = 2 → c 39 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k324 : c 32 = 0 → c 43 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k325 : c 32 = 1 → c 43 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k326 : c 32 = 2 → c 43 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k327 : c 33 = 0 → c 38 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k328 : c 33 = 1 → c 38 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k329 : c 33 = 2 → c 38 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k330 : c 33 = 0 → c 57 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k331 : c 33 = 1 → c 57 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k332 : c 33 = 2 → c 57 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k333 : c 34 = 1 → c 54 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k334 : c 35 = 0 → c 39 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k335 : c 35 = 1 → c 39 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k336 : c 35 = 2 → c 39 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k337 : c 35 = 0 → c 45 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k338 : c 35 = 1 → c 45 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k339 : c 35 = 2 → c 45 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k340 : c 36 = 0 → c 42 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k341 : c 36 = 1 → c 42 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k342 : c 36 = 2 → c 42 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k343 : c 36 = 0 → c 53 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k344 : c 36 = 1 → c 53 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k345 : c 36 = 2 → c 53 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k346 : c 38 = 0 → c 50 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k347 : c 38 = 1 → c 50 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k348 : c 38 = 2 → c 50 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k349 : c 39 = 0 → c 40 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k350 : c 39 = 1 → c 40 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k351 : c 39 = 2 → c 40 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k352 : c 41 = 1 → c 54 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k353 : c 42 = 0 → c 50 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k354 : c 42 = 1 → c 50 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k355 : c 42 = 2 → c 50 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k356 : c 42 = 0 → c 51 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k357 : c 42 = 1 → c 51 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k358 : c 42 = 2 → c 51 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k359 : c 43 = 0 → c 44 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k360 : c 43 = 1 → c 44 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k361 : c 43 = 2 → c 44 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k362 : c 44 = 0 → c 47 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k363 : c 44 = 1 → c 47 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k364 : c 44 = 2 → c 47 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k365 : c 46 = 0 → c 49 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k366 : c 46 = 1 → c 49 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k367 : c 46 = 2 → c 49 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k368 : c 47 = 0 → c 55 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k369 : c 47 = 1 → c 55 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k370 : c 47 = 2 → c 55 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k371 : c 47 = 0 → c 56 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k372 : c 47 = 1 → c 56 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k373 : c 47 = 2 → c 56 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k374 : c 48 = 1 → c 52 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k375 : c 48 = 2 → c 52 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k376 : c 49 = 0 → c 53 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k377 : c 49 = 1 → c 53 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k378 : c 49 = 2 → c 53 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k379 : c 52 = 0 → c 55 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k380 : c 52 = 1 → c 55 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k381 : c 52 = 2 → c 55 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k382 : c 53 = 0 → c 57 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k383 : c 53 = 1 → c 57 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k384 : c 53 = 2 → c 57 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k385 : c 56 = 0 → c 57 = 0 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k386 : c 56 = 1 → c 57 = 1 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k387 : c 56 = 2 → c 57 = 2 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k388:c 18 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k105 p0 a0
  have k389:c 48 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k106 p0 a0
  have k390:c 7 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k162 a0 p0
  have k391:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k179 a0 p0
  have k392:c 19 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k261 a0 p0
  have k393:c 23 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k283 a0 p0
  have k394:c 29 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k316 a0 p0
  have k395:c 31 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k320 a0 p0
  have k396:c 34 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k333 a0 p0
  have k397:c 41 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k352 a0 p0
  have k398:c 8 = 0 → c 46 ≠ 0 → c 12 ≠ 2 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=nn (fun hu=>k21 p0 hu a2)
   let p2:=fun hu=>k206 p1 hu
   let p3:=fun hu=>k169 a0 hu
   let p4:=nn (fun hu=>k79 p3 a3 hu)
   let p5:=fun hu=>k367 hu p4
   k76 a1 p2 p5
  have k399:c 51 = 2 → c 52 = 1 → c 53 = 1 → c 4 ≠ 1 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k201 hu a1
   let p1:=fun hu=>k299 hu a1
   let p2:=fun hu=>k297 hu a0
   let p3:=nn (fun hu=>k44 hu p1 p2)
   let p4:=fun hu=>k131 hu p3
   let p5:=nn (fun hu=>k7 p4 a3 hu)
   let p6:=fun hu=>k130 p5 hu
   let p7:=nn (fun hu=>k19 hu p0 p6)
   let p8:=fun hu=>k197 p7 hu
   let p9:=fun hu=>k210 hu a0
   let p10:=fun hu=>k377 hu a2
   let p11:=fun hu=>k398 hu p8 p9 p10
   let p12:=fun hu=>k174 hu a4
   let p13:=nn (fun hu=>k13 p11 hu p12)
   let p14:=fun hu=>k167 p13 hu
   let p15:=fun hu=>k255 hu a0
   let p16:=nn (fun hu=>k30 hu p14 p15)
   let p17:=fun hu=>k250 p16 hu
   let p18:=fun hu=>k194 p7 hu
   let p19:=fun hu=>k247 p16 hu
   let p20:=fun hu=>k332 hu a4
   let p21:=nn (fun hu=>k53 p19 hu p20)
   let p22:=fun hu=>k328 p21 hu
   let p23:=nn (fun hu=>k61 p18 p22 hu)
   let p24:=fun hu=>k348 p23 hu
   let p25:=nn (fun hu=>k81 p17 hu p24)
   let p26:=fun hu=>k354 hu p25
   let p27:=fun hu=>k358 hu a0
   let p28:=nn (fun hu=>k67 hu p26 p27)
   let p29:=fun hu=>k340 hu p28
   let p30:=fun hu=>k344 hu a2
   let p31:=fun hu=>k191 p7 hu
   let p32:=fun hu=>k266 hu p25
   let p33:=nn (fun hu=>k35 p31 p32 hu)
   let p34:=fun hu=>k264 p33 hu
   k58 p29 p30 p34
  have k400:c 11 = 0 → c 42 ≠ 1 → c 17 ≠ 1 → c 26 ≠ 1 → c 36 ≠ 1 → c 56 = 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k128 hu a0
   let p1:=fun hu=>k135 hu a5
   let p2:=nn (fun hu=>k7 p0 p1 hu)
   let p3:=fun hu=>k133 p2 hu
   let p4:=nn (fun hu=>k44 hu a3 p3)
   let p5:=fun hu=>k292 p4 hu
   let p6:=fun hu=>k313 hu a5
   let p7:=nn (fun hu=>k48 p5 p6 hu)
   let p8:=fun hu=>k308 p7 hu
   let p9:=nn (fun hu=>k67 hu a1 p8)
   let p10:=fun hu=>k353 p9 hu
   let p11:=fun hu=>k191 a0 hu
   let p12:=fun hu=>k340 hu p9
   let p13:=nn (fun hu=>k58 p12 a4 hu)
   let p14:=fun hu=>k264 hu p13
   let p15:=nn (fun hu=>k35 p11 hu p14)
   let p16:=fun hu=>k266 p15 hu
   let p17:=nn (fun hu=>k81 p10 p16 hu)
   let p18:=fun hu=>k252 hu p17
   let p19:=nn (fun hu=>k30 hu a2 p18)
   let p20:=fun hu=>k247 p19 hu
   let p21:=fun hu=>k194 a0 hu
   let p22:=fun hu=>k348 hu p17
   let p23:=nn (fun hu=>k61 p21 hu p22)
   let p24:=fun hu=>k328 hu p23
   k53 p20 p24 a6
  have k401:c 50 = 1 → c 42 ≠ 0 → c 20 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k266 hu a0
   let p1:=nn (fun hu=>k35 hu p0 a2)
   let p2:=fun hu=>k262 p1 hu
   let p3:=fun hu=>k354 hu a0
   let p4:=nn (fun hu=>k67 a1 p3 hu)
   let p5:=fun hu=>k342 hu p4
   k58 p2 a3 p5
  have k402:c 11 = 2 → c 51 ≠ 2 → c 26 ≠ 1 → c 36 ≠ 1 → c 56 = 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k224 hu a4
   let p1:=fun hu=>k190 a0 hu
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k220 p2 hu
   let p4:=nn (fun hu=>k53 p3 hu a5)
   let p5:=fun hu=>k248 hu p4
   let p6:=fun hu=>k328 p4 hu
   let p7:=fun hu=>k196 a0 hu
   let p8:=nn (fun hu=>k61 hu p6 p7)
   let p9:=fun hu=>k346 p8 hu
   let p10:=fun hu=>k313 hu a4
   let p11:=fun hu=>k135 hu a4
   let p12:=fun hu=>k130 hu a0
   let p13:=nn (fun hu=>k7 hu p11 p12)
   let p14:=fun hu=>k131 p13 hu
   let p15:=nn (fun hu=>k44 p14 a2 hu)
   let p16:=fun hu=>k294 p15 hu
   let p17:=nn (fun hu=>k48 hu p10 p16)
   let p18:=fun hu=>k306 p17 hu
   let p19:=fun hu=>k193 a0 hu
   let p20:=fun hu=>k401 hu p18 p19 a3
   let p21:=nn (fun hu=>k81 p9 p20 hu)
   let p22:=fun hu=>k252 hu p21
   let p23:=nn (fun hu=>k30 hu p5 p22)
   let p24:=fun hu=>k253 p23 hu
   let p25:=fun hu=>k355 hu p21
   let p26:=nn (fun hu=>k67 p18 hu p25)
   let p27:=fun hu=>k357 p26 hu
   k83 p24 p27 a1
  have k403:c 52 = 1 → c 53 = 1 → c 56 = 1 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k201 hu a0
   let p1:=fun hu=>k135 hu a2
   let p2:=fun hu=>k399 hu a0 a1 p1 a3
   let p3:=fun hu=>k299 hu a0
   let p4:=fun hu=>k344 hu a1
   let p5:=fun hu=>k332 hu a3
   let p6:=fun hu=>k402 hu p2 p3 p4 a2 p5
   let p7:=nn (fun hu=>k19 hu p0 p6)
   let p8:=fun hu=>k128 hu p7
   let p9:=nn (fun hu=>k7 p8 p1 hu)
   let p10:=fun hu=>k133 p9 hu
   let p11:=nn (fun hu=>k44 hu p3 p10)
   let p12:=fun hu=>k295 p11 hu
   let p13:=nn (fun hu=>k83 p12 hu p2)
   let p14:=fun hu=>k357 hu p13
   let p15:=fun hu=>k254 hu p13
   k400 p7 p14 p15 p3 p4 a2 p5
  have k404:c 51 = 0 → c 11 = 1 → c 42 ≠ 1 → c 53 = 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k208 hu a0
   let p1:=fun hu=>k377 hu a3
   let p2:=fun hu=>k344 hu a3
   let p3:=fun hu=>k356 hu a0
   let p4:=nn (fun hu=>k67 p3 a2 hu)
   let p5:=fun hu=>k342 hu p4
   let p6:=nn (fun hu=>k58 hu p2 p5)
   let p7:=fun hu=>k152 hu p6
   let p8:=fun hu=>k150 hu a1
   let p9:=nn (fun hu=>k11 p7 p8 hu)
   let p10:=fun hu=>k157 p9 hu
   let p11:=nn (fun hu=>k79 hu p1 p10)
   let p12:=fun hu=>k169 hu p11
   let p13:=nn (fun hu=>k13 p12 hu a4)
   let p14:=fun hu=>k164 p13 hu
   let p15:=fun hu=>k365 hu p11
   let p16:=fun hu=>k198 a1 hu
   let p17:=nn (fun hu=>k76 p15 p16 hu)
   let p18:=fun hu=>k207 hu p17
   k21 p0 p14 p18
  have k405:c 51 = 2 → c 11 = 1 → c 42 ≠ 1 → c 53 = 1 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k198 a1 hu
   let p1:=fun hu=>k150 hu a1
   let p2:=fun hu=>k358 hu a0
   let p3:=nn (fun hu=>k67 hu a2 p2)
   let p4:=fun hu=>k340 hu p3
   let p5:=fun hu=>k344 hu a3
   let p6:=nn (fun hu=>k58 p4 p5 hu)
   let p7:=fun hu=>k154 hu p6
   let p8:=nn (fun hu=>k11 hu p1 p7)
   let p9:=fun hu=>k155 p8 hu
   let p10:=fun hu=>k377 hu a3
   let p11:=nn (fun hu=>k79 p9 p10 hu)
   let p12:=fun hu=>k367 hu p11
   let p13:=nn (fun hu=>k76 hu p0 p12)
   let p14:=fun hu=>k205 hu p13
   let p15:=fun hu=>k210 hu a0
   let p16:=nn (fun hu=>k21 p14 hu p15)
   let p17:=fun hu=>k164 hu p16
   let p18:=fun hu=>k174 hu a4
   let p19:=nn (fun hu=>k13 hu p17 p18)
   let p20:=fun hu=>k166 p19 hu
   let p21:=fun hu=>k255 hu a0
   let p22:=nn (fun hu=>k30 p20 hu p21)
   let p23:=fun hu=>k248 p22 hu
   let p24:=fun hu=>k332 hu a4
   let p25:=nn (fun hu=>k53 hu p23 p24)
   let p26:=fun hu=>k327 p25 hu
   let p27:=fun hu=>k195 a1 hu
   let p28:=fun hu=>k353 p3 hu
   let p29:=fun hu=>k251 p22 hu
   let p30:=nn (fun hu=>k81 p28 p29 hu)
   let p31:=fun hu=>k348 hu p30
   k61 p26 p27 p31
  have k406:c 37 = 0 → c 10 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k185 hu a0
   let p2:=nn (fun hu=>k17 p1 hu a1)
   let p3:=fun hu=>k180 p2 hu
   let p4:=fun hu=>k315 hu a0
   let p5:=fun hu=>k394 hu
   let p6:=nn (fun hu=>k49 p4 p5 hu)
   let p7:=fun hu=>k256 hu p6
   k33 p0 p3 p7
  have k407:c 37 = 1 → c 30 ≠ 2 → c 10 ≠ 2 → c 32 ≠ 1 → c 39 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k114 hu a0
   let p1:=fun hu=>k186 hu a0
   let p2:=nn (fun hu=>k17 hu p1 a2)
   let p3:=fun hu=>k182 p2 hu
   let p4:=nn (fun hu=>k52 p3 a3 hu)
   let p5:=fun hu=>k112 hu p4
   let p6:=nn (fun hu=>k5 hu p0 p5)
   let p7:=fun hu=>k107 p6 hu
   let p8:=nn (fun hu=>k50 p7 hu a1)
   let p9:=fun hu=>k123 hu p8
   let p10:=fun hu=>k116 p6 hu
   let p11:=fun hu=>k323 p4 hu
   let p12:=nn (fun hu=>k62 a4 hu p11)
   let p13:=fun hu=>k350 p12 hu
   let p14:=nn (fun hu=>k64 p10 p13 hu)
   let p15:=fun hu=>k127 hu p14
   k6 a5 p9 p15
  have k408:c 30 ≠ 2 → c 10 ≠ 2 → c 32 ≠ 1 → c 39 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k406 hu a1
   let p2:=fun hu=>k407 hu a0 a1 a2 a3 a4
   let p3:=nn (fun hu=>k60 p1 p2 hu)
   let p4:=fun hu=>k161 hu p3
   let p5:=nn (fun hu=>k12 hu p0 p4)
   let p6:=fun hu=>k158 p5 hu
   let p7:=nn (fun hu=>k50 p6 hu a0)
   let p8:=fun hu=>k108 hu p7
   let p9:=fun hu=>k115 hu p3
   let p10:=nn (fun hu=>k5 hu p8 p9)
   let p11:=fun hu=>k116 p10 hu
   let p12:=fun hu=>k123 hu p7
   let p13:=nn (fun hu=>k6 a4 p12 hu)
   let p14:=fun hu=>k127 p13 hu
   let p15:=nn (fun hu=>k64 p11 hu p14)
   let p16:=fun hu=>k350 hu p15
   let p17:=fun hu=>k110 p10 hu
   let p18:=nn (fun hu=>k52 p17 a2 hu)
   let p19:=fun hu=>k323 p18 hu
   k62 a3 p16 p19
  have k409:c 44 = 2 → c 45 = 2 → c 5 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k397 hu
   let p2:=fun hu=>k392 hu
   let p3:=fun hu=>k260 hu a1
   let p4:=nn (fun hu=>k34 hu p2 p3)
   let p5:=fun hu=>k257 p4 hu
   let p6:=fun hu=>k305 hu a0
   let p7:=nn (fun hu=>k47 p5 hu p6)
   let p8:=fun hu=>k227 hu p7
   let p9:=fun hu=>k237 hu a1
   let p10:=nn (fun hu=>k25 hu p8 p9)
   let p11:=fun hu=>k232 p10 hu
   let p12:=fun hu=>k361 hu a0
   let p13:=nn (fun hu=>k70 p11 hu p12)
   let p14:=fun hu=>k141 hu p13
   let p15:=nn (fun hu=>k8 a2 p14 hu)
   let p16:=fun hu=>k139 p15 hu
   let p17:=fun hu=>k325 hu p13
   let p18:=fun hu=>k229 p10 hu
   let p19:=nn (fun hu=>k408 hu p16 p17 p18 a4)
   let p20:=fun hu=>k318 p19 hu
   let p21:=nn (fun hu=>k66 hu p1 p20)
   let p22:=fun hu=>k290 hu p21
   let p23:=fun hu=>k124 hu p19
   let p24:=nn (fun hu=>k6 a4 hu p23)
   let p25:=fun hu=>k120 p24 hu
   let p26:=nn (fun hu=>k42 p22 p25 hu)
   let p27:=fun hu=>k178 hu p26
   let p28:=nn (fun hu=>k16 hu p0 p27)
   let p29:=fun hu=>k175 p28 hu
   let p30:=fun hu=>k286 hu p26
   let p31:=nn (fun hu=>k40 a3 hu p30)
   let p32:=fun hu=>k269 hu p31
   let p33:=fun hu=>k275 hu a0
   k36 p29 p32 p33
  have k410:c 39 = 2 → c 32 ≠ 0 → c 2 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k351 a0 hu
   let p1:=nn (fun hu=>k64 hu a3 p0)
   let p2:=fun hu=>k116 hu p1
   let p3:=fun hu=>k323 hu a0
   let p4:=nn (fun hu=>k52 a1 hu p3)
   let p5:=fun hu=>k111 hu p4
   k5 p2 p5 a2
  have k411:c 39 = 0 → c 40 ≠ 1 → c 35 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 hu a0
   let p1:=nn (fun hu=>k57 p0 hu a2)
   let p2:=fun hu=>k242 hu p1
   let p3:=fun hu=>k349 a0 hu
   let p4:=nn (fun hu=>k64 p3 a1 hu)
   let p5:=fun hu=>k246 hu p4
   k28 a3 p2 p5
  have k412:c 39 = 1 → c 10 ≠ 2 → c 43 ≠ 1 → c 15 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k322 hu a0
   let p1:=fun hu=>k230 hu a0
   let p2:=nn (fun hu=>k25 hu p1 a3)
   let p3:=fun hu=>k232 p2 hu
   let p4:=nn (fun hu=>k70 p3 a2 hu)
   let p5:=fun hu=>k326 hu p4
   let p6:=nn (fun hu=>k52 hu p0 p5)
   let p7:=fun hu=>k182 hu p6
   let p8:=fun hu=>k142 hu p4
   let p9:=nn (fun hu=>k8 a4 hu p8)
   let p10:=fun hu=>k138 p9 hu
   k17 p7 p10 a1
  have k413:c 10 ≠ 2 → c 39 ≠ 0 → c 2 ≠ 2 → c 40 ≠ 1 → c 43 ≠ 1 → c 15 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k412 hu a0 a4 a5 a6
   let p1:=nn (fun hu=>k62 a1 p0 hu)
   let p2:=nn (fun hu=>k410 p1 hu a2 a3)
   let p3:=fun hu=>k182 hu p2
   let p4:=nn (fun hu=>k17 p3 hu a0)
   let p5:=fun hu=>k138 hu p4
   let p6:=fun hu=>k324 p2 hu
   let p7:=nn (fun hu=>k70 p6 a4 hu)
   let p8:=fun hu=>k142 hu p7
   k8 a6 p5 p8
  have k414:c 45 = 2 → c 44 ≠ 0 → c 5 ≠ 0 → c 24 ≠ 0 → c 16 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k397 hu
   let p2:=fun hu=>k391 hu
   let p3:=fun hu=>k396 hu
   let p4:=fun hu=>k392 hu
   let p5:=fun hu=>k260 hu a0
   let p6:=nn (fun hu=>k34 hu p4 p5)
   let p7:=fun hu=>k257 p6 hu
   let p8:=fun hu=>k409 hu a0 a2 a3 a5
   let p9:=nn (fun hu=>k72 a1 hu p8)
   let p10:=fun hu=>k304 hu p9
   let p11:=nn (fun hu=>k47 p7 p10 hu)
   let p12:=fun hu=>k302 p11 hu
   let p13:=nn (fun hu=>k56 hu p3 p12)
   let p14:=fun hu=>k271 hu p13
   let p15:=fun hu=>k274 hu p9
   let p16:=nn (fun hu=>k36 p14 p15 hu)
   let p17:=fun hu=>k176 hu p16
   let p18:=nn (fun hu=>k16 hu p2 p17)
   let p19:=fun hu=>k177 p18 hu
   let p20:=fun hu=>k270 p16 hu
   let p21:=nn (fun hu=>k40 a3 hu p20)
   let p22:=fun hu=>k285 p21 hu
   let p23:=nn (fun hu=>k42 p19 p22 hu)
   let p24:=fun hu=>k291 p23 hu
   let p25:=nn (fun hu=>k66 hu p1 p24)
   let p26:=fun hu=>k317 hu p25
   let p27:=fun hu=>k121 hu p23
   let p28:=nn (fun hu=>k6 a5 hu p27)
   let p29:=fun hu=>k123 p28 hu
   let p30:=nn (fun hu=>k50 p26 p29 hu)
   let p31:=fun hu=>k159 hu p30
   let p32:=nn (fun hu=>k12 hu p0 p31)
   let p33:=fun hu=>k160 p32 hu
   let p34:=fun hu=>k126 p28 hu
   let p35:=fun hu=>k339 hu a0
   let p36:=fun hu=>k411 hu p34 p35 a4
   let p37:=fun hu=>k109 hu p30
   let p38:=fun hu=>k360 hu p9
   let p39:=fun hu=>k237 hu a0
   let p40:=nn (fun hu=>k413 hu p36 p37 p34 p38 p39 a2)
   let p41:=fun hu=>k187 p40 hu
   let p42:=nn (fun hu=>k60 p33 hu p41)
   let p43:=fun hu=>k114 hu p42
   let p44:=nn (fun hu=>k5 hu p43 p37)
   let p45:=fun hu=>k110 p44 hu
   let p46:=fun hu=>k184 p40 hu
   let p47:=nn (fun hu=>k52 p45 hu p46)
   let p48:=fun hu=>k410 hu p45 p37 p34
   let p49:=nn (fun hu=>k62 p36 hu p48)
   k322 p47 p49
  have k415:c 10 ≠ 2 → c 39 = 1 → c 39 ≠ 0 → c 44 ≠ 0 → c 5 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k397 hu
   let p2:=fun hu=>k322 hu a1
   let p3:=nn (fun hu=>k408 hu a0 p2 a2 a6)
   let p4:=fun hu=>k318 p3 hu
   let p5:=nn (fun hu=>k66 hu p1 p4)
   let p6:=fun hu=>k290 hu p5
   let p7:=fun hu=>k124 hu p3
   let p8:=nn (fun hu=>k6 a6 hu p7)
   let p9:=fun hu=>k120 p8 hu
   let p10:=nn (fun hu=>k42 p6 p9 hu)
   let p11:=fun hu=>k178 hu p10
   let p12:=nn (fun hu=>k16 hu p0 p11)
   let p13:=fun hu=>k175 p12 hu
   let p14:=fun hu=>k286 hu p10
   let p15:=nn (fun hu=>k40 a5 hu p14)
   let p16:=fun hu=>k269 hu p15
   let p17:=nn (fun hu=>k36 p13 p16 hu)
   let p18:=fun hu=>k275 p17 hu
   let p19:=nn (fun hu=>k72 a3 hu p18)
   let p20:=fun hu=>k360 hu p19
   let p21:=nn (fun hu=>k412 a1 a0 p20 hu a4)
   let p22:=fun hu=>k396 hu
   let p23:=fun hu=>k272 p17 hu
   let p24:=nn (fun hu=>k56 hu p22 p23)
   let p25:=fun hu=>k301 hu p24
   let p26:=fun hu=>k304 hu p19
   let p27:=nn (fun hu=>k47 p25 p26 hu)
   k228 p21 p27
  have k416:c 39 = 1 → c 39 ≠ 0 → c 44 ≠ 0 → c 5 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k397 hu
   let p2:=fun hu=>k391 hu
   let p3:=fun hu=>k396 hu
   let p4:=fun hu=>k230 hu a0
   let p5:=fun hu=>k322 hu a0
   let p6:=nn (fun hu=>k415 hu a0 a1 a2 a3 a4 a5)
   let p7:=fun hu=>k184 p6 hu
   let p8:=nn (fun hu=>k52 hu p5 p7)
   let p9:=fun hu=>k324 p8 hu
   let p10:=fun hu=>k139 hu p6
   let p11:=nn (fun hu=>k8 a3 hu p10)
   let p12:=fun hu=>k141 p11 hu
   let p13:=nn (fun hu=>k70 p9 p12 hu)
   let p14:=fun hu=>k234 hu p13
   let p15:=nn (fun hu=>k25 hu p4 p14)
   let p16:=fun hu=>k226 p15 hu
   let p17:=fun hu=>k361 p13 hu
   let p18:=nn (fun hu=>k72 a2 hu p17)
   let p19:=fun hu=>k304 hu p18
   let p20:=nn (fun hu=>k47 p16 p19 hu)
   let p21:=fun hu=>k302 p20 hu
   let p22:=nn (fun hu=>k56 hu p3 p21)
   let p23:=fun hu=>k271 hu p22
   let p24:=fun hu=>k274 hu p18
   let p25:=nn (fun hu=>k36 p23 p24 hu)
   let p26:=fun hu=>k176 hu p25
   let p27:=nn (fun hu=>k16 hu p2 p26)
   let p28:=fun hu=>k177 p27 hu
   let p29:=fun hu=>k270 p25 hu
   let p30:=nn (fun hu=>k40 a4 hu p29)
   let p31:=fun hu=>k285 p30 hu
   let p32:=nn (fun hu=>k42 p28 p31 hu)
   let p33:=fun hu=>k291 p32 hu
   let p34:=nn (fun hu=>k66 hu p1 p33)
   let p35:=fun hu=>k317 hu p34
   let p36:=fun hu=>k121 hu p32
   let p37:=nn (fun hu=>k6 a5 hu p36)
   let p38:=fun hu=>k123 p37 hu
   let p39:=nn (fun hu=>k50 p35 p38 hu)
   let p40:=fun hu=>k159 hu p39
   let p41:=nn (fun hu=>k12 hu p0 p40)
   let p42:=fun hu=>k160 p41 hu
   let p43:=fun hu=>k110 hu p8
   let p44:=fun hu=>k109 hu p39
   let p45:=nn (fun hu=>k5 p43 hu p44)
   let p46:=fun hu=>k114 p45 hu
   let p47:=fun hu=>k187 p6 hu
   k60 p42 p46 p47
  have k417:c 30 = 2 → c 2 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k159 hu a0
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k160 p2 hu
   let p4:=fun hu=>k109 hu a0
   let p5:=nn (fun hu=>k5 a1 hu p4)
   let p6:=fun hu=>k114 p5 hu
   k60 p3 p6 a2
  have k418:c 45 = 0 → c 35 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k337 hu a0
   let p1:=nn (fun hu=>k57 p0 hu a1)
   let p2:=fun hu=>k218 hu p1
   let p3:=fun hu=>k281 hu a0
   let p4:=fun hu=>k393 hu
   let p5:=nn (fun hu=>k39 p3 p4 hu)
   let p6:=fun hu=>k215 hu p5
   k22 a2 p2 p6
  have k419:c 25 = 2 → c 37 ≠ 2 → c 40 ≠ 2 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k397 hu
   let p1:=fun hu=>k291 a0 hu
   let p2:=nn (fun hu=>k66 hu p0 p1)
   let p3:=fun hu=>k317 hu p2
   let p4:=fun hu=>k121 hu a0
   let p5:=nn (fun hu=>k6 a3 hu p4)
   let p6:=fun hu=>k123 p5 hu
   let p7:=nn (fun hu=>k50 p3 p6 hu)
   let p8:=fun hu=>k126 p5 hu
   let p9:=nn (fun hu=>k64 hu p8 a2)
   let p10:=fun hu=>k116 hu p9
   k417 p7 p10 a1
  have k420:c 10 = 2 → c 43 ≠ 0 → c 27 ≠ 0 → c 40 ≠ 2 → c 44 ≠ 0 → c 5 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k396 hu
   let p2:=fun hu=>k139 hu a0
   let p3:=nn (fun hu=>k8 a5 hu p2)
   let p4:=fun hu=>k141 p3 hu
   let p5:=nn (fun hu=>k70 a1 p4 hu)
   let p6:=fun hu=>k361 p5 hu
   let p7:=nn (fun hu=>k72 a4 hu p6)
   let p8:=fun hu=>k304 hu p7
   let p9:=nn (fun hu=>k47 a2 p8 hu)
   let p10:=fun hu=>k302 p9 hu
   let p11:=nn (fun hu=>k56 hu p1 p10)
   let p12:=fun hu=>k271 hu p11
   let p13:=fun hu=>k274 hu p7
   let p14:=nn (fun hu=>k36 p12 p13 hu)
   let p15:=fun hu=>k176 hu p14
   let p16:=nn (fun hu=>k16 hu p0 p15)
   let p17:=fun hu=>k177 p16 hu
   let p18:=fun hu=>k270 p14 hu
   let p19:=nn (fun hu=>k40 a6 hu p18)
   let p20:=fun hu=>k285 p19 hu
   let p21:=fun hu=>k187 a0 hu
   let p22:=fun hu=>k419 hu p21 a3 a7
   k42 p17 p20 p22
  have k421:c 37 ≠ 2 → c 10 ≠ 2 → c 43 ≠ 0 → c 27 ≠ 0 → c 40 ≠ 2 → c 32 ≠ 2 → c 44 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k396 hu
   let p2:=fun hu=>k406 hu a1
   let p3:=nn (fun hu=>k60 p2 hu a0)
   let p4:=fun hu=>k186 hu p3
   let p5:=nn (fun hu=>k17 hu p4 a1)
   let p6:=fun hu=>k182 p5 hu
   let p7:=nn (fun hu=>k52 p6 hu a5)
   let p8:=fun hu=>k325 p7 hu
   let p9:=nn (fun hu=>k70 a2 p8 hu)
   let p10:=fun hu=>k361 p9 hu
   let p11:=nn (fun hu=>k72 a6 hu p10)
   let p12:=fun hu=>k304 hu p11
   let p13:=nn (fun hu=>k47 a3 p12 hu)
   let p14:=fun hu=>k302 p13 hu
   let p15:=nn (fun hu=>k56 hu p1 p14)
   let p16:=fun hu=>k271 hu p15
   let p17:=fun hu=>k274 hu p11
   let p18:=nn (fun hu=>k36 p16 p17 hu)
   let p19:=fun hu=>k176 hu p18
   let p20:=nn (fun hu=>k16 hu p0 p19)
   let p21:=fun hu=>k177 p20 hu
   let p22:=fun hu=>k270 p18 hu
   let p23:=nn (fun hu=>k40 a7 hu p22)
   let p24:=fun hu=>k285 p23 hu
   let p25:=fun hu=>k419 hu a0 a4 a8
   k42 p21 p24 p25
  have k422:c 25 = 0 → c 10 ≠ 2 → c 43 ≠ 0 → c 27 ≠ 0 → c 39 ≠ 0 → c 44 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=fun hu=>k397 hu
   let p2:=nn (fun hu=>k66 p0 p1 hu)
   let p3:=fun hu=>k318 hu p2
   let p4:=nn (fun hu=>k408 p3 a1 hu a4 a6)
   let p5:=fun hu=>k325 p4 hu
   let p6:=nn (fun hu=>k70 a2 p5 hu)
   let p7:=fun hu=>k361 p6 hu
   let p8:=nn (fun hu=>k72 a5 hu p7)
   let p9:=fun hu=>k274 hu p8
   let p10:=fun hu=>k177 hu a0
   let p11:=fun hu=>k391 hu
   let p12:=nn (fun hu=>k16 p10 p11 hu)
   let p13:=fun hu=>k176 p12 hu
   let p14:=nn (fun hu=>k36 hu p9 p13)
   let p15:=fun hu=>k271 p14 hu
   let p16:=fun hu=>k396 hu
   let p17:=fun hu=>k304 hu p8
   let p18:=nn (fun hu=>k47 a3 p17 hu)
   let p19:=fun hu=>k302 p18 hu
   k56 p15 p16 p19
  have k423:c 25 = 1 → c 10 ≠ 2 → c 43 ≠ 0 → c 27 ≠ 0 → c 39 ≠ 0 → c 44 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k120 hu a0
   let p1:=nn (fun hu=>k6 a7 p0 hu)
   let p2:=fun hu=>k124 p1 hu
   let p3:=nn (fun hu=>k408 p2 a1 hu a4 a7)
   let p4:=fun hu=>k325 p3 hu
   let p5:=nn (fun hu=>k70 a2 p4 hu)
   let p6:=fun hu=>k361 p5 hu
   let p7:=nn (fun hu=>k72 a5 hu p6)
   let p8:=fun hu=>k274 hu p7
   let p9:=fun hu=>k285 hu a0
   let p10:=nn (fun hu=>k40 a6 p9 hu)
   let p11:=fun hu=>k270 hu p10
   let p12:=nn (fun hu=>k36 hu p8 p11)
   let p13:=fun hu=>k271 p12 hu
   let p14:=fun hu=>k396 hu
   let p15:=fun hu=>k304 hu p7
   let p16:=nn (fun hu=>k47 a3 p15 hu)
   let p17:=fun hu=>k302 p16 hu
   k56 p13 p14 p17
  have k424:c 39 ≠ 0 → c 13 ≠ 0 → c 45 ≠ 2 → c 44 ≠ 0 → c 5 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k416 hu a0 a3 a4 a5 a6
   let p1:=nn (fun hu=>k62 a0 p0 hu)
   let p2:=fun hu=>k336 hu p1
   let p3:=fun hu=>k418 hu p2 a1
   let p4:=nn (fun hu=>k74 p3 hu a2)
   let p5:=fun hu=>k236 hu p4
   let p6:=fun hu=>k231 hu p1
   let p7:=nn (fun hu=>k25 hu p5 p6)
   let p8:=fun hu=>k232 p7 hu
   let p9:=fun hu=>k226 p7 hu
   let p10:=fun hu=>k351 p1 hu
   let p11:=fun hu=>k420 hu p8 p9 p10 a3 a4 a5 a6
   let p12:=fun hu=>k323 hu p1
   let p13:=nn (fun hu=>k421 hu p11 p8 p9 p10 p12 a3 a5 a6)
   let p14:=fun hu=>k115 hu p13
   let p15:=fun hu=>k422 hu p11 p8 p9 a0 a3 a6
   let p16:=fun hu=>k423 hu p11 p8 p9 a0 a3 a5 a6
   let p17:=nn (fun hu=>k42 p15 p16 hu)
   let p18:=fun hu=>k121 hu p17
   let p19:=nn (fun hu=>k6 a6 hu p18)
   let p20:=fun hu=>k126 p19 hu
   let p21:=nn (fun hu=>k413 p11 a0 p14 p20 hu p6 a4)
   let p22:=fun hu=>k360 p21 hu
   let p23:=fun hu=>k391 hu
   let p24:=fun hu=>k178 hu p17
   let p25:=nn (fun hu=>k16 hu p23 p24)
   let p26:=fun hu=>k175 p25 hu
   let p27:=fun hu=>k286 hu p17
   let p28:=nn (fun hu=>k40 a5 hu p27)
   let p29:=fun hu=>k269 hu p28
   let p30:=nn (fun hu=>k36 p26 p29 hu)
   let p31:=fun hu=>k275 p30 hu
   k72 a3 p22 p31
  have k425:c 27 = 2 → c 15 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k392 hu
   let p1:=fun hu=>k258 hu a0
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k259 p2 hu
   let p4:=fun hu=>k228 hu a0
   let p5:=nn (fun hu=>k25 a1 hu p4)
   let p6:=fun hu=>k236 p5 hu
   k74 p3 p6 a2
  have k426:c 25 = 2 → c 21 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k178 hu a0
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k175 p2 hu
   let p4:=fun hu=>k286 hu a0
   let p5:=nn (fun hu=>k40 a2 hu p4)
   let p6:=fun hu=>k269 hu p5
   k36 p3 p6 a1
  have k427:c 40 = 2 → c 25 ≠ 2 → c 37 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k6 a3 hu p0)
   let p2:=fun hu=>k123 p1 hu
   let p3:=fun hu=>k120 p1 hu
   let p4:=nn (fun hu=>k42 hu p3 a1)
   let p5:=fun hu=>k290 p4 hu
   let p6:=fun hu=>k397 hu
   let p7:=nn (fun hu=>k66 p5 p6 hu)
   let p8:=fun hu=>k318 hu p7
   let p9:=nn (fun hu=>k50 hu p2 p8)
   let p10:=fun hu=>k107 hu p9
   let p11:=fun hu=>k118 hu a0
   let p12:=nn (fun hu=>k5 p10 hu p11)
   let p13:=fun hu=>k114 p12 hu
   let p14:=fun hu=>k158 hu p9
   let p15:=fun hu=>k390 hu
   let p16:=nn (fun hu=>k12 p14 p15 hu)
   let p17:=fun hu=>k161 p16 hu
   k60 a2 p13 p17
  have k428:c 35 ≠ 2 → c 35 ≠ 0 → c 13 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k418 hu a0 a2
   let p1:=nn (fun hu=>k57 a1 hu a0)
   let p2:=fun hu=>k338 p1 hu
   k74 p0 p2 a3
  have k429:c 21 = 2 → c 27 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k272 a0 hu
   let p2:=nn (fun hu=>k56 hu p0 p1)
   let p3:=fun hu=>k301 hu p2
   let p4:=fun hu=>k275 a0 hu
   let p5:=nn (fun hu=>k72 a2 hu p4)
   let p6:=fun hu=>k304 hu p5
   k47 p3 p6 a1
  have k430:c 13 ≠ 0 → c 44 ≠ 0 → c 5 ≠ 0 → c 24 ≠ 0 → c 16 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k414 hu a1 a2 a3 a4 a5
   let p1:=nn (fun hu=>k424 hu a0 p0 a1 a2 a3 a5)
   let p2:=fun hu=>k321 hu p1
   let p3:=fun hu=>k349 p1 hu
   let p4:=fun hu=>k334 hu p1
   let p5:=nn (fun hu=>k428 hu p4 a0 p0)
   let p6:=fun hu=>k243 hu p5
   let p7:=nn (fun hu=>k28 a4 hu p6)
   let p8:=fun hu=>k245 p7 hu
   let p9:=nn (fun hu=>k64 p3 p8 hu)
   let p10:=fun hu=>k229 hu p1
   let p11:=fun hu=>k425 hu p10 p0
   let p12:=fun hu=>k429 hu p11 a1
   let p13:=fun hu=>k426 hu p12 a3
   let p14:=nn (fun hu=>k427 p9 p13 hu a5)
   let p15:=fun hu=>k113 hu p14
   let p16:=fun hu=>k118 hu p9
   let p17:=nn (fun hu=>k5 p15 hu p16)
   let p18:=fun hu=>k111 p17 hu
   let p19:=nn (fun hu=>k406 p14 hu)
   let p20:=fun hu=>k184 p19 hu
   k52 p2 p18 p20
  have k431:c 55 = 2 → c 56 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k372 hu a1
   let p2:=fun hu=>k370 hu a0
   let p3:=nn (fun hu=>k77 hu p1 p2)
   let p4:=fun hu=>k362 hu p3
   let p5:=fun hu=>k143 hu p3
   let p6:=fun hu=>k103 hu a1
   let p7:=fun hu=>k101 hu a0
   let p8:=nn (fun hu=>k2 hu p6 p7)
   let p9:=fun hu=>k96 p8 hu
   let p10:=fun hu=>k93 p8 hu
   let p11:=fun hu=>k90 p8 hu
   let p12:=nn (fun hu=>k430 hu p4 p5 p9 p10 p11)
   let p13:=fun hu=>k211 p12 hu
   let p14:=fun hu=>k280 hu a0
   let p15:=nn (fun hu=>k37 p13 hu p14)
   let p16:=fun hu=>k276 p15 hu
   let p17:=fun hu=>k216 p12 hu
   let p18:=fun hu=>k395 hu
   let p19:=nn (fun hu=>k51 p17 p18 hu)
   let p20:=fun hu=>k319 p19 hu
   k78 p0 p16 p20
  have k432:c 39 = 0 → c 25 ≠ 2 → c 40 ≠ 1 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k321 hu a0
   let p1:=fun hu=>k349 a0 hu
   let p2:=nn (fun hu=>k64 p1 a2 hu)
   let p3:=nn (fun hu=>k427 p2 a1 hu a3)
   let p4:=fun hu=>k113 hu p3
   let p5:=fun hu=>k118 hu p2
   let p6:=nn (fun hu=>k5 p4 hu p5)
   let p7:=fun hu=>k111 p6 hu
   let p8:=nn (fun hu=>k406 p3 hu)
   let p9:=fun hu=>k184 p8 hu
   k52 p0 p7 p9
  have k433:c 39 ≠ 0 → c 39 ≠ 2 → c 3 ≠ 0 → c 5 ≠ 0 → c 44 ≠ 0 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k62 a0 hu a1)
   k416 p0 a0 a4 a3 a5 a2
  have k434:c 16 ≠ 0 → c 3 ≠ 0 → c 22 ≠ 1 → c 5 ≠ 0 → c 44 ≠ 0 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k430 hu a4 a3 a5 a0 a1)
   let p1:=fun hu=>k217 p0 hu
   let p2:=fun hu=>k211 p0 hu
   let p3:=nn (fun hu=>k37 p2 a2 hu)
   let p4:=fun hu=>k240 hu p3
   let p5:=nn (fun hu=>k28 a0 hu p4)
   let p6:=fun hu=>k242 p5 hu
   let p7:=nn (fun hu=>k57 p1 p6 hu)
   let p8:=fun hu=>k336 p7 hu
   let p9:=nn (fun hu=>k433 hu p8 a1 a3 a4 a5)
   let p10:=fun hu=>k245 p5 hu
   let p11:=nn (fun hu=>k432 p9 hu p10 a1)
   let p12:=fun hu=>k229 hu p9
   let p13:=fun hu=>k414 hu a4 a3 a5 a0 a1
   let p14:=fun hu=>k425 hu p12 p13
   let p15:=fun hu=>k429 hu p14 a4
   k426 p11 p15 a5
  have k435:c 3 ≠ 0 → c 22 ≠ 1 → c 5 ≠ 0 → c 44 ≠ 0 → c 24 ≠ 0 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k393 hu
   let p1:=nn (fun hu=>k434 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k244 p1 hu
   let p3:=fun hu=>k93 hu p1
   let p4:=nn (fun hu=>k2 p3 a5 hu)
   let p5:=fun hu=>k92 p4 hu
   let p6:=nn (fun hu=>k6 a0 hu p5)
   let p7:=fun hu=>k126 p6 hu
   let p8:=nn (fun hu=>k64 p2 p7 hu)
   let p9:=fun hu=>k351 hu p8
   let p10:=nn (fun hu=>k433 hu p9 a0 a2 a3 a4)
   let p11:=nn (fun hu=>k432 p10 hu p7 a0)
   let p12:=nn (fun hu=>k426 p11 hu a4)
   let p13:=nn (fun hu=>k429 p12 hu a3)
   let p14:=fun hu=>k229 hu p10
   let p15:=nn (fun hu=>k425 p13 p14 hu)
   let p16:=fun hu=>k282 hu p15
   let p17:=nn (fun hu=>k39 hu p0 p16)
   let p18:=fun hu=>k214 hu p17
   let p19:=fun hu=>k241 p1 hu
   let p20:=fun hu=>k339 hu p15
   let p21:=nn (fun hu=>k57 p19 hu p20)
   let p22:=fun hu=>k218 hu p21
   let p23:=fun hu=>k238 p1 hu
   let p24:=nn (fun hu=>k37 p23 a1 hu)
   let p25:=fun hu=>k213 hu p24
   k22 p18 p22 p25
  have k436:c 39 = 0 → c 27 = 2 → c 16 ≠ 2 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 hu a0
   let p1:=fun hu=>k229 hu a0
   let p2:=nn (fun hu=>k425 a1 p1 hu)
   let p3:=fun hu=>k339 hu p2
   let p4:=nn (fun hu=>k57 p0 hu p3)
   let p5:=fun hu=>k242 hu p4
   let p6:=nn (fun hu=>k28 hu p5 a2)
   let p7:=fun hu=>k238 p6 hu
   let p8:=fun hu=>k393 hu
   let p9:=fun hu=>k282 hu p2
   let p10:=nn (fun hu=>k39 hu p8 p9)
   let p11:=fun hu=>k214 hu p10
   let p12:=fun hu=>k218 hu p4
   let p13:=nn (fun hu=>k22 p11 p12 hu)
   let p14:=fun hu=>k213 p13 hu
   k37 p7 a3 p14
  have k437:c 16 = 0 → c 35 ≠ 2 → c 45 ≠ 0 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=nn (fun hu=>k57 p0 hu a1)
   let p2:=fun hu=>k218 hu p1
   let p3:=fun hu=>k238 a0 hu
   let p4:=nn (fun hu=>k37 p3 a3 hu)
   let p5:=fun hu=>k213 hu p4
   let p6:=nn (fun hu=>k22 hu p2 p5)
   let p7:=fun hu=>k214 p6 hu
   let p8:=fun hu=>k393 hu
   let p9:=fun hu=>k338 p1 hu
   let p10:=nn (fun hu=>k74 a2 p9 hu)
   let p11:=fun hu=>k282 hu p10
   k39 p7 p8 p11
  have k438:c 40 ≠ 1 → c 39 ≠ 0 → c 43 ≠ 1 → c 15 ≠ 2 → c 40 ≠ 0 → c 30 ≠ 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k64 a4 a0 hu)
   let p1:=fun hu=>k351 hu p0
   let p2:=nn (fun hu=>k62 a1 hu p1)
   let p3:=fun hu=>k322 hu p2
   let p4:=fun hu=>k118 hu p0
   let p5:=nn (fun hu=>k413 hu a1 p4 a0 a2 a3 a6)
   let p6:=fun hu=>k184 p5 hu
   let p7:=nn (fun hu=>k52 hu p3 p6)
   let p8:=fun hu=>k110 hu p7
   let p9:=nn (fun hu=>k5 p8 hu p4)
   let p10:=fun hu=>k187 p5 hu
   let p11:=fun hu=>k417 hu p8 p10
   let p12:=nn (fun hu=>k50 a5 hu p11)
   k108 p9 p12
  have k439:c 22 ≠ 1 → c 5 ≠ 0 → c 0 ≠ 1 → c 44 ≠ 0 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k435 hu a0 a1 a3 a4 a2)
   let p1:=fun hu=>k119 p0 hu
   let p2:=fun hu=>k90 hu p0
   let p3:=nn (fun hu=>k2 p2 a2 hu)
   let p4:=fun hu=>k98 p3 hu
   let p5:=nn (fun hu=>k40 a4 hu p4)
   let p6:=fun hu=>k285 p5 hu
   let p7:=nn (fun hu=>k42 p1 p6 hu)
   let p8:=nn (fun hu=>k426 p7 hu a4)
   let p9:=nn (fun hu=>k429 p8 hu a3)
   let p10:=fun hu=>k95 p3 hu
   let p11:=fun hu=>k436 hu p9 p10 a0
   let p12:=fun hu=>k275 p8 hu
   let p13:=nn (fun hu=>k72 a3 hu p12)
   let p14:=fun hu=>k360 hu p13
   let p15:=fun hu=>k228 hu p9
   let p16:=fun hu=>k125 p0 hu
   let p17:=fun hu=>k122 p0 hu
   let p18:=nn (fun hu=>k438 hu p11 p14 p15 p16 p17 a1)
   let p19:=fun hu=>k245 hu p18
   let p20:=nn (fun hu=>k28 hu p19 p10)
   let p21:=fun hu=>k350 hu p18
   let p22:=nn (fun hu=>k62 p11 p21 hu)
   let p23:=fun hu=>k336 hu p22
   let p24:=fun hu=>k392 hu
   let p25:=fun hu=>k258 hu p9
   let p26:=nn (fun hu=>k34 hu p24 p25)
   let p27:=fun hu=>k259 p26 hu
   k437 p20 p23 p27 a0
  have k440:c 47 = 0 → c 44 ≠ 0 → c 24 ≠ 0 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 hu a0
   let p1:=fun hu=>k103 hu a3
   let p2:=nn (fun hu=>k439 hu p0 p1 a1 a2)
   let p3:=fun hu=>k368 a0 hu
   let p4:=fun hu=>k431 hu a3
   let p5:=nn (fun hu=>k86 p3 hu p4)
   k279 p2 p5
  have k441:c 11 = 1 → c 42 ≠ 1 → c 53 = 1 → c 12 ≠ 2 → c 26 ≠ 2 → c 28 ≠ 1 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k377 hu a2
   let p1:=fun hu=>k174 hu a6
   let p2:=fun hu=>k404 hu a0 a1 a2 p1
   let p3:=fun hu=>k405 hu a0 a1 a2 a6
   let p4:=nn (fun hu=>k83 p2 hu p3)
   let p5:=fun hu=>k209 hu p4
   let p6:=nn (fun hu=>k21 hu p5 a3)
   let p7:=fun hu=>k205 p6 hu
   let p8:=fun hu=>k198 a0 hu
   let p9:=nn (fun hu=>k76 p7 p8 hu)
   let p10:=fun hu=>k367 p9 hu
   let p11:=nn (fun hu=>k79 hu p0 p10)
   let p12:=fun hu=>k155 hu p11
   let p13:=fun hu=>k150 hu a0
   let p14:=nn (fun hu=>k11 p12 p13 hu)
   let p15:=fun hu=>k296 hu p4
   let p16:=nn (fun hu=>k44 hu p15 a4)
   let p17:=fun hu=>k292 p16 hu
   let p18:=nn (fun hu=>k48 p17 a5 hu)
   let p19:=fun hu=>k308 p18 hu
   let p20:=nn (fun hu=>k67 hu a1 p19)
   let p21:=fun hu=>k340 hu p20
   let p22:=fun hu=>k344 hu a2
   let p23:=nn (fun hu=>k58 p21 p22 hu)
   k154 p14 p23
  have k442:c 42 ≠ 1 → c 53 = 1 → c 12 ≠ 2 → c 52 = 2 → c 56 = 1 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k300 hu a3
   let p1:=fun hu=>k310 hu a1
   let p2:=fun hu=>k441 hu a0 a1 a2 p0 p1 a5
   let p3:=fun hu=>k202 hu a3
   let p4:=nn (fun hu=>k19 hu p2 p3)
   let p5:=fun hu=>k197 p4 hu
   let p6:=fun hu=>k377 hu a1
   let p7:=fun hu=>k398 hu p5 a2 p6
   let p8:=fun hu=>k174 hu a5
   let p9:=nn (fun hu=>k13 p7 hu p8)
   let p10:=fun hu=>k167 p9 hu
   let p11:=fun hu=>k164 p9 hu
   let p12:=nn (fun hu=>k21 hu p11 a2)
   let p13:=fun hu=>k208 p12 hu
   let p14:=fun hu=>k344 hu a1
   let p15:=fun hu=>k332 hu a5
   let p16:=nn (fun hu=>k400 p4 a0 p10 hu p14 a4 p15)
   let p17:=fun hu=>k296 p16 hu
   let p18:=nn (fun hu=>k83 p13 p17 hu)
   let p19:=fun hu=>k255 hu p18
   let p20:=nn (fun hu=>k30 hu p10 p19)
   let p21:=fun hu=>k250 p20 hu
   let p22:=fun hu=>k191 p4 hu
   let p23:=fun hu=>k358 hu p18
   let p24:=nn (fun hu=>k67 hu a0 p23)
   let p25:=fun hu=>k340 hu p24
   let p26:=nn (fun hu=>k58 p25 p14 hu)
   let p27:=fun hu=>k264 hu p26
   let p28:=nn (fun hu=>k35 p22 hu p27)
   let p29:=fun hu=>k266 p28 hu
   let p30:=fun hu=>k194 p4 hu
   let p31:=fun hu=>k247 p20 hu
   let p32:=nn (fun hu=>k53 p31 hu p15)
   let p33:=fun hu=>k328 p32 hu
   let p34:=nn (fun hu=>k61 p30 p33 hu)
   let p35:=fun hu=>k348 p34 hu
   k81 p21 p29 p35
  have k443:c 11 = 0 → c 51 ≠ 1 → c 50 ≠ 1 → c 49 ≠ 1 → c 12 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k194 a0 hu
   let p1:=fun hu=>k197 a0 hu
   let p2:=fun hu=>k398 hu p1 a4 a3
   let p3:=fun hu=>k174 hu a5
   let p4:=nn (fun hu=>k13 p2 hu p3)
   let p5:=fun hu=>k167 p4 hu
   let p6:=fun hu=>k164 p4 hu
   let p7:=nn (fun hu=>k21 hu p6 a4)
   let p8:=fun hu=>k208 p7 hu
   let p9:=nn (fun hu=>k83 p8 a1 hu)
   let p10:=fun hu=>k255 hu p9
   let p11:=nn (fun hu=>k30 hu p5 p10)
   let p12:=fun hu=>k247 p11 hu
   let p13:=fun hu=>k332 hu a5
   let p14:=nn (fun hu=>k53 p12 hu p13)
   let p15:=fun hu=>k328 p14 hu
   let p16:=fun hu=>k250 p11 hu
   let p17:=nn (fun hu=>k81 p16 a2 hu)
   let p18:=fun hu=>k348 hu p17
   k61 p0 p15 p18
  have k444:c 46 ≠ 0 → c 17 ≠ 2 → c 46 ≠ 1 → c 20 ≠ 1 → c 6 ≠ 1 → c 50 ≠ 1 → c 49 ≠ 1 → c 36 ≠ 1 → c 12 ≠ 2 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k76 a0 a2 hu)
   let p1:=fun hu=>k367 p0 hu
   let p2:=nn (fun hu=>k79 hu a6 p1)
   let p3:=fun hu=>k155 hu p2
   let p4:=nn (fun hu=>k11 p3 a4 hu)
   let p5:=fun hu=>k154 p4 hu
   let p6:=nn (fun hu=>k58 hu a7 p5)
   let p7:=fun hu=>k262 hu p6
   let p8:=fun hu=>k398 hu a0 a8 a6
   let p9:=nn (fun hu=>k13 p8 hu a9)
   let p10:=fun hu=>k167 p9 hu
   let p11:=nn (fun hu=>k30 hu p10 a1)
   let p12:=fun hu=>k250 p11 hu
   let p13:=nn (fun hu=>k81 p12 a5 hu)
   let p14:=fun hu=>k267 hu p13
   k35 p7 a3 p14
  have k445:c 17 ≠ 2 → c 46 ≠ 1 → c 38 ≠ 1 → c 20 ≠ 1 → c 6 ≠ 1 → c 50 ≠ 1 → c 49 ≠ 1 → c 36 ≠ 1 → c 12 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k174 hu a9
   let p1:=nn (fun hu=>k444 hu a0 a1 a3 a4 a5 a6 a7 a8 p0)
   let p2:=fun hu=>k205 hu p1
   let p3:=nn (fun hu=>k21 p2 hu a8)
   let p4:=fun hu=>k164 hu p3
   let p5:=nn (fun hu=>k13 hu p4 p0)
   let p6:=fun hu=>k166 p5 hu
   let p7:=nn (fun hu=>k30 p6 hu a0)
   let p8:=fun hu=>k248 p7 hu
   let p9:=fun hu=>k332 hu a9
   let p10:=nn (fun hu=>k53 hu p8 p9)
   let p11:=fun hu=>k327 p10 hu
   let p12:=nn (fun hu=>k61 p11 a2 hu)
   let p13:=fun hu=>k365 p1 hu
   let p14:=nn (fun hu=>k79 p13 a6 hu)
   let p15:=fun hu=>k157 hu p14
   let p16:=nn (fun hu=>k11 hu a4 p15)
   let p17:=fun hu=>k152 p16 hu
   let p18:=nn (fun hu=>k58 p17 a7 hu)
   let p19:=fun hu=>k264 hu p18
   let p20:=nn (fun hu=>k35 hu a3 p19)
   let p21:=fun hu=>k265 p20 hu
   let p22:=nn (fun hu=>k81 p21 a5 hu)
   k348 p12 p22
  have k446:c 53 = 1 → c 12 ≠ 2 → c 52 = 2 → c 56 = 1 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k344 hu a0
   let p1:=nn (fun hu=>k442 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k354 p1 hu
   let p3:=fun hu=>k357 p1 hu
   let p4:=fun hu=>k377 hu a0
   let p5:=fun hu=>k443 hu p3 p2 p4 a1 a4
   let p6:=fun hu=>k202 hu a2
   let p7:=nn (fun hu=>k19 p5 hu p6)
   let p8:=fun hu=>k198 p7 hu
   let p9:=fun hu=>k195 p7 hu
   let p10:=fun hu=>k192 p7 hu
   let p11:=fun hu=>k150 hu p7
   let p12:=nn (fun hu=>k445 hu p8 p9 p10 p11 p2 p4 p0 a1 a4)
   let p13:=fun hu=>k252 p12 hu
   let p14:=nn (fun hu=>k81 hu p2 p13)
   let p15:=fun hu=>k265 hu p14
   let p16:=nn (fun hu=>k35 p15 p10 hu)
   let p17:=fun hu=>k264 p16 hu
   let p18:=nn (fun hu=>k58 hu p0 p17)
   let p19:=fun hu=>k152 hu p18
   let p20:=nn (fun hu=>k11 p19 p11 hu)
   let p21:=fun hu=>k255 p12 hu
   let p22:=nn (fun hu=>k83 hu p3 p21)
   let p23:=fun hu=>k208 hu p22
   let p24:=nn (fun hu=>k21 p23 hu a1)
   let p25:=fun hu=>k164 hu p24
   let p26:=fun hu=>k174 hu a4
   let p27:=nn (fun hu=>k13 hu p25 p26)
   let p28:=fun hu=>k169 p27 hu
   let p29:=nn (fun hu=>k79 p28 p4 hu)
   k157 p20 p29
  have k447:c 49 ≠ 1 → c 46 ≠ 1 → c 20 ≠ 2 → c 51 ≠ 1 → c 50 ≠ 1 → c 36 ≠ 1 → c 12 ≠ 2 → c 11 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k443 hu a3 a4 a0 a6 a8
   let p1:=nn (fun hu=>k19 p0 hu a7)
   let p2:=fun hu=>k192 p1 hu
   let p3:=nn (fun hu=>k35 hu p2 a2)
   let p4:=fun hu=>k265 p3 hu
   let p5:=fun hu=>k195 p1 hu
   let p6:=fun hu=>k150 hu p1
   let p7:=nn (fun hu=>k445 hu a1 p5 p2 p6 a4 a0 a5 a6 a8)
   let p8:=fun hu=>k252 p7 hu
   k81 p4 a4 p8
  have k448:c 51 = 0 → c 20 ≠ 2 → c 6 ≠ 2 → c 51 ≠ 1 → c 50 ≠ 1 → c 36 ≠ 1 → c 12 ≠ 2 → c 11 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k208 hu a0
   let p1:=nn (fun hu=>k21 p0 hu a6)
   let p2:=fun hu=>k206 p1 hu
   let p3:=nn (fun hu=>k447 hu p2 a1 a3 a4 a5 a6 a7 a8)
   let p4:=fun hu=>k156 hu p3
   let p5:=nn (fun hu=>k11 hu p4 a2)
   let p6:=fun hu=>k149 p5 hu
   let p7:=nn (fun hu=>k19 p6 hu a7)
   let p8:=fun hu=>k195 p7 hu
   let p9:=fun hu=>k192 p7 hu
   let p10:=nn (fun hu=>k35 hu p9 a1)
   let p11:=fun hu=>k265 p10 hu
   let p12:=nn (fun hu=>k81 p11 a4 hu)
   let p13:=fun hu=>k348 hu p12
   let p14:=nn (fun hu=>k61 hu p8 p13)
   let p15:=fun hu=>k327 hu p14
   let p16:=fun hu=>k253 hu a0
   let p17:=fun hu=>k252 hu p12
   let p18:=nn (fun hu=>k30 p16 hu p17)
   let p19:=fun hu=>k248 p18 hu
   let p20:=fun hu=>k332 hu a8
   k53 p15 p19 p20
  have k449:c 49 = 1 → c 17 ≠ 2 → c 20 ≠ 2 → c 6 ≠ 2 → c 50 ≠ 1 → c 11 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k170 hu a0
   let p1:=fun hu=>k174 hu a6
   let p2:=nn (fun hu=>k13 hu p0 p1)
   let p3:=fun hu=>k166 p2 hu
   let p4:=nn (fun hu=>k30 p3 hu a1)
   let p5:=fun hu=>k248 p4 hu
   let p6:=fun hu=>k332 hu a6
   let p7:=nn (fun hu=>k53 hu p5 p6)
   let p8:=fun hu=>k327 p7 hu
   let p9:=fun hu=>k156 hu a0
   let p10:=nn (fun hu=>k11 hu p9 a3)
   let p11:=fun hu=>k149 p10 hu
   let p12:=nn (fun hu=>k19 p11 hu a5)
   let p13:=fun hu=>k195 p12 hu
   let p14:=nn (fun hu=>k61 p8 p13 hu)
   let p15:=fun hu=>k192 p12 hu
   let p16:=nn (fun hu=>k35 hu p15 a2)
   let p17:=fun hu=>k265 p16 hu
   let p18:=nn (fun hu=>k81 p17 a4 hu)
   k348 p14 p18
  have k450:c 20 ≠ 2 → c 6 ≠ 2 → c 57 = 2 → c 51 ≠ 1 → c 50 ≠ 1 → c 36 ≠ 1 → c 12 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k448 hu a0 a1 a3 a4 a5 a6 a7 a2
   let p1:=nn (fun hu=>k83 p0 a3 hu)
   let p2:=fun hu=>k255 hu p1
   let p3:=fun hu=>k449 hu p2 a0 a1 a4 a7 a2
   let p4:=fun hu=>k443 hu a3 a4 p3 a6 a2
   let p5:=nn (fun hu=>k19 p4 hu a7)
   let p6:=nn (fun hu=>k447 p3 hu a0 a3 a4 a5 a6 a7 a2)
   k198 p5 p6
  have k451:c 42 = 1 → c 36 ≠ 0 → c 12 ≠ 2 → c 11 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k341 hu a0
   let p1:=nn (fun hu=>k58 a1 p0 hu)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k154 hu p1
   let p4:=fun hu=>k357 a0 hu
   let p5:=fun hu=>k354 a0 hu
   k450 p2 p3 a4 p4 p5 p0 a2 a3
  have k452:c 36 ≠ 1 → c 46 ≠ 2 → c 6 ≠ 2 → c 20 ≠ 2 → c 50 ≠ 1 → c 42 ≠ 1 → c 12 ≠ 2 → c 11 ≠ 2 → c 56 = 1 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k450 a3 a2 a9 hu a4 a0 a6 a7)
   let p1:=fun hu=>k209 hu p0
   let p2:=nn (fun hu=>k21 hu p1 a6)
   let p3:=fun hu=>k205 p2 hu
   let p4:=fun hu=>k254 hu p0
   let p5:=fun hu=>k296 hu p0
   let p6:=fun hu=>k332 hu a9
   let p7:=fun hu=>k400 hu a5 p4 p5 a0 a8 p6
   let p8:=nn (fun hu=>k19 p7 hu a7)
   let p9:=fun hu=>k198 p8 hu
   k76 p3 p9 a1
  have k453:c 6 ≠ 2 → c 38 ≠ 2 → c 20 ≠ 2 → c 17 ≠ 2 → c 50 ≠ 1 → c 42 ≠ 1 → c 49 ≠ 0 → c 12 ≠ 2 → c 11 ≠ 2 → c 56 = 1 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k449 hu a3 a2 a0 a4 a8 a10
   let p1:=nn (fun hu=>k79 a6 p0 hu)
   let p2:=fun hu=>k367 hu p1
   let p3:=nn (fun hu=>k452 hu p2 a0 a2 a4 a5 a7 a8 a9 a10)
   let p4:=fun hu=>k153 hu p3
   let p5:=nn (fun hu=>k11 hu p4 a0)
   let p6:=fun hu=>k149 p5 hu
   let p7:=nn (fun hu=>k19 p6 hu a8)
   let p8:=fun hu=>k198 p7 hu
   let p9:=nn (fun hu=>k76 hu p8 p2)
   let p10:=fun hu=>k205 hu p9
   let p11:=nn (fun hu=>k21 p10 hu a7)
   let p12:=fun hu=>k164 hu p11
   let p13:=fun hu=>k174 hu a10
   let p14:=nn (fun hu=>k13 hu p12 p13)
   let p15:=fun hu=>k195 p7 hu
   let p16:=nn (fun hu=>k61 hu p15 a1)
   let p17:=fun hu=>k327 hu p16
   let p18:=fun hu=>k332 hu a10
   let p19:=nn (fun hu=>k53 p17 hu p18)
   let p20:=fun hu=>k248 hu p19
   let p21:=nn (fun hu=>k30 hu p20 a3)
   k166 p14 p21
  have k454:c 50 ≠ 1 → c 50 ≠ 0 → c 49 ≠ 0 → c 36 ≠ 0 → c 12 ≠ 2 → c 11 ≠ 2 → c 56 = 1 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k81 a1 a0 hu)
   let p1:=fun hu=>k348 hu p0
   let p2:=fun hu=>k267 hu p0
   let p3:=fun hu=>k252 hu p0
   let p4:=fun hu=>k451 hu a3 a4 a5 a7
   let p5:=nn (fun hu=>k453 hu p1 p2 p3 a0 p4 a2 a4 a5 a6 a7)
   let p6:=fun hu=>k157 p5 hu
   let p7:=nn (fun hu=>k79 a2 hu p6)
   let p8:=fun hu=>k170 hu p7
   let p9:=fun hu=>k174 hu a7
   let p10:=nn (fun hu=>k13 hu p8 p9)
   let p11:=fun hu=>k166 p10 hu
   let p12:=nn (fun hu=>k30 p11 hu p3)
   let p13:=fun hu=>k248 p12 hu
   let p14:=fun hu=>k332 hu a7
   let p15:=nn (fun hu=>k53 hu p13 p14)
   let p16:=fun hu=>k154 p5 hu
   let p17:=nn (fun hu=>k58 a3 hu p16)
   let p18:=fun hu=>k263 hu p17
   let p19:=nn (fun hu=>k35 hu p18 p2)
   let p20:=fun hu=>k191 hu p19
   let p21:=nn (fun hu=>k19 p20 hu a5)
   let p22:=fun hu=>k195 p21 hu
   let p23:=nn (fun hu=>k61 hu p22 p1)
   k327 p15 p23
  have k455:c 8 = 0 → c 17 ≠ 1 → c 51 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=nn (fun hu=>k21 p0 hu a3)
   let p2:=fun hu=>k209 p1 hu
   let p3:=fun hu=>k166 a0 hu
   let p4:=nn (fun hu=>k30 p3 a1 hu)
   let p5:=fun hu=>k255 p4 hu
   k83 a2 p2 p5
  have k456:c 12 ≠ 2 → c 52 = 2 → c 56 = 1 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k446 hu a0 a1 a2 a3
   let p1:=fun hu=>k384 hu a3
   let p2:=nn (fun hu=>k85 hu p0 p1)
   let p3:=fun hu=>k343 hu p2
   let p4:=fun hu=>k202 hu a1
   let p5:=fun hu=>k451 hu p3 a0 p4 a3
   let p6:=fun hu=>k309 hu p2
   let p7:=fun hu=>k313 hu a2
   let p8:=nn (fun hu=>k48 p6 p7 hu)
   let p9:=fun hu=>k308 p8 hu
   let p10:=nn (fun hu=>k67 hu p5 p9)
   let p11:=fun hu=>k353 p10 hu
   let p12:=fun hu=>k376 hu p2
   let p13:=nn (fun hu=>k454 hu p11 p12 p3 a0 p4 a2 a3)
   let p14:=fun hu=>k251 hu p13
   let p15:=fun hu=>k356 p10 hu
   let p16:=fun hu=>k455 hu p14 p15 a0
   let p17:=fun hu=>k174 hu a3
   let p18:=nn (fun hu=>k13 p16 hu p17)
   let p19:=fun hu=>k164 p18 hu
   let p20:=nn (fun hu=>k21 hu p19 a0)
   let p21:=fun hu=>k205 p20 hu
   let p22:=fun hu=>k170 p18 hu
   let p23:=nn (fun hu=>k79 p12 p22 hu)
   let p24:=fun hu=>k367 hu p23
   let p25:=nn (fun hu=>k76 p21 hu p24)
   let p26:=fun hu=>k198 hu p25
   let p27:=nn (fun hu=>k19 hu p26 p4)
   let p28:=fun hu=>k149 hu p27
   let p29:=fun hu=>k157 hu p23
   let p30:=nn (fun hu=>k11 p28 hu p29)
   let p31:=fun hu=>k153 p30 hu
   let p32:=fun hu=>k191 p27 hu
   let p33:=fun hu=>k266 hu p13
   let p34:=nn (fun hu=>k35 p32 p33 hu)
   let p35:=fun hu=>k264 p34 hu
   k58 p3 p31 p35
  have k457:c 16 = 0 → c 30 ≠ 0 → c 45 ≠ 0 → c 39 ≠ 0 → c 37 ≠ 2 → c 32 ≠ 2 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k437 a0 hu a2 a6)
   let p1:=fun hu=>k336 p0 hu
   let p2:=nn (fun hu=>k62 a3 hu p1)
   let p3:=fun hu=>k322 hu p2
   let p4:=nn (fun hu=>k52 hu p3 a5)
   let p5:=fun hu=>k110 hu p4
   let p6:=fun hu=>k244 a0 hu
   let p7:=fun hu=>k350 p2 hu
   let p8:=nn (fun hu=>k64 p6 p7 hu)
   let p9:=fun hu=>k118 hu p8
   let p10:=nn (fun hu=>k5 p5 hu p9)
   let p11:=fun hu=>k417 hu p5 a4
   let p12:=nn (fun hu=>k50 a1 hu p11)
   k108 p10 p12
  have k458:c 16 = 2 → c 25 = 2 → c 37 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k95 hu a0
   let p1:=nn (fun hu=>k2 hu a3 p0)
   let p2:=fun hu=>k246 a0 hu
   let p3:=nn (fun hu=>k419 a1 a2 p2 hu)
   k90 p1 p3
  have k459:c 40 ≠ 2 → c 40 ≠ 1 → c 25 = 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k64 hu a1 a0)
   let p1:=fun hu=>k125 hu p0
   k419 a2 a3 a0 p1
  have k460:c 27 = 2 → c 39 ≠ 0 → c 37 ≠ 2 → c 32 ≠ 2 → c 22 ≠ 1 → c 24 = 1 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k397 hu
   let p1:=fun hu=>k391 hu
   let p2:=fun hu=>k396 hu
   let p3:=fun hu=>k302 a0 hu
   let p4:=nn (fun hu=>k56 hu p2 p3)
   let p5:=fun hu=>k271 hu p4
   let p6:=fun hu=>k269 hu a5
   let p7:=nn (fun hu=>k36 p5 p6 hu)
   let p8:=fun hu=>k176 hu p7
   let p9:=nn (fun hu=>k16 hu p1 p8)
   let p10:=fun hu=>k177 p9 hu
   let p11:=fun hu=>k285 a5 hu
   let p12:=nn (fun hu=>k42 p10 p11 hu)
   let p13:=fun hu=>k291 p12 hu
   let p14:=nn (fun hu=>k66 hu p0 p13)
   let p15:=fun hu=>k317 hu p14
   let p16:=fun hu=>k392 hu
   let p17:=fun hu=>k258 hu a0
   let p18:=nn (fun hu=>k34 hu p16 p17)
   let p19:=fun hu=>k259 p18 hu
   let p20:=fun hu=>k457 hu p15 p19 a1 a2 a3 a4
   let p21:=fun hu=>k458 hu p12 a2 a6
   let p22:=nn (fun hu=>k28 p20 hu p21)
   let p23:=fun hu=>k245 p22 hu
   let p24:=nn (fun hu=>k459 hu p23 p12 a2)
   let p25:=fun hu=>k351 hu p24
   let p26:=nn (fun hu=>k62 a1 hu p25)
   let p27:=fun hu=>k322 hu p26
   let p28:=nn (fun hu=>k52 hu p27 a3)
   let p29:=fun hu=>k110 hu p28
   let p30:=fun hu=>k118 hu p24
   let p31:=nn (fun hu=>k5 p29 hu p30)
   let p32:=fun hu=>k417 hu p29 a2
   let p33:=nn (fun hu=>k50 p15 hu p32)
   k108 p31 p33
  have k461:c 39 ≠ 0 → c 37 ≠ 2 → c 32 ≠ 2 → c 15 ≠ 2 → c 22 ≠ 1 → c 27 ≠ 1 → c 24 = 1 → c 44 ≠ 0 → c 24 ≠ 0 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k285 a6 hu
   let p1:=fun hu=>k460 hu a0 a1 a2 a4 a6 a9
   let p2:=fun hu=>k429 hu p1 a7
   let p3:=fun hu=>k426 hu p2 a8
   let p4:=nn (fun hu=>k42 hu p0 p3)
   let p5:=fun hu=>k119 hu p4
   let p6:=nn (fun hu=>k47 hu a5 p1)
   let p7:=fun hu=>k226 hu p6
   let p8:=nn (fun hu=>k25 p7 hu a3)
   let p9:=fun hu=>k236 p8 hu
   let p10:=fun hu=>k257 hu p6
   let p11:=fun hu=>k392 hu
   let p12:=nn (fun hu=>k34 p10 p11 hu)
   let p13:=fun hu=>k260 p12 hu
   let p14:=nn (fun hu=>k74 hu p9 p13)
   let p15:=fun hu=>k337 hu p14
   let p16:=fun hu=>k230 p8 hu
   let p17:=nn (fun hu=>k62 a0 p16 hu)
   let p18:=fun hu=>k336 hu p17
   let p19:=nn (fun hu=>k57 p15 hu p18)
   let p20:=fun hu=>k242 hu p19
   let p21:=nn (fun hu=>k418 p14 p18 hu)
   let p22:=fun hu=>k211 p21 hu
   let p23:=nn (fun hu=>k37 p22 a4 hu)
   let p24:=fun hu=>k240 hu p23
   let p25:=nn (fun hu=>k28 hu p20 p24)
   let p26:=fun hu=>k244 p25 hu
   let p27:=fun hu=>k351 p17 hu
   let p28:=nn (fun hu=>k64 p26 hu p27)
   let p29:=fun hu=>k126 hu p28
   let p30:=fun hu=>k93 hu p25
   let p31:=nn (fun hu=>k2 p30 a9 hu)
   let p32:=fun hu=>k92 p31 hu
   k6 p5 p29 p32
  have k462:c 25 = 0 → c 3 ≠ 1 → c 16 ≠ 1 → c 35 ≠ 0 → c 22 ≠ 1 → c 27 ≠ 1 → c 21 ≠ 1 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k177 hu a0
   let p1:=fun hu=>k391 hu
   let p2:=nn (fun hu=>k16 p0 p1 hu)
   let p3:=fun hu=>k176 p2 hu
   let p4:=nn (fun hu=>k36 hu a6 p3)
   let p5:=fun hu=>k271 p4 hu
   let p6:=fun hu=>k396 hu
   let p7:=nn (fun hu=>k56 p5 p6 hu)
   let p8:=fun hu=>k302 hu p7
   let p9:=nn (fun hu=>k47 hu a5 p8)
   let p10:=fun hu=>k257 hu p9
   let p11:=fun hu=>k392 hu
   let p12:=nn (fun hu=>k34 p10 p11 hu)
   let p13:=fun hu=>k119 hu a0
   let p14:=nn (fun hu=>k6 p13 a1 hu)
   let p15:=fun hu=>k92 hu p14
   let p16:=nn (fun hu=>k2 hu a7 p15)
   let p17:=fun hu=>k93 p16 hu
   let p18:=nn (fun hu=>k28 p17 a2 hu)
   let p19:=fun hu=>k243 p18 hu
   let p20:=fun hu=>k240 p18 hu
   let p21:=nn (fun hu=>k37 hu a4 p20)
   let p22:=fun hu=>k211 hu p21
   let p23:=nn (fun hu=>k428 p19 a3 p22 hu)
   k260 p12 p23
  have k463:c 25 = 2 → c 39 = 0 → c 37 ≠ 2 → c 22 ≠ 1 → c 44 ≠ 0 → c 24 ≠ 0 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k426 a0 hu a5)
   let p1:=nn (fun hu=>k429 p0 hu a4)
   let p2:=nn (fun hu=>k436 a1 p1 hu a3)
   k458 p2 a0 a2 a6
  have k464:c 37 ≠ 2 → c 32 ≠ 2 → c 15 ≠ 2 → c 22 ≠ 1 → c 27 ≠ 1 → c 24 = 1 → c 44 ≠ 0 → c 24 ≠ 0 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k285 a5 hu
   let p1:=nn (fun hu=>k461 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p2:=fun hu=>k463 hu p1 a0 a3 a6 a7 a8
   let p3:=nn (fun hu=>k42 hu p0 p2)
   let p4:=fun hu=>k119 hu p3
   let p5:=nn (fun hu=>k432 p1 p2 hu p4)
   let p6:=fun hu=>k126 hu p5
   let p7:=fun hu=>k245 hu p5
   let p8:=fun hu=>k334 hu p1
   let p9:=fun hu=>k269 hu a5
   k462 p3 p6 p7 p8 a3 a4 p9 a8
  have k465:c 32 = 0 → c 2 ≠ 2 → c 39 ≠ 1 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 hu a0
   let p1:=nn (fun hu=>k5 p0 hu a1)
   let p2:=fun hu=>k117 p1 hu
   let p3:=fun hu=>k321 a0 hu
   let p4:=nn (fun hu=>k62 p3 a2 hu)
   let p5:=fun hu=>k351 p4 hu
   k64 a3 p2 p5
  have k466:c 32 = 2 → c 15 ≠ 2 → c 39 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k323 a0 hu
   let p1:=nn (fun hu=>k62 hu a2 p0)
   let p2:=fun hu=>k229 hu p1
   let p3:=fun hu=>k326 a0 hu
   let p4:=nn (fun hu=>k70 a3 hu p3)
   let p5:=fun hu=>k233 hu p4
   k25 p2 p5 a1
  have k467:c 57 = 2 → c 8 ≠ 0 → c 12 ≠ 2 → c 52 = 1 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k201 hu a3
   let p1:=fun hu=>k299 hu a3
   let p2:=fun hu=>k403 a3 hu a4 a0
   let p3:=fun hu=>k384 hu a0
   let p4:=nn (fun hu=>k85 hu p2 p3)
   let p5:=fun hu=>k309 hu p4
   let p6:=fun hu=>k313 hu a4
   let p7:=nn (fun hu=>k48 p5 p6 hu)
   let p8:=fun hu=>k294 hu p7
   let p9:=nn (fun hu=>k44 hu p1 p8)
   let p10:=fun hu=>k131 hu p9
   let p11:=fun hu=>k135 hu a4
   let p12:=nn (fun hu=>k7 p10 p11 hu)
   let p13:=fun hu=>k130 p12 hu
   let p14:=nn (fun hu=>k19 hu p0 p13)
   let p15:=fun hu=>k149 hu p14
   let p16:=fun hu=>k376 hu p4
   let p17:=fun hu=>k174 hu a0
   let p18:=nn (fun hu=>k13 a1 hu p17)
   let p19:=fun hu=>k170 p18 hu
   let p20:=nn (fun hu=>k79 p16 p19 hu)
   let p21:=fun hu=>k157 hu p20
   let p22:=nn (fun hu=>k11 p15 hu p21)
   let p23:=fun hu=>k343 hu p4
   let p24:=fun hu=>k451 hu p23 a2 p13 a0
   let p25:=fun hu=>k167 p18 hu
   let p26:=fun hu=>k332 hu a0
   let p27:=nn (fun hu=>k400 p14 p24 p25 p1 hu a4 p26)
   k153 p22 p27
  have k468:c 11 = 0 → c 17 ≠ 1 → c 53 ≠ 0 → c 33 ≠ 0 → c 51 ≠ 0 → c 26 ≠ 1 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k128 hu a0
   let p1:=fun hu=>k135 hu a6
   let p2:=nn (fun hu=>k7 p0 p1 hu)
   let p3:=fun hu=>k133 p2 hu
   let p4:=nn (fun hu=>k44 hu a5 p3)
   let p5:=fun hu=>k292 p4 hu
   let p6:=fun hu=>k313 hu a6
   let p7:=nn (fun hu=>k48 p5 p6 hu)
   let p8:=fun hu=>k311 p7 hu
   let p9:=nn (fun hu=>k85 a2 hu p8)
   let p10:=fun hu=>k344 hu p9
   let p11:=fun hu=>k188 a0 hu
   let p12:=fun hu=>k224 hu a6
   let p13:=nn (fun hu=>k23 p11 p12 hu)
   let p14:=fun hu=>k222 p13 hu
   let p15:=nn (fun hu=>k400 a0 hu a1 a5 p10 a6 p14)
   let p16:=fun hu=>k354 p15 hu
   let p17:=fun hu=>k194 a0 hu
   let p18:=nn (fun hu=>k53 a3 hu p14)
   let p19:=fun hu=>k328 p18 hu
   let p20:=nn (fun hu=>k61 p17 p19 hu)
   let p21:=fun hu=>k348 p20 hu
   let p22:=nn (fun hu=>k81 hu p16 p21)
   let p23:=fun hu=>k250 hu p22
   let p24:=fun hu=>k357 p15 hu
   let p25:=nn (fun hu=>k83 a4 p24 hu)
   let p26:=fun hu=>k255 hu p25
   k30 p23 a1 p26
  have k469:c 36 ≠ 1 → c 50 ≠ 2 → c 11 = 2 → c 17 ≠ 1 → c 26 ≠ 1 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k135 hu a5
   let p1:=fun hu=>k130 hu a2
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k131 p2 hu
   let p4:=nn (fun hu=>k44 p3 a4 hu)
   let p5:=fun hu=>k297 p4 hu
   let p6:=nn (fun hu=>k402 a2 p5 a4 a0 a5 hu)
   let p7:=fun hu=>k249 hu p6
   let p8:=nn (fun hu=>k30 hu a3 p7)
   let p9:=fun hu=>k313 hu a5
   let p10:=fun hu=>k294 p4 hu
   let p11:=nn (fun hu=>k48 hu p9 p10)
   let p12:=fun hu=>k306 p11 hu
   let p13:=fun hu=>k193 a2 hu
   let p14:=fun hu=>k401 hu p12 p13 a0
   let p15:=nn (fun hu=>k81 hu p14 a1)
   k250 p8 p15
  have k470:c 17 ≠ 1 → c 53 ≠ 0 → c 33 ≠ 0 → c 51 ≠ 0 → c 46 ≠ 0 → c 52 = 1 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k313 hu a6
   let p1:=fun hu=>k135 hu a6
   let p2:=fun hu=>k299 hu a5
   let p3:=fun hu=>k468 hu a0 a1 a2 a3 p2 a6
   let p4:=fun hu=>k201 hu a5
   let p5:=nn (fun hu=>k19 p3 p4 hu)
   let p6:=fun hu=>k130 hu p5
   let p7:=nn (fun hu=>k7 hu p1 p6)
   let p8:=fun hu=>k131 p7 hu
   let p9:=nn (fun hu=>k44 p8 p2 hu)
   let p10:=fun hu=>k294 p9 hu
   let p11:=nn (fun hu=>k48 hu p0 p10)
   let p12:=fun hu=>k306 p11 hu
   let p13:=fun hu=>k297 p9 hu
   let p14:=nn (fun hu=>k83 a3 hu p13)
   let p15:=fun hu=>k357 hu p14
   let p16:=nn (fun hu=>k67 p12 p15 hu)
   let p17:=fun hu=>k355 p16 hu
   let p18:=nn (fun hu=>k469 hu p17 p5 a0 p2 a6)
   let p19:=fun hu=>k153 hu p18
   let p20:=fun hu=>k151 hu p5
   let p21:=nn (fun hu=>k11 hu p19 p20)
   let p22:=fun hu=>k155 p21 hu
   let p23:=fun hu=>k199 p5 hu
   let p24:=nn (fun hu=>k76 a4 hu p23)
   let p25:=fun hu=>k366 p24 hu
   let p26:=fun hu=>k344 p18 hu
   let p27:=nn (fun hu=>k85 a1 p26 hu)
   let p28:=fun hu=>k378 hu p27
   k79 p22 p25 p28
  have k471:c 12 ≠ 2 → c 12 ≠ 1 → c 52 = 1 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu a2
   let p1:=nn (fun hu=>k21 hu a1 a0)
   let p2:=fun hu=>k208 p1 hu
   let p3:=fun hu=>k386 a3 hu
   let p4:=fun hu=>k163 hu p1
   let p5:=fun hu=>k467 hu p4 a0 a2 a3
   let p6:=nn (fun hu=>k88 hu p3 p5)
   let p7:=fun hu=>k382 hu p6
   let p8:=fun hu=>k330 hu p6
   let p9:=fun hu=>k205 p1 hu
   let p10:=nn (fun hu=>k470 hu p7 p8 p2 p9 a2 a3)
   let p11:=fun hu=>k254 p10 hu
   let p12:=nn (fun hu=>k83 p2 p11 hu)
   let p13:=fun hu=>k297 hu p12
   let p14:=nn (fun hu=>k44 hu p0 p13)
   let p15:=fun hu=>k131 hu p14
   let p16:=fun hu=>k135 hu a3
   let p17:=nn (fun hu=>k7 p15 p16 hu)
   let p18:=fun hu=>k224 hu a3
   let p19:=fun hu=>k248 p10 hu
   let p20:=nn (fun hu=>k53 p8 p19 hu)
   let p21:=fun hu=>k222 hu p20
   let p22:=nn (fun hu=>k23 hu p18 p21)
   let p23:=fun hu=>k188 hu p22
   let p24:=fun hu=>k201 hu a2
   let p25:=nn (fun hu=>k19 p23 p24 hu)
   k130 p17 p25
  have k472:c 17 = 1 → c 12 = 2 → c 52 = 1 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k313 hu a3
   let p1:=fun hu=>k254 a0 hu
   let p2:=fun hu=>k210 a1 hu
   let p3:=nn (fun hu=>k83 hu p1 p2)
   let p4:=fun hu=>k295 hu p3
   let p5:=fun hu=>k299 hu a2
   let p6:=nn (fun hu=>k44 p4 p5 hu)
   let p7:=fun hu=>k294 p6 hu
   let p8:=nn (fun hu=>k48 hu p0 p7)
   let p9:=fun hu=>k167 hu a0
   let p10:=fun hu=>k165 hu a1
   let p11:=nn (fun hu=>k13 hu p9 p10)
   let p12:=fun hu=>k172 p11 hu
   let p13:=fun hu=>k386 a3 hu
   let p14:=nn (fun hu=>k88 p12 p13 hu)
   let p15:=fun hu=>k403 a2 hu a3 p14
   let p16:=fun hu=>k384 hu p14
   let p17:=nn (fun hu=>k85 hu p15 p16)
   k309 p8 p17
  have k473:c 53 = 0 → c 12 = 2 → c 52 = 1 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k201 hu a2
   let p1:=fun hu=>k299 hu a2
   let p2:=fun hu=>k309 hu a0
   let p3:=fun hu=>k313 hu a3
   let p4:=nn (fun hu=>k48 p2 p3 hu)
   let p5:=fun hu=>k294 hu p4
   let p6:=nn (fun hu=>k44 hu p1 p5)
   let p7:=fun hu=>k131 hu p6
   let p8:=fun hu=>k135 hu a3
   let p9:=nn (fun hu=>k7 p7 p8 hu)
   let p10:=fun hu=>k130 p9 hu
   let p11:=nn (fun hu=>k19 hu p0 p10)
   let p12:=fun hu=>k149 hu p11
   let p13:=fun hu=>k295 p6 hu
   let p14:=fun hu=>k210 a1 hu
   let p15:=nn (fun hu=>k83 p13 hu p14)
   let p16:=fun hu=>k357 hu p15
   let p17:=fun hu=>k472 hu a1 a2 a3
   let p18:=fun hu=>k382 a0 hu
   let p19:=fun hu=>k386 a3 hu
   let p20:=nn (fun hu=>k88 p18 p19 hu)
   let p21:=fun hu=>k332 hu p20
   let p22:=nn (fun hu=>k400 p11 p16 p17 p1 hu a3 p21)
   let p23:=fun hu=>k153 hu p22
   let p24:=nn (fun hu=>k11 p12 p23 hu)
   let p25:=fun hu=>k376 hu a0
   let p26:=fun hu=>k197 p11 hu
   let p27:=fun hu=>k207 a1 hu
   let p28:=nn (fun hu=>k76 p26 hu p27)
   let p29:=fun hu=>k366 p28 hu
   let p30:=nn (fun hu=>k79 p25 p29 hu)
   k157 p24 p30
  have k474:c 26 = 0 → c 12 = 2 → c 52 = 1 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k201 hu a2
   let p1:=fun hu=>k131 hu a0
   let p2:=fun hu=>k135 hu a3
   let p3:=nn (fun hu=>k7 p1 p2 hu)
   let p4:=fun hu=>k130 p3 hu
   let p5:=nn (fun hu=>k19 hu p0 p4)
   let p6:=fun hu=>k472 hu a1 a2 a3
   let p7:=fun hu=>k473 hu a1 a2 a3
   let p8:=fun hu=>k295 a0 hu
   let p9:=fun hu=>k45 a0 hu
   let p10:=nn (fun hu=>k468 p5 p6 p7 hu p8 p9 a3)
   let p11:=fun hu=>k210 a1 hu
   let p12:=nn (fun hu=>k83 p8 hu p11)
   let p13:=fun hu=>k357 hu p12
   let p14:=fun hu=>k292 a0 hu
   let p15:=fun hu=>k313 hu a3
   let p16:=nn (fun hu=>k48 p14 p15 hu)
   let p17:=fun hu=>k311 p16 hu
   let p18:=nn (fun hu=>k85 p7 hu p17)
   let p19:=fun hu=>k344 hu p18
   let p20:=nn (fun hu=>k400 p5 p13 p6 p9 p19 a3 hu)
   k55 p10 p20
  have k475:c 51 ≠ 0 → c 12 = 2 → c 52 = 1 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k386 a3 hu
   let p1:=fun hu=>k473 hu a1 a2 a3
   let p2:=fun hu=>k313 hu a3
   let p3:=fun hu=>k474 hu a1 a2 a3
   let p4:=fun hu=>k299 hu a2
   let p5:=nn (fun hu=>k44 p3 p4 hu)
   let p6:=fun hu=>k294 p5 hu
   let p7:=nn (fun hu=>k48 hu p2 p6)
   let p8:=fun hu=>k306 p7 hu
   let p9:=fun hu=>k210 a1 hu
   let p10:=nn (fun hu=>k83 a0 hu p9)
   let p11:=fun hu=>k357 hu p10
   let p12:=nn (fun hu=>k67 p8 p11 hu)
   let p13:=fun hu=>k355 p12 hu
   let p14:=fun hu=>k135 hu a3
   let p15:=fun hu=>k133 hu p5
   let p16:=nn (fun hu=>k7 hu p14 p15)
   let p17:=fun hu=>k128 p16 hu
   let p18:=fun hu=>k201 hu a2
   let p19:=nn (fun hu=>k19 p17 p18 hu)
   let p20:=fun hu=>k472 hu a1 a2 a3
   let p21:=nn (fun hu=>k469 hu p13 p19 p20 p4 a3)
   let p22:=fun hu=>k344 p21 hu
   let p23:=nn (fun hu=>k85 p1 p22 hu)
   let p24:=fun hu=>k384 p23 hu
   let p25:=nn (fun hu=>k88 hu p0 p24)
   let p26:=fun hu=>k172 hu p25
   let p27:=fun hu=>k153 hu p21
   let p28:=fun hu=>k151 hu p19
   let p29:=nn (fun hu=>k11 hu p27 p28)
   let p30:=fun hu=>k155 p29 hu
   let p31:=fun hu=>k378 hu p23
   let p32:=nn (fun hu=>k79 p30 hu p31)
   let p33:=fun hu=>k170 hu p32
   let p34:=fun hu=>k165 hu a1
   k13 p26 p33 p34
  have k476:c 12 = 2 → c 52 = 1 → c 56 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k386 a2 hu
   let p1:=fun hu=>k473 hu a0 a1 a2
   let p2:=fun hu=>k135 hu a2
   let p3:=fun hu=>k474 hu a0 a1 a2
   let p4:=fun hu=>k299 hu a1
   let p5:=nn (fun hu=>k44 p3 p4 hu)
   let p6:=fun hu=>k133 hu p5
   let p7:=nn (fun hu=>k7 hu p2 p6)
   let p8:=fun hu=>k128 p7 hu
   let p9:=fun hu=>k201 hu a1
   let p10:=nn (fun hu=>k19 p8 p9 hu)
   let p11:=fun hu=>k210 a0 hu
   let p12:=nn (fun hu=>k475 hu a0 a1 a2)
   let p13:=fun hu=>k253 hu p12
   let p14:=fun hu=>k472 hu a0 a1 a2
   let p15:=nn (fun hu=>k30 p13 p14 hu)
   let p16:=fun hu=>k249 p15 hu
   let p17:=nn (fun hu=>k402 p10 p11 p4 hu a2 p16)
   let p18:=fun hu=>k344 p17 hu
   let p19:=nn (fun hu=>k85 p1 p18 hu)
   let p20:=fun hu=>k384 p19 hu
   let p21:=nn (fun hu=>k88 hu p0 p20)
   let p22:=fun hu=>k172 hu p21
   let p23:=fun hu=>k153 hu p17
   let p24:=fun hu=>k151 hu p10
   let p25:=nn (fun hu=>k11 hu p23 p24)
   let p26:=fun hu=>k155 p25 hu
   let p27:=fun hu=>k378 hu p19
   let p28:=nn (fun hu=>k79 p26 hu p27)
   let p29:=fun hu=>k170 hu p28
   let p30:=fun hu=>k165 hu a0
   k13 p22 p29 p30
  have k477:c 22 = 1 → c 56 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k279 a0 hu
   let p1:=fun hu=>k431 hu a1
   let p2:=nn (fun hu=>k86 hu p0 p1)
   let p3:=fun hu=>k379 hu p2
   let p4:=fun hu=>k389 hu
   let p5:=fun hu=>k276 a0 hu
   let p6:=nn (fun hu=>k78 p4 p5 hu)
   let p7:=fun hu=>k375 p6 hu
   let p8:=nn (fun hu=>k84 p3 hu p7)
   let p9:=fun hu=>k147 hu p8
   let p10:=fun hu=>k368 hu p2
   let p11:=fun hu=>k372 hu a1
   let p12:=nn (fun hu=>k77 p10 p11 hu)
   let p13:=fun hu=>k145 hu p12
   let p14:=nn (fun hu=>k8 hu p9 p13)
   let p15:=fun hu=>k137 p14 hu
   let p16:=fun hu=>k388 hu
   let p17:=fun hu=>k476 hu p8 a1
   let p18:=nn (fun hu=>k471 p17 hu p8 a1)
   let p19:=fun hu=>k203 p18 hu
   let p20:=nn (fun hu=>k33 p16 p19 hu)
   let p21:=fun hu=>k181 hu p20
   let p22:=nn (fun hu=>k17 p15 hu p21)
   let p23:=fun hu=>k183 p22 hu
   let p24:=fun hu=>k395 hu
   let p25:=fun hu=>k319 hu p6
   let p26:=nn (fun hu=>k51 hu p24 p25)
   let p27:=fun hu=>k216 hu p26
   let p28:=fun hu=>k212 hu a0
   let p29:=nn (fun hu=>k22 p27 p28 hu)
   let p30:=fun hu=>k219 p29 hu
   let p31:=fun hu=>k239 hu a0
   let p32:=fun hu=>k99 hu p2
   let p33:=fun hu=>k103 hu a1
   let p34:=nn (fun hu=>k2 p32 p33 hu)
   let p35:=fun hu=>k95 p34 hu
   let p36:=nn (fun hu=>k28 hu p31 p35)
   let p37:=fun hu=>k241 p36 hu
   let p38:=nn (fun hu=>k428 p30 p37 p27 hu)
   let p39:=fun hu=>k237 hu p38
   let p40:=nn (fun hu=>k57 p37 hu p30)
   let p41:=fun hu=>k335 p40 hu
   let p42:=fun hu=>k140 p14 hu
   let p43:=fun hu=>k466 hu p39 p41 p42
   let p44:=nn (fun hu=>k52 hu p23 p43)
   let p45:=fun hu=>k406 hu p21
   let p46:=fun hu=>k186 p22 hu
   let p47:=nn (fun hu=>k60 p45 p46 hu)
   let p48:=fun hu=>k115 hu p47
   let p49:=fun hu=>k244 p36 hu
   k465 p44 p48 p41 p49
  have k478:c 52 = 1 → c 56 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k380 a0 hu
   let p1:=fun hu=>k431 hu a1
   let p2:=nn (fun hu=>k86 hu p0 p1)
   let p3:=fun hu=>k278 hu p2
   let p4:=fun hu=>k477 hu a1
   let p5:=fun hu=>k389 hu
   let p6:=fun hu=>k374 hu a0
   let p7:=nn (fun hu=>k78 p5 p6 hu)
   let p8:=fun hu=>k277 hu p7
   k37 p3 p4 p8
  have k479:c 32 = 0 → c 40 ≠ 0 → c 39 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k406 hu a3
   let p1:=fun hu=>k182 hu a0
   let p2:=nn (fun hu=>k17 p1 hu a3)
   let p3:=fun hu=>k186 p2 hu
   let p4:=nn (fun hu=>k465 a0 hu a2 a1)
   let p5:=fun hu=>k115 p4 hu
   k60 p0 p3 p5
  have k480:c 44 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 2 → c 44 ≠ 2 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k477 hu a4
   let p1:=fun hu=>k103 hu a4
   let p2:=nn (fun hu=>k72 a0 hu a3)
   let p3:=fun hu=>k274 hu p2
   let p4:=fun hu=>k429 hu a2 a0
   let p5:=nn (fun hu=>k36 hu p3 p4)
   let p6:=fun hu=>k268 p5 hu
   k439 p0 a1 p1 a0 p6
  have k481:c 15 ≠ 0 → c 45 ≠ 2 → c 43 ≠ 1 → c 5 ≠ 0 → c 44 ≠ 2 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k425 hu a0 a1
   let p1:=nn (fun hu=>k480 hu a3 p0 a4 a5)
   let p2:=fun hu=>k303 hu p1
   let p3:=nn (fun hu=>k47 p2 hu p0)
   let p4:=fun hu=>k227 hu p3
   let p5:=fun hu=>k359 hu p1
   let p6:=nn (fun hu=>k70 p5 a2 hu)
   let p7:=fun hu=>k234 hu p6
   k25 a0 p4 p7
  have k482:c 15 = 0 → c 32 ≠ 0 → c 39 ≠ 1 → c 10 ≠ 2 → c 0 = 2 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=nn (fun hu=>k62 p0 a2 hu)
   let p2:=fun hu=>k336 hu p1
   let p3:=fun hu=>k235 a0 hu
   let p4:=fun hu=>k437 hu p2 p3 a5
   let p5:=fun hu=>k95 a4 hu
   let p6:=nn (fun hu=>k28 p4 hu p5)
   let p7:=fun hu=>k245 p6 hu
   let p8:=nn (fun hu=>k410 p1 a1 hu p7)
   let p9:=fun hu=>k115 p8 hu
   let p10:=fun hu=>k232 a0 hu
   let p11:=fun hu=>k226 a0 hu
   let p12:=fun hu=>k351 p1 hu
   let p13:=fun hu=>k26 a0 hu
   let p14:=fun hu=>k466 hu p13 a2 p10
   let p15:=nn (fun hu=>k64 hu p7 p12)
   let p16:=fun hu=>k125 hu p15
   let p17:=fun hu=>k92 a4 hu
   let p18:=nn (fun hu=>k6 p16 hu p17)
   let p19:=fun hu=>k120 p18 hu
   let p20:=fun hu=>k419 hu p9 p12 p16
   let p21:=nn (fun hu=>k42 hu p19 p20)
   let p22:=fun hu=>k284 hu p21
   let p23:=nn (fun hu=>k421 p9 a3 p10 p11 p12 p14 hu p22 p16)
   let p24:=fun hu=>k273 hu p23
   let p25:=fun hu=>k98 a4 hu
   let p26:=nn (fun hu=>k40 p22 hu p25)
   let p27:=fun hu=>k269 hu p26
   let p28:=fun hu=>k177 hu p21
   let p29:=fun hu=>k391 hu
   let p30:=nn (fun hu=>k16 p28 p29 hu)
   let p31:=fun hu=>k176 p30 hu
   k36 p24 p27 p31
  have k483:c 11 = 1 → c 6 ≠ 0 → c 36 ≠ 1 → c 42 ≠ 2 → c 50 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k150 hu a0
   let p1:=nn (fun hu=>k11 a1 p0 hu)
   let p2:=fun hu=>k154 p1 hu
   let p3:=nn (fun hu=>k58 hu a2 p2)
   let p4:=fun hu=>k340 p3 hu
   let p5:=nn (fun hu=>k67 p4 hu a3)
   let p6:=fun hu=>k354 p5 hu
   let p7:=fun hu=>k262 hu p3
   let p8:=fun hu=>k192 a0 hu
   let p9:=nn (fun hu=>k35 p7 p8 hu)
   let p10:=fun hu=>k267 p9 hu
   k81 a4 p6 p10
  have k484:c 11 = 0 → c 36 ≠ 1 → c 42 ≠ 2 → c 50 ≠ 0 → c 33 ≠ 0 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k194 a0 hu
   let p1:=fun hu=>k188 a0 hu
   let p2:=nn (fun hu=>k23 p1 a5 hu)
   let p3:=fun hu=>k222 p2 hu
   let p4:=nn (fun hu=>k53 a4 hu p3)
   let p5:=fun hu=>k328 p4 hu
   let p6:=nn (fun hu=>k61 p0 p5 hu)
   let p7:=fun hu=>k348 p6 hu
   let p8:=nn (fun hu=>k81 a3 hu p7)
   let p9:=fun hu=>k354 hu p8
   let p10:=nn (fun hu=>k67 hu p9 a2)
   let p11:=fun hu=>k340 hu p10
   let p12:=fun hu=>k191 a0 hu
   let p13:=fun hu=>k266 hu p8
   let p14:=nn (fun hu=>k35 p12 p13 hu)
   let p15:=fun hu=>k264 p14 hu
   k58 p11 a1 p15
  have k485:c 36 ≠ 1 → c 42 ≠ 2 → c 50 ≠ 0 → c 49 ≠ 2 → c 57 = 0 → c 11 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k382 hu a4
   let p1:=fun hu=>k330 hu a4
   let p2:=fun hu=>k484 hu a0 a1 a2 p1 a6
   let p3:=nn (fun hu=>k19 p2 hu a5)
   let p4:=nn (fun hu=>k483 p3 hu a0 a1 a2)
   let p5:=fun hu=>k155 p4 hu
   let p6:=nn (fun hu=>k79 p5 hu a3)
   let p7:=fun hu=>k377 p6 hu
   let p8:=fun hu=>k152 p4 hu
   let p9:=nn (fun hu=>k58 p8 a0 hu)
   let p10:=fun hu=>k345 p9 hu
   k85 p0 p7 p10
  have k486:c 17 = 0 → c 12 = 1 → c 57 = 0 → c 11 ≠ 2 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k253 a0 hu
   let p1:=fun hu=>k209 a1 hu
   let p2:=nn (fun hu=>k83 p0 p1 hu)
   let p3:=fun hu=>k358 hu p2
   let p4:=fun hu=>k250 a0 hu
   let p5:=fun hu=>k166 hu a0
   let p6:=fun hu=>k164 hu a1
   let p7:=nn (fun hu=>k13 p5 p6 hu)
   let p8:=fun hu=>k171 p7 hu
   let p9:=fun hu=>k224 hu a4
   let p10:=nn (fun hu=>k485 hu p3 p4 p8 a2 a3 p9)
   let p11:=fun hu=>k341 p10 hu
   let p12:=nn (fun hu=>k67 hu p11 p3)
   let p13:=fun hu=>k306 hu p12
   let p14:=fun hu=>k313 hu a4
   let p15:=fun hu=>k382 hu a2
   let p16:=fun hu=>k344 p10 hu
   let p17:=nn (fun hu=>k85 p15 p16 hu)
   let p18:=fun hu=>k311 hu p17
   k48 p13 p14 p18
  have k487:c 12 = 1 → c 57 = 0 → c 11 ≠ 2 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 hu a3
   let p1:=fun hu=>k330 hu a1
   let p2:=fun hu=>k486 hu a0 a1 a2 a3
   let p3:=fun hu=>k172 hu a1
   let p4:=fun hu=>k164 hu a0
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k168 p5 hu
   let p7:=nn (fun hu=>k30 p2 hu p6)
   let p8:=fun hu=>k248 p7 hu
   let p9:=nn (fun hu=>k53 p1 p8 hu)
   let p10:=fun hu=>k222 hu p9
   let p11:=nn (fun hu=>k23 hu p0 p10)
   let p12:=fun hu=>k188 hu p11
   let p13:=nn (fun hu=>k19 p12 hu a2)
   let p14:=fun hu=>k195 p13 hu
   let p15:=fun hu=>k329 p9 hu
   let p16:=nn (fun hu=>k61 hu p14 p15)
   let p17:=fun hu=>k346 p16 hu
   let p18:=fun hu=>k251 p7 hu
   let p19:=nn (fun hu=>k81 p17 p18 hu)
   let p20:=fun hu=>k355 hu p19
   let p21:=fun hu=>k171 p5 hu
   let p22:=nn (fun hu=>k485 hu p20 p17 p21 a1 a2 p0)
   let p23:=fun hu=>k341 p22 hu
   let p24:=nn (fun hu=>k67 hu p23 p20)
   let p25:=fun hu=>k306 hu p24
   let p26:=fun hu=>k313 hu a3
   let p27:=fun hu=>k382 hu a1
   let p28:=fun hu=>k344 p22 hu
   let p29:=nn (fun hu=>k85 p27 p28 hu)
   let p30:=fun hu=>k311 hu p29
   k48 p25 p26 p30
  have k488:c 36 = 1 → c 51 ≠ 0 → c 53 ≠ 0 → c 26 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k344 a0 hu
   let p1:=nn (fun hu=>k85 a2 p0 hu)
   let p2:=fun hu=>k311 hu p1
   let p3:=nn (fun hu=>k48 hu a4 p2)
   let p4:=fun hu=>k292 hu p3
   let p5:=nn (fun hu=>k44 p4 hu a3)
   let p6:=fun hu=>k296 p5 hu
   let p7:=fun hu=>k306 p3 hu
   let p8:=fun hu=>k341 a0 hu
   let p9:=nn (fun hu=>k67 p7 p8 hu)
   let p10:=fun hu=>k358 p9 hu
   k83 a1 p6 p10
  have k489:c 42 = 2 → c 51 ≠ 0 → c 26 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k308 hu a0
   let p1:=nn (fun hu=>k48 hu a3 p0)
   let p2:=fun hu=>k292 hu p1
   let p3:=fun hu=>k358 a0 hu
   let p4:=nn (fun hu=>k83 a1 hu p3)
   let p5:=fun hu=>k296 hu p4
   k44 p2 p5 a2
  have k490:c 50 = 0 → c 17 ≠ 2 → c 33 ≠ 0 → c 11 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k250 hu a0
   let p1:=nn (fun hu=>k30 p0 hu a1)
   let p2:=fun hu=>k248 p1 hu
   let p3:=nn (fun hu=>k53 a2 p2 hu)
   let p4:=fun hu=>k222 hu p3
   let p5:=nn (fun hu=>k23 hu a4 p4)
   let p6:=fun hu=>k188 hu p5
   let p7:=fun hu=>k346 hu a0
   let p8:=fun hu=>k329 p3 hu
   let p9:=nn (fun hu=>k61 p7 hu p8)
   let p10:=fun hu=>k195 hu p9
   k19 p6 p10 a3
  have k491:c 50 ≠ 0 → c 42 ≠ 2 → c 36 ≠ 1 → c 46 ≠ 0 → c 57 = 0 → c 11 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k330 hu a4
   let p1:=fun hu=>k484 hu a2 a1 a0 p0 a6
   let p2:=nn (fun hu=>k19 p1 hu a5)
   let p3:=fun hu=>k198 p2 hu
   let p4:=nn (fun hu=>k485 a2 a1 a0 hu a4 a5 a6)
   let p5:=fun hu=>k367 hu p4
   k76 a3 p3 p5
  have k492:c 12 ≠ 2 → c 52 = 2 → c 56 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k386 a2 hu
   let p1:=fun hu=>k456 a0 a1 a2 hu
   let p2:=nn (fun hu=>k88 hu p0 p1)
   let p3:=fun hu=>k202 hu a1
   let p4:=fun hu=>k487 hu p2 p3 a2
   let p5:=nn (fun hu=>k21 hu p4 a0)
   let p6:=fun hu=>k208 p5 hu
   let p7:=fun hu=>k300 hu a1
   let p8:=fun hu=>k313 hu a2
   let p9:=fun hu=>k489 hu p6 p7 p8
   let p10:=fun hu=>k382 hu p2
   let p11:=fun hu=>k488 hu p6 p10 p7 p8
   let p12:=fun hu=>k205 p5 hu
   let p13:=fun hu=>k224 hu a2
   let p14:=nn (fun hu=>k491 hu p9 p11 p12 p2 p3 p13)
   let p15:=fun hu=>k353 hu p14
   let p16:=nn (fun hu=>k67 p15 hu p9)
   let p17:=fun hu=>k357 p16 hu
   let p18:=fun hu=>k330 hu p2
   let p19:=nn (fun hu=>k490 p14 hu p18 p3 p13)
   let p20:=fun hu=>k255 p19 hu
   k83 p6 p17 p20
  have k493:c 15 = 1 → c 45 = 2 → c 10 = 2 → c 0 = 2 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k339 hu a1
   let p1:=fun hu=>k75 hu a1
   let p2:=fun hu=>k477 hu a4
   let p3:=fun hu=>k437 hu p0 p1 p2
   let p4:=fun hu=>k95 a3 hu
   let p5:=nn (fun hu=>k28 p3 hu p4)
   let p6:=fun hu=>k245 p5 hu
   let p7:=fun hu=>k411 hu p6 p0 p3
   let p8:=fun hu=>k230 a0 hu
   let p9:=nn (fun hu=>k62 p7 p8 hu)
   let p10:=fun hu=>k351 p9 hu
   let p11:=nn (fun hu=>k64 hu p6 p10)
   let p12:=fun hu=>k125 hu p11
   let p13:=fun hu=>k392 hu
   let p14:=fun hu=>k260 hu a1
   let p15:=nn (fun hu=>k34 hu p13 p14)
   let p16:=fun hu=>k257 p15 hu
   let p17:=fun hu=>k227 a0 hu
   let p18:=nn (fun hu=>k47 p16 p17 hu)
   let p19:=fun hu=>k187 a2 hu
   let p20:=fun hu=>k184 a2 hu
   let p21:=fun hu=>k4 hu a3
   let p22:=fun hu=>k460 p18 p7 p19 p20 p2 hu p21
   let p23:=fun hu=>k98 a3 hu
   let p24:=nn (fun hu=>k40 hu p22 p23)
   let p25:=fun hu=>k284 p24 hu
   let p26:=fun hu=>k459 p10 p6 hu p19
   let p27:=nn (fun hu=>k42 p25 hu p26)
   let p28:=fun hu=>k120 hu p27
   let p29:=fun hu=>k92 a3 hu
   k6 p12 p28 p29
  have k494:c 25 = 2 → c 39 ≠ 0 → c 40 ≠ 1 → c 10 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k187 a3 hu
   let p1:=nn (fun hu=>k459 hu a2 a0 p0)
   let p2:=fun hu=>k351 hu p1
   let p3:=nn (fun hu=>k62 a1 hu p2)
   let p4:=fun hu=>k322 hu p3
   let p5:=fun hu=>k184 a3 hu
   let p6:=nn (fun hu=>k52 hu p4 p5)
   let p7:=fun hu=>k110 hu p6
   let p8:=fun hu=>k118 hu p1
   let p9:=nn (fun hu=>k5 p7 hu p8)
   let p10:=fun hu=>k397 hu
   let p11:=fun hu=>k291 a0 hu
   let p12:=nn (fun hu=>k66 hu p10 p11)
   let p13:=fun hu=>k317 hu p12
   let p14:=fun hu=>k417 hu p7 p0
   let p15:=nn (fun hu=>k50 p13 hu p14)
   k108 p9 p15
  have k495:c 39 = 1 → c 3 = 0 → c 10 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k322 hu a0
   let p1:=fun hu=>k184 a2 hu
   let p2:=nn (fun hu=>k52 hu p0 p1)
   let p3:=fun hu=>k110 hu p2
   let p4:=fun hu=>k125 a1 hu
   let p5:=fun hu=>k350 a0 hu
   let p6:=nn (fun hu=>k64 p4 p5 hu)
   let p7:=fun hu=>k118 hu p6
   let p8:=nn (fun hu=>k5 p3 hu p7)
   let p9:=fun hu=>k122 a1 hu
   let p10:=fun hu=>k187 a2 hu
   let p11:=fun hu=>k417 hu p3 p10
   let p12:=nn (fun hu=>k50 p9 hu p11)
   k108 p8 p12
  have k496:c 25 = 1 → c 39 ≠ 0 → c 45 ≠ 2 → c 10 = 2 → c 44 ≠ 2 → c 24 ≠ 2 → c 16 ≠ 2 → c 3 ≠ 2 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k285 hu a0
   let p1:=nn (fun hu=>k40 hu p0 a5)
   let p2:=fun hu=>k268 hu p1
   let p3:=fun hu=>k120 hu a0
   let p4:=nn (fun hu=>k6 hu p3 a7)
   let p5:=fun hu=>k125 p4 hu
   let p6:=fun hu=>k495 hu p4 a3
   let p7:=nn (fun hu=>k62 a1 p6 hu)
   let p8:=fun hu=>k351 p7 hu
   let p9:=nn (fun hu=>k64 p5 hu p8)
   let p10:=fun hu=>k245 hu p9
   let p11:=nn (fun hu=>k28 hu p10 a6)
   let p12:=fun hu=>k336 hu p7
   let p13:=nn (fun hu=>k437 p11 p12 hu a8)
   let p14:=fun hu=>k235 hu p13
   let p15:=fun hu=>k425 hu p14 a2
   let p16:=fun hu=>k231 hu p7
   let p17:=nn (fun hu=>k25 p14 hu p16)
   let p18:=fun hu=>k227 p17 hu
   let p19:=nn (fun hu=>k47 hu p18 p15)
   let p20:=fun hu=>k303 p19 hu
   let p21:=fun hu=>k429 hu p15 p20
   let p22:=nn (fun hu=>k36 p2 hu p21)
   let p23:=nn (fun hu=>k72 p20 hu a4)
   k274 p22 p23
  have k497:c 39 ≠ 0 → c 25 ≠ 0 → c 45 ≠ 2 → c 10 = 2 → c 44 ≠ 2 → c 24 ≠ 2 → c 16 ≠ 2 → c 3 ≠ 2 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k496 hu a0 a2 a3 a4 a5 a6 a7 a8
   let p2:=nn (fun hu=>k42 a1 p1 hu)
   let p3:=fun hu=>k178 hu p2
   let p4:=nn (fun hu=>k16 hu p0 p3)
   let p5:=fun hu=>k175 p4 hu
   let p6:=nn (fun hu=>k494 p2 a0 hu a3)
   let p7:=fun hu=>k245 hu p6
   let p8:=nn (fun hu=>k28 hu p7 a6)
   let p9:=fun hu=>k350 hu p6
   let p10:=nn (fun hu=>k62 a0 p9 hu)
   let p11:=fun hu=>k336 hu p10
   let p12:=nn (fun hu=>k437 p8 p11 hu a8)
   let p13:=fun hu=>k235 hu p12
   let p14:=fun hu=>k425 hu p13 a2
   let p15:=fun hu=>k231 hu p10
   let p16:=nn (fun hu=>k25 p13 hu p15)
   let p17:=fun hu=>k227 p16 hu
   let p18:=nn (fun hu=>k47 hu p17 p14)
   let p19:=fun hu=>k303 p18 hu
   let p20:=fun hu=>k429 hu p14 p19
   let p21:=nn (fun hu=>k36 p5 hu p20)
   let p22:=nn (fun hu=>k72 p19 hu a4)
   k274 p21 p22
  have k498:c 24 = 0 → c 27 = 2 → c 16 ≠ 0 → c 15 ≠ 2 → c 43 ≠ 1 → c 10 = 0 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k96 hu a0
   let p1:=fun hu=>k103 hu a6
   let p2:=nn (fun hu=>k2 p0 p1 hu)
   let p3:=fun hu=>k95 p2 hu
   let p4:=nn (fun hu=>k28 a2 hu p3)
   let p5:=fun hu=>k245 p4 hu
   let p6:=fun hu=>k477 hu a6
   let p7:=fun hu=>k436 hu a1 p3 p6
   let p8:=fun hu=>k18 a5 hu
   let p9:=fun hu=>k137 hu a5
   let p10:=fun hu=>k412 hu p8 a4 a3 p9
   let p11:=nn (fun hu=>k62 p7 p10 hu)
   let p12:=fun hu=>k351 p11 hu
   let p13:=nn (fun hu=>k64 hu p5 p12)
   let p14:=fun hu=>k125 hu p13
   let p15:=fun hu=>k92 p2 hu
   let p16:=nn (fun hu=>k6 p14 hu p15)
   let p17:=fun hu=>k284 a0 hu
   let p18:=fun hu=>k182 a5 hu
   let p19:=nn (fun hu=>k410 p11 p18 hu p5)
   let p20:=fun hu=>k115 p19 hu
   let p21:=fun hu=>k419 hu p20 p12 p14
   let p22:=nn (fun hu=>k42 p17 hu p21)
   k120 p16 p22
  have k499:c 40 = 1 → c 3 ≠ 2 → c 16 ≠ 0 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a1)
   let p2:=fun hu=>k90 hu p1
   let p3:=fun hu=>k245 hu a0
   let p4:=nn (fun hu=>k28 a2 p3 hu)
   let p5:=fun hu=>k95 hu p4
   k2 p2 a3 p5
  have k500:c 27 = 2 → c 45 = 2 → c 24 ≠ 2 → c 32 ≠ 2 → c 15 ≠ 2 → c 43 ≠ 1 → c 10 = 0 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k18 a6 hu
   let p1:=fun hu=>k391 hu
   let p2:=fun hu=>k396 hu
   let p3:=fun hu=>k302 a0 hu
   let p4:=nn (fun hu=>k56 hu p2 p3)
   let p5:=fun hu=>k271 hu p4
   let p6:=fun hu=>k339 hu a1
   let p7:=fun hu=>k75 hu a1
   let p8:=fun hu=>k477 hu a7
   let p9:=fun hu=>k437 hu p6 p7 p8
   let p10:=fun hu=>k498 hu a0 p9 a4 a5 a6 a7
   let p11:=nn (fun hu=>k40 p10 hu a2)
   let p12:=fun hu=>k269 hu p11
   let p13:=nn (fun hu=>k36 p5 p12 hu)
   let p14:=fun hu=>k176 hu p13
   let p15:=nn (fun hu=>k16 hu p1 p14)
   let p16:=fun hu=>k177 p15 hu
   let p17:=fun hu=>k285 p11 hu
   let p18:=nn (fun hu=>k42 p16 p17 hu)
   let p19:=fun hu=>k121 hu p18
   let p20:=fun hu=>k103 hu a7
   let p21:=fun hu=>k499 hu p19 p9 p20
   let p22:=fun hu=>k411 hu p21 p6 p9
   let p23:=fun hu=>k137 hu a6
   let p24:=nn (fun hu=>k413 p0 p22 hu p21 a5 a4 p23)
   let p25:=nn (fun hu=>k460 a0 p22 hu a3 p8 p11 p20)
   k115 p24 p25
  have k501:c 45 = 2 → c 24 ≠ 2 → c 44 ≠ 2 → c 32 ≠ 2 → c 15 ≠ 2 → c 43 ≠ 1 → c 10 = 0 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k392 hu
   let p1:=fun hu=>k260 hu a0
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k257 p2 hu
   let p4:=fun hu=>k500 hu a0 a1 a3 a4 a5 a6 a7
   let p5:=nn (fun hu=>k47 p3 hu p4)
   let p6:=fun hu=>k227 hu p5
   let p7:=nn (fun hu=>k25 hu p6 a4)
   let p8:=fun hu=>k229 p7 hu
   let p9:=fun hu=>k18 a6 hu
   let p10:=fun hu=>k137 hu a6
   let p11:=fun hu=>k412 hu p9 a5 a4 p10
   let p12:=nn (fun hu=>k62 p8 p11 hu)
   let p13:=fun hu=>k182 a6 hu
   let p14:=fun hu=>k391 hu
   let p15:=nn (fun hu=>k480 hu p10 p4 a2 a7)
   let p16:=fun hu=>k273 hu p15
   let p17:=fun hu=>k103 hu a7
   let p18:=fun hu=>k477 hu a7
   let p19:=fun hu=>k482 p7 p13 p11 p9 hu p18
   let p20:=nn (fun hu=>k2 hu p17 p19)
   let p21:=fun hu=>k96 p20 hu
   let p22:=nn (fun hu=>k40 p21 hu a1)
   let p23:=fun hu=>k269 hu p22
   let p24:=nn (fun hu=>k36 p16 p23 hu)
   let p25:=fun hu=>k176 hu p24
   let p26:=nn (fun hu=>k16 hu p14 p25)
   let p27:=fun hu=>k177 p26 hu
   let p28:=fun hu=>k285 p22 hu
   let p29:=nn (fun hu=>k42 p27 p28 hu)
   let p30:=fun hu=>k351 p12 hu
   let p31:=fun hu=>k90 p20 hu
   let p32:=nn (fun hu=>k419 p29 hu p30 p31)
   let p33:=fun hu=>k115 hu p32
   let p34:=fun hu=>k121 hu p29
   let p35:=fun hu=>k339 hu a0
   let p36:=fun hu=>k75 hu a0
   let p37:=fun hu=>k437 hu p35 p36 p18
   let p38:=fun hu=>k499 hu p34 p37 p17
   k410 p12 p13 p33 p38
  have k502:c 24 ≠ 2 → c 44 ≠ 2 → c 32 ≠ 2 → c 15 ≠ 2 → c 43 ≠ 1 → c 10 = 0 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k501 hu a0 a1 a2 a3 a4 a5 a6
   let p1:=fun hu=>k137 hu a5
   let p2:=nn (fun hu=>k481 hu p0 a4 p1 a1 a6)
   let p3:=fun hu=>k229 p2 hu
   let p4:=fun hu=>k18 a5 hu
   let p5:=fun hu=>k412 hu p4 a4 a3 p1
   let p6:=nn (fun hu=>k62 p3 p5 hu)
   let p7:=fun hu=>k182 a5 hu
   let p8:=fun hu=>k391 hu
   let p9:=fun hu=>k103 hu a6
   let p10:=fun hu=>k477 hu a6
   let p11:=fun hu=>k482 p2 p7 p5 p4 hu p10
   let p12:=nn (fun hu=>k2 hu p9 p11)
   let p13:=fun hu=>k93 p12 hu
   let p14:=fun hu=>k90 p12 hu
   let p15:=fun hu=>k96 p12 hu
   let p16:=nn (fun hu=>k434 p13 p14 p10 p1 hu p15)
   let p17:=fun hu=>k273 hu p16
   let p18:=nn (fun hu=>k40 p15 hu a0)
   let p19:=fun hu=>k269 hu p18
   let p20:=nn (fun hu=>k36 p17 p19 hu)
   let p21:=fun hu=>k176 hu p20
   let p22:=nn (fun hu=>k16 hu p8 p21)
   let p23:=fun hu=>k177 p22 hu
   let p24:=fun hu=>k285 p18 hu
   let p25:=nn (fun hu=>k42 p23 p24 hu)
   let p26:=fun hu=>k351 p6 hu
   let p27:=nn (fun hu=>k419 p25 hu p26 p14)
   let p28:=fun hu=>k115 hu p27
   let p29:=fun hu=>k121 hu p25
   let p30:=fun hu=>k499 hu p29 p13 p9
   k410 p6 p7 p28 p30
  have k503:c 24 = 2 → c 5 ≠ 0 → c 56 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k103 hu a2
   let p1:=fun hu=>k98 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k93 p2 hu
   let p4:=fun hu=>k90 p2 hu
   let p5:=fun hu=>k477 hu a2
   let p6:=fun hu=>k372 hu a2
   let p7:=fun hu=>k289 a0 hu
   let p8:=nn (fun hu=>k77 hu p6 p7)
   let p9:=fun hu=>k362 hu p8
   let p10:=fun hu=>k41 hu a0
   k434 p3 p4 p5 a1 p9 p10
  have k504:c 43 ≠ 1 → c 43 ≠ 0 → c 10 = 0 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k70 a1 a0 hu)
   let p1:=fun hu=>k361 p0 hu
   let p2:=fun hu=>k326 hu p0
   let p3:=fun hu=>k234 hu p0
   let p4:=nn (fun hu=>k502 hu p1 p2 p3 a0 a2 a3)
   let p5:=fun hu=>k137 hu a2
   k503 p4 p5 a3
  have k505:c 47 = 0 → c 56 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k362 hu a0
   let p1:=fun hu=>k287 hu a0
   k440 a0 p0 p1 a1
  have k506:c 10 = 0 → c 56 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k477 hu a1
   let p1:=fun hu=>k137 hu a0
   let p2:=fun hu=>k103 hu a1
   let p3:=fun hu=>k505 hu a1
   let p4:=fun hu=>k372 hu a1
   let p5:=nn (fun hu=>k77 p3 p4 hu)
   let p6:=fun hu=>k145 hu p5
   let p7:=nn (fun hu=>k8 p1 hu p6)
   let p8:=fun hu=>k141 p7 hu
   let p9:=nn (fun hu=>k504 p8 hu a0 a1)
   let p10:=fun hu=>k359 p9 hu
   let p11:=nn (fun hu=>k439 p0 p1 p2 p10 hu)
   let p12:=fun hu=>k364 hu p5
   let p13:=nn (fun hu=>k480 p10 p1 hu p12 a1)
   let p14:=fun hu=>k232 hu p9
   let p15:=nn (fun hu=>k481 p14 hu p8 p1 p12 a1)
   let p16:=fun hu=>k339 hu p15
   let p17:=fun hu=>k75 hu p15
   let p18:=fun hu=>k437 hu p16 p17 p0
   let p19:=fun hu=>k228 hu p13
   k498 p11 p13 p18 p19 p8 a0 a1
  have k507:c 5 ≠ 0 → c 44 ≠ 0 → c 24 = 0 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k96 hu a2
   let p1:=fun hu=>k103 hu a3
   let p2:=nn (fun hu=>k2 p0 p1 hu)
   let p3:=fun hu=>k92 p2 hu
   let p4:=fun hu=>k287 a2 hu
   let p5:=fun hu=>k372 hu a3
   let p6:=nn (fun hu=>k77 p4 p5 hu)
   let p7:=fun hu=>k364 hu p6
   let p8:=nn (fun hu=>k480 a1 a0 hu p7 a3)
   let p9:=fun hu=>k95 p2 hu
   let p10:=fun hu=>k477 hu a3
   let p11:=fun hu=>k436 hu p8 p9 p10
   let p12:=fun hu=>k284 a2 hu
   let p13:=fun hu=>k506 hu a3
   let p14:=fun hu=>k145 hu p6
   let p15:=nn (fun hu=>k8 a0 hu p14)
   let p16:=fun hu=>k138 p15 hu
   let p17:=nn (fun hu=>k17 p13 p16 hu)
   let p18:=fun hu=>k41 a2 hu
   let p19:=nn (fun hu=>k497 p11 p12 hu p17 p7 p18 p9 p3 p10)
   let p20:=fun hu=>k339 hu p19
   let p21:=fun hu=>k392 hu
   let p22:=fun hu=>k258 hu p8
   let p23:=nn (fun hu=>k34 hu p21 p22)
   let p24:=fun hu=>k259 p23 hu
   let p25:=fun hu=>k437 hu p20 p24 p10
   let p26:=fun hu=>k499 hu p3 p25 p1
   let p27:=fun hu=>k141 p15 hu
   let p28:=fun hu=>k228 hu p8
   let p29:=fun hu=>k494 hu p11 p26 p17
   let p30:=nn (fun hu=>k42 p12 hu p29)
   let p31:=fun hu=>k120 hu p30
   let p32:=nn (fun hu=>k6 hu p31 p3)
   let p33:=fun hu=>k125 p32 hu
   let p34:=fun hu=>k122 p32 hu
   k438 p26 p11 p27 p28 p33 p34 a0
  have k508:c 44 ≠ 0 → c 24 = 0 → c 56 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k268 hu a1
   let p1:=fun hu=>k287 a1 hu
   let p2:=fun hu=>k372 hu a2
   let p3:=nn (fun hu=>k77 p1 p2 hu)
   let p4:=fun hu=>k364 hu p3
   let p5:=nn (fun hu=>k72 a0 hu p4)
   let p6:=fun hu=>k274 hu p5
   let p7:=nn (fun hu=>k36 p0 p6 hu)
   let p8:=nn (fun hu=>k429 p7 hu a0)
   let p9:=fun hu=>k96 hu a1
   let p10:=fun hu=>k103 hu a2
   let p11:=nn (fun hu=>k2 p9 p10 hu)
   let p12:=fun hu=>k95 p11 hu
   let p13:=fun hu=>k477 hu a2
   let p14:=fun hu=>k436 hu p8 p12 p13
   let p15:=fun hu=>k284 a1 hu
   let p16:=fun hu=>k92 p11 hu
   let p17:=fun hu=>k506 hu a2
   let p18:=fun hu=>k388 hu
   let p19:=nn (fun hu=>k507 hu a0 a1 a2)
   let p20:=fun hu=>k146 p19 hu
   let p21:=fun hu=>k478 hu a2
   let p22:=nn (fun hu=>k84 p20 p21 hu)
   let p23:=nn (fun hu=>k492 hu p22 a2)
   let p24:=fun hu=>k204 p23 hu
   let p25:=nn (fun hu=>k33 p18 hu p24)
   let p26:=fun hu=>k180 hu p25
   let p27:=nn (fun hu=>k17 p17 p26 hu)
   let p28:=fun hu=>k41 a1 hu
   let p29:=nn (fun hu=>k497 p14 p15 hu p27 p4 p28 p12 p16 p13)
   let p30:=fun hu=>k339 hu p29
   let p31:=fun hu=>k392 hu
   let p32:=fun hu=>k258 hu p8
   let p33:=nn (fun hu=>k34 hu p31 p32)
   let p34:=fun hu=>k259 p33 hu
   let p35:=fun hu=>k437 hu p30 p34 p13
   let p36:=fun hu=>k499 hu p16 p35 p10
   let p37:=fun hu=>k494 hu p14 p36 p27
   let p38:=nn (fun hu=>k42 p15 hu p37)
   let p39:=fun hu=>k120 hu p38
   let p40:=nn (fun hu=>k6 hu p39 p16)
   let p41:=fun hu=>k495 hu p40 p27
   let p42:=nn (fun hu=>k62 p14 p41 hu)
   let p43:=fun hu=>k125 p40 hu
   let p44:=nn (fun hu=>k64 p43 p36 hu)
   k351 p42 p44
  have k509:c 45 = 2 → c 10 = 2 → c 24 = 0 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k96 hu a2
   let p1:=fun hu=>k103 hu a3
   let p2:=nn (fun hu=>k2 p0 p1 hu)
   let p3:=fun hu=>k493 hu a0 a1 p2 a3
   let p4:=fun hu=>k237 hu a0
   let p5:=nn (fun hu=>k25 hu p3 p4)
   let p6:=fun hu=>k229 p5 hu
   let p7:=fun hu=>k284 a2 hu
   let p8:=fun hu=>k92 p2 hu
   let p9:=fun hu=>k339 hu a0
   let p10:=fun hu=>k75 hu a0
   let p11:=fun hu=>k477 hu a3
   let p12:=fun hu=>k437 hu p9 p10 p11
   let p13:=fun hu=>k499 hu p8 p12 p1
   let p14:=fun hu=>k494 hu p6 p13 a1
   let p15:=nn (fun hu=>k42 p7 hu p14)
   let p16:=fun hu=>k120 hu p15
   let p17:=nn (fun hu=>k6 hu p16 p8)
   let p18:=fun hu=>k495 hu p17 a1
   let p19:=nn (fun hu=>k62 p6 p18 hu)
   let p20:=fun hu=>k125 p17 hu
   let p21:=nn (fun hu=>k64 p20 p13 hu)
   k351 p19 p21
  have k510:c 10 = 2 → c 24 = 0 → c 56 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k284 a1 hu
   let p1:=fun hu=>k509 hu a0 a1 a2
   let p2:=nn (fun hu=>k508 hu a1 a2)
   let p3:=fun hu=>k73 p2 hu
   let p4:=fun hu=>k41 a1 hu
   let p5:=fun hu=>k96 hu a1
   let p6:=fun hu=>k103 hu a2
   let p7:=nn (fun hu=>k2 p5 p6 hu)
   let p8:=fun hu=>k95 p7 hu
   let p9:=fun hu=>k92 p7 hu
   let p10:=fun hu=>k477 hu a2
   let p11:=nn (fun hu=>k497 hu p0 p1 a0 p3 p4 p8 p9 p10)
   let p12:=fun hu=>k229 hu p11
   let p13:=fun hu=>k303 hu p2
   let p14:=fun hu=>k425 hu p12 p1
   let p15:=nn (fun hu=>k47 p13 hu p14)
   let p16:=fun hu=>k227 hu p15
   let p17:=nn (fun hu=>k25 p12 p16 hu)
   let p18:=fun hu=>k359 hu p2
   let p19:=fun hu=>k321 hu p11
   let p20:=fun hu=>k184 a0 hu
   let p21:=nn (fun hu=>k52 p19 hu p20)
   let p22:=fun hu=>k325 p21 hu
   let p23:=nn (fun hu=>k70 p18 p22 hu)
   k234 p17 p23
  have k511:c 10 = 1 → c 56 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k138 hu a0
   let p1:=fun hu=>k505 hu a1
   let p2:=fun hu=>k372 hu a1
   let p3:=nn (fun hu=>k77 p1 p2 hu)
   let p4:=fun hu=>k145 hu p3
   let p5:=nn (fun hu=>k8 hu p0 p4)
   let p6:=fun hu=>k478 hu a1
   let p7:=fun hu=>k388 hu
   let p8:=fun hu=>k180 a0 hu
   let p9:=nn (fun hu=>k33 p7 p8 hu)
   let p10:=fun hu=>k204 hu p9
   let p11:=fun hu=>k492 p10 hu a1
   let p12:=nn (fun hu=>k84 hu p6 p11)
   k146 p5 p12
  have k512:c 39 = 0 → c 45 ≠ 2 → c 43 ≠ 0 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 hu a0
   let p1:=fun hu=>k321 hu a0
   let p2:=fun hu=>k506 hu a3
   let p3:=fun hu=>k511 hu a3
   let p4:=nn (fun hu=>k17 p2 p3 hu)
   let p5:=fun hu=>k184 p4 hu
   let p6:=nn (fun hu=>k52 p1 hu p5)
   let p7:=fun hu=>k325 p6 hu
   let p8:=nn (fun hu=>k70 a2 p7 hu)
   let p9:=fun hu=>k234 hu p8
   let p10:=nn (fun hu=>k25 p0 hu p9)
   let p11:=fun hu=>k227 p10 hu
   let p12:=fun hu=>k425 hu p0 a1
   let p13:=nn (fun hu=>k47 hu p11 p12)
   let p14:=fun hu=>k187 p4 hu
   let p15:=fun hu=>k477 hu a3
   let p16:=fun hu=>k510 p4 hu a3
   let p17:=fun hu=>k505 hu a3
   let p18:=fun hu=>k372 hu a3
   let p19:=nn (fun hu=>k77 p17 p18 hu)
   let p20:=fun hu=>k289 hu p19
   let p21:=nn (fun hu=>k40 p16 hu p20)
   let p22:=fun hu=>k103 hu a3
   let p23:=nn (fun hu=>k464 p14 p5 p9 p15 p11 p21 hu p16 p22)
   k303 p13 p23
  have k513:c 25 ≠ 0 → c 39 ≠ 0 → c 45 ≠ 2 → c 56 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k506 hu a3
   let p1:=fun hu=>k511 hu a3
   let p2:=nn (fun hu=>k17 p0 p1 hu)
   let p3:=fun hu=>k505 hu a3
   let p4:=fun hu=>k372 hu a3
   let p5:=nn (fun hu=>k77 p3 p4 hu)
   let p6:=fun hu=>k364 hu p5
   let p7:=fun hu=>k289 hu p5
   let p8:=fun hu=>k510 p2 hu a3
   let p9:=nn (fun hu=>k40 p8 hu p7)
   let p10:=fun hu=>k285 p9 hu
   let p11:=nn (fun hu=>k42 a0 p10 hu)
   let p12:=fun hu=>k187 p2 hu
   let p13:=fun hu=>k103 hu a3
   let p14:=fun hu=>k458 hu p11 p12 p13
   let p15:=fun hu=>k121 hu p11
   let p16:=fun hu=>k477 hu a3
   k497 a1 a0 a2 p2 p6 p7 p14 p15 p16
  have k514:c 44 ≠ 0 → c 43 ≠ 0 → c 56 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k506 hu a2
   let p1:=fun hu=>k511 hu a2
   let p2:=nn (fun hu=>k17 p0 p1 hu)
   let p3:=fun hu=>k187 p2 hu
   let p4:=fun hu=>k184 p2 hu
   let p5:=fun hu=>k477 hu a2
   let p6:=fun hu=>k505 hu a2
   let p7:=fun hu=>k372 hu a2
   let p8:=nn (fun hu=>k77 p6 p7 hu)
   let p9:=fun hu=>k364 hu p8
   let p10:=nn (fun hu=>k72 a0 hu p9)
   let p11:=fun hu=>k304 hu p10
   let p12:=fun hu=>k508 a0 hu a2
   let p13:=fun hu=>k289 hu p8
   let p14:=nn (fun hu=>k40 p12 hu p13)
   let p15:=fun hu=>k103 hu a2
   let p16:=nn (fun hu=>k464 p3 p4 hu p5 p11 p14 a0 p12 p15)
   let p17:=fun hu=>k360 hu p10
   let p18:=nn (fun hu=>k70 a1 p17 hu)
   k234 p16 p18
  have k515:c 45 ≠ 2 → c 43 ≠ 0 → c 56 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k514 hu a1 a2)
   let p1:=fun hu=>k273 hu p0
   let p2:=fun hu=>k512 hu a0 a1 a2
   let p3:=nn (fun hu=>k513 hu p2 a0 a2)
   let p4:=fun hu=>k284 hu p3
   let p5:=fun hu=>k505 hu a2
   let p6:=fun hu=>k372 hu a2
   let p7:=nn (fun hu=>k77 p5 p6 hu)
   let p8:=fun hu=>k289 hu p7
   let p9:=nn (fun hu=>k40 p4 hu p8)
   let p10:=fun hu=>k269 hu p9
   let p11:=fun hu=>k177 hu p3
   let p12:=fun hu=>k391 hu
   let p13:=nn (fun hu=>k16 p11 p12 hu)
   let p14:=fun hu=>k176 p13 hu
   k36 p1 p10 p14
  have k516:c 43 ≠ 0 → c 56 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k391 hu
   let p1:=nn (fun hu=>k514 hu a0 a1)
   let p2:=fun hu=>k273 hu p1
   let p3:=fun hu=>k506 hu a1
   let p4:=fun hu=>k511 hu a1
   let p5:=nn (fun hu=>k17 p3 p4 hu)
   let p6:=fun hu=>k510 p5 hu a1
   let p7:=fun hu=>k505 hu a1
   let p8:=fun hu=>k372 hu a1
   let p9:=nn (fun hu=>k77 p7 p8 hu)
   let p10:=fun hu=>k289 hu p9
   let p11:=nn (fun hu=>k40 p6 hu p10)
   let p12:=fun hu=>k269 hu p11
   let p13:=nn (fun hu=>k36 p2 p12 hu)
   let p14:=fun hu=>k176 hu p13
   let p15:=nn (fun hu=>k16 hu p0 p14)
   let p16:=fun hu=>k177 p15 hu
   let p17:=fun hu=>k285 p11 hu
   let p18:=nn (fun hu=>k42 p16 p17 hu)
   let p19:=fun hu=>k121 hu p18
   let p20:=nn (fun hu=>k515 hu a0 a1)
   let p21:=fun hu=>k339 hu p20
   let p22:=fun hu=>k75 hu p20
   let p23:=fun hu=>k477 hu a1
   let p24:=fun hu=>k437 hu p21 p22 p23
   let p25:=fun hu=>k103 hu a1
   let p26:=fun hu=>k499 hu p19 p24 p25
   let p27:=fun hu=>k411 hu p26 p21 p24
   k494 p18 p27 p26 p5
  have k517:c 56 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k516 hu a0)
   let p1:=fun hu=>k359 p0 hu
   let p2:=fun hu=>k477 hu a0
   let p3:=fun hu=>k140 hu p0
   let p4:=fun hu=>k103 hu a0
   let p5:=nn (fun hu=>k439 p2 p3 p4 p1 hu)
   k508 p1 p5 a0
  have k518:c 0 ≠ 1 → c 16 ≠ 0 → c 22 ≠ 1 → c 25 ≠ 0 → c 39 = 2 → c 43 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k140 hu a5
   let p1:=fun hu=>k359 a5 hu
   let p2:=nn (fun hu=>k439 a2 p0 a0 p1 hu)
   let p3:=fun hu=>k96 hu p2
   let p4:=nn (fun hu=>k2 p3 a0 hu)
   let p5:=fun hu=>k92 p4 hu
   let p6:=fun hu=>k499 hu p5 a1 a0
   let p7:=fun hu=>k351 a4 hu
   let p8:=nn (fun hu=>k64 hu p6 p7)
   let p9:=fun hu=>k125 hu p8
   let p10:=nn (fun hu=>k6 p9 hu p5)
   let p11:=fun hu=>k120 p10 hu
   let p12:=fun hu=>k324 hu a5
   let p13:=nn (fun hu=>k410 a4 p12 hu p6)
   let p14:=fun hu=>k115 p13 hu
   let p15:=fun hu=>k419 hu p14 p7 p9
   k42 a3 p11 p15
  have k519:c 22 ≠ 1 → c 25 ≠ 0 → c 24 ≠ 2 → c 47 ≠ 1 → c 39 = 2 → c 35 ≠ 2 → c 45 ≠ 0 → c 43 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k437 hu a5 a6 a0
   let p1:=nn (fun hu=>k518 hu p0 a0 a1 a4 a7)
   let p2:=fun hu=>k94 p1 hu
   let p3:=nn (fun hu=>k28 p0 p2 hu)
   let p4:=fun hu=>k240 p3 hu
   let p5:=nn (fun hu=>k37 hu a0 p4)
   let p6:=fun hu=>k278 p5 hu
   let p7:=fun hu=>k100 p1 hu
   let p8:=fun hu=>k97 p1 hu
   let p9:=nn (fun hu=>k40 hu p8 a2)
   let p10:=fun hu=>k287 p9 hu
   let p11:=nn (fun hu=>k77 p10 a3 hu)
   let p12:=fun hu=>k370 p11 hu
   k86 p6 p7 p12
  have k520:c 47 = 2 → c 22 = 1 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k279 a1 hu
   let p1:=fun hu=>k370 a0 hu
   let p2:=nn (fun hu=>k86 hu p0 p1)
   let p3:=fun hu=>k379 hu p2
   let p4:=fun hu=>k145 hu a0
   let p5:=nn (fun hu=>k8 a2 hu p4)
   let p6:=fun hu=>k147 p5 hu
   let p7:=fun hu=>k389 hu
   let p8:=fun hu=>k276 a1 hu
   let p9:=nn (fun hu=>k78 p7 p8 hu)
   let p10:=fun hu=>k375 p9 hu
   k84 p3 p6 p10
  have k521:c 45 = 2 → c 39 ≠ 0 → c 43 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k359 a2 hu
   let p1:=fun hu=>k140 hu a2
   let p2:=fun hu=>k392 hu
   let p3:=fun hu=>k260 hu a0
   let p4:=nn (fun hu=>k34 hu p2 p3)
   let p5:=fun hu=>k257 p4 hu
   let p6:=fun hu=>k232 hu a2
   let p7:=fun hu=>k237 hu a0
   let p8:=nn (fun hu=>k25 p6 hu p7)
   let p9:=fun hu=>k227 p8 hu
   let p10:=nn (fun hu=>k47 p5 p9 hu)
   let p11:=fun hu=>k305 p10 hu
   let p12:=nn (fun hu=>k72 p0 hu p11)
   let p13:=fun hu=>k363 p12 hu
   let p14:=fun hu=>k391 hu
   let p15:=fun hu=>k396 hu
   let p16:=fun hu=>k302 p10 hu
   let p17:=nn (fun hu=>k56 hu p15 p16)
   let p18:=fun hu=>k271 hu p17
   let p19:=fun hu=>k274 hu p12
   let p20:=nn (fun hu=>k36 p18 p19 hu)
   let p21:=fun hu=>k176 hu p20
   let p22:=nn (fun hu=>k16 hu p14 p21)
   let p23:=fun hu=>k177 p22 hu
   let p24:=fun hu=>k270 p20 hu
   let p25:=fun hu=>k230 p8 hu
   let p26:=nn (fun hu=>k62 a1 p25 hu)
   let p27:=fun hu=>k339 hu a0
   let p28:=fun hu=>k75 hu a0
   let p29:=nn (fun hu=>k519 hu p23 p24 p13 p26 p27 p28 a2)
   let p30:=fun hu=>k520 hu p29 p1
   let p31:=nn (fun hu=>k77 hu p13 p30)
   let p32:=fun hu=>k287 hu p31
   let p33:=nn (fun hu=>k40 p32 hu p24)
   let p34:=fun hu=>k97 hu p33
   let p35:=fun hu=>k368 p31 hu
   let p36:=fun hu=>k279 p29 hu
   let p37:=nn (fun hu=>k86 p35 p36 hu)
   let p38:=fun hu=>k101 hu p37
   let p39:=nn (fun hu=>k2 hu p34 p38)
   let p40:=fun hu=>k93 p39 hu
   let p41:=fun hu=>k90 p39 hu
   k414 a0 p0 p1 p32 p40 p41
  have k522:c 22 = 1 → c 39 ≠ 0 → c 43 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k232 hu a2
   let p1:=fun hu=>k395 hu
   let p2:=fun hu=>k389 hu
   let p3:=fun hu=>k276 a0 hu
   let p4:=nn (fun hu=>k78 p2 p3 hu)
   let p5:=fun hu=>k319 hu p4
   let p6:=nn (fun hu=>k51 hu p1 p5)
   let p7:=fun hu=>k216 hu p6
   let p8:=fun hu=>k212 hu a0
   let p9:=nn (fun hu=>k22 p7 p8 hu)
   let p10:=fun hu=>k219 p9 hu
   let p11:=fun hu=>k418 hu p10 p7
   let p12:=fun hu=>k521 hu a1 a2
   let p13:=nn (fun hu=>k74 p11 hu p12)
   let p14:=fun hu=>k236 hu p13
   let p15:=nn (fun hu=>k25 p0 p14 hu)
   let p16:=fun hu=>k231 p15 hu
   let p17:=nn (fun hu=>k62 a1 hu p16)
   let p18:=fun hu=>k359 a2 hu
   let p19:=fun hu=>k140 hu a2
   let p20:=fun hu=>k350 p17 hu
   let p21:=nn (fun hu=>k428 p10 hu p7 p12)
   let p22:=fun hu=>k241 hu p21
   let p23:=fun hu=>k239 hu a0
   let p24:=nn (fun hu=>k28 p22 p23 hu)
   let p25:=fun hu=>k246 p24 hu
   let p26:=nn (fun hu=>k64 hu p20 p25)
   let p27:=fun hu=>k125 hu p26
   let p28:=nn (fun hu=>k416 p17 a1 p18 p19 hu p27)
   let p29:=fun hu=>k96 hu p28
   let p30:=fun hu=>k95 hu p24
   let p31:=nn (fun hu=>k2 p29 hu p30)
   let p32:=fun hu=>k324 hu a2
   let p33:=fun hu=>k322 hu p17
   let p34:=nn (fun hu=>k52 p32 p33 hu)
   let p35:=fun hu=>k184 hu p34
   let p36:=nn (fun hu=>k408 hu p35 p33 a1 p27)
   let p37:=fun hu=>k124 hu p36
   let p38:=nn (fun hu=>k6 p27 hu p37)
   k91 p31 p38
  have k523:c 0 = 1 → c 10 ≠ 2 → c 40 ≠ 1 → c 32 ≠ 1 → c 16 ≠ 0 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k94 a0 hu
   let p1:=nn (fun hu=>k28 a4 p0 hu)
   let p2:=fun hu=>k246 p1 hu
   let p3:=nn (fun hu=>k64 hu a2 p2)
   let p4:=fun hu=>k125 hu p3
   let p5:=fun hu=>k91 a0 hu
   let p6:=nn (fun hu=>k6 p4 p5 hu)
   let p7:=nn (fun hu=>k408 hu a1 a3 a5 p4)
   k124 p6 p7
  have k524:c 0 ≠ 1 → c 39 ≠ 0 → c 43 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k522 hu a1 a2
   let p2:=fun hu=>k140 hu a2
   let p3:=fun hu=>k359 a2 hu
   let p4:=nn (fun hu=>k439 p1 p2 a0 p3 hu)
   let p5:=fun hu=>k287 p4 hu
   let p6:=fun hu=>k268 hu p4
   let p7:=fun hu=>k232 hu a2
   let p8:=fun hu=>k521 hu a1 a2
   let p9:=fun hu=>k425 hu p7 p8
   let p10:=fun hu=>k429 hu p9 p3
   let p11:=nn (fun hu=>k36 p6 hu p10)
   let p12:=fun hu=>k274 p11 hu
   let p13:=nn (fun hu=>k72 p3 p12 hu)
   let p14:=fun hu=>k364 p13 hu
   let p15:=nn (fun hu=>k77 p5 hu p14)
   let p16:=fun hu=>k369 p15 hu
   let p17:=fun hu=>k96 hu p4
   let p18:=nn (fun hu=>k2 p17 a0 hu)
   let p19:=fun hu=>k101 p18 hu
   let p20:=nn (fun hu=>k86 hu p16 p19)
   let p21:=fun hu=>k379 hu p20
   let p22:=fun hu=>k144 hu p15
   let p23:=nn (fun hu=>k8 p2 p22 hu)
   let p24:=fun hu=>k148 p23 hu
   let p25:=nn (fun hu=>k84 p21 hu p24)
   let p26:=fun hu=>k374 hu p25
   let p27:=fun hu=>k278 hu p20
   let p28:=nn (fun hu=>k37 p27 p1 hu)
   let p29:=fun hu=>k277 p28 hu
   k78 p0 p26 p29
  have k525:c 16 ≠ 0 → c 39 ≠ 0 → c 43 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k524 hu a1 a2)
   let p1:=fun hu=>k232 hu a2
   let p2:=fun hu=>k94 p0 hu
   let p3:=nn (fun hu=>k28 a0 p2 hu)
   let p4:=fun hu=>k243 p3 hu
   let p5:=fun hu=>k522 hu a1 a2
   let p6:=fun hu=>k240 p3 hu
   let p7:=nn (fun hu=>k37 hu p5 p6)
   let p8:=fun hu=>k211 hu p7
   let p9:=fun hu=>k418 hu p4 p8
   let p10:=fun hu=>k521 hu a1 a2
   let p11:=nn (fun hu=>k74 p9 hu p10)
   let p12:=fun hu=>k236 hu p11
   let p13:=nn (fun hu=>k25 p1 p12 hu)
   let p14:=fun hu=>k231 p13 hu
   let p15:=nn (fun hu=>k62 a1 hu p14)
   let p16:=fun hu=>k350 p15 hu
   let p17:=fun hu=>k322 hu p15
   let p18:=nn (fun hu=>k523 p0 hu p16 p17 a0 a1)
   let p19:=fun hu=>k324 hu a2
   let p20:=nn (fun hu=>k52 p19 p17 hu)
   k184 p18 p20
  have k526:c 39 ≠ 0 → c 43 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k524 hu a0 a1)
   let p1:=fun hu=>k97 p0 hu
   let p2:=fun hu=>k100 p0 hu
   let p3:=nn (fun hu=>k525 hu a0 a1)
   let p4:=fun hu=>k238 p3 hu
   let p5:=fun hu=>k522 hu a0 a1
   let p6:=nn (fun hu=>k37 p4 p5 hu)
   let p7:=fun hu=>k280 p6 hu
   let p8:=nn (fun hu=>k86 hu p2 p7)
   let p9:=fun hu=>k368 hu p8
   let p10:=fun hu=>k140 hu a1
   let p11:=fun hu=>k379 hu p8
   let p12:=fun hu=>k389 hu
   let p13:=fun hu=>k277 p6 hu
   let p14:=nn (fun hu=>k78 p12 hu p13)
   let p15:=fun hu=>k374 p14 hu
   let p16:=nn (fun hu=>k84 p11 p15 hu)
   let p17:=fun hu=>k148 hu p16
   let p18:=nn (fun hu=>k8 p10 hu p17)
   let p19:=fun hu=>k144 p18 hu
   let p20:=nn (fun hu=>k77 p9 p19 hu)
   let p21:=fun hu=>k289 hu p20
   let p22:=nn (fun hu=>k40 hu p1 p21)
   let p23:=fun hu=>k268 hu p22
   let p24:=fun hu=>k359 a1 hu
   let p25:=fun hu=>k364 hu p20
   let p26:=nn (fun hu=>k72 p24 hu p25)
   let p27:=fun hu=>k274 hu p26
   let p28:=fun hu=>k232 hu a1
   let p29:=fun hu=>k521 hu a0 a1
   let p30:=fun hu=>k425 hu p28 p29
   let p31:=fun hu=>k429 hu p30 p24
   k36 p23 p27 p31
  have k527:c 16 = 0 → c 0 = 1 → c 22 ≠ 1 → c 43 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k97 a1 hu
   let p1:=fun hu=>k100 a1 hu
   let p2:=fun hu=>k238 a0 hu
   let p3:=nn (fun hu=>k37 p2 a2 hu)
   let p4:=fun hu=>k280 p3 hu
   let p5:=nn (fun hu=>k86 hu p1 p4)
   let p6:=fun hu=>k368 hu p5
   let p7:=fun hu=>k140 hu a3
   let p8:=fun hu=>k379 hu p5
   let p9:=fun hu=>k389 hu
   let p10:=fun hu=>k277 p3 hu
   let p11:=nn (fun hu=>k78 p9 hu p10)
   let p12:=fun hu=>k374 p11 hu
   let p13:=nn (fun hu=>k84 p8 p12 hu)
   let p14:=fun hu=>k148 hu p13
   let p15:=nn (fun hu=>k8 p7 hu p14)
   let p16:=fun hu=>k144 p15 hu
   let p17:=nn (fun hu=>k77 p6 p16 hu)
   let p18:=fun hu=>k289 hu p17
   let p19:=nn (fun hu=>k40 hu p0 p18)
   let p20:=fun hu=>k268 hu p19
   let p21:=fun hu=>k359 a3 hu
   let p22:=fun hu=>k364 hu p17
   let p23:=nn (fun hu=>k72 p21 hu p22)
   let p24:=fun hu=>k274 hu p23
   let p25:=nn (fun hu=>k526 hu a3)
   let p26:=fun hu=>k29 a0 hu
   let p27:=fun hu=>k436 p25 hu p26 a2
   let p28:=fun hu=>k429 hu p27 p21
   k36 p20 p24 p28
  have k528:c 0 = 1 → c 22 ≠ 1 → c 43 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k359 a2 hu
   let p1:=fun hu=>k392 hu
   let p2:=fun hu=>k527 hu a0 a1 a2
   let p3:=fun hu=>k94 a0 hu
   let p4:=nn (fun hu=>k28 p2 p3 hu)
   let p5:=fun hu=>k243 p4 hu
   let p6:=nn (fun hu=>k526 hu a2)
   let p7:=fun hu=>k334 hu p6
   let p8:=fun hu=>k240 p4 hu
   let p9:=nn (fun hu=>k37 hu a1 p8)
   let p10:=fun hu=>k211 hu p9
   let p11:=nn (fun hu=>k428 p5 p7 p10 hu)
   let p12:=fun hu=>k260 hu p11
   let p13:=nn (fun hu=>k34 hu p1 p12)
   let p14:=fun hu=>k257 p13 hu
   let p15:=fun hu=>k232 hu a2
   let p16:=fun hu=>k237 hu p11
   let p17:=nn (fun hu=>k25 p15 hu p16)
   let p18:=fun hu=>k227 p17 hu
   let p19:=nn (fun hu=>k47 p14 p18 hu)
   let p20:=fun hu=>k305 p19 hu
   let p21:=nn (fun hu=>k72 p0 hu p20)
   let p22:=fun hu=>k363 p21 hu
   let p23:=fun hu=>k278 p9 hu
   let p24:=fun hu=>k100 a0 hu
   let p25:=nn (fun hu=>k86 p23 p24 hu)
   let p26:=fun hu=>k370 hu p25
   let p27:=nn (fun hu=>k77 hu p22 p26)
   let p28:=fun hu=>k287 hu p27
   let p29:=fun hu=>k97 a0 hu
   let p30:=fun hu=>k396 hu
   let p31:=fun hu=>k302 p19 hu
   let p32:=nn (fun hu=>k56 hu p30 p31)
   let p33:=fun hu=>k271 hu p32
   let p34:=fun hu=>k274 hu p21
   let p35:=nn (fun hu=>k36 p33 p34 hu)
   let p36:=fun hu=>k270 p35 hu
   k40 p28 p29 p36
  have k529:c 22 ≠ 1 → c 43 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k140 hu a1
   let p2:=fun hu=>k528 hu a0 a1
   let p3:=fun hu=>k359 a1 hu
   let p4:=nn (fun hu=>k439 a0 p1 p2 p3 hu)
   let p5:=fun hu=>k287 p4 hu
   let p6:=fun hu=>k268 hu p4
   let p7:=nn (fun hu=>k526 hu a1)
   let p8:=fun hu=>k96 hu p4
   let p9:=nn (fun hu=>k2 p8 p2 hu)
   let p10:=fun hu=>k95 p9 hu
   let p11:=fun hu=>k436 p7 hu p10 a0
   let p12:=fun hu=>k429 hu p11 p3
   let p13:=nn (fun hu=>k36 p6 hu p12)
   let p14:=fun hu=>k274 p13 hu
   let p15:=nn (fun hu=>k72 p3 p14 hu)
   let p16:=fun hu=>k364 p15 hu
   let p17:=nn (fun hu=>k77 p5 hu p16)
   let p18:=fun hu=>k369 p17 hu
   let p19:=fun hu=>k101 p9 hu
   let p20:=nn (fun hu=>k86 hu p18 p19)
   let p21:=fun hu=>k379 hu p20
   let p22:=fun hu=>k144 hu p17
   let p23:=nn (fun hu=>k8 p1 p22 hu)
   let p24:=fun hu=>k148 p23 hu
   let p25:=nn (fun hu=>k84 p21 hu p24)
   let p26:=fun hu=>k374 hu p25
   let p27:=fun hu=>k278 hu p20
   let p28:=nn (fun hu=>k37 p27 a0 hu)
   let p29:=fun hu=>k277 p28 hu
   k78 p0 p26 p29
  have k530:c 43 = 0 → False :=fun a0=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k389 hu
   let p2:=nn (fun hu=>k529 hu a0)
   let p3:=fun hu=>k276 p2 hu
   let p4:=nn (fun hu=>k78 p1 p3 hu)
   let p5:=fun hu=>k319 hu p4
   let p6:=nn (fun hu=>k51 hu p0 p5)
   let p7:=fun hu=>k216 hu p6
   let p8:=fun hu=>k212 hu p2
   let p9:=nn (fun hu=>k22 p7 p8 hu)
   let p10:=fun hu=>k219 p9 hu
   let p11:=nn (fun hu=>k526 hu a0)
   let p12:=fun hu=>k334 hu p11
   let p13:=nn (fun hu=>k428 p10 p12 p7 hu)
   let p14:=fun hu=>k359 a0 hu
   let p15:=fun hu=>k140 hu a0
   let p16:=fun hu=>k392 hu
   let p17:=fun hu=>k260 hu p13
   let p18:=nn (fun hu=>k34 hu p16 p17)
   let p19:=fun hu=>k257 p18 hu
   let p20:=fun hu=>k232 hu a0
   let p21:=fun hu=>k237 hu p13
   let p22:=nn (fun hu=>k25 p20 hu p21)
   let p23:=fun hu=>k227 p22 hu
   let p24:=nn (fun hu=>k47 p19 p23 hu)
   let p25:=fun hu=>k305 p24 hu
   let p26:=nn (fun hu=>k72 p14 hu p25)
   let p27:=fun hu=>k363 p26 hu
   let p28:=fun hu=>k520 hu p2 p15
   let p29:=nn (fun hu=>k77 hu p27 p28)
   let p30:=fun hu=>k287 hu p29
   let p31:=fun hu=>k396 hu
   let p32:=fun hu=>k302 p24 hu
   let p33:=nn (fun hu=>k56 hu p31 p32)
   let p34:=fun hu=>k271 hu p33
   let p35:=fun hu=>k274 hu p26
   let p36:=nn (fun hu=>k36 p34 p35 hu)
   let p37:=fun hu=>k270 p36 hu
   let p38:=nn (fun hu=>k40 p30 hu p37)
   let p39:=fun hu=>k97 hu p38
   let p40:=fun hu=>k368 p29 hu
   let p41:=fun hu=>k279 p2 hu
   let p42:=nn (fun hu=>k86 p40 p41 hu)
   let p43:=fun hu=>k101 hu p42
   let p44:=nn (fun hu=>k2 hu p39 p43)
   let p45:=fun hu=>k93 p44 hu
   let p46:=fun hu=>k90 p44 hu
   k414 p13 p14 p15 p30 p45 p46
  have k531:c 47 = 0 → c 44 ≠ 0 → c 24 ≠ 0 → c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k276 a4 hu
   let p3:=nn (fun hu=>k78 p1 p2 hu)
   let p4:=fun hu=>k319 hu p3
   let p5:=nn (fun hu=>k51 hu p0 p4)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k143 hu a0
   let p8:=fun hu=>k368 a0 hu
   let p9:=fun hu=>k279 a4 hu
   let p10:=nn (fun hu=>k86 p8 p9 hu)
   let p11:=fun hu=>k101 hu p10
   let p12:=nn (fun hu=>k2 hu a3 p11)
   let p13:=fun hu=>k93 p12 hu
   let p14:=fun hu=>k90 p12 hu
   k430 p6 a1 p7 a2 p13 p14
  have k532:c 39 = 0 → c 15 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k276 a2 hu
   let p3:=nn (fun hu=>k78 p1 p2 hu)
   let p4:=fun hu=>k319 hu p3
   let p5:=nn (fun hu=>k51 hu p0 p4)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k212 hu a2
   let p8:=nn (fun hu=>k22 p6 p7 hu)
   let p9:=fun hu=>k334 hu a0
   let p10:=fun hu=>k229 hu a0
   let p11:=nn (fun hu=>k25 p10 a1 hu)
   let p12:=fun hu=>k237 p11 hu
   let p13:=nn (fun hu=>k428 hu p9 p6 p12)
   k219 p8 p13
  have k533:c 53 = 2 → c 49 ≠ 0 → c 36 ≠ 1 → c 46 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k378 hu a0
   let p1:=nn (fun hu=>k79 a1 hu p0)
   let p2:=fun hu=>k366 hu p1
   let p3:=nn (fun hu=>k76 hu p2 a3)
   let p4:=fun hu=>k197 hu p3
   let p5:=fun hu=>k345 hu a0
   let p6:=nn (fun hu=>k58 hu a2 p5)
   let p7:=fun hu=>k152 hu p6
   let p8:=fun hu=>k156 hu p1
   let p9:=nn (fun hu=>k11 p7 p8 hu)
   let p10:=fun hu=>k151 p9 hu
   k19 p4 a4 p10
  have k534:c 57 = 1 → c 36 ≠ 1 → c 42 ≠ 2 → c 12 = 2 → c 11 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k383 hu a0
   let p1:=fun hu=>k173 hu a0
   let p2:=fun hu=>k165 hu a3
   let p3:=nn (fun hu=>k13 hu p1 p2)
   let p4:=fun hu=>k169 p3 hu
   let p5:=fun hu=>k207 a3 hu
   let p6:=fun hu=>k533 hu p4 a1 p5 a4
   let p7:=nn (fun hu=>k85 hu p0 p6)
   let p8:=fun hu=>k309 hu p7
   let p9:=nn (fun hu=>k48 p8 hu a5)
   let p10:=fun hu=>k307 p9 hu
   let p11:=nn (fun hu=>k67 hu p10 a2)
   let p12:=fun hu=>k353 p11 hu
   let p13:=fun hu=>k166 p3 hu
   let p14:=fun hu=>k356 p11 hu
   let p15:=fun hu=>k210 a3 hu
   let p16:=nn (fun hu=>k83 p14 hu p15)
   let p17:=fun hu=>k254 hu p16
   let p18:=nn (fun hu=>k30 p13 p17 hu)
   let p19:=fun hu=>k252 p18 hu
   let p20:=nn (fun hu=>k81 p12 hu p19)
   let p21:=fun hu=>k266 hu p20
   let p22:=fun hu=>k343 hu p7
   let p23:=nn (fun hu=>k58 p22 a1 hu)
   let p24:=fun hu=>k264 hu p23
   let p25:=nn (fun hu=>k35 hu p21 p24)
   let p26:=fun hu=>k191 hu p25
   let p27:=fun hu=>k331 hu a0
   let p28:=fun hu=>k249 p18 hu
   let p29:=nn (fun hu=>k53 hu p27 p28)
   let p30:=fun hu=>k327 p29 hu
   let p31:=fun hu=>k347 hu p20
   let p32:=nn (fun hu=>k61 p30 p31 hu)
   let p33:=fun hu=>k196 hu p32
   k19 p26 a4 p33
  have k535:c 42 = 0 → c 53 ≠ 0 → c 36 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 hu a0
   let p1:=nn (fun hu=>k48 p0 hu a3)
   let p2:=fun hu=>k310 p1 hu
   let p3:=fun hu=>k340 hu a0
   let p4:=nn (fun hu=>k58 p3 a2 hu)
   let p5:=fun hu=>k345 p4 hu
   k85 a1 p2 p5
  have k536:c 36 ≠ 1 → c 42 ≠ 2 → c 12 = 2 → c 11 ≠ 1 → c 57 ≠ 2 → c 28 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k534 hu a0 a1 a2 a3 a5
   let p1:=nn (fun hu=>k88 hu p0 a4)
   let p2:=fun hu=>k330 hu p1
   let p3:=fun hu=>k382 hu p1
   let p4:=fun hu=>k535 hu p3 a0 a5
   let p5:=nn (fun hu=>k67 p4 hu a1)
   let p6:=fun hu=>k357 p5 hu
   let p7:=fun hu=>k210 a2 hu
   let p8:=nn (fun hu=>k83 hu p6 p7)
   let p9:=fun hu=>k253 hu p8
   let p10:=fun hu=>k172 hu p1
   let p11:=fun hu=>k165 hu a2
   let p12:=nn (fun hu=>k13 p10 hu p11)
   let p13:=fun hu=>k167 p12 hu
   let p14:=nn (fun hu=>k30 p9 p13 hu)
   let p15:=fun hu=>k249 p14 hu
   let p16:=nn (fun hu=>k53 p2 hu p15)
   let p17:=fun hu=>k221 hu p16
   let p18:=nn (fun hu=>k23 hu p17 a6)
   let p19:=fun hu=>k188 hu p18
   let p20:=fun hu=>k354 p5 hu
   let p21:=fun hu=>k252 p14 hu
   let p22:=nn (fun hu=>k81 hu p20 p21)
   let p23:=fun hu=>k346 hu p22
   let p24:=fun hu=>k328 p16 hu
   let p25:=nn (fun hu=>k61 p23 p24 hu)
   let p26:=fun hu=>k196 hu p25
   k19 p19 a3 p26
  have k537:c 57 = 0 → c 49 ≠ 2 → c 50 ≠ 0 → c 20 ≠ 1 → c 6 ≠ 1 → c 8 ≠ 2 → c 11 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k172 hu a0
   let p1:=nn (fun hu=>k13 p0 hu a5)
   let p2:=fun hu=>k170 p1 hu
   let p3:=nn (fun hu=>k79 hu p2 a1)
   let p4:=fun hu=>k155 hu p3
   let p5:=nn (fun hu=>k11 p4 a4 hu)
   let p6:=fun hu=>k151 p5 hu
   let p7:=nn (fun hu=>k19 hu a6 p6)
   let p8:=fun hu=>k194 p7 hu
   let p9:=fun hu=>k191 p7 hu
   let p10:=nn (fun hu=>k35 p9 a3 hu)
   let p11:=fun hu=>k267 p10 hu
   let p12:=nn (fun hu=>k81 a2 hu p11)
   let p13:=fun hu=>k347 hu p12
   let p14:=fun hu=>k330 hu a0
   let p15:=fun hu=>k188 p7 hu
   let p16:=nn (fun hu=>k23 p15 hu a7)
   let p17:=fun hu=>k221 p16 hu
   let p18:=nn (fun hu=>k53 p14 p17 hu)
   let p19:=fun hu=>k329 p18 hu
   k61 p8 p13 p19
  have k538:c 49 ≠ 2 → c 17 ≠ 1 → c 50 ≠ 0 → c 20 ≠ 1 → c 6 ≠ 1 → c 12 = 2 → c 11 ≠ 1 → c 57 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k165 hu a5
   let p1:=fun hu=>k537 hu a0 a2 a3 a4 p0 a6 a8
   let p2:=nn (fun hu=>k88 p1 hu a7)
   let p3:=fun hu=>k173 hu p2
   let p4:=nn (fun hu=>k13 hu p3 p0)
   let p5:=fun hu=>k169 p4 hu
   let p6:=nn (fun hu=>k79 p5 hu a0)
   let p7:=fun hu=>k366 hu p6
   let p8:=fun hu=>k207 a5 hu
   let p9:=nn (fun hu=>k76 hu p7 p8)
   let p10:=fun hu=>k197 hu p9
   let p11:=nn (fun hu=>k19 p10 a6 hu)
   let p12:=fun hu=>k331 hu p2
   let p13:=fun hu=>k166 p4 hu
   let p14:=nn (fun hu=>k30 p13 a1 hu)
   let p15:=fun hu=>k249 p14 hu
   let p16:=nn (fun hu=>k53 hu p12 p15)
   let p17:=fun hu=>k327 p16 hu
   let p18:=fun hu=>k252 p14 hu
   let p19:=nn (fun hu=>k81 a2 hu p18)
   let p20:=fun hu=>k347 hu p19
   let p21:=nn (fun hu=>k61 p17 p20 hu)
   k196 p11 p21
  have k539:c 42 ≠ 2 → c 12 = 2 → c 11 ≠ 1 → c 57 ≠ 2 → c 28 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k536 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k344 p0 hu
   let p2:=fun hu=>k341 p0 hu
   let p3:=nn (fun hu=>k67 hu p2 a0)
   let p4:=fun hu=>k356 p3 hu
   let p5:=fun hu=>k210 a1 hu
   let p6:=nn (fun hu=>k83 p4 hu p5)
   let p7:=fun hu=>k254 hu p6
   let p8:=fun hu=>k353 p3 hu
   let p9:=fun hu=>k263 hu p0
   let p10:=fun hu=>k153 hu p0
   let p11:=nn (fun hu=>k538 hu p7 p8 p9 p10 a1 a2 a3 a5)
   let p12:=fun hu=>k378 p11 hu
   let p13:=nn (fun hu=>k85 hu p1 p12)
   let p14:=fun hu=>k382 p13 hu
   let p15:=nn (fun hu=>k88 p14 hu a3)
   let p16:=fun hu=>k331 hu p15
   let p17:=fun hu=>k173 hu p15
   let p18:=fun hu=>k165 hu a1
   let p19:=nn (fun hu=>k13 hu p17 p18)
   let p20:=fun hu=>k166 p19 hu
   let p21:=nn (fun hu=>k30 p20 p7 hu)
   let p22:=fun hu=>k249 p21 hu
   let p23:=nn (fun hu=>k53 hu p16 p22)
   let p24:=fun hu=>k327 p23 hu
   let p25:=fun hu=>k252 p21 hu
   let p26:=nn (fun hu=>k81 p8 hu p25)
   let p27:=fun hu=>k347 hu p26
   let p28:=fun hu=>k157 hu p11
   let p29:=nn (fun hu=>k11 hu p10 p28)
   let p30:=fun hu=>k149 p29 hu
   let p31:=nn (fun hu=>k19 p30 a2 hu)
   let p32:=fun hu=>k196 p31 hu
   k61 p24 p27 p32
  have k540:c 11 = 2 → c 17 ≠ 0 → c 33 ≠ 1 → c 20 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=nn (fun hu=>k35 hu a3 p0)
   let p2:=fun hu=>k265 p1 hu
   let p3:=nn (fun hu=>k81 p2 hu a4)
   let p4:=fun hu=>k347 hu p3
   let p5:=fun hu=>k196 a0 hu
   let p6:=nn (fun hu=>k61 hu p4 p5)
   let p7:=fun hu=>k327 hu p6
   let p8:=fun hu=>k251 hu p3
   let p9:=nn (fun hu=>k30 a1 p8 hu)
   let p10:=fun hu=>k249 p9 hu
   k53 p7 a2 p10
  have k541:c 57 = 1 → c 36 = 1 → c 50 ≠ 2 → c 46 ≠ 2 → c 8 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k13 hu p0 a4)
   let p2:=fun hu=>k169 p1 hu
   let p3:=fun hu=>k166 p1 hu
   let p4:=fun hu=>k331 hu a0
   let p5:=fun hu=>k263 hu a1
   let p6:=fun hu=>k540 hu p3 p4 p5 a2
   let p7:=nn (fun hu=>k19 hu a5 p6)
   let p8:=fun hu=>k197 p7 hu
   let p9:=nn (fun hu=>k76 p8 hu a3)
   let p10:=fun hu=>k366 p9 hu
   let p11:=fun hu=>k149 hu p7
   let p12:=fun hu=>k153 hu a1
   let p13:=nn (fun hu=>k11 p11 p12 hu)
   let p14:=fun hu=>k157 p13 hu
   k79 p2 p10 p14
  have k542:c 36 = 1 → c 50 ≠ 2 → c 12 = 2 → c 11 ≠ 1 → c 57 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k207 a2 hu
   let p1:=fun hu=>k165 hu a2
   let p2:=fun hu=>k541 hu a0 a1 p0 p1 a3
   let p3:=nn (fun hu=>k88 hu p2 a4)
   let p4:=fun hu=>k172 hu p3
   let p5:=nn (fun hu=>k13 p4 hu p1)
   let p6:=fun hu=>k170 p5 hu
   let p7:=fun hu=>k382 hu p3
   let p8:=fun hu=>k344 a0 hu
   let p9:=nn (fun hu=>k85 p7 p8 hu)
   let p10:=fun hu=>k378 hu p9
   let p11:=nn (fun hu=>k79 hu p6 p10)
   let p12:=fun hu=>k155 hu p11
   let p13:=fun hu=>k153 hu a0
   let p14:=nn (fun hu=>k11 p12 p13 hu)
   let p15:=fun hu=>k151 p14 hu
   let p16:=nn (fun hu=>k19 hu a3 p15)
   let p17:=fun hu=>k188 p16 hu
   let p18:=fun hu=>k330 hu p3
   let p19:=fun hu=>k263 hu a0
   let p20:=nn (fun hu=>k537 p3 p10 hu p19 p13 p1 a3 a5)
   let p21:=fun hu=>k250 hu p20
   let p22:=fun hu=>k167 p5 hu
   let p23:=nn (fun hu=>k30 p21 p22 hu)
   let p24:=fun hu=>k249 p23 hu
   let p25:=nn (fun hu=>k53 p18 hu p24)
   let p26:=fun hu=>k221 hu p25
   k23 p17 p26 a5
  have k543:c 8 = 1 → c 33 ≠ 1 → c 38 ≠ 0 → c 50 ≠ 2 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k167 a0 hu
   let p1:=fun hu=>k173 a0 hu
   let p2:=nn (fun hu=>k88 hu p1 a4)
   let p3:=fun hu=>k330 hu p2
   let p4:=nn (fun hu=>k53 p3 a1 hu)
   let p5:=fun hu=>k249 hu p4
   let p6:=nn (fun hu=>k30 hu p0 p5)
   let p7:=fun hu=>k250 p6 hu
   let p8:=fun hu=>k329 p4 hu
   let p9:=nn (fun hu=>k61 a2 hu p8)
   let p10:=fun hu=>k347 p9 hu
   k81 p7 p10 a3
  have k544:c 8 = 0 → c 53 ≠ 0 → c 36 ≠ 1 → c 46 ≠ 2 → c 11 ≠ 1 → c 57 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=fun hu=>k533 hu p0 a2 a3 a4
   let p2:=nn (fun hu=>k85 a1 hu p1)
   let p3:=fun hu=>k172 a0 hu
   let p4:=nn (fun hu=>k88 p3 hu a5)
   k383 p2 p4
  have k545:c 38 = 0 → c 36 ≠ 1 → c 50 ≠ 2 → c 42 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k346 a0 hu
   let p1:=nn (fun hu=>k81 p0 hu a2)
   let p2:=fun hu=>k194 hu a0
   let p3:=nn (fun hu=>k19 p2 a4 hu)
   let p4:=fun hu=>k193 p3 hu
   k401 p1 a3 p4 a1
  have k546:c 12 = 2 → c 11 ≠ 1 → c 57 ≠ 2 → c 28 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k539 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k355 p0 hu
   let p2:=fun hu=>k542 hu p1 a0 a1 a2 a4
   let p3:=fun hu=>k342 hu p0
   let p4:=nn (fun hu=>k58 hu p2 p3)
   let p5:=fun hu=>k343 p4 hu
   let p6:=fun hu=>k207 a0 hu
   let p7:=fun hu=>k544 hu p5 p2 p6 a1 a2
   let p8:=fun hu=>k165 hu a0
   let p9:=nn (fun hu=>k13 p7 hu p8)
   let p10:=fun hu=>k68 hu p0
   let p11:=fun hu=>k545 hu p2 p1 p10 a1
   let p12:=nn (fun hu=>k543 p9 hu p11 p1 a2)
   let p13:=fun hu=>k221 hu p12
   let p14:=nn (fun hu=>k23 hu p13 a4)
   let p15:=fun hu=>k188 hu p14
   let p16:=fun hu=>k328 p12 hu
   let p17:=nn (fun hu=>k61 p11 p16 hu)
   let p18:=fun hu=>k196 hu p17
   k19 p15 a1 p18
  have k547:c 38 ≠ 0 → c 8 = 1 → c 50 ≠ 2 → c 11 ≠ 1 → c 57 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k543 a1 hu a0 a2 a4)
   let p1:=fun hu=>k221 hu p0
   let p2:=nn (fun hu=>k23 hu p1 a5)
   let p3:=fun hu=>k188 hu p2
   let p4:=fun hu=>k328 p0 hu
   let p5:=nn (fun hu=>k61 a0 p4 hu)
   let p6:=fun hu=>k196 hu p5
   k19 p3 a3 p6
  have k548:c 36 ≠ 1 → c 38 = 0 → c 53 ≠ 0 → c 50 ≠ 2 → c 11 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k535 hu a2 a0 a5
   k545 a1 a0 a3 p0 a4
  have k549:c 8 = 1 → c 50 ≠ 2 → c 11 ≠ 1 → c 57 ≠ 2 → c 28 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k88 hu p0 a3)
   let p2:=nn (fun hu=>k547 hu a0 a1 a2 a3 a5)
   let p3:=fun hu=>k346 p2 hu
   let p4:=fun hu=>k382 hu p1
   let p5:=nn (fun hu=>k548 hu p2 p4 a1 a2 a4)
   let p6:=fun hu=>k263 hu p5
   let p7:=fun hu=>k153 hu p5
   let p8:=fun hu=>k15 a0 hu
   let p9:=nn (fun hu=>k537 p1 hu p3 p6 p7 p8 a2 a5)
   let p10:=fun hu=>k344 p5 hu
   let p11:=nn (fun hu=>k85 p4 p10 hu)
   k378 p9 p11
  have k550:c 11 = 2 → c 6 ≠ 1 → c 49 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k151 hu a0
   let p1:=nn (fun hu=>k11 hu a1 p0)
   let p2:=fun hu=>k155 p1 hu
   let p3:=fun hu=>k199 a0 hu
   let p4:=nn (fun hu=>k76 a3 hu p3)
   let p5:=fun hu=>k366 p4 hu
   k79 p2 p5 a2
  have k551:c 50 = 0 → c 42 ≠ 1 → c 17 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k250 hu a0
   let p1:=nn (fun hu=>k30 p0 hu a2)
   let p2:=fun hu=>k254 p1 hu
   let p3:=fun hu=>k353 hu a0
   let p4:=nn (fun hu=>k67 p3 a1 hu)
   let p5:=fun hu=>k358 p4 hu
   k83 a3 p2 p5
  have k552:c 36 = 1 → c 49 ≠ 2 → c 17 ≠ 2 → c 50 ≠ 2 → c 12 = 0 → c 11 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k341 a0 hu
   let p1:=fun hu=>k208 a4 hu
   let p2:=fun hu=>k551 hu p0 a2 p1
   let p3:=nn (fun hu=>k81 p2 hu a3)
   let p4:=fun hu=>k251 hu p3
   let p5:=nn (fun hu=>k30 hu p4 a2)
   let p6:=fun hu=>k247 p5 hu
   let p7:=fun hu=>k153 hu a0
   let p8:=fun hu=>k205 a4 hu
   let p9:=fun hu=>k550 hu p7 a1 p8
   let p10:=nn (fun hu=>k19 hu a5 p9)
   let p11:=fun hu=>k188 p10 hu
   let p12:=nn (fun hu=>k23 p11 hu a6)
   let p13:=fun hu=>k221 p12 hu
   let p14:=fun hu=>k194 p10 hu
   let p15:=fun hu=>k347 hu p3
   let p16:=nn (fun hu=>k61 p14 p15 hu)
   let p17:=fun hu=>k329 hu p16
   k53 p6 p13 p17
  have k553:c 11 = 0 → c 33 ≠ 0 → c 38 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k188 a0 hu
   let p1:=nn (fun hu=>k23 p0 hu a3)
   let p2:=fun hu=>k221 p1 hu
   let p3:=fun hu=>k194 a0 hu
   let p4:=nn (fun hu=>k61 p3 a2 hu)
   let p5:=fun hu=>k329 hu p4
   k53 a1 p2 p5
  have k554:c 50 = 1 → c 36 ≠ 1 → c 49 ≠ 2 → c 17 ≠ 2 → c 46 ≠ 0 → c 11 ≠ 1 → c 28 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k251 hu a0
   let p1:=nn (fun hu=>k30 hu p0 a3)
   let p2:=fun hu=>k247 p1 hu
   let p3:=fun hu=>k347 hu a0
   let p4:=fun hu=>k553 hu p2 p3 a7
   let p5:=nn (fun hu=>k19 p4 a5 hu)
   let p6:=fun hu=>k193 p5 hu
   let p7:=nn (fun hu=>k401 a0 hu p6 a1)
   let p8:=nn (fun hu=>k535 p7 hu a1 a6)
   let p9:=fun hu=>k376 hu p8
   let p10:=nn (fun hu=>k550 p5 hu a2 a4)
   let p11:=fun hu=>k156 p10 hu
   k79 p9 p11 a2
  have k555:c 42 = 1 → c 51 ≠ 0 → c 26 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k307 hu a0
   let p1:=nn (fun hu=>k48 hu p0 a3)
   let p2:=fun hu=>k292 hu p1
   let p3:=fun hu=>k357 a0 hu
   let p4:=nn (fun hu=>k83 a1 p3 hu)
   let p5:=fun hu=>k297 hu p4
   k44 p2 a2 p5
  have k556:c 50 = 0 → c 42 ≠ 1 → c 51 ≠ 0 → c 8 ≠ 0 → c 11 ≠ 1 → c 57 ≠ 2 → c 28 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k346 hu a0
   let p1:=fun hu=>k82 a0 hu
   let p2:=fun hu=>k547 p0 hu p1 a4 a5 a7
   let p3:=nn (fun hu=>k13 a3 p2 hu)
   let p4:=nn (fun hu=>k551 a0 a1 hu a2)
   k168 p3 p4
  have k557:c 17 = 2 → c 8 ≠ 0 → c 11 ≠ 1 → c 57 ≠ 2 → c 28 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k252 a0 hu
   let p1:=fun hu=>k549 hu p0 a2 a3 a4 a5
   let p2:=fun hu=>k168 hu a0
   k13 a1 p1 p2
  have k558:c 8 ≠ 2 → c 50 ≠ 0 → c 42 ≠ 1 → c 8 ≠ 0 → c 11 ≠ 1 → c 57 ≠ 2 → c 28 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k13 a3 hu a0)
   let p1:=fun hu=>k173 p0 hu
   let p2:=nn (fun hu=>k88 hu p1 a5)
   let p3:=nn (fun hu=>k549 p0 hu a4 a5 a6 a7)
   let p4:=fun hu=>k355 hu p3
   let p5:=nn (fun hu=>k67 hu a2 p4)
   let p6:=fun hu=>k382 hu p2
   let p7:=nn (fun hu=>k535 p5 p6 hu a6)
   let p8:=fun hu=>k263 hu p7
   let p9:=fun hu=>k153 hu p7
   let p10:=nn (fun hu=>k537 p2 hu a1 p8 p9 a0 a4 a7)
   let p11:=fun hu=>k306 hu p5
   let p12:=nn (fun hu=>k48 p11 hu a6)
   let p13:=fun hu=>k310 p12 hu
   let p14:=nn (fun hu=>k85 p6 p13 hu)
   k378 p10 p14
  have k559:c 36 = 1 → c 20 ≠ 2 → c 49 ≠ 2 → c 46 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k153 hu a0
   let p1:=fun hu=>k550 hu p0 a2 a3
   let p2:=nn (fun hu=>k19 hu a4 p1)
   let p3:=fun hu=>k263 hu a0
   let p4:=nn (fun hu=>k35 hu p3 a1)
   k191 p2 p4
  have k560:c 50 = 2 → c 49 ≠ 2 → c 42 ≠ 1 → c 46 ≠ 0 → c 11 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k355 hu a0
   let p1:=nn (fun hu=>k67 hu a2 p0)
   let p2:=fun hu=>k267 hu a0
   let p3:=fun hu=>k559 hu p2 a1 a3 a4
   let p4:=nn (fun hu=>k535 p1 hu p3 a5)
   let p5:=fun hu=>k376 hu p4
   let p6:=nn (fun hu=>k79 p5 hu a1)
   let p7:=fun hu=>k156 hu p6
   let p8:=fun hu=>k340 hu p1
   let p9:=nn (fun hu=>k58 p8 p3 hu)
   let p10:=fun hu=>k154 hu p9
   let p11:=nn (fun hu=>k11 hu p7 p10)
   let p12:=fun hu=>k550 hu p7 a1 a3
   let p13:=nn (fun hu=>k19 hu a4 p12)
   k149 p11 p13
  have k561:c 12 = 0 → c 26 ≠ 1 → c 11 ≠ 1 → c 57 ≠ 2 → c 28 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=fun hu=>k555 hu p0 a1 a4
   let p2:=fun hu=>k163 hu a0
   let p3:=fun hu=>k556 hu p1 p0 p2 a2 a3 a4 a5
   let p4:=nn (fun hu=>k558 hu p3 p1 p2 a2 a3 a4 a5)
   let p5:=fun hu=>k171 p4 hu
   let p6:=fun hu=>k205 a0 hu
   let p7:=fun hu=>k560 hu p5 p1 p6 a2 a4
   let p8:=nn (fun hu=>k81 p3 hu p7)
   let p9:=fun hu=>k557 hu p2 a2 a3 a4 a5
   let p10:=fun hu=>k552 hu p5 p9 p7 a0 a2 a5
   k554 p8 p10 p5 p9 p6 a2 a4 a5
  have k562:c 47 = 1 → c 44 ≠ 0 → c 24 ≠ 0 → c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k397 hu
   let p1:=fun hu=>k388 hu
   let p2:=fun hu=>k395 hu
   let p3:=fun hu=>k389 hu
   let p4:=fun hu=>k276 a4 hu
   let p5:=nn (fun hu=>k78 p3 p4 hu)
   let p6:=fun hu=>k319 hu p5
   let p7:=nn (fun hu=>k51 hu p2 p6)
   let p8:=fun hu=>k216 hu p7
   let p9:=fun hu=>k288 hu a0
   let p10:=nn (fun hu=>k40 a2 p9 hu)
   let p11:=fun hu=>k98 hu p10
   let p12:=nn (fun hu=>k2 hu a3 p11)
   let p13:=fun hu=>k93 p12 hu
   let p14:=fun hu=>k90 p12 hu
   let p15:=nn (fun hu=>k430 p8 a1 hu a2 p13 p14)
   let p16:=fun hu=>k146 p15 hu
   let p17:=fun hu=>k375 p5 hu
   let p18:=nn (fun hu=>k84 p16 hu p17)
   let p19:=fun hu=>k299 hu p18
   let p20:=fun hu=>k201 hu p18
   let p21:=fun hu=>k102 p12 hu
   let p22:=fun hu=>k372 a0 hu
   let p23:=nn (fun hu=>k87 p21 p22 hu)
   let p24:=fun hu=>k387 p23 hu
   let p25:=fun hu=>k314 hu p23
   let p26:=fun hu=>k225 hu p23
   let p27:=fun hu=>k561 hu p19 p20 p24 p25 p26
   let p28:=fun hu=>k546 hu p20 p24 p25 p26
   let p29:=nn (fun hu=>k21 p27 hu p28)
   let p30:=fun hu=>k203 p29 hu
   let p31:=nn (fun hu=>k33 p1 p30 hu)
   let p32:=fun hu=>k181 hu p31
   let p33:=fun hu=>k530 hu
   let p34:=fun hu=>k363 hu a0
   let p35:=nn (fun hu=>k72 a1 p34 hu)
   let p36:=fun hu=>k361 hu p35
   let p37:=nn (fun hu=>k70 p33 hu p36)
   let p38:=fun hu=>k325 hu p37
   let p39:=fun hu=>k233 hu p37
   let p40:=fun hu=>k532 hu p39 a4
   let p41:=nn (fun hu=>k408 hu p32 p38 p40 p14)
   let p42:=fun hu=>k318 p41 hu
   let p43:=nn (fun hu=>k66 hu p0 p42)
   let p44:=fun hu=>k290 hu p43
   let p45:=fun hu=>k124 hu p41
   let p46:=nn (fun hu=>k6 p14 hu p45)
   let p47:=fun hu=>k120 p46 hu
   let p48:=fun hu=>k286 p10 hu
   k42 p44 p47 p48
  have k563:c 10 ≠ 2 → c 39 ≠ 1 → c 40 ≠ 0 → c 32 ≠ 2 → c 10 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k479 hu a2 a1 a0
   let p1:=nn (fun hu=>k17 a4 hu a0)
   let p2:=fun hu=>k183 p1 hu
   k52 p0 p2 a3
  have k564:c 36 = 2 → c 50 ≠ 2 → c 17 ≠ 0 → c 33 ≠ 1 → c 42 ≠ 1 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k342 a0 hu
   let p1:=nn (fun hu=>k67 hu a4 p0)
   let p2:=fun hu=>k353 p1 hu
   let p3:=nn (fun hu=>k81 p2 hu a1)
   let p4:=fun hu=>k266 hu p3
   let p5:=fun hu=>k540 hu a2 a3 p4 a1
   let p6:=nn (fun hu=>k19 hu a5 p5)
   let p7:=fun hu=>k264 hu a0
   let p8:=nn (fun hu=>k35 hu p4 p7)
   k191 p6 p8
  have k565:c 50 ≠ 2 → c 49 ≠ 0 → c 36 ≠ 0 → c 17 ≠ 0 → c 33 ≠ 1 → c 42 ≠ 1 → c 46 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k564 hu a0 a3 a4 a5 a7
   let p1:=nn (fun hu=>k58 a2 hu p0)
   let p2:=fun hu=>k263 hu p1
   let p3:=fun hu=>k540 hu a3 a4 p2 a0
   let p4:=nn (fun hu=>k19 hu a7 p3)
   let p5:=fun hu=>k197 p4 hu
   let p6:=nn (fun hu=>k76 p5 hu a6)
   let p7:=fun hu=>k366 p6 hu
   let p8:=fun hu=>k149 hu p4
   let p9:=fun hu=>k153 hu p1
   let p10:=nn (fun hu=>k11 p8 p9 hu)
   let p11:=fun hu=>k157 p10 hu
   k79 a1 p7 p11
  have k566:c 14 ≠ 2 → c 53 ≠ 1 → c 42 ≠ 1 → c 28 ≠ 2 → c 12 = 2 → c 11 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k546 a4 a5 hu a3 a0)
   let p1:=fun hu=>k384 hu p0
   let p2:=nn (fun hu=>k85 hu a1 p1)
   let p3:=fun hu=>k376 hu p2
   let p4:=fun hu=>k343 hu p2
   let p5:=nn (fun hu=>k23 a6 hu a0)
   let p6:=fun hu=>k221 p5 hu
   let p7:=fun hu=>k332 hu p0
   let p8:=nn (fun hu=>k53 hu p6 p7)
   let p9:=fun hu=>k247 hu p8
   let p10:=fun hu=>k207 a4 hu
   let p11:=nn (fun hu=>k565 hu p3 p4 p9 p6 a2 p10 a5)
   let p12:=fun hu=>k355 hu p11
   let p13:=nn (fun hu=>k67 hu a2 p12)
   let p14:=fun hu=>k356 p13 hu
   let p15:=fun hu=>k252 hu p11
   let p16:=nn (fun hu=>k30 p9 hu p15)
   let p17:=fun hu=>k254 p16 hu
   let p18:=fun hu=>k210 a4 hu
   k83 p14 p17 p18
  have k567:c 50 = 2 → c 11 = 0 → c 14 ≠ 1 → c 42 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k191 a1 hu
   let p1:=fun hu=>k267 hu a0
   let p2:=nn (fun hu=>k35 p0 hu p1)
   let p3:=fun hu=>k263 p2 hu
   let p4:=fun hu=>k355 hu a0
   let p5:=fun hu=>k82 hu a0
   let p6:=nn (fun hu=>k484 a1 p3 p4 p5 hu a2)
   let p7:=fun hu=>k247 hu p6
   let p8:=nn (fun hu=>k67 hu a3 p4)
   let p9:=fun hu=>k356 p8 hu
   let p10:=nn (fun hu=>k83 p9 hu a4)
   let p11:=fun hu=>k254 hu p10
   let p12:=fun hu=>k252 hu a0
   k30 p7 p11 p12
  have k568:c 36 ≠ 0 → c 33 ≠ 1 → c 17 ≠ 0 → c 50 ≠ 2 → c 53 ≠ 1 → c 42 ≠ 1 → c 12 = 2 → c 11 ≠ 1 → c 57 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k207 a6 hu
   let p1:=nn (fun hu=>k565 a3 hu a0 a2 a1 a5 p0 a7)
   let p2:=fun hu=>k376 p1 hu
   let p3:=nn (fun hu=>k85 p2 a4 hu)
   let p4:=fun hu=>k564 hu a3 a2 a1 a5 a7
   let p5:=nn (fun hu=>k58 a0 hu p4)
   let p6:=fun hu=>k165 hu a6
   let p7:=fun hu=>k541 hu p5 a3 p0 p6 a7
   let p8:=nn (fun hu=>k88 a8 p7 hu)
   k384 p3 p8
  have k569:c 33 ≠ 1 → c 17 ≠ 0 → c 50 ≠ 2 → c 38 ≠ 0 → c 53 ≠ 1 → c 42 ≠ 1 → c 12 = 2 → c 11 ≠ 1 → c 57 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k568 hu a0 a1 a2 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k343 p0 hu
   let p2:=fun hu=>k59 p0 hu
   let p3:=fun hu=>k207 a6 hu
   let p4:=nn (fun hu=>k85 p1 a4 hu)
   let p5:=fun hu=>k384 p4 hu
   let p6:=fun hu=>k544 hu p1 p2 p3 a7 p5
   let p7:=fun hu=>k543 hu a0 a3 a2 p5
   let p8:=fun hu=>k165 hu a6
   k13 p6 p7 p8
  have k570:c 33 = 1 → c 49 ≠ 1 → c 11 = 0 → c 14 ≠ 1 → c 53 ≠ 1 → c 42 ≠ 1 → c 57 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k331 a0 hu
   let p1:=nn (fun hu=>k88 a6 p0 hu)
   let p2:=fun hu=>k384 hu p1
   let p3:=nn (fun hu=>k85 hu a4 p2)
   let p4:=fun hu=>k343 hu p3
   let p5:=fun hu=>k149 hu a2
   let p6:=fun hu=>k376 hu p3
   let p7:=nn (fun hu=>k79 p6 a1 hu)
   let p8:=fun hu=>k157 hu p7
   let p9:=nn (fun hu=>k11 p5 hu p8)
   let p10:=fun hu=>k153 p9 hu
   let p11:=nn (fun hu=>k58 p4 p10 hu)
   let p12:=fun hu=>k342 p11 hu
   let p13:=nn (fun hu=>k67 hu a5 p12)
   let p14:=fun hu=>k54 hu a0
   let p15:=nn (fun hu=>k484 a2 p10 p12 hu p14 a3)
   k353 p13 p15
  have k571:c 28 ≠ 2 → c 12 = 2 → c 11 ≠ 1 → c 57 ≠ 0 → c 28 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k48 a4 hu a0)
   let p1:=fun hu=>k310 p0 hu
   let p2:=fun hu=>k307 p0 hu
   let p3:=nn (fun hu=>k566 hu p1 p2 a0 a1 a2 a5)
   let p4:=fun hu=>k190 hu p3
   let p5:=nn (fun hu=>k19 hu a2 p4)
   let p6:=fun hu=>k197 p5 hu
   let p7:=fun hu=>k207 a1 hu
   let p8:=nn (fun hu=>k76 p6 hu p7)
   let p9:=fun hu=>k366 p8 hu
   let p10:=fun hu=>k24 hu p3
   let p11:=fun hu=>k570 hu p9 p5 p10 p1 p2 a3
   let p12:=fun hu=>k222 p3 hu
   let p13:=nn (fun hu=>k53 hu p11 p12)
   let p14:=fun hu=>k247 hu p13
   let p15:=fun hu=>k210 a1 hu
   let p16:=fun hu=>k567 hu p5 p10 p2 p15
   let p17:=fun hu=>k194 p5 hu
   k569 p11 p14 p16 p17 p1 p2 a1 a2 a3
  have k572:c 17 = 0 → c 42 ≠ 1 → c 42 ≠ 2 → c 8 ≠ 2 → c 11 ≠ 1 → c 57 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k247 a0 hu
   let p1:=fun hu=>k166 hu a0
   let p2:=nn (fun hu=>k13 p1 hu a3)
   let p3:=fun hu=>k173 p2 hu
   let p4:=nn (fun hu=>k88 a5 p3 hu)
   let p5:=fun hu=>k332 hu p4
   let p6:=nn (fun hu=>k53 p0 hu p5)
   let p7:=fun hu=>k221 hu p6
   let p8:=nn (fun hu=>k23 a6 p7 hu)
   let p9:=fun hu=>k190 hu p8
   let p10:=nn (fun hu=>k19 hu a4 p9)
   let p11:=fun hu=>k250 a0 hu
   let p12:=nn (fun hu=>k484 p10 hu a2 p11 p0 p7)
   let p13:=fun hu=>k170 p2 hu
   let p14:=nn (fun hu=>k570 p6 p13 p10 p7 hu a1 a5)
   k344 p12 p14
  have k573:c 33 ≠ 0 → c 33 ≠ 2 → c 42 ≠ 1 → c 42 ≠ 2 → c 46 ≠ 2 → c 11 ≠ 1 → c 57 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k53 a0 hu a1)
   let p1:=fun hu=>k221 hu p0
   let p2:=nn (fun hu=>k23 a7 p1 hu)
   let p3:=fun hu=>k190 hu p2
   let p4:=nn (fun hu=>k19 hu a5 p3)
   let p5:=fun hu=>k197 p4 hu
   let p6:=nn (fun hu=>k76 p5 hu a4)
   let p7:=fun hu=>k366 p6 hu
   let p8:=nn (fun hu=>k67 hu a2 a3)
   let p9:=fun hu=>k353 p8 hu
   let p10:=nn (fun hu=>k484 p4 hu a3 p9 a0 p1)
   let p11:=fun hu=>k344 p10 hu
   k570 p0 p7 p4 p1 p11 a2 a6
  have k574:c 33 ≠ 1 → c 50 ≠ 2 → c 36 ≠ 0 → c 57 ≠ 0 → c 17 ≠ 0 → c 42 ≠ 1 → c 12 = 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k564 hu a1 a4 a0 a5 a7
   let p1:=nn (fun hu=>k58 a2 hu p0)
   let p2:=nn (fun hu=>k568 a2 a0 a4 a1 hu a5 a6 a7 a3)
   k344 p1 p2
  have k575:c 12 = 2 → c 26 ≠ 1 → c 11 ≠ 1 → c 57 ≠ 0 → c 28 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k571 hu a0 a2 a3 a4 a5)
   let p1:=fun hu=>k294 hu p0
   let p2:=nn (fun hu=>k44 hu a1 p1)
   let p3:=fun hu=>k295 p2 hu
   let p4:=fun hu=>k210 a0 hu
   let p5:=nn (fun hu=>k83 p3 hu p4)
   let p6:=fun hu=>k357 hu p5
   let p7:=fun hu=>k308 p0 hu
   let p8:=fun hu=>k165 hu a0
   let p9:=fun hu=>k572 hu p6 p7 p8 a2 a3 a5
   let p10:=fun hu=>k254 hu p5
   let p11:=nn (fun hu=>k30 p9 p10 hu)
   let p12:=fun hu=>k249 p11 hu
   let p13:=fun hu=>k207 a0 hu
   let p14:=nn (fun hu=>k573 hu p12 p6 p7 p13 a2 a3 a5)
   let p15:=fun hu=>k252 p11 hu
   let p16:=nn (fun hu=>k67 hu p6 p7)
   let p17:=fun hu=>k340 hu p16
   let p18:=nn (fun hu=>k574 hu p15 p17 a3 p9 p6 a0 a2)
   k54 p14 p18
  have k576:c 17 = 2 → c 42 = 0 → c 33 = 0 → c 42 ≠ 1 → c 8 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k340 hu a1
   let p1:=fun hu=>k252 a0 hu
   let p2:=fun hu=>k31 hu a0
   let p3:=fun hu=>k54 a2 hu
   let p4:=fun hu=>k564 hu p1 p2 p3 a3 a5
   let p5:=nn (fun hu=>k58 p0 hu p4)
   let p6:=fun hu=>k344 p5 hu
   let p7:=fun hu=>k168 hu a0
   let p8:=nn (fun hu=>k13 a4 hu p7)
   let p9:=fun hu=>k327 a2 hu
   let p10:=nn (fun hu=>k543 p8 p3 p9 p1 hu)
   let p11:=fun hu=>k384 hu p10
   let p12:=nn (fun hu=>k85 hu p6 p11)
   let p13:=fun hu=>k376 hu p12
   let p14:=fun hu=>k170 p8 hu
   let p15:=fun hu=>k263 hu p5
   let p16:=fun hu=>k540 hu p2 p3 p15 p1
   let p17:=nn (fun hu=>k19 hu a5 p16)
   let p18:=fun hu=>k149 hu p17
   let p19:=fun hu=>k153 hu p5
   let p20:=nn (fun hu=>k11 p18 p19 hu)
   let p21:=fun hu=>k157 p20 hu
   k79 p13 p14 p21
  have k577:c 42 = 0 → c 33 = 0 → c 42 ≠ 1 → c 46 ≠ 0 → c 8 ≠ 0 → c 11 ≠ 1 → c 57 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k247 hu a1
   let p1:=fun hu=>k576 hu a0 a1 a2 a4 a5
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k167 hu p2
   let p4:=nn (fun hu=>k13 a4 p3 hu)
   let p5:=fun hu=>k174 p4 hu
   let p6:=nn (fun hu=>k88 a6 hu p5)
   let p7:=fun hu=>k383 hu p6
   let p8:=fun hu=>k353 a0 hu
   let p9:=fun hu=>k251 p2 hu
   let p10:=nn (fun hu=>k81 p8 p9 hu)
   let p11:=fun hu=>k171 p4 hu
   let p12:=nn (fun hu=>k560 p10 p11 a2 a3 a5 hu)
   let p13:=fun hu=>k311 p12 hu
   let p14:=nn (fun hu=>k85 hu p7 p13)
   let p15:=fun hu=>k376 hu p14
   let p16:=nn (fun hu=>k79 p15 hu p11)
   let p17:=fun hu=>k156 hu p16
   let p18:=fun hu=>k340 hu a0
   let p19:=fun hu=>k267 hu p10
   let p20:=fun hu=>k559 hu p19 p11 a3 a5
   let p21:=nn (fun hu=>k58 p18 p20 hu)
   let p22:=fun hu=>k154 hu p21
   let p23:=nn (fun hu=>k11 hu p17 p22)
   let p24:=fun hu=>k550 hu p17 p11 a3
   let p25:=nn (fun hu=>k19 hu a5 p24)
   k149 p23 p25
  have k578:c 33 = 0 → c 42 ≠ 1 → c 51 ≠ 0 → c 46 ≠ 0 → c 8 ≠ 0 → c 11 ≠ 1 → c 57 ≠ 0 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k577 hu a0 a1 a3 a4 a5 a6
   let p1:=nn (fun hu=>k67 p0 a1 hu)
   let p2:=fun hu=>k355 p1 hu
   let p3:=fun hu=>k308 hu p1
   let p4:=nn (fun hu=>k48 a7 hu p3)
   let p5:=fun hu=>k310 p4 hu
   let p6:=fun hu=>k247 hu a0
   let p7:=fun hu=>k358 p1 hu
   let p8:=nn (fun hu=>k83 a2 hu p7)
   let p9:=fun hu=>k254 hu p8
   let p10:=nn (fun hu=>k30 p6 p9 hu)
   let p11:=fun hu=>k168 hu p10
   let p12:=nn (fun hu=>k13 a4 hu p11)
   let p13:=fun hu=>k54 a0 hu
   let p14:=fun hu=>k327 a0 hu
   let p15:=nn (fun hu=>k543 p12 p13 p14 p2 hu)
   let p16:=fun hu=>k384 hu p15
   let p17:=nn (fun hu=>k85 hu p5 p16)
   let p18:=fun hu=>k376 hu p17
   let p19:=fun hu=>k343 hu p17
   let p20:=nn (fun hu=>k565 p2 p18 p19 p6 p13 a1 hu a5)
   let p21:=fun hu=>k170 p12 hu
   let p22:=nn (fun hu=>k79 p18 p21 hu)
   k367 p20 p22
  have k579:c 8 = 1 → c 53 ≠ 1 → c 33 ≠ 0 → c 42 ≠ 1 → c 11 ≠ 1 → c 57 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k88 a5 p0 hu)
   let p2:=fun hu=>k332 hu p1
   let p3:=nn (fun hu=>k53 a2 hu p2)
   let p4:=fun hu=>k170 a0 hu
   let p5:=fun hu=>k221 hu p3
   let p6:=fun hu=>k570 p3 p4 hu p5 a1 a3 a5
   let p7:=nn (fun hu=>k19 p6 a4 hu)
   let p8:=nn (fun hu=>k23 a6 p5 hu)
   k190 p7 p8
  have k580:c 28 ≠ 2 → c 42 ≠ 1 → c 12 = 0 → c 26 ≠ 1 → c 11 ≠ 1 → c 57 ≠ 0 → c 28 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k208 a2 hu
   let p1:=fun hu=>k205 a2 hu
   let p2:=fun hu=>k163 hu a2
   let p3:=fun hu=>k578 hu a1 p0 p1 p2 a4 a5 a6
   let p4:=nn (fun hu=>k48 a6 hu a0)
   let p5:=fun hu=>k310 p4 hu
   let p6:=fun hu=>k579 hu p5 p3 a1 a4 a5 a7
   let p7:=nn (fun hu=>k13 p2 p6 hu)
   let p8:=fun hu=>k174 p7 hu
   let p9:=nn (fun hu=>k88 a5 hu p8)
   let p10:=fun hu=>k331 hu p9
   let p11:=nn (fun hu=>k561 a2 a3 a4 p8 a0 hu)
   let p12:=fun hu=>k222 p11 hu
   k53 p3 p10 p12
  have k581:c 8 = 2 → c 50 ≠ 0 → c 36 ≠ 0 → c 53 ≠ 2 → c 33 ≠ 0 → c 46 ≠ 0 → c 11 ≠ 1 → c 57 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=nn (fun hu=>k88 a7 hu p0)
   let p2:=fun hu=>k383 hu p1
   let p3:=nn (fun hu=>k85 hu p2 a3)
   let p4:=fun hu=>k376 hu p3
   let p5:=fun hu=>k171 a0 hu
   let p6:=nn (fun hu=>k79 p4 hu p5)
   let p7:=fun hu=>k156 hu p6
   let p8:=fun hu=>k550 hu p7 p5 a5
   let p9:=nn (fun hu=>k19 hu a6 p8)
   let p10:=fun hu=>k149 hu p9
   let p11:=nn (fun hu=>k11 p10 p7 hu)
   let p12:=fun hu=>k154 p11 hu
   let p13:=nn (fun hu=>k58 a2 hu p12)
   let p14:=fun hu=>k331 hu p1
   let p15:=nn (fun hu=>k53 a4 p14 hu)
   let p16:=fun hu=>k222 hu p15
   let p17:=nn (fun hu=>k553 p9 a4 hu p16)
   let p18:=fun hu=>k347 p17 hu
   let p19:=nn (fun hu=>k81 a1 p18 hu)
   let p20:=fun hu=>k267 hu p19
   k559 p13 p20 p5 a5 a6
  have k582:c 42 ≠ 1 → c 12 = 0 → c 26 ≠ 1 → c 11 ≠ 1 → c 57 ≠ 0 → c 28 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k163 hu a1
   let p1:=nn (fun hu=>k580 hu a0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k308 p1 hu
   let p3:=nn (fun hu=>k67 hu a0 p2)
   let p4:=fun hu=>k353 p3 hu
   let p5:=fun hu=>k340 hu p3
   let p6:=fun hu=>k311 p1 hu
   let p7:=fun hu=>k208 a1 hu
   let p8:=fun hu=>k205 a1 hu
   let p9:=fun hu=>k578 hu a0 p7 p8 p0 a3 a4 a5
   let p10:=fun hu=>k581 hu p4 p5 p6 p9 p8 a3 a4
   let p11:=nn (fun hu=>k13 p0 hu p10)
   let p12:=nn (fun hu=>k579 p11 hu p9 a0 a3 a4 a6)
   let p13:=fun hu=>k344 hu p12
   let p14:=fun hu=>k572 hu a0 p2 p10 a3 a4 a6
   let p15:=fun hu=>k167 p11 hu
   let p16:=nn (fun hu=>k30 p14 p15 hu)
   let p17:=fun hu=>k249 p16 hu
   let p18:=nn (fun hu=>k53 p9 hu p17)
   let p19:=fun hu=>k221 hu p18
   let p20:=fun hu=>k484 hu p13 p2 p4 p9 p19
   let p21:=nn (fun hu=>k573 p9 p17 a0 p2 hu a3 a4 a6)
   let p22:=fun hu=>k199 hu p21
   k19 p20 a3 p22
  have k583:c 8 = 1 → c 33 ≠ 0 → c 51 ≠ 1 → c 50 ≠ 1 → c 12 ≠ 2 → c 11 ≠ 1 → c 57 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k88 a6 p0 hu)
   let p2:=fun hu=>k332 hu p1
   let p3:=nn (fun hu=>k53 a1 hu p2)
   let p4:=fun hu=>k221 hu p3
   let p5:=fun hu=>k170 a0 hu
   let p6:=fun hu=>k443 hu a2 a3 p5 a4 p1
   let p7:=nn (fun hu=>k19 p6 a5 hu)
   let p8:=fun hu=>k190 p7 hu
   k23 a7 p4 p8
  have k584:c 8 = 2 → c 53 ≠ 2 → c 36 ≠ 1 → c 46 ≠ 0 → c 11 ≠ 1 → c 57 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=nn (fun hu=>k88 a5 hu p0)
   let p2:=fun hu=>k383 hu p1
   let p3:=nn (fun hu=>k85 hu p2 a1)
   let p4:=fun hu=>k376 hu p3
   let p5:=fun hu=>k171 a0 hu
   let p6:=nn (fun hu=>k79 p4 hu p5)
   let p7:=fun hu=>k156 hu p6
   let p8:=fun hu=>k343 hu p3
   let p9:=nn (fun hu=>k58 p8 a2 hu)
   let p10:=fun hu=>k154 hu p9
   let p11:=nn (fun hu=>k11 hu p7 p10)
   let p12:=fun hu=>k550 hu p7 p5 a3
   let p13:=nn (fun hu=>k19 hu a4 p12)
   k149 p11 p13
  have k585:c 44 ≠ 0 → c 24 ≠ 0 → c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k239 hu a3
   let p2:=fun hu=>k279 a3 hu
   let p3:=fun hu=>k531 hu a0 a1 a2 a3
   let p4:=fun hu=>k562 hu a0 a1 a2 a3
   let p5:=nn (fun hu=>k77 p3 p4 hu)
   let p6:=fun hu=>k370 p5 hu
   let p7:=nn (fun hu=>k86 hu p2 p6)
   let p8:=fun hu=>k99 hu p7
   let p9:=nn (fun hu=>k2 p8 a2 hu)
   let p10:=fun hu=>k95 p9 hu
   let p11:=nn (fun hu=>k28 hu p1 p10)
   let p12:=fun hu=>k241 p11 hu
   let p13:=fun hu=>k395 hu
   let p14:=fun hu=>k389 hu
   let p15:=fun hu=>k276 a3 hu
   let p16:=nn (fun hu=>k78 p14 p15 hu)
   let p17:=fun hu=>k319 hu p16
   let p18:=nn (fun hu=>k51 hu p13 p17)
   let p19:=fun hu=>k216 hu p18
   let p20:=fun hu=>k212 hu a3
   let p21:=nn (fun hu=>k22 p19 p20 hu)
   let p22:=fun hu=>k219 p21 hu
   let p23:=nn (fun hu=>k57 p12 hu p22)
   let p24:=fun hu=>k335 p23 hu
   let p25:=fun hu=>k244 p11 hu
   let p26:=fun hu=>k530 hu
   let p27:=fun hu=>k364 hu p5
   let p28:=nn (fun hu=>k72 a0 hu p27)
   let p29:=fun hu=>k360 hu p28
   let p30:=nn (fun hu=>k70 p26 p29 hu)
   let p31:=fun hu=>k326 hu p30
   let p32:=nn (fun hu=>k520 p5 a3 hu)
   let p33:=fun hu=>k137 p32 hu
   let p34:=nn (fun hu=>k563 hu p24 p25 p31 p33)
   let p35:=fun hu=>k181 p34 hu
   let p36:=nn (fun hu=>k33 p0 hu p35)
   let p37:=fun hu=>k203 hu p36
   let p38:=fun hu=>k146 p32 hu
   let p39:=fun hu=>k375 p16 hu
   let p40:=nn (fun hu=>k84 p38 hu p39)
   let p41:=fun hu=>k299 hu p40
   let p42:=fun hu=>k201 hu p40
   let p43:=fun hu=>k477 a3 hu
   let p44:=fun hu=>k373 p5 hu
   let p45:=nn (fun hu=>k87 hu p43 p44)
   let p46:=fun hu=>k385 p45 hu
   let p47:=fun hu=>k312 hu p45
   let p48:=fun hu=>k223 hu p45
   let p49:=fun hu=>k575 hu p41 p42 p46 p47 p48
   let p50:=nn (fun hu=>k21 hu p37 p49)
   let p51:=fun hu=>k163 hu p50
   let p52:=nn (fun hu=>k582 hu p50 p41 p42 p46 p47 p48)
   let p53:=fun hu=>k208 p50 hu
   let p54:=nn (fun hu=>k555 p52 p53 p41 hu)
   let p55:=fun hu=>k311 p54 hu
   let p56:=fun hu=>k341 hu p52
   let p57:=fun hu=>k205 p50 hu
   let p58:=fun hu=>k584 hu p55 p56 p57 p42 p46
   let p59:=nn (fun hu=>k13 p51 hu p58)
   let p60:=fun hu=>k167 p59 hu
   let p61:=fun hu=>k357 p52 hu
   let p62:=nn (fun hu=>k83 p53 p61 hu)
   let p63:=fun hu=>k255 hu p62
   let p64:=nn (fun hu=>k30 hu p60 p63)
   let p65:=fun hu=>k354 p52 hu
   let p66:=nn (fun hu=>k583 p59 hu p61 p65 p49 p42 p46 p48)
   k247 p64 p66
  have k586:c 56 = 0 → c 8 = 1 → c 26 ≠ 1 → c 42 = 1 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k357 a3 hu
   let p1:=fun hu=>k354 a3 hu
   let p2:=fun hu=>k385 a0 hu
   let p3:=fun hu=>k312 hu a0
   let p4:=fun hu=>k223 hu a0
   let p5:=fun hu=>k575 hu a2 a4 p2 p3 p4
   let p6:=nn (fun hu=>k583 a1 hu p0 p1 p5 a4 p2 p4)
   let p7:=fun hu=>k247 hu p6
   let p8:=fun hu=>k167 a1 hu
   let p9:=nn (fun hu=>k30 p7 p8 hu)
   let p10:=fun hu=>k164 a1 hu
   let p11:=nn (fun hu=>k21 hu p10 p5)
   let p12:=fun hu=>k208 p11 hu
   let p13:=nn (fun hu=>k83 p12 p0 hu)
   k255 p9 p13
  have k587:c 8 = 1 → c 26 ≠ 1 → c 42 = 1 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k586 hu a0 a1 a2 a3
   let p1:=fun hu=>k517 hu
   let p2:=nn (fun hu=>k87 p0 p1 hu)
   let p3:=fun hu=>k387 p2 hu
   let p4:=fun hu=>k314 hu p2
   let p5:=fun hu=>k225 hu p2
   let p6:=fun hu=>k561 hu a1 a3 p3 p4 p5
   let p7:=fun hu=>k164 a0 hu
   let p8:=fun hu=>k546 hu a3 p3 p4 p5
   k21 p6 p7 p8
  have k588:c 30 = 2 → c 25 ≠ 2 → c 3 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k397 hu
   let p1:=fun hu=>k318 a0 hu
   let p2:=nn (fun hu=>k66 hu p0 p1)
   let p3:=fun hu=>k290 hu p2
   let p4:=fun hu=>k124 hu a0
   let p5:=nn (fun hu=>k6 a2 hu p4)
   let p6:=fun hu=>k120 p5 hu
   k42 p3 p6 a1
  have k589:c 32 ≠ 1 → c 30 ≠ 2 → c 10 ≠ 2 → c 3 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k408 a1 a2 a0 hu a3)
   let p1:=fun hu=>k321 hu p0
   let p2:=nn (fun hu=>k532 p0 hu a4)
   let p3:=fun hu=>k27 p2 hu
   let p4:=fun hu=>k63 p0 hu
   let p5:=fun hu=>k530 hu
   let p6:=fun hu=>k466 hu p3 p4 p5
   k52 p1 a0 p6
  have k590:c 56 = 2 → c 12 ≠ 0 → c 5 ≠ 1 → c 11 ≠ 1 → c 24 ≠ 0 → c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k585 hu a4 a5 a6)
   let p1:=fun hu=>k362 p0 hu
   let p2:=fun hu=>k373 hu a0
   let p3:=nn (fun hu=>k77 p1 hu p2)
   let p4:=fun hu=>k288 hu p3
   let p5:=nn (fun hu=>k40 a4 p4 hu)
   let p6:=fun hu=>k286 p5 hu
   let p7:=fun hu=>k104 hu a0
   let p8:=nn (fun hu=>k2 hu a5 p7)
   let p9:=fun hu=>k90 p8 hu
   let p10:=fun hu=>k588 hu p6 p9
   let p11:=fun hu=>k388 hu
   let p12:=fun hu=>k387 a0 hu
   let p13:=fun hu=>k314 hu a0
   let p14:=fun hu=>k225 hu a0
   let p15:=fun hu=>k546 hu a3 p12 p13 p14
   let p16:=nn (fun hu=>k21 a1 hu p15)
   let p17:=fun hu=>k203 p16 hu
   let p18:=nn (fun hu=>k33 p11 p17 hu)
   let p19:=fun hu=>k181 hu p18
   let p20:=nn (fun hu=>k589 hu p10 p19 p9 a6)
   let p21:=fun hu=>k183 hu p20
   let p22:=nn (fun hu=>k17 hu p21 p19)
   let p23:=fun hu=>k137 hu p22
   let p24:=fun hu=>k530 hu
   let p25:=fun hu=>k325 p20 hu
   let p26:=nn (fun hu=>k70 p24 p25 hu)
   let p27:=fun hu=>k142 hu p26
   k8 p23 a2 p27
  have k591:c 8 = 0 → c 52 = 1 → c 11 ≠ 1 → c 24 ≠ 0 → c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k585 hu a3 a4 a5)
   let p1:=fun hu=>k362 p0 hu
   let p2:=fun hu=>k477 a5 hu
   let p3:=fun hu=>k163 a0 hu
   let p4:=fun hu=>k147 hu a1
   let p5:=fun hu=>k590 hu p3 p4 a2 a3 a4 a5
   let p6:=nn (fun hu=>k87 hu p2 p5)
   let p7:=fun hu=>k102 hu p6
   let p8:=nn (fun hu=>k2 p7 a4 hu)
   let p9:=fun hu=>k98 p8 hu
   let p10:=nn (fun hu=>k40 a3 hu p9)
   let p11:=fun hu=>k288 p10 hu
   let p12:=nn (fun hu=>k77 p1 p11 hu)
   let p13:=nn (fun hu=>k520 p12 a5 hu)
   let p14:=fun hu=>k388 hu
   let p15:=fun hu=>k299 hu a1
   let p16:=fun hu=>k172 a0 hu
   let p17:=fun hu=>k312 hu p6
   let p18:=fun hu=>k223 hu p6
   let p19:=fun hu=>k575 hu p15 a2 p16 p17 p18
   let p20:=nn (fun hu=>k21 p3 hu p19)
   let p21:=fun hu=>k203 p20 hu
   let p22:=nn (fun hu=>k33 p14 p21 hu)
   let p23:=fun hu=>k181 hu p22
   let p24:=fun hu=>k239 hu a5
   let p25:=fun hu=>k95 p8 hu
   let p26:=nn (fun hu=>k28 hu p24 p25)
   let p27:=fun hu=>k241 p26 hu
   let p28:=fun hu=>k395 hu
   let p29:=fun hu=>k389 hu
   let p30:=fun hu=>k276 a5 hu
   let p31:=nn (fun hu=>k78 p29 p30 hu)
   let p32:=fun hu=>k319 hu p31
   let p33:=nn (fun hu=>k51 hu p28 p32)
   let p34:=fun hu=>k216 hu p33
   let p35:=fun hu=>k212 hu a5
   let p36:=nn (fun hu=>k22 p34 p35 hu)
   let p37:=fun hu=>k219 p36 hu
   let p38:=nn (fun hu=>k57 p27 hu p37)
   let p39:=fun hu=>k335 p38 hu
   let p40:=fun hu=>k244 p26 hu
   let p41:=nn (fun hu=>k428 p37 p27 p34 hu)
   let p42:=fun hu=>k237 hu p41
   let p43:=fun hu=>k530 hu
   let p44:=fun hu=>k466 hu p42 p39 p43
   let p45:=nn (fun hu=>k563 p23 p39 p40 p44 hu)
   k137 p13 p45
  have k592:c 0 = 2 → c 10 ≠ 2 → c 47 ≠ 0 → c 24 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k239 hu a4
   let p1:=fun hu=>k95 a0 hu
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k241 p2 hu
   let p4:=fun hu=>k395 hu
   let p5:=fun hu=>k389 hu
   let p6:=fun hu=>k276 a4 hu
   let p7:=nn (fun hu=>k78 p5 p6 hu)
   let p8:=fun hu=>k319 hu p7
   let p9:=nn (fun hu=>k51 hu p4 p8)
   let p10:=fun hu=>k216 hu p9
   let p11:=fun hu=>k212 hu a4
   let p12:=nn (fun hu=>k22 p10 p11 hu)
   let p13:=fun hu=>k219 p12 hu
   let p14:=nn (fun hu=>k57 p3 hu p13)
   let p15:=fun hu=>k335 p14 hu
   let p16:=fun hu=>k244 p2 hu
   let p17:=nn (fun hu=>k428 p13 p3 p10 hu)
   let p18:=fun hu=>k237 hu p17
   let p19:=fun hu=>k530 hu
   let p20:=fun hu=>k466 hu p18 p15 p19
   let p21:=fun hu=>k98 a0 hu
   let p22:=nn (fun hu=>k40 a3 hu p21)
   let p23:=fun hu=>k288 p22 hu
   let p24:=nn (fun hu=>k77 a2 p23 hu)
   let p25:=nn (fun hu=>k520 p24 a4 hu)
   let p26:=fun hu=>k137 p25 hu
   k563 a1 p15 p16 p20 p26
  have k593:c 56 = 2 → c 57 ≠ 2 → c 26 ≠ 1 → c 5 ≠ 1 → c 11 ≠ 1 → c 24 ≠ 0 → c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k314 hu a0
   let p1:=fun hu=>k225 hu a0
   let p2:=fun hu=>k561 hu a2 a4 a1 p0 p1
   k590 a0 p2 a3 a4 a5 a6 a7
  have k594:c 52 = 1 → c 42 = 1 → c 11 ≠ 1 → c 24 ≠ 0 → c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k591 hu a0 a2 a3 a4 a5
   let p1:=fun hu=>k299 hu a0
   let p2:=fun hu=>k587 hu p1 a1 a2
   let p3:=nn (fun hu=>k13 p0 p2 hu)
   let p4:=fun hu=>k477 a5 hu
   let p5:=fun hu=>k174 p3 hu
   let p6:=fun hu=>k147 hu a0
   let p7:=fun hu=>k593 hu p5 p1 p6 a2 a3 a4 a5
   let p8:=nn (fun hu=>k87 hu p4 p7)
   let p9:=fun hu=>k312 hu p8
   let p10:=fun hu=>k307 hu a1
   let p11:=nn (fun hu=>k48 p9 p10 hu)
   let p12:=fun hu=>k311 p11 hu
   let p13:=fun hu=>k341 hu a1
   let p14:=fun hu=>k385 p8 hu
   let p15:=nn (fun hu=>k584 p3 p12 p13 hu a2 p14)
   let p16:=fun hu=>k205 hu p15
   let p17:=fun hu=>k165 p3 hu
   let p18:=nn (fun hu=>k21 p16 hu p17)
   let p19:=fun hu=>k388 hu
   let p20:=fun hu=>k102 hu p8
   let p21:=nn (fun hu=>k2 p20 a4 hu)
   let p22:=nn (fun hu=>k585 hu a3 a4 a5)
   let p23:=fun hu=>k362 p22 hu
   let p24:=nn (fun hu=>k592 p21 hu p23 a3 a5)
   let p25:=fun hu=>k181 p24 hu
   let p26:=nn (fun hu=>k33 p19 hu p25)
   k203 p18 p26
  have k595:c 52 = 0 → c 24 ≠ 0 → c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k585 hu a1 a2 a3)
   let p1:=fun hu=>k362 p0 hu
   let p2:=fun hu=>k146 hu a0
   let p3:=fun hu=>k520 hu a3 p2
   let p4:=nn (fun hu=>k77 p1 hu p3)
   let p5:=fun hu=>k288 hu p4
   let p6:=nn (fun hu=>k40 a1 p5 hu)
   let p7:=fun hu=>k286 p6 hu
   let p8:=fun hu=>k379 a0 hu
   let p9:=fun hu=>k279 a3 hu
   let p10:=nn (fun hu=>k86 p8 p9 hu)
   let p11:=fun hu=>k101 hu p10
   let p12:=nn (fun hu=>k2 hu a2 p11)
   let p13:=fun hu=>k90 p12 hu
   let p14:=fun hu=>k588 hu p7 p13
   let p15:=fun hu=>k144 hu p4
   let p16:=nn (fun hu=>k8 p2 p15 hu)
   let p17:=fun hu=>k139 p16 hu
   let p18:=nn (fun hu=>k589 hu p14 p17 p13 a3)
   let p19:=fun hu=>k530 hu
   let p20:=fun hu=>k142 p16 hu
   let p21:=nn (fun hu=>k70 p19 hu p20)
   k325 p18 p21
  have k596:c 56 = 2 → c 11 ≠ 1 → c 24 ≠ 0 → c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k595 hu a2 a3 a4
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k276 a4 hu
   let p3:=nn (fun hu=>k78 p1 p2 hu)
   let p4:=fun hu=>k375 p3 hu
   let p5:=nn (fun hu=>k84 p0 hu p4)
   let p6:=fun hu=>k299 hu p5
   let p7:=fun hu=>k387 a0 hu
   let p8:=fun hu=>k314 hu a0
   let p9:=fun hu=>k225 hu a0
   let p10:=fun hu=>k561 hu p6 a1 p7 p8 p9
   let p11:=nn (fun hu=>k585 hu a2 a3 a4)
   let p12:=fun hu=>k362 p11 hu
   let p13:=fun hu=>k373 hu a0
   let p14:=nn (fun hu=>k77 p12 hu p13)
   let p15:=fun hu=>k144 hu p14
   k590 a0 p10 p15 a1 a2 a3 a4
  have k597:c 11 ≠ 1 → c 24 ≠ 0 → c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k595 hu a1 a2 a3
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k276 a3 hu
   let p3:=nn (fun hu=>k78 p1 p2 hu)
   let p4:=fun hu=>k375 p3 hu
   let p5:=nn (fun hu=>k84 p0 hu p4)
   let p6:=fun hu=>k594 p5 hu a0 a1 a2 a3
   let p7:=fun hu=>k299 hu p5
   let p8:=fun hu=>k477 a3 hu
   let p9:=fun hu=>k596 hu a0 a1 a2 a3
   let p10:=nn (fun hu=>k87 hu p8 p9)
   let p11:=fun hu=>k385 p10 hu
   let p12:=fun hu=>k312 hu p10
   let p13:=fun hu=>k223 hu p10
   let p14:=fun hu=>k582 p6 hu p7 a0 p11 p12 p13
   let p15:=fun hu=>k575 hu p7 a0 p11 p12 p13
   let p16:=nn (fun hu=>k21 p14 hu p15)
   let p17:=fun hu=>k388 hu
   let p18:=fun hu=>k102 hu p10
   let p19:=nn (fun hu=>k2 p18 a2 hu)
   let p20:=nn (fun hu=>k585 hu a1 a2 a3)
   let p21:=fun hu=>k362 p20 hu
   let p22:=nn (fun hu=>k592 p19 hu p21 a1 a3)
   let p23:=fun hu=>k181 p22 hu
   let p24:=nn (fun hu=>k33 p17 hu p23)
   k203 p16 p24
  have k598:c 24 ≠ 0 → c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k595 hu a0 a1 a2
   let p1:=nn (fun hu=>k597 hu a0 a1 a2)
   let p2:=fun hu=>k201 p1 hu
   let p3:=fun hu=>k389 hu
   let p4:=fun hu=>k276 a2 hu
   let p5:=nn (fun hu=>k78 p3 p4 hu)
   let p6:=fun hu=>k375 p5 hu
   k84 p0 p2 p6
  have k599:c 12 = 0 → c 26 ≠ 1 → c 11 ≠ 1 → c 57 ≠ 0 → c 28 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k582 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k208 a0 hu
   let p2:=nn (fun hu=>k555 p0 p1 a1 hu)
   let p3:=fun hu=>k163 hu a0
   let p4:=fun hu=>k587 hu a1 p0 a2
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k341 hu p0
   let p7:=fun hu=>k205 a0 hu
   let p8:=nn (fun hu=>k584 p5 hu p6 p7 a2 a3)
   k311 p2 p8
  have k600:c 0 = 2 → c 22 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k279 a1 hu
   let p2:=fun hu=>k101 a0 hu
   let p3:=nn (fun hu=>k86 hu p1 p2)
   let p4:=fun hu=>k379 hu p3
   let p5:=fun hu=>k389 hu
   let p6:=fun hu=>k276 a1 hu
   let p7:=nn (fun hu=>k78 p5 p6 hu)
   let p8:=fun hu=>k375 p7 hu
   let p9:=nn (fun hu=>k84 p4 hu p8)
   let p10:=fun hu=>k299 hu p9
   let p11:=fun hu=>k201 hu p9
   let p12:=fun hu=>k477 a1 hu
   let p13:=fun hu=>k104 a0 hu
   let p14:=nn (fun hu=>k87 hu p12 p13)
   let p15:=fun hu=>k385 p14 hu
   let p16:=fun hu=>k312 hu p14
   let p17:=fun hu=>k223 hu p14
   let p18:=fun hu=>k599 hu p10 p11 p15 p16 p17
   let p19:=fun hu=>k575 hu p10 p11 p15 p16 p17
   let p20:=nn (fun hu=>k21 p18 hu p19)
   let p21:=fun hu=>k203 p20 hu
   let p22:=nn (fun hu=>k33 p0 p21 hu)
   let p23:=fun hu=>k181 hu p22
   let p24:=fun hu=>k239 hu a1
   let p25:=fun hu=>k95 a0 hu
   let p26:=nn (fun hu=>k28 hu p24 p25)
   let p27:=fun hu=>k241 p26 hu
   let p28:=fun hu=>k395 hu
   let p29:=fun hu=>k319 hu p7
   let p30:=nn (fun hu=>k51 hu p28 p29)
   let p31:=fun hu=>k216 hu p30
   let p32:=fun hu=>k212 hu a1
   let p33:=nn (fun hu=>k22 p31 p32 hu)
   let p34:=fun hu=>k219 p33 hu
   let p35:=nn (fun hu=>k57 p27 hu p34)
   let p36:=fun hu=>k335 p35 hu
   let p37:=fun hu=>k244 p26 hu
   let p38:=nn (fun hu=>k428 p34 p27 p31 hu)
   let p39:=fun hu=>k237 hu p38
   let p40:=fun hu=>k530 hu
   let p41:=fun hu=>k466 hu p39 p36 p40
   let p42:=nn (fun hu=>k563 p23 p36 p37 p41 hu)
   let p43:=fun hu=>k137 hu p42
   let p44:=fun hu=>k147 hu p9
   let p45:=nn (fun hu=>k8 p43 p44 hu)
   let p46:=fun hu=>k479 hu p37 p36 p23
   let p47:=nn (fun hu=>k52 p46 hu p41)
   let p48:=fun hu=>k325 p47 hu
   let p49:=nn (fun hu=>k70 p40 p48 hu)
   k142 p45 p49
  have k601:c 39 = 1 → c 39 ≠ 0 → c 32 ≠ 1 → c 10 ≠ 2 → c 0 = 1 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k350 a0 hu
   let p1:=nn (fun hu=>k523 a4 a3 p0 a2 hu a1)
   let p2:=fun hu=>k335 hu a0
   let p3:=nn (fun hu=>k57 hu p2 a5)
   k241 p1 p3
  have k602:c 39 ≠ 0 → c 32 ≠ 1 → c 35 ≠ 2 → c 10 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k601 hu a0 a1 a3 a4 a2
   let p1:=nn (fun hu=>k62 a0 p0 hu)
   let p2:=fun hu=>k323 hu p1
   let p3:=nn (fun hu=>k52 hu a1 p2)
   let p4:=nn (fun hu=>k479 p3 hu p0 a3)
   let p5:=fun hu=>k65 p4 hu
   let p6:=fun hu=>k244 hu p4
   k523 a4 a3 p5 a1 p6 a0
  have k603:c 43 = 1 → c 10 ≠ 2 → c 0 = 1 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k212 hu a3
   let p1:=fun hu=>k233 hu a0
   let p2:=fun hu=>k532 hu p1 a3
   let p3:=fun hu=>k325 hu a0
   let p4:=nn (fun hu=>k602 p2 p3 hu a1 a2)
   let p5:=fun hu=>k219 hu p4
   let p6:=nn (fun hu=>k22 hu p0 p5)
   let p7:=fun hu=>k395 hu
   let p8:=fun hu=>k389 hu
   let p9:=fun hu=>k276 a3 hu
   let p10:=nn (fun hu=>k78 p8 p9 hu)
   let p11:=fun hu=>k319 hu p10
   let p12:=nn (fun hu=>k51 hu p7 p11)
   k216 p6 p12
  have k604:c 56 = 0 → c 52 = 1 → c 11 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k147 hu a1
   let p1:=fun hu=>k530 hu
   let p2:=fun hu=>k388 hu
   let p3:=fun hu=>k299 hu a1
   let p4:=fun hu=>k385 a0 hu
   let p5:=fun hu=>k312 hu a0
   let p6:=fun hu=>k223 hu a0
   let p7:=fun hu=>k599 hu p3 a2 p4 p5 p6
   let p8:=fun hu=>k575 hu p3 a2 p4 p5 p6
   let p9:=nn (fun hu=>k21 p7 hu p8)
   let p10:=fun hu=>k203 p9 hu
   let p11:=nn (fun hu=>k33 p2 p10 hu)
   let p12:=fun hu=>k181 hu p11
   let p13:=fun hu=>k102 hu a0
   let p14:=fun hu=>k600 hu a3
   let p15:=nn (fun hu=>k2 p13 hu p14)
   let p16:=fun hu=>k603 hu p12 p15 a3
   let p17:=nn (fun hu=>k70 p1 p16 hu)
   let p18:=fun hu=>k142 hu p17
   let p19:=nn (fun hu=>k8 hu p0 p18)
   let p20:=fun hu=>k137 p19 hu
   let p21:=nn (fun hu=>k17 p20 hu p12)
   let p22:=fun hu=>k183 p21 hu
   let p23:=fun hu=>k326 hu p17
   let p24:=nn (fun hu=>k52 hu p22 p23)
   let p25:=fun hu=>k395 hu
   let p26:=fun hu=>k389 hu
   let p27:=fun hu=>k276 a3 hu
   let p28:=nn (fun hu=>k78 p26 p27 hu)
   let p29:=fun hu=>k319 hu p28
   let p30:=nn (fun hu=>k51 hu p25 p29)
   let p31:=fun hu=>k216 hu p30
   let p32:=fun hu=>k212 hu a3
   let p33:=nn (fun hu=>k22 p31 p32 hu)
   let p34:=fun hu=>k219 p33 hu
   let p35:=nn (fun hu=>k602 hu p22 p34 p12 p15)
   k321 p24 p35
  have k605:c 0 = 1 → c 10 ≠ 2 → c 5 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k530 hu
   let p1:=fun hu=>k603 hu a1 a0 a3
   let p2:=nn (fun hu=>k70 p0 p1 hu)
   let p3:=fun hu=>k142 hu p2
   let p4:=nn (fun hu=>k8 hu a2 p3)
   let p5:=fun hu=>k137 p4 hu
   let p6:=nn (fun hu=>k17 p5 hu a1)
   let p7:=fun hu=>k183 p6 hu
   let p8:=fun hu=>k326 hu p2
   let p9:=nn (fun hu=>k52 hu p7 p8)
   let p10:=fun hu=>k395 hu
   let p11:=fun hu=>k389 hu
   let p12:=fun hu=>k276 a3 hu
   let p13:=nn (fun hu=>k78 p11 p12 hu)
   let p14:=fun hu=>k319 hu p13
   let p15:=nn (fun hu=>k51 hu p10 p14)
   let p16:=fun hu=>k216 hu p15
   let p17:=fun hu=>k212 hu a3
   let p18:=nn (fun hu=>k22 p16 p17 hu)
   let p19:=fun hu=>k219 p18 hu
   let p20:=nn (fun hu=>k602 hu p7 p19 a1 a0)
   k321 p9 p20
  have k606:c 0 ≠ 1 → c 22 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k600 hu a1
   let p1:=nn (fun hu=>k2 hu a0 p0)
   let p2:=nn (fun hu=>k598 hu a0 a1)
   k96 p1 p2
  have k607:c 10 ≠ 2 → c 22 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k276 a1 hu
   let p3:=nn (fun hu=>k78 p1 p2 hu)
   let p4:=fun hu=>k319 hu p3
   let p5:=nn (fun hu=>k51 hu p0 p4)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k212 hu a1
   let p8:=nn (fun hu=>k22 p6 p7 hu)
   let p9:=fun hu=>k219 p8 hu
   let p10:=fun hu=>k418 hu p9 p6
   let p11:=nn (fun hu=>k606 hu a1)
   let p12:=nn (fun hu=>k605 p11 a0 hu a1)
   let p13:=fun hu=>k144 p12 hu
   let p14:=fun hu=>k9 hu p12
   let p15:=fun hu=>k520 hu a1 p14
   let p16:=nn (fun hu=>k77 hu p13 p15)
   let p17:=fun hu=>k362 hu p16
   let p18:=fun hu=>k530 hu
   let p19:=fun hu=>k603 hu a0 p11 a1
   let p20:=nn (fun hu=>k70 p18 p19 hu)
   let p21:=fun hu=>k361 p20 hu
   let p22:=nn (fun hu=>k72 p17 hu p21)
   let p23:=fun hu=>k304 hu p22
   let p24:=fun hu=>k274 hu p22
   let p25:=fun hu=>k287 hu p16
   let p26:=fun hu=>k97 p11 hu
   let p27:=nn (fun hu=>k40 p25 p26 hu)
   let p28:=fun hu=>k270 hu p27
   let p29:=nn (fun hu=>k36 hu p24 p28)
   let p30:=fun hu=>k271 p29 hu
   let p31:=fun hu=>k396 hu
   let p32:=nn (fun hu=>k56 p30 p31 hu)
   let p33:=fun hu=>k302 hu p32
   let p34:=nn (fun hu=>k47 hu p23 p33)
   let p35:=fun hu=>k226 hu p34
   let p36:=fun hu=>k234 hu p20
   let p37:=nn (fun hu=>k25 p35 hu p36)
   let p38:=fun hu=>k236 p37 hu
   let p39:=fun hu=>k257 hu p34
   let p40:=fun hu=>k392 hu
   let p41:=nn (fun hu=>k34 p39 p40 hu)
   let p42:=fun hu=>k260 p41 hu
   k74 p10 p38 p42
  have k608:c 5 = 1 → c 22 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k276 a1 hu
   let p3:=nn (fun hu=>k78 p1 p2 hu)
   let p4:=fun hu=>k319 hu p3
   let p5:=nn (fun hu=>k51 hu p0 p4)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k212 hu a1
   let p8:=nn (fun hu=>k22 p6 p7 hu)
   let p9:=fun hu=>k219 p8 hu
   let p10:=fun hu=>k418 hu p9 p6
   let p11:=fun hu=>k144 a0 hu
   let p12:=fun hu=>k9 hu a0
   let p13:=fun hu=>k520 hu a1 p12
   let p14:=nn (fun hu=>k77 hu p11 p13)
   let p15:=fun hu=>k362 hu p14
   let p16:=fun hu=>k530 hu
   let p17:=fun hu=>k141 a0 hu
   let p18:=nn (fun hu=>k70 p16 p17 hu)
   let p19:=fun hu=>k361 p18 hu
   let p20:=nn (fun hu=>k72 p15 hu p19)
   let p21:=fun hu=>k304 hu p20
   let p22:=fun hu=>k274 hu p20
   let p23:=fun hu=>k287 hu p14
   let p24:=nn (fun hu=>k606 hu a1)
   let p25:=fun hu=>k97 p24 hu
   let p26:=nn (fun hu=>k40 p23 p25 hu)
   let p27:=fun hu=>k270 hu p26
   let p28:=nn (fun hu=>k36 hu p22 p27)
   let p29:=fun hu=>k271 p28 hu
   let p30:=fun hu=>k396 hu
   let p31:=nn (fun hu=>k56 p29 p30 hu)
   let p32:=fun hu=>k302 hu p31
   let p33:=nn (fun hu=>k47 hu p21 p32)
   let p34:=fun hu=>k226 hu p33
   let p35:=fun hu=>k234 hu p18
   let p36:=nn (fun hu=>k25 p34 hu p35)
   let p37:=fun hu=>k236 p36 hu
   let p38:=fun hu=>k257 hu p33
   let p39:=fun hu=>k392 hu
   let p40:=nn (fun hu=>k34 p38 p39 hu)
   let p41:=fun hu=>k260 p40 hu
   k74 p10 p37 p41
  have k609:c 11 ≠ 1 → c 22 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k608 hu a1
   let p1:=nn (fun hu=>k607 hu a1)
   let p2:=fun hu=>k139 hu p1
   let p3:=nn (fun hu=>k8 hu p0 p2)
   let p4:=fun hu=>k146 p3 hu
   let p5:=fun hu=>k389 hu
   let p6:=fun hu=>k276 a1 hu
   let p7:=nn (fun hu=>k78 p5 p6 hu)
   let p8:=fun hu=>k375 p7 hu
   let p9:=nn (fun hu=>k84 p4 hu p8)
   let p10:=fun hu=>k299 hu p9
   let p11:=fun hu=>k604 hu p9 a0 a1
   let p12:=fun hu=>k477 a1 hu
   let p13:=nn (fun hu=>k87 p11 p12 hu)
   let p14:=fun hu=>k387 p13 hu
   let p15:=fun hu=>k314 hu p13
   let p16:=fun hu=>k225 hu p13
   let p17:=fun hu=>k561 hu p10 a0 p14 p15 p16
   let p18:=fun hu=>k388 hu
   let p19:=fun hu=>k181 p1 hu
   let p20:=nn (fun hu=>k33 p18 hu p19)
   let p21:=fun hu=>k203 hu p20
   let p22:=fun hu=>k546 hu a0 p14 p15 p16
   k21 p17 p21 p22
  have k610:c 22 = 1 → False :=fun a0=>
   let p0:=fun hu=>k608 hu a0
   let p1:=nn (fun hu=>k607 hu a0)
   let p2:=fun hu=>k139 hu p1
   let p3:=nn (fun hu=>k8 hu p0 p2)
   let p4:=nn (fun hu=>k609 hu a0)
   let p5:=fun hu=>k201 p4 hu
   let p6:=fun hu=>k389 hu
   let p7:=fun hu=>k276 a0 hu
   let p8:=nn (fun hu=>k78 p6 p7 hu)
   let p9:=fun hu=>k375 p8 hu
   let p10:=nn (fun hu=>k84 hu p5 p9)
   k146 p3 p10
  have k611:c 43 = 2 → c 24 ≠ 0 → c 10 ≠ 2 → c 52 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k390 hu
   let p1:=fun hu=>k406 hu a2
   let p2:=fun hu=>k147 hu a3
   let p3:=fun hu=>k142 hu a0
   let p4:=nn (fun hu=>k8 hu p2 p3)
   let p5:=fun hu=>k137 p4 hu
   let p6:=nn (fun hu=>k17 p5 hu a2)
   let p7:=fun hu=>k186 p6 hu
   let p8:=nn (fun hu=>k60 p1 p7 hu)
   let p9:=fun hu=>k161 hu p8
   let p10:=nn (fun hu=>k12 hu p0 p9)
   let p11:=fun hu=>k158 p10 hu
   let p12:=fun hu=>k183 p6 hu
   let p13:=fun hu=>k326 hu a0
   let p14:=nn (fun hu=>k52 hu p12 p13)
   let p15:=fun hu=>k110 hu p14
   let p16:=fun hu=>k115 hu p8
   let p17:=nn (fun hu=>k5 p15 hu p16)
   let p18:=fun hu=>k108 p17 hu
   let p19:=nn (fun hu=>k50 p11 p18 hu)
   let p20:=fun hu=>k143 p4 hu
   let p21:=fun hu=>k607 a2 hu
   let p22:=fun hu=>k389 hu
   let p23:=fun hu=>k374 hu a3
   let p24:=nn (fun hu=>k78 p22 p23 hu)
   let p25:=fun hu=>k277 hu p24
   let p26:=nn (fun hu=>k37 hu p21 p25)
   let p27:=fun hu=>k278 p26 hu
   let p28:=fun hu=>k380 a3 hu
   let p29:=nn (fun hu=>k86 p27 p28 hu)
   let p30:=fun hu=>k370 hu p29
   let p31:=nn (fun hu=>k77 p20 hu p30)
   let p32:=fun hu=>k288 hu p31
   let p33:=nn (fun hu=>k40 a1 p32 hu)
   let p34:=fun hu=>k286 p33 hu
   let p35:=fun hu=>k117 p17 hu
   let p36:=fun hu=>k238 hu p26
   let p37:=fun hu=>k321 p14 hu
   let p38:=fun hu=>k523 hu a2 p35 p12 p36 p37
   let p39:=fun hu=>k101 hu p29
   let p40:=nn (fun hu=>k2 hu p38 p39)
   let p41:=fun hu=>k90 p40 hu
   k588 p19 p34 p41
  have k612:c 3 ≠ 0 → c 25 ≠ 2 → c 43 = 1 → c 10 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k238 hu a4
   let p1:=fun hu=>k588 hu a1 a0
   let p2:=fun hu=>k325 hu a2
   let p3:=nn (fun hu=>k408 p1 a3 p2 hu a0)
   let p4:=nn (fun hu=>k432 p3 a1 hu a0)
   let p5:=fun hu=>k245 hu p4
   let p6:=nn (fun hu=>k28 p0 p5 hu)
   let p7:=fun hu=>k243 p6 hu
   let p8:=fun hu=>k334 hu p3
   let p9:=fun hu=>k211 hu a4
   let p10:=fun hu=>k229 hu p3
   let p11:=fun hu=>k233 hu a2
   let p12:=nn (fun hu=>k25 p10 p11 hu)
   let p13:=fun hu=>k237 p12 hu
   k428 p7 p8 p9 p13
  have k613:c 0 = 1 → c 43 = 1 → c 10 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k325 hu a1
   let p1:=fun hu=>k238 hu a3
   let p2:=fun hu=>k94 a0 hu
   let p3:=nn (fun hu=>k28 p1 p2 hu)
   let p4:=fun hu=>k243 p3 hu
   let p5:=nn (fun hu=>k602 hu p0 p4 a2 a0)
   let p6:=fun hu=>k229 hu p5
   let p7:=fun hu=>k233 hu a1
   let p8:=nn (fun hu=>k25 p6 p7 hu)
   let p9:=fun hu=>k334 hu p5
   let p10:=fun hu=>k211 hu a3
   let p11:=nn (fun hu=>k428 p4 p9 p10 hu)
   k237 p8 p11
  have k614:c 24 ≠ 0 → c 10 ≠ 2 → c 52 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k530 hu
   let p1:=fun hu=>k611 hu a0 a1 a2
   let p2:=nn (fun hu=>k70 p0 hu p1)
   let p3:=fun hu=>k360 p2 hu
   let p4:=fun hu=>k607 a1 hu
   let p5:=fun hu=>k389 hu
   let p6:=fun hu=>k374 hu a2
   let p7:=nn (fun hu=>k78 p5 p6 hu)
   let p8:=fun hu=>k277 hu p7
   let p9:=nn (fun hu=>k37 hu p4 p8)
   let p10:=fun hu=>k613 hu p2 a1 p9
   let p11:=fun hu=>k278 p9 hu
   let p12:=fun hu=>k380 a2 hu
   let p13:=nn (fun hu=>k86 p11 p12 hu)
   let p14:=fun hu=>k101 hu p13
   let p15:=nn (fun hu=>k2 hu p10 p14)
   let p16:=fun hu=>k90 p15 hu
   let p17:=nn (fun hu=>k612 p16 hu p2 a1 p9)
   let p18:=nn (fun hu=>k426 p17 hu a0)
   let p19:=fun hu=>k275 p18 hu
   let p20:=nn (fun hu=>k72 hu p3 p19)
   let p21:=fun hu=>k286 hu p17
   let p22:=nn (fun hu=>k40 a0 hu p21)
   let p23:=fun hu=>k288 p22 hu
   let p24:=fun hu=>k370 hu p13
   let p25:=nn (fun hu=>k77 hu p23 p24)
   k362 p20 p25
  have k615:c 10 ≠ 2 → c 52 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k147 hu a1
   let p1:=fun hu=>k530 hu
   let p2:=nn (fun hu=>k614 hu a0 a1)
   let p3:=fun hu=>k96 hu p2
   let p4:=fun hu=>k607 a0 hu
   let p5:=fun hu=>k389 hu
   let p6:=fun hu=>k374 hu a1
   let p7:=nn (fun hu=>k78 p5 p6 hu)
   let p8:=fun hu=>k277 hu p7
   let p9:=nn (fun hu=>k37 hu p4 p8)
   let p10:=fun hu=>k278 p9 hu
   let p11:=fun hu=>k380 a1 hu
   let p12:=nn (fun hu=>k86 p10 p11 hu)
   let p13:=fun hu=>k101 hu p12
   let p14:=nn (fun hu=>k2 p3 hu p13)
   let p15:=fun hu=>k613 p14 hu a0 p9
   let p16:=nn (fun hu=>k70 p1 p15 hu)
   let p17:=fun hu=>k142 hu p16
   let p18:=nn (fun hu=>k8 hu p0 p17)
   let p19:=fun hu=>k137 p18 hu
   let p20:=nn (fun hu=>k17 p19 hu a0)
   let p21:=fun hu=>k183 p20 hu
   let p22:=fun hu=>k326 hu p16
   let p23:=nn (fun hu=>k52 hu p21 p22)
   let p24:=fun hu=>k238 hu p9
   let p25:=fun hu=>k94 p14 hu
   let p26:=nn (fun hu=>k28 p24 p25 hu)
   let p27:=fun hu=>k243 p26 hu
   let p28:=nn (fun hu=>k602 hu p21 p27 a0 p14)
   k321 p23 p28
  have k616:c 56 = 2 → c 52 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k299 hu a1
   let p2:=fun hu=>k201 hu a1
   let p3:=fun hu=>k387 a0 hu
   let p4:=fun hu=>k314 hu a0
   let p5:=fun hu=>k225 hu a0
   let p6:=fun hu=>k561 hu p1 p2 p3 p4 p5
   let p7:=fun hu=>k546 hu p2 p3 p4 p5
   let p8:=nn (fun hu=>k21 p6 hu p7)
   let p9:=fun hu=>k203 p8 hu
   let p10:=nn (fun hu=>k615 hu a1)
   let p11:=fun hu=>k181 p10 hu
   k33 p0 p9 p11
  have k617:c 52 = 1 → False :=fun a0=>
   let p0:=fun hu=>k299 hu a0
   let p1:=fun hu=>k201 hu a0
   let p2:=fun hu=>k478 a0 hu
   let p3:=fun hu=>k616 hu a0
   let p4:=nn (fun hu=>k87 hu p2 p3)
   let p5:=fun hu=>k385 p4 hu
   let p6:=fun hu=>k312 hu p4
   let p7:=fun hu=>k223 hu p4
   let p8:=fun hu=>k599 hu p0 p1 p5 p6 p7
   let p9:=fun hu=>k575 hu p0 p1 p5 p6 p7
   let p10:=nn (fun hu=>k21 p8 hu p9)
   let p11:=fun hu=>k388 hu
   let p12:=nn (fun hu=>k615 hu a0)
   let p13:=fun hu=>k181 p12 hu
   let p14:=nn (fun hu=>k33 p11 hu p13)
   k203 p10 p14
  have k618:c 55 = 2 → c 5 ≠ 2 → c 47 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k617 hu
   let p1:=fun hu=>k381 hu a0
   let p2:=nn (fun hu=>k84 hu p0 p1)
   let p3:=fun hu=>k146 hu p2
   let p4:=fun hu=>k370 hu a0
   let p5:=nn (fun hu=>k77 a2 hu p4)
   let p6:=fun hu=>k144 hu p5
   k8 p3 p6 a1
  have k619:c 52 = 2 → c 14 ≠ 2 → c 42 ≠ 1 → c 28 ≠ 2 → c 51 ≠ 1 → c 46 ≠ 1 → c 26 ≠ 1 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k300 hu a0
   let p1:=nn (fun hu=>k44 hu a6 p0)
   let p2:=fun hu=>k295 p1 hu
   let p3:=nn (fun hu=>k83 p2 a4 hu)
   let p4:=fun hu=>k255 hu p3
   let p5:=fun hu=>k551 hu a2 p4 p2
   let p6:=fun hu=>k202 hu a0
   let p7:=nn (fun hu=>k19 hu a7 p6)
   let p8:=fun hu=>k197 p7 hu
   let p9:=nn (fun hu=>k76 p8 a5 hu)
   let p10:=fun hu=>k367 p9 hu
   let p11:=fun hu=>k560 hu p10 a2 p8 a7 a3
   let p12:=nn (fun hu=>k81 p5 hu p11)
   let p13:=fun hu=>k251 hu p12
   let p14:=nn (fun hu=>k30 hu p13 p4)
   let p15:=fun hu=>k347 hu p12
   let p16:=nn (fun hu=>k553 p7 hu p15 a1)
   k247 p14 p16
  have k620:c 52 = 0 → c 33 ≠ 1 → c 28 = 1 → c 51 ≠ 1 → c 46 ≠ 1 → c 26 ≠ 1 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k298 hu a0
   let p1:=nn (fun hu=>k44 p0 a5 hu)
   let p2:=fun hu=>k297 p1 hu
   let p3:=nn (fun hu=>k83 hu a3 p2)
   let p4:=fun hu=>k356 hu p3
   let p5:=fun hu=>k307 a2 hu
   let p6:=nn (fun hu=>k67 p4 p5 hu)
   let p7:=fun hu=>k355 p6 hu
   let p8:=fun hu=>k200 hu a0
   let p9:=nn (fun hu=>k19 p8 a6 hu)
   let p10:=fun hu=>k199 p9 hu
   let p11:=nn (fun hu=>k76 hu a4 p10)
   let p12:=fun hu=>k365 p11 hu
   let p13:=fun hu=>k253 hu p3
   let p14:=nn (fun hu=>k565 p7 p12 hu p13 a1 p5 p10 a6)
   let p15:=fun hu=>k343 p14 hu
   let p16:=fun hu=>k310 a2 hu
   let p17:=fun hu=>k59 p14 hu
   let p18:=fun hu=>k533 hu p12 p17 p10 a6
   k85 p15 p16 p18
  have k621:c 33 ≠ 1 → c 28 ≠ 2 → c 26 ≠ 1 → c 56 = 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k312 hu a3
   let p1:=nn (fun hu=>k48 p0 hu a1)
   let p2:=fun hu=>k385 a3 hu
   let p3:=fun hu=>k223 hu a3
   let p4:=fun hu=>k599 hu a2 a4 p2 p0 p3
   let p5:=fun hu=>k571 a1 hu a4 p2 p0 p3
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k209 p6 hu
   let p8:=fun hu=>k206 p6 hu
   let p9:=fun hu=>k620 hu a0 p1 p7 p8 a2 a4
   let p10:=fun hu=>k617 hu
   let p11:=nn (fun hu=>k84 p9 p10 hu)
   let p12:=fun hu=>k307 p1 hu
   let p13:=nn (fun hu=>k619 p11 hu p12 a1 p7 p8 a2 a4)
   let p14:=fun hu=>k222 p13 hu
   let p15:=nn (fun hu=>k53 hu a0 p14)
   let p16:=fun hu=>k247 hu p15
   let p17:=fun hu=>k300 hu p11
   let p18:=nn (fun hu=>k44 hu a2 p17)
   let p19:=fun hu=>k295 p18 hu
   let p20:=nn (fun hu=>k83 p19 p7 hu)
   let p21:=fun hu=>k255 hu p20
   let p22:=nn (fun hu=>k30 p16 hu p21)
   let p23:=fun hu=>k551 hu p12 p21 p19
   let p24:=fun hu=>k202 hu p11
   let p25:=nn (fun hu=>k19 hu a4 p24)
   let p26:=fun hu=>k197 p25 hu
   let p27:=nn (fun hu=>k76 p26 p8 hu)
   let p28:=fun hu=>k367 p27 hu
   let p29:=fun hu=>k560 hu p28 p12 p26 a4 a1
   let p30:=nn (fun hu=>k81 p23 hu p29)
   k251 p22 p30
  have k622:c 33 = 1 → c 26 ≠ 1 → c 56 = 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k385 a2 hu
   let p1:=fun hu=>k312 hu a2
   let p2:=fun hu=>k223 hu a2
   let p3:=fun hu=>k599 hu a1 a3 p0 p1 p2
   let p4:=fun hu=>k575 hu a1 a3 p0 p1 p2
   let p5:=nn (fun hu=>k21 p3 hu p4)
   let p6:=fun hu=>k164 hu p5
   let p7:=fun hu=>k331 a0 hu
   let p8:=nn (fun hu=>k88 p0 p7 hu)
   let p9:=fun hu=>k174 hu p8
   let p10:=nn (fun hu=>k13 hu p6 p9)
   let p11:=fun hu=>k248 hu a0
   let p12:=nn (fun hu=>k455 p10 p11 hu p4)
   let p13:=fun hu=>k295 hu p12
   let p14:=fun hu=>k221 hu a0
   let p15:=nn (fun hu=>k23 p2 p14 hu)
   let p16:=fun hu=>k190 hu p15
   let p17:=nn (fun hu=>k19 hu a3 p16)
   let p18:=fun hu=>k200 p17 hu
   let p19:=fun hu=>k617 hu
   let p20:=nn (fun hu=>k84 p18 p19 hu)
   let p21:=fun hu=>k300 hu p20
   k44 p13 a1 p21
  have k623:c 57 = 2 → c 49 ≠ 2 → c 11 ≠ 2 → c 17 ≠ 2 → c 51 ≠ 0 → c 53 ≠ 2 → c 8 ≠ 1 → c 12 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k13 hu a6 p0)
   let p2:=nn (fun hu=>k19 hu a8 a2)
   let p3:=fun hu=>k197 p2 hu
   let p4:=nn (fun hu=>k398 p1 p3 a7 hu)
   let p5:=fun hu=>k377 p4 hu
   let p6:=nn (fun hu=>k85 hu p5 a5)
   let p7:=fun hu=>k343 hu p6
   let p8:=fun hu=>k149 hu p2
   let p9:=fun hu=>k156 hu p4
   let p10:=nn (fun hu=>k11 p8 p9 hu)
   let p11:=fun hu=>k154 p10 hu
   let p12:=nn (fun hu=>k58 p7 hu p11)
   let p13:=fun hu=>k451 hu p7 a7 a2 a0
   let p14:=fun hu=>k551 hu p13 a3 a4
   let p15:=nn (fun hu=>k455 p1 hu a4 a7)
   let p16:=fun hu=>k251 p15 hu
   let p17:=nn (fun hu=>k81 p14 p16 hu)
   let p18:=fun hu=>k267 hu p17
   k559 p12 p18 a1 p3 a8
  have k624:c 26 ≠ 1 → c 56 = 0 → c 11 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k385 a1 hu
   let p1:=fun hu=>k622 hu a0 a1 a2
   let p2:=nn (fun hu=>k621 p1 hu a0 a1 a2)
   let p3:=fun hu=>k294 hu p2
   let p4:=nn (fun hu=>k44 hu a0 p3)
   let p5:=fun hu=>k298 p4 hu
   let p6:=fun hu=>k617 hu
   let p7:=nn (fun hu=>k84 p5 p6 hu)
   let p8:=fun hu=>k202 hu p7
   let p9:=nn (fun hu=>k19 hu a2 p8)
   let p10:=fun hu=>k197 p9 hu
   let p11:=fun hu=>k312 hu a1
   let p12:=fun hu=>k223 hu a1
   let p13:=fun hu=>k599 hu a0 a2 p0 p11 p12
   let p14:=fun hu=>k575 hu a0 a2 p0 p11 p12
   let p15:=nn (fun hu=>k21 p13 hu p14)
   let p16:=fun hu=>k206 p15 hu
   let p17:=nn (fun hu=>k76 p10 p16 hu)
   let p18:=fun hu=>k367 p17 hu
   let p19:=fun hu=>k295 p4 hu
   let p20:=fun hu=>k209 p15 hu
   let p21:=nn (fun hu=>k83 p19 p20 hu)
   let p22:=fun hu=>k255 hu p21
   let p23:=fun hu=>k311 p2 hu
   let p24:=fun hu=>k164 hu p15
   let p25:=fun hu=>k623 hu p18 p8 p22 p19 p23 p24 p14 a2
   let p26:=nn (fun hu=>k88 p0 hu p25)
   let p27:=fun hu=>k383 hu p26
   let p28:=nn (fun hu=>k85 hu p27 p23)
   let p29:=fun hu=>k343 hu p28
   let p30:=fun hu=>k149 hu p9
   let p31:=fun hu=>k376 hu p28
   let p32:=nn (fun hu=>k79 p31 hu p18)
   let p33:=fun hu=>k156 hu p32
   let p34:=nn (fun hu=>k11 p30 p33 hu)
   let p35:=fun hu=>k154 p34 hu
   let p36:=nn (fun hu=>k58 p29 hu p35)
   let p37:=fun hu=>k341 p36 hu
   let p38:=fun hu=>k551 hu p37 p22 p19
   let p39:=nn (fun hu=>k559 p36 hu p18 p10 a2)
   let p40:=fun hu=>k267 p39 hu
   let p41:=nn (fun hu=>k81 p38 hu p40)
   let p42:=fun hu=>k251 hu p41
   let p43:=fun hu=>k455 hu p42 p19 p14
   let p44:=fun hu=>k308 p2 hu
   let p45:=nn (fun hu=>k67 hu p37 p44)
   let p46:=fun hu=>k577 p45 hu p37 p10 p43 a2 p0
   let p47:=fun hu=>k581 hu p38 p29 p23 p46 p10 a2 p0
   k13 p43 p24 p47
  have k625:c 17 ≠ 1 → c 57 = 1 → c 51 ≠ 0 → c 56 = 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k624 hu a3 a4)
   let p1:=fun hu=>k296 p0 hu
   let p2:=nn (fun hu=>k83 a2 p1 hu)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k455 hu a0 a2 p3
   let p5:=fun hu=>k173 hu a1
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k255 hu p2
   let p8:=nn (fun hu=>k30 hu a0 p7)
   let p9:=fun hu=>k250 p8 hu
   let p10:=fun hu=>k383 hu a1
   let p11:=fun hu=>k312 hu a3
   let p12:=fun hu=>k293 p0 hu
   let p13:=nn (fun hu=>k48 p11 p12 hu)
   let p14:=fun hu=>k311 p13 hu
   let p15:=nn (fun hu=>k85 hu p10 p14)
   let p16:=fun hu=>k343 hu p15
   let p17:=fun hu=>k247 p8 hu
   let p18:=fun hu=>k134 hu a3
   let p19:=fun hu=>k132 hu p0
   let p20:=nn (fun hu=>k7 p18 p19 hu)
   let p21:=fun hu=>k130 p20 hu
   let p22:=nn (fun hu=>k19 hu a4 p21)
   let p23:=fun hu=>k197 p22 hu
   let p24:=fun hu=>k89 hu a1
   k581 p6 p9 p16 p14 p17 p23 a4 p24
  have k626:c 8 = 2 → c 50 ≠ 1 → c 51 ≠ 0 → c 56 = 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k312 hu a3
   let p1:=nn (fun hu=>k624 hu a3 a4)
   let p2:=fun hu=>k293 p1 hu
   let p3:=nn (fun hu=>k48 p0 p2 hu)
   let p4:=fun hu=>k311 p3 hu
   let p5:=fun hu=>k134 hu a3
   let p6:=fun hu=>k132 hu p1
   let p7:=nn (fun hu=>k7 p5 p6 hu)
   let p8:=fun hu=>k130 p7 hu
   let p9:=nn (fun hu=>k19 hu a4 p8)
   let p10:=fun hu=>k197 p9 hu
   let p11:=fun hu=>k385 a3 hu
   let p12:=nn (fun hu=>k584 a0 p4 hu p10 a4 p11)
   let p13:=fun hu=>k341 p12 hu
   let p14:=fun hu=>k168 a0 hu
   let p15:=fun hu=>k551 hu p13 p14 a2
   let p16:=fun hu=>k174 a0 hu
   let p17:=nn (fun hu=>k88 p11 hu p16)
   let p18:=fun hu=>k383 hu p17
   let p19:=nn (fun hu=>k85 hu p18 p4)
   let p20:=fun hu=>k343 hu p19
   let p21:=fun hu=>k14 hu a0
   let p22:=fun hu=>k578 hu p13 a2 p10 p21 a4 p11 p0
   k581 a0 p15 p20 p4 p22 p10 a4 p11
  have k627:c 57 = 1 → c 51 ≠ 0 → c 56 = 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k383 hu a0
   let p1:=fun hu=>k312 hu a2
   let p2:=nn (fun hu=>k624 hu a2 a3)
   let p3:=fun hu=>k293 p2 hu
   let p4:=nn (fun hu=>k48 p1 p3 hu)
   let p5:=fun hu=>k311 p4 hu
   let p6:=nn (fun hu=>k85 hu p0 p5)
   let p7:=fun hu=>k343 hu p6
   let p8:=fun hu=>k134 hu a2
   let p9:=fun hu=>k132 hu p2
   let p10:=nn (fun hu=>k7 p8 p9 hu)
   let p11:=fun hu=>k130 p10 hu
   let p12:=nn (fun hu=>k19 hu a3 p11)
   let p13:=fun hu=>k149 hu p12
   let p14:=fun hu=>k173 hu a0
   let p15:=nn (fun hu=>k625 hu a0 a1 a2 a3)
   let p16:=fun hu=>k251 p15 hu
   let p17:=fun hu=>k626 hu p16 a1 a2 a3
   let p18:=nn (fun hu=>k13 hu p14 p17)
   let p19:=fun hu=>k197 p12 hu
   let p20:=fun hu=>k254 p15 hu
   let p21:=nn (fun hu=>k83 a1 p20 hu)
   let p22:=fun hu=>k210 hu p21
   let p23:=nn (fun hu=>k398 p18 p19 p22 hu)
   let p24:=fun hu=>k156 hu p23
   let p25:=nn (fun hu=>k11 p13 p24 hu)
   let p26:=fun hu=>k154 p25 hu
   let p27:=nn (fun hu=>k58 p7 hu p26)
   let p28:=fun hu=>k80 p23 hu
   let p29:=nn (fun hu=>k559 p27 hu p28 p19 a3)
   let p30:=fun hu=>k341 p27 hu
   let p31:=fun hu=>k32 p15 hu
   let p32:=fun hu=>k551 hu p30 p31 a1
   let p33:=nn (fun hu=>k81 p32 p16 hu)
   k267 p29 p33
  have k628:c 17 = 1 → c 51 ≠ 0 → c 56 = 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k167 hu a0
   let p1:=fun hu=>k251 a0 hu
   let p2:=fun hu=>k626 hu p1 a1 a2 a3
   let p3:=nn (fun hu=>k13 hu p0 p2)
   let p4:=fun hu=>k134 hu a2
   let p5:=nn (fun hu=>k624 hu a2 a3)
   let p6:=fun hu=>k132 hu p5
   let p7:=nn (fun hu=>k7 p4 p6 hu)
   let p8:=fun hu=>k130 p7 hu
   let p9:=nn (fun hu=>k19 hu a3 p8)
   let p10:=fun hu=>k197 p9 hu
   let p11:=fun hu=>k254 a0 hu
   let p12:=nn (fun hu=>k83 a1 p11 hu)
   let p13:=fun hu=>k210 hu p12
   let p14:=fun hu=>k385 a2 hu
   let p15:=fun hu=>k627 hu a1 a2 a3
   let p16:=nn (fun hu=>k88 p14 p15 hu)
   let p17:=fun hu=>k32 a0 hu
   let p18:=fun hu=>k384 hu p16
   let p19:=nn (fun hu=>k623 p16 hu p8 p17 a1 p18 p0 p13 a3)
   let p20:=fun hu=>k80 hu p19
   k398 p3 p10 p13 p20
  have k629:c 51 ≠ 0 → c 56 = 0 → c 11 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k628 hu a0 a1 a2
   let p1:=nn (fun hu=>k624 hu a1 a2)
   let p2:=fun hu=>k296 p1 hu
   let p3:=nn (fun hu=>k83 a0 p2 hu)
   let p4:=fun hu=>k255 hu p3
   let p5:=nn (fun hu=>k30 hu p0 p4)
   let p6:=fun hu=>k46 p1 hu
   let p7:=fun hu=>k293 p1 hu
   let p8:=fun hu=>k489 hu a0 p6 p7
   let p9:=fun hu=>k385 a1 hu
   let p10:=fun hu=>k627 hu a0 a1 a2
   let p11:=nn (fun hu=>k88 p9 p10 hu)
   let p12:=fun hu=>k174 hu p11
   let p13:=fun hu=>k223 hu a1
   let p14:=nn (fun hu=>k572 p5 hu p8 p12 a2 p9 p13)
   let p15:=fun hu=>k134 hu a1
   let p16:=fun hu=>k132 hu p1
   let p17:=nn (fun hu=>k7 p15 p16 hu)
   let p18:=fun hu=>k130 p17 hu
   let p19:=nn (fun hu=>k19 hu a2 p18)
   let p20:=fun hu=>k210 hu p3
   let p21:=fun hu=>k455 hu p0 a0 p20
   let p22:=nn (fun hu=>k13 p21 hu p12)
   let p23:=fun hu=>k170 p22 hu
   let p24:=nn (fun hu=>k443 p19 p2 hu p23 p20 p11)
   k354 p14 p24
  have k630:c 2 = 2 → c 25 ≠ 0 → c 40 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=nn (fun hu=>k64 hu a2 p0)
   let p2:=fun hu=>k125 hu p1
   let p3:=fun hu=>k115 a0 hu
   let p4:=fun hu=>k459 p0 a2 hu p3
   let p5:=nn (fun hu=>k42 a1 hu p4)
   let p6:=fun hu=>k120 hu p5
   k6 p2 p6 a3
  have k631:c 24 = 0 → c 40 ≠ 1 → c 27 ≠ 1 → c 10 ≠ 2 → c 0 = 2 → c 5 ≠ 0 → c 43 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k268 hu a0
   let p1:=fun hu=>k284 a0 hu
   let p2:=fun hu=>k92 a4 hu
   let p3:=fun hu=>k630 hu p1 a1 p2
   let p4:=fun hu=>k71 hu a6
   let p5:=fun hu=>k234 hu a6
   let p6:=nn (fun hu=>k413 a3 hu p3 a1 p4 p5 a5)
   let p7:=fun hu=>k95 a4 hu
   let p8:=fun hu=>k600 a4 hu
   let p9:=fun hu=>k436 p6 hu p7 p8
   let p10:=nn (fun hu=>k47 hu a2 p9)
   let p11:=fun hu=>k303 p10 hu
   let p12:=fun hu=>k429 hu p9 p11
   let p13:=nn (fun hu=>k36 p0 hu p12)
   let p14:=fun hu=>k361 a6 hu
   let p15:=nn (fun hu=>k72 p11 hu p14)
   k274 p13 p15
  have k632:c 40 ≠ 1 → c 27 ≠ 1 → c 10 ≠ 2 → c 0 = 2 → c 0 ≠ 1 → c 24 ≠ 2 → c 5 ≠ 0 → c 43 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k600 a3 hu
   let p1:=fun hu=>k631 hu a0 a1 a2 a3 a6 a7
   let p2:=nn (fun hu=>k439 p0 a6 a4 hu p1)
   let p3:=fun hu=>k303 hu p2
   let p4:=nn (fun hu=>k47 p3 a1 hu)
   let p5:=fun hu=>k95 a3 hu
   let p6:=fun hu=>k436 hu p4 p5 p0
   let p7:=fun hu=>k71 hu a7
   let p8:=fun hu=>k234 hu a7
   let p9:=fun hu=>k412 hu a2 p7 p8 a6
   let p10:=nn (fun hu=>k62 p6 p9 hu)
   let p11:=fun hu=>k142 hu a7
   let p12:=nn (fun hu=>k8 a6 hu p11)
   let p13:=fun hu=>k138 p12 hu
   let p14:=nn (fun hu=>k17 hu p13 a2)
   let p15:=fun hu=>k182 p14 hu
   let p16:=fun hu=>k326 hu a7
   let p17:=nn (fun hu=>k40 p1 hu a5)
   let p18:=nn (fun hu=>k460 p4 p6 hu p16 p0 p17 a4)
   let p19:=fun hu=>k115 hu p18
   k410 p10 p15 p19 a0
  have k633:c 45 = 2 → c 16 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k339 hu a0
   let p1:=fun hu=>k75 hu a0
   let p2:=nn (fun hu=>k437 a1 p0 p1 hu)
   k610 p2
  have k634:c 10 ≠ 2 → c 0 = 2 → c 0 ≠ 1 → c 24 ≠ 2 → c 5 ≠ 0 → c 43 = 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k600 a1 hu
   let p1:=nn (fun hu=>k17 hu a6 a0)
   let p2:=fun hu=>k182 p1 hu
   let p3:=fun hu=>k71 hu a5
   let p4:=fun hu=>k234 hu a5
   let p5:=fun hu=>k412 hu a0 p3 p4 a4
   let p6:=fun hu=>k482 hu p2 p5 a0 a1 p0
   let p7:=nn (fun hu=>k25 p6 hu p4)
   let p8:=fun hu=>k227 p7 hu
   let p9:=nn (fun hu=>k632 hu p8 a0 a1 a2 a3 a4 a5)
   let p10:=fun hu=>k92 a1 hu
   let p11:=nn (fun hu=>k499 p9 p10 hu a2)
   let p12:=fun hu=>k633 hu p11
   let p13:=fun hu=>k425 hu p6 p12
   let p14:=nn (fun hu=>k47 hu p8 p13)
   let p15:=fun hu=>k303 p14 hu
   let p16:=nn (fun hu=>k439 p0 a4 a2 p15 hu)
   let p17:=fun hu=>k268 hu p16
   let p18:=fun hu=>k361 a5 hu
   let p19:=nn (fun hu=>k72 p15 hu p18)
   let p20:=fun hu=>k274 hu p19
   let p21:=fun hu=>k429 hu p13 p15
   k36 p17 p20 p21
  have k635:c 39 = 0 → c 16 ≠ 2 → c 0 ≠ 1 → c 5 ≠ 0 → c 43 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k606 a2 hu
   let p1:=fun hu=>k229 hu a0
   let p2:=fun hu=>k234 hu a4
   let p3:=nn (fun hu=>k25 p1 hu p2)
   let p4:=fun hu=>k227 p3 hu
   let p5:=fun hu=>k436 a0 hu a1 p0
   let p6:=nn (fun hu=>k47 hu p4 p5)
   let p7:=fun hu=>k303 p6 hu
   let p8:=nn (fun hu=>k439 p0 a3 a2 p7 hu)
   let p9:=fun hu=>k268 hu p8
   let p10:=fun hu=>k361 a4 hu
   let p11:=nn (fun hu=>k72 p7 hu p10)
   let p12:=fun hu=>k274 hu p11
   let p13:=fun hu=>k429 hu p5 p7
   k36 p9 p12 p13
  have k636:c 25 = 0 → c 0 ≠ 1 → c 24 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k284 hu a0
   let p1:=nn (fun hu=>k40 p0 hu a2)
   let p2:=fun hu=>k269 hu p1
   let p3:=fun hu=>k177 hu a0
   let p4:=fun hu=>k391 hu
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k176 p5 hu
   let p7:=nn (fun hu=>k36 hu p2 p6)
   let p8:=fun hu=>k606 a1 hu
   let p9:=nn (fun hu=>k439 p8 a3 a1 hu p0)
   k273 p7 p9
  have k637:c 0 ≠ 1 → c 24 ≠ 2 → c 5 ≠ 0 → c 43 = 2 → c 10 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k2 a5 a0 hu)
   let p1:=fun hu=>k95 p0 hu
   let p2:=fun hu=>k635 hu p1 a0 a2 a3
   let p3:=fun hu=>k636 hu a0 a1 a2
   let p4:=nn (fun hu=>k634 hu p0 a0 a1 a2 a3 a4)
   let p5:=fun hu=>k361 a3 hu
   let p6:=fun hu=>k92 p0 hu
   let p7:=fun hu=>k600 p0 hu
   let p8:=nn (fun hu=>k497 p2 p3 hu p4 p5 a1 p1 p6 p7)
   let p9:=fun hu=>k633 p8 hu
   let p10:=nn (fun hu=>k28 p9 hu p1)
   let p11:=fun hu=>k245 p10 hu
   let p12:=fun hu=>k71 hu a3
   let p13:=fun hu=>k234 hu a3
   let p14:=fun hu=>k494 hu p2 p11 p4
   let p15:=nn (fun hu=>k42 p3 hu p14)
   let p16:=fun hu=>k120 hu p15
   let p17:=nn (fun hu=>k6 hu p16 p6)
   let p18:=fun hu=>k125 p17 hu
   let p19:=fun hu=>k122 p17 hu
   k438 p11 p2 p12 p13 p18 p19 a2
  have k638:c 39 = 0 → c 16 ≠ 2 → c 21 ≠ 0 → c 43 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k610 hu
   let p1:=fun hu=>k436 a0 hu a1 p0
   let p2:=fun hu=>k229 hu a0
   let p3:=fun hu=>k234 hu a3
   let p4:=nn (fun hu=>k25 p2 hu p3)
   let p5:=fun hu=>k227 p4 hu
   let p6:=nn (fun hu=>k47 hu p5 p1)
   let p7:=fun hu=>k303 p6 hu
   let p8:=fun hu=>k429 hu p1 p7
   let p9:=nn (fun hu=>k36 a2 hu p8)
   let p10:=fun hu=>k361 a3 hu
   let p11:=nn (fun hu=>k72 p7 hu p10)
   k274 p9 p11
  have k639:c 15 ≠ 0 → c 45 ≠ 2 → c 21 ≠ 0 → c 43 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k425 hu a0 a1
   let p1:=fun hu=>k234 hu a3
   let p2:=nn (fun hu=>k25 a0 hu p1)
   let p3:=fun hu=>k227 p2 hu
   let p4:=nn (fun hu=>k47 hu p3 p0)
   let p5:=fun hu=>k303 p4 hu
   let p6:=fun hu=>k429 hu p0 p5
   let p7:=nn (fun hu=>k36 a2 hu p6)
   let p8:=fun hu=>k361 a3 hu
   let p9:=nn (fun hu=>k72 p5 hu p8)
   k274 p7 p9
  have k640:c 5 = 1 → c 43 = 2 → c 10 ≠ 1 → c 55 ≠ 2 → c 47 ≠ 0 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k144 a0 hu
   let p1:=nn (fun hu=>k77 a4 p0 hu)
   let p2:=fun hu=>k289 hu p1
   let p3:=fun hu=>k9 hu a0
   let p4:=nn (fun hu=>k637 hu p2 p3 a1 a2 a5)
   let p5:=fun hu=>k100 p4 hu
   let p6:=nn (fun hu=>k86 hu p5 a3)
   let p7:=fun hu=>k278 hu p6
   let p8:=fun hu=>k608 a0 hu
   let p9:=nn (fun hu=>k37 p7 p8 hu)
   let p10:=fun hu=>k240 hu p9
   let p11:=fun hu=>k97 p4 hu
   let p12:=nn (fun hu=>k40 hu p11 p2)
   let p13:=fun hu=>k268 hu p12
   let p14:=fun hu=>k638 hu p10 p13 a1
   let p15:=fun hu=>k284 p12 hu
   let p16:=fun hu=>k94 p4 hu
   let p17:=nn (fun hu=>k28 hu p16 p10)
   let p18:=fun hu=>k633 hu p17
   let p19:=nn (fun hu=>k639 hu p18 p13 a1)
   let p20:=fun hu=>k235 p19 hu
   let p21:=nn (fun hu=>k437 p17 hu p20 p8)
   let p22:=fun hu=>k336 p21 hu
   let p23:=nn (fun hu=>k62 p14 hu p22)
   let p24:=fun hu=>k71 hu a1
   let p25:=fun hu=>k234 hu a1
   let p26:=nn (fun hu=>k412 p23 hu p24 p25 p3)
   let p27:=fun hu=>k361 a1 hu
   let p28:=nn (fun hu=>k497 p14 p15 p18 p26 p27 p2 p10 hu p8)
   let p29:=fun hu=>k244 p17 hu
   let p30:=fun hu=>k350 p23 hu
   let p31:=nn (fun hu=>k64 p29 p30 hu)
   k127 p28 p31
  have k641:c 16 = 0 → c 45 ≠ 0 → c 39 ≠ 0 → c 25 ≠ 0 → c 24 ≠ 2 → c 45 ≠ 2 → c 10 = 2 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k244 a0 hu
   let p1:=fun hu=>k241 a0 hu
   let p2:=nn (fun hu=>k74 a1 hu a5)
   let p3:=fun hu=>k338 hu p2
   let p4:=nn (fun hu=>k57 p1 p3 hu)
   let p5:=fun hu=>k336 p4 hu
   let p6:=nn (fun hu=>k62 a2 hu p5)
   let p7:=fun hu=>k350 p6 hu
   let p8:=fun hu=>k29 a0 hu
   let p9:=fun hu=>k610 hu
   let p10:=nn (fun hu=>k497 a2 a3 a5 a6 a7 a4 p8 hu p9)
   let p11:=fun hu=>k127 p10 hu
   k64 p0 p7 p11
  have k642:c 0 = 1 → c 16 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k100 a0 hu
   let p1:=nn (fun hu=>k86 hu p0 a2)
   let p2:=fun hu=>k278 hu p1
   let p3:=fun hu=>k610 hu
   let p4:=fun hu=>k94 a0 hu
   let p5:=nn (fun hu=>k28 a1 p4 hu)
   let p6:=fun hu=>k240 p5 hu
   k37 p2 p3 p6
  have k643:c 24 = 0 → c 45 ≠ 2 → c 10 = 2 → c 43 = 2 → c 55 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k268 hu a0
   let p1:=nn (fun hu=>k639 hu a1 p0 a3)
   let p2:=fun hu=>k229 p1 hu
   let p3:=fun hu=>k284 a0 hu
   let p4:=fun hu=>k361 a3 hu
   let p5:=fun hu=>k41 a0 hu
   let p6:=fun hu=>k235 p1 hu
   let p7:=fun hu=>k641 hu p6 p2 p3 p5 a1 a2 p4
   let p8:=fun hu=>k642 hu p7 a4
   let p9:=nn (fun hu=>k2 a5 p8 hu)
   let p10:=fun hu=>k95 p9 hu
   let p11:=fun hu=>k92 p9 hu
   let p12:=fun hu=>k610 hu
   k497 p2 p3 a1 a2 p4 p5 p10 p11 p12
  have k644:c 15 = 0 → c 24 = 1 → c 24 ≠ 2 → c 16 ≠ 2 → c 3 ≠ 2 → c 0 ≠ 1 → c 45 ≠ 2 → c 10 = 2 → c 44 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k226 a0 hu
   let p1:=fun hu=>k229 a0 hu
   let p2:=fun hu=>k187 a7 hu
   let p3:=fun hu=>k606 a5 hu
   let p4:=fun hu=>k460 hu p1 p2 a9 p3 a1 a5
   let p5:=nn (fun hu=>k47 p0 hu p4)
   let p6:=fun hu=>k304 p5 hu
   let p7:=nn (fun hu=>k72 hu p6 a8)
   let p8:=fun hu=>k273 hu p7
   let p9:=fun hu=>k269 hu a1
   let p10:=nn (fun hu=>k497 p1 hu a6 a7 a8 a2 a3 a4 p3)
   let p11:=fun hu=>k177 hu p10
   let p12:=fun hu=>k391 hu
   let p13:=nn (fun hu=>k16 p11 p12 hu)
   let p14:=fun hu=>k176 p13 hu
   k36 p8 p9 p14
  have k645:c 0 ≠ 1 → c 24 ≠ 0 → c 45 ≠ 2 → c 10 = 2 → c 43 = 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k2 a5 a0 hu)
   let p1:=fun hu=>k98 p0 hu
   let p2:=nn (fun hu=>k40 a1 hu p1)
   let p3:=fun hu=>k95 p0 hu
   let p4:=fun hu=>k92 p0 hu
   let p5:=fun hu=>k361 a4 hu
   let p6:=fun hu=>k184 a3 hu
   let p7:=fun hu=>k644 hu p2 p1 p3 p4 a0 a2 a3 p5 p6
   let p8:=nn (fun hu=>k639 p7 a2 hu a4)
   let p9:=fun hu=>k187 a3 hu
   let p10:=fun hu=>k234 hu a4
   let p11:=fun hu=>k600 p0 hu
   let p12:=nn (fun hu=>k25 p7 hu p10)
   let p13:=fun hu=>k227 p12 hu
   let p14:=nn (fun hu=>k464 p9 p6 p10 p11 p13 p2 hu a1 a0)
   k273 p8 p14
  have k646:c 45 ≠ 2 → c 10 = 2 → c 43 = 2 → c 55 ≠ 2 → c 47 ≠ 0 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k643 hu a0 a1 a2 a3 a5
   let p1:=nn (fun hu=>k645 hu p0 a0 a1 a2 a5)
   let p2:=nn (fun hu=>k642 p1 hu a3)
   let p3:=fun hu=>k244 p2 hu
   let p4:=fun hu=>k29 p2 hu
   let p5:=fun hu=>k97 p1 hu
   let p6:=nn (fun hu=>k40 p0 p5 hu)
   let p7:=fun hu=>k289 p6 hu
   let p8:=nn (fun hu=>k77 a4 hu p7)
   let p9:=fun hu=>k363 hu p8
   let p10:=fun hu=>k361 a2 hu
   let p11:=nn (fun hu=>k72 hu p9 p10)
   let p12:=fun hu=>k273 hu p11
   let p13:=fun hu=>k638 hu p4 p12 a2
   let p14:=nn (fun hu=>k639 hu a0 p12 a2)
   let p15:=fun hu=>k235 p14 hu
   let p16:=fun hu=>k610 hu
   let p17:=nn (fun hu=>k437 p2 hu p15 p16)
   let p18:=fun hu=>k336 p17 hu
   let p19:=nn (fun hu=>k62 p13 hu p18)
   let p20:=fun hu=>k350 p19 hu
   let p21:=fun hu=>k187 a1 hu
   let p22:=fun hu=>k184 a1 hu
   let p23:=nn (fun hu=>k457 p2 hu p15 p13 p21 p22 p16)
   let p24:=fun hu=>k122 hu p23
   let p25:=fun hu=>k91 p1 hu
   let p26:=nn (fun hu=>k6 p24 p25 hu)
   let p27:=fun hu=>k127 p26 hu
   k64 p3 p20 p27
  have k647:c 24 = 1 → c 25 ≠ 2 → c 39 ≠ 0 → c 27 ≠ 0 → c 0 ≠ 1 → c 37 ≠ 2 → c 44 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k269 hu a0
   let p1:=fun hu=>k285 a0 hu
   let p2:=nn (fun hu=>k42 hu p1 a1)
   let p3:=fun hu=>k177 hu p2
   let p4:=fun hu=>k391 hu
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k176 p5 hu
   let p7:=nn (fun hu=>k36 hu p0 p6)
   let p8:=fun hu=>k606 a4 hu
   let p9:=fun hu=>k460 hu a2 a5 a7 p8 a0 a4
   let p10:=nn (fun hu=>k47 a3 hu p9)
   let p11:=fun hu=>k304 p10 hu
   let p12:=nn (fun hu=>k72 hu p11 a6)
   k273 p7 p12
  have k648:c 43 = 2 → c 10 ≠ 1 → c 55 ≠ 2 → c 5 ≠ 2 → c 47 ≠ 0 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k640 hu a0 a1 a2 a4 a5
   let p1:=nn (fun hu=>k8 hu p0 a3)
   let p2:=fun hu=>k137 p1 hu
   let p3:=nn (fun hu=>k17 p2 a1 hu)
   let p4:=nn (fun hu=>k646 hu p3 a0 a2 a4 a5)
   let p5:=fun hu=>k339 hu p4
   let p6:=fun hu=>k75 hu p4
   let p7:=fun hu=>k610 hu
   let p8:=fun hu=>k437 hu p5 p6 p7
   let p9:=fun hu=>k642 hu p8 a2
   let p10:=nn (fun hu=>k2 a5 p9 hu)
   let p11:=fun hu=>k92 p10 hu
   let p12:=fun hu=>k499 hu p11 p8 p9
   let p13:=fun hu=>k411 hu p12 p5 p8
   let p14:=fun hu=>k494 hu p13 p12 p3
   let p15:=fun hu=>k392 hu
   let p16:=fun hu=>k260 hu p4
   let p17:=nn (fun hu=>k34 hu p15 p16)
   let p18:=fun hu=>k257 p17 hu
   let p19:=fun hu=>k187 p3 hu
   let p20:=fun hu=>k361 a0 hu
   let p21:=fun hu=>k326 hu a0
   let p22:=fun hu=>k647 hu p14 p13 p18 p9 p19 p20 p21
   let p23:=fun hu=>k98 p10 hu
   let p24:=nn (fun hu=>k40 hu p22 p23)
   let p25:=fun hu=>k284 p24 hu
   let p26:=nn (fun hu=>k42 p25 hu p14)
   let p27:=fun hu=>k120 hu p26
   let p28:=nn (fun hu=>k6 hu p27 p11)
   let p29:=fun hu=>k495 hu p28 p3
   let p30:=nn (fun hu=>k62 p13 p29 hu)
   let p31:=fun hu=>k125 p28 hu
   let p32:=nn (fun hu=>k64 p31 p12 hu)
   k351 p30 p32
  have k649:c 16 ≠ 0 → c 27 ≠ 0 → c 44 ≠ 2 → c 39 ≠ 0 → c 2 ≠ 0 → c 10 = 2 → c 55 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k642 hu a0 a6
   let p1:=nn (fun hu=>k2 a7 p0 hu)
   let p2:=fun hu=>k92 p1 hu
   let p3:=fun hu=>k499 hu p2 a0 p0
   let p4:=fun hu=>k494 hu a3 p3 a5
   let p5:=fun hu=>k187 a5 hu
   let p6:=fun hu=>k184 a5 hu
   let p7:=fun hu=>k647 hu p4 a3 a1 p0 p5 a2 p6
   let p8:=fun hu=>k98 p1 hu
   let p9:=nn (fun hu=>k40 hu p7 p8)
   let p10:=fun hu=>k284 p9 hu
   let p11:=nn (fun hu=>k42 p10 hu p4)
   let p12:=fun hu=>k120 hu p11
   let p13:=nn (fun hu=>k6 hu p12 p2)
   let p14:=fun hu=>k630 hu p10 p3 p2
   let p15:=nn (fun hu=>k5 a4 hu p14)
   let p16:=fun hu=>k108 p15 hu
   let p17:=fun hu=>k417 hu a4 p5
   let p18:=nn (fun hu=>k50 hu p16 p17)
   k122 p13 p18
  have k650:c 0 ≠ 1 → c 24 ≠ 2 → c 45 ≠ 2 → c 16 ≠ 2 → c 27 ≠ 0 → c 44 ≠ 2 → c 39 ≠ 0 → c 10 = 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k2 a8 a0 hu)
   let p1:=fun hu=>k92 p0 hu
   let p2:=fun hu=>k600 p0 hu
   let p3:=nn (fun hu=>k497 a6 hu a2 a7 a5 a1 a3 p1 p2)
   let p4:=fun hu=>k284 hu p3
   let p5:=fun hu=>k43 p3 hu
   let p6:=fun hu=>k187 a7 hu
   let p7:=fun hu=>k184 a7 hu
   let p8:=fun hu=>k647 hu p5 a6 a4 a0 p6 a5 p7
   k40 p4 p8 a1
  have k651:c 24 ≠ 2 → c 16 = 0 → c 27 ≠ 0 → c 44 ≠ 2 → c 39 ≠ 0 → c 10 = 2 → c 15 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k244 a1 hu
   let p1:=fun hu=>k633 hu a1
   let p2:=fun hu=>k29 a1 hu
   let p3:=nn (fun hu=>k650 hu a0 p1 p2 a2 a3 a4 a5 a7)
   let p4:=fun hu=>k97 p3 hu
   let p5:=nn (fun hu=>k40 hu p4 a0)
   let p6:=fun hu=>k284 p5 hu
   let p7:=fun hu=>k610 hu
   let p8:=nn (fun hu=>k497 a4 p6 p1 a5 a3 a0 p2 hu p7)
   let p9:=fun hu=>k127 p8 hu
   let p10:=nn (fun hu=>k64 p0 hu p9)
   let p11:=fun hu=>k350 hu p10
   let p12:=nn (fun hu=>k641 a1 hu a4 p6 a0 p1 a5 a3)
   let p13:=fun hu=>k235 hu p12
   let p14:=nn (fun hu=>k25 p13 a6 hu)
   let p15:=fun hu=>k231 p14 hu
   k62 a4 p11 p15
  have k652:c 39 = 2 → c 16 = 0 → c 15 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k336 hu a0
   let p1:=fun hu=>k231 hu a0
   let p2:=nn (fun hu=>k25 hu a2 p1)
   let p3:=fun hu=>k235 p2 hu
   let p4:=fun hu=>k610 hu
   k437 a1 p0 p3 p4
  have k653:c 44 ≠ 2 → c 39 ≠ 0 → c 2 ≠ 0 → c 10 = 2 → c 44 ≠ 1 → c 15 ≠ 1 → c 55 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k72 hu a4 a0)
   let p1:=fun hu=>k303 hu p0
   let p2:=nn (fun hu=>k649 hu p1 a0 a1 a2 a3 a6 a7)
   let p3:=fun hu=>k652 hu p2 a5
   let p4:=nn (fun hu=>k62 a1 hu p3)
   let p5:=fun hu=>k495 p4 hu a3
   let p6:=nn (fun hu=>k651 hu p2 p1 a0 a1 a3 a5 a7)
   let p7:=fun hu=>k98 hu p6
   let p8:=nn (fun hu=>k2 a7 hu p7)
   let p9:=fun hu=>k91 p8 hu
   let p10:=fun hu=>k244 p2 hu
   let p11:=fun hu=>k350 p4 hu
   let p12:=nn (fun hu=>k64 p10 p11 hu)
   let p13:=fun hu=>k127 hu p12
   k6 p5 p9 p13
  have k654:c 16 = 0 → c 24 ≠ 1 → c 39 ≠ 0 → c 10 = 2 → c 15 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k652 hu a0 a4
   let p1:=nn (fun hu=>k62 a2 hu p0)
   let p2:=fun hu=>k495 p1 hu a3
   let p3:=fun hu=>k244 a0 hu
   let p4:=fun hu=>k350 p1 hu
   let p5:=nn (fun hu=>k64 p3 p4 hu)
   let p6:=fun hu=>k127 hu p5
   let p7:=nn (fun hu=>k6 p2 hu p6)
   let p8:=fun hu=>k120 p7 hu
   let p9:=fun hu=>k494 hu a2 p4 a3
   let p10:=nn (fun hu=>k42 hu p8 p9)
   let p11:=fun hu=>k284 hu p10
   let p12:=fun hu=>k91 hu p7
   let p13:=nn (fun hu=>k2 a5 p12 hu)
   let p14:=fun hu=>k98 p13 hu
   k40 p11 a1 p14
  have k655:c 10 ≠ 1 → c 0 ≠ 0 → c 55 ≠ 2 → c 5 ≠ 2 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k530 hu
   let p1:=fun hu=>k648 hu a0 a2 a3 a4 a1
   let p2:=nn (fun hu=>k70 p0 hu p1)
   let p3:=fun hu=>k325 hu p2
   let p4:=fun hu=>k141 hu p2
   let p5:=nn (fun hu=>k8 hu p4 a3)
   let p6:=fun hu=>k137 p5 hu
   let p7:=nn (fun hu=>k17 p6 a0 hu)
   let p8:=fun hu=>k184 p7 hu
   let p9:=nn (fun hu=>k52 hu p3 p8)
   let p10:=fun hu=>k321 p9 hu
   let p11:=fun hu=>k110 hu p9
   let p12:=fun hu=>k360 p2 hu
   let p13:=fun hu=>k233 hu p2
   let p14:=nn (fun hu=>k653 hu p10 p11 p7 p12 p13 a2 a1)
   let p15:=fun hu=>k364 p14 hu
   let p16:=nn (fun hu=>k77 a4 hu p15)
   let p17:=fun hu=>k288 hu p16
   let p18:=fun hu=>k654 hu p17 p10 p7 p13 a1
   let p19:=fun hu=>k642 hu p18 a2
   let p20:=nn (fun hu=>k2 a1 p19 hu)
   let p21:=fun hu=>k98 p20 hu
   let p22:=nn (fun hu=>k40 hu p17 p21)
   let p23:=fun hu=>k284 p22 hu
   let p24:=fun hu=>k92 p20 hu
   let p25:=fun hu=>k499 hu p24 p18 p19
   let p26:=fun hu=>k494 hu p10 p25 p7
   let p27:=nn (fun hu=>k42 p23 hu p26)
   let p28:=fun hu=>k120 hu p27
   let p29:=nn (fun hu=>k6 hu p28 p24)
   let p30:=fun hu=>k630 hu p23 p25 p24
   let p31:=nn (fun hu=>k5 p11 hu p30)
   let p32:=fun hu=>k108 p31 hu
   let p33:=fun hu=>k187 p7 hu
   let p34:=fun hu=>k417 hu p11 p33
   let p35:=nn (fun hu=>k50 hu p32 p34)
   k122 p29 p35
  have k656:c 56 = 0 → c 11 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k629 hu a0 a1)
   let p1:=fun hu=>k208 hu p0
   let p2:=fun hu=>k388 hu
   let p3:=fun hu=>k102 hu a0
   let p4:=fun hu=>k134 hu a0
   let p5:=nn (fun hu=>k624 hu a0 a1)
   let p6:=fun hu=>k132 hu p5
   let p7:=nn (fun hu=>k7 p4 p6 hu)
   let p8:=fun hu=>k130 p7 hu
   let p9:=nn (fun hu=>k19 hu a1 p8)
   let p10:=fun hu=>k200 p9 hu
   let p11:=fun hu=>k617 hu
   let p12:=nn (fun hu=>k84 p10 p11 hu)
   let p13:=fun hu=>k381 p12 hu
   let p14:=fun hu=>k148 hu p12
   let p15:=fun hu=>k371 hu a0
   let p16:=nn (fun hu=>k655 hu p3 p13 p14 p15)
   let p17:=fun hu=>k180 p16 hu
   let p18:=nn (fun hu=>k33 p2 p17 hu)
   let p19:=fun hu=>k204 hu p18
   let p20:=nn (fun hu=>k21 p1 hu p19)
   let p21:=fun hu=>k164 hu p20
   let p22:=fun hu=>k312 hu a0
   let p23:=fun hu=>k293 p5 hu
   let p24:=nn (fun hu=>k48 p22 p23 hu)
   let p25:=fun hu=>k311 p24 hu
   let p26:=fun hu=>k356 hu p0
   let p27:=fun hu=>k308 p24 hu
   let p28:=nn (fun hu=>k67 p26 hu p27)
   let p29:=fun hu=>k341 hu p28
   let p30:=fun hu=>k197 p9 hu
   let p31:=fun hu=>k385 a0 hu
   let p32:=fun hu=>k584 hu p25 p29 p30 a1 p31
   let p33:=nn (fun hu=>k13 hu p21 p32)
   let p34:=nn (fun hu=>k398 p33 p30 p19 hu)
   let p35:=fun hu=>k377 p34 hu
   let p36:=nn (fun hu=>k85 hu p35 p25)
   let p37:=fun hu=>k343 hu p36
   let p38:=fun hu=>k149 hu p9
   let p39:=fun hu=>k156 hu p34
   let p40:=nn (fun hu=>k11 p38 p39 hu)
   let p41:=fun hu=>k154 p40 hu
   k58 p37 p29 p41
  have k657:c 52 = 2 → c 11 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k656 hu a1
   let p1:=fun hu=>k517 hu
   let p2:=nn (fun hu=>k87 p0 p1 hu)
   let p3:=fun hu=>k225 hu p2
   let p4:=fun hu=>k202 hu a0
   let p5:=nn (fun hu=>k19 hu a1 p4)
   let p6:=fun hu=>k128 hu p5
   let p7:=fun hu=>k136 hu p2
   let p8:=nn (fun hu=>k7 p6 hu p7)
   let p9:=fun hu=>k132 p8 hu
   let p10:=fun hu=>k300 hu a0
   let p11:=nn (fun hu=>k44 hu p9 p10)
   let p12:=fun hu=>k295 p11 hu
   let p13:=fun hu=>k314 hu p2
   let p14:=fun hu=>k555 hu p12 p9 p13
   let p15:=fun hu=>k387 p2 hu
   let p16:=fun hu=>k561 hu p9 a1 p15 p13 p3
   let p17:=fun hu=>k546 hu a1 p15 p13 p3
   let p18:=nn (fun hu=>k21 p16 hu p17)
   let p19:=fun hu=>k209 p18 hu
   let p20:=fun hu=>k206 p18 hu
   k619 a0 p3 p14 p13 p19 p20 p9 a1
  have k658:c 5 = 2 → c 22 = 0 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k38 a1 hu
   let p1:=fun hu=>k529 p0 hu
   let p2:=fun hu=>k139 a0 hu
   let p3:=fun hu=>k613 a2 hu p2 a1
   let p4:=fun hu=>k142 a0 hu
   k70 p1 p3 p4
  have k659:c 0 = 1 → c 52 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k610 hu
   let p1:=fun hu=>k379 a1 hu
   let p2:=fun hu=>k100 a0 hu
   let p3:=nn (fun hu=>k86 p1 p2 hu)
   let p4:=fun hu=>k280 hu p3
   let p5:=nn (fun hu=>k37 hu p0 p4)
   let p6:=fun hu=>k238 hu p5
   let p7:=fun hu=>k94 a0 hu
   let p8:=nn (fun hu=>k28 p6 p7 hu)
   let p9:=fun hu=>k243 p8 hu
   let p10:=fun hu=>k211 hu p5
   let p11:=fun hu=>k418 hu p9 p10
   let p12:=fun hu=>k658 hu p5 a0
   let p13:=nn (fun hu=>k618 p3 p12 hu)
   let p14:=fun hu=>k362 hu p13
   let p15:=fun hu=>k530 hu
   let p16:=fun hu=>k146 hu a1
   let p17:=nn (fun hu=>k8 p16 hu p12)
   let p18:=fun hu=>k141 p17 hu
   let p19:=nn (fun hu=>k70 p15 p18 hu)
   let p20:=fun hu=>k361 p19 hu
   let p21:=nn (fun hu=>k72 p14 hu p20)
   let p22:=fun hu=>k304 hu p21
   let p23:=fun hu=>k274 hu p21
   let p24:=fun hu=>k287 hu p13
   let p25:=fun hu=>k97 a0 hu
   let p26:=nn (fun hu=>k40 p24 p25 hu)
   let p27:=fun hu=>k270 hu p26
   let p28:=nn (fun hu=>k36 hu p23 p27)
   let p29:=fun hu=>k271 p28 hu
   let p30:=fun hu=>k396 hu
   let p31:=nn (fun hu=>k56 p29 p30 hu)
   let p32:=fun hu=>k302 hu p31
   let p33:=nn (fun hu=>k47 hu p22 p32)
   let p34:=fun hu=>k226 hu p33
   let p35:=fun hu=>k234 hu p19
   let p36:=nn (fun hu=>k25 p34 hu p35)
   let p37:=fun hu=>k236 p36 hu
   let p38:=fun hu=>k257 hu p33
   let p39:=fun hu=>k392 hu
   let p40:=nn (fun hu=>k34 p38 p39 hu)
   let p41:=fun hu=>k260 p40 hu
   k74 p11 p37 p41
  have k660:c 11 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k617 hu
   let p1:=fun hu=>k657 hu a0
   let p2:=nn (fun hu=>k84 hu p0 p1)
   let p3:=fun hu=>k659 hu p2
   let p4:=fun hu=>k656 hu a0
   let p5:=fun hu=>k517 hu
   let p6:=nn (fun hu=>k87 p4 p5 hu)
   let p7:=fun hu=>k104 hu p6
   let p8:=nn (fun hu=>k2 hu p3 p7)
   let p9:=fun hu=>k90 p8 hu
   let p10:=fun hu=>k96 p8 hu
   let p11:=fun hu=>k93 p8 hu
   let p12:=fun hu=>k609 a0 hu
   let p13:=fun hu=>k146 hu p2
   let p14:=nn (fun hu=>k434 p11 p9 p12 p13 hu p10)
   let p15:=fun hu=>k362 p14 hu
   let p16:=fun hu=>k373 hu p6
   let p17:=nn (fun hu=>k77 p15 hu p16)
   let p18:=fun hu=>k288 hu p17
   let p19:=nn (fun hu=>k40 p10 p18 hu)
   let p20:=fun hu=>k286 p19 hu
   let p21:=fun hu=>k530 hu
   let p22:=fun hu=>k144 hu p17
   let p23:=nn (fun hu=>k8 p13 p22 hu)
   let p24:=fun hu=>k142 p23 hu
   let p25:=nn (fun hu=>k70 p21 hu p24)
   let p26:=fun hu=>k139 p23 hu
   let p27:=fun hu=>k379 p2 hu
   let p28:=fun hu=>k369 p17 hu
   let p29:=nn (fun hu=>k86 p27 p28 hu)
   let p30:=fun hu=>k280 hu p29
   let p31:=nn (fun hu=>k37 hu p12 p30)
   k612 p9 p20 p25 p26 p31
  have k661:c 11 = 2 → False :=fun a0=>
   let p0:=fun hu=>k20 hu a0
   k660 p0
  have k662:c 4 = 1 → False :=fun a0=>
   let p0:=fun hu=>k129 a0 hu
   k660 p0
  have k663:c 6 = 1 → False :=fun a0=>
   let p0:=fun hu=>k150 a0 hu
   k660 p0
  have k664:c 14 = 1 → False :=fun a0=>
   let p0:=fun hu=>k189 hu a0
   k660 p0
  have k665:c 20 = 1 → False :=fun a0=>
   let p0:=fun hu=>k192 hu a0
   k660 p0
  have k666:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k195 hu a0
   k660 p0
  have k667:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k198 hu a0
   k660 p0
  have k668:c 5 = 2 → c 0 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k90 a1 hu
   let p1:=fun hu=>k96 a1 hu
   let p2:=fun hu=>k93 a1 hu
   let p3:=fun hu=>k3 a1 hu
   let p4:=fun hu=>k606 p3 hu
   let p5:=fun hu=>k10 hu a0
   let p6:=nn (fun hu=>k434 p2 p0 p4 p5 hu p1)
   let p7:=fun hu=>k362 p6 hu
   let p8:=fun hu=>k145 a0 hu
   let p9:=nn (fun hu=>k77 p7 hu p8)
   let p10:=fun hu=>k288 hu p9
   let p11:=nn (fun hu=>k40 p1 p10 hu)
   let p12:=fun hu=>k286 p11 hu
   let p13:=fun hu=>k530 hu
   let p14:=fun hu=>k142 a0 hu
   let p15:=nn (fun hu=>k70 p13 hu p14)
   let p16:=fun hu=>k139 a0 hu
   let p17:=fun hu=>k612 p0 p12 p15 p16 hu
   let p18:=fun hu=>k99 a1 hu
   let p19:=fun hu=>k369 p9 hu
   let p20:=nn (fun hu=>k86 p18 p19 hu)
   let p21:=fun hu=>k280 hu p20
   k37 p17 p4 p21
  have k669:c 47 ≠ 0 → c 0 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k102 a1 hu
   let p1:=fun hu=>k517 hu
   let p2:=nn (fun hu=>k87 p0 p1 hu)
   let p3:=fun hu=>k373 hu p2
   let p4:=nn (fun hu=>k77 a0 hu p3)
   let p5:=fun hu=>k99 a1 hu
   let p6:=fun hu=>k668 hu a1
   let p7:=fun hu=>k618 hu p6 a0
   let p8:=nn (fun hu=>k86 p5 hu p7)
   k369 p4 p8
  have k670:c 0 = 0 → False :=fun a0=>
   let p0:=fun hu=>k93 a0 hu
   let p1:=fun hu=>k90 a0 hu
   let p2:=fun hu=>k3 a0 hu
   let p3:=fun hu=>k606 p2 hu
   let p4:=nn (fun hu=>k669 hu a0)
   let p5:=fun hu=>k143 hu p4
   let p6:=fun hu=>k362 hu p4
   let p7:=fun hu=>k96 a0 hu
   k434 p0 p1 p3 p5 p6 p7
  have k671:c 55 ≠ 2 → c 5 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k8 a1 hu a2)
   let p1:=fun hu=>k608 p0 hu
   let p2:=fun hu=>k530 hu
   let p3:=fun hu=>k141 p0 hu
   let p4:=nn (fun hu=>k70 p2 p3 hu)
   let p5:=fun hu=>k138 p0 hu
   let p6:=fun hu=>k670 hu
   let p7:=nn (fun hu=>k640 p0 p4 p5 a0 hu p6)
   let p8:=fun hu=>k362 hu p7
   let p9:=fun hu=>k287 hu p7
   let p10:=nn (fun hu=>k439 p1 a1 hu p8 p9)
   let p11:=fun hu=>k368 p7 hu
   let p12:=nn (fun hu=>k86 p11 hu a0)
   k100 p10 p12
  have k672:c 55 = 2 → False :=fun a0=>
   let p0:=fun hu=>k670 hu
   let p1:=fun hu=>k101 hu a0
   let p2:=nn (fun hu=>k2 p0 hu p1)
   let p3:=fun hu=>k617 hu
   let p4:=fun hu=>k381 hu a0
   let p5:=nn (fun hu=>k84 hu p3 p4)
   k659 p2 p5
  have k673:c 33 = 0 → c 50 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k247 hu a0
   let p1:=nn (fun hu=>k30 p0 hu a2)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k327 a0 hu
   let p4:=fun hu=>k666 hu
   let p5:=nn (fun hu=>k61 p3 p4 hu)
   let p6:=fun hu=>k348 p5 hu
   k81 a1 p2 p6
  have k674:c 12 = 1 → c 56 = 0 → c 42 ≠ 1 → c 51 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k209 a0 hu
   let p1:=nn (fun hu=>k83 a3 p0 hu)
   let p2:=fun hu=>k255 hu p1
   let p3:=fun hu=>k551 hu a2 p2 a3
   let p4:=fun hu=>k673 hu p3 p2
   let p5:=fun hu=>k223 hu a1
   let p6:=fun hu=>k664 hu
   let p7:=nn (fun hu=>k23 p5 p6 hu)
   let p8:=fun hu=>k222 p7 hu
   let p9:=nn (fun hu=>k53 p4 hu p8)
   let p10:=fun hu=>k248 hu p9
   let p11:=fun hu=>k455 hu p10 a3 a4
   let p12:=fun hu=>k164 hu a0
   let p13:=nn (fun hu=>k13 p11 p12 hu)
   let p14:=fun hu=>k385 a1 hu
   let p15:=fun hu=>k331 p9 hu
   let p16:=nn (fun hu=>k88 p14 p15 hu)
   k174 p13 p16
  have k675:c 57 = 2 → c 53 ≠ 1 → c 12 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k384 hu a0
   let p1:=nn (fun hu=>k85 hu a1 p0)
   let p2:=fun hu=>k376 hu p1
   let p3:=fun hu=>k163 hu a2
   let p4:=fun hu=>k174 hu a0
   let p5:=nn (fun hu=>k13 p3 hu p4)
   let p6:=fun hu=>k170 p5 hu
   let p7:=fun hu=>k205 a2 hu
   let p8:=fun hu=>k667 hu
   let p9:=nn (fun hu=>k76 p7 p8 hu)
   let p10:=fun hu=>k367 p9 hu
   k79 p2 p6 p10
  have k676:c 57 = 1 → c 8 ≠ 0 → c 33 ≠ 2 → c 42 ≠ 1 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k331 hu a0
   let p1:=nn (fun hu=>k53 hu p0 a2)
   let p2:=fun hu=>k173 hu a0
   let p3:=nn (fun hu=>k13 a1 p2 hu)
   let p4:=fun hu=>k168 p3 hu
   let p5:=fun hu=>k551 hu a3 p4 a4
   k673 p1 p5 p4
  have k677:c 56 = 0 → c 42 ≠ 1 → c 51 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k629 a2 a0 hu)
   let p1:=fun hu=>k385 a0 hu
   let p2:=fun hu=>k388 hu
   let p3:=fun hu=>k102 hu a0
   let p4:=fun hu=>k371 hu a0
   let p5:=fun hu=>k618 hu a3 p4
   let p6:=nn (fun hu=>k655 hu p3 p5 a3 p4)
   let p7:=fun hu=>k180 p6 hu
   let p8:=nn (fun hu=>k33 p2 p7 hu)
   let p9:=fun hu=>k204 hu p8
   let p10:=fun hu=>k674 hu a0 a1 a2 p9
   let p11:=nn (fun hu=>k21 hu p10 p9)
   let p12:=fun hu=>k163 hu p11
   let p13:=fun hu=>k223 hu a0
   let p14:=fun hu=>k664 hu
   let p15:=nn (fun hu=>k23 p13 p14 hu)
   let p16:=fun hu=>k222 p15 hu
   let p17:=fun hu=>k676 hu p12 p16 a1 a2
   let p18:=nn (fun hu=>k88 p1 p17 hu)
   let p19:=nn (fun hu=>k675 p18 hu p11)
   let p20:=fun hu=>k134 hu a0
   let p21:=fun hu=>k662 hu
   let p22:=nn (fun hu=>k7 p20 p21 hu)
   let p23:=fun hu=>k133 p22 hu
   let p24:=fun hu=>k310 hu p19
   k441 p0 a1 p19 p9 p23 p24 p18
  have k678:c 42 ≠ 1 → c 51 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k662 hu
   let p1:=fun hu=>k677 hu a0 a1 a2
   let p2:=fun hu=>k517 hu
   let p3:=nn (fun hu=>k87 p1 p2 hu)
   let p4:=fun hu=>k136 hu p3
   let p5:=nn (fun hu=>k7 hu p0 p4)
   let p6:=fun hu=>k131 p5 hu
   let p7:=fun hu=>k672 hu
   let p8:=nn (fun hu=>k671 p7 hu a2)
   let p9:=fun hu=>k146 p8 hu
   let p10:=fun hu=>k617 hu
   let p11:=nn (fun hu=>k84 p9 p10 hu)
   let p12:=fun hu=>k300 hu p11
   let p13:=nn (fun hu=>k44 p6 hu p12)
   let p14:=fun hu=>k293 p13 hu
   let p15:=fun hu=>k314 hu p3
   let p16:=nn (fun hu=>k48 hu p14 p15)
   let p17:=fun hu=>k489 hu a1 p12 p14
   let p18:=nn (fun hu=>k67 hu a0 p17)
   k306 p16 p18
  have k679:c 56 = 2 → c 17 ≠ 2 → c 36 ≠ 1 → c 28 ≠ 1 → c 42 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k667 hu
   let p1:=fun hu=>k665 hu
   let p2:=fun hu=>k663 hu
   let p3:=fun hu=>k314 hu a0
   let p4:=nn (fun hu=>k48 hu a3 p3)
   let p5:=fun hu=>k306 p4 hu
   let p6:=nn (fun hu=>k67 p5 hu a4)
   let p7:=fun hu=>k354 p6 hu
   let p8:=fun hu=>k309 p4 hu
   let p9:=nn (fun hu=>k660 hu)
   let p10:=fun hu=>k664 hu
   let p11:=fun hu=>k225 hu a0
   let p12:=nn (fun hu=>k23 hu p10 p11)
   let p13:=fun hu=>k220 p12 hu
   let p14:=fun hu=>k661 hu
   let p15:=fun hu=>k490 hu a1 p13 p14 p10
   let p16:=nn (fun hu=>k483 p9 hu a2 a4 p15)
   let p17:=fun hu=>k152 p16 hu
   let p18:=nn (fun hu=>k58 p17 a2 hu)
   let p19:=fun hu=>k345 p18 hu
   let p20:=nn (fun hu=>k85 p8 hu p19)
   let p21:=fun hu=>k377 hu p20
   let p22:=fun hu=>k155 p16 hu
   let p23:=nn (fun hu=>k79 p22 p21 hu)
   let p24:=fun hu=>k171 hu p23
   let p25:=nn (fun hu=>k444 hu a1 p0 p1 p2 p7 p21 a2 a5 p24)
   let p26:=fun hu=>k205 hu p25
   let p27:=fun hu=>k383 p20 hu
   let p28:=fun hu=>k387 a0 hu
   let p29:=nn (fun hu=>k88 hu p27 p28)
   let p30:=fun hu=>k172 hu p29
   let p31:=nn (fun hu=>k13 p30 hu p24)
   let p32:=fun hu=>k164 p31 hu
   k21 p26 p32 a5
  have k680:c 57 = 1 → c 53 ≠ 2 → c 33 ≠ 2 → c 17 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k331 hu a0
   let p1:=nn (fun hu=>k53 hu p0 a2)
   let p2:=nn (fun hu=>k673 p1 hu a3)
   let p3:=fun hu=>k265 hu p2
   let p4:=fun hu=>k665 hu
   let p5:=fun hu=>k383 hu a0
   let p6:=nn (fun hu=>k85 hu p5 a1)
   let p7:=fun hu=>k343 hu p6
   let p8:=nn (fun hu=>k58 p7 a4 hu)
   let p9:=fun hu=>k264 hu p8
   k35 p3 p4 p9
  have k681:c 51 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k678 hu a0 a1)
   let p1:=fun hu=>k357 p0 hu
   let p2:=nn (fun hu=>k83 a0 p1 hu)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k661 hu
   let p5:=fun hu=>k517 hu
   let p6:=fun hu=>k255 hu p2
   let p7:=fun hu=>k341 hu p0
   let p8:=fun hu=>k307 hu p0
   let p9:=fun hu=>k69 p0 hu
   let p10:=fun hu=>k679 hu p6 p7 p8 p9 p3
   let p11:=nn (fun hu=>k87 hu p5 p10)
   let p12:=fun hu=>k385 p11 hu
   let p13:=fun hu=>k312 hu p11
   let p14:=nn (fun hu=>k48 p13 p8 hu)
   let p15:=fun hu=>k311 p14 hu
   let p16:=fun hu=>k223 hu p11
   let p17:=fun hu=>k664 hu
   let p18:=nn (fun hu=>k23 p16 p17 hu)
   let p19:=fun hu=>k222 p18 hu
   let p20:=fun hu=>k680 hu p15 p19 p6 p7
   let p21:=nn (fun hu=>k88 p12 p20 hu)
   let p22:=nn (fun hu=>k451 p0 hu p3 p4 p21)
   let p23:=fun hu=>k343 p22 hu
   let p24:=fun hu=>k667 hu
   let p25:=fun hu=>k666 hu
   let p26:=fun hu=>k665 hu
   let p27:=fun hu=>k663 hu
   let p28:=fun hu=>k354 p0 hu
   let p29:=nn (fun hu=>k445 p6 p24 p25 p26 p27 p28 hu p7 p3 p21)
   let p30:=fun hu=>k377 p29 hu
   k85 p23 p30 p15
  have k682:c 57 = 2 → c 53 ≠ 2 → c 42 = 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k681 hu a3)
   let p1:=fun hu=>k208 hu p0
   let p2:=fun hu=>k388 hu
   let p3:=fun hu=>k670 hu
   let p4:=fun hu=>k672 hu
   let p5:=fun hu=>k517 hu
   let p6:=fun hu=>k387 hu a0
   let p7:=nn (fun hu=>k87 hu p5 p6)
   let p8:=fun hu=>k371 hu p7
   let p9:=nn (fun hu=>k655 hu p3 p4 a3 p8)
   let p10:=fun hu=>k180 p9 hu
   let p11:=nn (fun hu=>k33 p2 p10 hu)
   let p12:=fun hu=>k204 hu p11
   let p13:=nn (fun hu=>k21 p1 hu p12)
   let p14:=fun hu=>k164 hu p13
   let p15:=fun hu=>k174 hu a0
   let p16:=nn (fun hu=>k13 hu p14 p15)
   let p17:=fun hu=>k169 p16 hu
   let p18:=fun hu=>k661 hu
   let p19:=nn (fun hu=>k451 a2 hu p12 p18 a0)
   let p20:=fun hu=>k343 p19 hu
   let p21:=nn (fun hu=>k85 p20 hu a1)
   let p22:=fun hu=>k377 hu p21
   let p23:=fun hu=>k152 hu p19
   let p24:=fun hu=>k663 hu
   let p25:=nn (fun hu=>k11 p23 p24 hu)
   let p26:=fun hu=>k157 p25 hu
   k79 p17 p22 p26
  have k683:c 28 = 2 → c 42 = 1 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k354 a1 hu
   let p1:=fun hu=>k517 hu
   let p2:=fun hu=>k314 a0 hu
   let p3:=nn (fun hu=>k87 hu p1 p2)
   let p4:=fun hu=>k385 p3 hu
   let p5:=fun hu=>k311 a0 hu
   let p6:=fun hu=>k682 hu p5 a1 a2
   let p7:=nn (fun hu=>k88 p4 hu p6)
   let p8:=fun hu=>k223 hu p3
   let p9:=fun hu=>k664 hu
   let p10:=nn (fun hu=>k23 p8 p9 hu)
   let p11:=fun hu=>k222 p10 hu
   let p12:=fun hu=>k341 hu a1
   let p13:=nn (fun hu=>k680 p7 p5 p11 hu p12)
   let p14:=fun hu=>k252 p13 hu
   let p15:=nn (fun hu=>k81 hu p0 p14)
   let p16:=fun hu=>k265 hu p15
   let p17:=fun hu=>k665 hu
   let p18:=fun hu=>k383 hu p7
   let p19:=nn (fun hu=>k85 hu p18 p5)
   let p20:=fun hu=>k343 hu p19
   let p21:=nn (fun hu=>k58 p20 p12 hu)
   let p22:=fun hu=>k264 hu p21
   k35 p16 p17 p22
  have k684:c 42 = 1 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k681 hu a1)
   let p1:=fun hu=>k208 hu p0
   let p2:=fun hu=>k388 hu
   let p3:=fun hu=>k670 hu
   let p4:=fun hu=>k672 hu
   let p5:=nn (fun hu=>k671 p4 hu a1)
   let p6:=fun hu=>k143 p5 hu
   let p7:=nn (fun hu=>k655 hu p3 p4 a1 p6)
   let p8:=fun hu=>k180 p7 hu
   let p9:=nn (fun hu=>k33 p2 p8 hu)
   let p10:=fun hu=>k204 hu p9
   let p11:=nn (fun hu=>k21 p1 hu p10)
   let p12:=fun hu=>k164 hu p11
   let p13:=fun hu=>k307 hu a0
   let p14:=fun hu=>k683 hu a0 a1
   let p15:=nn (fun hu=>k48 hu p13 p14)
   let p16:=fun hu=>k312 p15 hu
   let p17:=fun hu=>k517 hu
   let p18:=nn (fun hu=>k87 p16 p17 hu)
   let p19:=fun hu=>k341 hu a0
   let p20:=fun hu=>k69 a0 hu
   let p21:=nn (fun hu=>k679 p18 hu p19 p13 p20 p10)
   let p22:=fun hu=>k168 hu p21
   let p23:=nn (fun hu=>k13 hu p12 p22)
   let p24:=fun hu=>k172 p23 hu
   let p25:=fun hu=>k664 hu
   let p26:=fun hu=>k225 hu p18
   let p27:=nn (fun hu=>k23 hu p25 p26)
   let p28:=fun hu=>k220 p27 hu
   let p29:=fun hu=>k249 p21 hu
   let p30:=nn (fun hu=>k53 p28 hu p29)
   let p31:=fun hu=>k331 p30 hu
   let p32:=fun hu=>k387 p18 hu
   k88 p24 p31 p32
  have k685:c 17 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k681 hu a1)
   let p1:=fun hu=>k295 hu p0
   let p2:=fun hu=>k672 hu
   let p3:=nn (fun hu=>k671 p2 hu a1)
   let p4:=fun hu=>k146 p3 hu
   let p5:=fun hu=>k617 hu
   let p6:=nn (fun hu=>k84 p4 p5 hu)
   let p7:=fun hu=>k300 hu p6
   let p8:=nn (fun hu=>k44 p1 hu p7)
   let p9:=fun hu=>k293 p8 hu
   let p10:=fun hu=>k356 hu p0
   let p11:=fun hu=>k684 hu a1
   let p12:=nn (fun hu=>k67 p10 p11 hu)
   let p13:=fun hu=>k308 hu p12
   let p14:=nn (fun hu=>k48 hu p9 p13)
   let p15:=fun hu=>k312 p14 hu
   let p16:=fun hu=>k517 hu
   let p17:=fun hu=>k253 hu p0
   let p18:=nn (fun hu=>k30 p17 hu a0)
   let p19:=fun hu=>k251 p18 hu
   let p20:=fun hu=>k355 p12 hu
   let p21:=nn (fun hu=>k81 hu p19 p20)
   let p22:=fun hu=>k661 hu
   let p23:=fun hu=>k664 hu
   let p24:=nn (fun hu=>k490 p21 a0 hu p22 p23)
   let p25:=fun hu=>k220 hu p24
   let p26:=nn (fun hu=>k23 p25 p23 hu)
   let p27:=fun hu=>k225 p26 hu
   k87 p15 p16 p27
  have k686:c 5 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k664 hu
   let p1:=nn (fun hu=>k681 hu a0)
   let p2:=fun hu=>k295 hu p1
   let p3:=fun hu=>k672 hu
   let p4:=nn (fun hu=>k671 p3 hu a0)
   let p5:=fun hu=>k146 p4 hu
   let p6:=fun hu=>k617 hu
   let p7:=nn (fun hu=>k84 p5 p6 hu)
   let p8:=fun hu=>k300 hu p7
   let p9:=nn (fun hu=>k44 p2 hu p8)
   let p10:=fun hu=>k293 p9 hu
   let p11:=fun hu=>k356 hu p1
   let p12:=fun hu=>k684 hu a0
   let p13:=nn (fun hu=>k67 p11 p12 hu)
   let p14:=fun hu=>k308 hu p13
   let p15:=nn (fun hu=>k48 hu p10 p14)
   let p16:=fun hu=>k312 p15 hu
   let p17:=fun hu=>k517 hu
   let p18:=nn (fun hu=>k87 p16 p17 hu)
   let p19:=fun hu=>k225 hu p18
   let p20:=nn (fun hu=>k23 hu p0 p19)
   let p21:=fun hu=>k220 p20 hu
   let p22:=fun hu=>k208 hu p1
   let p23:=fun hu=>k388 hu
   let p24:=fun hu=>k670 hu
   let p25:=fun hu=>k143 p4 hu
   let p26:=nn (fun hu=>k655 hu p24 p3 a0 p25)
   let p27:=fun hu=>k180 p26 hu
   let p28:=nn (fun hu=>k33 p23 p27 hu)
   let p29:=fun hu=>k204 hu p28
   let p30:=nn (fun hu=>k21 p22 hu p29)
   let p31:=fun hu=>k164 hu p30
   let p32:=nn (fun hu=>k685 hu a0)
   let p33:=fun hu=>k168 hu p32
   let p34:=nn (fun hu=>k13 hu p31 p33)
   let p35:=fun hu=>k172 p34 hu
   let p36:=fun hu=>k309 p15 hu
   let p37:=nn (fun hu=>k660 hu)
   let p38:=fun hu=>k404 p1 p37 p12 hu p33
   let p39:=nn (fun hu=>k85 p36 p38 hu)
   let p40:=fun hu=>k384 p39 hu
   let p41:=nn (fun hu=>k88 p35 hu p40)
   let p42:=fun hu=>k331 hu p41
   let p43:=fun hu=>k249 p32 hu
   k53 p21 p42 p43
  have k687:c 47 = 2 → False :=fun a0=>
   let p0:=fun hu=>k145 hu a0
   k686 p0
  have k688:c 52 = 2 → False :=fun a0=>
   let p0:=fun hu=>k148 hu a0
   k686 p0
  have k689:c 52 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k617 hu
   let p1:=fun hu=>k688 hu
   k84 a0 p0 p1
  have k690:c 55 = 0 → False :=fun a0=>
   let p0:=fun hu=>k379 hu a0
   k689 p0
  have k691:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k659 a0 hu
   k689 p0
  have k692:c 55 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k690 hu
   let p1:=fun hu=>k672 hu
   k86 p0 a0 p1
  have k693:c 0 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k670 hu
   let p1:=fun hu=>k691 hu
   k2 p0 p1 a0
  have k694:c 47 = 1 → False :=fun a0=>
   let p0:=fun hu=>k369 a0 hu
   k692 p0
  have k695:c 56 = 2 → False :=fun a0=>
   let p0:=fun hu=>k104 hu a0
   k693 p0
  have k696:c 47 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k694 hu
   let p1:=fun hu=>k687 hu
   k77 a0 p0 p1
  have k697:c 56 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k517 hu
   let p1:=fun hu=>k695 hu
   k87 a0 p0 p1
  have k698:False :=
   let p0:=nn (fun hu=>k696 hu)
   let p1:=nn (fun hu=>k697 hu)
   k371 p0 p1
  exact k698
