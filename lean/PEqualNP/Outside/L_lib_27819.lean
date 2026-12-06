import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27819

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

end PEqualNP.Outside.L_lib_27819

open PEqualNP.Outside.L_lib_27819 in
theorem PEqualNP.Outside.L_lib_27819 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 21), (0, 30), (0, 36), (0, 49), (1, 8), (1, 16), (1, 31), (1, 53), (2, 5), (2, 15), (2, 24), (2, 32), (3, 18), (3, 27), (3, 28), (3, 33), (4, 8), (4, 12), (4, 16), (4, 26), (5, 33), (5, 55), (6, 9), (6, 14), (6, 43), (7, 14), (7, 19), (7, 39), (8, 37), (8, 50), (9, 11), (9, 13), (9, 27), (9, 37), (9, 44), (9, 50), (10, 21), (10, 30), (10, 33), (11, 17), (11, 31), (11, 41), (12, 22), (12, 23), (12, 48), (13, 14), (13, 39), (14, 40), (14, 42), (15, 33), (15, 41), (16, 23), (16, 25), (16, 32), (17, 29), (17, 36), (17, 49), (18, 23), (18, 43), (18, 48), (19, 20), (19, 34), (19, 38), (19, 51), (20, 33), (20, 56), (21, 34), (21, 51), (22, 26), (22, 39), (22, 45), (23, 40), (24, 38), (24, 47), (24, 55), (25, 40), (25, 42), (25, 53), (26, 37), (26, 44), (27, 43), (28, 31), (28, 48), (28, 53), (29, 33), (29, 46), (30, 35), (30, 54), (31, 50), (32, 34), (32, 38), (32, 41), (33, 35), (33, 51), (33, 52), (34, 36), (35, 55), (36, 41), (38, 56), (39, 42), (39, 44), (40, 43), (42, 45), (45, 48), (45, 53), (46, 47), (46, 49), (46, 52), (47, 54), (47, 56), (49, 54), (52, 56), (54, 55)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 3) (col0 33) (col0 n)
  have h : ∀ e ∈ [(0, 21), (0, 30), (0, 36), (0, 49), (1, 8), (1, 16), (1, 31), (1, 53), (2, 5), (2, 15), (2, 24), (2, 32), (3, 18), (3, 27), (3, 28), (3, 33), (4, 8), (4, 12), (4, 16), (4, 26), (5, 33), (5, 55), (6, 9), (6, 14), (6, 43), (7, 14), (7, 19), (7, 39), (8, 37), (8, 50), (9, 11), (9, 13), (9, 27), (9, 37), (9, 44), (9, 50), (10, 21), (10, 30), (10, 33), (11, 17), (11, 31), (11, 41), (12, 22), (12, 23), (12, 48), (13, 14), (13, 39), (14, 40), (14, 42), (15, 33), (15, 41), (16, 23), (16, 25), (16, 32), (17, 29), (17, 36), (17, 49), (18, 23), (18, 43), (18, 48), (19, 20), (19, 34), (19, 38), (19, 51), (20, 33), (20, 56), (21, 34), (21, 51), (22, 26), (22, 39), (22, 45), (23, 40), (24, 38), (24, 47), (24, 55), (25, 40), (25, 42), (25, 53), (26, 37), (26, 44), (27, 43), (28, 31), (28, 48), (28, 53), (29, 33), (29, 46), (30, 35), (30, 54), (31, 50), (32, 34), (32, 38), (32, 41), (33, 35), (33, 51), (33, 52), (34, 36), (35, 55), (36, 41), (38, 56), (39, 42), (39, 44), (40, 43), (42, 45), (45, 48), (45, 53), (46, 47), (46, 49), (46, 52), (47, 54), (47, 56), (49, 54), (52, 56), (54, 55)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 3) (col0 33) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 3 = 0 := perm_left (col0 3) (col0 33)
  have cv0 : c 33 = 1 := perm_right (col0 3) (col0 33) h_uv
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
  have e112 := (peel h).1
  have k0 : c 3 ≠ 0 → False := fun h => h cu0
  have k1 : c 33 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 1 → c 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 4 = 0 → c 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k8 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k12 : c 7 = 1 → c 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k13 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k14 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k15 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 11 = 0 → c 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k19 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k20 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k21 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k22 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k23 : c 16 = 0 → c 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k24 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k25 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k27 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k28 : c 19 = 0 → c 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k29 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k30 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k31 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k32 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k33 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k34 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k35 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k36 : c 25 = 0 → c 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k37 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k38 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k39 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k40 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k41 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k42 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k43 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k44 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k45 : c 34 = 1 → c 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k46 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k47 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k48 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k49 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k50 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k51 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k52 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k54 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k55 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k56 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k57 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k58 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k59 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k60 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k61 : c 45 = 0 → c 45 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k62 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k63 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k64 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k65 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k66 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k67 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k68 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k69 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k70 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k71 : c 54 = 1 → c 54 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k73 : c 55 = 0 → c 55 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k74 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k75 : c 0 = 0 → c 21 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k76 : c 0 = 1 → c 21 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k77 : c 0 = 2 → c 21 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k78 : c 0 = 0 → c 30 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k79 : c 0 = 1 → c 30 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k80 : c 0 = 2 → c 30 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k81 : c 0 = 0 → c 36 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k82 : c 0 = 1 → c 36 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k83 : c 0 = 2 → c 36 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k84 : c 0 = 0 → c 49 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k85 : c 0 = 1 → c 49 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k86 : c 0 = 2 → c 49 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k87 : c 1 = 0 → c 8 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k88 : c 1 = 1 → c 8 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k89 : c 1 = 2 → c 8 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k90 : c 1 = 0 → c 16 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k91 : c 1 = 1 → c 16 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k92 : c 1 = 2 → c 16 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k93 : c 1 = 0 → c 31 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k94 : c 1 = 2 → c 31 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k95 : c 1 = 0 → c 53 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k96 : c 1 = 1 → c 53 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k97 : c 1 = 2 → c 53 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k98 : c 2 = 0 → c 5 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k99 : c 2 = 2 → c 5 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k100 : c 2 = 0 → c 15 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k101 : c 2 = 2 → c 15 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k102 : c 2 = 0 → c 24 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k103 : c 2 = 1 → c 24 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k104 : c 2 = 2 → c 24 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k105 : c 2 = 0 → c 32 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k106 : c 2 = 1 → c 32 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k107 : c 2 = 2 → c 32 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k108 : c 3 = 0 → c 18 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k109 : c 3 = 0 → c 27 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k110 : c 3 = 0 → c 28 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k111 : c 4 = 0 → c 8 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k112 : c 4 = 2 → c 8 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k113 : c 4 = 0 → c 12 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k114 : c 4 = 1 → c 12 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k115 : c 4 = 2 → c 12 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k116 : c 4 = 0 → c 16 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k117 : c 4 = 1 → c 16 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k118 : c 4 = 2 → c 16 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k119 : c 4 = 0 → c 26 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k120 : c 4 = 1 → c 26 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k121 : c 4 = 2 → c 26 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k122 : c 5 = 1 → c 33 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k123 : c 5 = 0 → c 55 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k124 : c 5 = 2 → c 55 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k125 : c 6 = 0 → c 9 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k126 : c 6 = 2 → c 9 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k127 : c 6 = 0 → c 14 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k128 : c 6 = 1 → c 14 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k129 : c 6 = 2 → c 14 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k130 : c 6 = 0 → c 43 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k131 : c 6 = 1 → c 43 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k132 : c 6 = 2 → c 43 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k133 : c 7 = 0 → c 14 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k134 : c 7 = 1 → c 14 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k135 : c 7 = 2 → c 14 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k136 : c 7 = 2 → c 19 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k137 : c 7 = 0 → c 39 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k138 : c 7 = 1 → c 39 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k139 : c 7 = 2 → c 39 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k140 : c 8 = 0 → c 37 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k141 : c 8 = 1 → c 37 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k142 : c 8 = 2 → c 37 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k143 : c 8 = 1 → c 50 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k144 : c 8 = 2 → c 50 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k145 : c 9 = 1 → c 11 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k146 : c 9 = 0 → c 13 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k147 : c 9 = 2 → c 13 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k148 : c 9 = 2 → c 27 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k149 : c 9 = 0 → c 37 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k150 : c 9 = 2 → c 37 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k151 : c 9 = 0 → c 44 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k152 : c 9 = 2 → c 44 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k153 : c 9 = 0 → c 50 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k154 : c 9 = 2 → c 50 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k155 : c 10 = 0 → c 21 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k156 : c 10 = 2 → c 21 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k157 : c 10 = 0 → c 30 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k158 : c 10 = 2 → c 30 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k159 : c 10 = 1 → c 33 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k160 : c 11 = 0 → c 17 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k161 : c 11 = 2 → c 17 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k162 : c 11 = 1 → c 31 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k163 : c 11 = 0 → c 41 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k164 : c 11 = 2 → c 41 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k165 : c 12 = 0 → c 22 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k166 : c 12 = 1 → c 22 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k167 : c 12 = 2 → c 22 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k168 : c 12 = 0 → c 23 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k169 : c 12 = 1 → c 23 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k170 : c 12 = 2 → c 23 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k171 : c 12 = 0 → c 48 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k172 : c 12 = 1 → c 48 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k173 : c 12 = 2 → c 48 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k174 : c 13 = 0 → c 14 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k175 : c 13 = 1 → c 14 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k176 : c 13 = 2 → c 14 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k177 : c 13 = 0 → c 39 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k178 : c 13 = 1 → c 39 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k179 : c 13 = 2 → c 39 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k180 : c 14 = 0 → c 40 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k181 : c 14 = 1 → c 40 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k182 : c 14 = 2 → c 40 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k183 : c 14 = 0 → c 42 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k184 : c 14 = 1 → c 42 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k185 : c 14 = 2 → c 42 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k186 : c 15 = 1 → c 33 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k187 : c 15 = 0 → c 41 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k188 : c 15 = 2 → c 41 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k189 : c 16 = 0 → c 23 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k190 : c 16 = 1 → c 23 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k191 : c 16 = 2 → c 23 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k192 : c 16 = 0 → c 25 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k193 : c 16 = 1 → c 25 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k194 : c 16 = 2 → c 25 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k195 : c 16 = 1 → c 32 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k196 : c 17 = 0 → c 29 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k197 : c 17 = 2 → c 29 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k198 : c 17 = 0 → c 36 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k199 : c 17 = 1 → c 36 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k200 : c 17 = 2 → c 36 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k201 : c 17 = 0 → c 49 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k202 : c 17 = 1 → c 49 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k203 : c 17 = 2 → c 49 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k204 : c 18 = 1 → c 23 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k205 : c 18 = 2 → c 23 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k206 : c 18 = 1 → c 43 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k207 : c 18 = 2 → c 43 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k208 : c 18 = 1 → c 48 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k209 : c 18 = 2 → c 48 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k210 : c 19 = 0 → c 20 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k211 : c 19 = 2 → c 20 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k212 : c 19 = 0 → c 34 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k213 : c 19 = 1 → c 34 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k214 : c 19 = 2 → c 34 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k215 : c 19 = 0 → c 38 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k216 : c 19 = 1 → c 38 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k217 : c 19 = 2 → c 38 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k218 : c 19 = 0 → c 51 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k219 : c 19 = 2 → c 51 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k220 : c 20 = 1 → c 33 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k221 : c 20 = 0 → c 56 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k222 : c 20 = 2 → c 56 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k223 : c 21 = 0 → c 34 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k224 : c 21 = 1 → c 34 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k225 : c 21 = 2 → c 34 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k226 : c 21 = 0 → c 51 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k227 : c 21 = 2 → c 51 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k228 : c 22 = 0 → c 26 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k229 : c 22 = 1 → c 26 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k230 : c 22 = 2 → c 26 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k231 : c 22 = 0 → c 39 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k232 : c 22 = 1 → c 39 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k233 : c 22 = 2 → c 39 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k234 : c 22 = 0 → c 45 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k235 : c 22 = 1 → c 45 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k236 : c 22 = 2 → c 45 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k237 : c 23 = 0 → c 40 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k238 : c 23 = 1 → c 40 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k239 : c 23 = 2 → c 40 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k240 : c 24 = 0 → c 38 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k241 : c 24 = 1 → c 38 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k242 : c 24 = 2 → c 38 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k243 : c 24 = 0 → c 47 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k244 : c 24 = 1 → c 47 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k245 : c 24 = 2 → c 47 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k246 : c 24 = 0 → c 55 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k247 : c 24 = 1 → c 55 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k248 : c 24 = 2 → c 55 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k249 : c 25 = 0 → c 40 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k250 : c 25 = 1 → c 40 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k251 : c 25 = 2 → c 40 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k252 : c 25 = 0 → c 42 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k253 : c 25 = 1 → c 42 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k254 : c 25 = 2 → c 42 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k255 : c 25 = 0 → c 53 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k256 : c 25 = 1 → c 53 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k257 : c 25 = 2 → c 53 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k258 : c 26 = 0 → c 37 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k259 : c 26 = 1 → c 37 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k260 : c 26 = 2 → c 37 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k261 : c 26 = 0 → c 44 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k262 : c 26 = 1 → c 44 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k263 : c 26 = 2 → c 44 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k264 : c 27 = 1 → c 43 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k265 : c 28 = 1 → c 31 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k266 : c 28 = 2 → c 31 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k267 : c 28 = 1 → c 48 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k268 : c 28 = 2 → c 48 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k269 : c 28 = 1 → c 53 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k270 : c 28 = 2 → c 53 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k271 : c 29 = 1 → c 33 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k272 : c 29 = 0 → c 46 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k273 : c 29 = 2 → c 46 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k274 : c 30 = 0 → c 35 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k275 : c 30 = 2 → c 35 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k276 : c 30 = 0 → c 54 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k277 : c 30 = 1 → c 54 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k278 : c 30 = 2 → c 54 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k279 : c 31 = 0 → c 50 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k280 : c 31 = 2 → c 50 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k281 : c 32 = 0 → c 34 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k282 : c 32 = 1 → c 34 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k283 : c 32 = 2 → c 34 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k284 : c 32 = 0 → c 38 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k285 : c 32 = 1 → c 38 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k286 : c 32 = 2 → c 38 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k287 : c 32 = 0 → c 41 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k288 : c 32 = 1 → c 41 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k289 : c 32 = 2 → c 41 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k290 : c 33 = 1 → c 35 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k291 : c 33 = 1 → c 51 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k292 : c 33 = 1 → c 52 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k293 : c 34 = 0 → c 36 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k294 : c 34 = 1 → c 36 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k295 : c 34 = 2 → c 36 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k296 : c 35 = 0 → c 55 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k297 : c 35 = 2 → c 55 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k298 : c 36 = 0 → c 41 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k299 : c 36 = 1 → c 41 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k300 : c 36 = 2 → c 41 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k301 : c 38 = 0 → c 56 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k302 : c 38 = 1 → c 56 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k303 : c 38 = 2 → c 56 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k304 : c 39 = 0 → c 42 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k305 : c 39 = 1 → c 42 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k306 : c 39 = 2 → c 42 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k307 : c 39 = 0 → c 44 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k308 : c 39 = 1 → c 44 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k309 : c 39 = 2 → c 44 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k310 : c 40 = 0 → c 43 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k311 : c 40 = 2 → c 43 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k312 : c 42 = 0 → c 45 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k313 : c 42 = 1 → c 45 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k314 : c 42 = 2 → c 45 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k315 : c 45 = 0 → c 48 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k316 : c 45 = 1 → c 48 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k317 : c 45 = 2 → c 48 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k318 : c 45 = 0 → c 53 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k319 : c 45 = 1 → c 53 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k320 : c 45 = 2 → c 53 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k321 : c 46 = 0 → c 47 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k322 : c 46 = 1 → c 47 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k323 : c 46 = 2 → c 47 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k324 : c 46 = 0 → c 49 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k325 : c 46 = 1 → c 49 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k326 : c 46 = 2 → c 49 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k327 : c 46 = 0 → c 52 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k328 : c 46 = 2 → c 52 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k329 : c 47 = 0 → c 54 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k330 : c 47 = 1 → c 54 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k331 : c 47 = 2 → c 54 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k332 : c 47 = 0 → c 56 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k333 : c 47 = 1 → c 56 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k334 : c 47 = 2 → c 56 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k335 : c 49 = 0 → c 54 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k336 : c 49 = 1 → c 54 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k337 : c 49 = 2 → c 54 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k338 : c 52 = 0 → c 56 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k339 : c 52 = 2 → c 56 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k340 : c 54 = 0 → c 55 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k341 : c 54 = 1 → c 55 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k342 : c 54 = 2 → c 55 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k343:c 18 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k108 p0 a0
  have k344:c 27 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k109 p0 a0
  have k345:c 28 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k110 p0 a0
  have k346:c 5 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k122 a0 p0
  have k347:c 10 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k159 a0 p0
  have k348:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k186 a0 p0
  have k349:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k220 a0 p0
  have k350:c 29 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k271 a0 p0
  have k351:c 35 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k290 p0 a0
  have k352:c 51 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k291 p0 a0
  have k353:c 52 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k292 p0 a0
  have k354:c 16 = 2 → c 48 = 2 → c 4 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k118 hu a0
   let p1:=nn (fun hu=>k6 a2 hu p0)
   let p2:=fun hu=>k114 p1 hu
   let p3:=fun hu=>k173 hu a1
   let p4:=nn (fun hu=>k18 hu p2 p3)
   let p5:=fun hu=>k343 hu
   let p6:=fun hu=>k209 hu a1
   let p7:=nn (fun hu=>k26 p5 hu p6)
   let p8:=fun hu=>k204 p7 hu
   let p9:=fun hu=>k191 a0 hu
   let p10:=nn (fun hu=>k33 hu p8 p9)
   k168 p4 p10
  have k355:c 14 = 2 → c 39 ≠ 2 → c 13 ≠ 0 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k135 hu a0
   let p1:=nn (fun hu=>k11 hu a3 p0)
   let p2:=fun hu=>k137 p1 hu
   let p3:=fun hu=>k176 hu a0
   let p4:=nn (fun hu=>k19 a2 hu p3)
   let p5:=fun hu=>k178 p4 hu
   k50 p2 p5 a1
  have k356:c 22 = 0 → c 26 ≠ 1 → c 12 ≠ 2 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k165 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a2)
   let p2:=fun hu=>k114 hu p1
   let p3:=fun hu=>k228 a0 hu
   let p4:=nn (fun hu=>k37 p3 a1 hu)
   let p5:=fun hu=>k121 hu p4
   k6 a3 p2 p5
  have k357:c 48 = 2 → c 4 ≠ 0 → c 44 ≠ 0 → c 13 ≠ 0 → c 6 ≠ 0 → c 7 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k354 hu a0 a1
   let p1:=nn (fun hu=>k22 hu a7 p0)
   let p2:=fun hu=>k192 p1 hu
   let p3:=fun hu=>k257 hu a6
   let p4:=nn (fun hu=>k35 p2 hu p3)
   let p5:=fun hu=>k250 p4 hu
   let p6:=fun hu=>k189 p1 hu
   let p7:=fun hu=>k343 hu
   let p8:=fun hu=>k209 hu a0
   let p9:=nn (fun hu=>k26 p7 hu p8)
   let p10:=fun hu=>k204 p9 hu
   let p11:=nn (fun hu=>k33 p6 p10 hu)
   let p12:=fun hu=>k239 p11 hu
   let p13:=nn (fun hu=>k53 hu p5 p12)
   let p14:=fun hu=>k180 hu p13
   let p15:=fun hu=>k310 p13 hu
   let p16:=fun hu=>k206 p9 hu
   let p17:=nn (fun hu=>k57 p15 p16 hu)
   let p18:=fun hu=>k132 hu p17
   let p19:=nn (fun hu=>k10 a4 hu p18)
   let p20:=fun hu=>k128 p19 hu
   let p21:=nn (fun hu=>k20 p14 p20 hu)
   let p22:=nn (fun hu=>k355 p21 hu a3 a5)
   let p23:=fun hu=>k309 p22 hu
   let p24:=nn (fun hu=>k58 a2 hu p23)
   let p25:=fun hu=>k262 hu p24
   let p26:=fun hu=>k173 hu a0
   let p27:=fun hu=>k356 hu p25 p26 a1
   let p28:=fun hu=>k253 p4 hu
   let p29:=fun hu=>k185 p21 hu
   let p30:=nn (fun hu=>k55 hu p28 p29)
   let p31:=fun hu=>k312 p30 hu
   let p32:=fun hu=>k317 hu a0
   let p33:=nn (fun hu=>k60 p31 hu p32)
   let p34:=fun hu=>k235 hu p33
   let p35:=fun hu=>k233 hu p22
   k31 p27 p34 p35
  have k358:c 12 ≠ 2 → c 22 ≠ 1 → c 12 ≠ 0 → c 4 ≠ 0 → c 44 ≠ 0 → c 13 ≠ 0 → c 6 ≠ 0 → c 7 ≠ 1 → c 25 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k18 a2 hu a0)
   let p1:=fun hu=>k114 hu p0
   let p2:=nn (fun hu=>k6 a3 p1 hu)
   let p3:=fun hu=>k118 p2 hu
   let p4:=nn (fun hu=>k22 hu a9 p3)
   let p5:=fun hu=>k192 p4 hu
   let p6:=nn (fun hu=>k35 p5 hu a8)
   let p7:=fun hu=>k250 p6 hu
   let p8:=fun hu=>k189 p4 hu
   let p9:=fun hu=>k169 p0 hu
   let p10:=nn (fun hu=>k33 p8 p9 hu)
   let p11:=fun hu=>k239 p10 hu
   let p12:=nn (fun hu=>k53 hu p7 p11)
   let p13:=fun hu=>k180 hu p12
   let p14:=fun hu=>k310 p12 hu
   let p15:=fun hu=>k343 hu
   let p16:=fun hu=>k205 hu p10
   let p17:=nn (fun hu=>k26 p15 hu p16)
   let p18:=fun hu=>k206 p17 hu
   let p19:=nn (fun hu=>k57 p14 p18 hu)
   let p20:=fun hu=>k132 hu p19
   let p21:=nn (fun hu=>k10 a6 hu p20)
   let p22:=fun hu=>k128 p21 hu
   let p23:=nn (fun hu=>k20 p13 p22 hu)
   let p24:=nn (fun hu=>k355 p23 hu a5 a7)
   let p25:=fun hu=>k233 hu p24
   let p26:=nn (fun hu=>k31 hu a1 p25)
   let p27:=fun hu=>k309 p24 hu
   let p28:=nn (fun hu=>k58 a4 hu p27)
   let p29:=fun hu=>k262 hu p28
   k356 p26 p29 a0 a3
  have k359:c 50 = 2 → c 9 ≠ 1 → c 7 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k343 hu
   let p1:=fun hu=>k345 hu
   let p2:=fun hu=>k270 hu a3
   let p3:=nn (fun hu=>k39 p1 hu p2)
   let p4:=fun hu=>k267 p3 hu
   let p5:=fun hu=>k265 p3 hu
   let p6:=fun hu=>k280 hu a0
   let p7:=nn (fun hu=>k42 hu p5 p6)
   let p8:=fun hu=>k93 hu p7
   let p9:=fun hu=>k97 hu a3
   let p10:=nn (fun hu=>k4 p8 hu p9)
   let p11:=fun hu=>k88 p10 hu
   let p12:=fun hu=>k144 hu a0
   let p13:=nn (fun hu=>k13 hu p11 p12)
   let p14:=fun hu=>k111 hu p13
   let p15:=fun hu=>k154 hu a0
   let p16:=nn (fun hu=>k14 hu a1 p15)
   let p17:=fun hu=>k151 p16 hu
   let p18:=fun hu=>k146 p16 hu
   let p19:=fun hu=>k125 hu p16
   let p20:=fun hu=>k357 hu p14 p17 p18 p19 a2 a3 a4
   let p21:=nn (fun hu=>k64 hu p4 p20)
   let p22:=fun hu=>k315 hu p21
   let p23:=fun hu=>k320 hu a3
   let p24:=nn (fun hu=>k60 p22 hu p23)
   let p25:=fun hu=>k313 hu p24
   let p26:=fun hu=>k235 hu p24
   let p27:=fun hu=>k171 hu p21
   let p28:=fun hu=>k257 hu a3
   let p29:=nn (fun hu=>k358 hu p26 p27 p14 p17 p18 p19 a2 p28 a4)
   let p30:=fun hu=>k167 p29 hu
   let p31:=nn (fun hu=>k31 hu p26 p30)
   let p32:=fun hu=>k231 p31 hu
   let p33:=fun hu=>k228 p31 hu
   let p34:=fun hu=>k115 hu p29
   let p35:=nn (fun hu=>k6 p14 hu p34)
   let p36:=fun hu=>k120 p35 hu
   let p37:=nn (fun hu=>k37 p33 p36 hu)
   let p38:=fun hu=>k263 p37 hu
   let p39:=nn (fun hu=>k58 p17 hu p38)
   let p40:=fun hu=>k308 hu p39
   let p41:=nn (fun hu=>k50 p32 p40 hu)
   let p42:=fun hu=>k306 p41 hu
   let p43:=nn (fun hu=>k55 hu p25 p42)
   let p44:=fun hu=>k252 hu p43
   let p45:=nn (fun hu=>k35 p44 hu p28)
   let p46:=fun hu=>k250 p45 hu
   let p47:=fun hu=>k139 hu p41
   let p48:=nn (fun hu=>k11 hu a2 p47)
   let p49:=fun hu=>k133 p48 hu
   let p50:=fun hu=>k179 hu p41
   let p51:=nn (fun hu=>k19 p18 hu p50)
   let p52:=fun hu=>k175 p51 hu
   let p53:=nn (fun hu=>k20 p49 p52 hu)
   let p54:=fun hu=>k182 p53 hu
   let p55:=nn (fun hu=>k53 hu p46 p54)
   let p56:=fun hu=>k237 hu p55
   let p57:=fun hu=>k170 p29 hu
   let p58:=nn (fun hu=>k33 p56 hu p57)
   let p59:=fun hu=>k204 hu p58
   let p60:=fun hu=>k310 p55 hu
   let p61:=fun hu=>k129 hu p53
   let p62:=nn (fun hu=>k10 p19 hu p61)
   let p63:=fun hu=>k131 p62 hu
   let p64:=nn (fun hu=>k57 p60 p63 hu)
   let p65:=fun hu=>k207 hu p64
   k26 p0 p59 p65
  have k360:c 14 = 2 → c 40 ≠ 1 → c 23 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=nn (fun hu=>k53 hu a1 p0)
   let p2:=fun hu=>k310 p1 hu
   let p3:=fun hu=>k343 hu
   let p4:=fun hu=>k237 hu p1
   let p5:=nn (fun hu=>k33 p4 hu a2)
   let p6:=fun hu=>k204 hu p5
   let p7:=nn (fun hu=>k26 p3 p6 hu)
   let p8:=fun hu=>k207 p7 hu
   let p9:=nn (fun hu=>k57 p2 hu p8)
   let p10:=fun hu=>k131 hu p9
   let p11:=fun hu=>k129 hu a0
   let p12:=nn (fun hu=>k10 hu p10 p11)
   let p13:=fun hu=>k125 p12 hu
   let p14:=fun hu=>k344 hu
   let p15:=fun hu=>k264 hu p9
   let p16:=nn (fun hu=>k38 p14 p15 hu)
   let p17:=fun hu=>k148 hu p16
   k14 p13 a3 p17
  have k361:c 39 = 2 → c 42 ≠ 1 → c 23 ≠ 2 → c 9 ≠ 1 → c 7 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k306 a0 hu
   let p1:=nn (fun hu=>k55 hu a1 p0)
   let p2:=fun hu=>k252 hu p1
   let p3:=nn (fun hu=>k35 p2 hu a5)
   let p4:=fun hu=>k250 p3 hu
   let p5:=fun hu=>k139 hu a0
   let p6:=nn (fun hu=>k11 hu a4 p5)
   let p7:=fun hu=>k133 p6 hu
   let p8:=fun hu=>k360 hu p4 a2 a3
   let p9:=nn (fun hu=>k20 p7 hu p8)
   let p10:=fun hu=>k128 hu p9
   let p11:=fun hu=>k175 hu p9
   let p12:=fun hu=>k179 hu a0
   let p13:=nn (fun hu=>k19 hu p11 p12)
   let p14:=fun hu=>k146 hu p13
   let p15:=nn (fun hu=>k14 p14 a3 hu)
   let p16:=fun hu=>k126 hu p15
   let p17:=nn (fun hu=>k10 hu p10 p16)
   let p18:=fun hu=>k130 p17 hu
   let p19:=fun hu=>k344 hu
   let p20:=fun hu=>k148 p15 hu
   let p21:=nn (fun hu=>k38 p19 hu p20)
   let p22:=fun hu=>k264 p21 hu
   let p23:=nn (fun hu=>k57 p18 p22 hu)
   let p24:=fun hu=>k311 hu p23
   let p25:=nn (fun hu=>k53 hu p4 p24)
   let p26:=fun hu=>k237 hu p25
   let p27:=fun hu=>k343 hu
   let p28:=fun hu=>k207 hu p23
   let p29:=nn (fun hu=>k26 p27 hu p28)
   let p30:=fun hu=>k204 p29 hu
   k33 p26 p30 a2
  have k362:c 14 = 1 → c 9 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k181 a0 hu
   let p1:=fun hu=>k128 hu a0
   let p2:=fun hu=>k126 hu a1
   let p3:=nn (fun hu=>k10 hu p1 p2)
   let p4:=fun hu=>k130 p3 hu
   let p5:=fun hu=>k344 hu
   let p6:=fun hu=>k148 a1 hu
   let p7:=nn (fun hu=>k38 p5 hu p6)
   let p8:=fun hu=>k264 p7 hu
   let p9:=nn (fun hu=>k57 p4 p8 hu)
   let p10:=fun hu=>k311 hu p9
   let p11:=nn (fun hu=>k53 hu p0 p10)
   let p12:=fun hu=>k237 hu p11
   let p13:=fun hu=>k343 hu
   let p14:=fun hu=>k207 hu p9
   let p15:=nn (fun hu=>k26 p13 hu p14)
   let p16:=fun hu=>k204 p15 hu
   k33 p12 p16 a2
  have k363:c 14 = 2 → c 42 ≠ 1 → c 23 ≠ 2 → c 9 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=nn (fun hu=>k55 hu a1 p0)
   let p2:=fun hu=>k252 hu p1
   let p3:=nn (fun hu=>k360 a0 hu a2 a3)
   let p4:=fun hu=>k250 hu p3
   k35 p2 p4 a4
  have k364:c 9 = 0 → c 44 ≠ 1 → c 26 ≠ 0 → c 4 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=nn (fun hu=>k58 p0 a1 hu)
   let p2:=fun hu=>k263 hu p1
   let p3:=nn (fun hu=>k37 a2 hu p2)
   let p4:=fun hu=>k120 hu p3
   let p5:=nn (fun hu=>k6 hu p4 a3)
   let p6:=fun hu=>k111 p5 hu
   let p7:=fun hu=>k153 a0 hu
   let p8:=nn (fun hu=>k66 p7 hu a4)
   let p9:=fun hu=>k143 hu p8
   let p10:=fun hu=>k149 a0 hu
   let p11:=fun hu=>k259 p3 hu
   let p12:=nn (fun hu=>k48 p10 p11 hu)
   let p13:=fun hu=>k142 hu p12
   k13 p6 p9 p13
  have k365:c 12 = 2 → c 50 ≠ 2 → c 9 ≠ 1 → c 7 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k270 hu a4
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k267 p2 hu
   let p4:=fun hu=>k173 a0 hu
   let p5:=nn (fun hu=>k64 hu p3 p4)
   let p6:=fun hu=>k315 hu p5
   let p7:=fun hu=>k320 hu a4
   let p8:=nn (fun hu=>k60 p6 hu p7)
   let p9:=fun hu=>k235 hu p8
   let p10:=fun hu=>k167 a0 hu
   let p11:=nn (fun hu=>k31 hu p9 p10)
   let p12:=fun hu=>k231 p11 hu
   let p13:=fun hu=>k313 hu p8
   let p14:=fun hu=>k170 a0 hu
   let p15:=fun hu=>k257 hu a4
   let p16:=fun hu=>k361 hu p13 p14 a2 a3 p15
   let p17:=nn (fun hu=>k50 p12 hu p16)
   let p18:=fun hu=>k178 hu p17
   let p19:=fun hu=>k308 p17 hu
   let p20:=fun hu=>k228 p11 hu
   let p21:=fun hu=>k115 hu a0
   let p22:=fun hu=>k364 hu p19 p20 p21 a1
   let p23:=nn (fun hu=>k14 p22 a2 hu)
   let p24:=fun hu=>k147 p23 hu
   let p25:=nn (fun hu=>k19 hu p18 p24)
   let p26:=fun hu=>k362 hu p23 p14
   let p27:=fun hu=>k363 hu p13 p14 a2 p15
   let p28:=nn (fun hu=>k20 hu p26 p27)
   k174 p25 p28
  have k366:c 23 ≠ 2 → c 39 = 1 → c 9 = 2 → c 9 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k178 hu a1
   let p1:=fun hu=>k147 a2 hu
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k362 hu a2 a0
   let p4:=fun hu=>k305 a1 hu
   let p5:=fun hu=>k363 hu p4 a0 a3 a4
   let p6:=nn (fun hu=>k20 hu p3 p5)
   k174 p2 p6
  have k367:c 22 = 0 → c 8 ≠ 1 → c 4 ≠ 0 → c 37 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k356 a0 hu a4 a2)
   let p1:=fun hu=>k259 p0 hu
   let p2:=nn (fun hu=>k48 hu p1 a3)
   let p3:=fun hu=>k140 hu p2
   let p4:=fun hu=>k165 hu a0
   let p5:=nn (fun hu=>k18 p4 hu a4)
   let p6:=fun hu=>k114 hu p5
   let p7:=nn (fun hu=>k6 a2 p6 hu)
   let p8:=fun hu=>k112 p7 hu
   k13 p3 a1 p8
  have k368:c 39 = 1 → c 9 = 2 → c 12 ≠ 2 → c 9 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k308 a0 hu
   let p1:=fun hu=>k152 a1 hu
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k261 hu p2
   let p4:=fun hu=>k257 hu a4
   let p5:=nn (fun hu=>k366 hu a0 a1 a3 p4)
   let p6:=fun hu=>k191 hu p5
   let p7:=nn (fun hu=>k22 hu a5 p6)
   let p8:=fun hu=>k90 hu p7
   let p9:=fun hu=>k97 hu a4
   let p10:=nn (fun hu=>k4 p8 hu p9)
   let p11:=fun hu=>k88 p10 hu
   let p12:=fun hu=>k116 hu p7
   let p13:=fun hu=>k150 a1 hu
   let p14:=fun hu=>k367 hu p11 p12 p13 a2
   let p15:=fun hu=>k232 hu a0
   let p16:=nn (fun hu=>k31 p14 p15 hu)
   let p17:=fun hu=>k230 p16 hu
   let p18:=nn (fun hu=>k37 p3 hu p17)
   let p19:=fun hu=>k259 p18 hu
   let p20:=nn (fun hu=>k48 hu p19 p13)
   let p21:=fun hu=>k140 hu p20
   let p22:=fun hu=>k120 hu p18
   let p23:=nn (fun hu=>k6 p12 p22 hu)
   let p24:=fun hu=>k112 p23 hu
   k13 p21 p11 p24
  have k369:c 39 ≠ 2 → c 14 ≠ 0 → c 39 ≠ 1 → c 13 ≠ 2 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k50 hu a2 a0)
   let p1:=fun hu=>k177 hu p0
   let p2:=nn (fun hu=>k19 p1 hu a3)
   let p3:=fun hu=>k355 hu a0 p1 a4
   let p4:=nn (fun hu=>k20 a1 hu p3)
   k175 p2 p4
  have k370:c 39 = 2 → c 42 ≠ 1 → c 22 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 a0 hu
   let p1:=nn (fun hu=>k55 hu a1 p0)
   let p2:=fun hu=>k312 p1 hu
   let p3:=fun hu=>k233 hu a0
   let p4:=nn (fun hu=>k31 a2 hu p3)
   let p5:=fun hu=>k235 p4 hu
   k60 p2 p5 a3
  have k371:c 4 = 2 → c 22 ≠ 0 → c 39 ≠ 1 → c 37 ≠ 2 → c 13 ≠ 2 → c 12 ≠ 2 → c 7 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k270 hu a7
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k267 p2 hu
   let p4:=fun hu=>k8 hu a0
   let p5:=fun hu=>k118 a0 hu
   let p6:=nn (fun hu=>k22 hu a8 p5)
   let p7:=fun hu=>k192 p6 hu
   let p8:=fun hu=>k257 hu a7
   let p9:=nn (fun hu=>k35 p7 hu p8)
   let p10:=fun hu=>k253 p9 hu
   let p11:=fun hu=>k320 hu a7
   let p12:=fun hu=>k370 hu p10 a1 p11
   let p13:=nn (fun hu=>k50 hu a2 p12)
   let p14:=fun hu=>k307 p13 hu
   let p15:=fun hu=>k177 hu p13
   let p16:=nn (fun hu=>k369 p12 hu a2 a4 a6)
   let p17:=fun hu=>k127 hu p16
   let p18:=fun hu=>k357 hu p4 p14 p15 p17 a6 a7 a8
   let p19:=nn (fun hu=>k64 hu p3 p18)
   let p20:=fun hu=>k171 hu p19
   let p21:=nn (fun hu=>k18 p20 hu a5)
   let p22:=nn (fun hu=>k358 a5 hu p20 p4 p14 p15 p17 a6 p8 a8)
   k166 p21 p22
  have k372:c 4 ≠ 0 → c 44 ≠ 0 → c 13 ≠ 0 → c 6 ≠ 0 → c 4 ≠ 2 → c 12 ≠ 2 → c 7 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k6 a0 hu a4)
   let p1:=fun hu=>k114 p0 hu
   let p2:=nn (fun hu=>k18 hu p1 a5)
   let p3:=fun hu=>k171 p2 hu
   let p4:=fun hu=>k345 hu
   let p5:=fun hu=>k270 hu a7
   let p6:=nn (fun hu=>k39 p4 hu p5)
   let p7:=fun hu=>k267 p6 hu
   let p8:=fun hu=>k357 hu a0 a1 a2 a3 a6 a7 a8
   k64 p3 p7 p8
  have k373:c 14 = 0 → c 4 ≠ 2 → c 22 ≠ 0 → c 39 ≠ 1 → c 44 ≠ 2 → c 12 ≠ 2 → c 7 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k133 hu a0
   let p1:=nn (fun hu=>k11 p0 a6 hu)
   let p2:=fun hu=>k139 p1 hu
   let p3:=nn (fun hu=>k50 hu a3 p2)
   let p4:=fun hu=>k307 p3 hu
   let p5:=fun hu=>k174 hu a0
   let p6:=fun hu=>k127 hu a0
   let p7:=nn (fun hu=>k372 hu p4 p5 p6 a1 a5 a6 a7 a8)
   let p8:=fun hu=>k113 p7 hu
   let p9:=nn (fun hu=>k18 p8 hu a5)
   let p10:=fun hu=>k166 p9 hu
   let p11:=fun hu=>k119 p7 hu
   let p12:=nn (fun hu=>k58 p4 hu a4)
   let p13:=fun hu=>k262 hu p12
   let p14:=nn (fun hu=>k37 p11 p13 hu)
   let p15:=fun hu=>k230 hu p14
   k31 a2 p10 p15
  have k374:c 22 ≠ 0 → c 39 ≠ 1 → c 44 ≠ 2 → c 37 ≠ 2 → c 13 ≠ 2 → c 12 ≠ 2 → c 7 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k371 hu a0 a1 a3 a4 a5 a6 a7 a8
   let p1:=fun hu=>k373 hu p0 a0 a1 a2 a5 a6 a7 a8
   let p2:=nn (fun hu=>k369 hu p1 a1 a4 a6)
   let p3:=fun hu=>k320 hu a7
   let p4:=nn (fun hu=>k370 p2 hu a0 p3)
   let p5:=fun hu=>k253 hu p4
   let p6:=fun hu=>k257 hu a7
   let p7:=nn (fun hu=>k35 hu p5 p6)
   let p8:=fun hu=>k192 hu p7
   let p9:=nn (fun hu=>k22 p8 a8 hu)
   let p10:=fun hu=>k313 p4 hu
   let p11:=nn (fun hu=>k60 hu p10 p3)
   let p12:=fun hu=>k315 p11 hu
   let p13:=fun hu=>k345 hu
   let p14:=fun hu=>k270 hu a7
   let p15:=nn (fun hu=>k39 p13 hu p14)
   let p16:=fun hu=>k267 p15 hu
   let p17:=nn (fun hu=>k64 p12 p16 hu)
   let p18:=fun hu=>k233 hu p2
   let p19:=nn (fun hu=>k31 a0 hu p18)
   let p20:=fun hu=>k166 hu p19
   let p21:=nn (fun hu=>k18 hu p20 a5)
   let p22:=fun hu=>k113 hu p21
   k354 p9 p17 p22
  have k375:c 9 = 2 → c 9 ≠ 1 → c 7 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=fun hu=>k365 hu p0 a1 a2 a3
   let p2:=fun hu=>k368 hu a0 p1 a1 a3 a4
   let p3:=fun hu=>k152 a0 hu
   let p4:=fun hu=>k150 a0 hu
   let p5:=fun hu=>k147 a0 hu
   let p6:=nn (fun hu=>k374 hu p2 p3 p4 p5 p1 a2 a3 a4)
   let p7:=fun hu=>k231 p6 hu
   let p8:=nn (fun hu=>k50 p7 p2 hu)
   let p9:=fun hu=>k234 p6 hu
   let p10:=fun hu=>k320 hu a3
   let p11:=nn (fun hu=>k60 p9 hu p10)
   let p12:=fun hu=>k313 hu p11
   let p13:=fun hu=>k257 hu a3
   let p14:=nn (fun hu=>k361 p8 p12 hu a1 a2 p13)
   let p15:=fun hu=>k191 hu p14
   let p16:=nn (fun hu=>k22 hu a4 p15)
   let p17:=fun hu=>k90 hu p16
   let p18:=fun hu=>k97 hu a3
   let p19:=nn (fun hu=>k4 p17 hu p18)
   let p20:=fun hu=>k116 hu p16
   let p21:=nn (fun hu=>k367 p6 hu p20 p4 p1)
   k88 p19 p21
  have k376:c 22 = 0 → c 39 ≠ 1 → c 9 ≠ 1 → c 7 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k359 hu a2 a3 a4 a5
   let p1:=fun hu=>k365 hu p0 a2 a3 a4
   let p2:=fun hu=>k32 a0 hu
   let p3:=fun hu=>k165 hu a0
   let p4:=fun hu=>k375 hu a2 a3 a4 a5
   let p5:=nn (fun hu=>k14 hu a2 p4)
   let p6:=fun hu=>k151 p5 hu
   let p7:=fun hu=>k146 p5 hu
   let p8:=fun hu=>k125 hu p5
   let p9:=fun hu=>k257 hu a4
   let p10:=nn (fun hu=>k358 p1 p2 p3 hu p6 p7 p8 a3 p9 a5)
   let p11:=fun hu=>k116 p10 hu
   let p12:=fun hu=>k231 a0 hu
   let p13:=nn (fun hu=>k50 p12 a1 hu)
   let p14:=fun hu=>k234 a0 hu
   let p15:=fun hu=>k320 hu a4
   let p16:=nn (fun hu=>k60 p14 hu p15)
   let p17:=fun hu=>k313 hu p16
   let p18:=nn (fun hu=>k361 p13 p17 hu a2 a3 p9)
   let p19:=fun hu=>k191 hu p18
   k22 p11 a5 p19
  have k377:c 4 ≠ 0 → c 44 ≠ 0 → c 13 ≠ 0 → c 6 ≠ 0 → c 12 ≠ 2 → c 7 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k270 hu a6
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k267 p2 hu
   let p4:=fun hu=>k357 hu a0 a1 a2 a3 a5 a6 a7
   let p5:=nn (fun hu=>k64 hu p3 p4)
   let p6:=fun hu=>k171 hu p5
   let p7:=nn (fun hu=>k18 p6 hu a4)
   let p8:=fun hu=>k257 hu a6
   let p9:=nn (fun hu=>k358 a4 hu p6 a0 a1 a2 a3 a5 p8 a7)
   k166 p7 p9
  have k378:c 9 ≠ 1 → c 7 ≠ 1 → c 16 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k375 hu a0 a1 a3 a2
   let p1:=nn (fun hu=>k14 hu a0 p0)
   let p2:=fun hu=>k151 p1 hu
   let p3:=fun hu=>k146 p1 hu
   let p4:=fun hu=>k125 hu p1
   let p5:=fun hu=>k359 hu a0 a1 a3 a2
   let p6:=fun hu=>k365 hu p5 a0 a1 a3
   let p7:=nn (fun hu=>k377 hu p2 p3 p4 p6 a1 a3 a2)
   let p8:=fun hu=>k119 p7 hu
   let p9:=fun hu=>k8 p7 hu
   let p10:=nn (fun hu=>k364 p1 hu p8 p9 p5)
   let p11:=fun hu=>k308 hu p10
   let p12:=fun hu=>k376 hu p11 a0 a1 a3 a2
   let p13:=fun hu=>k113 p7 hu
   let p14:=nn (fun hu=>k18 p13 hu p6)
   let p15:=fun hu=>k166 p14 hu
   let p16:=nn (fun hu=>k31 p12 p15 hu)
   let p17:=fun hu=>k262 hu p10
   let p18:=nn (fun hu=>k37 p8 p17 hu)
   k230 p16 p18
  have k379:c 36 = 0 → c 34 ≠ 1 → c 21 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k81 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a3)
   let p2:=fun hu=>k76 p1 hu
   let p3:=fun hu=>k293 hu a0
   let p4:=nn (fun hu=>k44 p3 a1 hu)
   let p5:=fun hu=>k225 hu p4
   k30 a2 p2 p5
  have k380:c 22 = 0 → c 53 = 2 → c 9 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=fun hu=>k320 hu a1
   let p2:=nn (fun hu=>k60 p0 hu p1)
   let p3:=fun hu=>k313 hu p2
   let p4:=fun hu=>k231 a0 hu
   let p5:=nn (fun hu=>k378 a2 hu a3 a1)
   let p6:=fun hu=>k138 p5 hu
   let p7:=nn (fun hu=>k50 p4 p6 hu)
   let p8:=fun hu=>k306 p7 hu
   let p9:=nn (fun hu=>k55 hu p3 p8)
   let p10:=fun hu=>k183 hu p9
   let p11:=fun hu=>k134 p5 hu
   let p12:=nn (fun hu=>k20 p10 p11 hu)
   let p13:=fun hu=>k252 hu p9
   let p14:=fun hu=>k257 hu a1
   let p15:=nn (fun hu=>k35 p13 hu p14)
   let p16:=fun hu=>k250 p15 hu
   let p17:=nn (fun hu=>k360 p12 p16 hu a2)
   let p18:=fun hu=>k170 hu p17
   let p19:=fun hu=>k191 hu p17
   let p20:=nn (fun hu=>k22 hu a3 p19)
   let p21:=fun hu=>k116 hu p20
   let p22:=nn (fun hu=>k356 a0 hu p18 p21)
   let p23:=fun hu=>k262 p22 hu
   let p24:=fun hu=>k309 p7 hu
   let p25:=nn (fun hu=>k58 hu p23 p24)
   let p26:=fun hu=>k151 hu p25
   let p27:=fun hu=>k90 hu p20
   let p28:=fun hu=>k97 hu a1
   let p29:=nn (fun hu=>k4 p27 hu p28)
   let p30:=fun hu=>k88 p29 hu
   let p31:=nn (fun hu=>k367 a0 p30 p21 hu p18)
   let p32:=fun hu=>k150 hu p31
   k14 p26 a2 p32
  have k381:c 42 = 1 → c 4 ≠ 0 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 hu a0
   let p1:=fun hu=>k257 hu a2
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k192 hu p2
   let p4:=nn (fun hu=>k22 p3 a3 hu)
   let p5:=fun hu=>k313 a0 hu
   let p6:=fun hu=>k320 hu a2
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k315 p7 hu
   let p9:=fun hu=>k345 hu
   let p10:=fun hu=>k270 hu a2
   let p11:=nn (fun hu=>k39 p9 hu p10)
   let p12:=fun hu=>k267 p11 hu
   let p13:=nn (fun hu=>k64 p8 p12 hu)
   k354 p4 p13 a1
  have k382:c 16 = 2 → c 4 ≠ 0 → c 12 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 a0 hu a1
   let p1:=nn (fun hu=>k64 hu a3 p0)
   let p2:=fun hu=>k171 hu p1
   let p3:=fun hu=>k118 hu a0
   let p4:=nn (fun hu=>k6 a1 hu p3)
   let p5:=fun hu=>k114 p4 hu
   k18 p2 p5 a2
  have k383:c 23 = 1 → c 12 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k169 hu a0
   let p1:=nn (fun hu=>k18 hu p0 a1)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k343 hu
   let p4:=fun hu=>k204 hu a0
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k209 p5 hu
   k64 p2 a2 p6
  have k384:c 12 = 0 → c 12 ≠ 2 → c 22 ≠ 0 → c 39 ≠ 1 → c 14 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k113 hu a0
   let p1:=fun hu=>k381 hu p0 a5 a6
   let p2:=fun hu=>k320 hu a5
   let p3:=fun hu=>k370 hu p1 a2 p2
   let p4:=nn (fun hu=>k50 hu a3 p3)
   let p5:=fun hu=>k304 p4 hu
   let p6:=nn (fun hu=>k55 p5 p1 hu)
   let p7:=fun hu=>k185 hu p6
   let p8:=nn (fun hu=>k20 hu a4 p7)
   let p9:=fun hu=>k345 hu
   let p10:=fun hu=>k270 hu a5
   let p11:=nn (fun hu=>k39 p9 hu p10)
   let p12:=fun hu=>k267 p11 hu
   let p13:=fun hu=>k382 hu p0 a1 p12
   let p14:=nn (fun hu=>k22 hu a6 p13)
   let p15:=fun hu=>k192 p14 hu
   let p16:=fun hu=>k257 hu a5
   let p17:=nn (fun hu=>k35 p15 hu p16)
   let p18:=fun hu=>k250 p17 hu
   let p19:=fun hu=>k168 a0 hu
   let p20:=fun hu=>k383 hu a1 p12
   let p21:=nn (fun hu=>k33 p19 p20 hu)
   let p22:=fun hu=>k239 p21 hu
   let p23:=nn (fun hu=>k53 hu p18 p22)
   k180 p8 p23
  have k385:c 23 = 2 → c 42 ≠ 0 → c 14 ≠ 1 → c 53 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k191 hu a0
   let p1:=nn (fun hu=>k22 hu a4 p0)
   let p2:=fun hu=>k116 hu p1
   let p3:=fun hu=>k381 hu p2 a3 a4
   let p4:=nn (fun hu=>k55 a1 p3 hu)
   let p5:=fun hu=>k185 hu p4
   let p6:=nn (fun hu=>k20 hu a2 p5)
   let p7:=fun hu=>k192 p1 hu
   let p8:=fun hu=>k257 hu a3
   let p9:=nn (fun hu=>k35 p7 hu p8)
   let p10:=fun hu=>k250 p9 hu
   let p11:=fun hu=>k239 a0 hu
   let p12:=nn (fun hu=>k53 hu p10 p11)
   k180 p6 p12
  have k386:c 4 = 0 → c 4 ≠ 2 → c 44 ≠ 0 → c 26 ≠ 2 → c 53 = 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k270 hu a4
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k265 p2 hu
   let p4:=fun hu=>k119 a0 hu
   let p5:=nn (fun hu=>k37 p4 hu a3)
   let p6:=fun hu=>k262 p5 hu
   let p7:=nn (fun hu=>k58 a2 p6 hu)
   let p8:=fun hu=>k152 hu p7
   let p9:=nn (fun hu=>k14 hu a5 p8)
   let p10:=nn (fun hu=>k364 p9 p6 p4 a1 hu)
   let p11:=fun hu=>k280 hu p10
   let p12:=nn (fun hu=>k42 hu p3 p11)
   let p13:=fun hu=>k93 hu p12
   let p14:=fun hu=>k111 a0 hu
   let p15:=fun hu=>k149 p9 hu
   let p16:=fun hu=>k259 p5 hu
   let p17:=nn (fun hu=>k48 p15 p16 hu)
   let p18:=fun hu=>k142 hu p17
   let p19:=nn (fun hu=>k13 p14 hu p18)
   let p20:=fun hu=>k88 hu p19
   let p21:=fun hu=>k97 hu a4
   k4 p13 p20 p21
  have k387:c 12 ≠ 2 → c 53 = 2 → c 9 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k270 hu a1
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k267 p2 hu
   let p4:=fun hu=>k383 hu a0 p3
   let p5:=nn (fun hu=>k378 a2 hu a3 a1)
   let p6:=fun hu=>k138 p5 hu
   let p7:=fun hu=>k380 hu a1 a2 a3
   let p8:=fun hu=>k134 p5 hu
   let p9:=fun hu=>k384 hu a0 p7 p6 p8 a1 a3
   let p10:=nn (fun hu=>k18 p9 hu a0)
   let p11:=fun hu=>k166 p10 hu
   let p12:=nn (fun hu=>k31 p7 p11 hu)
   let p13:=fun hu=>k233 p12 hu
   let p14:=nn (fun hu=>k50 hu p6 p13)
   let p15:=fun hu=>k304 p14 hu
   let p16:=fun hu=>k385 hu p15 p8 a1 a3
   let p17:=nn (fun hu=>k33 hu p4 p16)
   let p18:=fun hu=>k189 hu p17
   let p19:=nn (fun hu=>k22 p18 a3 hu)
   let p20:=nn (fun hu=>k382 p19 hu a0 p3)
   let p21:=fun hu=>k118 hu p19
   let p22:=fun hu=>k307 p14 hu
   let p23:=fun hu=>k230 p12 hu
   k386 p20 p21 p22 p23 a1 a2
  have k388:c 53 = 2 → c 9 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k270 hu a0
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k267 p2 hu
   let p4:=nn (fun hu=>k387 hu a0 a1 a2)
   let p5:=fun hu=>k173 p4 hu
   let p6:=nn (fun hu=>k64 hu p3 p5)
   let p7:=fun hu=>k315 hu p6
   let p8:=fun hu=>k380 hu a0 a1 a2
   let p9:=fun hu=>k167 p4 hu
   let p10:=nn (fun hu=>k31 p8 hu p9)
   let p11:=fun hu=>k235 p10 hu
   let p12:=fun hu=>k320 hu a0
   k60 p7 p11 p12
  have k389:c 25 ≠ 2 → c 25 ≠ 0 → c 42 ≠ 2 → c 39 ≠ 1 → c 23 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k35 a1 hu a0)
   let p1:=fun hu=>k253 p0 hu
   let p2:=nn (fun hu=>k55 hu p1 a2)
   let p3:=fun hu=>k304 hu p2
   let p4:=nn (fun hu=>k50 p3 a3 hu)
   let p5:=fun hu=>k183 hu p2
   let p6:=fun hu=>k250 p0 hu
   let p7:=fun hu=>k360 hu p6 a4 a5
   let p8:=nn (fun hu=>k20 p5 hu p7)
   let p9:=fun hu=>k134 hu p8
   k361 p4 p1 a4 a5 p9 a0
  have k390:c 14 = 1 → c 42 ≠ 2 → c 39 ≠ 1 → c 23 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k362 a0 hu a3
   let p1:=nn (fun hu=>k14 hu a4 p0)
   let p2:=fun hu=>k146 p1 hu
   let p3:=fun hu=>k175 hu a0
   let p4:=nn (fun hu=>k19 p2 p3 hu)
   let p5:=fun hu=>k184 a0 hu
   let p6:=nn (fun hu=>k55 hu p5 a1)
   let p7:=fun hu=>k304 hu p6
   let p8:=nn (fun hu=>k50 p7 a2 hu)
   k179 p4 p8
  have k391:c 42 = 0 → c 42 ≠ 2 → c 39 ≠ 1 → c 23 ≠ 2 → c 9 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k252 hu a0
   let p1:=nn (fun hu=>k389 hu p0 a1 a2 a3 a4)
   let p2:=fun hu=>k194 hu p1
   let p3:=nn (fun hu=>k22 hu a5 p2)
   let p4:=fun hu=>k189 p3 hu
   let p5:=fun hu=>k183 hu a0
   let p6:=fun hu=>k390 hu a1 a2 a3 a4
   let p7:=nn (fun hu=>k20 p5 p6 hu)
   let p8:=nn (fun hu=>k360 p7 hu a3 a4)
   let p9:=fun hu=>k238 hu p8
   k33 p4 p9 a3
  have k392:c 16 = 2 → c 25 ≠ 1 → c 31 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k194 a0 hu
   let p1:=nn (fun hu=>k35 hu a1 p0)
   let p2:=fun hu=>k255 p1 hu
   let p3:=nn (fun hu=>k69 p2 hu a3)
   let p4:=fun hu=>k96 hu p3
   let p5:=fun hu=>k92 hu a0
   let p6:=nn (fun hu=>k4 hu p4 p5)
   let p7:=fun hu=>k93 p6 hu
   let p8:=fun hu=>k345 hu
   let p9:=fun hu=>k269 hu p3
   let p10:=nn (fun hu=>k39 p8 p9 hu)
   let p11:=fun hu=>k266 p10 hu
   k42 p7 a2 p11
  have k393:c 22 = 1 → c 45 ≠ 0 → c 23 ≠ 2 → c 31 ≠ 1 → c 9 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k235 a0 hu
   let p1:=nn (fun hu=>k60 a1 p0 hu)
   let p2:=fun hu=>k314 hu p1
   let p3:=fun hu=>k232 a0 hu
   let p4:=fun hu=>k390 hu p2 p3 a2 a4
   let p5:=fun hu=>k391 hu p2 p3 a2 a4 a5
   let p6:=nn (fun hu=>k55 p5 hu p2)
   let p7:=fun hu=>k253 hu p6
   let p8:=fun hu=>k388 hu a4 a5
   let p9:=fun hu=>k392 hu p7 a3 p8
   let p10:=nn (fun hu=>k22 hu a5 p9)
   let p11:=fun hu=>k189 p10 hu
   let p12:=nn (fun hu=>k33 p11 hu a2)
   let p13:=fun hu=>k238 p12 hu
   let p14:=fun hu=>k360 hu p13 a2 a4
   let p15:=nn (fun hu=>k20 hu p4 p14)
   let p16:=fun hu=>k192 p10 hu
   let p17:=nn (fun hu=>k389 hu p16 p2 p3 a2 a4)
   let p18:=fun hu=>k251 p17 hu
   let p19:=nn (fun hu=>k53 hu p13 p18)
   k180 p15 p19
  have k394:c 25 = 2 → c 44 ≠ 2 → c 40 ≠ 1 → c 23 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k53 hu a2 p0)
   let p2:=fun hu=>k180 hu p1
   let p3:=fun hu=>k360 hu a2 a3 a4
   let p4:=nn (fun hu=>k20 p2 hu p3)
   let p5:=fun hu=>k362 p4 hu a3
   let p6:=nn (fun hu=>k14 hu a4 p5)
   let p7:=fun hu=>k151 p6 hu
   let p8:=fun hu=>k254 a0 hu
   let p9:=nn (fun hu=>k390 p4 p8 hu a3 a4)
   let p10:=fun hu=>k308 p9 hu
   k58 p7 p10 a1
  have k395:c 14 = 1 → c 42 ≠ 1 → c 25 ≠ 2 → c 44 ≠ 2 → c 39 ≠ 0 → c 23 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k362 a0 hu a5
   let p1:=nn (fun hu=>k14 hu a6 p0)
   let p2:=fun hu=>k151 p1 hu
   let p3:=fun hu=>k134 hu a0
   let p4:=fun hu=>k361 hu a1 a5 a6 p3 a2
   let p5:=nn (fun hu=>k50 a4 hu p4)
   let p6:=fun hu=>k308 p5 hu
   k58 p2 p6 a3
  have k396:c 16 = 0 → c 39 ≠ 0 → c 26 ≠ 0 → c 23 ≠ 2 → c 4 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k192 a0 hu
   let p1:=fun hu=>k116 hu a0
   let p2:=nn (fun hu=>k6 p1 hu a4)
   let p3:=fun hu=>k120 p2 hu
   let p4:=nn (fun hu=>k37 a2 p3 hu)
   let p5:=fun hu=>k263 p4 hu
   let p6:=fun hu=>k189 a0 hu
   let p7:=nn (fun hu=>k33 p6 hu a3)
   let p8:=fun hu=>k238 p7 hu
   let p9:=fun hu=>k394 hu p5 p8 a3 a5
   let p10:=nn (fun hu=>k35 p0 hu p9)
   let p11:=fun hu=>k253 p10 hu
   let p12:=fun hu=>k395 hu p11 p9 p5 a1 a3 a5
   let p13:=fun hu=>k360 hu p8 a3 a5
   let p14:=nn (fun hu=>k20 hu p12 p13)
   let p15:=fun hu=>k183 p14 hu
   let p16:=nn (fun hu=>k55 p15 p11 hu)
   let p17:=fun hu=>k306 hu p16
   let p18:=nn (fun hu=>k50 a1 hu p17)
   let p19:=fun hu=>k366 a3 p18 hu a5 p9
   let p20:=nn (fun hu=>k14 hu a5 p19)
   let p21:=fun hu=>k308 p18 hu
   let p22:=nn (fun hu=>k58 hu p21 p5)
   k151 p20 p22
  have k397:c 39 = 1 → c 8 ≠ 1 → c 25 ≠ 2 → c 26 ≠ 0 → c 23 ≠ 2 → c 4 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k366 a4 a0 hu a6 a2
   let p1:=nn (fun hu=>k14 hu a6 p0)
   let p2:=fun hu=>k308 a0 hu
   let p3:=nn (fun hu=>k364 p1 p2 a3 a5 hu)
   let p4:=fun hu=>k144 hu p3
   let p5:=nn (fun hu=>k13 hu a1 p4)
   let p6:=fun hu=>k111 hu p5
   let p7:=fun hu=>k151 p1 hu
   let p8:=nn (fun hu=>k58 p7 p2 hu)
   let p9:=fun hu=>k263 hu p8
   let p10:=nn (fun hu=>k37 a3 hu p9)
   let p11:=fun hu=>k120 hu p10
   k6 p6 p11 a5
  have k398:c 12 = 2 → c 48 ≠ 1 → c 22 ≠ 2 → c 31 ≠ 1 → c 9 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k64 hu a1 p0)
   let p2:=fun hu=>k315 hu p1
   let p3:=fun hu=>k170 a0 hu
   let p4:=fun hu=>k393 hu p2 p3 a3 a4 a5
   let p5:=nn (fun hu=>k31 hu p4 a2)
   let p6:=fun hu=>k231 p5 hu
   let p7:=fun hu=>k228 p5 hu
   let p8:=fun hu=>k115 hu a0
   let p9:=fun hu=>k396 hu p6 p7 p3 p8 a4
   let p10:=nn (fun hu=>k22 p9 a5 hu)
   let p11:=fun hu=>k194 p10 hu
   let p12:=fun hu=>k388 hu a4 a5
   let p13:=nn (fun hu=>k392 p10 hu a3 p12)
   let p14:=fun hu=>k36 hu p13
   let p15:=fun hu=>k256 p13 hu
   let p16:=nn (fun hu=>k69 hu p15 p12)
   let p17:=fun hu=>k95 hu p16
   let p18:=fun hu=>k92 hu p10
   let p19:=nn (fun hu=>k4 p17 hu p18)
   let p20:=fun hu=>k88 p19 hu
   let p21:=fun hu=>k397 hu p20 p11 p7 p3 p8 a4
   let p22:=nn (fun hu=>k50 p6 p21 hu)
   let p23:=fun hu=>k306 p22 hu
   k389 p11 p14 p23 p21 p3 a4
  have k399:c 23 ≠ 2 → c 25 ≠ 2 → c 48 ≠ 1 → c 22 ≠ 2 → c 31 ≠ 1 → c 9 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k398 hu a2 a3 a4 a5 a6
   let p1:=fun hu=>k383 hu p0 a2
   let p2:=nn (fun hu=>k33 hu p1 a0)
   let p3:=fun hu=>k189 hu p2
   let p4:=nn (fun hu=>k22 p3 a6 hu)
   let p5:=fun hu=>k388 hu a5 a6
   let p6:=nn (fun hu=>k392 p4 hu a4 p5)
   let p7:=fun hu=>k36 hu p6
   let p8:=fun hu=>k168 hu p2
   let p9:=nn (fun hu=>k18 p8 hu p0)
   let p10:=fun hu=>k166 p9 hu
   let p11:=nn (fun hu=>k31 hu p10 a3)
   let p12:=fun hu=>k231 p11 hu
   let p13:=fun hu=>k256 p6 hu
   let p14:=nn (fun hu=>k69 hu p13 p5)
   let p15:=fun hu=>k95 hu p14
   let p16:=fun hu=>k92 hu p4
   let p17:=nn (fun hu=>k4 p15 hu p16)
   let p18:=fun hu=>k88 p17 hu
   let p19:=nn (fun hu=>k382 p4 hu p0 a2)
   let p20:=fun hu=>k119 p19 hu
   let p21:=fun hu=>k118 hu p4
   let p22:=fun hu=>k397 hu p18 a1 p20 a0 p21 a5
   let p23:=nn (fun hu=>k50 p12 p22 hu)
   let p24:=fun hu=>k306 p23 hu
   k389 a1 p7 p24 p22 a0 a5
  have k400:c 22 = 0 → c 39 ≠ 1 → c 16 = 0 → c 12 ≠ 2 → c 11 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k116 hu a2
   let p1:=nn (fun hu=>k356 a0 hu a3 p0)
   let p2:=fun hu=>k262 p1 hu
   let p3:=fun hu=>k231 a0 hu
   let p4:=nn (fun hu=>k50 p3 a1 hu)
   let p5:=fun hu=>k309 p4 hu
   let p6:=nn (fun hu=>k58 hu p2 p5)
   let p7:=fun hu=>k151 hu p6
   let p8:=fun hu=>k145 hu a4
   let p9:=nn (fun hu=>k14 p7 p8 hu)
   let p10:=fun hu=>k150 p9 hu
   let p11:=nn (fun hu=>k367 a0 hu p0 p10 a3)
   let p12:=fun hu=>k143 p11 hu
   let p13:=fun hu=>k154 p9 hu
   let p14:=nn (fun hu=>k66 hu p12 p13)
   let p15:=fun hu=>k279 hu p14
   let p16:=fun hu=>k162 a4 hu
   let p17:=fun hu=>k90 hu a2
   let p18:=fun hu=>k88 hu p11
   let p19:=nn (fun hu=>k4 p17 p18 hu)
   let p20:=fun hu=>k94 p19 hu
   k42 p15 p16 p20
  have k401:c 22 = 1 → c 45 ≠ 0 → c 12 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k166 hu a0
   let p1:=nn (fun hu=>k18 hu p0 a2)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k235 a0 hu
   let p4:=nn (fun hu=>k60 a1 p3 hu)
   let p5:=fun hu=>k317 p4 hu
   k64 p2 a3 p5
  have k402:c 9 = 0 → c 7 ≠ 1 → c 12 ≠ 0 → c 22 ≠ 1 → c 4 ≠ 0 → c 25 ≠ 2 → c 12 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=fun hu=>k146 a0 hu
   let p2:=fun hu=>k125 hu a0
   k358 a6 a3 a2 a4 p0 p1 p2 a1 a5 a7
  have k403:c 25 ≠ 2 → c 48 ≠ 1 → c 22 ≠ 2 → c 11 = 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k162 a3 hu
   let p1:=fun hu=>k145 hu a3
   let p2:=nn (fun hu=>k399 hu a0 a1 a2 p0 p1 a4)
   let p3:=fun hu=>k191 hu p2
   let p4:=nn (fun hu=>k22 hu a4 p3)
   let p5:=fun hu=>k192 p4 hu
   let p6:=nn (fun hu=>k35 p5 hu a0)
   let p7:=fun hu=>k256 p6 hu
   let p8:=fun hu=>k388 hu p1 a4
   let p9:=nn (fun hu=>k69 hu p7 p8)
   let p10:=fun hu=>k318 hu p9
   let p11:=fun hu=>k398 hu a1 a2 p0 p1 a4
   let p12:=fun hu=>k401 hu p10 p11 a1
   let p13:=nn (fun hu=>k31 hu p12 a2)
   let p14:=fun hu=>k116 hu p4
   let p15:=nn (fun hu=>k400 p13 hu p4 p11 a3)
   let p16:=fun hu=>k138 hu p15
   let p17:=fun hu=>k165 hu p13
   let p18:=fun hu=>k402 hu p16 p17 p12 p14 a0 p11 a4
   let p19:=nn (fun hu=>k14 p18 p1 hu)
   let p20:=fun hu=>k150 p19 hu
   let p21:=nn (fun hu=>k367 p13 hu p14 p20 p11)
   let p22:=fun hu=>k143 p21 hu
   let p23:=fun hu=>k154 p19 hu
   let p24:=nn (fun hu=>k66 hu p22 p23)
   let p25:=fun hu=>k279 hu p24
   let p26:=fun hu=>k90 hu p4
   let p27:=fun hu=>k88 hu p21
   let p28:=nn (fun hu=>k4 p26 p27 hu)
   let p29:=fun hu=>k94 p28 hu
   k42 p25 p0 p29
  have k404:c 9 = 2 → c 22 = 0 → c 4 ≠ 0 → c 1 ≠ 0 → c 12 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k367 a1 hu a2 p0 a4)
   let p2:=fun hu=>k143 p1 hu
   let p3:=fun hu=>k154 a0 hu
   let p4:=nn (fun hu=>k66 hu p2 p3)
   let p5:=fun hu=>k279 hu p4
   let p6:=fun hu=>k88 hu p1
   let p7:=nn (fun hu=>k4 a3 p6 hu)
   let p8:=fun hu=>k94 p7 hu
   k42 p5 a5 p8
  have k405:c 22 = 0 → c 43 ≠ 1 → c 16 = 0 → c 42 ≠ 2 → c 40 ≠ 2 → c 12 ≠ 2 → c 11 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k400 a0 hu a2 a5 a6)
   let p1:=fun hu=>k305 p0 hu
   let p2:=nn (fun hu=>k55 hu p1 a3)
   let p3:=fun hu=>k183 hu p2
   let p4:=fun hu=>k52 p0 hu
   let p5:=fun hu=>k145 hu a6
   let p6:=fun hu=>k116 hu a2
   let p7:=fun hu=>k90 hu a2
   let p8:=fun hu=>k162 a6 hu
   let p9:=fun hu=>k404 hu a0 p6 p7 a5 p8
   let p10:=nn (fun hu=>k14 hu p5 p9)
   let p11:=fun hu=>k146 p10 hu
   let p12:=fun hu=>k138 hu p0
   let p13:=fun hu=>k355 hu p4 p11 p12
   let p14:=nn (fun hu=>k20 p3 hu p13)
   let p15:=fun hu=>k181 p14 hu
   let p16:=nn (fun hu=>k53 hu p15 a4)
   let p17:=fun hu=>k310 p16 hu
   let p18:=fun hu=>k125 hu p10
   let p19:=fun hu=>k128 hu p14
   let p20:=nn (fun hu=>k10 p18 p19 hu)
   let p21:=fun hu=>k132 p20 hu
   k57 p17 a1 p21
  have k406:c 48 ≠ 1 → c 22 ≠ 2 → c 11 = 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k343 hu
   let p2:=nn (fun hu=>k403 hu a0 a1 a2 a3)
   let p3:=fun hu=>k194 hu p2
   let p4:=nn (fun hu=>k22 hu a3 p3)
   let p5:=fun hu=>k189 p4 hu
   let p6:=fun hu=>k162 a2 hu
   let p7:=fun hu=>k145 hu a2
   let p8:=fun hu=>k398 hu a0 a1 p6 p7 a3
   let p9:=fun hu=>k383 hu p8 a0
   let p10:=nn (fun hu=>k33 p5 p9 hu)
   let p11:=fun hu=>k205 hu p10
   let p12:=nn (fun hu=>k26 p1 hu p11)
   let p13:=fun hu=>k206 p12 hu
   let p14:=fun hu=>k254 p2 hu
   let p15:=fun hu=>k251 p2 hu
   let p16:=fun hu=>k405 hu p13 p4 p14 p15 p8 a2
   let p17:=nn (fun hu=>k31 p16 hu a1)
   let p18:=nn (fun hu=>k401 p17 hu p8 a0)
   let p19:=fun hu=>k318 p18 hu
   let p20:=fun hu=>k388 hu p7 a3
   let p21:=nn (fun hu=>k69 p19 hu p20)
   let p22:=fun hu=>k269 hu p21
   let p23:=fun hu=>k166 hu p17
   let p24:=nn (fun hu=>k18 hu p23 p8)
   let p25:=fun hu=>k171 p24 hu
   let p26:=nn (fun hu=>k64 p25 a0 hu)
   let p27:=fun hu=>k268 hu p26
   k39 p0 p22 p27
  have k407:c 12 = 0 → c 23 ≠ 2 → c 22 ≠ 2 → c 31 ≠ 1 → c 9 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=nn (fun hu=>k31 p0 hu a2)
   let p2:=nn (fun hu=>k393 p1 hu a1 a3 a4 a5)
   let p3:=fun hu=>k318 p2 hu
   let p4:=fun hu=>k388 hu a4 a5
   let p5:=nn (fun hu=>k69 p3 hu p4)
   let p6:=fun hu=>k256 hu p5
   let p7:=fun hu=>k392 hu p6 a3 p4
   let p8:=nn (fun hu=>k22 hu a5 p7)
   let p9:=fun hu=>k192 p8 hu
   let p10:=nn (fun hu=>k35 p9 p6 hu)
   let p11:=fun hu=>k254 p10 hu
   let p12:=fun hu=>k232 p1 hu
   let p13:=fun hu=>k390 hu p11 p12 a1 a4
   let p14:=fun hu=>k168 a0 hu
   let p15:=nn (fun hu=>k33 p14 hu a1)
   let p16:=fun hu=>k238 p15 hu
   let p17:=fun hu=>k360 hu p16 a1 a4
   let p18:=nn (fun hu=>k20 hu p13 p17)
   let p19:=fun hu=>k251 p10 hu
   let p20:=nn (fun hu=>k53 hu p16 p19)
   k180 p18 p20
  have k408:c 22 = 1 → c 23 ≠ 2 → c 31 ≠ 1 → c 9 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k393 a0 hu a1 a2 a3 a4)
   let p1:=fun hu=>k318 p0 hu
   let p2:=fun hu=>k388 hu a3 a4
   let p3:=nn (fun hu=>k69 p1 hu p2)
   let p4:=fun hu=>k256 hu p3
   let p5:=fun hu=>k392 hu p4 a2 p2
   let p6:=nn (fun hu=>k22 hu a4 p5)
   let p7:=fun hu=>k192 p6 hu
   let p8:=nn (fun hu=>k35 p7 p4 hu)
   let p9:=fun hu=>k254 p8 hu
   let p10:=fun hu=>k232 a0 hu
   let p11:=fun hu=>k390 hu p9 p10 a1 a3
   let p12:=fun hu=>k189 p6 hu
   let p13:=nn (fun hu=>k33 p12 hu a1)
   let p14:=fun hu=>k238 p13 hu
   let p15:=fun hu=>k360 hu p14 a1 a3
   let p16:=nn (fun hu=>k20 hu p11 p15)
   let p17:=fun hu=>k251 p8 hu
   let p18:=nn (fun hu=>k53 hu p14 p17)
   k180 p16 p18
  have k409:c 22 ≠ 2 → c 11 = 1 → c 16 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k343 hu
   let p1:=nn (fun hu=>k406 hu a0 a1 a2)
   let p2:=fun hu=>k208 hu p1
   let p3:=nn (fun hu=>k26 p0 p2 hu)
   let p4:=fun hu=>k205 p3 hu
   let p5:=fun hu=>k162 a1 hu
   let p6:=fun hu=>k145 hu a1
   let p7:=fun hu=>k408 hu p4 p5 p6 a2
   let p8:=nn (fun hu=>k31 hu p7 a0)
   let p9:=fun hu=>k231 p8 hu
   let p10:=fun hu=>k228 p8 hu
   let p11:=fun hu=>k407 hu p4 a0 p5 p6 a2
   let p12:=fun hu=>k172 hu p1
   let p13:=nn (fun hu=>k18 p11 p12 hu)
   let p14:=fun hu=>k115 hu p13
   let p15:=fun hu=>k396 hu p9 p10 p4 p14 p6
   let p16:=nn (fun hu=>k22 p15 a2 hu)
   let p17:=fun hu=>k194 p16 hu
   let p18:=fun hu=>k388 hu p6 a2
   let p19:=nn (fun hu=>k392 p16 hu p5 p18)
   let p20:=fun hu=>k36 hu p19
   let p21:=fun hu=>k234 p8 hu
   let p22:=fun hu=>k316 hu p1
   let p23:=nn (fun hu=>k60 p21 p22 hu)
   let p24:=fun hu=>k314 hu p23
   let p25:=nn (fun hu=>k389 p17 p20 p24 hu p4 p6)
   let p26:=fun hu=>k345 hu
   let p27:=fun hu=>k267 hu p1
   let p28:=nn (fun hu=>k39 p26 p27 hu)
   let p29:=fun hu=>k266 p28 hu
   let p30:=nn (fun hu=>k42 hu p5 p29)
   let p31:=fun hu=>k93 hu p30
   let p32:=fun hu=>k92 hu p16
   let p33:=nn (fun hu=>k4 p31 hu p32)
   let p34:=fun hu=>k88 p33 hu
   k397 p25 p34 p17 p10 p4 p14 p6
  have k410:c 16 = 2 → c 45 ≠ 2 → c 39 ≠ 2 → c 26 ≠ 2 → c 12 ≠ 2 → c 31 ≠ 1 → c 53 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k392 a0 hu a5 a6)
   let p1:=fun hu=>k256 p0 hu
   let p2:=nn (fun hu=>k69 hu p1 a6)
   let p3:=fun hu=>k318 hu p2
   let p4:=nn (fun hu=>k60 p3 hu a1)
   let p5:=fun hu=>k316 p4 hu
   let p6:=nn (fun hu=>k382 a0 hu a4 p5)
   let p7:=fun hu=>k119 p6 hu
   let p8:=nn (fun hu=>k37 p7 hu a3)
   let p9:=fun hu=>k262 p8 hu
   let p10:=fun hu=>k118 hu a0
   let p11:=fun hu=>k111 p6 hu
   let p12:=fun hu=>k95 hu p2
   let p13:=fun hu=>k92 hu a0
   let p14:=nn (fun hu=>k4 p12 hu p13)
   let p15:=fun hu=>k88 p14 hu
   let p16:=nn (fun hu=>k13 p11 p15 hu)
   let p17:=fun hu=>k144 p16 hu
   let p18:=fun hu=>k364 hu p9 p7 p10 p17
   let p19:=nn (fun hu=>k14 p18 a7 hu)
   let p20:=fun hu=>k194 a0 hu
   let p21:=fun hu=>k191 a0 hu
   let p22:=fun hu=>k397 hu p15 p20 p7 p21 p10 a7
   let p23:=nn (fun hu=>k50 hu p22 a2)
   let p24:=fun hu=>k307 p23 hu
   let p25:=nn (fun hu=>k58 p24 p9 hu)
   k152 p19 p25
  have k411:c 39 ≠ 1 → c 6 ≠ 2 → c 14 ≠ 0 → c 42 ≠ 1 → c 39 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k50 hu a0 a4)
   let p1:=fun hu=>k304 p0 hu
   let p2:=nn (fun hu=>k55 p1 a3 hu)
   let p3:=fun hu=>k185 hu p2
   let p4:=nn (fun hu=>k20 a2 hu p3)
   let p5:=fun hu=>k128 hu p4
   let p6:=nn (fun hu=>k10 hu p5 a1)
   let p7:=fun hu=>k125 p6 hu
   let p8:=fun hu=>k134 hu p4
   let p9:=nn (fun hu=>k369 a4 a2 a0 hu p8)
   let p10:=fun hu=>k147 hu p9
   k14 p7 a5 p10
  have k412:c 9 = 2 → c 44 ≠ 1 → c 4 ≠ 0 → c 1 ≠ 0 → c 26 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k152 a0 hu
   let p1:=nn (fun hu=>k58 hu a1 p0)
   let p2:=fun hu=>k261 hu p1
   let p3:=nn (fun hu=>k37 p2 hu a4)
   let p4:=fun hu=>k259 p3 hu
   let p5:=fun hu=>k150 a0 hu
   let p6:=nn (fun hu=>k48 hu p4 p5)
   let p7:=fun hu=>k140 hu p6
   let p8:=fun hu=>k120 hu p3
   let p9:=nn (fun hu=>k6 a2 p8 hu)
   let p10:=fun hu=>k112 p9 hu
   let p11:=nn (fun hu=>k13 p7 hu p10)
   let p12:=fun hu=>k143 p11 hu
   let p13:=fun hu=>k154 a0 hu
   let p14:=nn (fun hu=>k66 hu p12 p13)
   let p15:=fun hu=>k279 hu p14
   let p16:=fun hu=>k88 hu p11
   let p17:=nn (fun hu=>k4 a3 p16 hu)
   let p18:=fun hu=>k94 p17 hu
   k42 p15 a5 p18
  have k413:c 25 = 1 → c 23 ≠ 0 → c 4 ≠ 0 → c 1 ≠ 0 → c 45 ≠ 2 → c 39 ≠ 2 → c 26 ≠ 2 → c 12 ≠ 2 → c 31 ≠ 1 → c 53 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k250 a0 hu
   let p1:=fun hu=>k256 a0 hu
   let p2:=nn (fun hu=>k69 hu p1 a9)
   let p3:=fun hu=>k318 hu p2
   let p4:=nn (fun hu=>k60 p3 hu a4)
   let p5:=fun hu=>k316 p4 hu
   let p6:=fun hu=>k383 hu a7 p5
   let p7:=nn (fun hu=>k33 a1 p6 hu)
   let p8:=fun hu=>k239 p7 hu
   let p9:=nn (fun hu=>k53 hu p0 p8)
   let p10:=fun hu=>k310 p9 hu
   let p11:=fun hu=>k343 hu
   let p12:=fun hu=>k205 hu p7
   let p13:=nn (fun hu=>k26 p11 hu p12)
   let p14:=fun hu=>k206 p13 hu
   let p15:=nn (fun hu=>k57 p10 p14 hu)
   let p16:=fun hu=>k132 hu p15
   let p17:=fun hu=>k180 hu p9
   let p18:=fun hu=>k253 a0 hu
   let p19:=nn (fun hu=>k411 hu p16 p17 p18 a5 a10)
   let p20:=fun hu=>k308 p19 hu
   let p21:=fun hu=>k412 hu p20 a2 a3 a6 a8
   let p22:=nn (fun hu=>k14 hu a10 p21)
   let p23:=fun hu=>k125 hu p22
   let p24:=nn (fun hu=>k10 p23 hu p16)
   let p25:=fun hu=>k146 p22 hu
   let p26:=fun hu=>k138 hu p19
   let p27:=fun hu=>k355 hu a5 p25 p26
   let p28:=nn (fun hu=>k20 p17 hu p27)
   k128 p24 p28
  have k414:c 39 = 1 → c 42 ≠ 2 → c 40 ≠ 2 → c 23 ≠ 0 → c 4 ≠ 0 → c 1 ≠ 0 → c 45 ≠ 2 → c 39 ≠ 2 → c 26 ≠ 2 → c 12 ≠ 2 → c 31 ≠ 1 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k343 hu
   let p1:=fun hu=>k305 a0 hu
   let p2:=nn (fun hu=>k55 hu p1 a1)
   let p3:=fun hu=>k312 p2 hu
   let p4:=nn (fun hu=>k60 p3 hu a6)
   let p5:=fun hu=>k316 p4 hu
   let p6:=fun hu=>k383 hu a9 p5
   let p7:=nn (fun hu=>k33 a3 p6 hu)
   let p8:=fun hu=>k205 hu p7
   let p9:=nn (fun hu=>k26 p0 hu p8)
   let p10:=fun hu=>k183 hu p2
   let p11:=fun hu=>k308 a0 hu
   let p12:=fun hu=>k412 hu p11 a4 a5 a8 a10
   let p13:=nn (fun hu=>k14 hu a11 p12)
   let p14:=fun hu=>k146 p13 hu
   let p15:=fun hu=>k138 hu a0
   let p16:=fun hu=>k355 hu a7 p14 p15
   let p17:=nn (fun hu=>k20 p10 hu p16)
   let p18:=fun hu=>k181 p17 hu
   let p19:=nn (fun hu=>k53 hu p18 a2)
   let p20:=fun hu=>k310 p19 hu
   let p21:=fun hu=>k125 hu p13
   let p22:=fun hu=>k128 hu p17
   let p23:=nn (fun hu=>k10 p21 p22 hu)
   let p24:=fun hu=>k132 p23 hu
   let p25:=nn (fun hu=>k57 p20 hu p24)
   k206 p9 p25
  have k415:c 54 = 1 → c 55 = 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k330 hu a0
   let p1:=fun hu=>k334 hu a2
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k243 hu p2
   let p4:=fun hu=>k248 hu a1
   let p5:=nn (fun hu=>k34 p3 hu p4)
   let p6:=fun hu=>k241 p5 hu
   let p7:=fun hu=>k303 hu a2
   let p8:=nn (fun hu=>k49 hu p6 p7)
   let p9:=fun hu=>k284 hu p8
   let p10:=fun hu=>k346 hu
   let p11:=fun hu=>k124 hu a1
   let p12:=nn (fun hu=>k9 hu p10 p11)
   let p13:=fun hu=>k98 hu p12
   let p14:=fun hu=>k103 hu p5
   let p15:=nn (fun hu=>k5 p13 p14 hu)
   let p16:=fun hu=>k107 p15 hu
   let p17:=nn (fun hu=>k43 p9 hu p16)
   let p18:=fun hu=>k195 hu p17
   let p19:=fun hu=>k282 p17 hu
   let p20:=fun hu=>k347 hu
   let p21:=fun hu=>k351 hu
   let p22:=fun hu=>k297 hu a1
   let p23:=nn (fun hu=>k46 hu p21 p22)
   let p24:=fun hu=>k274 hu p23
   let p25:=fun hu=>k277 hu a0
   let p26:=nn (fun hu=>k41 p24 p25 hu)
   let p27:=fun hu=>k158 hu p26
   let p28:=nn (fun hu=>k15 hu p20 p27)
   let p29:=fun hu=>k155 p28 hu
   let p30:=fun hu=>k80 hu p26
   let p31:=fun hu=>k379 hu p19 p29 p30
   let p32:=fun hu=>k348 hu
   let p33:=fun hu=>k101 p15 hu
   let p34:=nn (fun hu=>k21 hu p32 p33)
   let p35:=fun hu=>k187 p34 hu
   let p36:=fun hu=>k288 p17 hu
   let p37:=nn (fun hu=>k54 p35 p36 hu)
   let p38:=fun hu=>k300 hu p37
   let p39:=nn (fun hu=>k47 p31 hu p38)
   let p40:=fun hu=>k199 hu p39
   let p41:=fun hu=>k82 hu p39
   let p42:=nn (fun hu=>k2 hu p41 p30)
   let p43:=fun hu=>k84 p42 hu
   let p44:=fun hu=>k336 hu a0
   let p45:=nn (fun hu=>k65 p43 p44 hu)
   let p46:=fun hu=>k203 hu p45
   let p47:=nn (fun hu=>k24 hu p40 p46)
   let p48:=fun hu=>k160 hu p47
   let p49:=fun hu=>k164 hu p37
   let p50:=nn (fun hu=>k16 p48 hu p49)
   let p51:=nn (fun hu=>k409 hu p50 p18)
   let p52:=fun hu=>k236 p51 hu
   let p53:=fun hu=>k233 p51 hu
   let p54:=fun hu=>k230 p51 hu
   let p55:=fun hu=>k167 hu p51
   let p56:=fun hu=>k162 p50 hu
   let p57:=fun hu=>k145 hu p50
   let p58:=fun hu=>k388 hu p57 p18
   let p59:=fun hu=>k410 hu p52 p53 p54 p55 p56 p58 p57
   let p60:=nn (fun hu=>k22 hu p18 p59)
   let p61:=fun hu=>k192 p60 hu
   let p62:=fun hu=>k189 p60 hu
   let p63:=fun hu=>k116 hu p60
   let p64:=fun hu=>k90 hu p60
   let p65:=fun hu=>k413 hu p62 p63 p64 p52 p53 p54 p55 p56 p58 p57
   let p66:=nn (fun hu=>k35 p61 p65 hu)
   let p67:=fun hu=>k254 p66 hu
   let p68:=fun hu=>k251 p66 hu
   let p69:=fun hu=>k414 hu p67 p68 p62 p63 p64 p52 p53 p54 p55 p56 p57
   let p70:=nn (fun hu=>k50 hu p69 p53)
   let p71:=fun hu=>k304 p70 hu
   let p72:=nn (fun hu=>k55 p71 hu p67)
   let p73:=fun hu=>k184 hu p72
   let p74:=fun hu=>k343 hu
   let p75:=fun hu=>k313 p72 hu
   let p76:=nn (fun hu=>k60 hu p75 p52)
   let p77:=fun hu=>k315 p76 hu
   let p78:=fun hu=>k345 hu
   let p79:=fun hu=>k318 p76 hu
   let p80:=nn (fun hu=>k69 p79 hu p58)
   let p81:=fun hu=>k269 hu p80
   let p82:=nn (fun hu=>k39 p78 p81 hu)
   let p83:=fun hu=>k268 p82 hu
   let p84:=nn (fun hu=>k64 p77 hu p83)
   let p85:=fun hu=>k208 hu p84
   let p86:=nn (fun hu=>k26 p74 p85 hu)
   let p87:=fun hu=>k205 p86 hu
   let p88:=nn (fun hu=>k33 p62 hu p87)
   let p89:=fun hu=>k238 p88 hu
   let p90:=fun hu=>k360 hu p89 p87 p57
   let p91:=nn (fun hu=>k20 hu p73 p90)
   let p92:=nn (fun hu=>k53 hu p89 p68)
   k180 p91 p92
  have k416:c 16 = 0 → c 14 ≠ 1 → c 42 ≠ 0 → c 31 ≠ 1 → c 22 = 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=fun hu=>k343 hu
   let p2:=fun hu=>k192 a0 hu
   let p3:=fun hu=>k116 hu a0
   let p4:=fun hu=>k90 hu a0
   let p5:=fun hu=>k236 a4 hu
   let p6:=fun hu=>k233 a4 hu
   let p7:=fun hu=>k230 a4 hu
   let p8:=fun hu=>k167 hu a4
   let p9:=fun hu=>k23 a0 hu
   let p10:=fun hu=>k388 hu a5 p9
   let p11:=fun hu=>k413 hu p0 p3 p4 p5 p6 p7 p8 a3 p10 a5
   let p12:=nn (fun hu=>k35 p2 p11 hu)
   let p13:=fun hu=>k254 p12 hu
   let p14:=nn (fun hu=>k55 a2 hu p13)
   let p15:=fun hu=>k313 p14 hu
   let p16:=nn (fun hu=>k60 hu p15 p5)
   let p17:=fun hu=>k315 p16 hu
   let p18:=fun hu=>k345 hu
   let p19:=fun hu=>k318 p16 hu
   let p20:=nn (fun hu=>k69 p19 hu p10)
   let p21:=fun hu=>k269 hu p20
   let p22:=nn (fun hu=>k39 p18 p21 hu)
   let p23:=fun hu=>k268 p22 hu
   let p24:=nn (fun hu=>k64 p17 hu p23)
   let p25:=fun hu=>k208 hu p24
   let p26:=nn (fun hu=>k26 p1 p25 hu)
   let p27:=fun hu=>k205 p26 hu
   let p28:=nn (fun hu=>k33 p0 hu p27)
   let p29:=fun hu=>k238 p28 hu
   let p30:=fun hu=>k360 hu p29 p27 a5
   let p31:=nn (fun hu=>k20 hu a1 p30)
   let p32:=fun hu=>k251 p12 hu
   let p33:=nn (fun hu=>k53 hu p29 p32)
   k180 p31 p33
  have k417:c 48 = 1 → c 23 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k172 hu a0
   let p1:=nn (fun hu=>k18 hu p0 a2)
   let p2:=fun hu=>k168 p1 hu
   let p3:=fun hu=>k343 hu
   let p4:=fun hu=>k208 hu a0
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k205 p5 hu
   k33 p2 a1 p6
  have k418:c 53 = 0 → c 25 ≠ 1 → c 42 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k318 hu a0
   let p1:=nn (fun hu=>k60 p0 hu a3)
   let p2:=fun hu=>k313 hu p1
   let p3:=fun hu=>k255 hu a0
   let p4:=nn (fun hu=>k35 p3 a1 hu)
   let p5:=fun hu=>k254 p4 hu
   k55 a2 p2 p5
  have k419:c 48 ≠ 1 → c 4 ≠ 0 → c 1 ≠ 0 → c 16 ≠ 0 → c 42 ≠ 0 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k167 hu a5
   let p1:=fun hu=>k382 hu a1 p0 a0
   let p2:=nn (fun hu=>k22 a3 hu p1)
   let p3:=fun hu=>k193 p2 hu
   let p4:=fun hu=>k236 a5 hu
   let p5:=fun hu=>k418 hu p3 a4 p4
   let p6:=fun hu=>k91 hu p2
   let p7:=nn (fun hu=>k4 a2 p6 hu)
   let p8:=fun hu=>k97 p7 hu
   let p9:=nn (fun hu=>k69 p5 hu p8)
   let p10:=fun hu=>k319 hu p9
   let p11:=nn (fun hu=>k60 hu p10 p4)
   let p12:=fun hu=>k315 p11 hu
   let p13:=fun hu=>k345 hu
   let p14:=fun hu=>k269 hu p9
   let p15:=nn (fun hu=>k39 p13 p14 hu)
   let p16:=fun hu=>k268 p15 hu
   k64 p12 a0 p16
  have k420:c 48 = 1 → c 14 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 1 → c 22 = 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k233 a4 hu
   let p1:=nn (fun hu=>k50 hu a2 p0)
   let p2:=fun hu=>k304 p1 hu
   let p3:=fun hu=>k416 hu a1 p2 a3 a4 a5
   let p4:=fun hu=>k167 hu a4
   let p5:=nn (fun hu=>k417 a0 hu p4)
   let p6:=fun hu=>k190 hu p5
   let p7:=fun hu=>k236 a4 hu
   let p8:=fun hu=>k230 a4 hu
   let p9:=fun hu=>k345 hu
   let p10:=fun hu=>k267 hu a0
   let p11:=nn (fun hu=>k39 p9 p10 hu)
   let p12:=fun hu=>k270 p11 hu
   let p13:=fun hu=>k410 hu p7 p0 p8 p4 a3 p12 a5
   k22 p3 p6 p13
  have k421:c 53 = 1 → c 48 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k319 hu a0
   let p1:=nn (fun hu=>k60 hu p0 a2)
   let p2:=fun hu=>k315 p1 hu
   let p3:=fun hu=>k345 hu
   let p4:=fun hu=>k269 hu a0
   let p5:=nn (fun hu=>k39 p3 p4 hu)
   let p6:=fun hu=>k268 p5 hu
   k64 p2 a1 p6
  have k422:c 53 ≠ 2 → c 53 ≠ 1 → c 16 ≠ 0 → c 42 ≠ 0 → c 31 ≠ 1 → c 22 = 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k236 a5 hu
   let p1:=fun hu=>k233 a5 hu
   let p2:=fun hu=>k230 a5 hu
   let p3:=fun hu=>k167 hu a5
   let p4:=fun hu=>k410 hu p0 p1 p2 p3 a4 a0 a6
   let p5:=nn (fun hu=>k22 a2 hu p4)
   let p6:=nn (fun hu=>k69 hu a1 a0)
   let p7:=nn (fun hu=>k418 p6 hu a3 p0)
   k193 p5 p7
  have k423:c 4 = 0 → c 53 = 2 → c 44 ≠ 0 → c 26 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k8 a0 hu
   k386 a0 p0 a2 a3 a1 a4
  have k424:c 39 ≠ 1 → c 31 ≠ 1 → c 22 = 2 → c 9 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k233 a2 hu
   let p1:=nn (fun hu=>k50 hu a0 p0)
   let p2:=fun hu=>k137 hu p1
   let p3:=nn (fun hu=>k11 p2 hu a4)
   let p4:=fun hu=>k134 p3 hu
   let p5:=fun hu=>k420 hu p4 a0 a1 a2 a3
   let p6:=fun hu=>k236 a2 hu
   let p7:=fun hu=>k421 hu p5 p6
   let p8:=fun hu=>k304 p1 hu
   let p9:=fun hu=>k416 hu p4 p8 a1 a2 a3
   let p10:=nn (fun hu=>k422 hu p7 p9 p8 a1 a2 a3)
   let p11:=fun hu=>k307 p1 hu
   let p12:=fun hu=>k230 a2 hu
   let p13:=fun hu=>k423 hu p10 p11 p12 a3
   let p14:=nn (fun hu=>k419 p5 p13 hu p9 p8 a2)
   let p15:=fun hu=>k87 p14 hu
   let p16:=nn (fun hu=>k388 p10 a3 hu)
   let p17:=fun hu=>k117 hu p16
   let p18:=nn (fun hu=>k6 p13 p17 hu)
   let p19:=fun hu=>k112 p18 hu
   let p20:=nn (fun hu=>k13 p15 hu p19)
   let p21:=fun hu=>k141 p20 hu
   let p22:=fun hu=>k143 p20 hu
   let p23:=fun hu=>k93 p14 hu
   let p24:=nn (fun hu=>k42 p23 a1 hu)
   let p25:=fun hu=>k280 p24 hu
   let p26:=nn (fun hu=>k66 hu p22 p25)
   let p27:=fun hu=>k153 hu p26
   let p28:=nn (fun hu=>k14 p27 a3 hu)
   let p29:=fun hu=>k150 p28 hu
   let p30:=nn (fun hu=>k48 hu p21 p29)
   let p31:=fun hu=>k258 hu p30
   let p32:=fun hu=>k152 p28 hu
   let p33:=nn (fun hu=>k58 p11 hu p32)
   let p34:=fun hu=>k262 hu p33
   k37 p31 p34 p12
  have k425:c 53 = 2 → c 14 ≠ 0 → c 39 = 1 → c 31 ≠ 1 → c 26 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k138 hu a2
   let p1:=nn (fun hu=>k378 a5 p0 hu a0)
   let p2:=fun hu=>k91 hu p1
   let p3:=fun hu=>k97 hu a0
   let p4:=nn (fun hu=>k4 hu p2 p3)
   let p5:=fun hu=>k87 p4 hu
   let p6:=fun hu=>k193 p1 hu
   let p7:=fun hu=>k257 hu a0
   let p8:=nn (fun hu=>k35 hu p6 p7)
   let p9:=fun hu=>k252 p8 hu
   let p10:=fun hu=>k305 a2 hu
   let p11:=nn (fun hu=>k55 p9 p10 hu)
   let p12:=fun hu=>k185 hu p11
   let p13:=nn (fun hu=>k20 a1 hu p12)
   let p14:=fun hu=>k249 p8 hu
   let p15:=fun hu=>k181 p13 hu
   let p16:=nn (fun hu=>k53 p14 p15 hu)
   let p17:=fun hu=>k239 hu p16
   let p18:=fun hu=>k362 p13 hu p17
   let p19:=nn (fun hu=>k14 hu a5 p18)
   let p20:=fun hu=>k153 p19 hu
   let p21:=fun hu=>k93 p4 hu
   let p22:=nn (fun hu=>k42 p21 a3 hu)
   let p23:=fun hu=>k280 p22 hu
   let p24:=nn (fun hu=>k66 p20 hu p23)
   let p25:=fun hu=>k143 hu p24
   let p26:=fun hu=>k51 hu a2
   let p27:=nn (fun hu=>k395 p13 p10 p7 hu p26 p17 a5)
   let p28:=fun hu=>k59 hu p27
   let p29:=fun hu=>k423 hu a0 p28 a4 a5
   let p30:=fun hu=>k117 hu p1
   let p31:=nn (fun hu=>k6 p29 p30 hu)
   let p32:=fun hu=>k112 p31 hu
   k13 p5 p25 p32
  have k426:c 16 = 1 → c 42 ≠ 0 → c 53 ≠ 2 → c 31 ≠ 1 → c 22 = 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=fun hu=>k167 hu a4
   let p2:=fun hu=>k417 hu p0 p1
   let p3:=fun hu=>k236 a4 hu
   let p4:=fun hu=>k421 hu p2 p3
   let p5:=fun hu=>k23 hu a0
   k422 a2 p4 p5 a1 a3 a4 a5
  have k427:c 42 ≠ 0 → c 53 ≠ 2 → c 42 ≠ 1 → c 31 ≠ 1 → c 22 = 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k426 hu a0 a1 a3 a4 a5
   let p1:=fun hu=>k236 a4 hu
   let p2:=fun hu=>k233 a4 hu
   let p3:=fun hu=>k230 a4 hu
   let p4:=fun hu=>k167 hu a4
   let p5:=fun hu=>k410 hu p1 p2 p3 p4 a3 a1 a5
   let p6:=nn (fun hu=>k22 hu p0 p5)
   let p7:=fun hu=>k192 p6 hu
   let p8:=fun hu=>k189 p6 hu
   let p9:=fun hu=>k116 hu p6
   let p10:=fun hu=>k90 hu p6
   let p11:=fun hu=>k413 hu p8 p9 p10 p1 p2 p3 p4 a3 a1 a5
   let p12:=nn (fun hu=>k55 a0 a2 hu)
   let p13:=fun hu=>k254 hu p12
   k35 p7 p11 p13
  have k428:c 16 = 0 → c 53 ≠ 2 → c 39 = 1 → c 31 ≠ 1 → c 22 = 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k305 a2 hu
   let p1:=nn (fun hu=>k427 hu a1 p0 a3 a4 a5)
   let p2:=fun hu=>k56 p1 hu
   let p3:=fun hu=>k192 a0 hu
   let p4:=fun hu=>k189 a0 hu
   let p5:=fun hu=>k116 hu a0
   let p6:=fun hu=>k90 hu a0
   let p7:=fun hu=>k236 a4 hu
   let p8:=fun hu=>k52 a2 hu
   let p9:=fun hu=>k230 a4 hu
   let p10:=fun hu=>k167 hu a4
   let p11:=fun hu=>k413 hu p4 p5 p6 p7 p8 p9 p10 a3 a1 a5
   let p12:=nn (fun hu=>k35 p3 p11 hu)
   let p13:=fun hu=>k251 p12 hu
   k414 a2 p2 p13 p4 p5 p6 p7 p8 p9 p10 a3 a5
  have k429:c 4 ≠ 0 → c 14 ≠ 0 → c 39 = 1 → c 31 ≠ 1 → c 22 = 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k52 a2 hu
   let p1:=fun hu=>k308 a2 hu
   let p2:=fun hu=>k230 a4 hu
   let p3:=fun hu=>k425 hu a1 a2 a3 p2 a5
   let p4:=fun hu=>k305 a2 hu
   let p5:=nn (fun hu=>k427 hu p3 p4 a3 a4 a5)
   let p6:=fun hu=>k312 p5 hu
   let p7:=fun hu=>k236 a4 hu
   let p8:=nn (fun hu=>k60 p6 hu p7)
   let p9:=fun hu=>k319 p8 hu
   let p10:=nn (fun hu=>k69 hu p9 p3)
   let p11:=fun hu=>k95 hu p10
   let p12:=fun hu=>k412 hu p1 a0 p11 p2 a3
   let p13:=nn (fun hu=>k14 hu a5 p12)
   let p14:=fun hu=>k146 p13 hu
   let p15:=fun hu=>k138 hu a2
   let p16:=fun hu=>k355 hu p0 p14 p15
   let p17:=nn (fun hu=>k20 a1 hu p16)
   let p18:=fun hu=>k56 p5 hu
   let p19:=fun hu=>k252 hu p5
   let p20:=fun hu=>k428 hu p3 a2 a3 a4 a5
   let p21:=fun hu=>k167 hu a4
   let p22:=fun hu=>k410 hu p7 p0 p2 p21 a3 p3 a5
   let p23:=nn (fun hu=>k22 p20 hu p22)
   let p24:=fun hu=>k193 p23 hu
   let p25:=nn (fun hu=>k35 p19 p24 hu)
   let p26:=fun hu=>k251 p25 hu
   let p27:=nn (fun hu=>k414 a2 p18 p26 hu a0 p11 p7 p0 p2 p21 a3 a5)
   let p28:=fun hu=>k237 p27 hu
   let p29:=nn (fun hu=>k53 p28 hu p26)
   k181 p17 p29
  have k430:c 31 ≠ 1 → c 22 = 2 → c 9 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k343 hu
   let p1:=nn (fun hu=>k424 hu a0 a1 a2 a3)
   let p2:=fun hu=>k138 hu p1
   let p3:=nn (fun hu=>k11 hu p2 a3)
   let p4:=fun hu=>k133 p3 hu
   let p5:=fun hu=>k233 a1 hu
   let p6:=fun hu=>k230 a1 hu
   let p7:=fun hu=>k425 hu p4 p1 a0 p6 a2
   let p8:=fun hu=>k305 p1 hu
   let p9:=nn (fun hu=>k427 hu p7 p8 a0 a1 a2)
   let p10:=fun hu=>k312 p9 hu
   let p11:=fun hu=>k236 a1 hu
   let p12:=nn (fun hu=>k60 p10 hu p11)
   let p13:=fun hu=>k319 p12 hu
   let p14:=nn (fun hu=>k69 hu p13 p7)
   let p15:=fun hu=>k95 hu p14
   let p16:=fun hu=>k428 hu p7 p1 a0 a1 a2
   let p17:=fun hu=>k167 hu a1
   let p18:=fun hu=>k410 hu p11 p5 p6 p17 a0 p7 a2
   let p19:=nn (fun hu=>k22 p16 hu p18)
   let p20:=fun hu=>k91 hu p19
   let p21:=nn (fun hu=>k4 p15 p20 hu)
   let p22:=fun hu=>k94 p21 hu
   let p23:=nn (fun hu=>k42 hu a0 p22)
   let p24:=fun hu=>k279 p23 hu
   let p25:=nn (fun hu=>k429 hu p4 p1 a0 a1 a2)
   let p26:=fun hu=>k111 p25 hu
   let p27:=fun hu=>k89 p21 hu
   let p28:=nn (fun hu=>k13 p26 hu p27)
   let p29:=fun hu=>k143 p28 hu
   let p30:=nn (fun hu=>k66 p24 p29 hu)
   let p31:=fun hu=>k154 hu p30
   let p32:=nn (fun hu=>k14 hu a2 p31)
   let p33:=fun hu=>k146 p32 hu
   let p34:=fun hu=>k355 hu p5 p33 p2
   let p35:=nn (fun hu=>k20 p4 hu p34)
   let p36:=fun hu=>k181 p35 hu
   let p37:=fun hu=>k252 hu p9
   let p38:=fun hu=>k193 p19 hu
   let p39:=nn (fun hu=>k35 p37 p38 hu)
   let p40:=fun hu=>k251 p39 hu
   let p41:=nn (fun hu=>k53 hu p36 p40)
   let p42:=fun hu=>k310 p41 hu
   let p43:=fun hu=>k125 hu p32
   let p44:=fun hu=>k128 hu p35
   let p45:=nn (fun hu=>k10 p43 p44 hu)
   let p46:=fun hu=>k132 p45 hu
   let p47:=nn (fun hu=>k57 p42 hu p46)
   let p48:=fun hu=>k206 hu p47
   let p49:=fun hu=>k237 hu p41
   let p50:=fun hu=>k113 p25 hu
   let p51:=nn (fun hu=>k18 p50 hu p17)
   let p52:=fun hu=>k169 p51 hu
   let p53:=nn (fun hu=>k33 p49 p52 hu)
   let p54:=fun hu=>k205 hu p53
   k26 p0 p48 p54
  have k431:c 36 = 1 → c 41 ≠ 0 → c 34 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k294 hu a0
   let p1:=nn (fun hu=>k44 hu p0 a2)
   let p2:=fun hu=>k281 hu p1
   let p3:=fun hu=>k299 a0 hu
   let p4:=nn (fun hu=>k54 a1 p3 hu)
   let p5:=fun hu=>k289 hu p4
   k43 p2 a3 p5
  have k432:c 36 = 0 → c 21 ≠ 0 → c 34 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 hu a0
   let p1:=nn (fun hu=>k44 p0 hu a2)
   let p2:=fun hu=>k224 hu p1
   let p3:=fun hu=>k81 hu a0
   let p4:=nn (fun hu=>k2 p3 a3 hu)
   let p5:=fun hu=>k77 p4 hu
   k30 a1 p2 p5
  have k433:c 9 = 0 → c 40 ≠ 2 → c 14 ≠ 0 → c 7 ≠ 1 → c 39 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k343 hu
   let p1:=fun hu=>k146 a0 hu
   let p2:=fun hu=>k355 hu a4 p1 a3
   let p3:=nn (fun hu=>k20 a2 hu p2)
   let p4:=fun hu=>k181 p3 hu
   let p5:=nn (fun hu=>k53 hu p4 a1)
   let p6:=fun hu=>k310 p5 hu
   let p7:=fun hu=>k125 hu a0
   let p8:=fun hu=>k128 hu p3
   let p9:=nn (fun hu=>k10 p7 p8 hu)
   let p10:=fun hu=>k132 p9 hu
   let p11:=nn (fun hu=>k57 p6 hu p10)
   let p12:=fun hu=>k206 hu p11
   let p13:=fun hu=>k237 hu p5
   let p14:=nn (fun hu=>k33 p13 a5 hu)
   let p15:=fun hu=>k205 hu p14
   k26 p0 p12 p15
  have k434:c 53 = 0 → c 37 ≠ 1 → c 14 ≠ 0 → c 7 ≠ 1 → c 39 ≠ 2 → c 25 ≠ 1 → c 23 ≠ 1 → c 1 ≠ 1 → c 9 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k255 hu a0
   let p1:=nn (fun hu=>k35 p0 a5 hu)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k433 hu p2 a2 a3 a4 a6
   let p4:=nn (fun hu=>k14 p3 a8 hu)
   let p5:=fun hu=>k150 p4 hu
   let p6:=nn (fun hu=>k48 hu a1 p5)
   let p7:=fun hu=>k140 hu p6
   let p8:=fun hu=>k95 hu a0
   let p9:=nn (fun hu=>k4 p8 a7 hu)
   let p10:=fun hu=>k94 p9 hu
   let p11:=nn (fun hu=>k42 hu a9 p10)
   let p12:=fun hu=>k279 p11 hu
   let p13:=fun hu=>k154 p4 hu
   let p14:=nn (fun hu=>k66 p12 hu p13)
   let p15:=fun hu=>k143 hu p14
   let p16:=fun hu=>k89 p9 hu
   k13 p7 p15 p16
  have k435:c 39 = 1 → c 26 ≠ 2 → c 25 ≠ 1 → c 23 ≠ 1 → c 1 ≠ 1 → c 9 ≠ 1 → c 31 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k305 a0 hu
   let p1:=fun hu=>k232 hu a0
   let p2:=fun hu=>k430 a6 hu a5 a7
   let p3:=nn (fun hu=>k31 hu p1 p2)
   let p4:=fun hu=>k234 p3 hu
   let p5:=fun hu=>k228 p3 hu
   let p6:=nn (fun hu=>k37 p5 hu a1)
   let p7:=fun hu=>k259 p6 hu
   let p8:=fun hu=>k138 hu a0
   let p9:=nn (fun hu=>k11 hu p8 a7)
   let p10:=fun hu=>k133 p9 hu
   let p11:=fun hu=>k52 a0 hu
   let p12:=fun hu=>k434 hu p7 p10 p8 p11 a2 a3 a4 a5 a6
   let p13:=fun hu=>k425 hu p10 a0 a6 a1 a5
   let p14:=nn (fun hu=>k69 p12 hu p13)
   let p15:=fun hu=>k319 hu p14
   let p16:=nn (fun hu=>k60 p4 p15 hu)
   let p17:=fun hu=>k314 hu p16
   let p18:=nn (fun hu=>k55 hu p0 p17)
   let p19:=fun hu=>k252 hu p18
   let p20:=nn (fun hu=>k35 p19 a2 hu)
   let p21:=fun hu=>k251 p20 hu
   let p22:=fun hu=>k433 hu p21 p10 p8 p11 a3
   let p23:=nn (fun hu=>k14 p22 a5 hu)
   let p24:=fun hu=>k308 a0 hu
   let p25:=fun hu=>k345 hu
   let p26:=fun hu=>k269 hu p14
   let p27:=nn (fun hu=>k39 p25 p26 hu)
   let p28:=fun hu=>k266 p27 hu
   let p29:=nn (fun hu=>k42 hu a6 p28)
   let p30:=fun hu=>k93 hu p29
   let p31:=nn (fun hu=>k412 p23 p24 hu p30 a1 a6)
   let p32:=fun hu=>k111 p31 hu
   let p33:=fun hu=>k279 p29 hu
   let p34:=fun hu=>k154 p23 hu
   let p35:=nn (fun hu=>k66 p33 hu p34)
   let p36:=fun hu=>k143 hu p35
   let p37:=nn (fun hu=>k4 p30 a4 hu)
   let p38:=fun hu=>k89 p37 hu
   k13 p32 p36 p38
  have k436:c 22 = 1 → c 26 ≠ 2 → c 23 ≠ 1 → c 4 ≠ 1 → c 1 ≠ 1 → c 9 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=nn (fun hu=>k37 hu p0 a1)
   let p2:=fun hu=>k119 hu p1
   let p3:=nn (fun hu=>k6 p2 a3 hu)
   let p4:=fun hu=>k115 p3 hu
   let p5:=fun hu=>k417 hu a2 p4
   let p6:=nn (fun hu=>k401 a0 hu p4 p5)
   let p7:=fun hu=>k318 p6 hu
   let p8:=fun hu=>k61 p6 hu
   let p9:=fun hu=>k421 hu p5 p8
   let p10:=nn (fun hu=>k69 p7 p9 hu)
   let p11:=fun hu=>k97 hu p10
   let p12:=nn (fun hu=>k4 hu a4 p11)
   let p13:=fun hu=>k87 p12 hu
   let p14:=fun hu=>k112 p3 hu
   let p15:=nn (fun hu=>k13 p13 hu p14)
   let p16:=fun hu=>k143 p15 hu
   let p17:=fun hu=>k93 p12 hu
   let p18:=nn (fun hu=>k42 p17 a6 hu)
   let p19:=fun hu=>k280 p18 hu
   let p20:=nn (fun hu=>k66 hu p16 p19)
   let p21:=fun hu=>k153 hu p20
   let p22:=fun hu=>k258 p1 hu
   let p23:=fun hu=>k141 p15 hu
   let p24:=nn (fun hu=>k48 p22 p23 hu)
   let p25:=fun hu=>k150 hu p24
   k14 p21 a5 p25
  have k437:c 53 = 2 → c 42 ≠ 2 → c 45 ≠ 0 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 hu a0
   let p1:=nn (fun hu=>k35 hu a3 p0)
   let p2:=fun hu=>k252 p1 hu
   let p3:=fun hu=>k320 hu a0
   let p4:=nn (fun hu=>k60 a2 hu p3)
   let p5:=fun hu=>k313 hu p4
   k55 p2 p5 a1
  have k438:c 1 = 2 → c 8 ≠ 0 → c 50 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k94 a0 hu
   let p1:=nn (fun hu=>k42 hu a3 p0)
   let p2:=fun hu=>k279 p1 hu
   let p3:=fun hu=>k89 a0 hu
   let p4:=nn (fun hu=>k13 a1 hu p3)
   let p5:=fun hu=>k143 p4 hu
   k66 p2 p5 a2
  have k439:c 26 ≠ 2 → c 25 ≠ 1 → c 23 ≠ 1 → c 4 ≠ 1 → c 1 ≠ 1 → c 9 ≠ 1 → c 31 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k436 hu a0 a2 a3 a4 a5 a6
   let p2:=fun hu=>k430 a6 hu a5 a7
   let p3:=nn (fun hu=>k31 hu p1 p2)
   let p4:=fun hu=>k228 p3 hu
   let p5:=nn (fun hu=>k37 p4 hu a0)
   let p6:=fun hu=>k259 p5 hu
   let p7:=fun hu=>k262 p5 hu
   let p8:=fun hu=>k231 p3 hu
   let p9:=fun hu=>k435 hu a0 a1 a2 a4 a5 a6 a7
   let p10:=nn (fun hu=>k50 p8 p9 hu)
   let p11:=fun hu=>k309 p10 hu
   let p12:=nn (fun hu=>k58 hu p7 p11)
   let p13:=fun hu=>k151 hu p12
   let p14:=nn (fun hu=>k14 p13 a5 hu)
   let p15:=fun hu=>k150 p14 hu
   let p16:=nn (fun hu=>k48 hu p6 p15)
   let p17:=fun hu=>k140 hu p16
   let p18:=fun hu=>k154 p14 hu
   let p19:=fun hu=>k438 hu p17 p18 a6
   let p20:=nn (fun hu=>k4 hu a4 p19)
   let p21:=fun hu=>k95 p20 hu
   let p22:=fun hu=>k306 p10 hu
   let p23:=fun hu=>k234 p3 hu
   let p24:=fun hu=>k437 hu p22 p23 a1
   let p25:=nn (fun hu=>k69 p21 hu p24)
   let p26:=fun hu=>k269 hu p25
   let p27:=fun hu=>k93 p20 hu
   let p28:=nn (fun hu=>k42 p27 a6 hu)
   let p29:=fun hu=>k266 hu p28
   k39 p0 p26 p29
  have k440:c 45 ≠ 0 → c 53 = 2 → c 9 = 2 → c 25 ≠ 1 → c 22 ≠ 2 → c 9 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k320 hu a1
   let p1:=nn (fun hu=>k60 a0 hu p0)
   let p2:=fun hu=>k235 hu p1
   let p3:=nn (fun hu=>k31 hu p2 a4)
   let p4:=fun hu=>k231 p3 hu
   let p5:=nn (fun hu=>k437 a1 hu a0 a3)
   let p6:=fun hu=>k306 hu p5
   let p7:=nn (fun hu=>k50 p4 hu p6)
   let p8:=fun hu=>k138 hu p7
   let p9:=nn (fun hu=>k11 hu p8 a6)
   let p10:=fun hu=>k133 p9 hu
   let p11:=fun hu=>k185 hu p5
   let p12:=nn (fun hu=>k20 p10 hu p11)
   let p13:=fun hu=>k257 hu a1
   let p14:=nn (fun hu=>k35 hu a3 p13)
   let p15:=fun hu=>k249 p14 hu
   let p16:=nn (fun hu=>k366 hu p7 a2 a5 p13)
   let p17:=fun hu=>k239 p16 hu
   let p18:=nn (fun hu=>k53 p15 hu p17)
   k181 p12 p18
  have k441:c 9 = 2 → c 12 ≠ 0 → c 8 ≠ 0 → c 25 ≠ 1 → c 1 ≠ 1 → c 9 ≠ 1 → c 31 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=fun hu=>k438 hu a2 p0 a6
   let p2:=nn (fun hu=>k4 hu a4 p1)
   let p3:=fun hu=>k95 p2 hu
   let p4:=fun hu=>k345 hu
   let p5:=fun hu=>k93 p2 hu
   let p6:=nn (fun hu=>k42 p5 a6 hu)
   let p7:=fun hu=>k266 hu p6
   let p8:=nn (fun hu=>k39 p4 hu p7)
   let p9:=fun hu=>k269 p8 hu
   let p10:=nn (fun hu=>k69 p3 p9 hu)
   let p11:=fun hu=>k430 a6 hu a5 a7
   let p12:=nn (fun hu=>k440 hu p10 a0 a3 p11 a5 a7)
   let p13:=fun hu=>k234 hu p12
   let p14:=nn (fun hu=>k31 p13 hu p11)
   let p15:=fun hu=>k166 hu p14
   let p16:=fun hu=>k315 p12 hu
   let p17:=fun hu=>k267 p8 hu
   let p18:=nn (fun hu=>k64 p16 p17 hu)
   let p19:=fun hu=>k173 hu p18
   k18 a1 p15 p19
  have k442:c 45 = 0 → c 48 ≠ 1 → c 12 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 hu a0
   let p1:=nn (fun hu=>k31 p0 hu a3)
   let p2:=fun hu=>k166 hu p1
   let p3:=fun hu=>k315 a0 hu
   let p4:=nn (fun hu=>k64 p3 a1 hu)
   let p5:=fun hu=>k173 hu p4
   k18 a2 p2 p5
  have k443:c 9 ≠ 1 → c 11 = 1 → c 7 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k162 a1 hu
   let p2:=fun hu=>k430 p1 hu a0 a2
   let p3:=nn (fun hu=>k409 p2 a1 hu)
   let p4:=fun hu=>k91 hu p3
   let p5:=fun hu=>k117 hu p3
   let p6:=fun hu=>k193 p3 hu
   let p7:=fun hu=>k190 p3 hu
   let p8:=nn (fun hu=>k439 hu p6 p7 p5 p4 a0 p1 a2)
   let p9:=fun hu=>k121 hu p8
   let p10:=nn (fun hu=>k6 hu p5 p9)
   let p11:=fun hu=>k111 p10 hu
   let p12:=fun hu=>k113 p10 hu
   let p13:=fun hu=>k441 hu p12 p11 p6 p4 a0 p1 a2
   let p14:=nn (fun hu=>k14 hu a0 p13)
   let p15:=fun hu=>k149 p14 hu
   let p16:=fun hu=>k260 p8 hu
   let p17:=nn (fun hu=>k48 p15 hu p16)
   let p18:=fun hu=>k141 hu p17
   let p19:=nn (fun hu=>k13 p11 p18 hu)
   let p20:=fun hu=>k89 hu p19
   let p21:=nn (fun hu=>k4 hu p4 p20)
   let p22:=fun hu=>k93 p21 hu
   let p23:=nn (fun hu=>k42 p22 p1 hu)
   let p24:=fun hu=>k266 hu p23
   let p25:=nn (fun hu=>k39 p0 hu p24)
   let p26:=fun hu=>k267 p25 hu
   let p27:=fun hu=>k442 hu p26 p12 p2
   let p28:=fun hu=>k95 p21 hu
   let p29:=fun hu=>k269 p25 hu
   let p30:=nn (fun hu=>k69 p28 p29 hu)
   let p31:=fun hu=>k320 hu p30
   let p32:=nn (fun hu=>k60 p27 hu p31)
   let p33:=fun hu=>k235 hu p32
   let p34:=nn (fun hu=>k31 hu p33 p2)
   let p35:=fun hu=>k151 p14 hu
   let p36:=fun hu=>k263 p8 hu
   let p37:=nn (fun hu=>k58 p35 hu p36)
   let p38:=fun hu=>k308 hu p37
   let p39:=nn (fun hu=>k437 p30 hu p27 p6)
   let p40:=fun hu=>k306 hu p39
   let p41:=nn (fun hu=>k50 hu p38 p40)
   k231 p34 p41
  have k444:c 11 = 1 → c 7 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k145 hu a0
   k443 p0 a0 a1
  have k445:c 55 = 2 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k352 hu
   let p1:=fun hu=>k349 hu
   let p2:=fun hu=>k222 hu a1
   let p3:=nn (fun hu=>k29 hu p1 p2)
   let p4:=fun hu=>k210 hu p3
   let p5:=fun hu=>k415 hu a0 a1
   let p6:=fun hu=>k342 hu a0
   let p7:=nn (fun hu=>k70 hu p5 p6)
   let p8:=fun hu=>k329 hu p7
   let p9:=fun hu=>k334 hu a1
   let p10:=nn (fun hu=>k63 p8 hu p9)
   let p11:=fun hu=>k244 hu p10
   let p12:=fun hu=>k248 hu a0
   let p13:=nn (fun hu=>k34 hu p11 p12)
   let p14:=fun hu=>k240 p13 hu
   let p15:=fun hu=>k303 hu a1
   let p16:=nn (fun hu=>k49 p14 hu p15)
   let p17:=fun hu=>k216 hu p16
   let p18:=nn (fun hu=>k27 p4 p17 hu)
   let p19:=fun hu=>k219 p18 hu
   let p20:=nn (fun hu=>k67 hu p0 p19)
   let p21:=fun hu=>k226 hu p20
   let p22:=fun hu=>k214 p18 hu
   let p23:=fun hu=>k335 hu p7
   let p24:=fun hu=>k353 hu
   let p25:=fun hu=>k339 hu a1
   let p26:=nn (fun hu=>k68 hu p24 p25)
   let p27:=fun hu=>k327 hu p26
   let p28:=fun hu=>k322 hu p10
   let p29:=nn (fun hu=>k62 p27 p28 hu)
   let p30:=fun hu=>k326 p29 hu
   let p31:=nn (fun hu=>k65 p23 hu p30)
   let p32:=fun hu=>k85 hu p31
   let p33:=fun hu=>k432 hu p21 p22 p32
   let p34:=fun hu=>k136 hu p18
   let p35:=fun hu=>k444 hu p34
   let p36:=fun hu=>k350 hu
   let p37:=fun hu=>k273 hu p29
   let p38:=nn (fun hu=>k40 hu p36 p37)
   let p39:=fun hu=>k196 hu p38
   let p40:=fun hu=>k202 hu p31
   let p41:=nn (fun hu=>k24 p39 p40 hu)
   let p42:=fun hu=>k161 hu p41
   let p43:=nn (fun hu=>k16 hu p35 p42)
   let p44:=fun hu=>k163 p43 hu
   let p45:=fun hu=>k285 hu p16
   let p46:=fun hu=>k431 hu p44 p22 p45
   let p47:=fun hu=>k200 p41 hu
   k47 p33 p46 p47
  have k446:c 36 = 1 → c 17 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k353 hu
   let p1:=fun hu=>k339 hu a2
   let p2:=nn (fun hu=>k68 hu p0 p1)
   let p3:=fun hu=>k327 hu p2
   let p4:=fun hu=>k199 hu a0
   let p5:=nn (fun hu=>k24 hu p4 a1)
   let p6:=fun hu=>k196 p5 hu
   let p7:=fun hu=>k350 hu
   let p8:=nn (fun hu=>k40 p6 p7 hu)
   let p9:=fun hu=>k273 p8 hu
   let p10:=nn (fun hu=>k62 p3 hu p9)
   let p11:=fun hu=>k322 p10 hu
   let p12:=fun hu=>k334 hu a2
   let p13:=nn (fun hu=>k63 hu p11 p12)
   let p14:=fun hu=>k329 p13 hu
   let p15:=fun hu=>k201 p5 hu
   let p16:=fun hu=>k325 p10 hu
   let p17:=nn (fun hu=>k65 p15 p16 hu)
   let p18:=fun hu=>k337 p17 hu
   let p19:=nn (fun hu=>k70 p14 hu p18)
   let p20:=fun hu=>k341 p19 hu
   let p21:=fun hu=>k445 hu a2
   let p22:=nn (fun hu=>k72 hu p20 p21)
   let p23:=fun hu=>k296 hu p22
   let p24:=fun hu=>k351 hu
   let p25:=fun hu=>k82 hu a0
   let p26:=fun hu=>k86 hu p17
   let p27:=nn (fun hu=>k2 hu p25 p26)
   let p28:=fun hu=>k78 p27 hu
   let p29:=fun hu=>k277 hu p19
   let p30:=nn (fun hu=>k41 p28 p29 hu)
   let p31:=fun hu=>k275 p30 hu
   k46 p23 p24 p31
  have k447:c 54 = 1 → c 30 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k341 a0 hu
   let p1:=nn (fun hu=>k72 hu p0 a2)
   let p2:=fun hu=>k296 hu p1
   let p3:=fun hu=>k351 hu
   let p4:=fun hu=>k277 hu a0
   let p5:=nn (fun hu=>k41 a1 p4 hu)
   let p6:=fun hu=>k275 p5 hu
   k46 p2 p3 p6
  have k448:c 46 = 2 → c 49 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k273 hu a0
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k196 hu p2
   let p4:=fun hu=>k326 a0 hu
   let p5:=nn (fun hu=>k65 a1 hu p4)
   let p6:=fun hu=>k202 hu p5
   k24 p3 p6 a2
  have k449:c 0 = 0 → c 17 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k353 hu
   let p1:=fun hu=>k339 hu a2
   let p2:=nn (fun hu=>k68 hu p0 p1)
   let p3:=fun hu=>k327 hu p2
   let p4:=fun hu=>k84 a0 hu
   let p5:=fun hu=>k448 hu p4 a1
   let p6:=nn (fun hu=>k62 p3 hu p5)
   let p7:=fun hu=>k322 p6 hu
   let p8:=fun hu=>k334 hu a2
   let p9:=nn (fun hu=>k63 hu p7 p8)
   let p10:=fun hu=>k329 p9 hu
   let p11:=fun hu=>k78 a0 hu
   let p12:=fun hu=>k445 hu a2
   let p13:=fun hu=>k447 hu p11 p12
   let p14:=fun hu=>k325 p6 hu
   let p15:=nn (fun hu=>k65 p4 p14 hu)
   let p16:=fun hu=>k337 p15 hu
   k70 p10 p13 p16
  have k450:c 49 = 2 → c 0 ≠ 0 → c 21 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k353 hu
   let p1:=fun hu=>k339 hu a3
   let p2:=nn (fun hu=>k68 hu p0 p1)
   let p3:=fun hu=>k327 hu p2
   let p4:=fun hu=>k326 hu a0
   let p5:=nn (fun hu=>k62 p3 hu p4)
   let p6:=fun hu=>k322 p5 hu
   let p7:=fun hu=>k334 hu a3
   let p8:=nn (fun hu=>k63 hu p6 p7)
   let p9:=fun hu=>k329 p8 hu
   let p10:=fun hu=>k347 hu
   let p11:=fun hu=>k86 hu a0
   let p12:=nn (fun hu=>k2 a1 hu p11)
   let p13:=fun hu=>k76 p12 hu
   let p14:=nn (fun hu=>k30 a2 p13 hu)
   let p15:=fun hu=>k156 hu p14
   let p16:=nn (fun hu=>k15 hu p10 p15)
   let p17:=fun hu=>k157 p16 hu
   let p18:=fun hu=>k445 hu a3
   let p19:=fun hu=>k447 hu p17 p18
   let p20:=fun hu=>k337 a0 hu
   k70 p9 p19 p20
  have k451:c 0 ≠ 1 → c 0 ≠ 0 → c 36 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k2 a1 a0 hu)
   let p1:=fun hu=>k83 p0 hu
   let p2:=nn (fun hu=>k47 hu a2 p1)
   let p3:=fun hu=>k352 hu
   let p4:=fun hu=>k219 a3 hu
   let p5:=nn (fun hu=>k67 hu p3 p4)
   let p6:=fun hu=>k226 hu p5
   let p7:=fun hu=>k214 a3 hu
   k432 p2 p6 p7 a0
  have k452:c 17 ≠ 2 → c 19 = 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k352 hu
   let p2:=fun hu=>k219 a1 hu
   let p3:=nn (fun hu=>k67 hu p1 p2)
   let p4:=fun hu=>k226 hu p3
   let p5:=fun hu=>k449 hu a0 a2
   let p6:=fun hu=>k446 hu a0 a2
   let p7:=nn (fun hu=>k451 hu p5 p6 a1)
   let p8:=fun hu=>k76 p7 hu
   let p9:=nn (fun hu=>k30 p4 p8 hu)
   let p10:=fun hu=>k156 hu p9
   let p11:=nn (fun hu=>k15 hu p0 p10)
   let p12:=fun hu=>k157 p11 hu
   let p13:=fun hu=>k79 p7 hu
   let p14:=nn (fun hu=>k41 p12 p13 hu)
   let p15:=fun hu=>k85 p7 hu
   let p16:=fun hu=>k450 hu p5 p4 a2
   let p17:=nn (fun hu=>k65 hu p15 p16)
   let p18:=fun hu=>k335 p17 hu
   let p19:=fun hu=>k445 hu a2
   let p20:=fun hu=>k447 hu p12 p19
   let p21:=nn (fun hu=>k70 p18 p20 hu)
   k278 p14 p21
  have k453:c 0 = 1 → c 49 ≠ 2 → c 21 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k76 a0 hu
   let p2:=nn (fun hu=>k30 a2 p1 hu)
   let p3:=fun hu=>k156 hu p2
   let p4:=nn (fun hu=>k15 hu p0 p3)
   let p5:=fun hu=>k157 p4 hu
   let p6:=fun hu=>k79 a0 hu
   let p7:=nn (fun hu=>k41 p5 p6 hu)
   let p8:=fun hu=>k85 a0 hu
   let p9:=nn (fun hu=>k65 hu p8 a1)
   let p10:=fun hu=>k335 p9 hu
   let p11:=fun hu=>k447 hu p5 a3
   let p12:=nn (fun hu=>k70 p10 p11 hu)
   k278 p7 p12
  have k454:c 36 = 1 → c 41 ≠ 0 → c 34 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k348 hu
   let p2:=fun hu=>k299 a0 hu
   let p3:=nn (fun hu=>k54 a1 p2 hu)
   let p4:=fun hu=>k188 hu p3
   let p5:=nn (fun hu=>k21 hu p1 p4)
   let p6:=fun hu=>k100 hu p5
   let p7:=nn (fun hu=>k431 a0 a1 a2 hu)
   let p8:=fun hu=>k106 hu p7
   let p9:=nn (fun hu=>k5 p6 p8 hu)
   let p10:=fun hu=>k99 p9 hu
   let p11:=nn (fun hu=>k9 hu p0 p10)
   let p12:=fun hu=>k123 p11 hu
   let p13:=fun hu=>k285 p7 hu
   let p14:=fun hu=>k303 hu a3
   let p15:=nn (fun hu=>k49 hu p13 p14)
   let p16:=fun hu=>k240 hu p15
   let p17:=fun hu=>k104 p9 hu
   let p18:=nn (fun hu=>k34 p16 hu p17)
   let p19:=fun hu=>k247 p18 hu
   let p20:=fun hu=>k445 hu a3
   k72 p12 p19 p20
  have k455:c 19 = 2 → c 11 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k352 hu
   let p1:=fun hu=>k219 a0 hu
   let p2:=nn (fun hu=>k67 hu p0 p1)
   let p3:=fun hu=>k226 hu p2
   let p4:=fun hu=>k214 a0 hu
   let p5:=nn (fun hu=>k452 hu a0 a2)
   let p6:=fun hu=>k203 p5 hu
   let p7:=fun hu=>k445 hu a2
   let p8:=fun hu=>k453 hu p6 p3 p7
   let p9:=fun hu=>k432 hu p3 p4 p8
   let p10:=fun hu=>k161 hu p5
   let p11:=nn (fun hu=>k16 hu a1 p10)
   let p12:=fun hu=>k163 p11 hu
   let p13:=fun hu=>k454 hu p12 p4 a2
   let p14:=fun hu=>k200 p5 hu
   k47 p9 p13 p14
  have k456:c 36 = 2 → c 0 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k200 hu a0
   let p1:=fun hu=>k449 hu p0 a2
   let p2:=fun hu=>k83 hu a0
   k2 p1 a1 p2
  have k457:c 2 = 2 → c 24 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k99 a0 hu
   let p2:=nn (fun hu=>k9 hu p0 p1)
   let p3:=fun hu=>k123 p2 hu
   let p4:=fun hu=>k104 a0 hu
   let p5:=nn (fun hu=>k34 a1 hu p4)
   let p6:=fun hu=>k247 p5 hu
   k72 p3 p6 a2
  have k458:c 36 = 0 → c 41 ≠ 2 → c 32 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k298 a0 hu
   let p1:=nn (fun hu=>k54 p0 hu a1)
   let p2:=fun hu=>k288 hu p1
   let p3:=fun hu=>k293 hu a0
   let p4:=nn (fun hu=>k44 p3 a3 hu)
   let p5:=fun hu=>k283 hu p4
   k43 a2 p2 p5
  have k459:c 41 ≠ 2 → c 36 ≠ 2 → c 11 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k222 hu a3
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k455 hu a2 a3
   let p5:=nn (fun hu=>k27 p3 hu p4)
   let p6:=fun hu=>k216 p5 hu
   let p7:=fun hu=>k303 hu a3
   let p8:=nn (fun hu=>k49 hu p6 p7)
   let p9:=fun hu=>k284 hu p8
   let p10:=fun hu=>k213 p5 hu
   let p11:=fun hu=>k458 hu a0 p9 p10
   let p12:=nn (fun hu=>k47 p11 hu a1)
   let p13:=fun hu=>k299 p12 hu
   let p14:=nn (fun hu=>k54 hu p13 a0)
   let p15:=fun hu=>k163 hu p14
   let p16:=nn (fun hu=>k446 p12 hu a3)
   let p17:=fun hu=>k161 hu p16
   k16 p15 a2 p17
  have k460:c 41 = 2 → c 2 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k348 hu
   let p1:=fun hu=>k188 hu a0
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k100 hu p2
   let p4:=fun hu=>k289 hu a0
   let p5:=nn (fun hu=>k43 a2 hu p4)
   let p6:=fun hu=>k106 hu p5
   k5 p3 p6 a1
  have k461:c 11 ≠ 1 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k222 hu a1
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k455 hu a0 a1
   let p5:=nn (fun hu=>k27 p3 hu p4)
   let p6:=fun hu=>k216 p5 hu
   let p7:=fun hu=>k303 hu a1
   let p8:=nn (fun hu=>k49 hu p6 p7)
   let p9:=fun hu=>k240 hu p8
   let p10:=fun hu=>k445 hu a1
   let p11:=fun hu=>k457 hu p9 p10
   let p12:=fun hu=>k284 hu p8
   let p13:=fun hu=>k460 hu p11 p12
   let p14:=nn (fun hu=>k459 p13 hu a0 a1)
   let p15:=nn (fun hu=>k456 p14 hu a1)
   let p16:=fun hu=>k200 hu p14
   let p17:=fun hu=>k449 hu p16 a1
   let p18:=fun hu=>k213 p5 hu
   let p19:=fun hu=>k295 hu p14
   let p20:=nn (fun hu=>k44 hu p18 p19)
   let p21:=fun hu=>k223 hu p20
   let p22:=fun hu=>k450 hu p17 p21 a1
   k453 p15 p22 p21 p10
  have k462:c 16 ≠ 1 → c 11 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k409 hu a1 a0)
   let p1:=fun hu=>k236 p0 hu
   let p2:=fun hu=>k162 a1 hu
   let p3:=fun hu=>k145 hu a1
   let p4:=nn (fun hu=>k430 p2 p0 p3 hu)
   let p5:=fun hu=>k139 p4 hu
   let p6:=fun hu=>k230 p0 hu
   let p7:=fun hu=>k167 hu p0
   let p8:=fun hu=>k388 hu p3 a0
   let p9:=fun hu=>k410 hu p1 p5 p6 p7 p2 p8 p3
   let p10:=nn (fun hu=>k22 hu a0 p9)
   let p11:=fun hu=>k428 p10 p8 hu p2 p0 p3
   let p12:=nn (fun hu=>k50 hu p11 p5)
   let p13:=fun hu=>k304 p12 hu
   let p14:=nn (fun hu=>k416 p10 hu p13 p2 p0 p3)
   let p15:=nn (fun hu=>k427 p13 p8 hu p2 p0 p3)
   k184 p14 p15
  have k463:c 42 = 0 → c 4 ≠ 0 → c 22 = 2 → c 11 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k304 hu a0
   let p1:=fun hu=>k183 hu a0
   let p2:=fun hu=>k162 a3 hu
   let p3:=fun hu=>k145 hu a3
   let p4:=fun hu=>k429 a1 p1 hu p2 a2 p3
   let p5:=fun hu=>k233 a2 hu
   k50 p0 p4 p5
  have k464:c 4 ≠ 0 → c 22 = 2 → c 11 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k462 hu a2)
   let p1:=fun hu=>k190 p0 hu
   let p2:=fun hu=>k167 hu a1
   let p3:=fun hu=>k417 hu p1 p2
   let p4:=fun hu=>k23 hu p0
   let p5:=fun hu=>k463 hu a0 a1 a2
   let p6:=nn (fun hu=>k419 p3 a0 hu p4 p5 a1)
   let p7:=fun hu=>k87 p6 hu
   let p8:=fun hu=>k117 hu p0
   let p9:=nn (fun hu=>k6 a0 p8 hu)
   let p10:=fun hu=>k112 p9 hu
   let p11:=nn (fun hu=>k13 p7 hu p10)
   let p12:=fun hu=>k141 p11 hu
   let p13:=fun hu=>k143 p11 hu
   let p14:=fun hu=>k93 p6 hu
   let p15:=fun hu=>k162 a2 hu
   let p16:=nn (fun hu=>k42 p14 p15 hu)
   let p17:=fun hu=>k280 p16 hu
   let p18:=nn (fun hu=>k66 hu p13 p17)
   let p19:=fun hu=>k153 hu p18
   let p20:=fun hu=>k145 hu a2
   let p21:=nn (fun hu=>k14 p19 p20 hu)
   let p22:=fun hu=>k150 p21 hu
   let p23:=nn (fun hu=>k48 hu p12 p22)
   let p24:=fun hu=>k258 hu p23
   let p25:=fun hu=>k230 a1 hu
   let p26:=nn (fun hu=>k37 p24 hu p25)
   let p27:=fun hu=>k262 p26 hu
   let p28:=fun hu=>k152 p21 hu
   let p29:=nn (fun hu=>k58 hu p27 p28)
   let p30:=fun hu=>k307 hu p29
   let p31:=fun hu=>k233 a1 hu
   let p32:=nn (fun hu=>k50 p30 hu p31)
   let p33:=fun hu=>k178 hu p32
   let p34:=fun hu=>k147 p21 hu
   let p35:=nn (fun hu=>k19 hu p33 p34)
   let p36:=fun hu=>k236 a1 hu
   let p37:=fun hu=>k421 hu p3 p36
   let p38:=nn (fun hu=>k422 hu p37 p4 p5 p15 a1 p20)
   let p39:=nn (fun hu=>k425 p38 hu p32 p15 p25 p20)
   k174 p35 p39
  have k465:c 53 = 2 → c 22 = 2 → c 11 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k464 hu a1 a2)
   let p1:=fun hu=>k8 p0 hu
   let p2:=fun hu=>k230 a1 hu
   let p3:=fun hu=>k145 hu a2
   let p4:=nn (fun hu=>k386 p0 p1 hu p2 a0 p3)
   let p5:=fun hu=>k307 hu p4
   let p6:=fun hu=>k233 a1 hu
   let p7:=nn (fun hu=>k50 p5 hu p6)
   let p8:=fun hu=>k178 hu p7
   let p9:=fun hu=>k151 hu p4
   let p10:=nn (fun hu=>k14 p9 p3 hu)
   let p11:=fun hu=>k147 p10 hu
   let p12:=nn (fun hu=>k19 hu p8 p11)
   let p13:=fun hu=>k162 a2 hu
   let p14:=nn (fun hu=>k425 a0 hu p7 p13 p2 p3)
   k174 p12 p14
  have k466:c 22 = 2 → c 11 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k462 hu a1)
   let p1:=fun hu=>k190 p0 hu
   let p2:=fun hu=>k167 hu a0
   let p3:=fun hu=>k417 hu p1 p2
   let p4:=fun hu=>k236 a0 hu
   let p5:=fun hu=>k421 hu p3 p4
   let p6:=fun hu=>k465 hu a0 a1
   let p7:=nn (fun hu=>k69 hu p5 p6)
   let p8:=nn (fun hu=>k464 hu a0 a1)
   let p9:=fun hu=>k119 p8 hu
   let p10:=fun hu=>k230 a0 hu
   let p11:=nn (fun hu=>k37 p9 hu p10)
   let p12:=fun hu=>k259 p11 hu
   let p13:=fun hu=>k23 hu p0
   let p14:=fun hu=>k162 a1 hu
   let p15:=fun hu=>k145 hu a1
   let p16:=nn (fun hu=>k422 p6 p5 p13 hu p14 a0 p15)
   let p17:=fun hu=>k183 hu p16
   let p18:=nn (fun hu=>k430 p14 a0 p15 hu)
   let p19:=fun hu=>k12 hu p18
   let p20:=fun hu=>k233 a0 hu
   let p21:=fun hu=>k193 p0 hu
   let p22:=fun hu=>k91 hu p0
   k434 p7 p12 p17 p19 p20 p21 p1 p22 p15 p14
  have k467:c 26 ≠ 2 → c 14 ≠ 0 → c 53 ≠ 2 → c 4 = 0 → c 11 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k444 a4 hu)
   let p1:=fun hu=>k135 p0 hu
   let p2:=nn (fun hu=>k20 a1 hu p1)
   let p3:=fun hu=>k184 p2 hu
   let p4:=fun hu=>k119 a3 hu
   let p5:=nn (fun hu=>k37 p4 hu a0)
   let p6:=fun hu=>k229 hu p5
   let p7:=fun hu=>k466 hu a4
   let p8:=nn (fun hu=>k31 hu p6 p7)
   let p9:=fun hu=>k234 p8 hu
   let p10:=fun hu=>k259 p5 hu
   let p11:=fun hu=>k12 hu p0
   let p12:=fun hu=>k139 p0 hu
   let p13:=nn (fun hu=>k462 hu a4)
   let p14:=fun hu=>k193 p13 hu
   let p15:=fun hu=>k190 p13 hu
   let p16:=fun hu=>k91 hu p13
   let p17:=fun hu=>k145 hu a4
   let p18:=fun hu=>k162 a4 hu
   let p19:=fun hu=>k434 hu p10 a1 p11 p12 p14 p15 p16 p17 p18
   let p20:=nn (fun hu=>k69 p19 hu a2)
   let p21:=fun hu=>k319 hu p20
   let p22:=nn (fun hu=>k60 p9 p21 hu)
   let p23:=fun hu=>k314 hu p22
   let p24:=nn (fun hu=>k55 hu p3 p23)
   let p25:=fun hu=>k252 hu p24
   let p26:=nn (fun hu=>k35 p25 p14 hu)
   let p27:=fun hu=>k251 p26 hu
   let p28:=fun hu=>k433 hu p27 a1 p11 p12 p15
   let p29:=nn (fun hu=>k14 p28 p17 hu)
   let p30:=fun hu=>k345 hu
   let p31:=fun hu=>k269 hu p20
   let p32:=nn (fun hu=>k39 p30 p31 hu)
   let p33:=fun hu=>k266 p32 hu
   let p34:=nn (fun hu=>k42 hu p18 p33)
   let p35:=fun hu=>k93 hu p34
   let p36:=nn (fun hu=>k4 p35 p16 hu)
   let p37:=fun hu=>k111 a3 hu
   let p38:=nn (fun hu=>k438 p36 p37 hu p18)
   k154 p29 p38
  have k468:c 1 = 0 → c 53 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k95 a0 hu
   let p2:=nn (fun hu=>k69 p1 hu a1)
   let p3:=fun hu=>k269 hu p2
   let p4:=fun hu=>k93 a0 hu
   let p5:=nn (fun hu=>k42 p4 a2 hu)
   let p6:=fun hu=>k266 hu p5
   k39 p0 p3 p6
  have k469:c 53 ≠ 2 → c 4 = 0 → c 11 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k145 hu a2
   let p1:=fun hu=>k162 a2 hu
   let p2:=fun hu=>k468 hu a0 p1
   let p3:=nn (fun hu=>k462 hu a2)
   let p4:=fun hu=>k91 hu p3
   let p5:=nn (fun hu=>k4 p2 p4 hu)
   let p6:=fun hu=>k111 a1 hu
   let p7:=nn (fun hu=>k438 p5 p6 hu p1)
   let p8:=fun hu=>k154 hu p7
   let p9:=nn (fun hu=>k14 hu p0 p8)
   let p10:=fun hu=>k149 p9 hu
   let p11:=fun hu=>k89 p5 hu
   let p12:=nn (fun hu=>k13 p6 hu p11)
   let p13:=fun hu=>k141 p12 hu
   let p14:=nn (fun hu=>k48 p10 p13 hu)
   let p15:=fun hu=>k260 hu p14
   let p16:=fun hu=>k190 p3 hu
   let p17:=fun hu=>k7 a1 hu
   let p18:=fun hu=>k436 hu p15 p16 p17 p4 p0 p1
   let p19:=fun hu=>k466 hu a2
   let p20:=nn (fun hu=>k31 hu p18 p19)
   let p21:=fun hu=>k234 p20 hu
   let p22:=nn (fun hu=>k467 p15 hu a0 a1 a2)
   let p23:=fun hu=>k183 p22 hu
   let p24:=fun hu=>k231 p20 hu
   let p25:=nn (fun hu=>k444 a2 hu)
   let p26:=fun hu=>k139 p25 hu
   let p27:=nn (fun hu=>k50 p24 hu p26)
   let p28:=fun hu=>k305 p27 hu
   let p29:=nn (fun hu=>k55 p23 p28 hu)
   let p30:=fun hu=>k314 p29 hu
   let p31:=nn (fun hu=>k60 p21 hu p30)
   let p32:=fun hu=>k193 p3 hu
   let p33:=fun hu=>k418 hu p32 p23 p30
   let p34:=nn (fun hu=>k69 p33 hu a0)
   k319 p31 p34
  have k470:c 4 = 0 → c 11 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k345 hu
   let p1:=nn (fun hu=>k469 hu a0 a1)
   let p2:=fun hu=>k270 hu p1
   let p3:=nn (fun hu=>k39 p0 hu p2)
   let p4:=fun hu=>k267 p3 hu
   let p5:=fun hu=>k113 a0 hu
   let p6:=fun hu=>k466 hu a1
   let p7:=fun hu=>k442 hu p4 p5 p6
   let p8:=fun hu=>k320 hu p1
   let p9:=nn (fun hu=>k60 p7 hu p8)
   let p10:=fun hu=>k235 hu p9
   let p11:=nn (fun hu=>k31 hu p10 p6)
   let p12:=fun hu=>k231 p11 hu
   let p13:=nn (fun hu=>k444 a1 hu)
   let p14:=fun hu=>k139 p13 hu
   let p15:=nn (fun hu=>k50 p12 hu p14)
   let p16:=fun hu=>k178 hu p15
   let p17:=fun hu=>k308 p15 hu
   let p18:=fun hu=>k119 a0 hu
   let p19:=fun hu=>k8 a0 hu
   let p20:=nn (fun hu=>k462 hu a1)
   let p21:=fun hu=>k91 hu p20
   let p22:=fun hu=>k97 hu p1
   let p23:=nn (fun hu=>k4 hu p21 p22)
   let p24:=fun hu=>k93 p23 hu
   let p25:=fun hu=>k162 a1 hu
   let p26:=nn (fun hu=>k42 p24 p25 hu)
   let p27:=fun hu=>k280 p26 hu
   let p28:=fun hu=>k364 hu p17 p18 p19 p27
   let p29:=fun hu=>k145 hu a1
   let p30:=nn (fun hu=>k14 p28 p29 hu)
   let p31:=fun hu=>k147 p30 hu
   let p32:=nn (fun hu=>k19 hu p16 p31)
   let p33:=fun hu=>k174 p32 hu
   let p34:=fun hu=>k135 p13 hu
   let p35:=nn (fun hu=>k20 p33 hu p34)
   let p36:=fun hu=>k193 p20 hu
   let p37:=fun hu=>k257 hu p1
   let p38:=nn (fun hu=>k35 hu p36 p37)
   let p39:=fun hu=>k249 p38 hu
   let p40:=nn (fun hu=>k366 hu p15 p30 p29 p37)
   let p41:=fun hu=>k239 p40 hu
   let p42:=nn (fun hu=>k53 p39 hu p41)
   k181 p35 p42
  have k471:c 53 = 2 → c 11 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k470 hu a1
   let p1:=fun hu=>k145 hu a1
   let p2:=nn (fun hu=>k388 a0 p1 hu)
   let p3:=fun hu=>k117 hu p2
   let p4:=nn (fun hu=>k6 p0 p3 hu)
   let p5:=fun hu=>k121 p4 hu
   let p6:=fun hu=>k190 p2 hu
   let p7:=fun hu=>k91 hu p2
   let p8:=fun hu=>k162 a1 hu
   let p9:=fun hu=>k436 hu p5 p6 p3 p7 p1 p8
   let p10:=fun hu=>k466 hu a1
   let p11:=nn (fun hu=>k31 hu p9 p10)
   let p12:=fun hu=>k231 p11 hu
   let p13:=nn (fun hu=>k444 a1 hu)
   let p14:=fun hu=>k139 p13 hu
   let p15:=nn (fun hu=>k50 p12 hu p14)
   let p16:=nn (fun hu=>k425 a0 hu p15 p8 p5 p1)
   let p17:=fun hu=>k174 hu p16
   let p18:=fun hu=>k178 hu p15
   let p19:=fun hu=>k97 hu a0
   let p20:=nn (fun hu=>k4 hu p7 p19)
   let p21:=fun hu=>k87 p20 hu
   let p22:=fun hu=>k112 p4 hu
   let p23:=nn (fun hu=>k13 p21 hu p22)
   let p24:=fun hu=>k143 p23 hu
   let p25:=fun hu=>k93 p20 hu
   let p26:=nn (fun hu=>k42 p25 p8 hu)
   let p27:=fun hu=>k280 p26 hu
   let p28:=nn (fun hu=>k66 hu p24 p27)
   let p29:=fun hu=>k153 hu p28
   let p30:=nn (fun hu=>k14 p29 p1 hu)
   let p31:=fun hu=>k147 p30 hu
   k19 p17 p18 p31
  have k472:c 42 ≠ 0 → c 11 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k462 hu a1)
   let p1:=fun hu=>k193 p0 hu
   let p2:=fun hu=>k470 hu a1
   let p3:=fun hu=>k117 hu p0
   let p4:=nn (fun hu=>k6 p2 p3 hu)
   let p5:=fun hu=>k121 p4 hu
   let p6:=fun hu=>k190 p0 hu
   let p7:=fun hu=>k91 hu p0
   let p8:=fun hu=>k145 hu a1
   let p9:=fun hu=>k162 a1 hu
   let p10:=fun hu=>k436 hu p5 p6 p3 p7 p8 p9
   let p11:=fun hu=>k466 hu a1
   let p12:=nn (fun hu=>k31 hu p10 p11)
   let p13:=fun hu=>k231 p12 hu
   let p14:=nn (fun hu=>k444 a1 hu)
   let p15:=fun hu=>k139 p14 hu
   let p16:=nn (fun hu=>k50 p13 hu p15)
   let p17:=fun hu=>k305 p16 hu
   let p18:=nn (fun hu=>k55 a0 p17 hu)
   let p19:=fun hu=>k314 p18 hu
   let p20:=fun hu=>k418 hu p1 a0 p19
   let p21:=fun hu=>k115 p4 hu
   let p22:=fun hu=>k417 hu p6 p21
   let p23:=fun hu=>k421 hu p22 p19
   let p24:=fun hu=>k471 hu a1
   k69 p20 p23 p24
  have k473:c 11 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k472 hu a0)
   let p1:=fun hu=>k252 hu p0
   let p2:=nn (fun hu=>k462 hu a0)
   let p3:=fun hu=>k193 p2 hu
   let p4:=nn (fun hu=>k35 p1 p3 hu)
   let p5:=fun hu=>k251 p4 hu
   let p6:=fun hu=>k183 hu p0
   let p7:=nn (fun hu=>k444 a0 hu)
   let p8:=fun hu=>k12 hu p7
   let p9:=fun hu=>k139 p7 hu
   let p10:=fun hu=>k190 p2 hu
   let p11:=fun hu=>k433 hu p5 p6 p8 p9 p10
   let p12:=fun hu=>k145 hu a0
   let p13:=fun hu=>k304 hu p0
   let p14:=nn (fun hu=>k50 p13 hu p9)
   let p15:=fun hu=>k308 p14 hu
   let p16:=fun hu=>k470 hu a0
   let p17:=fun hu=>k471 hu a0
   let p18:=fun hu=>k162 a0 hu
   let p19:=fun hu=>k468 hu p17 p18
   let p20:=fun hu=>k117 hu p2
   let p21:=nn (fun hu=>k6 p16 p20 hu)
   let p22:=fun hu=>k121 p21 hu
   let p23:=fun hu=>k412 hu p15 p16 p19 p22 p18
   k14 p11 p12 p23
  have k474:c 56 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k461 hu a0)
   k473 p0
  have k475:c 55 = 2 → c 24 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k124 hu a0
   let p2:=nn (fun hu=>k9 hu p0 p1)
   let p3:=fun hu=>k98 hu p2
   let p4:=fun hu=>k248 hu a0
   let p5:=nn (fun hu=>k34 a1 hu p4)
   let p6:=fun hu=>k103 hu p5
   k5 p3 p6 a2
  have k476:c 36 = 0 → c 36 ≠ 1 → c 41 ≠ 2 → c 38 ≠ 2 → c 2 ≠ 2 → c 19 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k349 hu
   let p1:=nn (fun hu=>k458 a0 a2 a6 hu)
   let p2:=fun hu=>k213 hu p1
   let p3:=nn (fun hu=>k27 a5 p2 hu)
   let p4:=fun hu=>k211 p3 hu
   let p5:=nn (fun hu=>k29 hu p0 p4)
   let p6:=fun hu=>k221 p5 hu
   let p7:=fun hu=>k474 hu
   let p8:=nn (fun hu=>k74 p6 hu p7)
   let p9:=fun hu=>k302 hu p8
   let p10:=nn (fun hu=>k49 hu p9 a3)
   let p11:=fun hu=>k240 hu p10
   let p12:=fun hu=>k351 hu
   let p13:=fun hu=>k347 hu
   let p14:=fun hu=>k352 hu
   let p15:=fun hu=>k219 p3 hu
   let p16:=nn (fun hu=>k67 hu p14 p15)
   let p17:=fun hu=>k226 hu p16
   let p18:=fun hu=>k224 hu p1
   let p19:=nn (fun hu=>k30 p17 p18 hu)
   let p20:=fun hu=>k156 hu p19
   let p21:=nn (fun hu=>k15 hu p13 p20)
   let p22:=fun hu=>k157 p21 hu
   let p23:=fun hu=>k81 hu a0
   let p24:=nn (fun hu=>k451 hu p23 a1 p3)
   let p25:=fun hu=>k79 p24 hu
   let p26:=nn (fun hu=>k41 p22 p25 hu)
   let p27:=fun hu=>k275 p26 hu
   let p28:=nn (fun hu=>k46 hu p12 p27)
   let p29:=fun hu=>k296 p28 hu
   let p30:=fun hu=>k475 hu p11 a4
   let p31:=nn (fun hu=>k72 p29 hu p30)
   let p32:=fun hu=>k247 hu p31
   let p33:=fun hu=>k447 hu p22 p30
   let p34:=fun hu=>k278 p26 hu
   let p35:=nn (fun hu=>k70 hu p33 p34)
   let p36:=fun hu=>k329 hu p35
   let p37:=fun hu=>k333 hu p8
   let p38:=nn (fun hu=>k63 p36 p37 hu)
   let p39:=fun hu=>k245 hu p38
   k34 p11 p32 p39
  have k477:c 38 = 0 → c 55 ≠ 0 → c 54 ≠ 2 → c 30 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k240 hu a0
   let p1:=fun hu=>k475 hu p0 a4
   let p2:=nn (fun hu=>k72 a1 hu p1)
   let p3:=fun hu=>k341 hu p2
   let p4:=nn (fun hu=>k70 hu p3 a2)
   let p5:=fun hu=>k329 hu p4
   let p6:=fun hu=>k301 a0 hu
   let p7:=fun hu=>k474 hu
   let p8:=nn (fun hu=>k74 p6 hu p7)
   let p9:=fun hu=>k333 hu p8
   let p10:=fun hu=>k247 hu p2
   let p11:=nn (fun hu=>k34 p0 p10 hu)
   let p12:=fun hu=>k245 p11 hu
   k63 p5 p9 p12
  have k478:c 38 = 1 → c 19 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k302 a0 hu
   let p1:=fun hu=>k474 hu
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k221 hu p2
   let p4:=fun hu=>k349 hu
   let p5:=fun hu=>k216 hu a0
   let p6:=nn (fun hu=>k27 a1 p5 hu)
   let p7:=fun hu=>k211 p6 hu
   k29 p3 p4 p7
  have k479:c 21 ≠ 0 → c 0 = 1 → c 38 = 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k76 a1 hu
   let p2:=nn (fun hu=>k30 a0 p1 hu)
   let p3:=fun hu=>k156 hu p2
   let p4:=nn (fun hu=>k15 hu p0 p3)
   let p5:=fun hu=>k157 p4 hu
   let p6:=fun hu=>k240 hu a2
   let p7:=fun hu=>k475 hu p6 a3
   let p8:=fun hu=>k447 hu p5 p7
   let p9:=nn (fun hu=>k453 a1 hu a0 p7)
   let p10:=fun hu=>k337 p9 hu
   let p11:=nn (fun hu=>k70 hu p8 p10)
   let p12:=nn (fun hu=>k477 a2 hu p10 p5 a3)
   k340 p11 p12
  have k480:c 21 = 0 → c 34 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=nn (fun hu=>k44 p0 hu a1)
   let p2:=fun hu=>k213 hu p1
   let p3:=fun hu=>k226 a0 hu
   let p4:=fun hu=>k352 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k219 hu p5
   k27 a2 p2 p6
  have k481:c 32 ≠ 1 → c 19 ≠ 0 → c 11 = 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k43 a3 a0 hu)
   let p1:=fun hu=>k283 p0 hu
   let p2:=fun hu=>k480 hu p1 a1
   let p3:=fun hu=>k478 hu a1
   let p4:=fun hu=>k286 p0 hu
   let p5:=nn (fun hu=>k49 hu p3 p4)
   let p6:=fun hu=>k107 hu p0
   let p7:=fun hu=>k479 p2 hu p5 p6
   let p8:=fun hu=>k163 a2 hu
   let p9:=fun hu=>k431 hu p8 p1 a0
   let p10:=fun hu=>k289 p0 hu
   let p11:=fun hu=>k476 hu p9 p10 p4 p6 a1 a3
   let p12:=nn (fun hu=>k47 p11 p9 hu)
   let p13:=fun hu=>k83 hu p12
   let p14:=nn (fun hu=>k2 hu p7 p13)
   let p15:=fun hu=>k78 p14 hu
   let p16:=fun hu=>k240 hu p5
   let p17:=fun hu=>k475 hu p16 p6
   let p18:=fun hu=>k447 hu p15 p17
   let p19:=fun hu=>k84 p14 hu
   let p20:=fun hu=>k160 a2 hu
   let p21:=fun hu=>k200 hu p12
   let p22:=nn (fun hu=>k24 p20 hu p21)
   let p23:=fun hu=>k202 p22 hu
   let p24:=nn (fun hu=>k65 p19 p23 hu)
   let p25:=fun hu=>k337 p24 hu
   let p26:=nn (fun hu=>k70 hu p18 p25)
   let p27:=nn (fun hu=>k477 p5 hu p25 p15 p6)
   k340 p26 p27
  have k482:c 54 = 0 → c 17 = 2 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k197 a1 hu
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k272 p2 hu
   let p4:=fun hu=>k335 hu a0
   let p5:=fun hu=>k203 a1 hu
   let p6:=nn (fun hu=>k65 p4 hu p5)
   let p7:=fun hu=>k325 hu p6
   let p8:=fun hu=>k329 hu a0
   let p9:=nn (fun hu=>k63 p8 a2 hu)
   let p10:=fun hu=>k323 hu p9
   k62 p3 p7 p10
  have k483:c 17 = 2 → c 0 ≠ 1 → c 30 ≠ 0 → c 47 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k482 hu a0 a3
   let p1:=nn (fun hu=>k70 p0 hu a4)
   let p2:=fun hu=>k336 hu p1
   let p3:=fun hu=>k203 a0 hu
   let p4:=nn (fun hu=>k65 hu p2 p3)
   let p5:=fun hu=>k84 hu p4
   let p6:=fun hu=>k277 hu p1
   let p7:=nn (fun hu=>k41 a2 p6 hu)
   let p8:=fun hu=>k80 hu p7
   k2 p5 a1 p8
  have k484:c 0 = 2 → c 49 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k351 hu
   let p1:=fun hu=>k297 hu a2
   let p2:=nn (fun hu=>k46 hu p0 p1)
   let p3:=fun hu=>k274 hu p2
   let p4:=fun hu=>k80 a0 hu
   let p5:=nn (fun hu=>k41 p3 hu p4)
   let p6:=fun hu=>k86 a0 hu
   let p7:=nn (fun hu=>k65 hu a1 p6)
   let p8:=fun hu=>k335 p7 hu
   let p9:=fun hu=>k342 hu a2
   let p10:=nn (fun hu=>k70 p8 hu p9)
   k277 p5 p10
  have k485:c 0 ≠ 1 → c 47 ≠ 1 → c 55 = 2 → c 36 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k351 hu
   let p1:=fun hu=>k297 hu a2
   let p2:=nn (fun hu=>k46 hu p0 p1)
   let p3:=fun hu=>k274 hu p2
   let p4:=fun hu=>k342 hu a2
   let p5:=fun hu=>k483 hu a0 p3 a1 p4
   let p6:=nn (fun hu=>k24 a4 hu p5)
   let p7:=fun hu=>k202 p6 hu
   let p8:=fun hu=>k484 hu p7 a2
   let p9:=nn (fun hu=>k2 hu a0 p8)
   let p10:=fun hu=>k199 p6 hu
   let p11:=nn (fun hu=>k47 hu p10 a3)
   k81 p9 p11
  have k486:c 24 ≠ 0 → c 2 = 2 → c 36 ≠ 2 → c 34 ≠ 1 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k351 hu
   let p2:=nn (fun hu=>k457 a1 a0 hu)
   let p3:=fun hu=>k297 hu p2
   let p4:=nn (fun hu=>k46 hu p1 p3)
   let p5:=fun hu=>k274 hu p4
   let p6:=fun hu=>k104 a1 hu
   let p7:=nn (fun hu=>k34 a0 hu p6)
   let p8:=fun hu=>k244 p7 hu
   let p9:=nn (fun hu=>k485 hu p8 p2 a2 a4)
   let p10:=fun hu=>k79 p9 hu
   let p11:=nn (fun hu=>k41 p5 p10 hu)
   let p12:=fun hu=>k158 hu p11
   let p13:=nn (fun hu=>k15 hu p0 p12)
   let p14:=fun hu=>k82 p9 hu
   let p15:=nn (fun hu=>k47 hu p14 a2)
   let p16:=fun hu=>k3 p9 hu
   let p17:=nn (fun hu=>k379 p15 a3 hu p16)
   k155 p13 p17
  have k487:c 36 = 0 → c 0 ≠ 2 → c 30 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k379 a0 a3 hu a1)
   let p1:=fun hu=>k155 hu p0
   let p2:=fun hu=>k347 hu
   let p3:=nn (fun hu=>k15 p1 p2 hu)
   let p4:=fun hu=>k81 hu a0
   let p5:=nn (fun hu=>k2 p4 hu a1)
   let p6:=fun hu=>k79 p5 hu
   let p7:=nn (fun hu=>k41 a2 p6 hu)
   k158 p3 p7
  have k488:c 36 = 1 → c 55 = 2 → c 36 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k199 hu a0
   let p2:=nn (fun hu=>k24 a3 p1 hu)
   let p3:=fun hu=>k197 p2 hu
   let p4:=nn (fun hu=>k40 hu p0 p3)
   let p5:=fun hu=>k272 p4 hu
   let p6:=fun hu=>k82 hu a0
   let p7:=nn (fun hu=>k485 p6 hu a1 a2 a3)
   let p8:=fun hu=>k322 hu p7
   let p9:=nn (fun hu=>k62 p5 p8 hu)
   let p10:=fun hu=>k333 p7 hu
   let p11:=fun hu=>k445 a1 hu
   let p12:=nn (fun hu=>k74 hu p10 p11)
   let p13:=fun hu=>k338 hu p12
   let p14:=fun hu=>k353 hu
   let p15:=nn (fun hu=>k68 p13 p14 hu)
   k328 p9 p15
  have k489:c 55 = 2 → c 36 ≠ 2 → c 34 ≠ 1 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k488 hu a0 a1 a3
   let p2:=nn (fun hu=>k47 hu p1 a1)
   let p3:=fun hu=>k351 hu
   let p4:=fun hu=>k297 hu a0
   let p5:=nn (fun hu=>k46 hu p3 p4)
   let p6:=fun hu=>k274 hu p5
   let p7:=nn (fun hu=>k487 p2 hu p6 a2)
   let p8:=nn (fun hu=>k484 p7 hu a0)
   let p9:=fun hu=>k202 hu p8
   let p10:=nn (fun hu=>k24 a3 p9 hu)
   let p11:=fun hu=>k197 p10 hu
   let p12:=nn (fun hu=>k40 hu p0 p11)
   let p13:=fun hu=>k272 p12 hu
   let p14:=fun hu=>k3 hu p7
   let p15:=nn (fun hu=>k485 p14 hu a0 a1 a3)
   let p16:=fun hu=>k322 hu p15
   let p17:=fun hu=>k333 p15 hu
   let p18:=fun hu=>k445 a0 hu
   let p19:=nn (fun hu=>k74 hu p17 p18)
   let p20:=fun hu=>k338 hu p19
   let p21:=fun hu=>k353 hu
   let p22:=nn (fun hu=>k68 p20 p21 hu)
   let p23:=fun hu=>k328 hu p22
   k62 p13 p16 p23
  have k490:c 46 = 0 → c 49 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k324 a0 hu
   let p1:=nn (fun hu=>k65 p0 hu a1)
   let p2:=fun hu=>k202 hu p1
   let p3:=fun hu=>k272 hu a0
   let p4:=fun hu=>k350 hu
   let p5:=nn (fun hu=>k40 p3 p4 hu)
   let p6:=fun hu=>k197 hu p5
   k24 a2 p2 p6
  have k491:c 47 ≠ 1 → c 17 = 2 → c 54 ≠ 1 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k482 hu a1 a0
   let p1:=nn (fun hu=>k63 a3 a0 hu)
   let p2:=fun hu=>k331 p1 hu
   k70 p0 a2 p2
  have k492:c 47 = 1 → c 46 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k333 a0 hu
   let p1:=fun hu=>k474 hu
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k338 hu p2
   let p4:=fun hu=>k353 hu
   let p5:=fun hu=>k322 hu a0
   let p6:=nn (fun hu=>k62 a1 p5 hu)
   let p7:=fun hu=>k328 p6 hu
   k68 p3 p4 p7
  have k493:c 49 ≠ 2 → c 54 ≠ 1 → c 47 ≠ 0 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k490 hu a0 a3
   let p1:=fun hu=>k492 hu p0
   let p2:=nn (fun hu=>k63 a2 p1 hu)
   let p3:=fun hu=>k331 p2 hu
   let p4:=nn (fun hu=>k70 hu a1 p3)
   let p5:=fun hu=>k335 hu p4
   let p6:=fun hu=>k491 p1 hu a1 a2
   let p7:=nn (fun hu=>k24 a3 hu p6)
   let p8:=fun hu=>k202 p7 hu
   k65 p5 p8 a0
  have k494:c 32 = 1 → c 11 = 0 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k163 a1 hu
   let p1:=fun hu=>k288 a0 hu
   let p2:=nn (fun hu=>k54 p0 p1 hu)
   let p3:=nn (fun hu=>k460 p2 hu a2)
   let p4:=fun hu=>k300 hu p2
   let p5:=fun hu=>k282 a0 hu
   let p6:=fun hu=>k160 a1 hu
   let p7:=nn (fun hu=>k486 hu p3 p4 p5 p6)
   let p8:=fun hu=>k246 p7 hu
   let p9:=fun hu=>k489 hu p4 p5 p6
   let p10:=nn (fun hu=>k72 p8 hu p9)
   let p11:=fun hu=>k341 hu p10
   let p12:=fun hu=>k243 p7 hu
   let p13:=nn (fun hu=>k493 hu p11 p12 p6)
   let p14:=fun hu=>k86 hu p13
   let p15:=fun hu=>k337 p13 hu
   let p16:=nn (fun hu=>k70 hu p11 p15)
   let p17:=fun hu=>k276 hu p16
   let p18:=fun hu=>k487 hu p14 p17 p5
   let p19:=fun hu=>k203 hu p13
   let p20:=nn (fun hu=>k24 p6 hu p19)
   let p21:=fun hu=>k199 p20 hu
   k47 p18 p21 p4
  have k495:c 54 ≠ 1 → c 30 ≠ 2 → c 47 ≠ 0 → c 0 ≠ 0 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k493 hu a0 a2 a4)
   let p1:=fun hu=>k337 p0 hu
   let p2:=nn (fun hu=>k70 hu a0 p1)
   let p3:=fun hu=>k276 hu p2
   let p4:=fun hu=>k86 hu p0
   let p5:=nn (fun hu=>k2 a3 hu p4)
   let p6:=fun hu=>k79 p5 hu
   k41 p3 p6 a1
  have k496:c 11 = 0 → c 32 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k494 hu a0 a1
   let p1:=nn (fun hu=>k481 p0 hu a0 a1)
   let p2:=fun hu=>k215 p1 hu
   let p3:=nn (fun hu=>k43 a1 p0 hu)
   let p4:=fun hu=>k286 p3 hu
   let p5:=nn (fun hu=>k49 p2 hu p4)
   let p6:=fun hu=>k241 hu p5
   let p7:=fun hu=>k302 p5 hu
   let p8:=fun hu=>k17 a0 hu
   let p9:=fun hu=>k461 p8 hu
   let p10:=nn (fun hu=>k74 hu p7 p9)
   let p11:=fun hu=>k332 hu p10
   let p12:=fun hu=>k212 p1 hu
   let p13:=fun hu=>k283 p3 hu
   let p14:=nn (fun hu=>k44 p12 hu p13)
   let p15:=fun hu=>k224 hu p14
   let p16:=fun hu=>k218 p1 hu
   let p17:=fun hu=>k352 hu
   let p18:=nn (fun hu=>k67 p16 p17 hu)
   let p19:=fun hu=>k227 hu p18
   let p20:=nn (fun hu=>k30 hu p15 p19)
   let p21:=fun hu=>k155 hu p20
   let p22:=fun hu=>k347 hu
   let p23:=nn (fun hu=>k15 p21 p22 hu)
   let p24:=fun hu=>k158 p23 hu
   let p25:=fun hu=>k75 hu p20
   let p26:=fun hu=>k160 a0 hu
   let p27:=nn (fun hu=>k495 hu p24 p11 p25 p26)
   let p28:=fun hu=>k330 hu p27
   let p29:=nn (fun hu=>k63 p11 p28 hu)
   let p30:=fun hu=>k245 hu p29
   let p31:=nn (fun hu=>k34 hu p6 p30)
   let p32:=fun hu=>k246 p31 hu
   let p33:=fun hu=>k341 p27 hu
   let p34:=fun hu=>k277 hu p27
   let p35:=nn (fun hu=>k41 hu p34 p24)
   let p36:=fun hu=>k274 p35 hu
   let p37:=fun hu=>k351 hu
   let p38:=nn (fun hu=>k46 p36 p37 hu)
   let p39:=fun hu=>k297 p38 hu
   k72 p32 p33 p39
  have k497:c 34 ≠ 1 → c 30 = 0 → c 36 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k496 hu a3
   let p1:=fun hu=>k473 hu
   let p2:=nn (fun hu=>k16 p0 p1 hu)
   let p3:=fun hu=>k164 p2 hu
   let p4:=fun hu=>k458 hu p3 a3 a0
   let p5:=nn (fun hu=>k47 p4 a2 hu)
   let p6:=fun hu=>k295 hu p5
   let p7:=nn (fun hu=>k44 hu a0 p6)
   let p8:=fun hu=>k223 hu p7
   let p9:=fun hu=>k78 hu a1
   let p10:=fun hu=>k83 hu p5
   let p11:=nn (fun hu=>k2 p9 hu p10)
   let p12:=fun hu=>k76 p11 hu
   let p13:=fun hu=>k157 hu a1
   let p14:=fun hu=>k347 hu
   let p15:=nn (fun hu=>k15 p13 p14 hu)
   let p16:=fun hu=>k156 p15 hu
   k30 p8 p12 p16
  have k498:c 30 = 0 → c 24 ≠ 2 → c 55 ≠ 1 → c 36 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k497 hu a0 a3 a4)
   let p1:=fun hu=>k224 hu p0
   let p2:=fun hu=>k157 hu a0
   let p3:=fun hu=>k347 hu
   let p4:=nn (fun hu=>k15 p2 p3 hu)
   let p5:=fun hu=>k156 p4 hu
   let p6:=nn (fun hu=>k30 hu p1 p5)
   let p7:=fun hu=>k45 p0 hu
   let p8:=nn (fun hu=>k480 p6 p7 hu)
   let p9:=fun hu=>k215 p8 hu
   let p10:=fun hu=>k274 a0 hu
   let p11:=fun hu=>k351 hu
   let p12:=nn (fun hu=>k46 p10 p11 hu)
   let p13:=fun hu=>k297 p12 hu
   let p14:=nn (fun hu=>k72 hu a2 p13)
   let p15:=fun hu=>k246 hu p14
   let p16:=nn (fun hu=>k34 p15 hu a1)
   let p17:=fun hu=>k241 p16 hu
   let p18:=fun hu=>k282 hu p0
   let p19:=nn (fun hu=>k43 a4 p18 hu)
   let p20:=fun hu=>k286 p19 hu
   k49 p9 p17 p20
  have k499:c 34 = 1 → c 21 ≠ 0 → c 55 ≠ 0 → c 30 ≠ 0 → c 54 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k282 hu a0
   let p1:=nn (fun hu=>k43 a5 p0 hu)
   let p2:=fun hu=>k107 hu p1
   let p3:=fun hu=>k477 hu a2 a4 a3 p2
   let p4:=fun hu=>k286 p1 hu
   let p5:=nn (fun hu=>k49 p3 hu p4)
   let p6:=fun hu=>k352 hu
   let p7:=fun hu=>k224 hu a0
   let p8:=nn (fun hu=>k30 a1 p7 hu)
   let p9:=fun hu=>k227 p8 hu
   let p10:=nn (fun hu=>k67 hu p6 p9)
   let p11:=fun hu=>k218 hu p10
   k478 p5 p11
  have k500:c 32 = 2 → c 38 ≠ 1 → c 55 ≠ 0 → c 30 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k107 hu a0
   let p1:=fun hu=>k477 hu a2 a4 a3 p0
   let p2:=fun hu=>k286 a0 hu
   k49 p1 a1 p2
  have k501:c 30 ≠ 0 → c 54 = 1 → c 17 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k277 hu a1
   let p2:=nn (fun hu=>k41 a0 p1 hu)
   let p3:=fun hu=>k158 hu p2
   let p4:=nn (fun hu=>k15 hu p0 p3)
   let p5:=fun hu=>k155 p4 hu
   let p6:=nn (fun hu=>k447 a1 a0 hu)
   let p7:=fun hu=>k73 hu p6
   let p8:=fun hu=>k71 a1 hu
   let p9:=fun hu=>k499 hu p5 p7 a0 p8 a3
   let p10:=nn (fun hu=>k489 p6 hu p9 a2)
   let p11:=fun hu=>k295 hu p10
   let p12:=nn (fun hu=>k44 hu p9 p11)
   let p13:=fun hu=>k212 hu p12
   let p14:=fun hu=>k478 hu p13
   let p15:=fun hu=>k500 hu p14 p7 a0 p8
   let p16:=nn (fun hu=>k43 a3 hu p15)
   let p17:=fun hu=>k288 p16 hu
   let p18:=fun hu=>k496 hu a3
   let p19:=fun hu=>k473 hu
   let p20:=nn (fun hu=>k16 p18 p19 hu)
   let p21:=fun hu=>k164 p20 hu
   let p22:=nn (fun hu=>k54 hu p17 p21)
   let p23:=fun hu=>k187 hu p22
   let p24:=fun hu=>k348 hu
   let p25:=fun hu=>k346 hu
   let p26:=fun hu=>k124 hu p6
   let p27:=nn (fun hu=>k9 hu p25 p26)
   let p28:=fun hu=>k98 hu p27
   let p29:=fun hu=>k106 hu p16
   let p30:=nn (fun hu=>k5 p28 p29 hu)
   let p31:=fun hu=>k101 p30 hu
   k21 p23 p24 p31
  have k502:c 54 = 1 → c 17 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k501 hu a0 a1 a2)
   let p1:=fun hu=>k496 hu a2
   let p2:=fun hu=>k473 hu
   let p3:=nn (fun hu=>k16 p1 p2 hu)
   let p4:=fun hu=>k161 p3 hu
   let p5:=nn (fun hu=>k24 a1 hu p4)
   let p6:=fun hu=>k199 p5 hu
   let p7:=nn (fun hu=>k497 hu p0 p6 a2)
   let p8:=fun hu=>k224 hu p7
   let p9:=fun hu=>k157 hu p0
   let p10:=fun hu=>k347 hu
   let p11:=nn (fun hu=>k15 p9 p10 hu)
   let p12:=fun hu=>k156 p11 hu
   let p13:=nn (fun hu=>k30 hu p8 p12)
   let p14:=fun hu=>k45 p7 hu
   let p15:=nn (fun hu=>k480 p13 p14 hu)
   let p16:=fun hu=>k215 p15 hu
   let p17:=fun hu=>k330 hu a0
   let p18:=fun hu=>k341 a0 hu
   let p19:=nn (fun hu=>k498 p0 hu p18 p6 a2)
   let p20:=fun hu=>k245 p19 hu
   let p21:=nn (fun hu=>k63 hu p17 p20)
   let p22:=fun hu=>k332 p21 hu
   let p23:=fun hu=>k474 hu
   let p24:=nn (fun hu=>k74 p22 hu p23)
   let p25:=fun hu=>k302 hu p24
   let p26:=fun hu=>k242 p19 hu
   k49 p16 p25 p26
  have k503:c 30 = 0 → c 17 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k496 hu a2
   let p1:=fun hu=>k473 hu
   let p2:=nn (fun hu=>k16 p0 p1 hu)
   let p3:=fun hu=>k161 p2 hu
   let p4:=nn (fun hu=>k24 a1 hu p3)
   let p5:=fun hu=>k199 p4 hu
   let p6:=nn (fun hu=>k497 hu a0 p5 a2)
   let p7:=fun hu=>k224 hu p6
   let p8:=fun hu=>k157 hu a0
   let p9:=fun hu=>k347 hu
   let p10:=nn (fun hu=>k15 p8 p9 hu)
   let p11:=fun hu=>k156 p10 hu
   let p12:=nn (fun hu=>k30 hu p7 p11)
   let p13:=fun hu=>k45 p6 hu
   let p14:=nn (fun hu=>k480 p12 p13 hu)
   let p15:=fun hu=>k276 a0 hu
   let p16:=fun hu=>k502 hu a1 a2
   let p17:=nn (fun hu=>k70 p15 p16 hu)
   let p18:=fun hu=>k337 hu p17
   let p19:=nn (fun hu=>k493 p18 p16 hu a1)
   let p20:=fun hu=>k332 p19 hu
   let p21:=fun hu=>k474 hu
   let p22:=nn (fun hu=>k74 p20 hu p21)
   let p23:=fun hu=>k302 hu p22
   let p24:=fun hu=>k282 hu p6
   let p25:=nn (fun hu=>k43 a2 p24 hu)
   let p26:=fun hu=>k286 p25 hu
   let p27:=nn (fun hu=>k49 hu p23 p26)
   k215 p14 p27
  have k504:c 34 ≠ 1 → c 34 ≠ 0 → c 36 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k44 a1 a0 hu)
   let p1:=fun hu=>k295 p0 hu
   let p2:=nn (fun hu=>k47 hu a2 p1)
   let p3:=fun hu=>k496 hu a3
   let p4:=fun hu=>k473 hu
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k164 p5 hu
   k458 p2 p6 a3 a0
  have k505:c 19 = 0 → c 17 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k502 hu a1 a2
   let p1:=fun hu=>k212 a0 hu
   let p2:=fun hu=>k496 hu a2
   let p3:=fun hu=>k473 hu
   let p4:=nn (fun hu=>k16 p2 p3 hu)
   let p5:=fun hu=>k161 p4 hu
   let p6:=nn (fun hu=>k24 a1 hu p5)
   let p7:=fun hu=>k199 p6 hu
   let p8:=nn (fun hu=>k504 hu p1 p7 a2)
   let p9:=fun hu=>k224 hu p8
   let p10:=fun hu=>k218 a0 hu
   let p11:=fun hu=>k352 hu
   let p12:=nn (fun hu=>k67 p10 p11 hu)
   let p13:=fun hu=>k227 hu p12
   let p14:=nn (fun hu=>k30 hu p9 p13)
   let p15:=fun hu=>k155 hu p14
   let p16:=fun hu=>k347 hu
   let p17:=nn (fun hu=>k15 p15 p16 hu)
   let p18:=fun hu=>k158 p17 hu
   let p19:=fun hu=>k75 hu p14
   let p20:=nn (fun hu=>k495 p0 p18 hu p19 a1)
   let p21:=fun hu=>k215 a0 hu
   let p22:=fun hu=>k282 hu p8
   let p23:=nn (fun hu=>k43 a2 p22 hu)
   let p24:=fun hu=>k286 p23 hu
   let p25:=nn (fun hu=>k49 p21 hu p24)
   let p26:=fun hu=>k302 p25 hu
   let p27:=fun hu=>k474 hu
   let p28:=nn (fun hu=>k74 hu p26 p27)
   k332 p20 p28
  have k506:c 34 = 1 → c 17 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k502 hu a1 a2
   let p1:=fun hu=>k45 a0 hu
   let p2:=fun hu=>k505 hu a1 a2
   let p3:=fun hu=>k480 hu p1 p2
   let p4:=fun hu=>k478 hu p2
   let p5:=fun hu=>k213 hu a0
   let p6:=nn (fun hu=>k27 p2 p5 hu)
   let p7:=fun hu=>k217 p6 hu
   let p8:=nn (fun hu=>k49 hu p4 p7)
   let p9:=fun hu=>k282 hu a0
   let p10:=nn (fun hu=>k43 a2 p9 hu)
   let p11:=fun hu=>k107 hu p10
   let p12:=fun hu=>k479 p3 hu p8 p11
   let p13:=fun hu=>k224 hu a0
   let p14:=nn (fun hu=>k30 p3 p13 hu)
   let p15:=fun hu=>k77 hu p14
   let p16:=nn (fun hu=>k2 hu p12 p15)
   let p17:=fun hu=>k84 p16 hu
   let p18:=fun hu=>k496 hu a2
   let p19:=fun hu=>k473 hu
   let p20:=nn (fun hu=>k16 p18 p19 hu)
   let p21:=fun hu=>k161 p20 hu
   let p22:=nn (fun hu=>k24 a1 hu p21)
   let p23:=fun hu=>k202 p22 hu
   let p24:=nn (fun hu=>k65 p17 p23 hu)
   let p25:=fun hu=>k337 p24 hu
   let p26:=nn (fun hu=>k70 hu p0 p25)
   let p27:=fun hu=>k503 hu a1 a2
   let p28:=nn (fun hu=>k477 p8 hu p25 p27 p11)
   k340 p26 p28
  have k507:c 32 = 2 → c 0 ≠ 2 → c 21 ≠ 0 → c 38 ≠ 1 → c 30 ≠ 0 → c 54 ≠ 1 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=nn (fun hu=>k49 hu a3 p0)
   let p2:=fun hu=>k107 hu a0
   let p3:=fun hu=>k479 a2 hu p1 p2
   let p4:=nn (fun hu=>k2 hu p3 a1)
   let p5:=fun hu=>k84 p4 hu
   let p6:=nn (fun hu=>k65 p5 a6 hu)
   let p7:=fun hu=>k337 p6 hu
   let p8:=nn (fun hu=>k70 hu a5 p7)
   let p9:=nn (fun hu=>k477 p1 hu p7 a4 p2)
   k340 p8 p9
  have k508:c 38 = 0 → c 2 ≠ 2 → c 0 ≠ 2 → c 21 ≠ 0 → c 30 ≠ 0 → c 54 ≠ 1 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k479 a3 hu a0 a1
   let p1:=nn (fun hu=>k2 hu p0 a2)
   let p2:=fun hu=>k84 p1 hu
   let p3:=nn (fun hu=>k65 p2 a6 hu)
   let p4:=fun hu=>k337 p3 hu
   let p5:=nn (fun hu=>k70 hu a5 p4)
   let p6:=nn (fun hu=>k477 a0 hu p4 a4 a1)
   k340 p5 p6
  have k509:c 17 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k496 hu a1
   let p1:=fun hu=>k473 hu
   let p2:=nn (fun hu=>k16 p0 p1 hu)
   let p3:=fun hu=>k164 p2 hu
   let p4:=fun hu=>k506 hu a0 a1
   let p5:=fun hu=>k458 hu p3 a1 p4
   let p6:=fun hu=>k161 p2 hu
   let p7:=nn (fun hu=>k24 a0 hu p6)
   let p8:=fun hu=>k199 p7 hu
   let p9:=nn (fun hu=>k47 p5 p8 hu)
   let p10:=fun hu=>k83 hu p9
   let p11:=nn (fun hu=>k504 p4 hu p8 a1)
   let p12:=fun hu=>k223 hu p11
   let p13:=fun hu=>k505 hu a0 a1
   let p14:=fun hu=>k478 hu p13
   let p15:=fun hu=>k503 hu a0 a1
   let p16:=fun hu=>k502 hu a0 a1
   let p17:=fun hu=>k202 p7 hu
   let p18:=fun hu=>k507 hu p10 p12 p14 p15 p16 p17
   let p19:=nn (fun hu=>k43 a1 hu p18)
   let p20:=fun hu=>k106 hu p19
   let p21:=fun hu=>k288 p19 hu
   let p22:=nn (fun hu=>k54 hu p21 p3)
   let p23:=fun hu=>k187 hu p22
   let p24:=fun hu=>k348 hu
   let p25:=nn (fun hu=>k21 p23 p24 hu)
   let p26:=fun hu=>k101 hu p25
   let p27:=nn (fun hu=>k5 hu p20 p26)
   let p28:=fun hu=>k102 p27 hu
   let p29:=fun hu=>k508 hu p26 p10 p12 p15 p16 p17
   let p30:=nn (fun hu=>k49 p29 p14 hu)
   let p31:=fun hu=>k242 hu p30
   let p32:=nn (fun hu=>k34 p28 hu p31)
   let p33:=fun hu=>k247 p32 hu
   let p34:=fun hu=>k475 hu p28 p26
   let p35:=nn (fun hu=>k72 hu p33 p34)
   let p36:=fun hu=>k340 hu p35
   let p37:=nn (fun hu=>k70 p36 p16 hu)
   let p38:=fun hu=>k337 hu p37
   let p39:=fun hu=>k453 hu p38 p12 p34
   let p40:=nn (fun hu=>k2 hu p39 p10)
   let p41:=nn (fun hu=>k65 hu p17 p38)
   k84 p40 p41
  have k510:c 38 = 1 → c 21 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k478 a0 hu)
   let p1:=fun hu=>k212 p0 hu
   let p2:=fun hu=>k285 hu a0
   let p3:=nn (fun hu=>k43 a2 p2 hu)
   let p4:=fun hu=>k283 p3 hu
   let p5:=nn (fun hu=>k44 p1 hu p4)
   let p6:=fun hu=>k224 hu p5
   let p7:=fun hu=>k218 p0 hu
   let p8:=fun hu=>k352 hu
   let p9:=nn (fun hu=>k67 p7 p8 hu)
   let p10:=fun hu=>k227 hu p9
   k30 a1 p6 p10
  have k511:c 38 = 2 → c 54 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k286 hu a0
   let p1:=nn (fun hu=>k43 a2 hu p0)
   let p2:=fun hu=>k106 hu p1
   let p3:=fun hu=>k288 p1 hu
   let p4:=fun hu=>k496 hu a2
   let p5:=fun hu=>k473 hu
   let p6:=nn (fun hu=>k16 p4 p5 hu)
   let p7:=fun hu=>k164 p6 hu
   let p8:=nn (fun hu=>k54 hu p3 p7)
   let p9:=fun hu=>k187 hu p8
   let p10:=fun hu=>k348 hu
   let p11:=nn (fun hu=>k21 p9 p10 hu)
   let p12:=fun hu=>k101 hu p11
   let p13:=nn (fun hu=>k5 hu p2 p12)
   let p14:=fun hu=>k102 p13 hu
   let p15:=fun hu=>k242 hu a0
   let p16:=nn (fun hu=>k34 p14 hu p15)
   let p17:=fun hu=>k244 p16 hu
   let p18:=fun hu=>k247 p16 hu
   let p19:=fun hu=>k475 hu p14 p12
   let p20:=nn (fun hu=>k72 hu p18 p19)
   let p21:=fun hu=>k340 hu p20
   let p22:=nn (fun hu=>k70 p21 a1 hu)
   let p23:=fun hu=>k331 hu p22
   let p24:=nn (fun hu=>k63 hu p17 p23)
   let p25:=fun hu=>k321 hu p24
   let p26:=nn (fun hu=>k509 hu a2)
   let p27:=fun hu=>k201 p26 hu
   let p28:=fun hu=>k337 hu p22
   let p29:=nn (fun hu=>k65 p27 hu p28)
   let p30:=fun hu=>k325 hu p29
   let p31:=fun hu=>k25 p26 hu
   let p32:=fun hu=>k448 hu p27 p31
   k62 p25 p30 p32
  have k512:c 54 = 2 → c 47 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k331 hu a0
   let p1:=nn (fun hu=>k63 hu a1 p0)
   let p2:=fun hu=>k321 hu p1
   let p3:=nn (fun hu=>k509 hu a2)
   let p4:=fun hu=>k201 p3 hu
   let p5:=fun hu=>k25 p3 hu
   let p6:=fun hu=>k448 hu p4 p5
   let p7:=nn (fun hu=>k62 p2 hu p6)
   let p8:=fun hu=>k337 hu a0
   let p9:=nn (fun hu=>k65 p4 hu p8)
   k325 p7 p9
  have k513:c 38 ≠ 1 → c 54 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k348 hu
   let p1:=fun hu=>k511 hu a1 a2
   let p2:=nn (fun hu=>k49 hu a0 p1)
   let p3:=fun hu=>k301 p2 hu
   let p4:=fun hu=>k474 hu
   let p5:=nn (fun hu=>k74 p3 hu p4)
   let p6:=fun hu=>k333 hu p5
   let p7:=fun hu=>k512 hu p6 a2
   let p8:=nn (fun hu=>k70 hu a1 p7)
   let p9:=fun hu=>k340 p8 hu
   let p10:=fun hu=>k276 hu p8
   let p11:=nn (fun hu=>k477 p2 p9 p7 p10 hu)
   let p12:=fun hu=>k101 p11 hu
   let p13:=nn (fun hu=>k21 hu p0 p12)
   let p14:=fun hu=>k500 hu a0 p9 p10 p7
   let p15:=nn (fun hu=>k43 a2 hu p14)
   let p16:=fun hu=>k288 p15 hu
   let p17:=fun hu=>k496 hu a2
   let p18:=fun hu=>k473 hu
   let p19:=nn (fun hu=>k16 p17 p18 hu)
   let p20:=fun hu=>k164 p19 hu
   let p21:=nn (fun hu=>k54 hu p16 p20)
   k187 p13 p21
  have k514:c 54 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k513 hu a0 a1)
   let p1:=nn (fun hu=>k510 p0 hu a1)
   let p2:=fun hu=>k75 hu p1
   let p3:=nn (fun hu=>k509 hu a1)
   let p4:=fun hu=>k198 p3 hu
   let p5:=nn (fun hu=>k478 p0 hu)
   let p6:=fun hu=>k212 p5 hu
   let p7:=fun hu=>k285 hu p0
   let p8:=nn (fun hu=>k43 a1 p7 hu)
   let p9:=fun hu=>k283 p8 hu
   let p10:=nn (fun hu=>k44 p6 hu p9)
   let p11:=fun hu=>k294 p10 hu
   let p12:=nn (fun hu=>k47 p4 p11 hu)
   let p13:=fun hu=>k83 hu p12
   let p14:=nn (fun hu=>k2 p2 hu p13)
   let p15:=fun hu=>k79 p14 hu
   let p16:=fun hu=>k155 hu p1
   let p17:=fun hu=>k347 hu
   let p18:=nn (fun hu=>k15 p16 p17 hu)
   let p19:=fun hu=>k158 p18 hu
   let p20:=nn (fun hu=>k41 hu p15 p19)
   let p21:=fun hu=>k276 p20 hu
   let p22:=fun hu=>k201 p3 hu
   let p23:=fun hu=>k85 p14 hu
   let p24:=nn (fun hu=>k65 p22 p23 hu)
   let p25:=fun hu=>k337 p24 hu
   k70 p21 a0 p25
  have k515:c 38 = 1 → c 34 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k302 a0 hu
   let p1:=fun hu=>k474 hu
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k332 hu p2
   let p4:=nn (fun hu=>k514 hu a2)
   let p5:=fun hu=>k330 hu p4
   let p6:=nn (fun hu=>k63 p3 p5 hu)
   let p7:=fun hu=>k245 hu p6
   let p8:=fun hu=>k341 p4 hu
   let p9:=nn (fun hu=>k478 a0 hu)
   let p10:=fun hu=>k212 p9 hu
   let p11:=nn (fun hu=>k44 p10 hu a1)
   let p12:=fun hu=>k294 p11 hu
   let p13:=fun hu=>k498 hu p7 p8 p12 a2
   let p14:=fun hu=>k277 hu p4
   let p15:=nn (fun hu=>k510 a0 hu a2)
   let p16:=fun hu=>k155 hu p15
   let p17:=fun hu=>k347 hu
   let p18:=nn (fun hu=>k15 p16 p17 hu)
   let p19:=fun hu=>k158 p18 hu
   k41 p13 p14 p19
  have k516:c 32 = 2 → c 32 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k283 a0 hu
   let p1:=fun hu=>k515 hu p0 a1
   let p2:=fun hu=>k286 a0 hu
   let p3:=nn (fun hu=>k49 hu p1 p2)
   let p4:=fun hu=>k215 hu p3
   let p5:=fun hu=>k480 hu p0 p4
   let p6:=fun hu=>k107 hu a0
   let p7:=fun hu=>k479 p5 hu p3 p6
   let p8:=nn (fun hu=>k509 hu a1)
   let p9:=fun hu=>k201 p8 hu
   let p10:=nn (fun hu=>k514 hu a1)
   let p11:=fun hu=>k336 hu p10
   let p12:=nn (fun hu=>k65 p9 p11 hu)
   let p13:=fun hu=>k86 hu p12
   let p14:=nn (fun hu=>k2 hu p7 p13)
   let p15:=fun hu=>k240 hu p3
   let p16:=fun hu=>k475 hu p15 p6
   let p17:=nn (fun hu=>k447 p10 hu p16)
   k78 p14 p17
  have k517:c 32 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k514 hu a0)
   let p1:=fun hu=>k516 hu a0
   let p2:=nn (fun hu=>k43 a0 hu p1)
   let p3:=fun hu=>k106 hu p2
   let p4:=fun hu=>k288 p2 hu
   let p5:=fun hu=>k496 hu a0
   let p6:=fun hu=>k473 hu
   let p7:=nn (fun hu=>k16 p5 p6 hu)
   let p8:=fun hu=>k164 p7 hu
   let p9:=nn (fun hu=>k54 hu p4 p8)
   let p10:=fun hu=>k187 hu p9
   let p11:=fun hu=>k348 hu
   let p12:=nn (fun hu=>k21 p10 p11 hu)
   let p13:=fun hu=>k101 hu p12
   let p14:=nn (fun hu=>k5 hu p3 p13)
   let p15:=fun hu=>k102 p14 hu
   let p16:=fun hu=>k475 hu p15 p13
   let p17:=nn (fun hu=>k447 p0 hu p16)
   let p18:=fun hu=>k78 hu p17
   let p19:=fun hu=>k282 p2 hu
   let p20:=nn (fun hu=>k497 p19 p17 hu a0)
   let p21:=fun hu=>k82 hu p20
   let p22:=nn (fun hu=>k509 hu a0)
   let p23:=fun hu=>k201 p22 hu
   let p24:=fun hu=>k336 hu p0
   let p25:=nn (fun hu=>k65 p23 p24 hu)
   let p26:=fun hu=>k86 hu p25
   k2 p18 p21 p26
  have k518:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k105 a0 hu
   k517 p0
  have k519:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k281 hu a0
   k517 p0
  have k520:c 38 = 0 → False :=fun a0=>
   let p0:=fun hu=>k284 hu a0
   k517 p0
  have k521:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k287 hu a0
   k517 p0
  have k522:c 54 = 1 → c 49 ≠ 2 → c 36 ≠ 2 → c 34 ≠ 1 → c 55 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k518 hu
   let p1:=fun hu=>k341 a0 hu
   let p2:=nn (fun hu=>k72 hu p1 a4)
   let p3:=fun hu=>k246 hu p2
   let p4:=fun hu=>k457 hu p3 a4
   let p5:=nn (fun hu=>k5 p0 hu p4)
   let p6:=nn (fun hu=>k34 p3 hu a5)
   k103 p5 p6
  have k523:c 17 = 0 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k521 hu
   let p1:=fun hu=>k198 a0 hu
   let p2:=nn (fun hu=>k47 p1 hu a1)
   let p3:=fun hu=>k299 p2 hu
   let p4:=fun hu=>k160 hu a0
   let p5:=fun hu=>k473 hu
   let p6:=nn (fun hu=>k16 p4 p5 hu)
   let p7:=fun hu=>k164 p6 hu
   k54 p0 p3 p7
  have k524:c 30 = 0 → c 21 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k518 hu
   let p1:=fun hu=>k78 hu a0
   let p2:=fun hu=>k157 hu a0
   let p3:=fun hu=>k347 hu
   let p4:=nn (fun hu=>k15 p2 p3 hu)
   let p5:=fun hu=>k156 p4 hu
   let p6:=nn (fun hu=>k30 a1 hu p5)
   let p7:=fun hu=>k76 hu p6
   let p8:=nn (fun hu=>k2 p1 p7 hu)
   let p9:=fun hu=>k86 p8 hu
   let p10:=fun hu=>k83 p8 hu
   let p11:=fun hu=>k224 p6 hu
   let p12:=fun hu=>k274 a0 hu
   let p13:=fun hu=>k351 hu
   let p14:=nn (fun hu=>k46 p12 p13 hu)
   let p15:=fun hu=>k297 p14 hu
   let p16:=fun hu=>k522 hu p9 p10 p11 p15 a2
   let p17:=fun hu=>k523 hu p10
   let p18:=nn (fun hu=>k493 p9 p16 hu p17)
   let p19:=fun hu=>k243 hu p18
   let p20:=fun hu=>k457 hu p19 p15
   let p21:=nn (fun hu=>k5 p0 hu p20)
   let p22:=nn (fun hu=>k34 p19 hu a2)
   k103 p21 p22
  have k525:c 0 = 2 → c 54 ≠ 1 → c 21 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k518 hu
   let p1:=fun hu=>k86 a0 hu
   let p2:=fun hu=>k83 a0 hu
   let p3:=fun hu=>k523 hu p2
   let p4:=nn (fun hu=>k493 p1 a1 hu p3)
   let p5:=fun hu=>k243 hu p4
   let p6:=fun hu=>k77 a0 hu
   let p7:=nn (fun hu=>k30 a2 hu p6)
   let p8:=fun hu=>k224 p7 hu
   let p9:=fun hu=>k489 hu p2 p8 p3
   let p10:=fun hu=>k457 hu p5 p9
   let p11:=nn (fun hu=>k5 p0 hu p10)
   let p12:=nn (fun hu=>k34 p5 hu a3)
   k103 p11 p12
  have k526:c 47 = 0 → c 54 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k518 hu
   let p1:=fun hu=>k243 hu a0
   let p2:=nn (fun hu=>k34 p1 hu a2)
   let p3:=fun hu=>k103 hu p2
   let p4:=fun hu=>k329 a0 hu
   let p5:=nn (fun hu=>k70 p4 a1 hu)
   let p6:=fun hu=>k342 p5 hu
   let p7:=fun hu=>k457 hu p1 p6
   k5 p0 p3 p7
  have k527:c 34 = 1 → c 21 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k213 hu a0
   let p1:=nn (fun hu=>k27 hu p0 a2)
   let p2:=fun hu=>k218 p1 hu
   let p3:=fun hu=>k352 hu
   let p4:=fun hu=>k224 hu a0
   let p5:=nn (fun hu=>k30 a1 p4 hu)
   let p6:=fun hu=>k227 p5 hu
   k67 p2 p3 p6
  have k528:c 54 ≠ 1 → c 34 ≠ 1 → c 21 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k519 hu
   let p1:=nn (fun hu=>k44 p0 a1 hu)
   let p2:=fun hu=>k295 p1 hu
   let p3:=fun hu=>k523 hu p2
   let p4:=fun hu=>k525 hu a0 a2 a3
   let p5:=fun hu=>k379 hu a1 a2 p4
   let p6:=nn (fun hu=>k47 p5 hu p2)
   let p7:=fun hu=>k199 hu p6
   let p8:=nn (fun hu=>k24 p3 p7 hu)
   let p9:=fun hu=>k526 hu a0 a3
   let p10:=nn (fun hu=>k493 hu a0 p9 p3)
   k203 p8 p10
  have k529:c 21 ≠ 0 → c 38 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k217 hu a1
   let p1:=fun hu=>k527 hu a0 p0
   let p2:=fun hu=>k242 hu a1
   let p3:=nn (fun hu=>k528 hu p1 a0 p2)
   let p4:=fun hu=>k524 hu a0 p2
   let p5:=nn (fun hu=>k447 p3 p4 hu)
   let p6:=fun hu=>k519 hu
   let p7:=nn (fun hu=>k44 p6 p1 hu)
   let p8:=fun hu=>k295 p7 hu
   let p9:=nn (fun hu=>k489 p5 p8 p1 hu)
   k523 p9 p8
  have k530:c 54 ≠ 1 → c 17 ≠ 0 → c 38 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k529 hu a2)
   let p1:=fun hu=>k155 hu p0
   let p2:=fun hu=>k347 hu
   let p3:=nn (fun hu=>k15 p1 p2 hu)
   let p4:=fun hu=>k242 hu a2
   let p5:=fun hu=>k526 hu a0 p4
   let p6:=fun hu=>k75 hu p0
   let p7:=nn (fun hu=>k495 a0 hu p5 p6 a1)
   k158 p3 p7
  have k531:c 54 = 1 → c 38 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k518 hu
   let p1:=fun hu=>k341 a0 hu
   let p2:=fun hu=>k277 hu a0
   let p3:=nn (fun hu=>k529 hu a1)
   let p4:=fun hu=>k155 hu p3
   let p5:=fun hu=>k347 hu
   let p6:=nn (fun hu=>k15 p4 p5 hu)
   let p7:=fun hu=>k158 p6 hu
   let p8:=nn (fun hu=>k41 hu p2 p7)
   let p9:=fun hu=>k274 p8 hu
   let p10:=fun hu=>k351 hu
   let p11:=nn (fun hu=>k46 p9 p10 hu)
   let p12:=fun hu=>k297 p11 hu
   let p13:=nn (fun hu=>k72 hu p1 p12)
   let p14:=fun hu=>k246 hu p13
   let p15:=fun hu=>k457 hu p14 p12
   let p16:=nn (fun hu=>k5 p0 hu p15)
   let p17:=fun hu=>k242 hu a1
   let p18:=nn (fun hu=>k34 p14 hu p17)
   k103 p16 p18
  have k532:c 38 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k529 hu a0)
   let p1:=fun hu=>k75 hu p0
   let p2:=fun hu=>k531 hu a0
   let p3:=nn (fun hu=>k530 p2 hu a0)
   let p4:=nn (fun hu=>k523 p3 hu)
   let p5:=fun hu=>k83 hu p4
   let p6:=nn (fun hu=>k2 p1 hu p5)
   let p7:=fun hu=>k79 p6 hu
   let p8:=fun hu=>k155 hu p0
   let p9:=fun hu=>k347 hu
   let p10:=nn (fun hu=>k15 p8 p9 hu)
   let p11:=fun hu=>k158 p10 hu
   let p12:=nn (fun hu=>k41 hu p7 p11)
   let p13:=fun hu=>k276 p12 hu
   let p14:=fun hu=>k201 p3 hu
   let p15:=fun hu=>k85 p6 hu
   let p16:=nn (fun hu=>k65 p14 p15 hu)
   let p17:=fun hu=>k337 p16 hu
   k70 p13 p2 p17
  have k533:c 38 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k520 hu
   let p1:=fun hu=>k532 hu
   k49 p0 a0 p1
  have k534:c 24 = 1 → False :=fun a0=>
   let p0:=fun hu=>k241 a0 hu
   k533 p0
  have k535:c 56 = 1 → False :=fun a0=>
   let p0:=fun hu=>k302 hu a0
   k533 p0
  have k536:c 56 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k535 hu
   let p1:=fun hu=>k474 hu
   k74 a0 p0 p1
  have k537:c 19 = 2 → False :=fun a0=>
   let p0:=fun hu=>k28 hu a0
   let p1:=fun hu=>k478 hu p0
   k533 p1
  have k538:c 51 = 0 → False :=fun a0=>
   let p0:=fun hu=>k218 hu a0
   let p1:=fun hu=>k478 hu p0
   k533 p1
  have k539:c 47 = 0 → False :=fun a0=>
   let p0:=fun hu=>k332 a0 hu
   k536 p0
  have k540:c 51 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k538 hu
   let p1:=fun hu=>k352 hu
   k67 p0 p1 a0
  have k541:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k227 a0 hu
   k540 p0
  have k542:c 30 = 0 → c 54 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k78 hu a0
   let p1:=fun hu=>k276 a0 hu
   let p2:=nn (fun hu=>k70 p1 a1 hu)
   let p3:=fun hu=>k337 hu p2
   let p4:=fun hu=>k539 hu
   let p5:=nn (fun hu=>k493 p3 a1 p4 hu)
   let p6:=nn (fun hu=>k523 p5 hu)
   let p7:=fun hu=>k83 hu p6
   let p8:=nn (fun hu=>k2 p0 hu p7)
   let p9:=fun hu=>k201 p5 hu
   let p10:=nn (fun hu=>k65 p9 hu p3)
   k85 p8 p10
  have k543:c 36 = 2 → c 0 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k519 hu
   let p1:=fun hu=>k295 hu a0
   let p2:=nn (fun hu=>k44 p0 hu p1)
   let p3:=fun hu=>k83 hu a0
   let p4:=nn (fun hu=>k2 hu a1 p3)
   let p5:=fun hu=>k75 p4 hu
   let p6:=fun hu=>k537 hu
   k527 p2 p5 p6
  have k544:c 21 = 0 → c 54 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k155 hu a0
   let p1:=fun hu=>k347 hu
   let p2:=nn (fun hu=>k15 p0 p1 hu)
   let p3:=fun hu=>k158 p2 hu
   let p4:=fun hu=>k539 hu
   let p5:=fun hu=>k75 hu a0
   let p6:=nn (fun hu=>k495 a1 p3 p4 p5 hu)
   let p7:=nn (fun hu=>k523 p6 hu)
   let p8:=nn (fun hu=>k543 p7 hu)
   let p9:=fun hu=>k542 hu a1
   let p10:=nn (fun hu=>k41 p9 hu p3)
   k79 p8 p10
  have k545:c 54 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k544 hu a0
   let p1:=fun hu=>k541 hu
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k76 hu p2
   let p4:=fun hu=>k543 hu p3
   let p5:=fun hu=>k523 hu p4
   let p6:=fun hu=>k539 hu
   let p7:=nn (fun hu=>k493 hu a0 p6 p5)
   let p8:=fun hu=>k203 hu p7
   let p9:=nn (fun hu=>k24 p5 hu p8)
   let p10:=fun hu=>k224 p2 hu
   let p11:=fun hu=>k86 hu p7
   let p12:=fun hu=>k379 hu p10 p0 p11
   let p13:=nn (fun hu=>k47 p12 hu p4)
   k199 p9 p13
  have k546:c 30 = 1 → False :=fun a0=>
   let p0:=fun hu=>k277 a0 hu
   k545 p0
  have k547:c 47 = 1 → False :=fun a0=>
   let p0:=fun hu=>k330 a0 hu
   k545 p0
  have k548:c 49 = 1 → False :=fun a0=>
   let p0:=fun hu=>k336 a0 hu
   k545 p0
  have k549:c 55 = 1 → False :=fun a0=>
   let p0:=fun hu=>k341 hu a0
   k545 p0
  have k550:c 47 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k539 hu
   let p1:=fun hu=>k547 hu
   k63 p0 p1 a0
  have k551:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k245 a0 hu
   k550 p0
  have k552:c 24 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k534 hu
   let p1:=fun hu=>k551 hu
   k34 a0 p0 p1
  have k553:c 55 = 0 → False :=fun a0=>
   let p0:=fun hu=>k246 hu a0
   k552 p0
  have k554:c 55 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k553 hu
   let p1:=fun hu=>k549 hu
   k72 p0 p1 a0
  have k555:c 35 = 2 → False :=fun a0=>
   let p0:=fun hu=>k297 a0 hu
   k554 p0
  have k556:c 0 = 2 → False :=fun a0=>
   let p0:=fun hu=>k546 hu
   let p1:=fun hu=>k80 a0 hu
   let p2:=nn (fun hu=>k41 hu p0 p1)
   let p3:=fun hu=>k351 hu
   let p4:=fun hu=>k555 hu
   let p5:=nn (fun hu=>k46 hu p3 p4)
   k274 p2 p5
  have k557:c 35 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k351 hu
   let p1:=fun hu=>k555 hu
   k46 a0 p0 p1
  have k558:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k274 a0 hu
   k557 p0
  have k559:c 30 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k558 hu
   let p1:=fun hu=>k546 hu
   k41 p0 p1 a0
  have k560:c 10 = 2 → False :=fun a0=>
   let p0:=fun hu=>k158 a0 hu
   k559 p0
  have k561:c 10 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k560 hu
   k15 a0 p0 p1
  have k562:c 21 = 0 → False :=fun a0=>
   let p0:=fun hu=>k155 hu a0
   k561 p0
  have k563:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k562 hu
   let p1:=fun hu=>k224 hu a0
   let p2:=fun hu=>k541 hu
   k30 p0 p1 p2
  have k564:c 21 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k562 hu
   let p1:=fun hu=>k541 hu
   k30 p0 a0 p1
  have k565:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k81 hu a0
   let p1:=fun hu=>k556 hu
   let p2:=nn (fun hu=>k2 p0 hu p1)
   let p3:=nn (fun hu=>k564 hu)
   k76 p2 p3
  have k566:c 34 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k519 hu
   let p1:=fun hu=>k563 hu
   k44 p0 p1 a0
  have k567:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k76 a0 hu
   k564 p0
  have k568:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k295 hu a0
   k566 p0
  have k569:c 0 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k567 hu
   let p1:=fun hu=>k556 hu
   k2 a0 p0 p1
  have k570:c 17 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k569 hu)
   let p1:=fun hu=>k548 hu
   let p2:=fun hu=>k203 a0 hu
   let p3:=nn (fun hu=>k65 hu p1 p2)
   k84 p0 p3
  have k571:c 17 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k523 a0 hu)
   let p1:=nn (fun hu=>k543 p0 hu)
   k567 p1
  have k572:False :=
   let p0:=fun hu=>k571 hu
   let p1:=fun hu=>k570 hu
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k565 hu
   let p4:=fun hu=>k568 hu
   let p5:=nn (fun hu=>k47 p3 hu p4)
   k199 p2 p5
  exact k572
