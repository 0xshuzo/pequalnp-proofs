import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27702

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

end PEqualNP.Outside.L_lib_27702

open PEqualNP.Outside.L_lib_27702 in
theorem PEqualNP.Outside.L_lib_27702 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 13), (0, 14), (0, 15), (0, 17), (0, 18), (0, 22), (0, 23), (0, 24), (0, 25), (0, 31), (0, 34), (0, 40), (0, 41), (0, 53), (0, 58), (1, 8), (1, 16), (1, 28), (1, 54), (2, 32), (2, 39), (2, 57), (2, 59), (3, 6), (3, 29), (3, 38), (3, 50), (4, 11), (4, 22), (4, 27), (4, 41), (5, 40), (5, 42), (5, 52), (6, 33), (6, 38), (6, 50), (7, 8), (7, 28), (7, 32), (7, 56), (8, 39), (8, 57), (9, 14), (9, 15), (9, 37), (9, 48), (10, 16), (10, 21), (10, 38), (10, 46), (11, 18), (11, 23), (11, 36), (12, 24), (12, 30), (12, 43), (12, 53), (13, 27), (13, 37), (14, 35), (15, 20), (16, 26), (16, 49), (17, 37), (17, 48), (18, 27), (19, 42), (19, 52), (19, 54), (20, 27), (20, 37), (20, 41), (21, 45), (21, 49), (21, 55), (22, 36), (23, 47), (24, 35), (25, 30), (25, 36), (26, 52), (26, 54), (28, 49), (28, 51), (29, 38), (29, 44), (29, 46), (29, 52), (30, 31), (30, 47), (31, 43), (32, 51), (32, 58), (33, 44), (33, 46), (34, 49), (34, 51), (34, 56), (35, 43), (35, 48), (36, 47), (39, 42), (39, 54), (40, 55), (40, 59), (42, 59), (43, 45), (44, 50), (45, 48), (47, 53), (51, 57), (52, 55), (56, 57), (56, 58), (58, 59)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 3) (col0 6) (col0 n)
  have h : ∀ e ∈ [(0, 13), (0, 14), (0, 15), (0, 17), (0, 18), (0, 22), (0, 23), (0, 24), (0, 25), (0, 31), (0, 34), (0, 40), (0, 41), (0, 53), (0, 58), (1, 8), (1, 16), (1, 28), (1, 54), (2, 32), (2, 39), (2, 57), (2, 59), (3, 6), (3, 29), (3, 38), (3, 50), (4, 11), (4, 22), (4, 27), (4, 41), (5, 40), (5, 42), (5, 52), (6, 33), (6, 38), (6, 50), (7, 8), (7, 28), (7, 32), (7, 56), (8, 39), (8, 57), (9, 14), (9, 15), (9, 37), (9, 48), (10, 16), (10, 21), (10, 38), (10, 46), (11, 18), (11, 23), (11, 36), (12, 24), (12, 30), (12, 43), (12, 53), (13, 27), (13, 37), (14, 35), (15, 20), (16, 26), (16, 49), (17, 37), (17, 48), (18, 27), (19, 42), (19, 52), (19, 54), (20, 27), (20, 37), (20, 41), (21, 45), (21, 49), (21, 55), (22, 36), (23, 47), (24, 35), (25, 30), (25, 36), (26, 52), (26, 54), (28, 49), (28, 51), (29, 38), (29, 44), (29, 46), (29, 52), (30, 31), (30, 47), (31, 43), (32, 51), (32, 58), (33, 44), (33, 46), (34, 49), (34, 51), (34, 56), (35, 43), (35, 48), (36, 47), (39, 42), (39, 54), (40, 55), (40, 59), (42, 59), (43, 45), (44, 50), (45, 48), (47, 53), (51, 57), (52, 55), (56, 57), (56, 58), (58, 59)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 3) (col0 6) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 3 = 0 := perm_left (col0 3) (col0 6)
  have cv0 : c 6 = 1 := perm_right (col0 3) (col0 6) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨e114, h⟩ := peel h
  have e115 := (peel h).1
  have k0 : c 3 ≠ 0 → False := fun h => h cu0
  have k1 : c 6 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 1 = 0 → c 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k9 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k10 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k11 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k12 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k15 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k16 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k17 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k18 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k19 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k20 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k21 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k22 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k23 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k24 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k25 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k26 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k27 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k28 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k29 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k30 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k31 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k32 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k33 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k34 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k35 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k36 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k37 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k38 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k39 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k40 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k41 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k42 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k43 : c 34 = 1 → c 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k44 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k45 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k46 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k47 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k48 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k49 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k50 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k51 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k52 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k53 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k54 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k55 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k56 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k57 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k58 : c 47 = 1 → c 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k59 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k60 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k61 : c 49 = 0 → c 49 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k62 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k63 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k64 : c 51 = 0 → c 51 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k65 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k66 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k67 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k68 : c 54 = 0 → c 54 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k69 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k70 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k71 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k72 : c 57 = 0 → c 57 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k73 : c 57 = 1 → c 57 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k74 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k75 : c 58 = 0 → c 58 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k76 : c 58 = 0 → c 58 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k77 : c 59 ≠ 0 → c 59 ≠ 1 → c 59 ≠ 2 → False := fun h0 h1 h2 => fc (c 59) h0 h1 h2
  have k78 : c 0 = 0 → c 13 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k79 : c 0 = 2 → c 13 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k80 : c 0 = 0 → c 14 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k81 : c 0 = 2 → c 14 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k82 : c 0 = 0 → c 15 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k83 : c 0 = 2 → c 15 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k84 : c 0 = 0 → c 17 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k85 : c 0 = 2 → c 17 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k86 : c 0 = 0 → c 18 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k87 : c 0 = 2 → c 18 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k88 : c 0 = 0 → c 22 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k89 : c 0 = 2 → c 22 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k90 : c 0 = 0 → c 23 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k91 : c 0 = 2 → c 23 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k92 : c 0 = 0 → c 24 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k93 : c 0 = 2 → c 24 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k94 : c 0 = 0 → c 25 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k95 : c 0 = 2 → c 25 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k96 : c 0 = 0 → c 31 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k97 : c 0 = 2 → c 31 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k98 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k99 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k100 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k101 : c 0 = 0 → c 40 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k102 : c 0 = 1 → c 40 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k103 : c 0 = 2 → c 40 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k104 : c 0 = 0 → c 41 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k105 : c 0 = 2 → c 41 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k106 : c 0 = 0 → c 53 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k107 : c 0 = 2 → c 53 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k108 : c 0 = 0 → c 58 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k109 : c 0 = 1 → c 58 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k110 : c 0 = 2 → c 58 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k111 : c 1 = 0 → c 8 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k112 : c 1 = 1 → c 8 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k113 : c 1 = 2 → c 8 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k114 : c 1 = 0 → c 16 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k115 : c 1 = 2 → c 16 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k116 : c 1 = 0 → c 28 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k117 : c 1 = 1 → c 28 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k118 : c 1 = 2 → c 28 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k119 : c 1 = 0 → c 54 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k120 : c 1 = 1 → c 54 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k121 : c 1 = 2 → c 54 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k122 : c 2 = 0 → c 32 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k123 : c 2 = 1 → c 32 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k124 : c 2 = 2 → c 32 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k125 : c 2 = 0 → c 39 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k126 : c 2 = 1 → c 39 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k127 : c 2 = 2 → c 39 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k128 : c 2 = 0 → c 57 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k129 : c 2 = 1 → c 57 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k130 : c 2 = 2 → c 57 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k131 : c 2 = 0 → c 59 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k132 : c 2 = 1 → c 59 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k133 : c 2 = 2 → c 59 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k134 : c 3 = 0 → c 29 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k135 : c 3 = 0 → c 38 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k136 : c 3 = 0 → c 50 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k137 : c 4 = 0 → c 11 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k138 : c 4 = 1 → c 11 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k139 : c 4 = 2 → c 11 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k140 : c 4 = 0 → c 22 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k141 : c 4 = 1 → c 22 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k142 : c 4 = 2 → c 22 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k143 : c 4 = 0 → c 27 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k144 : c 4 = 1 → c 27 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k145 : c 4 = 2 → c 27 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k146 : c 4 = 0 → c 41 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k147 : c 4 = 1 → c 41 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k148 : c 4 = 2 → c 41 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k149 : c 5 = 0 → c 40 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k150 : c 5 = 1 → c 40 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k151 : c 5 = 2 → c 40 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k152 : c 5 = 0 → c 42 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k153 : c 5 = 1 → c 42 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k154 : c 5 = 2 → c 42 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k155 : c 5 = 0 → c 52 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k156 : c 5 = 2 → c 52 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k157 : c 6 = 1 → c 33 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k158 : c 6 = 1 → c 38 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k159 : c 6 = 1 → c 50 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k160 : c 7 = 0 → c 8 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k161 : c 7 = 1 → c 8 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k162 : c 7 = 2 → c 8 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k163 : c 7 = 0 → c 28 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k164 : c 7 = 1 → c 28 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k165 : c 7 = 2 → c 28 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k166 : c 7 = 0 → c 32 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k167 : c 7 = 1 → c 32 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k168 : c 7 = 2 → c 32 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k169 : c 7 = 0 → c 56 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k170 : c 7 = 1 → c 56 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k171 : c 7 = 2 → c 56 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k172 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k173 : c 8 = 1 → c 39 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k174 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k175 : c 8 = 0 → c 57 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k176 : c 8 = 1 → c 57 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k177 : c 8 = 2 → c 57 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k178 : c 9 = 0 → c 14 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k179 : c 9 = 1 → c 14 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k180 : c 9 = 2 → c 14 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k181 : c 9 = 0 → c 15 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k182 : c 9 = 1 → c 15 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k183 : c 9 = 2 → c 15 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k184 : c 9 = 0 → c 37 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k185 : c 9 = 1 → c 37 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k186 : c 9 = 2 → c 37 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k187 : c 9 = 0 → c 48 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k188 : c 9 = 1 → c 48 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k189 : c 9 = 2 → c 48 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k190 : c 10 = 1 → c 16 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k191 : c 10 = 1 → c 21 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k192 : c 10 = 2 → c 38 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k193 : c 10 = 0 → c 46 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k194 : c 11 = 0 → c 18 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k195 : c 11 = 1 → c 18 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k196 : c 11 = 2 → c 18 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k197 : c 11 = 0 → c 23 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k198 : c 11 = 1 → c 23 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k199 : c 11 = 2 → c 23 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k200 : c 11 = 0 → c 36 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k201 : c 11 = 1 → c 36 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k202 : c 11 = 2 → c 36 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k203 : c 12 = 0 → c 24 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k204 : c 12 = 1 → c 24 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k205 : c 12 = 2 → c 24 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k206 : c 12 = 0 → c 30 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k207 : c 12 = 1 → c 30 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k208 : c 12 = 2 → c 30 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k209 : c 12 = 0 → c 43 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k210 : c 12 = 1 → c 43 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k211 : c 12 = 2 → c 43 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k212 : c 12 = 0 → c 53 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k213 : c 12 = 1 → c 53 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k214 : c 12 = 2 → c 53 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k215 : c 13 = 0 → c 27 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k216 : c 13 = 1 → c 27 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k217 : c 13 = 2 → c 27 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k218 : c 13 = 0 → c 37 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k219 : c 13 = 1 → c 37 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k220 : c 13 = 2 → c 37 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k221 : c 14 = 0 → c 35 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k222 : c 14 = 1 → c 35 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k223 : c 14 = 2 → c 35 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k224 : c 15 = 0 → c 20 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k225 : c 15 = 1 → c 20 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k226 : c 15 = 2 → c 20 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k227 : c 16 = 0 → c 26 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k228 : c 16 = 2 → c 26 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k229 : c 16 = 0 → c 49 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k230 : c 16 = 2 → c 49 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k231 : c 17 = 0 → c 37 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k232 : c 17 = 1 → c 37 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k233 : c 17 = 2 → c 37 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k234 : c 17 = 0 → c 48 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k235 : c 17 = 1 → c 48 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k236 : c 17 = 2 → c 48 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k237 : c 18 = 0 → c 27 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k238 : c 18 = 1 → c 27 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k239 : c 18 = 2 → c 27 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k240 : c 19 = 0 → c 42 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k241 : c 19 = 1 → c 42 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k242 : c 19 = 2 → c 42 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k243 : c 19 = 0 → c 52 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k244 : c 19 = 2 → c 52 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k245 : c 19 = 0 → c 54 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k246 : c 19 = 1 → c 54 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k247 : c 19 = 2 → c 54 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k248 : c 20 = 0 → c 27 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k249 : c 20 = 1 → c 27 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k250 : c 20 = 2 → c 27 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k251 : c 20 = 0 → c 37 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k252 : c 20 = 1 → c 37 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k253 : c 20 = 2 → c 37 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k254 : c 20 = 0 → c 41 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k255 : c 20 = 1 → c 41 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k256 : c 20 = 2 → c 41 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k257 : c 21 = 0 → c 45 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k258 : c 21 = 2 → c 45 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k259 : c 21 = 0 → c 49 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k260 : c 21 = 2 → c 49 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k261 : c 21 = 0 → c 55 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k262 : c 21 = 2 → c 55 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k263 : c 22 = 0 → c 36 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k264 : c 22 = 1 → c 36 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k265 : c 22 = 2 → c 36 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k266 : c 23 = 0 → c 47 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k267 : c 23 = 1 → c 47 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k268 : c 23 = 2 → c 47 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k269 : c 24 = 0 → c 35 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k270 : c 24 = 1 → c 35 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k271 : c 24 = 2 → c 35 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k272 : c 25 = 0 → c 30 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k273 : c 25 = 1 → c 30 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k274 : c 25 = 2 → c 30 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k275 : c 25 = 0 → c 36 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k276 : c 25 = 1 → c 36 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k277 : c 25 = 2 → c 36 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k278 : c 26 = 0 → c 52 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k279 : c 26 = 2 → c 52 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k280 : c 26 = 1 → c 54 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k281 : c 26 = 2 → c 54 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k282 : c 28 = 0 → c 49 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k283 : c 28 = 1 → c 49 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k284 : c 28 = 2 → c 49 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k285 : c 28 = 0 → c 51 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k286 : c 28 = 1 → c 51 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k287 : c 28 = 2 → c 51 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k288 : c 29 = 2 → c 38 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k289 : c 29 = 1 → c 44 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k290 : c 29 = 1 → c 46 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k291 : c 29 = 1 → c 52 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k292 : c 30 = 0 → c 31 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k293 : c 30 = 1 → c 31 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k294 : c 30 = 2 → c 31 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k295 : c 30 = 0 → c 47 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k296 : c 30 = 1 → c 47 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k297 : c 30 = 2 → c 47 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k298 : c 31 = 0 → c 43 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k299 : c 31 = 1 → c 43 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k300 : c 31 = 2 → c 43 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k301 : c 32 = 0 → c 51 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k302 : c 32 = 1 → c 51 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k303 : c 32 = 2 → c 51 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k304 : c 32 = 0 → c 58 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k305 : c 32 = 1 → c 58 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k306 : c 32 = 2 → c 58 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k307 : c 33 = 0 → c 44 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k308 : c 33 = 2 → c 46 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k309 : c 34 = 0 → c 49 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k310 : c 34 = 1 → c 49 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k311 : c 34 = 2 → c 49 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k312 : c 34 = 0 → c 51 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k313 : c 34 = 1 → c 51 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k314 : c 34 = 2 → c 51 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k315 : c 34 = 0 → c 56 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k316 : c 34 = 1 → c 56 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k317 : c 34 = 2 → c 56 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k318 : c 35 = 0 → c 43 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k319 : c 35 = 1 → c 43 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k320 : c 35 = 2 → c 43 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k321 : c 35 = 0 → c 48 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k322 : c 35 = 1 → c 48 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k323 : c 35 = 2 → c 48 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k324 : c 36 = 0 → c 47 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k325 : c 36 = 1 → c 47 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k326 : c 36 = 2 → c 47 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k327 : c 39 = 0 → c 42 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k328 : c 39 = 1 → c 42 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k329 : c 39 = 2 → c 42 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k330 : c 39 = 0 → c 54 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k331 : c 39 = 1 → c 54 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k332 : c 39 = 2 → c 54 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k333 : c 40 = 0 → c 55 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k334 : c 40 = 1 → c 55 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k335 : c 40 = 0 → c 59 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k336 : c 40 = 2 → c 59 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k337 : c 42 = 0 → c 59 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k338 : c 42 = 1 → c 59 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k339 : c 42 = 2 → c 59 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k340 : c 43 = 0 → c 45 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k341 : c 43 = 1 → c 45 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k342 : c 43 = 2 → c 45 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k343 : c 44 = 2 → c 50 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k344 : c 45 = 0 → c 48 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k345 : c 45 = 1 → c 48 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k346 : c 45 = 2 → c 48 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k347 : c 47 = 0 → c 53 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k348 : c 47 = 1 → c 53 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k349 : c 47 = 2 → c 53 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k350 : c 51 = 0 → c 57 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k351 : c 51 = 1 → c 57 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k352 : c 51 = 2 → c 57 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k353 : c 52 = 0 → c 55 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k354 : c 52 = 2 → c 55 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k355 : c 56 = 0 → c 57 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k356 : c 56 = 1 → c 57 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k357 : c 56 = 2 → c 57 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k358 : c 56 = 0 → c 58 = 0 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k359 : c 56 = 1 → c 58 = 1 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k360 : c 56 = 2 → c 58 = 2 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k361 : c 58 = 0 → c 59 = 0 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k362 : c 58 = 1 → c 59 = 1 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k363 : c 58 = 2 → c 59 = 2 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k364:c 29 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k134 p0 a0
  have k365:c 38 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k135 p0 a0
  have k366:c 50 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k136 p0 a0
  have k367:c 33 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k157 p0 a0
  have k368:c 38 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k158 p0 a0
  have k369:c 38 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k368 hu
   k48 p0 p1 a0
  have k370:c 50 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k159 p0 a0
  have k371:c 50 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k370 hu
   k62 p0 p1 a0
  have k372:c 10 = 2 → False :=fun a0=>
   let p0:=fun hu=>k192 a0 hu
   k369 p0
  have k373:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k288 a0 hu
   k369 p0
  have k374:c 29 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k373 hu
   k36 p0 a0 p1
  have k375:c 44 = 1 → False :=fun a0=>
   let p0:=fun hu=>k289 hu a0
   k374 p0
  have k376:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k290 hu a0
   k374 p0
  have k377:c 52 = 1 → False :=fun a0=>
   let p0:=fun hu=>k291 hu a0
   k374 p0
  have k378:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k343 a0 hu
   k371 p0
  have k379:c 44 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k378 hu
   k54 a0 p0 p1
  have k380:c 33 = 0 → False :=fun a0=>
   let p0:=fun hu=>k307 a0 hu
   k379 p0
  have k381:c 33 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k367 hu
   k41 p0 p1 a0
  have k382:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k308 hu a0
   k381 p0
  have k383:c 46 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k382 hu
   k56 a0 p0 p1
  have k384:c 10 = 0 → False :=fun a0=>
   let p0:=fun hu=>k193 a0 hu
   k383 p0
  have k385:c 10 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k384 hu
   let p1:=fun hu=>k372 hu
   k13 p0 a0 p1
  have k386:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k190 hu a0
   k385 p0
  have k387:c 21 = 1 → False :=fun a0=>
   let p0:=fun hu=>k191 hu a0
   k385 p0
  have k388:c 4 = 0 → c 27 ≠ 1 → c 11 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=nn (fun hu=>k14 p0 hu a2)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k143 a0 hu
   let p4:=nn (fun hu=>k31 p3 a1 hu)
   let p5:=fun hu=>k239 hu p4
   k22 a3 p2 p5
  have k389:c 4 = 1 → c 11 ≠ 2 → c 36 ≠ 1 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k138 a0 hu
   let p1:=nn (fun hu=>k14 hu p0 a1)
   let p2:=fun hu=>k200 p1 hu
   let p3:=fun hu=>k141 a0 hu
   let p4:=nn (fun hu=>k26 a3 p3 hu)
   let p5:=fun hu=>k265 p4 hu
   k45 p2 a2 p5
  have k390:c 41 = 2 → c 47 = 1 → c 37 ≠ 1 → c 0 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k90 a3 hu
   let p1:=fun hu=>k267 hu a1
   let p2:=nn (fun hu=>k27 p0 p1 hu)
   let p3:=fun hu=>k199 hu p2
   let p4:=fun hu=>k325 hu a1
   let p5:=fun hu=>k88 a3 hu
   let p6:=fun hu=>k389 hu p3 p4 p5
   let p7:=fun hu=>k148 hu a0
   let p8:=nn (fun hu=>k6 hu p6 p7)
   let p9:=fun hu=>k86 a3 hu
   let p10:=nn (fun hu=>k388 p8 hu p3 p9)
   let p11:=fun hu=>k249 hu p10
   let p12:=fun hu=>k256 hu a0
   let p13:=nn (fun hu=>k24 hu p11 p12)
   let p14:=fun hu=>k251 p13 hu
   let p15:=fun hu=>k78 a3 hu
   let p16:=fun hu=>k216 hu p10
   let p17:=nn (fun hu=>k17 p15 p16 hu)
   let p18:=fun hu=>k220 p17 hu
   k46 p14 a2 p18
  have k391:c 37 = 0 → c 20 ≠ 1 → c 9 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k184 hu a0
   let p1:=nn (fun hu=>k11 p0 hu a2)
   let p2:=fun hu=>k182 p1 hu
   let p3:=fun hu=>k251 hu a0
   let p4:=nn (fun hu=>k24 p3 a1 hu)
   let p5:=fun hu=>k226 hu p4
   k19 a3 p2 p5
  have k392:c 47 = 1 → c 48 = 2 → c 0 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k78 a2 hu
   let p1:=fun hu=>k104 a2 hu
   let p2:=fun hu=>k84 a2 hu
   let p3:=fun hu=>k236 hu a1
   let p4:=nn (fun hu=>k21 p2 hu p3)
   let p5:=fun hu=>k232 p4 hu
   let p6:=fun hu=>k390 hu a0 p5 a2
   let p7:=nn (fun hu=>k51 p1 hu p6)
   let p8:=fun hu=>k255 hu p7
   let p9:=fun hu=>k189 hu a1
   let p10:=fun hu=>k82 a2 hu
   let p11:=fun hu=>k391 hu p8 p9 p10
   let p12:=nn (fun hu=>k46 p11 p5 hu)
   let p13:=fun hu=>k220 hu p12
   let p14:=nn (fun hu=>k17 p0 hu p13)
   let p15:=fun hu=>k216 p14 hu
   let p16:=fun hu=>k90 a2 hu
   let p17:=fun hu=>k267 hu a0
   let p18:=nn (fun hu=>k27 p16 p17 hu)
   let p19:=fun hu=>k199 hu p18
   let p20:=fun hu=>k86 a2 hu
   let p21:=fun hu=>k388 hu p15 p19 p20
   let p22:=fun hu=>k325 hu a0
   let p23:=fun hu=>k88 a2 hu
   let p24:=fun hu=>k389 hu p19 p22 p23
   let p25:=nn (fun hu=>k6 p21 p24 hu)
   let p26:=fun hu=>k253 hu p12
   let p27:=nn (fun hu=>k24 hu p8 p26)
   let p28:=fun hu=>k248 p27 hu
   let p29:=nn (fun hu=>k31 p28 p15 hu)
   k145 p25 p29
  have k393:c 30 = 1 → c 43 ≠ 1 → c 31 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k207 hu a0
   let p1:=nn (fun hu=>k16 hu p0 a3)
   let p2:=fun hu=>k209 p1 hu
   let p3:=fun hu=>k293 a0 hu
   let p4:=nn (fun hu=>k39 a2 p3 hu)
   let p5:=fun hu=>k300 p4 hu
   k53 p2 a1 p5
  have k394:c 37 = 2 → c 4 ≠ 1 → c 11 ≠ 2 → c 0 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k78 a3 hu
   let p1:=fun hu=>k220 hu a0
   let p2:=nn (fun hu=>k17 p0 hu p1)
   let p3:=fun hu=>k216 p2 hu
   let p4:=fun hu=>k86 a3 hu
   let p5:=fun hu=>k388 hu p3 a2 p4
   let p6:=nn (fun hu=>k6 p5 a1 hu)
   let p7:=fun hu=>k145 p6 hu
   let p8:=nn (fun hu=>k31 hu p3 p7)
   let p9:=fun hu=>k248 hu p8
   let p10:=fun hu=>k104 a3 hu
   let p11:=fun hu=>k148 p6 hu
   let p12:=nn (fun hu=>k51 p10 hu p11)
   let p13:=fun hu=>k255 hu p12
   let p14:=fun hu=>k253 hu a0
   k24 p9 p13 p14
  have k395:c 48 = 2 → c 0 = 0 → c 47 ≠ 2 → c 12 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k84 a1 hu
   let p1:=fun hu=>k236 hu a0
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=fun hu=>k232 p2 hu
   let p4:=fun hu=>k392 hu a0 a1
   let p5:=nn (fun hu=>k57 hu p4 a2)
   let p6:=fun hu=>k324 hu p5
   let p7:=fun hu=>k94 a1 hu
   let p8:=fun hu=>k295 hu p5
   let p9:=fun hu=>k346 hu a0
   let p10:=nn (fun hu=>k55 a4 hu p9)
   let p11:=fun hu=>k341 hu p10
   let p12:=fun hu=>k96 a1 hu
   let p13:=fun hu=>k393 hu p11 p12 a3
   let p14:=nn (fun hu=>k37 p8 p13 hu)
   let p15:=fun hu=>k274 hu p14
   let p16:=nn (fun hu=>k29 p7 hu p15)
   let p17:=fun hu=>k276 p16 hu
   let p18:=nn (fun hu=>k45 p6 p17 hu)
   let p19:=fun hu=>k202 hu p18
   let p20:=fun hu=>k88 a1 hu
   let p21:=fun hu=>k389 hu p19 p17 p20
   let p22:=fun hu=>k394 hu p21 p19 a1
   let p23:=nn (fun hu=>k46 hu p3 p22)
   let p24:=fun hu=>k189 hu a0
   let p25:=fun hu=>k82 a1 hu
   let p26:=nn (fun hu=>k391 p23 hu p24 p25)
   let p27:=fun hu=>k249 p26 hu
   let p28:=fun hu=>k86 a1 hu
   let p29:=fun hu=>k388 hu p27 p19 p28
   let p30:=nn (fun hu=>k6 p29 p21 hu)
   let p31:=fun hu=>k104 a1 hu
   let p32:=fun hu=>k255 p26 hu
   let p33:=nn (fun hu=>k51 p31 p32 hu)
   k148 p30 p33
  have k396:c 20 = 1 → c 37 ≠ 2 → c 48 ≠ 2 → c 0 = 0 → c 47 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k249 a0 hu
   let p1:=fun hu=>k104 a3 hu
   let p2:=fun hu=>k255 a0 hu
   let p3:=nn (fun hu=>k51 p1 p2 hu)
   let p4:=fun hu=>k252 a0 hu
   let p5:=fun hu=>k390 p3 hu p4 a3
   let p6:=nn (fun hu=>k57 hu p5 a4)
   let p7:=fun hu=>k324 hu p6
   let p8:=fun hu=>k94 a3 hu
   let p9:=fun hu=>k295 hu p6
   let p10:=nn (fun hu=>k46 hu p4 a1)
   let p11:=fun hu=>k184 hu p10
   let p12:=fun hu=>k82 a3 hu
   let p13:=fun hu=>k225 hu a0
   let p14:=nn (fun hu=>k19 p12 p13 hu)
   let p15:=fun hu=>k183 hu p14
   let p16:=nn (fun hu=>k11 p11 hu p15)
   let p17:=fun hu=>k188 p16 hu
   let p18:=nn (fun hu=>k59 hu p17 a2)
   let p19:=fun hu=>k321 hu p18
   let p20:=fun hu=>k80 a3 hu
   let p21:=fun hu=>k179 p16 hu
   let p22:=nn (fun hu=>k18 p20 p21 hu)
   let p23:=fun hu=>k223 p22 hu
   let p24:=nn (fun hu=>k44 p19 hu p23)
   let p25:=fun hu=>k319 p24 hu
   let p26:=fun hu=>k96 a3 hu
   let p27:=fun hu=>k393 hu p25 p26 a5
   let p28:=nn (fun hu=>k37 p9 p27 hu)
   let p29:=fun hu=>k274 hu p28
   let p30:=nn (fun hu=>k29 p8 hu p29)
   let p31:=fun hu=>k276 p30 hu
   let p32:=nn (fun hu=>k45 p7 p31 hu)
   let p33:=fun hu=>k202 hu p32
   let p34:=fun hu=>k86 a3 hu
   let p35:=fun hu=>k388 hu p0 p33 p34
   let p36:=fun hu=>k88 a3 hu
   let p37:=fun hu=>k389 hu p33 p31 p36
   let p38:=fun hu=>k148 hu p3
   k6 p35 p37 p38
  have k397:c 48 = 1 → c 43 ≠ 1 → c 24 ≠ 0 → c 12 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k345 hu a0
   let p1:=nn (fun hu=>k55 a4 p0 hu)
   let p2:=fun hu=>k342 hu p1
   let p3:=nn (fun hu=>k53 hu a1 p2)
   let p4:=fun hu=>k209 hu p3
   let p5:=nn (fun hu=>k16 p4 hu a3)
   let p6:=fun hu=>k204 p5 hu
   let p7:=fun hu=>k318 hu p3
   let p8:=fun hu=>k322 hu a0
   let p9:=nn (fun hu=>k44 p7 p8 hu)
   let p10:=fun hu=>k271 hu p9
   k28 a2 p6 p10
  have k398:c 43 ≠ 1 → c 9 ≠ 1 → c 48 ≠ 2 → c 24 ≠ 0 → c 14 ≠ 0 → c 12 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k397 hu a0 a3 a5 a6
   let p1:=nn (fun hu=>k59 hu p0 a2)
   let p2:=fun hu=>k321 hu p1
   let p3:=fun hu=>k187 hu p1
   let p4:=nn (fun hu=>k11 p3 a1 hu)
   let p5:=fun hu=>k180 p4 hu
   let p6:=nn (fun hu=>k18 a4 hu p5)
   let p7:=fun hu=>k222 p6 hu
   let p8:=nn (fun hu=>k44 p2 p7 hu)
   let p9:=fun hu=>k320 p8 hu
   let p10:=nn (fun hu=>k53 hu a0 p9)
   let p11:=fun hu=>k209 hu p10
   let p12:=fun hu=>k271 hu p8
   let p13:=nn (fun hu=>k28 a3 hu p12)
   let p14:=fun hu=>k204 hu p13
   k16 p11 p14 a5
  have k399:c 41 = 2 → c 20 ≠ 1 → c 37 ≠ 2 → c 48 ≠ 2 → c 31 ≠ 0 → c 25 ≠ 0 → c 24 ≠ 0 → c 18 ≠ 0 → c 14 ≠ 0 → c 13 ≠ 0 → c 47 ≠ 2 → c 12 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k256 hu a0
   let p1:=nn (fun hu=>k24 hu a1 p0)
   let p2:=fun hu=>k251 p1 hu
   let p3:=nn (fun hu=>k46 p2 hu a2)
   let p4:=fun hu=>k185 hu p3
   let p5:=nn (fun hu=>k398 hu p4 a3 a6 a8 a11 a12)
   let p6:=fun hu=>k210 hu p5
   let p7:=nn (fun hu=>k16 hu p6 a11)
   let p8:=fun hu=>k206 p7 hu
   let p9:=fun hu=>k299 hu p5
   let p10:=nn (fun hu=>k39 a4 p9 hu)
   let p11:=fun hu=>k294 hu p10
   let p12:=nn (fun hu=>k37 p8 hu p11)
   let p13:=fun hu=>k296 p12 hu
   let p14:=nn (fun hu=>k57 hu p13 a10)
   let p15:=fun hu=>k324 hu p14
   let p16:=fun hu=>k248 p1 hu
   let p17:=fun hu=>k219 hu p3
   let p18:=nn (fun hu=>k17 a9 p17 hu)
   let p19:=fun hu=>k217 p18 hu
   let p20:=nn (fun hu=>k31 p16 hu p19)
   let p21:=fun hu=>k144 hu p20
   let p22:=fun hu=>k148 hu a0
   let p23:=nn (fun hu=>k6 hu p21 p22)
   let p24:=fun hu=>k137 p23 hu
   let p25:=fun hu=>k238 hu p20
   let p26:=nn (fun hu=>k22 a7 p25 hu)
   let p27:=fun hu=>k196 hu p26
   let p28:=nn (fun hu=>k14 p24 hu p27)
   let p29:=fun hu=>k201 p28 hu
   let p30:=fun hu=>k273 hu p12
   let p31:=nn (fun hu=>k29 a5 p30 hu)
   let p32:=fun hu=>k277 p31 hu
   k45 p15 p29 p32
  have k400:c 27 = 2 → c 20 ≠ 1 → c 37 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k250 hu a0
   let p1:=nn (fun hu=>k24 hu a1 p0)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k217 hu a0
   let p4:=nn (fun hu=>k17 a3 hu p3)
   let p5:=fun hu=>k219 p4 hu
   k46 p2 p5 a2
  have k401:c 36 = 1 → c 27 ≠ 2 → c 4 ≠ 1 → c 0 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k86 a3 hu
   let p1:=fun hu=>k88 a3 hu
   let p2:=fun hu=>k264 hu a0
   let p3:=nn (fun hu=>k26 p1 p2 hu)
   let p4:=fun hu=>k142 hu p3
   let p5:=nn (fun hu=>k6 hu a2 p4)
   let p6:=fun hu=>k143 p5 hu
   let p7:=nn (fun hu=>k31 p6 hu a1)
   let p8:=fun hu=>k238 hu p7
   let p9:=fun hu=>k137 p5 hu
   let p10:=fun hu=>k201 hu a0
   let p11:=nn (fun hu=>k14 p9 p10 hu)
   let p12:=fun hu=>k196 p11 hu
   k22 p0 p8 p12
  have k402:c 43 = 1 → c 30 ≠ 1 → c 31 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 hu a0
   let p1:=nn (fun hu=>k16 hu p0 a3)
   let p2:=fun hu=>k206 p1 hu
   let p3:=fun hu=>k299 hu a0
   let p4:=nn (fun hu=>k39 a2 p3 hu)
   let p5:=fun hu=>k294 hu p4
   k37 p2 a1 p5
  have k403:c 9 = 1 → c 20 ≠ 1 → c 37 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k12 a0 hu
   let p1:=fun hu=>k391 hu a1 p0 a3
   let p2:=fun hu=>k185 a0 hu
   k46 p1 p2 a2
  have k404:c 37 ≠ 2 → c 0 = 0 → c 47 ≠ 2 → c 12 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k395 hu a1 a2 a3 a4
   let p1:=fun hu=>k396 hu a0 p0 a1 a2 a3
   let p2:=fun hu=>k82 a1 hu
   let p3:=fun hu=>k403 hu p1 a0 p2
   let p4:=fun hu=>k92 a1 hu
   let p5:=fun hu=>k80 a1 hu
   let p6:=nn (fun hu=>k398 hu p3 p0 p4 p5 a3 a4)
   let p7:=fun hu=>k96 a1 hu
   let p8:=nn (fun hu=>k402 p6 hu p7 a3)
   let p9:=fun hu=>k296 p8 hu
   let p10:=nn (fun hu=>k57 hu p9 a2)
   let p11:=fun hu=>k324 hu p10
   let p12:=fun hu=>k78 a1 hu
   let p13:=fun hu=>k400 hu p1 a0 p12
   let p14:=fun hu=>k104 a1 hu
   let p15:=fun hu=>k94 a1 hu
   let p16:=fun hu=>k86 a1 hu
   let p17:=fun hu=>k399 hu p1 a0 p0 p7 p15 p4 p16 p5 p12 a2 a3 a4
   let p18:=nn (fun hu=>k51 p14 hu p17)
   let p19:=fun hu=>k147 hu p18
   let p20:=fun hu=>k401 hu p13 p19 a1
   let p21:=fun hu=>k273 hu p8
   let p22:=nn (fun hu=>k29 p15 p21 hu)
   let p23:=fun hu=>k277 p22 hu
   k45 p11 p20 p23
  have k405:c 47 = 0 → c 30 ≠ 1 → c 37 = 2 → c 0 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k324 hu a0
   let p1:=fun hu=>k94 a3 hu
   let p2:=fun hu=>k295 hu a0
   let p3:=nn (fun hu=>k37 p2 a1 hu)
   let p4:=fun hu=>k274 hu p3
   let p5:=nn (fun hu=>k29 p1 hu p4)
   let p6:=fun hu=>k276 p5 hu
   let p7:=nn (fun hu=>k45 p0 p6 hu)
   let p8:=fun hu=>k202 hu p7
   let p9:=fun hu=>k88 a3 hu
   let p10:=fun hu=>k389 hu p8 p6 p9
   k394 a2 p10 p8 a3
  have k406:c 53 = 2 → c 45 ≠ 0 → c 0 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k107 hu a0
   let p1:=nn (fun hu=>k2 hu a2 p0)
   let p2:=fun hu=>k349 hu a0
   let p3:=fun hu=>k214 hu a0
   let p4:=nn (fun hu=>k404 hu p1 p2 p3 a1)
   let p5:=fun hu=>k104 p1 hu
   let p6:=fun hu=>k84 p1 hu
   let p7:=fun hu=>k233 hu p4
   let p8:=nn (fun hu=>k21 p6 hu p7)
   let p9:=fun hu=>k235 p8 hu
   let p10:=fun hu=>k395 hu p1 p2 p3 a1
   let p11:=nn (fun hu=>k59 hu p9 p10)
   let p12:=fun hu=>k321 hu p11
   let p13:=fun hu=>k80 p1 hu
   let p14:=fun hu=>k187 hu p11
   let p15:=fun hu=>k186 hu p4
   let p16:=nn (fun hu=>k11 p14 hu p15)
   let p17:=fun hu=>k179 p16 hu
   let p18:=nn (fun hu=>k18 p13 p17 hu)
   let p19:=fun hu=>k223 p18 hu
   let p20:=nn (fun hu=>k44 p12 hu p19)
   let p21:=fun hu=>k319 p20 hu
   let p22:=fun hu=>k96 p1 hu
   let p23:=fun hu=>k393 hu p21 p22 p3
   let p24:=fun hu=>k405 hu p23 p4 p1
   let p25:=nn (fun hu=>k57 p24 hu p2)
   let p26:=fun hu=>k47 hu p4
   let p27:=fun hu=>k390 hu p25 p26 p1
   let p28:=nn (fun hu=>k51 p5 hu p27)
   let p29:=fun hu=>k147 hu p28
   let p30:=fun hu=>k90 p1 hu
   let p31:=fun hu=>k267 hu p25
   let p32:=nn (fun hu=>k27 p30 p31 hu)
   let p33:=fun hu=>k199 hu p32
   k394 p4 p29 p33 p1
  have k407:c 30 ≠ 1 → c 30 ≠ 0 → c 12 ≠ 2 → c 47 ≠ 1 → c 0 = 0 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k37 a1 a0 hu)
   let p1:=fun hu=>k297 p0 hu
   let p2:=nn (fun hu=>k404 hu a4 p1 a2 a5)
   let p3:=fun hu=>k405 hu a0 p2 a4
   k57 p3 a3 p1
  have k408:c 37 = 2 → c 48 ≠ 2 → c 35 ≠ 1 → c 0 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k80 a3 hu
   let p1:=fun hu=>k84 a3 hu
   let p2:=fun hu=>k233 hu a0
   let p3:=nn (fun hu=>k21 p1 hu p2)
   let p4:=fun hu=>k235 p3 hu
   let p5:=nn (fun hu=>k59 hu p4 a1)
   let p6:=fun hu=>k187 hu p5
   let p7:=fun hu=>k186 hu a0
   let p8:=nn (fun hu=>k11 p6 hu p7)
   let p9:=fun hu=>k179 p8 hu
   let p10:=fun hu=>k321 hu p5
   let p11:=nn (fun hu=>k44 p10 a2 hu)
   let p12:=fun hu=>k223 hu p11
   k18 p0 p9 p12
  have k409:c 9 = 1 → c 48 ≠ 2 → c 35 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k188 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a1)
   let p2:=fun hu=>k321 hu p1
   let p3:=fun hu=>k179 a0 hu
   let p4:=nn (fun hu=>k18 a3 p3 hu)
   let p5:=fun hu=>k223 p4 hu
   k44 p2 a2 p5
  have k410:c 4 ≠ 1 → c 27 ≠ 2 → c 11 ≠ 1 → c 36 ≠ 2 → c 0 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k401 hu a1 a0 a4
   let p1:=nn (fun hu=>k45 hu p0 a3)
   let p2:=fun hu=>k200 hu p1
   let p3:=nn (fun hu=>k14 p2 a2 hu)
   let p4:=fun hu=>k139 hu p3
   let p5:=nn (fun hu=>k6 hu a0 p4)
   let p6:=fun hu=>k143 p5 hu
   let p7:=fun hu=>k86 a4 hu
   let p8:=fun hu=>k196 p3 hu
   let p9:=nn (fun hu=>k22 p7 hu p8)
   let p10:=fun hu=>k238 p9 hu
   k31 p6 p10 a1
  have k411:c 20 ≠ 1 → c 11 ≠ 1 → c 37 ≠ 2 → c 36 ≠ 2 → c 0 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k78 a4 hu
   let p1:=fun hu=>k400 hu a0 a2 p0
   let p2:=nn (fun hu=>k410 hu p1 a1 a3 a4)
   let p3:=fun hu=>k144 p2 hu
   let p4:=nn (fun hu=>k31 hu p3 p1)
   let p5:=fun hu=>k248 hu p4
   let p6:=fun hu=>k104 a4 hu
   let p7:=fun hu=>k147 p2 hu
   let p8:=nn (fun hu=>k51 p6 p7 hu)
   let p9:=fun hu=>k256 hu p8
   k24 p5 a0 p9
  have k412:c 12 ≠ 2 → c 47 ≠ 1 → c 12 ≠ 1 → c 0 = 0 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k90 a3 hu
   let p1:=nn (fun hu=>k16 hu a2 a0)
   let p2:=fun hu=>k206 p1 hu
   let p3:=nn (fun hu=>k407 hu p2 a0 a1 a3 a4)
   let p4:=fun hu=>k96 a3 hu
   let p5:=nn (fun hu=>k393 p3 hu p4 a0)
   let p6:=fun hu=>k341 p5 hu
   let p7:=nn (fun hu=>k55 a4 p6 hu)
   let p8:=fun hu=>k346 p7 hu
   let p9:=fun hu=>k319 hu p5
   let p10:=fun hu=>k408 hu p8 p9 a3
   let p11:=nn (fun hu=>k404 p10 a3 hu a0 a4)
   let p12:=fun hu=>k268 hu p11
   let p13:=nn (fun hu=>k27 p0 hu p12)
   let p14:=fun hu=>k198 hu p13
   let p15:=fun hu=>k94 a3 hu
   let p16:=fun hu=>k273 hu p3
   let p17:=nn (fun hu=>k29 p15 p16 hu)
   let p18:=fun hu=>k277 p17 hu
   let p19:=nn (fun hu=>k411 hu p14 p10 p18 a3)
   let p20:=fun hu=>k252 p19 hu
   let p21:=nn (fun hu=>k46 hu p20 p10)
   let p22:=fun hu=>k184 hu p21
   let p23:=fun hu=>k80 a3 hu
   let p24:=fun hu=>k409 hu p8 p9 p23
   let p25:=fun hu=>k82 a3 hu
   let p26:=fun hu=>k225 hu p19
   let p27:=nn (fun hu=>k19 p25 p26 hu)
   let p28:=fun hu=>k183 hu p27
   k11 p22 p24 p28
  have k413:c 48 = 2 → c 35 ≠ 1 → c 43 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k323 hu a0
   let p1:=nn (fun hu=>k44 hu a1 p0)
   let p2:=fun hu=>k318 p1 hu
   let p3:=fun hu=>k346 hu a0
   let p4:=nn (fun hu=>k55 a3 hu p3)
   let p5:=fun hu=>k341 hu p4
   k53 p2 p5 a2
  have k414:c 36 = 2 → c 30 ≠ 2 → c 47 ≠ 1 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k326 a0 hu
   let p1:=nn (fun hu=>k57 hu a2 p0)
   let p2:=fun hu=>k295 hu p1
   let p3:=fun hu=>k277 hu a0
   let p4:=nn (fun hu=>k29 a3 hu p3)
   let p5:=fun hu=>k273 p4 hu
   k37 p2 p5 a1
  have k415:c 20 = 1 → c 37 ≠ 2 → c 9 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k252 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a1)
   let p2:=fun hu=>k184 hu p1
   let p3:=fun hu=>k225 hu a0
   let p4:=nn (fun hu=>k19 a3 p3 hu)
   let p5:=fun hu=>k183 hu p4
   k11 p2 a2 p5
  have k416:c 11 = 1 → c 36 ≠ 2 → c 47 ≠ 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k201 a0 hu
   let p1:=nn (fun hu=>k45 hu p0 a1)
   let p2:=fun hu=>k324 p1 hu
   let p3:=fun hu=>k198 a0 hu
   let p4:=nn (fun hu=>k27 a3 p3 hu)
   let p5:=fun hu=>k268 p4 hu
   k57 p2 a2 p5
  have k417:c 0 = 0 → c 53 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k106 a0 hu
   let p1:=nn (fun hu=>k66 p0 hu a1)
   let p2:=fun hu=>k348 hu p1
   let p3:=fun hu=>k213 hu p1
   let p4:=nn (fun hu=>k412 hu p2 p3 a0 a2)
   let p5:=fun hu=>k208 p4 hu
   let p6:=fun hu=>k94 a0 hu
   let p7:=fun hu=>k414 hu p5 p2 p6
   let p8:=fun hu=>k90 a0 hu
   let p9:=fun hu=>k416 hu p7 p2 p8
   let p10:=fun hu=>k92 a0 hu
   let p11:=fun hu=>k205 p4 hu
   let p12:=nn (fun hu=>k28 p10 hu p11)
   let p13:=fun hu=>k270 p12 hu
   let p14:=fun hu=>k211 p4 hu
   let p15:=fun hu=>k413 hu p13 p14 a2
   let p16:=fun hu=>k408 hu p15 p13 a0
   let p17:=nn (fun hu=>k411 hu p9 p16 p7 a0)
   let p18:=fun hu=>k80 a0 hu
   let p19:=fun hu=>k409 hu p15 p13 p18
   let p20:=fun hu=>k82 a0 hu
   k415 p17 p16 p19 p20
  have k418:c 21 = 0 → c 57 = 2 → c 58 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k359 hu a2
   let p1:=fun hu=>k357 hu a1
   let p2:=nn (fun hu=>k70 hu p0 p1)
   let p3:=fun hu=>k169 hu p2
   let p4:=fun hu=>k315 hu p2
   let p5:=fun hu=>k257 a0 hu
   let p6:=fun hu=>k109 hu a2
   let p7:=fun hu=>k406 hu p5 p6
   let p8:=fun hu=>k417 hu p7 p5
   let p9:=nn (fun hu=>k2 p8 p6 hu)
   let p10:=fun hu=>k100 p9 hu
   let p11:=nn (fun hu=>k42 p4 hu p10)
   let p12:=fun hu=>k313 p11 hu
   let p13:=fun hu=>k352 hu a1
   let p14:=nn (fun hu=>k63 hu p12 p13)
   let p15:=fun hu=>k285 hu p14
   let p16:=fun hu=>k259 a0 hu
   let p17:=fun hu=>k310 p11 hu
   let p18:=nn (fun hu=>k60 p16 p17 hu)
   let p19:=fun hu=>k284 hu p18
   let p20:=nn (fun hu=>k33 p15 hu p19)
   let p21:=fun hu=>k164 hu p20
   let p22:=fun hu=>k301 hu p14
   let p23:=fun hu=>k305 hu a2
   let p24:=nn (fun hu=>k40 p22 p23 hu)
   let p25:=fun hu=>k168 hu p24
   k8 p3 p21 p25
  have k419:c 36 = 0 → c 11 ≠ 1 → c 4 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k263 hu a0
   let p1:=nn (fun hu=>k26 p0 hu a3)
   let p2:=fun hu=>k141 hu p1
   let p3:=fun hu=>k200 hu a0
   let p4:=nn (fun hu=>k14 p3 a1 hu)
   let p5:=fun hu=>k139 hu p4
   k6 a2 p2 p5
  have k420:c 35 = 0 → c 9 ≠ 0 → c 48 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k221 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a3)
   let p2:=fun hu=>k179 hu p1
   let p3:=fun hu=>k321 a0 hu
   let p4:=nn (fun hu=>k59 p3 a2 hu)
   let p5:=fun hu=>k189 hu p4
   k11 a1 p2 p5
  have k421:c 12 = 2 → c 30 ≠ 0 → c 43 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=nn (fun hu=>k53 hu a2 p0)
   let p2:=fun hu=>k298 hu p1
   let p3:=fun hu=>k208 a0 hu
   let p4:=nn (fun hu=>k37 a1 hu p3)
   let p5:=fun hu=>k293 p4 hu
   k39 p2 p5 a3
  have k422:c 12 = 0 → c 35 ≠ 0 → c 43 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=nn (fun hu=>k28 p0 hu a3)
   let p2:=fun hu=>k270 p1 hu
   let p3:=fun hu=>k209 a0 hu
   let p4:=nn (fun hu=>k53 p3 a2 hu)
   let p5:=fun hu=>k320 hu p4
   k44 a1 p2 p5
  have k423:c 36 = 1 → c 12 ≠ 0 → c 43 ≠ 1 → c 0 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k276 hu a0
   let p1:=fun hu=>k95 a3 hu
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k272 p2 hu
   let p4:=fun hu=>k97 a3 hu
   let p5:=fun hu=>k421 hu p3 a2 p4
   let p6:=nn (fun hu=>k16 a1 hu p5)
   let p7:=fun hu=>k213 p6 hu
   let p8:=fun hu=>k107 a3 hu
   let p9:=nn (fun hu=>k66 hu p7 p8)
   let p10:=fun hu=>k347 hu p9
   let p11:=fun hu=>k325 a0 hu
   let p12:=fun hu=>k207 p6 hu
   let p13:=nn (fun hu=>k37 p3 p12 hu)
   let p14:=fun hu=>k297 p13 hu
   k57 p10 p11 p14
  have k424:c 20 = 1 → c 36 ≠ 2 → c 45 = 1 → c 0 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k225 hu a0
   let p1:=fun hu=>k83 a3 hu
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k181 hu p2
   let p4:=fun hu=>k345 a2 hu
   let p5:=fun hu=>k81 a3 hu
   let p6:=fun hu=>k420 hu p3 p4 p5
   let p7:=fun hu=>k341 hu a2
   let p8:=fun hu=>k93 a3 hu
   let p9:=fun hu=>k422 hu p6 p7 p8
   let p10:=fun hu=>k423 hu p9 p7 a3
   let p11:=nn (fun hu=>k45 hu p10 a1)
   let p12:=fun hu=>k255 a0 hu
   let p13:=fun hu=>k105 a3 hu
   let p14:=nn (fun hu=>k51 hu p12 p13)
   let p15:=fun hu=>k146 hu p14
   let p16:=fun hu=>k89 a3 hu
   let p17:=nn (fun hu=>k419 p11 hu p15 p16)
   let p18:=fun hu=>k195 p17 hu
   let p19:=fun hu=>k87 a3 hu
   let p20:=nn (fun hu=>k22 hu p18 p19)
   let p21:=fun hu=>k237 p20 hu
   let p22:=fun hu=>k249 a0 hu
   let p23:=fun hu=>k138 hu p17
   let p24:=nn (fun hu=>k6 p15 p23 hu)
   let p25:=fun hu=>k145 p24 hu
   k31 p21 p22 p25
  have k425:c 37 = 1 → c 9 ≠ 0 → c 48 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k232 hu a0
   let p1:=nn (fun hu=>k21 hu p0 a3)
   let p2:=fun hu=>k234 p1 hu
   let p3:=fun hu=>k185 hu a0
   let p4:=nn (fun hu=>k11 a1 p3 hu)
   let p5:=fun hu=>k189 p4 hu
   k59 p2 a2 p5
  have k426:c 27 = 0 → c 36 = 0 → c 0 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k143 hu a0
   let p1:=fun hu=>k89 a2 hu
   let p2:=nn (fun hu=>k419 a1 hu p0 p1)
   let p3:=fun hu=>k237 hu a0
   let p4:=fun hu=>k87 a2 hu
   let p5:=nn (fun hu=>k22 p3 hu p4)
   k195 p2 p5
  have k427:c 13 ≠ 0 → c 27 ≠ 0 → c 20 ≠ 1 → c 37 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k17 a0 hu a4)
   let p1:=fun hu=>k216 p0 hu
   let p2:=fun hu=>k400 hu a2 a3 a0
   k31 a1 p1 p2
  have k428:c 12 ≠ 0 → c 20 ≠ 1 → c 36 ≠ 2 → c 37 ≠ 2 → c 48 ≠ 1 → c 43 ≠ 1 → c 45 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k423 hu a0 a5 a7
   let p1:=nn (fun hu=>k45 hu p0 a2)
   let p2:=fun hu=>k426 hu p1 a7
   let p3:=fun hu=>k79 a7 hu
   let p4:=nn (fun hu=>k427 hu p2 a1 a3 p3)
   let p5:=fun hu=>k218 p4 hu
   let p6:=nn (fun hu=>k46 p5 hu a3)
   let p7:=fun hu=>k85 a7 hu
   let p8:=nn (fun hu=>k425 p6 hu a4 p7)
   let p9:=fun hu=>k187 p8 hu
   let p10:=nn (fun hu=>k59 p9 a4 hu)
   let p11:=fun hu=>k178 p8 hu
   let p12:=fun hu=>k81 a7 hu
   let p13:=nn (fun hu=>k18 p11 hu p12)
   let p14:=fun hu=>k222 p13 hu
   let p15:=nn (fun hu=>k413 p10 p14 hu a6)
   let p16:=fun hu=>k211 hu p15
   let p17:=nn (fun hu=>k16 a0 hu p16)
   let p18:=fun hu=>k323 hu p10
   let p19:=nn (fun hu=>k44 hu p14 p18)
   let p20:=fun hu=>k269 hu p19
   let p21:=fun hu=>k93 a7 hu
   let p22:=nn (fun hu=>k28 p20 hu p21)
   k204 p17 p22
  have k429:c 36 = 0 → c 47 ≠ 1 → c 30 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k275 hu a0
   let p1:=nn (fun hu=>k29 p0 hu a3)
   let p2:=fun hu=>k273 p1 hu
   let p3:=fun hu=>k324 a0 hu
   let p4:=nn (fun hu=>k57 p3 a1 hu)
   let p5:=fun hu=>k297 hu p4
   k37 a2 p2 p5
  have k430:c 27 = 1 → c 4 ≠ 0 → c 11 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 hu a0
   let p1:=nn (fun hu=>k22 hu p0 a3)
   let p2:=fun hu=>k194 hu p1
   let p3:=fun hu=>k144 hu a0
   let p4:=nn (fun hu=>k6 a1 p3 hu)
   let p5:=fun hu=>k139 p4 hu
   k14 p2 a2 p5
  have k431:c 36 ≠ 2 → c 37 ≠ 2 → c 45 = 1 → c 45 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k424 hu a0 a2 a4
   let p1:=fun hu=>k345 a2 hu
   let p2:=fun hu=>k341 hu a2
   let p3:=nn (fun hu=>k428 hu p0 a0 a1 p1 p2 a3 a4)
   let p4:=fun hu=>k93 a4 hu
   let p5:=nn (fun hu=>k422 p3 hu p2 p4)
   let p6:=fun hu=>k81 a4 hu
   let p7:=nn (fun hu=>k420 p5 hu p1 p6)
   let p8:=fun hu=>k184 p7 hu
   let p9:=nn (fun hu=>k46 p8 hu a1)
   let p10:=fun hu=>k219 hu p9
   let p11:=fun hu=>k79 a4 hu
   let p12:=nn (fun hu=>k17 hu p10 p11)
   let p13:=fun hu=>k215 p12 hu
   let p14:=fun hu=>k212 p3 hu
   let p15:=fun hu=>k107 a4 hu
   let p16:=nn (fun hu=>k66 p14 hu p15)
   let p17:=fun hu=>k348 hu p16
   let p18:=fun hu=>k206 p3 hu
   let p19:=fun hu=>k95 a4 hu
   let p20:=fun hu=>k429 hu p17 p18 p19
   let p21:=nn (fun hu=>k45 p20 hu a0)
   let p22:=fun hu=>k264 hu p21
   let p23:=fun hu=>k89 a4 hu
   let p24:=nn (fun hu=>k26 hu p22 p23)
   let p25:=fun hu=>k140 hu p24
   let p26:=fun hu=>k201 hu p21
   let p27:=fun hu=>k87 a4 hu
   let p28:=fun hu=>k430 hu p25 p26 p27
   let p29:=nn (fun hu=>k31 p13 p28 hu)
   let p30:=fun hu=>k250 hu p29
   let p31:=nn (fun hu=>k24 hu p0 p30)
   let p32:=fun hu=>k254 p31 hu
   let p33:=fun hu=>k145 hu p29
   let p34:=nn (fun hu=>k6 p25 hu p33)
   let p35:=fun hu=>k147 p34 hu
   let p36:=fun hu=>k105 a4 hu
   k51 p32 p35 p36
  have k432:c 11 = 0 → c 27 = 2 → c 47 ≠ 2 → c 45 = 1 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=fun hu=>k91 a4 hu
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k267 p2 hu
   let p4:=nn (fun hu=>k57 hu p3 a2)
   let p5:=fun hu=>k347 p4 hu
   let p6:=fun hu=>k107 a4 hu
   let p7:=nn (fun hu=>k66 p5 hu p6)
   let p8:=fun hu=>k213 hu p7
   let p9:=fun hu=>k295 hu p4
   let p10:=fun hu=>k341 hu a3
   let p11:=fun hu=>k97 a4 hu
   let p12:=fun hu=>k421 hu p9 p10 p11
   let p13:=nn (fun hu=>k16 hu p8 p12)
   let p14:=fun hu=>k137 hu a0
   let p15:=fun hu=>k145 hu a1
   let p16:=nn (fun hu=>k6 p14 hu p15)
   let p17:=fun hu=>k147 p16 hu
   let p18:=fun hu=>k105 a4 hu
   let p19:=nn (fun hu=>k51 hu p17 p18)
   let p20:=fun hu=>k254 hu p19
   let p21:=fun hu=>k250 hu a1
   let p22:=nn (fun hu=>k24 p20 hu p21)
   let p23:=fun hu=>k225 hu p22
   let p24:=fun hu=>k83 a4 hu
   let p25:=nn (fun hu=>k19 hu p23 p24)
   let p26:=fun hu=>k181 hu p25
   let p27:=fun hu=>k345 a3 hu
   let p28:=fun hu=>k81 a4 hu
   let p29:=fun hu=>k420 hu p26 p27 p28
   let p30:=fun hu=>k93 a4 hu
   k422 p13 p29 p10 p30
  have k433:c 27 = 2 → c 27 ≠ 0 → c 37 ≠ 2 → c 45 = 1 → c 45 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k431 hu a2 a3 a4 a5)
   let p1:=fun hu=>k326 p0 hu
   let p2:=fun hu=>k432 hu a0 p1 a3 a5
   let p3:=fun hu=>k202 hu p0
   let p4:=nn (fun hu=>k14 p2 hu p3)
   let p5:=fun hu=>k198 p4 hu
   let p6:=fun hu=>k91 a5 hu
   let p7:=nn (fun hu=>k27 hu p5 p6)
   let p8:=fun hu=>k266 p7 hu
   let p9:=nn (fun hu=>k57 p8 hu p1)
   let p10:=fun hu=>k348 p9 hu
   let p11:=fun hu=>k107 a5 hu
   let p12:=nn (fun hu=>k66 hu p10 p11)
   let p13:=fun hu=>k212 hu p12
   let p14:=fun hu=>k138 hu p4
   let p15:=fun hu=>k145 hu a0
   let p16:=nn (fun hu=>k6 hu p14 p15)
   let p17:=fun hu=>k146 p16 hu
   let p18:=fun hu=>k105 a5 hu
   let p19:=nn (fun hu=>k51 p17 hu p18)
   let p20:=fun hu=>k255 hu p19
   let p21:=nn (fun hu=>k400 a0 p20 a2 hu)
   let p22:=fun hu=>k218 p21 hu
   let p23:=nn (fun hu=>k46 p22 hu a2)
   let p24:=fun hu=>k345 a3 hu
   let p25:=fun hu=>k85 a5 hu
   let p26:=nn (fun hu=>k425 p23 hu p24 p25)
   let p27:=fun hu=>k187 p26 hu
   let p28:=nn (fun hu=>k59 p27 p24 hu)
   let p29:=fun hu=>k178 p26 hu
   let p30:=fun hu=>k81 a5 hu
   let p31:=nn (fun hu=>k18 p29 hu p30)
   let p32:=fun hu=>k222 p31 hu
   let p33:=nn (fun hu=>k413 p28 p32 hu a4)
   let p34:=fun hu=>k211 hu p33
   let p35:=nn (fun hu=>k16 p13 hu p34)
   let p36:=fun hu=>k323 hu p28
   let p37:=nn (fun hu=>k44 hu p32 p36)
   let p38:=fun hu=>k269 hu p37
   let p39:=fun hu=>k93 a5 hu
   let p40:=nn (fun hu=>k28 p38 hu p39)
   k204 p35 p40
  have k434:c 27 = 1 → c 47 ≠ 2 → c 11 ≠ 2 → c 37 ≠ 2 → c 48 ≠ 1 → c 45 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k238 hu a0
   let p1:=fun hu=>k87 a6 hu
   let p2:=nn (fun hu=>k22 hu p0 p1)
   let p3:=fun hu=>k194 hu p2
   let p4:=nn (fun hu=>k14 p3 hu a2)
   let p5:=fun hu=>k198 p4 hu
   let p6:=fun hu=>k91 a6 hu
   let p7:=nn (fun hu=>k27 hu p5 p6)
   let p8:=fun hu=>k266 p7 hu
   let p9:=nn (fun hu=>k57 p8 hu a1)
   let p10:=fun hu=>k348 p9 hu
   let p11:=fun hu=>k107 a6 hu
   let p12:=nn (fun hu=>k66 hu p10 p11)
   let p13:=fun hu=>k212 hu p12
   let p14:=fun hu=>k32 hu a0
   let p15:=fun hu=>k249 hu a0
   let p16:=fun hu=>k79 a6 hu
   let p17:=nn (fun hu=>k427 hu p14 p15 a3 p16)
   let p18:=fun hu=>k218 p17 hu
   let p19:=nn (fun hu=>k46 p18 hu a3)
   let p20:=fun hu=>k85 a6 hu
   let p21:=nn (fun hu=>k425 p19 hu a4 p20)
   let p22:=fun hu=>k187 p21 hu
   let p23:=nn (fun hu=>k59 p22 a4 hu)
   let p24:=fun hu=>k178 p21 hu
   let p25:=fun hu=>k81 a6 hu
   let p26:=nn (fun hu=>k18 p24 hu p25)
   let p27:=fun hu=>k222 p26 hu
   let p28:=nn (fun hu=>k413 p23 p27 hu a5)
   let p29:=fun hu=>k211 hu p28
   let p30:=nn (fun hu=>k16 p13 hu p29)
   let p31:=fun hu=>k323 hu p23
   let p32:=nn (fun hu=>k44 hu p27 p31)
   let p33:=fun hu=>k269 hu p32
   let p34:=fun hu=>k93 a6 hu
   let p35:=nn (fun hu=>k28 p33 hu p34)
   k204 p30 p35
  have k435:c 27 = 0 → c 47 ≠ 2 → c 11 ≠ 2 → c 37 ≠ 2 → c 45 = 1 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k215 hu a0
   let p1:=fun hu=>k79 a5 hu
   let p2:=nn (fun hu=>k17 p0 hu p1)
   let p3:=fun hu=>k219 p2 hu
   let p4:=nn (fun hu=>k46 hu p3 a3)
   let p5:=fun hu=>k184 hu p4
   let p6:=fun hu=>k345 a4 hu
   let p7:=fun hu=>k81 a5 hu
   let p8:=fun hu=>k420 hu p5 p6 p7
   let p9:=fun hu=>k341 hu a4
   let p10:=fun hu=>k93 a5 hu
   let p11:=fun hu=>k422 hu p8 p9 p10
   let p12:=fun hu=>k237 hu a0
   let p13:=fun hu=>k87 a5 hu
   let p14:=nn (fun hu=>k22 p12 hu p13)
   let p15:=fun hu=>k195 hu p14
   let p16:=nn (fun hu=>k14 hu p15 a2)
   let p17:=fun hu=>k197 p16 hu
   let p18:=fun hu=>k91 a5 hu
   let p19:=nn (fun hu=>k27 p17 hu p18)
   let p20:=fun hu=>k267 p19 hu
   let p21:=nn (fun hu=>k57 hu p20 a1)
   let p22:=fun hu=>k295 hu p21
   let p23:=fun hu=>k97 a5 hu
   let p24:=fun hu=>k421 hu p22 p9 p23
   let p25:=nn (fun hu=>k16 p11 hu p24)
   let p26:=fun hu=>k347 p21 hu
   let p27:=fun hu=>k107 a5 hu
   let p28:=nn (fun hu=>k66 p26 hu p27)
   k213 p25 p28
  have k436:c 37 ≠ 2 → c 45 = 1 → c 45 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k431 hu a0 a1 a2 a3)
   let p1:=fun hu=>k326 p0 hu
   let p2:=fun hu=>k202 hu p0
   let p3:=fun hu=>k435 hu p1 p2 a0 a1 a3
   let p4:=fun hu=>k345 a1 hu
   let p5:=fun hu=>k434 hu p1 p2 a0 p4 a2 a3
   let p6:=nn (fun hu=>k31 p3 p5 hu)
   k433 p6 p3 a0 a1 a2 a3
  have k437:c 27 = 1 → c 47 ≠ 2 → c 11 ≠ 2 → c 20 ≠ 2 → c 9 ≠ 2 → c 48 ≠ 1 → c 45 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k238 hu a0
   let p1:=fun hu=>k87 a7 hu
   let p2:=nn (fun hu=>k22 hu p0 p1)
   let p3:=fun hu=>k194 hu p2
   let p4:=nn (fun hu=>k14 p3 hu a2)
   let p5:=fun hu=>k198 p4 hu
   let p6:=fun hu=>k91 a7 hu
   let p7:=nn (fun hu=>k27 hu p5 p6)
   let p8:=fun hu=>k266 p7 hu
   let p9:=nn (fun hu=>k57 p8 hu a1)
   let p10:=fun hu=>k348 p9 hu
   let p11:=fun hu=>k107 a7 hu
   let p12:=nn (fun hu=>k66 hu p10 p11)
   let p13:=fun hu=>k212 hu p12
   let p14:=fun hu=>k249 hu a0
   let p15:=nn (fun hu=>k24 hu p14 a3)
   let p16:=fun hu=>k224 hu p15
   let p17:=fun hu=>k83 a7 hu
   let p18:=nn (fun hu=>k19 p16 hu p17)
   let p19:=fun hu=>k182 hu p18
   let p20:=nn (fun hu=>k11 hu p19 a4)
   let p21:=fun hu=>k187 p20 hu
   let p22:=nn (fun hu=>k59 p21 a5 hu)
   let p23:=fun hu=>k178 p20 hu
   let p24:=fun hu=>k81 a7 hu
   let p25:=nn (fun hu=>k18 p23 hu p24)
   let p26:=fun hu=>k222 p25 hu
   let p27:=nn (fun hu=>k413 p22 p26 hu a6)
   let p28:=fun hu=>k211 hu p27
   let p29:=nn (fun hu=>k16 p13 hu p28)
   let p30:=fun hu=>k323 hu p22
   let p31:=nn (fun hu=>k44 hu p26 p30)
   let p32:=fun hu=>k269 hu p31
   let p33:=fun hu=>k93 a7 hu
   let p34:=nn (fun hu=>k28 p32 hu p33)
   k204 p29 p34
  have k438:c 47 ≠ 2 → c 11 ≠ 2 → c 27 ≠ 2 → c 20 ≠ 2 → c 9 ≠ 2 → c 48 ≠ 1 → c 43 ≠ 1 → c 45 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k437 hu a0 a1 a3 a4 a5 a7 a8
   let p1:=nn (fun hu=>k31 hu p0 a2)
   let p2:=fun hu=>k248 hu p1
   let p3:=nn (fun hu=>k24 p2 hu a3)
   let p4:=fun hu=>k225 hu p3
   let p5:=fun hu=>k83 a8 hu
   let p6:=nn (fun hu=>k19 hu p4 p5)
   let p7:=fun hu=>k181 hu p6
   let p8:=fun hu=>k81 a8 hu
   let p9:=fun hu=>k420 hu p7 a5 p8
   let p10:=fun hu=>k93 a8 hu
   let p11:=fun hu=>k422 hu p9 a6 p10
   let p12:=fun hu=>k237 hu p1
   let p13:=fun hu=>k87 a8 hu
   let p14:=nn (fun hu=>k22 p12 hu p13)
   let p15:=fun hu=>k195 hu p14
   let p16:=nn (fun hu=>k14 hu p15 a1)
   let p17:=fun hu=>k197 p16 hu
   let p18:=fun hu=>k91 a8 hu
   let p19:=nn (fun hu=>k27 p17 hu p18)
   let p20:=fun hu=>k267 p19 hu
   let p21:=nn (fun hu=>k57 hu p20 a0)
   let p22:=fun hu=>k295 hu p21
   let p23:=fun hu=>k97 a8 hu
   let p24:=fun hu=>k421 hu p22 a6 p23
   let p25:=nn (fun hu=>k16 p11 hu p24)
   let p26:=fun hu=>k347 p21 hu
   let p27:=fun hu=>k107 a8 hu
   let p28:=nn (fun hu=>k66 p26 hu p27)
   k213 p25 p28
  have k439:c 11 ≠ 2 → c 27 ≠ 2 → c 45 = 1 → c 45 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k436 hu a2 a3 a4)
   let p1:=fun hu=>k253 hu p0
   let p2:=fun hu=>k186 hu p0
   let p3:=fun hu=>k345 a2 hu
   let p4:=fun hu=>k341 hu a2
   let p5:=nn (fun hu=>k438 hu a0 a1 p1 p2 p3 p4 a3 a4)
   let p6:=fun hu=>k326 hu p5
   let p7:=fun hu=>k424 hu p6 a2 a4
   let p8:=nn (fun hu=>k24 hu p7 p1)
   let p9:=fun hu=>k248 p8 hu
   let p10:=nn (fun hu=>k31 p9 hu a1)
   let p11:=fun hu=>k238 hu p10
   let p12:=fun hu=>k87 a4 hu
   let p13:=nn (fun hu=>k22 hu p11 p12)
   let p14:=fun hu=>k194 hu p13
   let p15:=nn (fun hu=>k14 p14 hu a0)
   let p16:=fun hu=>k201 p15 hu
   let p17:=nn (fun hu=>k45 hu p16 p6)
   let p18:=fun hu=>k58 hu p5
   let p19:=fun hu=>k95 a4 hu
   let p20:=nn (fun hu=>k429 p17 p18 hu p19)
   let p21:=fun hu=>k206 hu p20
   let p22:=fun hu=>k224 hu p8
   let p23:=fun hu=>k83 a4 hu
   let p24:=nn (fun hu=>k19 p22 hu p23)
   let p25:=fun hu=>k182 hu p24
   let p26:=nn (fun hu=>k11 hu p25 p2)
   let p27:=fun hu=>k178 p26 hu
   let p28:=fun hu=>k81 a4 hu
   let p29:=nn (fun hu=>k18 p27 hu p28)
   let p30:=fun hu=>k222 p29 hu
   let p31:=fun hu=>k187 p26 hu
   let p32:=nn (fun hu=>k59 p31 p3 hu)
   let p33:=fun hu=>k323 hu p32
   let p34:=nn (fun hu=>k44 hu p30 p33)
   let p35:=fun hu=>k269 hu p34
   let p36:=fun hu=>k93 a4 hu
   let p37:=nn (fun hu=>k28 p35 hu p36)
   let p38:=fun hu=>k204 hu p37
   let p39:=nn (fun hu=>k413 p32 p30 hu a3)
   let p40:=fun hu=>k211 hu p39
   k16 p21 p38 p40
  have k440:c 27 ≠ 2 → c 45 = 1 → c 45 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k439 hu a0 a1 a2 a3)
   let p1:=fun hu=>k202 p0 hu
   let p2:=fun hu=>k424 hu p1 a1 a3
   let p3:=nn (fun hu=>k436 hu a1 a2 a3)
   let p4:=fun hu=>k253 hu p3
   let p5:=nn (fun hu=>k24 hu p2 p4)
   let p6:=fun hu=>k248 p5 hu
   let p7:=nn (fun hu=>k31 p6 hu a0)
   let p8:=fun hu=>k15 hu p0
   let p9:=fun hu=>k87 a3 hu
   let p10:=nn (fun hu=>k430 p7 hu p8 p9)
   let p11:=fun hu=>k140 p10 hu
   let p12:=fun hu=>k89 a3 hu
   let p13:=nn (fun hu=>k26 p11 hu p12)
   let p14:=fun hu=>k264 p13 hu
   let p15:=nn (fun hu=>k45 hu p14 p1)
   let p16:=fun hu=>k224 hu p5
   let p17:=fun hu=>k83 a3 hu
   let p18:=nn (fun hu=>k19 p16 hu p17)
   let p19:=fun hu=>k182 hu p18
   let p20:=fun hu=>k186 hu p3
   let p21:=nn (fun hu=>k11 hu p19 p20)
   let p22:=fun hu=>k178 p21 hu
   let p23:=fun hu=>k81 a3 hu
   let p24:=nn (fun hu=>k18 p22 hu p23)
   let p25:=fun hu=>k222 p24 hu
   let p26:=fun hu=>k187 p21 hu
   let p27:=fun hu=>k345 a1 hu
   let p28:=nn (fun hu=>k59 p26 p27 hu)
   let p29:=fun hu=>k323 hu p28
   let p30:=nn (fun hu=>k44 hu p25 p29)
   let p31:=fun hu=>k269 hu p30
   let p32:=fun hu=>k93 a3 hu
   let p33:=nn (fun hu=>k28 p31 hu p32)
   let p34:=fun hu=>k204 hu p33
   let p35:=nn (fun hu=>k413 p28 p25 hu a2)
   let p36:=fun hu=>k211 hu p35
   let p37:=nn (fun hu=>k16 hu p34 p36)
   let p38:=fun hu=>k206 p37 hu
   let p39:=fun hu=>k95 a3 hu
   let p40:=nn (fun hu=>k429 p15 hu p38 p39)
   let p41:=fun hu=>k212 p37 hu
   let p42:=fun hu=>k107 a3 hu
   let p43:=nn (fun hu=>k66 p41 hu p42)
   k348 p40 p43
  have k441:c 36 ≠ 2 → c 45 = 1 → c 45 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k424 hu a0 a1 a3
   let p1:=nn (fun hu=>k440 hu a1 a2 a3)
   let p2:=fun hu=>k250 hu p1
   let p3:=nn (fun hu=>k24 hu p0 p2)
   let p4:=fun hu=>k254 p3 hu
   let p5:=fun hu=>k105 a3 hu
   let p6:=nn (fun hu=>k51 p4 hu p5)
   let p7:=fun hu=>k147 hu p6
   let p8:=fun hu=>k145 hu p1
   let p9:=nn (fun hu=>k6 hu p7 p8)
   let p10:=fun hu=>k140 p9 hu
   let p11:=fun hu=>k89 a3 hu
   let p12:=nn (fun hu=>k26 p10 hu p11)
   let p13:=fun hu=>k264 p12 hu
   let p14:=nn (fun hu=>k45 hu p13 a0)
   let p15:=fun hu=>k224 hu p3
   let p16:=fun hu=>k83 a3 hu
   let p17:=nn (fun hu=>k19 p15 hu p16)
   let p18:=fun hu=>k182 hu p17
   let p19:=nn (fun hu=>k436 hu a1 a2 a3)
   let p20:=fun hu=>k186 hu p19
   let p21:=nn (fun hu=>k11 hu p18 p20)
   let p22:=fun hu=>k178 p21 hu
   let p23:=fun hu=>k81 a3 hu
   let p24:=nn (fun hu=>k18 p22 hu p23)
   let p25:=fun hu=>k222 p24 hu
   let p26:=fun hu=>k187 p21 hu
   let p27:=fun hu=>k345 a1 hu
   let p28:=nn (fun hu=>k59 p26 p27 hu)
   let p29:=fun hu=>k323 hu p28
   let p30:=nn (fun hu=>k44 hu p25 p29)
   let p31:=fun hu=>k269 hu p30
   let p32:=fun hu=>k93 a3 hu
   let p33:=nn (fun hu=>k28 p31 hu p32)
   let p34:=fun hu=>k204 hu p33
   let p35:=nn (fun hu=>k413 p28 p25 hu a2)
   let p36:=fun hu=>k211 hu p35
   let p37:=nn (fun hu=>k16 hu p34 p36)
   let p38:=fun hu=>k206 p37 hu
   let p39:=fun hu=>k95 a3 hu
   let p40:=nn (fun hu=>k429 p14 hu p38 p39)
   let p41:=fun hu=>k212 p37 hu
   let p42:=fun hu=>k107 a3 hu
   let p43:=nn (fun hu=>k66 p41 hu p42)
   k348 p40 p43
  have k442:c 45 ≠ 0 → c 0 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k55 a0 hu a2)
   let p1:=nn (fun hu=>k440 hu p0 a0 a1)
   let p2:=nn (fun hu=>k441 hu p0 a0 a1)
   let p3:=fun hu=>k326 p2 hu
   let p4:=fun hu=>k432 hu p1 p3 p0 a1
   let p5:=fun hu=>k202 hu p2
   let p6:=nn (fun hu=>k14 p4 hu p5)
   let p7:=fun hu=>k198 p6 hu
   let p8:=fun hu=>k91 a1 hu
   let p9:=nn (fun hu=>k27 hu p7 p8)
   let p10:=fun hu=>k266 p9 hu
   let p11:=nn (fun hu=>k57 p10 hu p3)
   let p12:=fun hu=>k348 p11 hu
   let p13:=fun hu=>k107 a1 hu
   let p14:=nn (fun hu=>k66 hu p12 p13)
   let p15:=fun hu=>k212 hu p14
   let p16:=fun hu=>k138 hu p6
   let p17:=fun hu=>k145 hu p1
   let p18:=nn (fun hu=>k6 hu p16 p17)
   let p19:=fun hu=>k146 p18 hu
   let p20:=fun hu=>k105 a1 hu
   let p21:=nn (fun hu=>k51 p19 hu p20)
   let p22:=fun hu=>k255 hu p21
   let p23:=fun hu=>k250 hu p1
   let p24:=nn (fun hu=>k24 hu p22 p23)
   let p25:=fun hu=>k224 hu p24
   let p26:=fun hu=>k83 a1 hu
   let p27:=nn (fun hu=>k19 p25 hu p26)
   let p28:=fun hu=>k182 hu p27
   let p29:=nn (fun hu=>k436 hu p0 a0 a1)
   let p30:=fun hu=>k186 hu p29
   let p31:=nn (fun hu=>k11 hu p28 p30)
   let p32:=fun hu=>k187 p31 hu
   let p33:=fun hu=>k345 p0 hu
   let p34:=nn (fun hu=>k59 p32 p33 hu)
   let p35:=fun hu=>k178 p31 hu
   let p36:=fun hu=>k81 a1 hu
   let p37:=nn (fun hu=>k18 p35 hu p36)
   let p38:=fun hu=>k222 p37 hu
   let p39:=nn (fun hu=>k413 p34 p38 hu a0)
   let p40:=fun hu=>k211 hu p39
   let p41:=nn (fun hu=>k16 p15 hu p40)
   let p42:=fun hu=>k323 hu p34
   let p43:=nn (fun hu=>k44 hu p38 p42)
   let p44:=fun hu=>k269 hu p43
   let p45:=fun hu=>k93 a1 hu
   let p46:=nn (fun hu=>k28 p44 hu p45)
   k204 p41 p46
  have k443:c 12 = 2 → c 30 ≠ 1 → c 43 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=nn (fun hu=>k37 hu a1 p0)
   let p2:=fun hu=>k292 p1 hu
   let p3:=fun hu=>k211 a0 hu
   let p4:=nn (fun hu=>k53 a2 hu p3)
   let p5:=fun hu=>k299 hu p4
   k39 p2 p5 a3
  have k444:c 20 ≠ 1 → c 20 ≠ 0 → c 37 ≠ 1 → c 27 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k24 a1 a0 hu)
   let p1:=fun hu=>k253 p0 hu
   let p2:=nn (fun hu=>k427 hu a3 a0 p1 a4)
   let p3:=nn (fun hu=>k46 hu a2 p1)
   k218 p2 p3
  have k445:c 47 = 1 → c 12 ≠ 0 → c 11 ≠ 2 → c 35 ≠ 2 → c 9 ≠ 2 → c 48 ≠ 1 → c 43 ≠ 0 → c 41 ≠ 2 → c 31 ≠ 2 → c 24 ≠ 2 → c 23 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 15 ≠ 2 → c 14 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15=>
   let p0:=fun hu=>k296 hu a0
   let p1:=fun hu=>k443 hu p0 a6 a8
   let p2:=nn (fun hu=>k16 a1 hu p1)
   let p3:=fun hu=>k204 p2 hu
   let p4:=nn (fun hu=>k28 hu p3 a9)
   let p5:=fun hu=>k269 p4 hu
   let p6:=nn (fun hu=>k44 p5 hu a3)
   let p7:=fun hu=>k222 hu p6
   let p8:=nn (fun hu=>k18 hu p7 a14)
   let p9:=fun hu=>k178 hu p8
   let p10:=nn (fun hu=>k11 p9 hu a4)
   let p11:=fun hu=>k182 p10 hu
   let p12:=nn (fun hu=>k19 hu p11 a13)
   let p13:=fun hu=>k224 p12 hu
   let p14:=fun hu=>k425 hu p9 a5 a12
   let p15:=fun hu=>k267 hu a0
   let p16:=nn (fun hu=>k27 hu p15 a10)
   let p17:=fun hu=>k197 hu p16
   let p18:=nn (fun hu=>k14 p17 hu a2)
   let p19:=fun hu=>k195 p18 hu
   let p20:=nn (fun hu=>k22 hu p19 a11)
   let p21:=fun hu=>k237 p20 hu
   let p22:=nn (fun hu=>k444 hu p13 p14 p21 a15)
   let p23:=fun hu=>k255 p22 hu
   let p24:=nn (fun hu=>k51 hu p23 a7)
   let p25:=fun hu=>k146 hu p24
   let p26:=fun hu=>k138 hu p18
   let p27:=fun hu=>k249 p22 hu
   let p28:=nn (fun hu=>k31 p21 p27 hu)
   let p29:=fun hu=>k145 hu p28
   k6 p25 p26 p29
  have k446:c 9 ≠ 0 → c 12 ≠ 0 → c 11 ≠ 2 → c 35 ≠ 2 → c 9 ≠ 2 → c 48 ≠ 1 → c 43 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k11 a0 hu a4)
   let p1:=fun hu=>k182 p0 hu
   let p2:=fun hu=>k83 a7 hu
   let p3:=nn (fun hu=>k19 hu p1 p2)
   let p4:=fun hu=>k224 p3 hu
   let p5:=fun hu=>k185 p0 hu
   let p6:=fun hu=>k81 a7 hu
   let p7:=fun hu=>k420 hu a0 a5 p6
   let p8:=nn (fun hu=>k44 p7 hu a3)
   let p9:=fun hu=>k319 p8 hu
   let p10:=fun hu=>k423 hu a1 p9 a7
   let p11:=nn (fun hu=>k53 a6 p9 hu)
   let p12:=fun hu=>k211 hu p11
   let p13:=nn (fun hu=>k16 a1 hu p12)
   let p14:=fun hu=>k213 p13 hu
   let p15:=fun hu=>k107 a7 hu
   let p16:=nn (fun hu=>k66 hu p14 p15)
   let p17:=fun hu=>k347 hu p16
   let p18:=fun hu=>k105 a7 hu
   let p19:=fun hu=>k97 a7 hu
   let p20:=fun hu=>k93 a7 hu
   let p21:=fun hu=>k91 a7 hu
   let p22:=fun hu=>k87 a7 hu
   let p23:=fun hu=>k85 a7 hu
   let p24:=fun hu=>k79 a7 hu
   let p25:=fun hu=>k445 hu a1 a2 a3 a4 a5 a6 p18 p19 p20 p21 p22 p23 p2 p6 p24
   let p26:=nn (fun hu=>k57 p17 p25 hu)
   let p27:=fun hu=>k326 hu p26
   let p28:=nn (fun hu=>k45 hu p10 p27)
   let p29:=fun hu=>k426 hu p28 a7
   let p30:=nn (fun hu=>k444 hu p4 p5 p29 p24)
   let p31:=fun hu=>k255 p30 hu
   let p32:=nn (fun hu=>k51 hu p31 p18)
   let p33:=fun hu=>k146 hu p32
   let p34:=fun hu=>k263 hu p28
   let p35:=fun hu=>k389 hu a2 p10 p34
   let p36:=fun hu=>k249 p30 hu
   let p37:=nn (fun hu=>k31 p29 p36 hu)
   let p38:=fun hu=>k145 hu p37
   k6 p33 p35 p38
  have k447:c 11 = 1 → c 36 ≠ 0 → c 47 ≠ 1 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=nn (fun hu=>k27 hu p0 a3)
   let p2:=fun hu=>k266 p1 hu
   let p3:=fun hu=>k201 a0 hu
   let p4:=nn (fun hu=>k45 a1 p3 hu)
   let p5:=fun hu=>k326 p4 hu
   k57 p2 a2 p5
  have k448:c 20 = 2 → c 27 ≠ 1 → c 37 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k250 a0 hu
   let p1:=nn (fun hu=>k31 hu a1 p0)
   let p2:=fun hu=>k215 hu p1
   let p3:=fun hu=>k253 a0 hu
   let p4:=nn (fun hu=>k46 a2 hu p3)
   let p5:=fun hu=>k219 hu p4
   k17 p2 p5 a3
  have k449:c 12 ≠ 0 → c 11 ≠ 2 → c 35 ≠ 2 → c 9 ≠ 2 → c 48 ≠ 1 → c 43 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k105 a6 hu
   let p1:=fun hu=>k97 a6 hu
   let p2:=fun hu=>k93 a6 hu
   let p3:=fun hu=>k91 a6 hu
   let p4:=fun hu=>k87 a6 hu
   let p5:=fun hu=>k85 a6 hu
   let p6:=fun hu=>k83 a6 hu
   let p7:=fun hu=>k81 a6 hu
   let p8:=fun hu=>k79 a6 hu
   let p9:=fun hu=>k445 hu a0 a1 a2 a3 a4 a5 p0 p1 p2 p3 p4 p5 p6 p7 p8
   let p10:=nn (fun hu=>k446 hu a0 a1 a2 a3 a4 a5 a6)
   let p11:=fun hu=>k178 p10 hu
   let p12:=nn (fun hu=>k18 p11 hu p7)
   let p13:=fun hu=>k222 p12 hu
   let p14:=nn (fun hu=>k44 hu p13 a2)
   let p15:=fun hu=>k269 hu p14
   let p16:=nn (fun hu=>k28 p15 hu p2)
   let p17:=fun hu=>k204 hu p16
   let p18:=nn (fun hu=>k16 a0 p17 hu)
   let p19:=nn (fun hu=>k443 p18 hu a5 p1)
   let p20:=fun hu=>k38 hu p19
   let p21:=fun hu=>k95 a6 hu
   let p22:=fun hu=>k429 hu p9 p20 p21
   let p23:=fun hu=>k447 hu p22 p9 p3
   let p24:=nn (fun hu=>k14 hu p23 a1)
   let p25:=fun hu=>k137 hu p24
   let p26:=fun hu=>k181 p10 hu
   let p27:=nn (fun hu=>k19 p26 hu p6)
   let p28:=fun hu=>k225 p27 hu
   let p29:=fun hu=>k430 hu p25 p23 p4
   let p30:=fun hu=>k184 p10 hu
   let p31:=fun hu=>k448 hu p29 p30 p8
   let p32:=nn (fun hu=>k24 hu p28 p31)
   let p33:=fun hu=>k254 p32 hu
   let p34:=nn (fun hu=>k51 p33 hu p0)
   let p35:=fun hu=>k147 hu p34
   let p36:=fun hu=>k248 p32 hu
   let p37:=nn (fun hu=>k31 p36 p29 hu)
   let p38:=fun hu=>k145 hu p37
   k6 p25 p35 p38
  have k450:c 11 ≠ 2 → c 35 ≠ 2 → c 9 ≠ 2 → c 48 ≠ 1 → c 43 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k449 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k212 p0 hu
   let p2:=fun hu=>k107 a5 hu
   let p3:=nn (fun hu=>k66 p1 hu p2)
   let p4:=fun hu=>k348 hu p3
   let p5:=fun hu=>k206 p0 hu
   let p6:=fun hu=>k95 a5 hu
   let p7:=fun hu=>k429 hu p4 p5 p6
   let p8:=fun hu=>k91 a5 hu
   let p9:=fun hu=>k447 hu p7 p4 p8
   let p10:=nn (fun hu=>k14 hu p9 a0)
   let p11:=fun hu=>k137 hu p10
   let p12:=fun hu=>k203 p0 hu
   let p13:=fun hu=>k93 a5 hu
   let p14:=nn (fun hu=>k28 p12 hu p13)
   let p15:=fun hu=>k270 p14 hu
   let p16:=nn (fun hu=>k44 hu p15 a1)
   let p17:=fun hu=>k81 a5 hu
   let p18:=nn (fun hu=>k420 p16 hu a3 p17)
   let p19:=fun hu=>k181 p18 hu
   let p20:=fun hu=>k83 a5 hu
   let p21:=nn (fun hu=>k19 p19 hu p20)
   let p22:=fun hu=>k225 p21 hu
   let p23:=fun hu=>k87 a5 hu
   let p24:=fun hu=>k430 hu p11 p9 p23
   let p25:=fun hu=>k184 p18 hu
   let p26:=fun hu=>k79 a5 hu
   let p27:=fun hu=>k448 hu p24 p25 p26
   let p28:=nn (fun hu=>k24 hu p22 p27)
   let p29:=fun hu=>k254 p28 hu
   let p30:=fun hu=>k105 a5 hu
   let p31:=nn (fun hu=>k51 p29 hu p30)
   let p32:=fun hu=>k147 hu p31
   let p33:=fun hu=>k248 p28 hu
   let p34:=nn (fun hu=>k31 p33 p24 hu)
   let p35:=fun hu=>k145 hu p34
   k6 p11 p32 p35
  have k451:c 36 = 0 → c 12 ≠ 1 → c 43 ≠ 0 → c 53 ≠ 2 → c 31 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k275 hu a0
   let p1:=nn (fun hu=>k29 p0 hu a5)
   let p2:=fun hu=>k273 p1 hu
   let p3:=fun hu=>k443 hu p2 a2 a4
   let p4:=nn (fun hu=>k16 hu a1 p3)
   let p5:=fun hu=>k206 p4 hu
   let p6:=nn (fun hu=>k429 a0 hu p5 a5)
   let p7:=fun hu=>k212 p4 hu
   let p8:=nn (fun hu=>k66 p7 hu a3)
   k348 p6 p8
  have k452:c 9 = 0 → c 36 ≠ 2 → c 4 ≠ 2 → c 11 ≠ 1 → c 35 ≠ 2 → c 43 ≠ 0 → c 53 ≠ 2 → c 41 ≠ 2 → c 31 ≠ 2 → c 25 ≠ 2 → c 24 ≠ 2 → c 22 ≠ 2 → c 18 ≠ 2 → c 15 ≠ 2 → c 14 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15=>
   let p0:=fun hu=>k181 a0 hu
   let p1:=nn (fun hu=>k19 p0 hu a13)
   let p2:=fun hu=>k225 p1 hu
   let p3:=fun hu=>k178 a0 hu
   let p4:=nn (fun hu=>k18 p3 hu a14)
   let p5:=fun hu=>k222 p4 hu
   let p6:=nn (fun hu=>k44 hu p5 a4)
   let p7:=fun hu=>k269 hu p6
   let p8:=nn (fun hu=>k28 p7 hu a10)
   let p9:=fun hu=>k204 hu p8
   let p10:=fun hu=>k451 hu p9 a5 a6 a8 a9
   let p11:=nn (fun hu=>k45 p10 hu a1)
   let p12:=fun hu=>k264 hu p11
   let p13:=nn (fun hu=>k26 hu p12 a11)
   let p14:=fun hu=>k140 hu p13
   let p15:=fun hu=>k430 hu p14 a3 a12
   let p16:=fun hu=>k184 a0 hu
   let p17:=fun hu=>k448 hu p15 p16 a15
   let p18:=nn (fun hu=>k24 hu p2 p17)
   let p19:=fun hu=>k254 p18 hu
   let p20:=nn (fun hu=>k6 p14 hu a2)
   let p21:=fun hu=>k147 p20 hu
   k51 p19 p21 a7
  have k453:c 48 ≠ 1 → c 48 ≠ 0 → c 43 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k59 a1 a0 hu)
   let p1:=fun hu=>k323 hu p0
   let p2:=fun hu=>k189 hu p0
   let p3:=nn (fun hu=>k450 hu p1 p2 a0 a2 a3)
   let p4:=fun hu=>k202 p3 hu
   let p5:=fun hu=>k139 hu p3
   let p6:=fun hu=>k15 hu p3
   let p7:=fun hu=>k107 a3 hu
   let p8:=fun hu=>k105 a3 hu
   let p9:=fun hu=>k97 a3 hu
   let p10:=fun hu=>k95 a3 hu
   let p11:=fun hu=>k93 a3 hu
   let p12:=fun hu=>k89 a3 hu
   let p13:=fun hu=>k87 a3 hu
   let p14:=fun hu=>k83 a3 hu
   let p15:=fun hu=>k81 a3 hu
   let p16:=fun hu=>k79 a3 hu
   let p17:=fun hu=>k452 hu p4 p5 p6 p1 a2 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16
   let p18:=fun hu=>k420 hu p17 a0 p15
   let p19:=nn (fun hu=>k44 p18 hu p1)
   let p20:=fun hu=>k319 p19 hu
   let p21:=fun hu=>k422 hu p18 p20 p11
   let p22:=fun hu=>k423 hu p21 p20 a3
   let p23:=nn (fun hu=>k45 hu p22 p4)
   let p24:=nn (fun hu=>k419 p23 p6 hu p12)
   let p25:=fun hu=>k146 p24 hu
   let p26:=nn (fun hu=>k11 p17 hu p2)
   let p27:=fun hu=>k182 p26 hu
   let p28:=nn (fun hu=>k19 hu p27 p14)
   let p29:=fun hu=>k224 p28 hu
   let p30:=fun hu=>k185 p26 hu
   let p31:=fun hu=>k426 hu p23 a3
   let p32:=nn (fun hu=>k444 hu p29 p30 p31 p16)
   let p33:=fun hu=>k255 p32 hu
   k51 p25 p33 p8
  have k454:c 12 = 1 → c 35 ≠ 1 → c 43 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k204 a0 hu
   let p1:=nn (fun hu=>k28 hu p0 a3)
   let p2:=fun hu=>k269 p1 hu
   let p3:=fun hu=>k210 a0 hu
   let p4:=nn (fun hu=>k53 a2 p3 hu)
   let p5:=fun hu=>k320 hu p4
   k44 p2 a1 p5
  have k455:c 37 = 1 → c 20 ≠ 2 → c 27 ≠ 1 → c 4 ≠ 0 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k252 hu a0
   let p1:=nn (fun hu=>k24 hu p0 a1)
   let p2:=fun hu=>k254 p1 hu
   let p3:=fun hu=>k105 a4 hu
   let p4:=nn (fun hu=>k51 p2 hu p3)
   let p5:=fun hu=>k147 hu p4
   let p6:=fun hu=>k219 hu a0
   let p7:=fun hu=>k79 a4 hu
   let p8:=nn (fun hu=>k17 hu p6 p7)
   let p9:=fun hu=>k215 p8 hu
   let p10:=nn (fun hu=>k31 p9 a2 hu)
   let p11:=fun hu=>k145 hu p10
   k6 a3 p5 p11
  have k456:c 47 = 1 → c 12 ≠ 1 → c 43 ≠ 0 → c 53 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k296 hu a0
   let p1:=fun hu=>k443 hu p0 a2 a4
   let p2:=nn (fun hu=>k16 hu a1 p1)
   let p3:=fun hu=>k348 a0 hu
   let p4:=nn (fun hu=>k66 hu p3 a3)
   k212 p2 p4
  have k457:c 4 ≠ 0 → c 4 ≠ 1 → c 27 ≠ 0 → c 11 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k430 hu a0 a3 a4
   let p1:=nn (fun hu=>k6 a0 a1 hu)
   let p2:=fun hu=>k145 p1 hu
   k31 a2 p0 p2
  have k458:c 4 = 0 → c 11 ≠ 1 → c 36 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k140 a0 hu
   let p1:=nn (fun hu=>k26 p0 hu a3)
   let p2:=fun hu=>k264 p1 hu
   let p3:=fun hu=>k137 a0 hu
   let p4:=nn (fun hu=>k14 p3 a1 hu)
   let p5:=fun hu=>k202 p4 hu
   k45 a2 p2 p5
  have k459:c 20 = 0 → c 4 ≠ 0 → c 11 ≠ 1 → c 41 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k457 a1 hu p0 a2 a4)
   let p2:=fun hu=>k254 a0 hu
   let p3:=nn (fun hu=>k51 p2 hu a3)
   k147 p1 p3
  have k460:c 0 = 2 → c 45 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k442 hu a0 a1)
   let p1:=fun hu=>k344 p0 hu
   let p2:=fun hu=>k340 hu p0
   let p3:=nn (fun hu=>k453 hu p1 p2 a0)
   let p4:=fun hu=>k188 hu p3
   let p5:=fun hu=>k235 hu p3
   let p6:=fun hu=>k85 a0 hu
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k231 p7 hu
   let p9:=fun hu=>k322 hu p3
   let p10:=fun hu=>k93 a0 hu
   let p11:=fun hu=>k454 hu p9 p2 p10
   let p12:=fun hu=>k107 a0 hu
   let p13:=fun hu=>k97 a0 hu
   let p14:=fun hu=>k95 a0 hu
   let p15:=fun hu=>k451 hu p11 p2 p12 p13 p14
   let p16:=fun hu=>k456 hu p11 p2 p12 p13
   let p17:=fun hu=>k91 a0 hu
   let p18:=fun hu=>k447 hu p15 p16 p17
   let p19:=fun hu=>k89 a0 hu
   let p20:=fun hu=>k458 hu p18 p15 p19
   let p21:=fun hu=>k87 a0 hu
   let p22:=fun hu=>k430 hu p20 p18 p21
   let p23:=fun hu=>k79 a0 hu
   let p24:=fun hu=>k448 hu p22 p8 p23
   let p25:=fun hu=>k455 hu p24 p22 p20 a0
   let p26:=nn (fun hu=>k46 p8 p25 hu)
   let p27:=fun hu=>k186 hu p26
   let p28:=nn (fun hu=>k11 hu p4 p27)
   let p29:=fun hu=>k105 a0 hu
   let p30:=fun hu=>k459 hu p20 p18 p29 p21
   let p31:=nn (fun hu=>k24 p30 hu p24)
   let p32:=fun hu=>k225 hu p31
   let p33:=fun hu=>k83 a0 hu
   let p34:=nn (fun hu=>k19 hu p32 p33)
   k181 p28 p34
  have k461:c 51 = 0 → c 54 ≠ 0 → c 39 ≠ 1 → c 7 ≠ 0 → c 8 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k301 hu a0
   let p1:=nn (fun hu=>k40 p0 a5 hu)
   let p2:=fun hu=>k168 hu p1
   let p3:=nn (fun hu=>k8 a3 hu p2)
   let p4:=fun hu=>k161 p3 hu
   let p5:=nn (fun hu=>k9 hu p4 a4)
   let p6:=fun hu=>k111 hu p5
   let p7:=fun hu=>k285 hu a0
   let p8:=fun hu=>k164 p3 hu
   let p9:=nn (fun hu=>k33 p7 p8 hu)
   let p10:=fun hu=>k118 hu p9
   let p11:=nn (fun hu=>k3 p6 hu p10)
   let p12:=fun hu=>k120 p11 hu
   let p13:=fun hu=>k172 p5 hu
   let p14:=nn (fun hu=>k49 p13 a2 hu)
   let p15:=fun hu=>k332 p14 hu
   k67 a1 p12 p15
  have k462:c 8 = 0 → c 54 ≠ 0 → c 39 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k172 a0 hu
   let p1:=nn (fun hu=>k49 p0 a2 hu)
   let p2:=fun hu=>k332 p1 hu
   let p3:=nn (fun hu=>k67 a1 hu p2)
   let p4:=fun hu=>k280 hu p3
   let p5:=nn (fun hu=>k30 hu p4 a3)
   let p6:=fun hu=>k227 hu p5
   let p7:=fun hu=>k386 hu
   let p8:=fun hu=>k111 hu a0
   let p9:=fun hu=>k120 hu p3
   let p10:=nn (fun hu=>k3 p8 p9 hu)
   let p11:=fun hu=>k115 p10 hu
   k20 p6 p7 p11
  have k463:c 57 = 2 → c 58 = 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k109 hu a1
   let p2:=fun hu=>k418 hu a0 a1
   let p3:=fun hu=>k387 hu
   let p4:=nn (fun hu=>k25 p2 p3 hu)
   let p5:=fun hu=>k258 p4 hu
   let p6:=fun hu=>k460 hu p5
   let p7:=nn (fun hu=>k2 hu p1 p6)
   let p8:=fun hu=>k101 p7 hu
   let p9:=fun hu=>k336 hu a2
   let p10:=nn (fun hu=>k50 p8 hu p9)
   let p11:=fun hu=>k150 hu p10
   let p12:=fun hu=>k334 p10 hu
   let p13:=fun hu=>k262 p4 hu
   let p14:=nn (fun hu=>k69 hu p12 p13)
   let p15:=fun hu=>k353 hu p14
   let p16:=fun hu=>k377 hu
   let p17:=nn (fun hu=>k65 p15 p16 hu)
   let p18:=fun hu=>k156 hu p17
   let p19:=nn (fun hu=>k7 hu p11 p18)
   let p20:=fun hu=>k152 p19 hu
   let p21:=fun hu=>k339 hu a2
   let p22:=nn (fun hu=>k52 p20 hu p21)
   let p23:=fun hu=>k241 hu p22
   let p24:=fun hu=>k244 hu p17
   let p25:=nn (fun hu=>k23 hu p23 p24)
   let p26:=fun hu=>k245 p25 hu
   let p27:=fun hu=>k328 hu p22
   let p28:=fun hu=>k359 hu a1
   let p29:=fun hu=>k357 hu a0
   let p30:=nn (fun hu=>k70 hu p28 p29)
   let p31:=fun hu=>k169 hu p30
   let p32:=fun hu=>k177 hu a0
   let p33:=fun hu=>k305 hu a1
   let p34:=fun hu=>k461 hu p26 p27 p31 p32 p33
   let p35:=fun hu=>k352 hu a0
   let p36:=nn (fun hu=>k63 p34 hu p35)
   let p37:=fun hu=>k286 hu p36
   let p38:=fun hu=>k279 hu p17
   let p39:=fun hu=>k462 hu p26 p27 p38
   let p40:=nn (fun hu=>k9 p39 hu p32)
   let p41:=fun hu=>k161 hu p40
   let p42:=nn (fun hu=>k8 p31 p41 hu)
   let p43:=fun hu=>k165 p42 hu
   let p44:=nn (fun hu=>k33 hu p37 p43)
   let p45:=fun hu=>k116 hu p44
   let p46:=fun hu=>k112 hu p40
   let p47:=nn (fun hu=>k3 p45 p46 hu)
   let p48:=fun hu=>k115 p47 hu
   let p49:=nn (fun hu=>k20 hu p0 p48)
   let p50:=fun hu=>k227 p49 hu
   let p51:=fun hu=>k121 p47 hu
   let p52:=nn (fun hu=>k67 p26 hu p51)
   let p53:=fun hu=>k280 hu p52
   k30 p50 p53 p38
  have k464:c 8 = 1 → c 34 ≠ 0 → c 57 ≠ 2 → c 56 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k161 hu a0
   let p1:=fun hu=>k176 a0 hu
   let p2:=nn (fun hu=>k71 hu p1 a2)
   let p3:=fun hu=>k355 hu p2
   let p4:=nn (fun hu=>k70 p3 a3 hu)
   let p5:=fun hu=>k171 hu p4
   let p6:=nn (fun hu=>k8 hu p0 p5)
   let p7:=fun hu=>k166 p6 hu
   let p8:=nn (fun hu=>k40 p7 a4 hu)
   let p9:=fun hu=>k350 hu p2
   let p10:=fun hu=>k317 hu p4
   let p11:=nn (fun hu=>k42 a1 hu p10)
   let p12:=fun hu=>k313 p11 hu
   let p13:=nn (fun hu=>k63 p9 p12 hu)
   k303 p8 p13
  have k465:c 52 = 2 → c 5 ≠ 1 → c 54 = 1 → c 58 = 1 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k305 hu a3
   let p1:=fun hu=>k331 hu a2
   let p2:=fun hu=>k68 hu a2
   let p3:=fun hu=>k279 hu a0
   let p4:=fun hu=>k462 hu p2 p1 p3
   let p5:=fun hu=>k109 hu a3
   let p6:=fun hu=>k156 hu a0
   let p7:=nn (fun hu=>k7 hu a1 p6)
   let p8:=fun hu=>k149 p7 hu
   let p9:=fun hu=>k336 hu a4
   let p10:=nn (fun hu=>k50 p8 hu p9)
   let p11:=fun hu=>k334 p10 hu
   let p12:=fun hu=>k354 a0 hu
   let p13:=nn (fun hu=>k69 hu p11 p12)
   let p14:=fun hu=>k261 hu p13
   let p15:=fun hu=>k387 hu
   let p16:=nn (fun hu=>k25 p14 p15 hu)
   let p17:=fun hu=>k258 p16 hu
   let p18:=fun hu=>k460 hu p17
   let p19:=nn (fun hu=>k2 hu p5 p18)
   let p20:=fun hu=>k98 p19 hu
   let p21:=fun hu=>k463 hu a3 a4
   let p22:=fun hu=>k359 hu a3
   let p23:=fun hu=>k464 hu p20 p21 p22 p0
   let p24:=nn (fun hu=>k9 p4 p23 hu)
   let p25:=fun hu=>k174 p24 hu
   let p26:=nn (fun hu=>k49 hu p1 p25)
   let p27:=fun hu=>k125 hu p26
   let p28:=fun hu=>k133 hu a4
   let p29:=nn (fun hu=>k5 p27 hu p28)
   let p30:=fun hu=>k129 p29 hu
   let p31:=nn (fun hu=>k71 hu p30 p21)
   let p32:=fun hu=>k350 hu p31
   let p33:=fun hu=>k355 hu p31
   let p34:=nn (fun hu=>k70 p33 p22 hu)
   let p35:=fun hu=>k317 hu p34
   let p36:=nn (fun hu=>k42 p20 hu p35)
   let p37:=fun hu=>k313 p36 hu
   let p38:=nn (fun hu=>k63 p32 p37 hu)
   let p39:=fun hu=>k303 hu p38
   let p40:=nn (fun hu=>k40 hu p0 p39)
   let p41:=fun hu=>k166 hu p40
   let p42:=fun hu=>k120 hu a2
   let p43:=fun hu=>k280 hu a2
   let p44:=nn (fun hu=>k30 hu p43 p3)
   let p45:=fun hu=>k227 hu p44
   let p46:=fun hu=>k386 hu
   let p47:=nn (fun hu=>k20 p45 p46 hu)
   let p48:=fun hu=>k115 hu p47
   let p49:=nn (fun hu=>k3 hu p42 p48)
   let p50:=fun hu=>k116 p49 hu
   let p51:=fun hu=>k287 hu p38
   let p52:=nn (fun hu=>k33 p50 hu p51)
   let p53:=fun hu=>k164 hu p52
   let p54:=fun hu=>k162 hu p24
   k8 p41 p53 p54
  have k466:c 8 = 0 → c 8 ≠ 2 → c 54 = 1 → c 57 ≠ 2 → c 32 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k175 a0 hu
   let p1:=nn (fun hu=>k71 p0 hu a3)
   let p2:=fun hu=>k129 hu p1
   let p3:=nn (fun hu=>k5 hu p2 a5)
   let p4:=fun hu=>k122 p3 hu
   let p5:=fun hu=>k68 hu a2
   let p6:=fun hu=>k331 hu a2
   let p7:=fun hu=>k160 hu a0
   let p8:=fun hu=>k461 hu p5 p6 p7 a1 a4
   let p9:=fun hu=>k351 hu p1
   let p10:=nn (fun hu=>k63 p8 p9 hu)
   let p11:=fun hu=>k303 hu p10
   k40 p4 a4 p11
  have k467:c 1 = 2 → c 54 = 1 → c 57 ≠ 2 → c 56 ≠ 1 → c 32 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k466 hu p0 a1 a2 a4 a5
   let p2:=nn (fun hu=>k9 p1 hu p0)
   let p3:=nn (fun hu=>k464 p2 hu a2 a3 a4)
   let p4:=fun hu=>k312 p3 hu
   let p5:=fun hu=>k161 hu p2
   let p6:=fun hu=>k315 p3 hu
   let p7:=nn (fun hu=>k70 p6 a3 hu)
   let p8:=fun hu=>k171 hu p7
   let p9:=nn (fun hu=>k8 hu p5 p8)
   let p10:=fun hu=>k163 p9 hu
   let p11:=fun hu=>k118 a0 hu
   let p12:=nn (fun hu=>k33 p10 hu p11)
   let p13:=fun hu=>k286 p12 hu
   let p14:=fun hu=>k166 p9 hu
   let p15:=nn (fun hu=>k40 p14 a4 hu)
   let p16:=fun hu=>k303 p15 hu
   k63 p4 p13 p16
  have k468:c 54 = 1 → c 58 = 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k246 hu a0
   let p1:=fun hu=>k280 hu a0
   let p2:=fun hu=>k120 hu a0
   let p3:=fun hu=>k463 hu a1 a2
   let p4:=fun hu=>k359 hu a1
   let p5:=fun hu=>k305 hu a1
   let p6:=fun hu=>k133 hu a2
   let p7:=fun hu=>k467 hu a0 p3 p4 p5 p6
   let p8:=nn (fun hu=>k3 hu p2 p7)
   let p9:=fun hu=>k114 p8 hu
   let p10:=fun hu=>k386 hu
   let p11:=nn (fun hu=>k20 p9 p10 hu)
   let p12:=fun hu=>k228 p11 hu
   let p13:=nn (fun hu=>k30 hu p1 p12)
   let p14:=fun hu=>k278 p13 hu
   let p15:=fun hu=>k377 hu
   let p16:=nn (fun hu=>k65 p14 p15 hu)
   let p17:=fun hu=>k244 hu p16
   let p18:=nn (fun hu=>k23 hu p0 p17)
   let p19:=fun hu=>k240 p18 hu
   let p20:=nn (fun hu=>k465 p16 hu a0 a1 a2)
   let p21:=fun hu=>k153 p20 hu
   let p22:=fun hu=>k339 hu a2
   k52 p19 p21 p22
  have k469:c 57 = 1 → c 51 ≠ 0 → c 32 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a3)
   let p2:=fun hu=>k122 p1 hu
   let p3:=fun hu=>k351 hu a0
   let p4:=nn (fun hu=>k63 a1 p3 hu)
   let p5:=fun hu=>k303 hu p4
   k40 p2 a2 p5
  have k470:c 57 = 0 → c 8 ≠ 1 → c 39 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k128 hu a0
   let p1:=nn (fun hu=>k5 p0 hu a3)
   let p2:=fun hu=>k126 p1 hu
   let p3:=fun hu=>k175 hu a0
   let p4:=nn (fun hu=>k9 p3 a1 hu)
   let p5:=fun hu=>k174 p4 hu
   k49 a2 p2 p5
  have k471:c 0 = 2 → c 49 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k387 hu
   let p1:=nn (fun hu=>k460 a0 hu)
   let p2:=fun hu=>k258 hu p1
   let p3:=nn (fun hu=>k25 hu p0 p2)
   let p4:=fun hu=>k100 a0 hu
   let p5:=nn (fun hu=>k42 a2 hu p4)
   let p6:=fun hu=>k310 p5 hu
   let p7:=nn (fun hu=>k60 hu p6 a1)
   k259 p3 p7
  have k472:c 45 ≠ 0 → c 0 = 0 → c 0 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k406 hu a0 a2
   k417 a1 p0 a0
  have k473:c 0 = 0 → c 19 ≠ 0 → c 0 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k101 a0 hu
   let p1:=fun hu=>k336 hu a3
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k150 hu p2
   let p4:=fun hu=>k334 p2 hu
   let p5:=nn (fun hu=>k472 hu a0 a2)
   let p6:=fun hu=>k257 hu p5
   let p7:=fun hu=>k387 hu
   let p8:=nn (fun hu=>k25 p6 p7 hu)
   let p9:=fun hu=>k262 p8 hu
   let p10:=nn (fun hu=>k69 hu p4 p9)
   let p11:=fun hu=>k353 hu p10
   let p12:=fun hu=>k377 hu
   let p13:=nn (fun hu=>k65 p11 p12 hu)
   let p14:=fun hu=>k156 hu p13
   let p15:=nn (fun hu=>k7 hu p3 p14)
   let p16:=fun hu=>k152 p15 hu
   let p17:=fun hu=>k244 hu p13
   let p18:=nn (fun hu=>k23 a1 hu p17)
   let p19:=fun hu=>k241 p18 hu
   let p20:=fun hu=>k339 hu a3
   k52 p16 p19 p20
  have k474:c 51 = 0 → c 0 = 2 → c 1 ≠ 0 → c 57 ≠ 2 → c 56 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k285 hu a0
   let p1:=fun hu=>k312 hu a0
   let p2:=nn (fun hu=>k471 a1 hu p1)
   let p3:=fun hu=>k284 hu p2
   let p4:=nn (fun hu=>k33 p0 hu p3)
   let p5:=fun hu=>k164 hu p4
   let p6:=fun hu=>k301 hu a0
   let p7:=nn (fun hu=>k40 p6 a5 hu)
   let p8:=fun hu=>k168 hu p7
   let p9:=nn (fun hu=>k8 hu p5 p8)
   let p10:=fun hu=>k160 p9 hu
   let p11:=fun hu=>k464 hu p1 a3 a4 a5
   let p12:=fun hu=>k117 hu p4
   let p13:=nn (fun hu=>k3 a2 p12 hu)
   let p14:=fun hu=>k113 p13 hu
   k9 p10 p11 p14
  have k475:c 54 = 0 → c 58 = 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k245 hu a0
   let p1:=fun hu=>k109 hu a1
   let p2:=fun hu=>k473 hu p0 p1 a2
   let p3:=nn (fun hu=>k2 p2 p1 hu)
   let p4:=fun hu=>k119 hu a0
   let p5:=fun hu=>k463 hu a1 a2
   let p6:=fun hu=>k359 hu a1
   let p7:=fun hu=>k305 hu a1
   let p8:=fun hu=>k474 hu p3 p4 p5 p6 p7
   let p9:=fun hu=>k133 hu a2
   let p10:=fun hu=>k469 hu p8 p7 p9
   let p11:=nn (fun hu=>k71 hu p10 p5)
   let p12:=fun hu=>k330 hu a0
   let p13:=nn (fun hu=>k470 p11 hu p12 p9)
   let p14:=fun hu=>k161 hu p13
   let p15:=fun hu=>k355 hu p11
   let p16:=nn (fun hu=>k70 p15 p6 hu)
   let p17:=fun hu=>k171 hu p16
   let p18:=nn (fun hu=>k8 hu p14 p17)
   let p19:=fun hu=>k163 p18 hu
   let p20:=fun hu=>k112 hu p13
   let p21:=nn (fun hu=>k3 p4 p20 hu)
   let p22:=fun hu=>k118 p21 hu
   let p23:=nn (fun hu=>k33 p19 hu p22)
   let p24:=fun hu=>k286 p23 hu
   let p25:=fun hu=>k166 p18 hu
   let p26:=nn (fun hu=>k40 p25 p7 hu)
   let p27:=fun hu=>k303 p26 hu
   k63 p8 p24 p27
  have k476:c 42 = 1 → c 55 ≠ 0 → c 19 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 hu a0
   let p1:=fun hu=>k241 hu a0
   let p2:=nn (fun hu=>k23 hu p1 a2)
   let p3:=fun hu=>k243 p2 hu
   let p4:=fun hu=>k377 hu
   let p5:=nn (fun hu=>k65 p3 p4 hu)
   let p6:=fun hu=>k156 hu p5
   let p7:=nn (fun hu=>k7 hu p0 p6)
   let p8:=fun hu=>k149 p7 hu
   let p9:=fun hu=>k354 p5 hu
   let p10:=nn (fun hu=>k69 a1 hu p9)
   let p11:=fun hu=>k334 hu p10
   k50 p8 p11 a3
  have k477:c 0 = 2 → c 58 = 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k387 hu
   let p1:=nn (fun hu=>k460 a0 hu)
   let p2:=fun hu=>k258 hu p1
   let p3:=nn (fun hu=>k25 hu p0 p2)
   let p4:=fun hu=>k261 p3 hu
   let p5:=fun hu=>k475 hu a1 a2
   let p6:=fun hu=>k468 hu a1 a2
   let p7:=nn (fun hu=>k67 p5 p6 hu)
   let p8:=fun hu=>k247 hu p7
   let p9:=fun hu=>k103 a0 hu
   let p10:=fun hu=>k476 hu p4 p8 p9
   let p11:=fun hu=>k339 hu a2
   let p12:=nn (fun hu=>k52 hu p10 p11)
   let p13:=fun hu=>k327 hu p12
   let p14:=fun hu=>k332 hu p7
   let p15:=nn (fun hu=>k49 p13 hu p14)
   let p16:=fun hu=>k173 hu p15
   let p17:=fun hu=>k133 hu a2
   let p18:=fun hu=>k470 hu p16 p13 p17
   let p19:=fun hu=>k463 hu a1 a2
   let p20:=nn (fun hu=>k71 p18 hu p19)
   let p21:=fun hu=>k305 hu a1
   let p22:=nn (fun hu=>k469 p20 hu p21 p17)
   let p23:=fun hu=>k359 hu a1
   let p24:=nn (fun hu=>k474 p22 a0 hu p19 p23 p21)
   let p25:=fun hu=>k114 p24 hu
   let p26:=fun hu=>k386 hu
   let p27:=nn (fun hu=>k20 p25 p26 hu)
   let p28:=fun hu=>k312 hu p22
   let p29:=nn (fun hu=>k471 a0 hu p28)
   k230 p27 p29
  have k478:c 58 = 1 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k305 hu a0
   let p1:=fun hu=>k109 hu a0
   let p2:=fun hu=>k477 hu a0 a1
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=nn (fun hu=>k473 p3 hu p1 a1)
   let p5:=fun hu=>k240 p4 hu
   let p6:=fun hu=>k339 hu a1
   let p7:=nn (fun hu=>k52 p5 hu p6)
   let p8:=fun hu=>k328 hu p7
   let p9:=fun hu=>k475 hu a0 a1
   let p10:=fun hu=>k468 hu a0 a1
   let p11:=nn (fun hu=>k67 p9 p10 hu)
   let p12:=fun hu=>k332 hu p11
   let p13:=nn (fun hu=>k49 hu p8 p12)
   let p14:=fun hu=>k125 hu p13
   let p15:=fun hu=>k133 hu a1
   let p16:=nn (fun hu=>k5 p14 hu p15)
   let p17:=fun hu=>k129 p16 hu
   let p18:=fun hu=>k463 hu a0 a1
   let p19:=nn (fun hu=>k71 hu p17 p18)
   let p20:=fun hu=>k350 hu p19
   let p21:=fun hu=>k98 p3 hu
   let p22:=fun hu=>k355 hu p19
   let p23:=fun hu=>k359 hu a0
   let p24:=nn (fun hu=>k70 p22 p23 hu)
   let p25:=fun hu=>k317 hu p24
   let p26:=nn (fun hu=>k42 p21 hu p25)
   let p27:=fun hu=>k313 p26 hu
   let p28:=nn (fun hu=>k63 p20 p27 hu)
   let p29:=fun hu=>k303 hu p28
   let p30:=nn (fun hu=>k40 hu p0 p29)
   let p31:=fun hu=>k166 hu p30
   let p32:=fun hu=>k310 p26 hu
   let p33:=nn (fun hu=>k472 hu p3 p1)
   let p34:=fun hu=>k257 hu p33
   let p35:=fun hu=>k387 hu
   let p36:=nn (fun hu=>k25 p34 p35 hu)
   let p37:=fun hu=>k260 p36 hu
   let p38:=nn (fun hu=>k60 hu p32 p37)
   let p39:=fun hu=>k282 hu p38
   let p40:=fun hu=>k287 hu p28
   let p41:=nn (fun hu=>k33 p39 hu p40)
   let p42:=fun hu=>k164 hu p41
   let p43:=fun hu=>k281 hu p11
   let p44:=fun hu=>k462 hu p9 p8 p43
   let p45:=fun hu=>k464 hu p21 p18 p23 p0
   let p46:=nn (fun hu=>k9 p44 p45 hu)
   let p47:=fun hu=>k162 hu p46
   k8 p31 p42 p47
  have k479:c 57 = 0 → c 8 ≠ 1 → c 19 = 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k470 a0 a1 hu a3)
   let p1:=fun hu=>k330 p0 hu
   let p2:=fun hu=>k247 a2 hu
   let p3:=nn (fun hu=>k67 p1 hu p2)
   let p4:=fun hu=>k120 hu p3
   let p5:=fun hu=>k175 hu a0
   let p6:=nn (fun hu=>k9 p5 a1 hu)
   let p7:=fun hu=>k113 hu p6
   let p8:=nn (fun hu=>k3 hu p4 p7)
   let p9:=fun hu=>k114 p8 hu
   let p10:=fun hu=>k386 hu
   let p11:=fun hu=>k377 hu
   let p12:=fun hu=>k244 a2 hu
   let p13:=nn (fun hu=>k65 hu p11 p12)
   let p14:=fun hu=>k278 hu p13
   let p15:=fun hu=>k280 hu p3
   let p16:=nn (fun hu=>k30 p14 p15 hu)
   let p17:=fun hu=>k228 hu p16
   k20 p9 p10 p17
  have k480:c 8 ≠ 1 → c 57 ≠ 2 → c 51 ≠ 0 → c 19 = 2 → c 39 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k133 hu a5
   let p1:=fun hu=>k479 hu a0 a3 p0
   let p2:=nn (fun hu=>k71 p1 hu a1)
   let p3:=nn (fun hu=>k469 p2 a2 hu p0)
   let p4:=fun hu=>k167 hu p3
   let p5:=fun hu=>k478 hu a5
   let p6:=fun hu=>k363 hu a5
   let p7:=nn (fun hu=>k74 hu p5 p6)
   let p8:=fun hu=>k358 hu p7
   let p9:=fun hu=>k356 hu p2
   let p10:=nn (fun hu=>k70 p8 p9 hu)
   let p11:=fun hu=>k171 hu p10
   let p12:=nn (fun hu=>k8 hu p4 p11)
   let p13:=fun hu=>k160 p12 hu
   let p14:=fun hu=>k129 hu p2
   let p15:=nn (fun hu=>k5 hu p14 p0)
   let p16:=fun hu=>k125 p15 hu
   let p17:=nn (fun hu=>k49 p16 a4 hu)
   let p18:=fun hu=>k174 hu p17
   k9 p13 a0 p18
  have k481:c 1 = 0 → c 19 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k244 a1 hu
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k278 hu p2
   let p4:=fun hu=>k119 a0 hu
   let p5:=fun hu=>k247 a1 hu
   let p6:=nn (fun hu=>k67 p4 hu p5)
   let p7:=fun hu=>k280 hu p6
   let p8:=fun hu=>k114 a0 hu
   let p9:=fun hu=>k386 hu
   let p10:=nn (fun hu=>k20 p8 p9 hu)
   let p11:=fun hu=>k228 p10 hu
   k30 p3 p7 p11
  have k482:c 57 ≠ 2 → c 7 ≠ 0 → c 51 ≠ 0 → c 19 = 2 → c 39 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k480 hu a0 a2 a3 a4 a5)
   let p1:=fun hu=>k176 p0 hu
   let p2:=nn (fun hu=>k71 hu p1 a0)
   let p3:=fun hu=>k128 hu p2
   let p4:=fun hu=>k133 hu a5
   let p5:=nn (fun hu=>k5 p3 hu p4)
   let p6:=fun hu=>k478 hu a5
   let p7:=fun hu=>k363 hu a5
   let p8:=nn (fun hu=>k74 hu p6 p7)
   let p9:=fun hu=>k304 hu p8
   let p10:=fun hu=>k161 hu p0
   let p11:=nn (fun hu=>k8 a1 p10 hu)
   let p12:=fun hu=>k168 p11 hu
   let p13:=nn (fun hu=>k40 p9 hu p12)
   k123 p5 p13
  have k483:c 7 ≠ 0 → c 51 ≠ 0 → c 19 = 2 → c 39 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k478 hu a4
   let p1:=fun hu=>k363 hu a4
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k358 hu p2
   let p4:=nn (fun hu=>k482 hu a0 a1 a2 a3 a4)
   let p5:=fun hu=>k357 hu p4
   let p6:=nn (fun hu=>k70 p3 hu p5)
   let p7:=fun hu=>k170 hu p6
   let p8:=nn (fun hu=>k8 a0 p7 hu)
   let p9:=fun hu=>k304 hu p2
   let p10:=fun hu=>k352 hu p4
   let p11:=nn (fun hu=>k63 a1 hu p10)
   let p12:=fun hu=>k302 hu p11
   let p13:=nn (fun hu=>k40 p9 p12 hu)
   k168 p8 p13
  have k484:c 57 = 2 → c 28 ≠ 0 → c 8 ≠ 0 → c 51 ≠ 0 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k177 hu a0
   let p1:=nn (fun hu=>k9 a2 hu p0)
   let p2:=fun hu=>k112 hu p1
   let p3:=nn (fun hu=>k3 a4 p2 hu)
   let p4:=fun hu=>k352 hu a0
   let p5:=nn (fun hu=>k63 a3 hu p4)
   let p6:=fun hu=>k286 hu p5
   let p7:=nn (fun hu=>k33 a1 p6 hu)
   k118 p3 p7
  have k485:c 51 ≠ 0 → c 19 = 2 → c 39 ≠ 1 → c 49 ≠ 2 → c 59 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k481 hu a1
   let p2:=nn (fun hu=>k483 hu a0 a1 a2 a4)
   let p3:=fun hu=>k163 p2 hu
   let p4:=fun hu=>k160 p2 hu
   let p5:=fun hu=>k484 hu p3 p4 a0 p1
   let p6:=nn (fun hu=>k480 hu p5 a0 a1 a2 a4)
   let p7:=fun hu=>k112 hu p6
   let p8:=nn (fun hu=>k3 p1 p7 hu)
   let p9:=fun hu=>k115 p8 hu
   let p10:=nn (fun hu=>k20 hu p0 p9)
   let p11:=fun hu=>k229 p10 hu
   let p12:=fun hu=>k118 p8 hu
   let p13:=nn (fun hu=>k33 p3 hu p12)
   let p14:=fun hu=>k283 p13 hu
   k60 p11 p14 a3
  have k486:c 1 = 2 → c 28 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k115 a0 hu
   let p2:=nn (fun hu=>k20 hu p0 p1)
   let p3:=fun hu=>k229 p2 hu
   let p4:=fun hu=>k118 a0 hu
   let p5:=nn (fun hu=>k33 a1 hu p4)
   let p6:=fun hu=>k283 p5 hu
   k60 p3 p6 a2
  have k487:c 42 = 1 → c 21 = 2 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k478 hu a2
   let p1:=fun hu=>k363 hu a2
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k358 hu p2
   let p4:=fun hu=>k108 hu p2
   let p5:=fun hu=>k258 a1 hu
   let p6:=fun hu=>k460 hu p5
   let p7:=nn (fun hu=>k2 p4 hu p6)
   let p8:=fun hu=>k102 p7 hu
   let p9:=fun hu=>k336 hu a2
   let p10:=nn (fun hu=>k50 hu p8 p9)
   let p11:=fun hu=>k333 p10 hu
   let p12:=nn (fun hu=>k476 a0 p11 hu p9)
   let p13:=fun hu=>k328 hu a0
   let p14:=fun hu=>k260 a1 hu
   let p15:=nn (fun hu=>k485 hu p12 p13 p14 a2)
   let p16:=fun hu=>k312 hu p15
   let p17:=fun hu=>k99 p7 hu
   let p18:=nn (fun hu=>k42 p16 p17 hu)
   let p19:=fun hu=>k317 p18 hu
   let p20:=nn (fun hu=>k70 p3 hu p19)
   let p21:=fun hu=>k170 hu p20
   let p22:=fun hu=>k285 hu p15
   let p23:=fun hu=>k481 hu p12
   let p24:=fun hu=>k486 hu p22 p14
   let p25:=nn (fun hu=>k3 p23 hu p24)
   let p26:=fun hu=>k117 p25 hu
   let p27:=nn (fun hu=>k33 p22 p26 hu)
   let p28:=fun hu=>k165 hu p27
   let p29:=nn (fun hu=>k8 hu p21 p28)
   let p30:=fun hu=>k160 p29 hu
   let p31:=fun hu=>k112 p25 hu
   let p32:=fun hu=>k120 p25 hu
   let p33:=fun hu=>k247 p12 hu
   let p34:=nn (fun hu=>k67 hu p32 p33)
   let p35:=fun hu=>k330 hu p34
   let p36:=nn (fun hu=>k49 p35 p13 hu)
   let p37:=fun hu=>k174 hu p36
   k9 p30 p31 p37
  have k488:c 1 = 1 → c 8 ≠ 2 → c 7 ≠ 1 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k112 a0 hu
   let p1:=nn (fun hu=>k9 hu p0 a1)
   let p2:=fun hu=>k160 hu p1
   let p3:=fun hu=>k117 a0 hu
   let p4:=nn (fun hu=>k33 a3 p3 hu)
   let p5:=fun hu=>k165 hu p4
   k8 p2 a2 p5
  have k489:c 51 = 0 → c 39 ≠ 0 → c 19 ≠ 0 → c 34 ≠ 1 → c 49 ≠ 2 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k350 a0 hu
   let p1:=fun hu=>k312 hu a0
   let p2:=nn (fun hu=>k42 p1 a3 hu)
   let p3:=fun hu=>k317 p2 hu
   let p4:=nn (fun hu=>k70 a5 hu p3)
   let p5:=fun hu=>k356 p4 hu
   let p6:=nn (fun hu=>k71 p0 p5 hu)
   let p7:=fun hu=>k177 hu p6
   let p8:=fun hu=>k170 hu p4
   let p9:=fun hu=>k285 hu a0
   let p10:=fun hu=>k488 hu p7 p8 p9
   let p11:=fun hu=>k486 hu p9 a4
   let p12:=nn (fun hu=>k3 hu p10 p11)
   let p13:=fun hu=>k111 p12 hu
   let p14:=nn (fun hu=>k9 p13 hu p7)
   let p15:=fun hu=>k173 p14 hu
   let p16:=nn (fun hu=>k49 a1 p15 hu)
   let p17:=fun hu=>k119 p12 hu
   let p18:=fun hu=>k481 p12 hu
   let p19:=nn (fun hu=>k23 a2 hu p18)
   let p20:=fun hu=>k246 p19 hu
   let p21:=nn (fun hu=>k67 p17 p20 hu)
   k332 p16 p21
  have k490:c 51 = 2 → c 28 ≠ 0 → c 34 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k314 hu a0
   let p1:=nn (fun hu=>k42 hu a2 p0)
   let p2:=fun hu=>k309 p1 hu
   let p3:=fun hu=>k287 hu a0
   let p4:=nn (fun hu=>k33 a1 hu p3)
   let p5:=fun hu=>k283 p4 hu
   k60 p2 p5 a3
  have k491:c 1 = 0 → c 57 ≠ 1 → c 42 = 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=fun hu=>k327 hu a2
   let p2:=fun hu=>k119 a0 hu
   let p3:=fun hu=>k240 hu a2
   let p4:=fun hu=>k481 a0 hu
   let p5:=nn (fun hu=>k23 p3 hu p4)
   let p6:=fun hu=>k246 p5 hu
   let p7:=nn (fun hu=>k67 p2 p6 hu)
   let p8:=fun hu=>k332 hu p7
   let p9:=nn (fun hu=>k49 p1 hu p8)
   let p10:=fun hu=>k173 hu p9
   let p11:=nn (fun hu=>k9 p0 p10 hu)
   let p12:=fun hu=>k470 hu p10 p1 a3
   let p13:=nn (fun hu=>k71 p12 a1 hu)
   k177 p11 p13
  have k492:c 28 ≠ 0 → c 21 = 2 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k487 hu a1 a2
   let p1:=fun hu=>k339 hu a2
   let p2:=nn (fun hu=>k52 hu p0 p1)
   let p3:=fun hu=>k327 hu p2
   let p4:=fun hu=>k240 hu p2
   let p5:=fun hu=>k478 hu a2
   let p6:=fun hu=>k363 hu a2
   let p7:=nn (fun hu=>k74 hu p5 p6)
   let p8:=fun hu=>k108 hu p7
   let p9:=fun hu=>k258 a1 hu
   let p10:=fun hu=>k460 hu p9
   let p11:=nn (fun hu=>k2 p8 hu p10)
   let p12:=fun hu=>k99 p11 hu
   let p13:=fun hu=>k260 a1 hu
   let p14:=fun hu=>k358 hu p7
   let p15:=fun hu=>k489 hu p3 p4 p12 p13 p14
   let p16:=fun hu=>k490 hu a0 p12 p13
   let p17:=nn (fun hu=>k63 p15 hu p16)
   let p18:=fun hu=>k351 p17 hu
   let p19:=fun hu=>k133 hu a2
   let p20:=fun hu=>k491 hu p18 p2 p19
   let p21:=fun hu=>k486 hu a0 p13
   let p22:=nn (fun hu=>k3 p20 hu p21)
   let p23:=fun hu=>k112 p22 hu
   let p24:=fun hu=>k470 hu p23 p3 p19
   let p25:=nn (fun hu=>k71 p24 p18 hu)
   let p26:=fun hu=>k177 hu p25
   let p27:=nn (fun hu=>k488 p22 p26 hu a0)
   let p28:=fun hu=>k357 hu p25
   let p29:=nn (fun hu=>k70 p14 hu p28)
   k170 p27 p29
  have k493:c 51 = 1 → c 21 = 2 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k478 hu a2
   let p1:=fun hu=>k363 hu a2
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k358 hu p2
   let p4:=nn (fun hu=>k492 hu a1 a2)
   let p5:=fun hu=>k163 hu p4
   let p6:=fun hu=>k304 hu p2
   let p7:=fun hu=>k302 hu a0
   let p8:=nn (fun hu=>k40 p6 p7 hu)
   let p9:=fun hu=>k168 hu p8
   let p10:=nn (fun hu=>k8 p5 hu p9)
   let p11:=fun hu=>k170 p10 hu
   let p12:=nn (fun hu=>k70 p3 p11 hu)
   let p13:=fun hu=>k161 p10 hu
   let p14:=fun hu=>k487 hu a1 a2
   let p15:=fun hu=>k339 hu a2
   let p16:=nn (fun hu=>k52 hu p14 p15)
   let p17:=fun hu=>k327 hu p16
   let p18:=fun hu=>k133 hu a2
   let p19:=fun hu=>k470 hu p13 p17 p18
   let p20:=fun hu=>k351 a0 hu
   let p21:=nn (fun hu=>k71 p19 p20 hu)
   k357 p12 p21
  have k494:c 21 = 2 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k478 hu a1
   let p1:=fun hu=>k363 hu a1
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k358 hu p2
   let p4:=nn (fun hu=>k492 hu a0 a1)
   let p5:=fun hu=>k163 hu p4
   let p6:=fun hu=>k304 hu p2
   let p7:=fun hu=>k285 p4 hu
   let p8:=fun hu=>k493 hu a0 a1
   let p9:=nn (fun hu=>k63 p7 p8 hu)
   let p10:=fun hu=>k303 hu p9
   let p11:=nn (fun hu=>k40 p6 hu p10)
   let p12:=fun hu=>k167 hu p11
   let p13:=nn (fun hu=>k8 p5 p12 hu)
   let p14:=fun hu=>k171 p13 hu
   let p15:=nn (fun hu=>k70 p3 hu p14)
   let p16:=fun hu=>k123 hu p11
   let p17:=fun hu=>k133 hu a1
   let p18:=nn (fun hu=>k5 hu p16 p17)
   let p19:=fun hu=>k128 p18 hu
   let p20:=fun hu=>k352 p9 hu
   let p21:=nn (fun hu=>k71 p19 hu p20)
   k356 p15 p21
  have k495:c 28 = 1 → c 1 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k117 hu a0
   let p1:=nn (fun hu=>k3 hu p0 a1)
   let p2:=fun hu=>k114 p1 hu
   let p3:=fun hu=>k386 hu
   let p4:=fun hu=>k283 a0 hu
   let p5:=nn (fun hu=>k60 a2 p4 hu)
   let p6:=fun hu=>k230 hu p5
   k20 p2 p3 p6
  have k496:c 7 = 0 → c 57 = 1 → c 51 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=fun hu=>k160 a0 hu
   let p2:=fun hu=>k176 hu a1
   let p3:=nn (fun hu=>k9 p1 p2 hu)
   let p4:=fun hu=>k113 hu p3
   let p5:=fun hu=>k387 hu
   let p6:=fun hu=>k494 hu a3
   let p7:=nn (fun hu=>k25 hu p5 p6)
   let p8:=fun hu=>k259 p7 hu
   let p9:=fun hu=>k495 hu p4 p8
   let p10:=nn (fun hu=>k33 p0 p9 hu)
   let p11:=fun hu=>k287 p10 hu
   let p12:=nn (fun hu=>k63 hu a2 p11)
   let p13:=fun hu=>k129 hu a1
   let p14:=fun hu=>k133 hu a3
   let p15:=nn (fun hu=>k5 hu p13 p14)
   let p16:=fun hu=>k125 p15 hu
   let p17:=fun hu=>k174 p3 hu
   let p18:=nn (fun hu=>k49 p16 hu p17)
   let p19:=fun hu=>k328 p18 hu
   let p20:=fun hu=>k339 hu a3
   let p21:=nn (fun hu=>k52 hu p19 p20)
   let p22:=fun hu=>k240 hu p21
   let p23:=fun hu=>k284 p10 hu
   let p24:=nn (fun hu=>k60 p8 hu p23)
   let p25:=fun hu=>k310 hu p24
   let p26:=fun hu=>k169 a0 hu
   k489 p12 p16 p22 p25 p23 p26
  have k497:c 57 = 1 → c 51 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k478 hu a2
   let p1:=fun hu=>k363 hu a2
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k108 hu p2
   let p4:=fun hu=>k496 hu a0 a1 a2
   let p5:=fun hu=>k358 hu p2
   let p6:=fun hu=>k356 hu a0
   let p7:=nn (fun hu=>k70 p5 p6 hu)
   let p8:=fun hu=>k171 hu p7
   let p9:=nn (fun hu=>k8 p4 hu p8)
   let p10:=fun hu=>k167 p9 hu
   let p11:=fun hu=>k133 hu a2
   let p12:=nn (fun hu=>k469 a0 hu p10 p11)
   let p13:=fun hu=>k312 hu p12
   let p14:=fun hu=>k317 hu p7
   let p15:=nn (fun hu=>k42 p13 hu p14)
   let p16:=fun hu=>k99 hu p15
   let p17:=fun hu=>k285 hu p12
   let p18:=fun hu=>k164 p9 hu
   let p19:=nn (fun hu=>k33 p17 p18 hu)
   let p20:=fun hu=>k284 p19 hu
   let p21:=fun hu=>k471 hu p20 p13
   k2 p3 p16 p21
  have k498:c 57 = 0 → c 51 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k478 hu a2
   let p1:=fun hu=>k363 hu a2
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k304 hu p2
   let p4:=fun hu=>k128 hu a0
   let p5:=fun hu=>k133 hu a2
   let p6:=nn (fun hu=>k5 p4 hu p5)
   let p7:=fun hu=>k123 p6 hu
   let p8:=fun hu=>k350 hu a0
   let p9:=nn (fun hu=>k63 p8 a1 hu)
   let p10:=fun hu=>k303 hu p9
   k40 p3 p7 p10
  have k499:c 51 ≠ 1 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k498 hu a0 a1
   let p1:=fun hu=>k497 hu a0 a1
   let p2:=nn (fun hu=>k71 p0 p1 hu)
   let p3:=fun hu=>k177 hu p2
   let p4:=fun hu=>k478 hu a1
   let p5:=fun hu=>k363 hu a1
   let p6:=nn (fun hu=>k74 hu p4 p5)
   let p7:=fun hu=>k358 hu p6
   let p8:=fun hu=>k357 hu p2
   let p9:=nn (fun hu=>k70 p7 hu p8)
   let p10:=fun hu=>k170 hu p9
   let p11:=fun hu=>k352 hu p2
   let p12:=nn (fun hu=>k63 hu a0 p11)
   let p13:=fun hu=>k285 hu p12
   let p14:=fun hu=>k488 hu p3 p10 p13
   let p15:=fun hu=>k312 hu p12
   let p16:=fun hu=>k316 hu p9
   let p17:=nn (fun hu=>k42 p15 p16 hu)
   let p18:=fun hu=>k311 p17 hu
   let p19:=fun hu=>k486 hu p13 p18
   let p20:=nn (fun hu=>k3 hu p14 p19)
   let p21:=fun hu=>k133 hu a1
   let p22:=fun hu=>k491 p20 p1 hu p21
   let p23:=fun hu=>k339 hu a1
   let p24:=nn (fun hu=>k52 p22 hu p23)
   let p25:=fun hu=>k387 hu
   let p26:=fun hu=>k494 hu a1
   let p27:=nn (fun hu=>k25 hu p25 p26)
   let p28:=fun hu=>k261 p27 hu
   let p29:=fun hu=>k481 p20 hu
   let p30:=fun hu=>k336 hu a1
   k476 p24 p28 p29 p30
  have k500:c 1 = 0 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k499 hu a1)
   let p1:=fun hu=>k351 p0 hu
   let p2:=fun hu=>k133 hu a1
   let p3:=fun hu=>k491 a0 p1 hu p2
   let p4:=fun hu=>k387 hu
   let p5:=fun hu=>k494 hu a1
   let p6:=nn (fun hu=>k25 hu p4 p5)
   let p7:=fun hu=>k261 p6 hu
   let p8:=fun hu=>k481 a0 hu
   let p9:=fun hu=>k336 hu a1
   let p10:=fun hu=>k476 hu p7 p8 p9
   let p11:=fun hu=>k339 hu a1
   k52 p3 p10 p11
  have k501:c 57 = 2 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k478 hu a1
   let p1:=fun hu=>k363 hu a1
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k358 hu p2
   let p4:=fun hu=>k357 hu a0
   let p5:=nn (fun hu=>k70 p3 hu p4)
   let p6:=fun hu=>k170 hu p5
   let p7:=fun hu=>k304 hu p2
   let p8:=nn (fun hu=>k499 hu a1)
   let p9:=fun hu=>k302 hu p8
   let p10:=nn (fun hu=>k40 p7 p9 hu)
   let p11:=fun hu=>k168 hu p10
   let p12:=nn (fun hu=>k8 hu p6 p11)
   let p13:=fun hu=>k163 p12 hu
   let p14:=fun hu=>k160 p12 hu
   let p15:=fun hu=>k64 hu p8
   let p16:=fun hu=>k500 hu a1
   k484 a0 p13 p14 p15 p16
  have k502:c 28 = 2 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k499 hu a1)
   let p1:=fun hu=>k351 p0 hu
   let p2:=fun hu=>k501 hu a1
   let p3:=nn (fun hu=>k71 hu p1 p2)
   let p4:=fun hu=>k500 hu a1
   let p5:=fun hu=>k118 hu a0
   let p6:=nn (fun hu=>k3 p4 hu p5)
   let p7:=fun hu=>k112 p6 hu
   let p8:=fun hu=>k133 hu a1
   let p9:=nn (fun hu=>k470 p3 p7 hu p8)
   let p10:=fun hu=>k327 p9 hu
   let p11:=fun hu=>k387 hu
   let p12:=fun hu=>k494 hu a1
   let p13:=nn (fun hu=>k25 hu p11 p12)
   let p14:=fun hu=>k261 p13 hu
   let p15:=fun hu=>k479 p3 p7 hu p8
   let p16:=fun hu=>k336 hu a1
   let p17:=fun hu=>k476 hu p14 p15 p16
   let p18:=fun hu=>k339 hu a1
   k52 p10 p17 p18
  have k503:c 59 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k499 hu a0)
   let p1:=fun hu=>k351 p0 hu
   let p2:=fun hu=>k501 hu a0
   let p3:=nn (fun hu=>k71 hu p1 p2)
   let p4:=fun hu=>k286 hu p0
   let p5:=fun hu=>k502 hu a0
   let p6:=nn (fun hu=>k33 hu p4 p5)
   let p7:=fun hu=>k163 hu p6
   let p8:=fun hu=>k478 hu a0
   let p9:=fun hu=>k363 hu a0
   let p10:=nn (fun hu=>k74 hu p8 p9)
   let p11:=fun hu=>k304 hu p10
   let p12:=fun hu=>k302 hu p0
   let p13:=nn (fun hu=>k40 p11 p12 hu)
   let p14:=fun hu=>k168 hu p13
   let p15:=nn (fun hu=>k8 p7 hu p14)
   let p16:=fun hu=>k161 p15 hu
   let p17:=fun hu=>k133 hu a0
   let p18:=nn (fun hu=>k470 p3 p16 hu p17)
   let p19:=fun hu=>k327 p18 hu
   let p20:=fun hu=>k387 hu
   let p21:=fun hu=>k494 hu a0
   let p22:=nn (fun hu=>k25 hu p20 p21)
   let p23:=fun hu=>k261 p22 hu
   let p24:=fun hu=>k479 p3 p16 hu p17
   let p25:=fun hu=>k336 hu a0
   let p26:=fun hu=>k476 hu p23 p24 p25
   let p27:=fun hu=>k339 hu a0
   k52 p19 p26 p27
  have k504:c 57 = 1 → c 34 ≠ 1 → c 2 ≠ 2 → c 7 ≠ 0 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k351 hu a0
   let p1:=nn (fun hu=>k63 a4 p0 hu)
   let p2:=fun hu=>k314 hu p1
   let p3:=nn (fun hu=>k42 hu a1 p2)
   let p4:=fun hu=>k315 p3 hu
   let p5:=fun hu=>k356 hu a0
   let p6:=nn (fun hu=>k469 a0 a4 hu a2)
   let p7:=fun hu=>k167 hu p6
   let p8:=nn (fun hu=>k8 a3 p7 hu)
   let p9:=fun hu=>k171 p8 hu
   k70 p4 p5 p9
  have k505:c 57 = 2 → c 32 ≠ 0 → c 58 ≠ 1 → c 7 ≠ 0 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k352 hu a0
   let p1:=nn (fun hu=>k63 a4 hu p0)
   let p2:=fun hu=>k302 hu p1
   let p3:=nn (fun hu=>k40 a1 p2 hu)
   let p4:=fun hu=>k306 p3 hu
   let p5:=nn (fun hu=>k74 hu a2 p4)
   let p6:=fun hu=>k358 hu p5
   let p7:=fun hu=>k168 hu p3
   let p8:=nn (fun hu=>k8 a3 hu p7)
   let p9:=fun hu=>k170 p8 hu
   let p10:=fun hu=>k357 hu a0
   k70 p6 p9 p10
  have k506:c 59 = 1 → c 2 ≠ 2 → c 28 = 0 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k282 a2 hu
   let p2:=fun hu=>k132 hu a0
   let p3:=nn (fun hu=>k5 hu p2 a1)
   let p4:=fun hu=>k128 p3 hu
   let p5:=fun hu=>k122 p3 hu
   let p6:=fun hu=>k362 hu a0
   let p7:=fun hu=>k163 hu a2
   let p8:=fun hu=>k505 hu p5 p6 p7 a3
   let p9:=nn (fun hu=>k71 p4 hu p8)
   let p10:=nn (fun hu=>k504 p9 hu a1 p7 a3)
   let p11:=fun hu=>k310 p10 hu
   let p12:=nn (fun hu=>k60 p1 p11 hu)
   let p13:=fun hu=>k260 hu p12
   let p14:=nn (fun hu=>k25 hu p0 p13)
   let p15:=fun hu=>k257 p14 hu
   let p16:=fun hu=>k99 hu p10
   let p17:=fun hu=>k406 hu p15 p16
   let p18:=fun hu=>k417 hu p17 p15
   let p19:=nn (fun hu=>k2 p18 p16 hu)
   let p20:=fun hu=>k356 hu p9
   let p21:=nn (fun hu=>k469 p9 a3 hu a1)
   let p22:=fun hu=>k167 hu p21
   let p23:=nn (fun hu=>k8 p7 p22 hu)
   let p24:=fun hu=>k171 p23 hu
   let p25:=nn (fun hu=>k70 hu p20 p24)
   let p26:=fun hu=>k358 p25 hu
   let p27:=nn (fun hu=>k74 p26 p6 hu)
   k110 p19 p27
  have k507:c 0 ≠ 1 → c 45 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k2 hu a0 a2)
   let p1:=fun hu=>k406 hu a1 a0
   k417 p0 p1 a1
  have k508:c 42 = 2 → c 8 ≠ 2 → c 39 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu a0
   let p1:=nn (fun hu=>k49 hu a2 p0)
   let p2:=fun hu=>k330 p1 hu
   let p3:=fun hu=>k172 hu p1
   let p4:=nn (fun hu=>k9 p3 hu a1)
   let p5:=fun hu=>k112 hu p4
   let p6:=nn (fun hu=>k3 a3 p5 hu)
   let p7:=fun hu=>k121 p6 hu
   let p8:=nn (fun hu=>k67 p2 hu p7)
   let p9:=fun hu=>k246 hu p8
   let p10:=fun hu=>k242 hu a0
   let p11:=nn (fun hu=>k23 hu p9 p10)
   let p12:=fun hu=>k243 p11 hu
   let p13:=fun hu=>k377 hu
   let p14:=fun hu=>k386 hu
   let p15:=fun hu=>k115 p6 hu
   let p16:=nn (fun hu=>k20 hu p14 p15)
   let p17:=fun hu=>k227 p16 hu
   let p18:=fun hu=>k280 hu p8
   let p19:=nn (fun hu=>k30 p17 p18 hu)
   let p20:=fun hu=>k279 p19 hu
   k65 p12 p13 p20
  have k509:c 52 = 2 → c 19 ≠ 1 → c 8 ≠ 2 → c 39 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k244 hu a0
   let p2:=nn (fun hu=>k23 hu a1 p1)
   let p3:=fun hu=>k245 p2 hu
   let p4:=fun hu=>k279 hu a0
   let p5:=fun hu=>k462 hu p3 a3 p4
   let p6:=nn (fun hu=>k9 p5 hu a2)
   let p7:=fun hu=>k112 hu p6
   let p8:=nn (fun hu=>k3 a4 p7 hu)
   let p9:=fun hu=>k115 p8 hu
   let p10:=nn (fun hu=>k20 hu p0 p9)
   let p11:=fun hu=>k227 p10 hu
   let p12:=fun hu=>k121 p8 hu
   let p13:=nn (fun hu=>k67 p3 hu p12)
   let p14:=fun hu=>k280 hu p13
   k30 p11 p14 p4
  have k510:c 57 = 2 → c 39 ≠ 1 → c 58 ≠ 0 → c 42 ≠ 0 → c 40 ≠ 0 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k177 hu a0
   let p2:=fun hu=>k508 hu p1 a1 a5
   let p3:=nn (fun hu=>k52 a3 hu p2)
   let p4:=fun hu=>k241 hu p3
   let p5:=fun hu=>k509 hu p4 p1 a1 a5
   let p6:=nn (fun hu=>k65 hu p0 p5)
   let p7:=fun hu=>k155 hu p6
   let p8:=fun hu=>k153 hu p3
   let p9:=nn (fun hu=>k7 p7 p8 hu)
   let p10:=fun hu=>k151 p9 hu
   let p11:=nn (fun hu=>k50 a4 hu p10)
   let p12:=fun hu=>k102 hu p11
   let p13:=fun hu=>k387 hu
   let p14:=fun hu=>k353 p6 hu
   let p15:=fun hu=>k334 p11 hu
   let p16:=nn (fun hu=>k69 p14 p15 hu)
   let p17:=fun hu=>k262 hu p16
   let p18:=nn (fun hu=>k25 hu p13 p17)
   let p19:=fun hu=>k257 p18 hu
   let p20:=nn (fun hu=>k507 p12 p19 hu)
   let p21:=fun hu=>k418 p18 a0 hu
   let p22:=nn (fun hu=>k74 a2 p21 hu)
   k110 p20 p22
  have k511:c 8 ≠ 2 → c 42 = 1 → c 56 ≠ 0 → c 8 ≠ 0 → c 39 ≠ 1 → c 58 ≠ 0 → c 40 ≠ 0 → c 28 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k241 hu a1
   let p2:=fun hu=>k116 hu a7
   let p3:=fun hu=>k509 hu p1 a0 a4 p2
   let p4:=nn (fun hu=>k65 hu p0 p3)
   let p5:=fun hu=>k155 hu p4
   let p6:=fun hu=>k153 hu a1
   let p7:=nn (fun hu=>k7 p5 p6 hu)
   let p8:=fun hu=>k151 p7 hu
   let p9:=nn (fun hu=>k50 a6 hu p8)
   let p10:=fun hu=>k102 hu p9
   let p11:=fun hu=>k163 hu a7
   let p12:=nn (fun hu=>k9 a3 hu a0)
   let p13:=fun hu=>k161 hu p12
   let p14:=nn (fun hu=>k8 p11 p13 hu)
   let p15:=fun hu=>k171 p14 hu
   let p16:=nn (fun hu=>k70 a2 hu p15)
   let p17:=fun hu=>k359 p16 hu
   let p18:=nn (fun hu=>k74 a5 p17 hu)
   let p19:=fun hu=>k110 hu p18
   let p20:=nn (fun hu=>k507 p10 hu p19)
   let p21:=fun hu=>k257 hu p20
   let p22:=fun hu=>k387 hu
   let p23:=fun hu=>k353 p4 hu
   let p24:=fun hu=>k334 p9 hu
   let p25:=nn (fun hu=>k69 p23 p24 hu)
   let p26:=fun hu=>k262 hu p25
   k25 p21 p22 p26
  have k512:c 21 = 2 → c 0 ≠ 1 → c 34 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k258 a0 hu
   let p1:=fun hu=>k460 hu p0
   let p2:=nn (fun hu=>k2 hu a1 p1)
   let p3:=fun hu=>k98 p2 hu
   let p4:=fun hu=>k260 a0 hu
   let p5:=nn (fun hu=>k60 a3 hu p4)
   let p6:=fun hu=>k310 hu p5
   k42 p3 p6 a2
  have k513:c 42 = 1 → c 57 = 0 → c 39 ≠ 1 → c 58 ≠ 0 → c 40 ≠ 0 → c 2 ≠ 2 → c 28 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k355 hu a1
   let p1:=fun hu=>k163 hu a6
   let p2:=fun hu=>k175 hu a1
   let p3:=nn (fun hu=>k511 hu a0 p0 p2 a2 a3 a4 a6)
   let p4:=fun hu=>k162 hu p3
   let p5:=nn (fun hu=>k8 p1 hu p4)
   let p6:=fun hu=>k170 p5 hu
   let p7:=nn (fun hu=>k70 p0 p6 hu)
   let p8:=fun hu=>k360 p7 hu
   let p9:=nn (fun hu=>k74 a3 hu p8)
   let p10:=fun hu=>k109 hu p9
   let p11:=fun hu=>k387 hu
   let p12:=fun hu=>k317 hu p7
   let p13:=fun hu=>k282 a6 hu
   let p14:=fun hu=>k512 hu p10 p12 p13
   let p15:=nn (fun hu=>k25 hu p11 p14)
   let p16:=fun hu=>k257 p15 hu
   let p17:=nn (fun hu=>k507 p10 p16 hu)
   let p18:=fun hu=>k261 p15 hu
   let p19:=fun hu=>k10 hu p3
   let p20:=fun hu=>k479 a1 p19 hu a5
   let p21:=nn (fun hu=>k476 a0 p18 p20 hu)
   k103 p17 p21
  have k514:c 2 ≠ 2 → c 28 = 0 → c 51 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k506 hu a0 a1 a2
   let p1:=fun hu=>k503 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k335 hu p2
   let p4:=fun hu=>k361 hu p2
   let p5:=fun hu=>k131 hu p2
   let p6:=nn (fun hu=>k5 p5 hu a0)
   let p7:=fun hu=>k129 p6 hu
   let p8:=fun hu=>k126 p6 hu
   let p9:=fun hu=>k337 hu p2
   let p10:=fun hu=>k116 hu a1
   let p11:=fun hu=>k510 hu p8 p4 p9 p3 p10
   let p12:=nn (fun hu=>k71 hu p7 p11)
   let p13:=fun hu=>k355 hu p12
   let p14:=fun hu=>k163 hu a1
   let p15:=fun hu=>k513 hu p12 p8 p4 p3 a0 a1
   let p16:=nn (fun hu=>k52 p9 p15 hu)
   let p17:=nn (fun hu=>k508 p16 hu p8 p10)
   let p18:=fun hu=>k162 hu p17
   let p19:=nn (fun hu=>k8 p14 hu p18)
   let p20:=fun hu=>k170 p19 hu
   let p21:=nn (fun hu=>k70 p13 p20 hu)
   let p22:=fun hu=>k360 p21 hu
   let p23:=nn (fun hu=>k74 p4 hu p22)
   let p24:=fun hu=>k109 hu p23
   let p25:=fun hu=>k387 hu
   let p26:=fun hu=>k317 hu p21
   let p27:=fun hu=>k282 a1 hu
   let p28:=fun hu=>k512 hu p24 p26 p27
   let p29:=nn (fun hu=>k25 hu p25 p28)
   let p30:=fun hu=>k257 p29 hu
   let p31:=nn (fun hu=>k507 p24 p30 hu)
   let p32:=fun hu=>k103 p31 hu
   let p33:=nn (fun hu=>k50 p3 hu p32)
   let p34:=fun hu=>k150 hu p33
   let p35:=fun hu=>k154 hu p16
   let p36:=nn (fun hu=>k7 hu p34 p35)
   let p37:=fun hu=>k155 p36 hu
   let p38:=fun hu=>k377 hu
   let p39:=fun hu=>k261 p29 hu
   let p40:=fun hu=>k334 p33 hu
   let p41:=nn (fun hu=>k69 p39 p40 hu)
   let p42:=fun hu=>k354 hu p41
   k65 p37 p38 p42
  have k515:c 58 = 1 → c 40 ≠ 2 → c 55 ≠ 0 → c 57 ≠ 2 → c 39 ≠ 2 → c 28 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=fun hu=>k478 a0 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k337 hu p2
   let p4:=fun hu=>k377 hu
   let p5:=fun hu=>k335 hu p2
   let p6:=nn (fun hu=>k50 p5 hu a1)
   let p7:=fun hu=>k334 p6 hu
   let p8:=nn (fun hu=>k69 a2 p7 hu)
   let p9:=fun hu=>k354 hu p8
   let p10:=nn (fun hu=>k65 hu p4 p9)
   let p11:=fun hu=>k155 hu p10
   let p12:=fun hu=>k150 hu p6
   let p13:=nn (fun hu=>k7 p11 p12 hu)
   let p14:=fun hu=>k154 p13 hu
   let p15:=nn (fun hu=>k52 p3 hu p14)
   let p16:=fun hu=>k328 hu p15
   let p17:=nn (fun hu=>k49 hu p16 a4)
   let p18:=fun hu=>k172 hu p17
   let p19:=fun hu=>k116 hu a5
   let p20:=fun hu=>k330 p17 hu
   let p21:=nn (fun hu=>k476 p15 a2 hu a1)
   let p22:=fun hu=>k247 p21 hu
   let p23:=nn (fun hu=>k67 p20 hu p22)
   let p24:=fun hu=>k120 hu p23
   let p25:=nn (fun hu=>k3 p19 p24 hu)
   let p26:=fun hu=>k113 p25 hu
   let p27:=nn (fun hu=>k9 p18 hu p26)
   let p28:=fun hu=>k75 hu a0
   let p29:=nn (fun hu=>k511 p26 p15 hu p18 p16 p28 p5 a5)
   let p30:=fun hu=>k315 hu p29
   let p31:=fun hu=>k359 hu a0
   let p32:=fun hu=>k305 hu a0
   k464 p27 p30 a3 p31 p32
  have k516:c 58 = 0 → c 57 ≠ 2 → c 39 ≠ 2 → c 32 ≠ 2 → c 7 ≠ 0 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k358 hu a0
   let p1:=fun hu=>k304 hu a0
   let p2:=nn (fun hu=>k40 p1 hu a3)
   let p3:=fun hu=>k167 hu p2
   let p4:=nn (fun hu=>k8 a4 p3 hu)
   let p5:=fun hu=>k171 p4 hu
   let p6:=nn (fun hu=>k70 p0 hu p5)
   let p7:=fun hu=>k356 p6 hu
   let p8:=nn (fun hu=>k71 hu p7 a1)
   let p9:=fun hu=>k175 hu p8
   let p10:=fun hu=>k162 p4 hu
   let p11:=nn (fun hu=>k9 p9 hu p10)
   let p12:=fun hu=>k173 p11 hu
   let p13:=nn (fun hu=>k49 hu p12 a2)
   let p14:=fun hu=>k361 a0 hu
   let p15:=fun hu=>k503 hu
   let p16:=nn (fun hu=>k77 p14 hu p15)
   let p17:=fun hu=>k338 hu p16
   let p18:=fun hu=>k508 hu p10 p12 a5
   let p19:=nn (fun hu=>k52 hu p17 p18)
   k327 p13 p19
  have k517:c 56 = 0 → c 34 ≠ 1 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k355 a0 hu
   let p1:=nn (fun hu=>k71 p0 hu a2)
   let p2:=fun hu=>k351 hu p1
   let p3:=fun hu=>k315 hu a0
   let p4:=nn (fun hu=>k42 p3 a1 hu)
   let p5:=fun hu=>k314 p4 hu
   k63 a3 p2 p5
  have k518:c 58 = 2 → c 45 ≠ 0 → c 28 = 0 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 hu a2
   let p1:=fun hu=>k110 hu a0
   let p2:=nn (fun hu=>k507 hu a1 p1)
   let p3:=fun hu=>k99 p2 hu
   let p4:=nn (fun hu=>k514 hu a2 a3)
   let p5:=fun hu=>k130 p4 hu
   let p6:=fun hu=>k517 hu p3 p5 a3
   let p7:=fun hu=>k360 hu a0
   let p8:=nn (fun hu=>k70 p6 hu p7)
   let p9:=fun hu=>k170 hu p8
   let p10:=nn (fun hu=>k8 p0 p9 hu)
   let p11:=fun hu=>k162 p10 hu
   let p12:=fun hu=>k356 p8 hu
   let p13:=nn (fun hu=>k71 hu p12 p5)
   let p14:=fun hu=>k175 hu p13
   let p15:=nn (fun hu=>k9 p14 hu p11)
   let p16:=fun hu=>k173 p15 hu
   let p17:=fun hu=>k127 p4 hu
   let p18:=nn (fun hu=>k49 hu p16 p17)
   let p19:=fun hu=>k327 p18 hu
   let p20:=fun hu=>k116 hu a2
   let p21:=fun hu=>k508 hu p11 p16 p20
   let p22:=nn (fun hu=>k52 p19 hu p21)
   let p23:=fun hu=>k76 hu a0
   let p24:=nn (fun hu=>k511 p11 p22 p6 p14 p16 p23 hu a2)
   let p25:=fun hu=>k338 p22 hu
   let p26:=fun hu=>k363 a0 hu
   let p27:=nn (fun hu=>k77 hu p25 p26)
   k335 p24 p27
  have k519:c 21 = 0 → c 28 = 0 → c 51 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k514 hu a1 a2)
   let p1:=fun hu=>k130 p0 hu
   let p2:=fun hu=>k127 p0 hu
   let p3:=fun hu=>k124 p0 hu
   let p4:=fun hu=>k163 hu a1
   let p5:=fun hu=>k116 hu a1
   let p6:=fun hu=>k516 hu p1 p2 p3 p4 p5
   let p7:=fun hu=>k257 a0 hu
   let p8:=fun hu=>k518 hu p7 a1 a2
   let p9:=nn (fun hu=>k74 p6 hu p8)
   let p10:=fun hu=>k109 hu p9
   let p11:=nn (fun hu=>k507 p10 p7 hu)
   let p12:=fun hu=>k261 a0 hu
   let p13:=nn (fun hu=>k515 p9 hu p12 p1 p2 a1)
   k103 p11 p13
  have k520:c 0 ≠ 1 → c 28 = 0 → c 51 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k519 hu a1 a2
   let p1:=fun hu=>k387 hu
   let p2:=nn (fun hu=>k25 p0 p1 hu)
   let p3:=fun hu=>k282 a1 hu
   let p4:=nn (fun hu=>k512 p2 a0 hu p3)
   let p5:=fun hu=>k314 p4 hu
   let p6:=nn (fun hu=>k63 a2 hu p5)
   let p7:=fun hu=>k351 p6 hu
   let p8:=nn (fun hu=>k514 hu a1 a2)
   let p9:=fun hu=>k130 p8 hu
   let p10:=nn (fun hu=>k71 hu p7 p9)
   let p11:=fun hu=>k175 hu p10
   let p12:=fun hu=>k163 hu a1
   let p13:=fun hu=>k43 hu p4
   let p14:=fun hu=>k517 hu p13 p9 a2
   let p15:=fun hu=>k317 p4 hu
   let p16:=nn (fun hu=>k70 p14 hu p15)
   let p17:=fun hu=>k170 hu p16
   let p18:=nn (fun hu=>k8 p12 p17 hu)
   let p19:=fun hu=>k162 p18 hu
   let p20:=nn (fun hu=>k9 p11 hu p19)
   let p21:=fun hu=>k173 p20 hu
   let p22:=fun hu=>k127 p8 hu
   let p23:=nn (fun hu=>k49 hu p21 p22)
   let p24:=fun hu=>k124 p8 hu
   let p25:=fun hu=>k116 hu a1
   let p26:=fun hu=>k516 hu p9 p22 p24 p12 p25
   let p27:=fun hu=>k258 p2 hu
   let p28:=fun hu=>k460 hu p27
   let p29:=nn (fun hu=>k2 hu a0 p28)
   let p30:=fun hu=>k101 p29 hu
   let p31:=fun hu=>k511 p19 hu p14 p11 p21 p26 p30 a1
   let p32:=fun hu=>k508 hu p19 p21 p25
   let p33:=nn (fun hu=>k52 hu p31 p32)
   k327 p23 p33
  have k521:c 28 = 0 → c 51 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k163 hu a0
   let p1:=nn (fun hu=>k520 hu a0 a1)
   let p2:=fun hu=>k99 p1 hu
   let p3:=nn (fun hu=>k514 hu a0 a1)
   let p4:=fun hu=>k130 p3 hu
   let p5:=fun hu=>k517 hu p2 p4 a1
   let p6:=fun hu=>k127 p3 hu
   let p7:=fun hu=>k124 p3 hu
   let p8:=fun hu=>k116 hu a0
   let p9:=fun hu=>k516 hu p4 p6 p7 p0 p8
   let p10:=fun hu=>k109 p1 hu
   let p11:=nn (fun hu=>k74 p9 p10 hu)
   let p12:=fun hu=>k360 hu p11
   let p13:=nn (fun hu=>k70 p5 hu p12)
   let p14:=fun hu=>k170 hu p13
   let p15:=nn (fun hu=>k8 p0 p14 hu)
   let p16:=fun hu=>k162 p15 hu
   let p17:=fun hu=>k356 p13 hu
   let p18:=nn (fun hu=>k71 hu p17 p4)
   let p19:=fun hu=>k175 hu p18
   let p20:=nn (fun hu=>k9 p19 hu p16)
   let p21:=fun hu=>k173 p20 hu
   let p22:=nn (fun hu=>k49 hu p21 p6)
   let p23:=fun hu=>k327 p22 hu
   let p24:=fun hu=>k508 hu p16 p21 p8
   let p25:=nn (fun hu=>k52 p23 hu p24)
   let p26:=nn (fun hu=>k511 p16 p25 p5 p19 p21 p9 hu a0)
   let p27:=fun hu=>k338 p25 hu
   let p28:=fun hu=>k503 hu
   let p29:=nn (fun hu=>k77 hu p27 p28)
   k335 p26 p29
  have k522:c 51 = 1 → c 7 ≠ 1 → c 32 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k302 hu a0
   let p1:=nn (fun hu=>k40 hu p0 a2)
   let p2:=fun hu=>k166 hu p1
   let p3:=fun hu=>k286 hu a0
   let p4:=nn (fun hu=>k33 a3 p3 hu)
   let p5:=fun hu=>k165 hu p4
   k8 p2 a1 p5
  have k523:c 42 = 1 → c 1 = 2 → c 40 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k241 hu a0
   let p2:=fun hu=>k113 a1 hu
   let p3:=fun hu=>k328 hu a0
   let p4:=fun hu=>k4 hu a1
   let p5:=fun hu=>k509 hu p1 p2 p3 p4
   let p6:=nn (fun hu=>k65 hu p0 p5)
   let p7:=fun hu=>k155 hu p6
   let p8:=fun hu=>k153 hu a0
   let p9:=nn (fun hu=>k7 p7 p8 hu)
   let p10:=fun hu=>k338 a0 hu
   let p11:=fun hu=>k503 hu
   let p12:=nn (fun hu=>k77 hu p10 p11)
   let p13:=fun hu=>k335 hu p12
   let p14:=nn (fun hu=>k50 p13 a2 hu)
   k151 p9 p14
  have k524:c 58 = 2 → c 0 = 1 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k99 a1 hu
   let p1:=fun hu=>k517 hu p0 a2 a3
   let p2:=fun hu=>k360 hu a0
   let p3:=nn (fun hu=>k70 p1 hu p2)
   let p4:=fun hu=>k356 p3 hu
   let p5:=nn (fun hu=>k71 hu p4 a2)
   let p6:=fun hu=>k128 hu p5
   let p7:=fun hu=>k521 hu a3
   let p8:=fun hu=>k170 hu p3
   let p9:=fun hu=>k306 hu a0
   let p10:=fun hu=>k522 hu p8 p9 p7
   let p11:=nn (fun hu=>k63 a3 p10 hu)
   let p12:=fun hu=>k287 hu p11
   let p13:=nn (fun hu=>k33 p7 hu p12)
   let p14:=nn (fun hu=>k490 p11 p7 p0 hu)
   let p15:=fun hu=>k61 hu p14
   let p16:=nn (fun hu=>k495 p13 hu p15)
   let p17:=fun hu=>k102 a1 hu
   let p18:=fun hu=>k523 hu p16 p17
   let p19:=fun hu=>k113 p16 hu
   let p20:=fun hu=>k175 hu p5
   let p21:=nn (fun hu=>k9 p20 hu p19)
   let p22:=fun hu=>k173 p21 hu
   let p23:=fun hu=>k4 hu p16
   let p24:=fun hu=>k508 hu p19 p22 p23
   let p25:=nn (fun hu=>k52 hu p18 p24)
   let p26:=fun hu=>k337 p25 hu
   let p27:=fun hu=>k363 a0 hu
   let p28:=nn (fun hu=>k77 p26 hu p27)
   let p29:=fun hu=>k132 hu p28
   let p30:=fun hu=>k327 hu p25
   let p31:=nn (fun hu=>k49 p30 p22 hu)
   let p32:=fun hu=>k127 hu p31
   k5 p6 p29 p32
  have k525:c 2 ≠ 2 → c 8 ≠ 2 → c 0 = 1 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k109 a2 hu
   let p1:=fun hu=>k524 hu a2 a3 a4
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k361 p2 hu
   let p4:=fun hu=>k503 hu
   let p5:=nn (fun hu=>k77 p3 hu p4)
   let p6:=fun hu=>k132 hu p5
   let p7:=nn (fun hu=>k5 hu p6 a0)
   let p8:=fun hu=>k128 p7 hu
   let p9:=nn (fun hu=>k71 p8 hu a3)
   let p10:=fun hu=>k99 a2 hu
   let p11:=nn (fun hu=>k504 p9 p10 a0 hu a4)
   let p12:=fun hu=>k176 hu p9
   let p13:=nn (fun hu=>k9 hu p12 a1)
   k160 p11 p13
  have k526:c 28 = 1 → c 0 = 1 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k109 a1 hu
   let p1:=fun hu=>k524 hu a1 a2 a3
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k286 a0 hu
   let p4:=nn (fun hu=>k63 a3 p3 hu)
   let p5:=fun hu=>k34 hu a0
   let p6:=fun hu=>k99 a1 hu
   let p7:=nn (fun hu=>k490 p4 p5 p6 hu)
   let p8:=fun hu=>k61 hu p7
   let p9:=nn (fun hu=>k495 a0 hu p8)
   let p10:=fun hu=>k113 p9 hu
   let p11:=nn (fun hu=>k525 hu p10 a1 a2 a3)
   let p12:=fun hu=>k127 p11 hu
   let p13:=fun hu=>k303 hu p4
   let p14:=fun hu=>k4 hu p9
   let p15:=nn (fun hu=>k516 p2 a2 p12 p13 hu p14)
   let p16:=fun hu=>k160 p15 hu
   let p17:=nn (fun hu=>k9 p16 hu p10)
   let p18:=fun hu=>k173 p17 hu
   let p19:=nn (fun hu=>k49 hu p18 p12)
   let p20:=fun hu=>k361 p2 hu
   let p21:=fun hu=>k499 p3 hu
   let p22:=nn (fun hu=>k77 p20 hu p21)
   let p23:=fun hu=>k338 hu p22
   let p24:=fun hu=>k508 hu p10 p18 p14
   let p25:=nn (fun hu=>k52 hu p23 p24)
   k327 p19 p25
  have k527:c 0 = 1 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k521 hu a2
   let p1:=fun hu=>k526 hu a0 a1 a2
   let p2:=nn (fun hu=>k33 p0 p1 hu)
   let p3:=fun hu=>k287 p2 hu
   let p4:=nn (fun hu=>k63 a2 hu p3)
   let p5:=fun hu=>k351 p4 hu
   let p6:=nn (fun hu=>k71 hu p5 a1)
   let p7:=fun hu=>k128 hu p6
   let p8:=fun hu=>k109 a0 hu
   let p9:=fun hu=>k524 hu a0 a1 a2
   let p10:=nn (fun hu=>k74 hu p8 p9)
   let p11:=fun hu=>k361 p10 hu
   let p12:=fun hu=>k503 hu
   let p13:=nn (fun hu=>k77 p11 hu p12)
   let p14:=fun hu=>k132 hu p13
   let p15:=fun hu=>k304 hu p10
   let p16:=fun hu=>k302 hu p4
   let p17:=nn (fun hu=>k40 p15 p16 hu)
   let p18:=fun hu=>k124 hu p17
   k5 p7 p14 p18
  have k528:c 19 = 2 → c 57 = 0 → c 1 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k481 hu a0
   let p1:=nn (fun hu=>k3 p0 hu a2)
   let p2:=nn (fun hu=>k479 a1 hu a0 a3)
   k112 p1 p2
  have k529:c 56 = 1 → c 58 ≠ 0 → c 51 = 1 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k170 hu a0
   let p1:=nn (fun hu=>k522 a2 p0 hu a3)
   let p2:=fun hu=>k359 a0 hu
   let p3:=nn (fun hu=>k74 a1 p2 hu)
   k306 p1 p3
  have k530:c 28 = 2 → c 2 ≠ 2 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k287 a0 hu
   let p1:=nn (fun hu=>k63 a3 hu p0)
   let p2:=fun hu=>k351 p1 hu
   let p3:=nn (fun hu=>k71 hu p2 a2)
   let p4:=fun hu=>k128 hu p3
   let p5:=nn (fun hu=>k5 p4 hu a1)
   let p6:=fun hu=>k132 p5 hu
   let p7:=fun hu=>k502 a0 hu
   let p8:=nn (fun hu=>k77 hu p6 p7)
   let p9:=fun hu=>k335 hu p8
   let p10:=fun hu=>k313 hu p1
   let p11:=fun hu=>k517 hu p10 a2 a3
   let p12:=fun hu=>k361 hu p8
   let p13:=fun hu=>k35 hu a0
   let p14:=fun hu=>k529 hu p12 p1 p13
   let p15:=nn (fun hu=>k70 p11 p14 hu)
   let p16:=fun hu=>k317 hu p15
   let p17:=nn (fun hu=>k42 hu p10 p16)
   let p18:=fun hu=>k98 hu p17
   let p19:=fun hu=>k527 hu a2 a3
   let p20:=nn (fun hu=>k2 p18 p19 hu)
   let p21:=fun hu=>k103 p20 hu
   let p22:=nn (fun hu=>k50 p9 hu p21)
   let p23:=fun hu=>k150 hu p22
   let p24:=fun hu=>k337 hu p8
   let p25:=fun hu=>k387 hu
   let p26:=fun hu=>k309 p17 hu
   let p27:=fun hu=>k512 hu p19 p16 p26
   let p28:=nn (fun hu=>k25 hu p25 p27)
   let p29:=fun hu=>k261 p28 hu
   let p30:=fun hu=>k118 hu a0
   let p31:=fun hu=>k528 hu p3 p30 a1
   let p32:=fun hu=>k476 hu p29 p31 p21
   let p33:=nn (fun hu=>k52 p24 p32 hu)
   let p34:=fun hu=>k154 hu p33
   let p35:=nn (fun hu=>k7 hu p23 p34)
   let p36:=fun hu=>k155 p35 hu
   let p37:=fun hu=>k377 hu
   let p38:=fun hu=>k334 p22 hu
   let p39:=nn (fun hu=>k69 p29 p38 hu)
   let p40:=fun hu=>k354 hu p39
   k65 p36 p37 p40
  have k531:c 56 = 1 → c 58 ≠ 0 → c 34 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k316 hu a0
   let p1:=nn (fun hu=>k42 hu p0 a2)
   let p2:=fun hu=>k98 hu p1
   let p3:=fun hu=>k359 a0 hu
   let p4:=nn (fun hu=>k74 a1 p3 hu)
   let p5:=fun hu=>k110 hu p4
   k2 p2 a3 p5
  have k532:c 56 = 2 → c 58 ≠ 0 → c 32 ≠ 2 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k171 hu a0
   let p1:=nn (fun hu=>k8 hu a3 p0)
   let p2:=fun hu=>k166 p1 hu
   let p3:=fun hu=>k360 a0 hu
   let p4:=nn (fun hu=>k74 a1 hu p3)
   let p5:=fun hu=>k305 hu p4
   k40 p2 p5 a2
  have k533:c 58 ≠ 0 → c 2 ≠ 2 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k527 hu a2 a3
   let p1:=fun hu=>k521 hu a3
   let p2:=fun hu=>k530 hu a1 a2 a3
   let p3:=nn (fun hu=>k33 p1 hu p2)
   let p4:=fun hu=>k286 p3 hu
   let p5:=nn (fun hu=>k63 a3 p4 hu)
   let p6:=fun hu=>k314 hu p5
   let p7:=fun hu=>k531 hu a0 p6 p0
   let p8:=fun hu=>k303 hu p5
   let p9:=fun hu=>k164 hu p3
   let p10:=fun hu=>k532 hu a0 p8 p9
   let p11:=nn (fun hu=>k70 hu p7 p10)
   let p12:=fun hu=>k355 p11 hu
   let p13:=nn (fun hu=>k71 p12 hu a2)
   let p14:=nn (fun hu=>k469 p13 a3 hu a1)
   let p15:=fun hu=>k305 p14 hu
   let p16:=nn (fun hu=>k74 a0 p15 hu)
   let p17:=fun hu=>k110 hu p16
   let p18:=nn (fun hu=>k507 p0 hu p17)
   let p19:=fun hu=>k257 hu p18
   let p20:=fun hu=>k387 hu
   let p21:=fun hu=>k176 hu p13
   let p22:=fun hu=>k169 hu p11
   let p23:=nn (fun hu=>k8 p22 p9 hu)
   let p24:=fun hu=>k162 p23 hu
   let p25:=nn (fun hu=>k9 hu p21 p24)
   let p26:=fun hu=>k111 hu p25
   let p27:=fun hu=>k117 hu p3
   let p28:=nn (fun hu=>k3 p26 p27 hu)
   let p29:=nn (fun hu=>k486 p28 p1 hu)
   let p30:=fun hu=>k260 hu p29
   k25 p19 p20 p30
  have k534:c 2 ≠ 2 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k521 hu a2
   let p1:=fun hu=>k530 hu a0 a1 a2
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k164 hu p2
   let p4:=nn (fun hu=>k533 hu a0 a1 a2)
   let p5:=fun hu=>k358 hu p4
   let p6:=fun hu=>k361 p4 hu
   let p7:=fun hu=>k503 hu
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=fun hu=>k132 hu p8
   let p10:=nn (fun hu=>k5 hu p9 a0)
   let p11:=fun hu=>k128 p10 hu
   let p12:=nn (fun hu=>k71 p11 hu a1)
   let p13:=fun hu=>k356 hu p12
   let p14:=nn (fun hu=>k70 p5 p13 hu)
   let p15:=fun hu=>k171 hu p14
   let p16:=nn (fun hu=>k8 hu p3 p15)
   let p17:=fun hu=>k176 hu p12
   let p18:=fun hu=>k387 hu
   let p19:=fun hu=>k108 hu p4
   let p20:=fun hu=>k527 hu a1 a2
   let p21:=nn (fun hu=>k2 p19 p20 hu)
   let p22:=nn (fun hu=>k460 p21 hu)
   let p23:=fun hu=>k258 hu p22
   let p24:=nn (fun hu=>k25 hu p18 p23)
   let p25:=fun hu=>k259 p24 hu
   let p26:=nn (fun hu=>k495 p2 hu p25)
   let p27:=fun hu=>k113 p26 hu
   let p28:=nn (fun hu=>k9 hu p17 p27)
   k160 p16 p28
  have k535:c 58 = 0 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k534 hu a1 a2)
   let p1:=fun hu=>k127 p0 hu
   let p2:=fun hu=>k124 p0 hu
   let p3:=fun hu=>k521 hu a2
   let p4:=fun hu=>k304 hu a0
   let p5:=nn (fun hu=>k40 p4 hu p2)
   let p6:=fun hu=>k302 p5 hu
   let p7:=nn (fun hu=>k63 a2 p6 hu)
   let p8:=fun hu=>k287 hu p7
   let p9:=nn (fun hu=>k33 p3 hu p8)
   let p10:=fun hu=>k387 hu
   let p11:=fun hu=>k108 hu a0
   let p12:=fun hu=>k527 hu a1 a2
   let p13:=nn (fun hu=>k2 p11 p12 hu)
   let p14:=nn (fun hu=>k460 p13 hu)
   let p15:=fun hu=>k258 hu p14
   let p16:=nn (fun hu=>k25 hu p10 p15)
   let p17:=fun hu=>k259 p16 hu
   let p18:=nn (fun hu=>k495 p9 hu p17)
   let p19:=fun hu=>k4 hu p18
   let p20:=nn (fun hu=>k516 a0 a1 p1 p2 hu p19)
   let p21:=fun hu=>k160 p20 hu
   let p22:=fun hu=>k113 p18 hu
   let p23:=nn (fun hu=>k9 p21 hu p22)
   let p24:=fun hu=>k173 p23 hu
   let p25:=nn (fun hu=>k49 hu p24 p1)
   let p26:=fun hu=>k361 a0 hu
   let p27:=fun hu=>k503 hu
   let p28:=nn (fun hu=>k77 p26 hu p27)
   let p29:=fun hu=>k338 hu p28
   let p30:=fun hu=>k508 hu p22 p24 p19
   let p31:=nn (fun hu=>k52 hu p29 p30)
   k327 p25 p31
  have k536:c 32 = 1 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k521 hu a2
   let p1:=fun hu=>k302 a0 hu
   let p2:=nn (fun hu=>k63 a2 p1 hu)
   let p3:=fun hu=>k287 hu p2
   let p4:=nn (fun hu=>k33 p0 hu p3)
   let p5:=fun hu=>k117 hu p4
   let p6:=fun hu=>k527 hu a1 a2
   let p7:=fun hu=>k535 hu a1 a2
   let p8:=fun hu=>k305 a0 hu
   let p9:=nn (fun hu=>k74 p7 p8 hu)
   let p10:=fun hu=>k110 hu p9
   let p11:=nn (fun hu=>k507 p6 hu p10)
   let p12:=fun hu=>k257 hu p11
   let p13:=fun hu=>k387 hu
   let p14:=nn (fun hu=>k25 p12 p13 hu)
   let p15:=fun hu=>k260 p14 hu
   let p16:=fun hu=>k486 hu p0 p15
   let p17:=nn (fun hu=>k3 hu p5 p16)
   let p18:=fun hu=>k314 hu p2
   let p19:=fun hu=>k531 hu p7 p18 p6
   let p20:=fun hu=>k360 hu p9
   let p21:=nn (fun hu=>k70 hu p19 p20)
   let p22:=fun hu=>k355 p21 hu
   let p23:=nn (fun hu=>k71 p22 hu a1)
   let p24:=fun hu=>k176 hu p23
   let p25:=fun hu=>k169 hu p21
   let p26:=fun hu=>k167 hu a0
   let p27:=nn (fun hu=>k8 p25 p26 hu)
   let p28:=fun hu=>k162 p27 hu
   let p29:=nn (fun hu=>k9 hu p24 p28)
   k111 p17 p29
  have k537:c 8 = 0 → c 1 ≠ 2 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k521 hu a3
   let p1:=fun hu=>k111 hu a0
   let p2:=nn (fun hu=>k3 p1 hu a1)
   let p3:=fun hu=>k117 p2 hu
   let p4:=nn (fun hu=>k33 p0 p3 hu)
   let p5:=fun hu=>k175 a0 hu
   let p6:=nn (fun hu=>k71 p5 hu a2)
   let p7:=fun hu=>k351 hu p6
   let p8:=nn (fun hu=>k63 a3 p7 hu)
   k287 p4 p8
  have k538:c 7 = 1 → c 34 ≠ 0 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k521 hu a3
   let p1:=fun hu=>k164 a0 hu
   let p2:=nn (fun hu=>k33 p0 p1 hu)
   let p3:=fun hu=>k287 p2 hu
   let p4:=nn (fun hu=>k63 a3 hu p3)
   let p5:=fun hu=>k313 hu p4
   let p6:=nn (fun hu=>k42 a1 p5 hu)
   let p7:=fun hu=>k517 hu p5 a2 a3
   let p8:=fun hu=>k170 a0 hu
   let p9:=nn (fun hu=>k70 p7 p8 hu)
   k317 p6 p9
  have k539:c 0 ≠ 2 → c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k521 hu a2
   let p1:=fun hu=>k527 hu a1 a2
   let p2:=nn (fun hu=>k2 hu p1 a0)
   let p3:=nn (fun hu=>k472 hu p2 p1)
   let p4:=fun hu=>k257 hu p3
   let p5:=fun hu=>k387 hu
   let p6:=nn (fun hu=>k25 p4 p5 hu)
   let p7:=fun hu=>k260 p6 hu
   let p8:=fun hu=>k486 hu p0 p7
   let p9:=fun hu=>k537 hu p8 a1 a2
   let p10:=fun hu=>k536 hu a1 a2
   let p11:=nn (fun hu=>k534 hu a1 a2)
   let p12:=fun hu=>k124 p11 hu
   let p13:=nn (fun hu=>k40 hu p10 p12)
   let p14:=fun hu=>k166 hu p13
   let p15:=fun hu=>k98 p2 hu
   let p16:=fun hu=>k538 hu p15 a1 a2
   let p17:=nn (fun hu=>k8 p14 p16 hu)
   let p18:=fun hu=>k162 p17 hu
   let p19:=nn (fun hu=>k9 p9 hu p18)
   let p20:=fun hu=>k535 hu a1 a2
   let p21:=fun hu=>k522 hu p16 p12 p0
   let p22:=nn (fun hu=>k63 a2 p21 hu)
   let p23:=fun hu=>k314 hu p22
   let p24:=fun hu=>k531 hu p20 p23 p1
   k464 p19 p15 a1 p24 p10
  have k540:c 57 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k535 hu a0 a1
   let p1:=nn (fun hu=>k539 hu a0 a1)
   let p2:=fun hu=>k110 p1 hu
   let p3:=nn (fun hu=>k74 p0 hu p2)
   let p4:=fun hu=>k362 p3 hu
   let p5:=fun hu=>k503 hu
   let p6:=nn (fun hu=>k77 hu p4 p5)
   let p7:=fun hu=>k337 hu p6
   let p8:=fun hu=>k377 hu
   let p9:=fun hu=>k387 hu
   let p10:=nn (fun hu=>k460 p1 hu)
   let p11:=fun hu=>k258 hu p10
   let p12:=nn (fun hu=>k25 hu p9 p11)
   let p13:=fun hu=>k261 p12 hu
   let p14:=fun hu=>k335 hu p6
   let p15:=fun hu=>k103 p1 hu
   let p16:=nn (fun hu=>k50 p14 hu p15)
   let p17:=fun hu=>k334 p16 hu
   let p18:=nn (fun hu=>k69 p13 p17 hu)
   let p19:=fun hu=>k354 hu p18
   let p20:=nn (fun hu=>k65 hu p8 p19)
   let p21:=fun hu=>k155 hu p20
   let p22:=fun hu=>k150 hu p16
   let p23:=nn (fun hu=>k7 p21 p22 hu)
   let p24:=fun hu=>k154 p23 hu
   let p25:=nn (fun hu=>k52 p7 hu p24)
   let p26:=fun hu=>k328 hu p25
   let p27:=nn (fun hu=>k534 hu a0 a1)
   let p28:=fun hu=>k127 p27 hu
   let p29:=nn (fun hu=>k49 hu p26 p28)
   let p30:=fun hu=>k172 hu p29
   let p31:=nn (fun hu=>k476 p25 p13 hu p15)
   let p32:=fun hu=>k481 hu p31
   let p33:=fun hu=>k330 p29 hu
   let p34:=fun hu=>k247 p31 hu
   let p35:=nn (fun hu=>k67 p33 hu p34)
   let p36:=fun hu=>k120 hu p35
   let p37:=nn (fun hu=>k3 p32 p36 hu)
   let p38:=fun hu=>k113 p37 hu
   let p39:=nn (fun hu=>k9 p30 hu p38)
   let p40:=fun hu=>k100 p1 hu
   let p41:=fun hu=>k527 hu a0 a1
   let p42:=fun hu=>k531 hu p0 p40 p41
   let p43:=fun hu=>k536 hu a0 a1
   let p44:=nn (fun hu=>k464 p39 hu a0 p42 p43)
   let p45:=fun hu=>k124 p27 hu
   let p46:=fun hu=>k161 hu p39
   let p47:=fun hu=>k532 hu p0 p45 p46
   let p48:=nn (fun hu=>k70 hu p42 p47)
   k315 p44 p48
  have k541:c 2 = 1 → c 1 ≠ 0 → c 58 ≠ 0 → c 57 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 a0 hu
   let p1:=fun hu=>k132 a0 hu
   let p2:=fun hu=>k501 a3 hu
   let p3:=nn (fun hu=>k77 hu p1 p2)
   let p4:=fun hu=>k337 hu p3
   let p5:=fun hu=>k335 hu p3
   k510 a3 p0 a2 p4 p5 a1
  have k542:c 56 = 0 → c 51 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k540 hu a1)
   let p1:=fun hu=>k169 hu a0
   let p2:=fun hu=>k521 hu a1
   let p3:=fun hu=>k352 hu p0
   let p4:=nn (fun hu=>k63 a1 hu p3)
   let p5:=fun hu=>k286 hu p4
   let p6:=nn (fun hu=>k33 p2 p5 hu)
   let p7:=fun hu=>k165 hu p6
   let p8:=nn (fun hu=>k8 p1 hu p7)
   let p9:=fun hu=>k161 p8 hu
   let p10:=fun hu=>k177 hu p0
   let p11:=nn (fun hu=>k9 hu p9 p10)
   let p12:=fun hu=>k111 hu p11
   let p13:=fun hu=>k358 a0 hu
   let p14:=fun hu=>k541 hu p12 p13 p0
   let p15:=fun hu=>k130 hu p0
   let p16:=nn (fun hu=>k5 hu p14 p15)
   let p17:=fun hu=>k122 p16 hu
   let p18:=nn (fun hu=>k505 p0 p17 hu p1 a1)
   let p19:=fun hu=>k131 p16 hu
   let p20:=fun hu=>k503 hu
   let p21:=nn (fun hu=>k77 p19 hu p20)
   k362 p18 p21
  have k543:c 51 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k542 hu a0
   let p1:=nn (fun hu=>k540 hu a0)
   let p2:=fun hu=>k357 hu p1
   let p3:=nn (fun hu=>k70 p0 hu p2)
   let p4:=fun hu=>k352 hu p1
   let p5:=nn (fun hu=>k63 a0 hu p4)
   let p6:=fun hu=>k521 hu a0
   let p7:=nn (fun hu=>k529 p3 hu p5 p6)
   let p8:=fun hu=>k361 p7 hu
   let p9:=fun hu=>k503 hu
   let p10:=nn (fun hu=>k77 p8 hu p9)
   let p11:=fun hu=>k132 hu p10
   let p12:=fun hu=>k130 hu p1
   let p13:=nn (fun hu=>k5 hu p11 p12)
   let p14:=fun hu=>k125 p13 hu
   let p15:=fun hu=>k177 hu p1
   let p16:=fun hu=>k170 hu p3
   let p17:=fun hu=>k488 hu p15 p16 p6
   let p18:=fun hu=>k286 hu p5
   let p19:=nn (fun hu=>k33 p6 p18 hu)
   let p20:=fun hu=>k118 hu p19
   let p21:=nn (fun hu=>k3 hu p17 p20)
   let p22:=fun hu=>k111 p21 hu
   let p23:=nn (fun hu=>k9 p22 hu p15)
   let p24:=fun hu=>k173 p23 hu
   let p25:=fun hu=>k73 hu p1
   let p26:=fun hu=>k491 p21 p25 hu p12
   let p27:=fun hu=>k338 hu p10
   let p28:=nn (fun hu=>k52 p26 p27 hu)
   let p29:=fun hu=>k329 hu p28
   k49 p14 p24 p29
  have k544:c 28 = 0 → False :=fun a0=>
   let p0:=fun hu=>k285 a0 hu
   k521 a0 p0
  have k545:c 32 = 0 → False :=fun a0=>
   let p0:=fun hu=>k301 a0 hu
   k543 p0
  have k546:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k312 a0 hu
   k543 p0
  have k547:c 57 = 0 → False :=fun a0=>
   let p0:=fun hu=>k72 a0 hu
   let p1:=fun hu=>k350 hu a0
   k540 p0 p1
  have k548:c 58 = 0 → c 39 ≠ 1 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k543 hu)
   let p1:=fun hu=>k361 a0 hu
   let p2:=fun hu=>k501 a2 hu
   let p3:=nn (fun hu=>k77 p1 hu p2)
   let p4:=fun hu=>k132 hu p3
   let p5:=fun hu=>k130 hu a2
   let p6:=nn (fun hu=>k5 hu p4 p5)
   let p7:=fun hu=>k125 p6 hu
   let p8:=fun hu=>k358 hu a0
   let p9:=fun hu=>k357 hu a2
   let p10:=nn (fun hu=>k70 p8 hu p9)
   let p11:=fun hu=>k316 hu p10
   let p12:=fun hu=>k546 hu
   let p13:=nn (fun hu=>k42 p12 p11 hu)
   let p14:=fun hu=>k311 p13 hu
   let p15:=nn (fun hu=>k489 p0 p7 hu p11 p14 p8)
   let p16:=fun hu=>k240 p15 hu
   let p17:=fun hu=>k338 hu p3
   let p18:=nn (fun hu=>k49 p7 a1 hu)
   let p19:=fun hu=>k329 p18 hu
   k52 p16 p17 p19
  have k549:c 56 = 1 → c 8 = 1 → c 57 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k112 hu a1
   let p1:=fun hu=>k544 hu
   let p2:=fun hu=>k546 hu
   let p3:=fun hu=>k316 hu a0
   let p4:=nn (fun hu=>k42 p2 p3 hu)
   let p5:=fun hu=>k311 p4 hu
   let p6:=fun hu=>k486 hu p1 p5
   let p7:=nn (fun hu=>k3 hu p0 p6)
   let p8:=fun hu=>k73 hu a2
   let p9:=fun hu=>k130 hu a2
   let p10:=fun hu=>k491 p7 p8 hu p9
   let p11:=fun hu=>k545 hu
   let p12:=fun hu=>k173 a1 hu
   let p13:=fun hu=>k548 hu p12 a2
   let p14:=fun hu=>k359 a0 hu
   let p15:=nn (fun hu=>k74 p13 p14 hu)
   let p16:=fun hu=>k306 hu p15
   let p17:=nn (fun hu=>k40 p11 hu p16)
   let p18:=fun hu=>k123 hu p17
   let p19:=nn (fun hu=>k5 hu p18 p9)
   let p20:=fun hu=>k131 p19 hu
   let p21:=fun hu=>k501 a2 hu
   let p22:=nn (fun hu=>k77 p20 hu p21)
   let p23:=fun hu=>k338 hu p22
   let p24:=fun hu=>k125 p19 hu
   let p25:=nn (fun hu=>k49 p24 p12 hu)
   let p26:=fun hu=>k329 p25 hu
   k52 p10 p23 p26
  have k550:c 8 = 1 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k546 hu
   let p1:=fun hu=>k73 hu a1
   let p2:=fun hu=>k545 hu
   let p3:=fun hu=>k549 hu a0 a1
   let p4:=fun hu=>k357 hu a1
   let p5:=nn (fun hu=>k70 hu p3 p4)
   let p6:=fun hu=>k169 hu p5
   let p7:=fun hu=>k161 hu a0
   let p8:=nn (fun hu=>k8 p6 p7 hu)
   let p9:=fun hu=>k168 p8 hu
   let p10:=nn (fun hu=>k40 p2 hu p9)
   let p11:=fun hu=>k123 hu p10
   let p12:=fun hu=>k130 hu a1
   let p13:=nn (fun hu=>k5 hu p11 p12)
   let p14:=fun hu=>k131 p13 hu
   let p15:=fun hu=>k501 a1 hu
   let p16:=nn (fun hu=>k77 p14 hu p15)
   let p17:=fun hu=>k338 hu p16
   let p18:=fun hu=>k125 p13 hu
   let p19:=fun hu=>k173 a0 hu
   let p20:=nn (fun hu=>k49 p18 p19 hu)
   let p21:=fun hu=>k329 p20 hu
   let p22:=nn (fun hu=>k52 hu p17 p21)
   let p23:=fun hu=>k491 hu p1 p22 p12
   let p24:=fun hu=>k112 hu a0
   let p25:=nn (fun hu=>k3 p23 p24 hu)
   let p26:=fun hu=>k544 hu
   let p27:=nn (fun hu=>k486 p25 p26 hu)
   let p28:=fun hu=>k311 hu p27
   let p29:=nn (fun hu=>k42 p0 hu p28)
   let p30:=fun hu=>k99 hu p29
   let p31:=fun hu=>k387 hu
   let p32:=fun hu=>k260 hu p27
   let p33:=nn (fun hu=>k25 hu p31 p32)
   let p34:=fun hu=>k257 p33 hu
   let p35:=fun hu=>k548 hu p19 a1
   let p36:=fun hu=>k305 p10 hu
   let p37:=nn (fun hu=>k74 p35 p36 hu)
   let p38:=fun hu=>k110 hu p37
   k507 p30 p34 p38
  have k551:c 58 = 2 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k546 hu
   let p1:=fun hu=>k550 hu a1
   let p2:=fun hu=>k177 hu a1
   let p3:=nn (fun hu=>k9 hu p1 p2)
   let p4:=fun hu=>k111 hu p3
   let p5:=fun hu=>k545 hu
   let p6:=fun hu=>k306 hu a0
   let p7:=nn (fun hu=>k40 p5 hu p6)
   let p8:=fun hu=>k167 hu p7
   let p9:=fun hu=>k544 hu
   let p10:=fun hu=>k488 hu p2 p8 p9
   let p11:=nn (fun hu=>k3 p4 p10 hu)
   let p12:=nn (fun hu=>k486 p11 p9 hu)
   let p13:=fun hu=>k311 hu p12
   let p14:=nn (fun hu=>k42 p0 hu p13)
   let p15:=fun hu=>k99 hu p14
   let p16:=fun hu=>k387 hu
   let p17:=fun hu=>k260 hu p12
   let p18:=nn (fun hu=>k25 hu p16 p17)
   let p19:=fun hu=>k257 p18 hu
   let p20:=fun hu=>k110 hu a0
   k507 p15 p19 p20
  have k552:c 58 ≠ 0 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k550 hu a1
   let p1:=fun hu=>k177 hu a1
   let p2:=nn (fun hu=>k9 hu p0 p1)
   let p3:=fun hu=>k111 hu p2
   let p4:=fun hu=>k541 hu p3 a0 a1
   let p5:=fun hu=>k130 hu a1
   let p6:=nn (fun hu=>k5 hu p4 p5)
   let p7:=fun hu=>k551 hu a1
   let p8:=nn (fun hu=>k74 a0 hu p7)
   let p9:=fun hu=>k362 p8 hu
   let p10:=fun hu=>k501 a1 hu
   let p11:=nn (fun hu=>k77 hu p9 p10)
   k131 p6 p11
  have k553:c 57 = 2 → False :=fun a0=>
   let p0:=fun hu=>k550 hu a0
   let p1:=fun hu=>k177 hu a0
   let p2:=nn (fun hu=>k9 hu p0 p1)
   let p3:=fun hu=>k111 hu p2
   let p4:=nn (fun hu=>k552 hu a0)
   let p5:=fun hu=>k358 hu p4
   let p6:=fun hu=>k357 hu a0
   let p7:=nn (fun hu=>k70 p5 hu p6)
   let p8:=fun hu=>k170 hu p7
   let p9:=fun hu=>k544 hu
   let p10:=fun hu=>k488 hu p1 p8 p9
   let p11:=nn (fun hu=>k3 p3 p10 hu)
   let p12:=fun hu=>k546 hu
   let p13:=fun hu=>k316 hu p7
   let p14:=nn (fun hu=>k42 p12 p13 hu)
   let p15:=fun hu=>k311 p14 hu
   k486 p11 p9 p15
  have k554:c 57 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k547 hu
   let p1:=fun hu=>k553 hu
   k71 p0 a0 p1
  have k555:c 2 = 1 → False :=fun a0=>
   let p0:=fun hu=>k129 a0 hu
   k554 p0
  have k556:c 8 = 1 → False :=fun a0=>
   let p0:=fun hu=>k176 a0 hu
   k554 p0
  have k557:c 56 = 1 → False :=fun a0=>
   let p0:=fun hu=>k356 a0 hu
   k554 p0
  have k558:c 58 = 0 → False :=fun a0=>
   let p0:=fun hu=>k544 hu
   let p1:=fun hu=>k108 hu a0
   let p2:=fun hu=>k546 hu
   let p3:=fun hu=>k358 hu a0
   let p4:=fun hu=>k557 hu
   let p5:=nn (fun hu=>k70 p3 p4 hu)
   let p6:=fun hu=>k317 hu p5
   let p7:=nn (fun hu=>k42 p2 hu p6)
   let p8:=fun hu=>k99 hu p7
   let p9:=nn (fun hu=>k2 p1 p8 hu)
   let p10:=nn (fun hu=>k471 p9 hu p2)
   let p11:=fun hu=>k284 hu p10
   let p12:=nn (fun hu=>k33 p0 hu p11)
   let p13:=fun hu=>k164 hu p12
   let p14:=fun hu=>k171 hu p5
   let p15:=nn (fun hu=>k8 hu p13 p14)
   let p16:=fun hu=>k160 p15 hu
   let p17:=fun hu=>k556 hu
   let p18:=fun hu=>k61 hu p10
   let p19:=nn (fun hu=>k495 p12 hu p18)
   let p20:=fun hu=>k113 p19 hu
   k9 p16 p17 p20
  have k559:c 58 = 2 → c 1 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k546 hu
   let p1:=fun hu=>k557 hu
   let p2:=fun hu=>k360 hu a0
   let p3:=nn (fun hu=>k70 hu p1 p2)
   let p4:=fun hu=>k169 hu p3
   let p5:=fun hu=>k545 hu
   let p6:=fun hu=>k306 hu a0
   let p7:=nn (fun hu=>k40 p5 hu p6)
   let p8:=fun hu=>k167 hu p7
   let p9:=nn (fun hu=>k8 p4 p8 hu)
   let p10:=fun hu=>k162 p9 hu
   let p11:=fun hu=>k544 hu
   let p12:=fun hu=>k488 hu p10 p8 p11
   let p13:=nn (fun hu=>k3 a1 p12 hu)
   let p14:=nn (fun hu=>k486 p13 p11 hu)
   let p15:=fun hu=>k311 hu p14
   let p16:=nn (fun hu=>k42 p0 hu p15)
   let p17:=fun hu=>k99 hu p16
   let p18:=fun hu=>k387 hu
   let p19:=fun hu=>k260 hu p14
   let p20:=nn (fun hu=>k25 hu p18 p19)
   let p21:=fun hu=>k257 p20 hu
   let p22:=fun hu=>k110 hu a0
   k507 p17 p21 p22
  have k560:c 58 = 1 → False :=fun a0=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=fun hu=>k478 a0 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k131 hu p2
   let p4:=fun hu=>k555 hu
   let p5:=fun hu=>k545 hu
   let p6:=fun hu=>k305 hu a0
   let p7:=nn (fun hu=>k40 p5 p6 hu)
   let p8:=fun hu=>k124 hu p7
   k5 p3 p4 p8
  have k561:c 58 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k558 hu
   let p1:=fun hu=>k560 hu
   k74 p0 p1 a0
  have k562:c 32 = 2 → False :=fun a0=>
   let p0:=fun hu=>k306 a0 hu
   k561 p0
  have k563:c 56 = 2 → False :=fun a0=>
   let p0:=fun hu=>k360 a0 hu
   k561 p0
  have k564:c 32 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k545 hu
   let p1:=fun hu=>k562 hu
   k40 p0 a0 p1
  have k565:c 56 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k557 hu
   let p1:=fun hu=>k563 hu
   k70 a0 p0 p1
  have k566:c 8 = 0 → False :=fun a0=>
   let p0:=fun hu=>k111 hu a0
   let p1:=fun hu=>k559 hu p0
   k561 p1
  have k567:c 7 = 1 → False :=fun a0=>
   let p0:=fun hu=>k167 a0 hu
   k564 p0
  have k568:c 7 = 0 → False :=fun a0=>
   let p0:=fun hu=>k169 a0 hu
   k565 p0
  have k569:c 8 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k566 hu
   let p1:=fun hu=>k556 hu
   k9 p0 p1 a0
  have k570:c 7 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k568 hu
   let p1:=fun hu=>k567 hu
   k8 p0 p1 a0
  have k571:False :=
   let p0:=nn (fun hu=>k570 hu)
   let p1:=nn (fun hu=>k569 hu)
   k162 p0 p1
  exact k571
