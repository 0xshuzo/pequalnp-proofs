import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27696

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

end PEqualNP.Outside.L_lib_27696

open PEqualNP.Outside.L_lib_27696 in
theorem PEqualNP.Outside.L_lib_27696 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 21), (0, 51), (0, 54), (0, 58), (1, 7), (1, 36), (1, 47), (2, 3), (2, 16), (2, 20), (2, 41), (3, 33), (3, 47), (4, 26), (4, 27), (4, 32), (4, 48), (5, 7), (5, 24), (5, 47), (6, 14), (6, 21), (6, 25), (6, 58), (7, 17), (7, 37), (8, 33), (8, 45), (8, 47), (9, 18), (9, 38), (9, 50), (10, 20), (10, 41), (10, 43), (10, 53), (11, 16), (11, 20), (11, 47), (12, 13), (12, 47), (12, 57), (13, 33), (13, 40), (13, 45), (14, 29), (14, 39), (14, 49), (15, 18), (15, 30), (15, 46), (16, 33), (16, 40), (17, 34), (17, 36), (17, 55), (18, 26), (18, 32), (18, 35), (18, 37), (18, 44), (19, 22), (19, 42), (19, 47), (20, 52), (21, 27), (21, 29), (22, 24), (22, 31), (22, 57), (23, 24), (23, 47), (23, 57), (24, 42), (25, 38), (25, 39), (25, 50), (26, 50), (27, 54), (27, 56), (28, 39), (28, 49), (28, 51), (28, 54), (29, 42), (29, 56), (30, 44), (30, 51), (30, 58), (31, 45), (31, 47), (32, 56), (34, 42), (34, 47), (35, 42), (35, 56), (36, 43), (36, 53), (37, 46), (38, 44), (38, 58), (39, 48), (40, 47), (41, 47), (42, 49), (43, 52), (43, 55), (45, 57), (46, 49), (46, 51), (47, 52), (47, 53), (47, 55), (48, 50), (48, 54)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 1) (col0 47) (col0 n)
  have h : ∀ e ∈ [(0, 21), (0, 51), (0, 54), (0, 58), (1, 7), (1, 36), (1, 47), (2, 3), (2, 16), (2, 20), (2, 41), (3, 33), (3, 47), (4, 26), (4, 27), (4, 32), (4, 48), (5, 7), (5, 24), (5, 47), (6, 14), (6, 21), (6, 25), (6, 58), (7, 17), (7, 37), (8, 33), (8, 45), (8, 47), (9, 18), (9, 38), (9, 50), (10, 20), (10, 41), (10, 43), (10, 53), (11, 16), (11, 20), (11, 47), (12, 13), (12, 47), (12, 57), (13, 33), (13, 40), (13, 45), (14, 29), (14, 39), (14, 49), (15, 18), (15, 30), (15, 46), (16, 33), (16, 40), (17, 34), (17, 36), (17, 55), (18, 26), (18, 32), (18, 35), (18, 37), (18, 44), (19, 22), (19, 42), (19, 47), (20, 52), (21, 27), (21, 29), (22, 24), (22, 31), (22, 57), (23, 24), (23, 47), (23, 57), (24, 42), (25, 38), (25, 39), (25, 50), (26, 50), (27, 54), (27, 56), (28, 39), (28, 49), (28, 51), (28, 54), (29, 42), (29, 56), (30, 44), (30, 51), (30, 58), (31, 45), (31, 47), (32, 56), (34, 42), (34, 47), (35, 42), (35, 56), (36, 43), (36, 53), (37, 46), (38, 44), (38, 58), (39, 48), (40, 47), (41, 47), (42, 49), (43, 52), (43, 55), (45, 57), (46, 49), (46, 51), (47, 52), (47, 53), (47, 55), (48, 50), (48, 54)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 1) (col0 47) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 1 = 0 := perm_left (col0 1) (col0 47)
  have cv0 : c 47 = 1 := perm_right (col0 1) (col0 47) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have k1 : c 47 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 4 = 0 → c 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k8 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 6 = 0 → c 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k12 : c 6 = 0 → c 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k13 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k14 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k15 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k16 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k17 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k18 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k19 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k20 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k21 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k22 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k23 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k24 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k26 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k27 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k28 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k29 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k30 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k31 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k32 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k33 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k34 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k35 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k36 : c 21 = 0 → c 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k37 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k38 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k39 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k40 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k41 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k42 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k43 : c 25 = 0 → c 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k44 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k45 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k46 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k47 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k48 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k49 : c 27 = 1 → c 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k51 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k52 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k54 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k55 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k56 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k57 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k59 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k60 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k61 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k62 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k63 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k64 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k65 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k66 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k67 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k68 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k69 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k70 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k71 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k73 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k74 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k75 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k76 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k77 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k78 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k79 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k80 : c 44 = 1 → c 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k81 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k82 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k83 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k84 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k85 : c 48 = 0 → c 48 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k86 : c 48 = 1 → c 48 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k87 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k88 : c 49 = 0 → c 49 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k89 : c 49 = 1 → c 49 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k90 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k91 : c 50 = 0 → c 50 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k92 : c 50 = 0 → c 50 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k93 : c 50 = 1 → c 50 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k94 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k95 : c 51 = 0 → c 51 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k96 : c 51 = 0 → c 51 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k97 : c 51 = 1 → c 51 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k98 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k99 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k100 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k101 : c 54 = 0 → c 54 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k102 : c 54 = 0 → c 54 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k103 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k104 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k105 : c 56 = 0 → c 56 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k106 : c 56 = 1 → c 56 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k107 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k108 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k109 : c 0 = 0 → c 21 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k110 : c 0 = 1 → c 21 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k111 : c 0 = 2 → c 21 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k112 : c 0 = 0 → c 51 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k113 : c 0 = 1 → c 51 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k114 : c 0 = 2 → c 51 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k115 : c 0 = 0 → c 54 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k116 : c 0 = 1 → c 54 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k117 : c 0 = 2 → c 54 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k118 : c 0 = 0 → c 58 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k119 : c 0 = 1 → c 58 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k120 : c 0 = 2 → c 58 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k121 : c 1 = 0 → c 7 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k122 : c 1 = 0 → c 36 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k123 : c 2 = 0 → c 3 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k124 : c 2 = 2 → c 3 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k125 : c 2 = 0 → c 16 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k126 : c 2 = 1 → c 16 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k127 : c 2 = 2 → c 16 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k128 : c 2 = 0 → c 20 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k129 : c 2 = 1 → c 20 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k130 : c 2 = 2 → c 20 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k131 : c 2 = 0 → c 41 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k132 : c 2 = 2 → c 41 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k133 : c 3 = 0 → c 33 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k134 : c 3 = 2 → c 33 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k135 : c 3 = 1 → c 47 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k136 : c 4 = 0 → c 26 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k137 : c 4 = 1 → c 26 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k138 : c 4 = 2 → c 26 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k139 : c 4 = 0 → c 27 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k140 : c 4 = 1 → c 27 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k141 : c 4 = 2 → c 27 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k142 : c 4 = 0 → c 32 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k143 : c 4 = 1 → c 32 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k144 : c 4 = 2 → c 32 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k145 : c 4 = 0 → c 48 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k146 : c 4 = 1 → c 48 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k147 : c 4 = 2 → c 48 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k148 : c 5 = 2 → c 7 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k149 : c 5 = 0 → c 24 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k150 : c 5 = 1 → c 47 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k151 : c 6 = 0 → c 14 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k152 : c 6 = 1 → c 14 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k153 : c 6 = 2 → c 14 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k154 : c 6 = 0 → c 21 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k155 : c 6 = 1 → c 21 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k156 : c 6 = 2 → c 21 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k157 : c 6 = 0 → c 25 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k158 : c 6 = 1 → c 25 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k159 : c 6 = 2 → c 25 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k160 : c 6 = 0 → c 58 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k161 : c 6 = 1 → c 58 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k162 : c 6 = 2 → c 58 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k163 : c 7 = 1 → c 17 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k164 : c 7 = 2 → c 17 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k165 : c 7 = 1 → c 37 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k166 : c 7 = 2 → c 37 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k167 : c 8 = 0 → c 33 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k168 : c 8 = 2 → c 33 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k169 : c 8 = 0 → c 45 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k170 : c 8 = 2 → c 45 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k171 : c 8 = 1 → c 47 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k172 : c 9 = 0 → c 18 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k173 : c 9 = 1 → c 18 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k174 : c 9 = 2 → c 18 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k175 : c 9 = 0 → c 38 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k176 : c 9 = 1 → c 38 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k177 : c 9 = 2 → c 38 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k178 : c 9 = 0 → c 50 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k179 : c 9 = 1 → c 50 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k180 : c 9 = 2 → c 50 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k181 : c 10 = 1 → c 20 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k182 : c 10 = 2 → c 20 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k183 : c 10 = 0 → c 41 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k184 : c 10 = 2 → c 41 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k185 : c 10 = 0 → c 43 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k186 : c 10 = 1 → c 43 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k187 : c 10 = 2 → c 43 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k188 : c 10 = 0 → c 53 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k189 : c 11 = 0 → c 16 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k190 : c 11 = 2 → c 16 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k191 : c 11 = 0 → c 20 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k192 : c 11 = 2 → c 20 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k193 : c 11 = 1 → c 47 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k194 : c 12 = 0 → c 13 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k195 : c 12 = 2 → c 13 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k196 : c 12 = 1 → c 47 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k197 : c 12 = 0 → c 57 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k198 : c 12 = 2 → c 57 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k199 : c 13 = 0 → c 33 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k200 : c 13 = 1 → c 33 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k201 : c 13 = 2 → c 33 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k202 : c 13 = 0 → c 40 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k203 : c 13 = 2 → c 40 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k204 : c 13 = 0 → c 45 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k205 : c 13 = 1 → c 45 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k206 : c 13 = 2 → c 45 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k207 : c 14 = 0 → c 29 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k208 : c 14 = 1 → c 29 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k209 : c 14 = 2 → c 29 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k210 : c 14 = 0 → c 39 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k211 : c 14 = 1 → c 39 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k212 : c 14 = 2 → c 39 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k213 : c 14 = 0 → c 49 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k214 : c 14 = 1 → c 49 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k215 : c 14 = 2 → c 49 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k216 : c 15 = 0 → c 18 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k217 : c 15 = 1 → c 18 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k218 : c 15 = 2 → c 18 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k219 : c 15 = 0 → c 30 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k220 : c 15 = 1 → c 30 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k221 : c 15 = 2 → c 30 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k222 : c 15 = 0 → c 46 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k223 : c 15 = 1 → c 46 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k224 : c 15 = 2 → c 46 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k225 : c 16 = 0 → c 33 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k226 : c 16 = 1 → c 33 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k227 : c 16 = 2 → c 33 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k228 : c 16 = 0 → c 40 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k229 : c 16 = 2 → c 40 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k230 : c 17 = 0 → c 34 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k231 : c 17 = 2 → c 34 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k232 : c 17 = 1 → c 36 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k233 : c 17 = 2 → c 36 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k234 : c 17 = 0 → c 55 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k235 : c 17 = 2 → c 55 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k236 : c 18 = 0 → c 26 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k237 : c 18 = 1 → c 26 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k238 : c 18 = 2 → c 26 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k239 : c 18 = 0 → c 32 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k240 : c 18 = 1 → c 32 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k241 : c 18 = 2 → c 32 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k242 : c 18 = 0 → c 35 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k243 : c 18 = 1 → c 35 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k244 : c 18 = 2 → c 35 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k245 : c 18 = 0 → c 37 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k246 : c 18 = 1 → c 37 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k247 : c 18 = 2 → c 37 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k248 : c 18 = 0 → c 44 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k249 : c 18 = 1 → c 44 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k250 : c 18 = 2 → c 44 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k251 : c 19 = 0 → c 22 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k252 : c 19 = 2 → c 22 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k253 : c 19 = 0 → c 42 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k254 : c 19 = 2 → c 42 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k255 : c 19 = 1 → c 47 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k256 : c 20 = 0 → c 52 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k257 : c 20 = 2 → c 52 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k258 : c 21 = 0 → c 27 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k259 : c 21 = 1 → c 27 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k260 : c 21 = 2 → c 27 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k261 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k262 : c 21 = 1 → c 29 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k263 : c 21 = 2 → c 29 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k264 : c 22 = 1 → c 24 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k265 : c 22 = 2 → c 24 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k266 : c 22 = 0 → c 31 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k267 : c 22 = 2 → c 31 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k268 : c 22 = 0 → c 57 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k269 : c 22 = 1 → c 57 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k270 : c 22 = 2 → c 57 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k271 : c 23 = 0 → c 24 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k272 : c 23 = 2 → c 24 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k273 : c 23 = 1 → c 47 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k274 : c 23 = 0 → c 57 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k275 : c 23 = 2 → c 57 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k276 : c 24 = 0 → c 42 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k277 : c 24 = 1 → c 42 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k278 : c 24 = 2 → c 42 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k279 : c 25 = 0 → c 38 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k280 : c 25 = 1 → c 38 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k281 : c 25 = 2 → c 38 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k282 : c 25 = 0 → c 39 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k283 : c 25 = 1 → c 39 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k284 : c 25 = 2 → c 39 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k285 : c 25 = 0 → c 50 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k286 : c 25 = 1 → c 50 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k287 : c 25 = 2 → c 50 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k288 : c 26 = 0 → c 50 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k289 : c 26 = 1 → c 50 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k290 : c 26 = 2 → c 50 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k291 : c 27 = 0 → c 54 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k292 : c 27 = 1 → c 54 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k293 : c 27 = 2 → c 54 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k294 : c 27 = 0 → c 56 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k295 : c 27 = 1 → c 56 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k296 : c 27 = 2 → c 56 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k297 : c 28 = 0 → c 39 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k298 : c 28 = 1 → c 39 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k299 : c 28 = 2 → c 39 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k300 : c 28 = 0 → c 49 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k301 : c 28 = 1 → c 49 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k302 : c 28 = 2 → c 49 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k303 : c 28 = 0 → c 51 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k304 : c 28 = 1 → c 51 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k305 : c 28 = 2 → c 51 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k306 : c 28 = 0 → c 54 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k307 : c 28 = 1 → c 54 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k308 : c 28 = 2 → c 54 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k309 : c 29 = 0 → c 42 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k310 : c 29 = 1 → c 42 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k311 : c 29 = 2 → c 42 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k312 : c 29 = 0 → c 56 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k313 : c 29 = 1 → c 56 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k314 : c 29 = 2 → c 56 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k315 : c 30 = 0 → c 44 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k316 : c 30 = 1 → c 44 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k317 : c 30 = 2 → c 44 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k318 : c 30 = 0 → c 51 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k319 : c 30 = 1 → c 51 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k320 : c 30 = 2 → c 51 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k321 : c 30 = 0 → c 58 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k322 : c 30 = 1 → c 58 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k323 : c 30 = 2 → c 58 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k324 : c 31 = 0 → c 45 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k325 : c 31 = 2 → c 45 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k326 : c 31 = 1 → c 47 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k327 : c 32 = 0 → c 56 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k328 : c 32 = 1 → c 56 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k329 : c 32 = 2 → c 56 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k330 : c 34 = 0 → c 42 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k331 : c 34 = 2 → c 42 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k332 : c 34 = 1 → c 47 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k333 : c 35 = 0 → c 42 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k334 : c 35 = 1 → c 42 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k335 : c 35 = 2 → c 42 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k336 : c 35 = 0 → c 56 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k337 : c 35 = 1 → c 56 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k338 : c 35 = 2 → c 56 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k339 : c 36 = 1 → c 43 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k340 : c 36 = 2 → c 43 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k341 : c 36 = 2 → c 53 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k342 : c 37 = 0 → c 46 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k343 : c 37 = 1 → c 46 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k344 : c 37 = 2 → c 46 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k345 : c 38 = 0 → c 44 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k346 : c 38 = 1 → c 44 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k347 : c 38 = 2 → c 44 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k348 : c 38 = 0 → c 58 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k349 : c 38 = 1 → c 58 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k350 : c 38 = 2 → c 58 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k351 : c 39 = 0 → c 48 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k352 : c 39 = 1 → c 48 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k353 : c 39 = 2 → c 48 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k354 : c 40 = 1 → c 47 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k355 : c 41 = 1 → c 47 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k356 : c 42 = 0 → c 49 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k357 : c 42 = 1 → c 49 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k358 : c 42 = 2 → c 49 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k359 : c 43 = 0 → c 52 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k360 : c 43 = 2 → c 52 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k361 : c 43 = 0 → c 55 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k362 : c 43 = 2 → c 55 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k363 : c 45 = 0 → c 57 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k364 : c 45 = 1 → c 57 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k365 : c 45 = 2 → c 57 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k366 : c 46 = 0 → c 49 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k367 : c 46 = 1 → c 49 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k368 : c 46 = 2 → c 49 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k369 : c 46 = 0 → c 51 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k370 : c 46 = 1 → c 51 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k371 : c 46 = 2 → c 51 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k372 : c 47 = 1 → c 52 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k373 : c 47 = 1 → c 53 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k374 : c 47 = 1 → c 55 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k375 : c 48 = 0 → c 50 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k376 : c 48 = 1 → c 50 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k377 : c 48 = 2 → c 50 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k378 : c 48 = 0 → c 54 = 0 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k379 : c 48 = 1 → c 54 = 1 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k380 : c 48 = 2 → c 54 = 2 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k381:c 7 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k121 p0 a0
  have k382:c 36 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k122 p0 a0
  have k383:c 3 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k135 a0 p0
  have k384:c 5 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k150 a0 p0
  have k385:c 8 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k171 a0 p0
  have k386:c 11 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k193 a0 p0
  have k387:c 12 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k196 a0 p0
  have k388:c 19 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k255 a0 p0
  have k389:c 23 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k273 a0 p0
  have k390:c 31 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k326 a0 p0
  have k391:c 34 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k332 a0 p0
  have k392:c 40 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k354 a0 p0
  have k393:c 41 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k355 a0 p0
  have k394:c 52 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k372 p0 a0
  have k395:c 53 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k373 p0 a0
  have k396:c 55 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k374 p0 a0
  have k397:c 13 = 2 → c 20 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k392 hu
   let p1:=fun hu=>k203 a0 hu
   let p2:=nn (fun hu=>k75 hu p0 p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k191 hu a1
   let p5:=fun hu=>k386 hu
   let p6:=nn (fun hu=>k19 p4 p5 hu)
   let p7:=fun hu=>k190 p6 hu
   let p8:=nn (fun hu=>k28 p3 hu p7)
   let p9:=fun hu=>k226 p8 hu
   let p10:=fun hu=>k201 a0 hu
   let p11:=nn (fun hu=>k61 hu p9 p10)
   let p12:=fun hu=>k133 hu p11
   let p13:=fun hu=>k383 hu
   let p14:=fun hu=>k128 hu a1
   let p15:=fun hu=>k126 hu p8
   let p16:=nn (fun hu=>k4 p14 p15 hu)
   let p17:=fun hu=>k124 p16 hu
   k5 p12 p13 p17
  have k398:c 20 = 0 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k128 hu a0
   let p1:=fun hu=>k387 hu
   let p2:=fun hu=>k198 hu a1
   let p3:=nn (fun hu=>k20 hu p1 p2)
   let p4:=fun hu=>k194 p3 hu
   let p5:=fun hu=>k397 hu a0
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k200 p6 hu
   let p8:=fun hu=>k205 p6 hu
   let p9:=fun hu=>k365 hu a1
   let p10:=nn (fun hu=>k81 hu p8 p9)
   let p11:=fun hu=>k169 hu p10
   let p12:=fun hu=>k385 hu
   let p13:=nn (fun hu=>k15 p11 p12 hu)
   let p14:=fun hu=>k168 p13 hu
   let p15:=nn (fun hu=>k61 hu p7 p14)
   let p16:=fun hu=>k225 hu p15
   let p17:=fun hu=>k191 hu a0
   let p18:=fun hu=>k386 hu
   let p19:=nn (fun hu=>k19 p17 p18 hu)
   let p20:=fun hu=>k190 p19 hu
   let p21:=nn (fun hu=>k28 p16 hu p20)
   let p22:=fun hu=>k126 hu p21
   let p23:=fun hu=>k133 hu p15
   let p24:=fun hu=>k383 hu
   let p25:=nn (fun hu=>k5 p23 p24 hu)
   let p26:=fun hu=>k124 hu p25
   k4 p0 p22 p26
  have k399:c 10 = 0 → c 43 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k185 a0 hu
   let p2:=nn (fun hu=>k78 p1 hu a1)
   let p3:=fun hu=>k339 hu p2
   let p4:=fun hu=>k188 a0 hu
   let p5:=fun hu=>k395 hu
   let p6:=nn (fun hu=>k99 p4 p5 hu)
   let p7:=fun hu=>k341 hu p6
   k64 p0 p3 p7
  have k400:c 10 = 1 → c 43 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=nn (fun hu=>k78 hu p0 a1)
   let p2:=fun hu=>k359 p1 hu
   let p3:=fun hu=>k394 hu
   let p4:=fun hu=>k181 a0 hu
   let p5:=nn (fun hu=>k34 a2 p4 hu)
   let p6:=fun hu=>k257 p5 hu
   k98 p2 p3 p6
  have k401:c 33 = 1 → c 16 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k226 hu a0
   let p1:=nn (fun hu=>k28 hu p0 a1)
   let p2:=fun hu=>k228 p1 hu
   let p3:=fun hu=>k392 hu
   let p4:=fun hu=>k200 hu a0
   let p5:=nn (fun hu=>k21 a2 p4 hu)
   let p6:=fun hu=>k203 p5 hu
   k75 p2 p3 p6
  have k402:c 33 = 2 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k198 hu a1
   let p2:=nn (fun hu=>k20 hu p0 p1)
   let p3:=fun hu=>k194 p2 hu
   let p4:=fun hu=>k201 hu a0
   let p5:=nn (fun hu=>k21 p3 hu p4)
   let p6:=fun hu=>k385 hu
   let p7:=fun hu=>k168 hu a0
   let p8:=nn (fun hu=>k15 hu p6 p7)
   let p9:=fun hu=>k169 p8 hu
   let p10:=fun hu=>k365 hu a1
   let p11:=nn (fun hu=>k81 p9 hu p10)
   k205 p5 p11
  have k403:c 43 ≠ 2 → c 10 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k399 hu a0
   let p1:=fun hu=>k400 hu a0 a2
   k18 p0 p1 a1
  have k404:c 49 = 2 → c 50 = 2 → c 46 ≠ 2 → c 17 = 2 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k231 a3 hu
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k330 p2 hu
   let p4:=fun hu=>k358 hu a0
   let p5:=nn (fun hu=>k77 p3 hu p4)
   let p6:=fun hu=>k310 hu p5
   let p7:=fun hu=>k314 hu a4
   let p8:=nn (fun hu=>k53 hu p6 p7)
   let p9:=fun hu=>k207 hu p8
   let p10:=fun hu=>k215 hu a0
   let p11:=nn (fun hu=>k22 p9 hu p10)
   let p12:=fun hu=>k152 hu p11
   let p13:=fun hu=>k162 hu a5
   let p14:=nn (fun hu=>k10 hu p12 p13)
   let p15:=fun hu=>k157 p14 hu
   let p16:=fun hu=>k287 hu a1
   let p17:=nn (fun hu=>k42 p15 hu p16)
   let p18:=fun hu=>k280 p17 hu
   let p19:=fun hu=>k350 hu a5
   let p20:=nn (fun hu=>k68 hu p18 p19)
   let p21:=fun hu=>k345 p20 hu
   let p22:=fun hu=>k334 hu p5
   let p23:=fun hu=>k338 hu a4
   let p24:=nn (fun hu=>k63 hu p22 p23)
   let p25:=fun hu=>k242 hu p24
   let p26:=fun hu=>k175 hu p20
   let p27:=fun hu=>k180 hu a1
   let p28:=nn (fun hu=>k16 p26 hu p27)
   let p29:=fun hu=>k173 p28 hu
   let p30:=nn (fun hu=>k30 p25 p29 hu)
   let p31:=fun hu=>k250 p30 hu
   let p32:=nn (fun hu=>k79 p21 hu p31)
   let p33:=fun hu=>k316 hu p32
   let p34:=fun hu=>k323 hu a5
   let p35:=nn (fun hu=>k55 hu p33 p34)
   let p36:=fun hu=>k219 hu p35
   let p37:=fun hu=>k381 hu
   let p38:=fun hu=>k164 hu a3
   let p39:=nn (fun hu=>k14 p37 hu p38)
   let p40:=fun hu=>k165 p39 hu
   let p41:=fun hu=>k247 p30 hu
   let p42:=nn (fun hu=>k65 hu p40 p41)
   let p43:=fun hu=>k342 p42 hu
   let p44:=nn (fun hu=>k82 p43 hu a2)
   let p45:=fun hu=>k223 hu p44
   let p46:=fun hu=>k218 hu p30
   k25 p36 p45 p46
  have k405:c 42 = 2 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k254 hu a0
   let p2:=nn (fun hu=>k33 hu p0 p1)
   let p3:=fun hu=>k251 p2 hu
   let p4:=fun hu=>k270 hu a1
   let p5:=nn (fun hu=>k39 p3 hu p4)
   let p6:=fun hu=>k389 hu
   let p7:=fun hu=>k275 hu a1
   let p8:=nn (fun hu=>k40 hu p6 p7)
   let p9:=fun hu=>k271 p8 hu
   let p10:=fun hu=>k278 hu a0
   let p11:=nn (fun hu=>k41 p9 hu p10)
   k264 p5 p11
  have k406:c 44 = 1 → c 15 ≠ 1 → c 18 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k316 hu a0
   let p1:=nn (fun hu=>k55 hu p0 a3)
   let p2:=fun hu=>k219 hu p1
   let p3:=fun hu=>k249 hu a0
   let p4:=nn (fun hu=>k30 a2 p3 hu)
   let p5:=fun hu=>k218 hu p4
   k25 p2 a1 p5
  have k407:c 25 = 0 → c 39 ≠ 1 → c 14 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a3)
   let p2:=fun hu=>k152 p1 hu
   let p3:=fun hu=>k282 a0 hu
   let p4:=nn (fun hu=>k72 p3 a1 hu)
   let p5:=fun hu=>k212 hu p4
   k22 a2 p2 p5
  have k408:c 46 = 1 → c 49 ≠ 2 → c 25 ≠ 2 → c 9 ≠ 2 → c 28 ≠ 2 → c 18 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k367 a0 hu
   let p1:=nn (fun hu=>k87 hu p0 a1)
   let p2:=fun hu=>k300 hu p1
   let p3:=nn (fun hu=>k50 p2 hu a4)
   let p4:=fun hu=>k298 p3 hu
   let p5:=fun hu=>k213 hu p1
   let p6:=fun hu=>k162 hu a6
   let p7:=fun hu=>k407 hu p4 p5 p6
   let p8:=nn (fun hu=>k42 p7 hu a2)
   let p9:=fun hu=>k280 p8 hu
   let p10:=fun hu=>k350 hu a6
   let p11:=nn (fun hu=>k68 hu p9 p10)
   let p12:=fun hu=>k175 hu p11
   let p13:=nn (fun hu=>k16 p12 hu a3)
   let p14:=fun hu=>k173 p13 hu
   let p15:=fun hu=>k345 p11 hu
   let p16:=fun hu=>k223 hu a0
   let p17:=fun hu=>k323 hu a6
   let p18:=fun hu=>k406 hu p16 a5 p17
   let p19:=nn (fun hu=>k79 p15 p18 hu)
   let p20:=fun hu=>k250 hu p19
   k30 a5 p14 p20
  have k409:c 50 = 2 → c 46 ≠ 2 → c 28 ≠ 2 → c 49 ≠ 1 → c 18 ≠ 0 → c 17 = 2 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k404 hu a0 a1 a5 a6 a7
   let p1:=fun hu=>k287 hu a0
   let p2:=fun hu=>k180 hu a0
   let p3:=fun hu=>k408 hu p0 p1 p2 a2 a4 a7
   let p4:=nn (fun hu=>k82 hu p3 a1)
   let p5:=nn (fun hu=>k87 hu a3 p0)
   k366 p4 p5
  have k410:c 18 = 1 → c 4 ≠ 1 → c 26 ≠ 0 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a3)
   let p2:=fun hu=>k142 hu p1
   let p3:=fun hu=>k237 a0 hu
   let p4:=nn (fun hu=>k44 a2 p3 hu)
   let p5:=fun hu=>k138 hu p4
   k6 p2 a1 p5
  have k411:c 25 = 1 → c 50 ≠ 2 → c 46 ≠ 2 → c 48 ≠ 2 → c 18 ≠ 0 → c 37 ≠ 1 → c 32 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k280 a0 hu
   let p1:=fun hu=>k350 hu a7
   let p2:=nn (fun hu=>k68 hu p0 p1)
   let p3:=fun hu=>k345 p2 hu
   let p4:=fun hu=>k286 a0 hu
   let p5:=nn (fun hu=>k90 hu p4 a1)
   let p6:=fun hu=>k375 hu p5
   let p7:=nn (fun hu=>k84 p6 hu a3)
   let p8:=fun hu=>k146 hu p7
   let p9:=fun hu=>k288 hu p5
   let p10:=fun hu=>k410 hu p8 p9 a6
   let p11:=nn (fun hu=>k30 a4 p10 hu)
   let p12:=fun hu=>k250 p11 hu
   let p13:=nn (fun hu=>k79 p3 hu p12)
   let p14:=fun hu=>k323 hu a7
   let p15:=nn (fun hu=>k406 p13 hu a4 p14)
   let p16:=fun hu=>k247 p11 hu
   let p17:=nn (fun hu=>k65 hu a5 p16)
   let p18:=fun hu=>k342 p17 hu
   let p19:=nn (fun hu=>k82 p18 hu a2)
   k223 p15 p19
  have k412:c 39 = 1 → c 28 ≠ 2 → c 14 ≠ 0 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k298 hu a0
   let p1:=nn (fun hu=>k50 hu p0 a1)
   let p2:=fun hu=>k300 p1 hu
   let p3:=fun hu=>k211 hu a0
   let p4:=nn (fun hu=>k22 a2 p3 hu)
   let p5:=fun hu=>k215 p4 hu
   k87 p2 a3 p5
  have k413:c 46 ≠ 2 → c 25 ≠ 0 → c 39 ≠ 1 → c 48 ≠ 2 → c 28 ≠ 2 → c 49 ≠ 1 → c 18 ≠ 0 → c 17 = 2 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k409 hu a0 a4 a5 a6 a7 a8 a9
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k164 hu a7
   let p3:=nn (fun hu=>k14 p1 hu p2)
   let p4:=fun hu=>k165 p3 hu
   let p5:=fun hu=>k329 hu a8
   let p6:=fun hu=>k411 hu p0 a0 a3 a6 p4 p5 a9
   let p7:=nn (fun hu=>k42 a1 p6 hu)
   let p8:=fun hu=>k284 p7 hu
   let p9:=nn (fun hu=>k72 hu a2 p8)
   let p10:=fun hu=>k351 p9 hu
   let p11:=nn (fun hu=>k84 p10 hu a3)
   let p12:=fun hu=>k376 p11 hu
   let p13:=nn (fun hu=>k90 hu p12 p0)
   let p14:=fun hu=>k178 hu p13
   let p15:=fun hu=>k146 hu p11
   let p16:=fun hu=>k288 hu p13
   let p17:=fun hu=>k410 hu p15 p16 p5
   let p18:=nn (fun hu=>k30 a6 p17 hu)
   let p19:=fun hu=>k174 hu p18
   let p20:=nn (fun hu=>k16 p14 hu p19)
   let p21:=fun hu=>k176 p20 hu
   let p22:=fun hu=>k350 hu a9
   let p23:=nn (fun hu=>k68 hu p21 p22)
   let p24:=fun hu=>k345 p23 hu
   let p25:=fun hu=>k247 p18 hu
   let p26:=nn (fun hu=>k65 hu p4 p25)
   let p27:=fun hu=>k342 p26 hu
   let p28:=nn (fun hu=>k82 p27 hu a0)
   let p29:=fun hu=>k223 hu p28
   let p30:=fun hu=>k323 hu a9
   let p31:=fun hu=>k406 hu p29 a6 p30
   let p32:=fun hu=>k250 p18 hu
   k79 p24 p31 p32
  have k414:c 18 = 2 → c 50 ≠ 1 → c 44 ≠ 1 → c 25 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k250 a0 hu
   let p1:=nn (fun hu=>k79 hu a2 p0)
   let p2:=fun hu=>k345 hu p1
   let p3:=nn (fun hu=>k68 p2 hu a4)
   let p4:=fun hu=>k176 hu p3
   let p5:=fun hu=>k174 hu a0
   let p6:=nn (fun hu=>k16 hu p4 p5)
   let p7:=fun hu=>k178 p6 hu
   let p8:=fun hu=>k280 hu p3
   let p9:=nn (fun hu=>k42 a3 p8 hu)
   let p10:=fun hu=>k287 p9 hu
   k90 p7 a1 p10
  have k415:c 48 = 1 → c 44 ≠ 1 → c 25 ≠ 0 → c 18 ≠ 0 → c 32 ≠ 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k376 a0 hu
   let p1:=fun hu=>k414 hu p0 a1 a2 a5
   let p2:=nn (fun hu=>k30 a3 hu p1)
   let p3:=fun hu=>k173 hu p2
   let p4:=fun hu=>k146 hu a0
   let p5:=nn (fun hu=>k410 p2 p4 hu a4)
   let p6:=fun hu=>k288 p5 hu
   let p7:=nn (fun hu=>k90 p6 p0 hu)
   let p8:=fun hu=>k180 hu p7
   let p9:=nn (fun hu=>k16 hu p3 p8)
   let p10:=fun hu=>k175 p9 hu
   let p11:=fun hu=>k287 hu p7
   let p12:=nn (fun hu=>k42 a2 hu p11)
   let p13:=fun hu=>k280 p12 hu
   k68 p10 p13 a5
  have k416:c 54 = 2 → c 14 ≠ 0 → c 49 ≠ 1 → c 18 ≠ 0 → c 17 = 2 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k308 hu a0
   let p1:=fun hu=>k412 hu p0 a1 a2
   let p2:=fun hu=>k162 hu a6
   let p3:=fun hu=>k407 hu p1 a1 p2
   let p4:=fun hu=>k380 hu a0
   let p5:=nn (fun hu=>k413 hu p3 p1 p4 p0 a2 a3 a4 a5 a6)
   let p6:=fun hu=>k368 p5 hu
   let p7:=nn (fun hu=>k87 hu a2 p6)
   let p8:=fun hu=>k300 hu p7
   let p9:=nn (fun hu=>k50 p8 hu p0)
   let p10:=fun hu=>k304 p9 hu
   let p11:=fun hu=>k371 p5 hu
   let p12:=nn (fun hu=>k94 hu p10 p11)
   let p13:=fun hu=>k318 hu p12
   let p14:=fun hu=>k323 hu a6
   let p15:=nn (fun hu=>k55 p13 hu p14)
   let p16:=fun hu=>k316 p15 hu
   let p17:=fun hu=>k329 hu a5
   let p18:=fun hu=>k350 hu a6
   let p19:=fun hu=>k415 hu p16 p3 a3 p17 p18
   let p20:=nn (fun hu=>k84 hu p19 p4)
   let p21:=fun hu=>k351 hu p20
   let p22:=nn (fun hu=>k72 p21 p1 hu)
   let p23:=fun hu=>k284 hu p22
   let p24:=nn (fun hu=>k42 p3 hu p23)
   let p25:=fun hu=>k280 p24 hu
   let p26:=nn (fun hu=>k68 hu p25 p18)
   let p27:=fun hu=>k175 hu p26
   let p28:=fun hu=>k286 p24 hu
   let p29:=fun hu=>k414 hu p28 p16 p3 p18
   let p30:=nn (fun hu=>k30 a3 hu p29)
   let p31:=fun hu=>k173 hu p30
   let p32:=fun hu=>k375 p20 hu
   let p33:=nn (fun hu=>k90 p32 p28 hu)
   let p34:=fun hu=>k180 hu p33
   k16 p27 p31 p34
  have k417:c 50 = 0 → c 48 ≠ 1 → c 18 = 1 → c 39 ≠ 1 → c 54 ≠ 2 → c 49 ≠ 1 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k288 hu a0
   let p1:=fun hu=>k329 hu a6
   let p2:=nn (fun hu=>k410 a2 hu p0 p1)
   let p3:=fun hu=>k140 p2 hu
   let p4:=fun hu=>k296 hu a6
   let p5:=nn (fun hu=>k46 hu p3 p4)
   let p6:=fun hu=>k291 p5 hu
   let p7:=nn (fun hu=>k100 p6 hu a4)
   let p8:=fun hu=>k116 hu p7
   let p9:=fun hu=>k120 hu a7
   let p10:=nn (fun hu=>k2 hu p8 p9)
   let p11:=fun hu=>k112 p10 hu
   let p12:=fun hu=>k375 hu a0
   let p13:=nn (fun hu=>k84 p12 a1 hu)
   let p14:=fun hu=>k353 hu p13
   let p15:=nn (fun hu=>k72 hu a3 p14)
   let p16:=fun hu=>k297 hu p15
   let p17:=fun hu=>k307 hu p7
   let p18:=nn (fun hu=>k50 p16 p17 hu)
   let p19:=fun hu=>k305 p18 hu
   let p20:=nn (fun hu=>k94 p11 hu p19)
   let p21:=fun hu=>k319 hu p20
   let p22:=fun hu=>k323 hu a7
   let p23:=nn (fun hu=>k55 hu p21 p22)
   let p24:=fun hu=>k219 hu p23
   let p25:=fun hu=>k217 hu a2
   let p26:=fun hu=>k302 p18 hu
   let p27:=nn (fun hu=>k87 hu a5 p26)
   let p28:=fun hu=>k366 hu p27
   let p29:=fun hu=>k370 hu p20
   let p30:=nn (fun hu=>k82 p28 p29 hu)
   let p31:=fun hu=>k224 hu p30
   k25 p24 p25 p31
  have k418:c 39 = 0 → c 4 ≠ 0 → c 48 ≠ 1 → c 15 ≠ 1 → c 54 ≠ 2 → c 49 ≠ 1 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k351 a0 hu
   let p1:=nn (fun hu=>k84 p0 a2 hu)
   let p2:=fun hu=>k147 hu p1
   let p3:=nn (fun hu=>k6 a1 hu p2)
   let p4:=fun hu=>k140 p3 hu
   let p5:=nn (fun hu=>k46 hu p4 a6)
   let p6:=fun hu=>k291 p5 hu
   let p7:=nn (fun hu=>k100 p6 hu a4)
   let p8:=fun hu=>k116 hu p7
   let p9:=fun hu=>k120 hu a7
   let p10:=nn (fun hu=>k2 hu p8 p9)
   let p11:=fun hu=>k112 p10 hu
   let p12:=fun hu=>k297 hu a0
   let p13:=fun hu=>k307 hu p7
   let p14:=nn (fun hu=>k50 p12 p13 hu)
   let p15:=fun hu=>k305 p14 hu
   let p16:=nn (fun hu=>k94 p11 hu p15)
   let p17:=fun hu=>k319 hu p16
   let p18:=fun hu=>k323 hu a7
   let p19:=nn (fun hu=>k55 hu p17 p18)
   let p20:=fun hu=>k219 hu p19
   let p21:=fun hu=>k302 p14 hu
   let p22:=nn (fun hu=>k87 hu a5 p21)
   let p23:=fun hu=>k366 hu p22
   let p24:=fun hu=>k370 hu p16
   let p25:=nn (fun hu=>k82 p23 p24 hu)
   let p26:=fun hu=>k224 hu p25
   k25 p20 a3 p26
  have k419:c 18 = 1 → c 25 ≠ 0 → c 39 ≠ 1 → c 54 ≠ 2 → c 49 ≠ 1 → c 18 ≠ 0 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=fun hu=>k329 hu a6
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k142 hu p2
   let p4:=fun hu=>k249 a0 hu
   let p5:=fun hu=>k350 hu a7
   let p6:=fun hu=>k415 hu p4 a1 a5 p1 p5
   let p7:=fun hu=>k217 hu a0
   let p8:=fun hu=>k296 hu a6
   let p9:=fun hu=>k418 hu p3 p6 p7 a3 a4 p8 a7
   let p10:=nn (fun hu=>k72 p9 a2 hu)
   let p11:=fun hu=>k284 hu p10
   let p12:=nn (fun hu=>k42 a1 hu p11)
   let p13:=fun hu=>k280 p12 hu
   let p14:=nn (fun hu=>k68 hu p13 p5)
   let p15:=fun hu=>k175 hu p14
   let p16:=fun hu=>k173 hu a0
   let p17:=fun hu=>k417 hu p6 a0 a2 a3 a4 a6 a7
   let p18:=fun hu=>k286 p12 hu
   let p19:=nn (fun hu=>k90 p17 p18 hu)
   let p20:=fun hu=>k180 hu p19
   k16 p15 p16 p20
  have k420:c 44 ≠ 1 → c 48 ≠ 1 → c 18 = 2 → c 25 ≠ 0 → c 39 ≠ 1 → c 54 ≠ 2 → c 49 ≠ 1 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k350 hu a8
   let p1:=nn (fun hu=>k414 a2 hu a0 a3 p0)
   let p2:=fun hu=>k289 hu p1
   let p3:=fun hu=>k238 a2 hu
   let p4:=nn (fun hu=>k44 hu p2 p3)
   let p5:=fun hu=>k136 hu p4
   let p6:=fun hu=>k250 a2 hu
   let p7:=nn (fun hu=>k79 hu a0 p6)
   let p8:=fun hu=>k315 hu p7
   let p9:=fun hu=>k323 hu a8
   let p10:=nn (fun hu=>k55 p8 hu p9)
   let p11:=fun hu=>k220 hu p10
   let p12:=fun hu=>k418 hu p5 a1 p11 a5 a6 a7 a8
   let p13:=fun hu=>k286 hu p1
   let p14:=nn (fun hu=>k42 a3 p13 hu)
   let p15:=fun hu=>k284 p14 hu
   k72 p12 a4 p15
  have k421:c 48 ≠ 1 → c 46 ≠ 0 → c 18 = 2 → c 25 ≠ 0 → c 39 ≠ 1 → c 54 ≠ 2 → c 49 ≠ 1 → c 18 ≠ 0 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k420 hu a0 a2 a3 a4 a5 a6 a8 a9)
   let p1:=fun hu=>k346 hu p0
   let p2:=fun hu=>k350 hu a9
   let p3:=nn (fun hu=>k68 hu p1 p2)
   let p4:=fun hu=>k175 hu p3
   let p5:=fun hu=>k174 hu a2
   let p6:=nn (fun hu=>k16 p4 hu p5)
   let p7:=fun hu=>k179 p6 hu
   let p8:=fun hu=>k323 hu a9
   let p9:=nn (fun hu=>k406 p0 hu a7 p8)
   let p10:=fun hu=>k223 p9 hu
   let p11:=nn (fun hu=>k82 a1 p10 hu)
   let p12:=fun hu=>k368 p11 hu
   let p13:=nn (fun hu=>k87 hu a6 p12)
   let p14:=fun hu=>k300 hu p13
   let p15:=fun hu=>k316 hu p0
   let p16:=nn (fun hu=>k55 hu p15 p8)
   let p17:=fun hu=>k318 p16 hu
   let p18:=fun hu=>k371 p11 hu
   let p19:=nn (fun hu=>k94 p17 hu p18)
   let p20:=fun hu=>k304 hu p19
   let p21:=nn (fun hu=>k50 p14 p20 hu)
   let p22:=fun hu=>k299 p21 hu
   let p23:=nn (fun hu=>k72 hu a4 p22)
   let p24:=fun hu=>k351 p23 hu
   let p25:=nn (fun hu=>k84 p24 a0 hu)
   let p26:=fun hu=>k377 p25 hu
   let p27:=nn (fun hu=>k90 hu p7 p26)
   let p28:=fun hu=>k288 hu p27
   let p29:=fun hu=>k113 hu p19
   let p30:=fun hu=>k120 hu a9
   let p31:=nn (fun hu=>k2 hu p29 p30)
   let p32:=fun hu=>k115 p31 hu
   let p33:=nn (fun hu=>k100 p32 hu a5)
   let p34:=fun hu=>k292 hu p33
   let p35:=nn (fun hu=>k46 hu p34 a8)
   let p36:=fun hu=>k139 hu p35
   let p37:=fun hu=>k147 hu p25
   let p38:=nn (fun hu=>k6 p36 hu p37)
   let p39:=fun hu=>k137 p38 hu
   let p40:=fun hu=>k238 a2 hu
   k44 p28 p39 p40
  have k422:c 39 ≠ 1 → c 54 ≠ 2 → c 14 ≠ 0 → c 49 ≠ 1 → c 18 ≠ 0 → c 37 ≠ 1 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k162 hu a7
   let p1:=fun hu=>k407 hu a0 a2 p0
   let p2:=fun hu=>k419 hu p1 a0 a1 a3 a4 a6 a7
   let p3:=nn (fun hu=>k30 a4 p2 hu)
   let p4:=fun hu=>k247 p3 hu
   let p5:=nn (fun hu=>k65 hu a5 p4)
   let p6:=fun hu=>k342 p5 hu
   let p7:=fun hu=>k296 hu a6
   let p8:=nn (fun hu=>k421 hu p6 p3 p1 a0 a1 a3 a4 p7 a7)
   let p9:=fun hu=>k376 p8 hu
   let p10:=fun hu=>k350 hu a7
   let p11:=nn (fun hu=>k414 p3 p9 hu p1 p10)
   let p12:=fun hu=>k323 hu a7
   let p13:=nn (fun hu=>k406 p11 hu a4 p12)
   let p14:=fun hu=>k223 p13 hu
   let p15:=nn (fun hu=>k82 p6 p14 hu)
   let p16:=fun hu=>k316 hu p11
   let p17:=nn (fun hu=>k55 hu p16 p12)
   let p18:=fun hu=>k318 p17 hu
   let p19:=fun hu=>k379 p8 hu
   let p20:=nn (fun hu=>k100 hu p19 a1)
   let p21:=fun hu=>k115 hu p20
   let p22:=fun hu=>k120 hu a7
   let p23:=nn (fun hu=>k2 p21 hu p22)
   let p24:=fun hu=>k113 p23 hu
   let p25:=nn (fun hu=>k94 p18 p24 hu)
   k371 p15 p25
  have k423:c 44 = 1 → c 50 ≠ 2 → c 51 ≠ 2 → c 48 ≠ 1 → c 54 ≠ 2 → c 18 ≠ 0 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k346 hu a0
   let p1:=fun hu=>k350 hu a7
   let p2:=nn (fun hu=>k68 hu p0 p1)
   let p3:=fun hu=>k175 hu p2
   let p4:=fun hu=>k249 hu a0
   let p5:=nn (fun hu=>k30 a5 p4 hu)
   let p6:=fun hu=>k174 hu p5
   let p7:=nn (fun hu=>k16 p3 hu p6)
   let p8:=fun hu=>k179 p7 hu
   let p9:=nn (fun hu=>k90 hu p8 a1)
   let p10:=fun hu=>k288 hu p9
   let p11:=fun hu=>k238 p5 hu
   let p12:=nn (fun hu=>k44 p10 hu p11)
   let p13:=fun hu=>k137 hu p12
   let p14:=fun hu=>k375 hu p9
   let p15:=nn (fun hu=>k84 p14 a3 hu)
   let p16:=fun hu=>k147 hu p15
   let p17:=nn (fun hu=>k6 hu p13 p16)
   let p18:=fun hu=>k316 hu a0
   let p19:=fun hu=>k323 hu a7
   let p20:=nn (fun hu=>k55 hu p18 p19)
   let p21:=fun hu=>k318 p20 hu
   let p22:=nn (fun hu=>k94 p21 hu a2)
   let p23:=fun hu=>k113 hu p22
   let p24:=fun hu=>k120 hu a7
   let p25:=nn (fun hu=>k2 hu p23 p24)
   let p26:=fun hu=>k115 p25 hu
   let p27:=nn (fun hu=>k100 p26 hu a4)
   let p28:=fun hu=>k292 hu p27
   let p29:=nn (fun hu=>k46 hu p28 a6)
   k139 p17 p29
  have k424:c 18 = 2 → c 44 ≠ 1 → c 25 ≠ 0 → c 51 ≠ 2 → c 48 ≠ 1 → c 54 ≠ 2 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k350 hu a7
   let p1:=nn (fun hu=>k414 a0 hu a1 a2 p0)
   let p2:=fun hu=>k289 hu p1
   let p3:=fun hu=>k238 a0 hu
   let p4:=nn (fun hu=>k44 hu p2 p3)
   let p5:=fun hu=>k136 hu p4
   let p6:=fun hu=>k250 a0 hu
   let p7:=nn (fun hu=>k79 hu a1 p6)
   let p8:=fun hu=>k315 hu p7
   let p9:=fun hu=>k323 hu a7
   let p10:=nn (fun hu=>k55 p8 hu p9)
   let p11:=fun hu=>k319 p10 hu
   let p12:=nn (fun hu=>k94 hu p11 a3)
   let p13:=fun hu=>k112 hu p12
   let p14:=fun hu=>k120 hu a7
   let p15:=nn (fun hu=>k2 p13 hu p14)
   let p16:=fun hu=>k116 p15 hu
   let p17:=nn (fun hu=>k100 hu p16 a5)
   let p18:=fun hu=>k291 hu p17
   let p19:=nn (fun hu=>k46 p18 hu a6)
   let p20:=fun hu=>k140 hu p19
   let p21:=fun hu=>k378 hu p17
   let p22:=nn (fun hu=>k84 p21 a4 hu)
   let p23:=fun hu=>k147 hu p22
   k6 p5 p20 p23
  have k425:c 54 = 0 → c 4 ≠ 0 → c 48 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu a0
   let p1:=nn (fun hu=>k46 p0 hu a3)
   let p2:=fun hu=>k140 hu p1
   let p3:=fun hu=>k378 hu a0
   let p4:=nn (fun hu=>k84 p3 a2 hu)
   let p5:=fun hu=>k147 hu p4
   k6 a1 p2 p5
  have k426:c 18 = 1 → c 46 ≠ 0 → c 51 ≠ 2 → c 48 ≠ 1 → c 54 ≠ 2 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=fun hu=>k329 hu a5
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k142 hu p2
   let p4:=fun hu=>k296 hu a5
   let p5:=fun hu=>k425 hu p3 a3 p4
   let p6:=nn (fun hu=>k100 p5 hu a4)
   let p7:=fun hu=>k116 hu p6
   let p8:=fun hu=>k120 hu a6
   let p9:=nn (fun hu=>k2 hu p7 p8)
   let p10:=fun hu=>k112 p9 hu
   let p11:=nn (fun hu=>k94 p10 hu a2)
   let p12:=fun hu=>k319 hu p11
   let p13:=fun hu=>k323 hu a6
   let p14:=nn (fun hu=>k55 hu p12 p13)
   let p15:=fun hu=>k219 hu p14
   let p16:=fun hu=>k217 hu a0
   let p17:=fun hu=>k370 hu p11
   let p18:=nn (fun hu=>k82 a1 p17 hu)
   let p19:=fun hu=>k224 hu p18
   k25 p15 p16 p19
  have k427:c 44 = 1 → c 51 ≠ 2 → c 48 ≠ 1 → c 25 ≠ 1 → c 54 ≠ 2 → c 18 ≠ 0 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k346 hu a0
   let p1:=fun hu=>k350 hu a7
   let p2:=nn (fun hu=>k68 hu p0 p1)
   let p3:=fun hu=>k279 hu p2
   let p4:=nn (fun hu=>k423 a0 hu a1 a2 a4 a5 a6 a7)
   let p5:=fun hu=>k287 hu p4
   k42 p3 a3 p5
  have k428:c 17 = 2 → c 56 = 2 → c 42 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k231 a0 hu
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k330 p2 hu
   let p4:=nn (fun hu=>k77 p3 hu a2)
   let p5:=fun hu=>k310 hu p4
   let p6:=fun hu=>k314 hu a1
   let p7:=nn (fun hu=>k53 hu p5 p6)
   let p8:=fun hu=>k207 hu p7
   let p9:=fun hu=>k357 p4 hu
   let p10:=fun hu=>k334 hu p4
   let p11:=fun hu=>k338 hu a1
   let p12:=nn (fun hu=>k63 hu p10 p11)
   let p13:=fun hu=>k242 hu p12
   let p14:=fun hu=>k416 hu p8 p9 p13 a0 a1 a3
   let p15:=fun hu=>k381 hu
   let p16:=fun hu=>k164 hu a0
   let p17:=nn (fun hu=>k14 p15 hu p16)
   let p18:=fun hu=>k165 p17 hu
   let p19:=nn (fun hu=>k422 hu p14 p8 p9 p13 p18 a1 a3)
   let p20:=nn (fun hu=>k412 p19 hu p8 p9)
   let p21:=fun hu=>k305 p20 hu
   let p22:=fun hu=>k352 p19 hu
   let p23:=fun hu=>k283 hu p19
   let p24:=fun hu=>k296 hu a1
   let p25:=fun hu=>k427 hu p21 p22 p23 p14 p13 p24 a3
   let p26:=fun hu=>k211 hu p19
   let p27:=nn (fun hu=>k22 p8 p26 hu)
   let p28:=fun hu=>k215 p27 hu
   let p29:=nn (fun hu=>k87 hu p9 p28)
   let p30:=fun hu=>k366 hu p29
   let p31:=fun hu=>k426 hu p30 p21 p22 p14 a1 a3
   let p32:=nn (fun hu=>k30 p13 p31 hu)
   let p33:=fun hu=>k250 p32 hu
   let p34:=nn (fun hu=>k79 hu p25 p33)
   let p35:=fun hu=>k315 hu p34
   let p36:=fun hu=>k323 hu a3
   let p37:=nn (fun hu=>k55 p35 hu p36)
   let p38:=fun hu=>k319 p37 hu
   let p39:=nn (fun hu=>k94 hu p38 p21)
   let p40:=fun hu=>k112 hu p39
   let p41:=fun hu=>k120 hu a3
   let p42:=nn (fun hu=>k2 p40 hu p41)
   let p43:=fun hu=>k116 p42 hu
   let p44:=nn (fun hu=>k100 hu p43 p14)
   let p45:=nn (fun hu=>k425 p44 hu p22 p24)
   let p46:=fun hu=>k136 p45 hu
   let p47:=fun hu=>k238 p32 hu
   let p48:=nn (fun hu=>k44 p46 hu p47)
   let p49:=nn (fun hu=>k424 p32 p25 hu p21 p22 p14 p24 a3)
   let p50:=fun hu=>k285 p49 hu
   let p51:=fun hu=>k378 hu p44
   let p52:=nn (fun hu=>k84 p51 p22 hu)
   let p53:=fun hu=>k377 p52 hu
   let p54:=nn (fun hu=>k90 p50 hu p53)
   k289 p48 p54
  have k429:c 51 ≠ 2 → c 18 = 2 → c 18 ≠ 0 → c 54 ≠ 2 → c 39 = 1 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k352 a4 hu
   let p1:=fun hu=>k283 hu a4
   let p2:=fun hu=>k427 hu a0 p0 p1 a3 a2 a5 a6
   let p3:=fun hu=>k250 a1 hu
   let p4:=nn (fun hu=>k79 hu p2 p3)
   let p5:=fun hu=>k315 hu p4
   let p6:=fun hu=>k323 hu a6
   let p7:=nn (fun hu=>k55 p5 hu p6)
   let p8:=fun hu=>k319 p7 hu
   let p9:=nn (fun hu=>k94 hu p8 a0)
   let p10:=fun hu=>k112 hu p9
   let p11:=fun hu=>k120 hu a6
   let p12:=nn (fun hu=>k2 p10 hu p11)
   let p13:=fun hu=>k116 p12 hu
   let p14:=nn (fun hu=>k100 hu p13 a3)
   let p15:=nn (fun hu=>k425 p14 hu p0 a5)
   let p16:=fun hu=>k136 p15 hu
   let p17:=fun hu=>k238 a1 hu
   let p18:=nn (fun hu=>k44 p16 hu p17)
   let p19:=nn (fun hu=>k424 a1 p2 hu a0 p0 a3 a5 a6)
   let p20:=fun hu=>k285 p19 hu
   let p21:=fun hu=>k378 hu p14
   let p22:=nn (fun hu=>k84 p21 p0 hu)
   let p23:=fun hu=>k377 p22 hu
   let p24:=nn (fun hu=>k90 p20 hu p23)
   k289 p18 p24
  have k430:c 50 = 2 → c 9 ≠ 0 → c 25 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k287 hu a0
   let p1:=nn (fun hu=>k42 hu a2 p0)
   let p2:=fun hu=>k279 p1 hu
   let p3:=fun hu=>k180 hu a0
   let p4:=nn (fun hu=>k16 a1 hu p3)
   let p5:=fun hu=>k176 p4 hu
   k68 p2 p5 a3
  have k431:c 51 = 0 → c 46 ≠ 1 → c 15 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k318 hu a0
   let p1:=nn (fun hu=>k55 p0 hu a3)
   let p2:=fun hu=>k220 hu p1
   let p3:=fun hu=>k369 hu a0
   let p4:=nn (fun hu=>k82 p3 a1 hu)
   let p5:=fun hu=>k224 hu p4
   k25 a2 p2 p5
  have k432:c 4 = 2 → c 50 ≠ 2 → c 26 ≠ 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k84 hu a3 p0)
   let p2:=fun hu=>k375 p1 hu
   let p3:=fun hu=>k138 a0 hu
   let p4:=nn (fun hu=>k44 a2 hu p3)
   let p5:=fun hu=>k289 p4 hu
   k90 p2 p5 a1
  have k433:c 26 ≠ 0 → c 50 ≠ 2 → c 4 ≠ 0 → c 26 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k44 a0 hu a3)
   let p1:=fun hu=>k137 hu p0
   let p2:=fun hu=>k432 hu a1 a0 a4
   k6 a2 p1 p2
  have k434:c 10 = 2 → c 2 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k393 hu
   let p1:=fun hu=>k184 a0 hu
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k131 hu p2
   let p4:=fun hu=>k182 a0 hu
   let p5:=nn (fun hu=>k34 a2 hu p4)
   let p6:=fun hu=>k129 hu p5
   k4 p3 p6 a1
  have k435:c 43 = 2 → c 17 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k362 a0 hu
   let p2:=nn (fun hu=>k103 hu p0 p1)
   let p3:=fun hu=>k234 hu p2
   let p4:=fun hu=>k382 hu
   let p5:=fun hu=>k340 hu a0
   let p6:=nn (fun hu=>k64 p4 hu p5)
   let p7:=fun hu=>k232 hu p6
   k29 p3 p7 a1
  have k436:c 2 = 2 → c 57 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k383 hu
   let p1:=fun hu=>k124 a0 hu
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k133 p2 hu
   let p4:=fun hu=>k127 a0 hu
   let p5:=fun hu=>k387 hu
   let p6:=fun hu=>k198 hu a1
   let p7:=nn (fun hu=>k20 hu p5 p6)
   let p8:=fun hu=>k194 p7 hu
   let p9:=fun hu=>k401 hu p4 p8
   let p10:=fun hu=>k402 hu a1
   k61 p3 p9 p10
  have k437:c 14 = 0 → c 21 ≠ 0 → c 29 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k151 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a3)
   let p2:=fun hu=>k155 p1 hu
   let p3:=fun hu=>k207 a0 hu
   let p4:=nn (fun hu=>k53 p3 a2 hu)
   let p5:=fun hu=>k263 hu p4
   k35 a1 p2 p5
  have k438:c 14 ≠ 0 → c 54 ≠ 0 → c 27 ≠ 2 → c 18 ≠ 0 → c 39 = 1 → c 49 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k412 a4 hu a0 a5)
   let p1:=fun hu=>k308 p0 hu
   let p2:=nn (fun hu=>k100 a1 hu p1)
   let p3:=fun hu=>k116 hu p2
   let p4:=fun hu=>k120 hu a6
   let p5:=nn (fun hu=>k2 hu p3 p4)
   let p6:=fun hu=>k112 p5 hu
   let p7:=fun hu=>k305 p0 hu
   let p8:=nn (fun hu=>k94 p6 hu p7)
   let p9:=fun hu=>k319 hu p8
   let p10:=fun hu=>k323 hu a6
   let p11:=nn (fun hu=>k55 hu p9 p10)
   let p12:=fun hu=>k219 hu p11
   let p13:=fun hu=>k429 p7 hu a3 p1 a4 a2 a6
   let p14:=nn (fun hu=>k30 a3 hu p13)
   let p15:=fun hu=>k217 hu p14
   let p16:=fun hu=>k211 hu a4
   let p17:=nn (fun hu=>k22 a0 p16 hu)
   let p18:=fun hu=>k215 p17 hu
   let p19:=nn (fun hu=>k87 hu a5 p18)
   let p20:=fun hu=>k366 hu p19
   let p21:=fun hu=>k370 hu p8
   let p22:=nn (fun hu=>k82 p20 p21 hu)
   let p23:=fun hu=>k224 hu p22
   k25 p12 p15 p23
  have k439:c 4 = 2 → c 18 ≠ 0 → c 4 ≠ 0 → c 39 = 1 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k352 a3 hu
   let p1:=fun hu=>k141 a0 hu
   let p2:=fun hu=>k425 hu a2 p0 p1
   let p3:=fun hu=>k391 hu
   let p4:=fun hu=>k436 hu a4
   let p5:=fun hu=>k398 hu a4
   let p6:=fun hu=>k434 hu p4 p5
   let p7:=nn (fun hu=>k403 hu p6 p5)
   let p8:=nn (fun hu=>k435 p7 hu)
   let p9:=fun hu=>k231 p8 hu
   let p10:=nn (fun hu=>k62 hu p3 p9)
   let p11:=fun hu=>k330 p10 hu
   let p12:=fun hu=>k405 hu a4
   let p13:=nn (fun hu=>k77 p11 hu p12)
   let p14:=fun hu=>k357 p13 hu
   let p15:=nn (fun hu=>k438 hu p2 p1 a1 a3 p14 a5)
   let p16:=fun hu=>k310 hu p13
   let p17:=fun hu=>k162 hu a5
   let p18:=nn (fun hu=>k437 p15 hu p16 p17)
   let p19:=fun hu=>k258 p18 hu
   let p20:=nn (fun hu=>k46 p19 hu p1)
   let p21:=fun hu=>k295 p20 hu
   let p22:=fun hu=>k428 p8 hu p12 a5
   let p23:=nn (fun hu=>k104 hu p21 p22)
   let p24:=fun hu=>k327 hu p23
   let p25:=fun hu=>k144 a0 hu
   let p26:=nn (fun hu=>k59 p24 hu p25)
   let p27:=fun hu=>k240 hu p26
   let p28:=fun hu=>k336 hu p23
   let p29:=fun hu=>k334 hu p13
   let p30:=nn (fun hu=>k63 p28 p29 hu)
   let p31:=fun hu=>k244 hu p30
   k30 a1 p27 p31
  have k440:c 14 = 0 → c 27 ≠ 1 → c 28 ≠ 1 → c 42 = 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k213 a0 hu
   let p1:=fun hu=>k357 a3 hu
   let p2:=nn (fun hu=>k87 p0 p1 hu)
   let p3:=fun hu=>k302 hu p2
   let p4:=nn (fun hu=>k50 hu a2 p3)
   let p5:=fun hu=>k306 p4 hu
   let p6:=fun hu=>k310 hu a3
   let p7:=fun hu=>k162 hu a4
   let p8:=nn (fun hu=>k437 a0 hu p6 p7)
   let p9:=fun hu=>k109 hu p8
   let p10:=fun hu=>k120 hu a4
   let p11:=nn (fun hu=>k2 p9 hu p10)
   let p12:=fun hu=>k116 p11 hu
   let p13:=fun hu=>k258 p8 hu
   let p14:=nn (fun hu=>k46 p13 a1 hu)
   let p15:=fun hu=>k293 p14 hu
   k100 p5 p12 p15
  have k441:c 51 = 1 → c 46 ≠ 0 → c 9 ≠ 1 → c 18 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k319 hu a0
   let p1:=fun hu=>k323 hu a4
   let p2:=nn (fun hu=>k55 hu p0 p1)
   let p3:=fun hu=>k219 hu p2
   let p4:=fun hu=>k370 hu a0
   let p5:=nn (fun hu=>k82 a1 p4 hu)
   let p6:=fun hu=>k224 hu p5
   let p7:=nn (fun hu=>k25 p3 hu p6)
   let p8:=fun hu=>k217 p7 hu
   let p9:=nn (fun hu=>k30 a3 p8 hu)
   let p10:=fun hu=>k174 hu p9
   let p11:=nn (fun hu=>k16 hu a2 p10)
   let p12:=fun hu=>k175 p11 hu
   let p13:=fun hu=>k315 p2 hu
   let p14:=fun hu=>k250 p9 hu
   let p15:=nn (fun hu=>k79 p13 hu p14)
   let p16:=fun hu=>k346 hu p15
   let p17:=fun hu=>k350 hu a4
   k68 p12 p16 p17
  have k442:c 26 = 0 → c 4 ≠ 0 → c 50 ≠ 2 → c 39 = 1 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k436 hu a4
   let p2:=fun hu=>k398 hu a4
   let p3:=fun hu=>k434 hu p1 p2
   let p4:=nn (fun hu=>k403 hu p3 p2)
   let p5:=nn (fun hu=>k435 p4 hu)
   let p6:=fun hu=>k231 p5 hu
   let p7:=nn (fun hu=>k62 hu p0 p6)
   let p8:=fun hu=>k330 p7 hu
   let p9:=fun hu=>k405 hu a4
   let p10:=nn (fun hu=>k77 p8 hu p9)
   let p11:=fun hu=>k357 p10 hu
   let p12:=fun hu=>k236 hu a0
   let p13:=fun hu=>k439 hu p12 a1 a3 a4 a5
   let p14:=nn (fun hu=>k6 a1 hu p13)
   let p15:=fun hu=>k140 p14 hu
   let p16:=fun hu=>k298 hu a3
   let p17:=fun hu=>k440 hu p15 p16 p10 a5
   let p18:=fun hu=>k211 hu a3
   let p19:=nn (fun hu=>k22 p17 p18 hu)
   let p20:=fun hu=>k215 p19 hu
   let p21:=nn (fun hu=>k87 hu p11 p20)
   let p22:=fun hu=>k366 hu p21
   let p23:=fun hu=>k288 a0 hu
   let p24:=nn (fun hu=>k90 p23 hu a2)
   let p25:=fun hu=>k179 hu p24
   let p26:=fun hu=>k441 hu p22 p25 p12 a5
   let p27:=nn (fun hu=>k412 a3 hu p17 p11)
   let p28:=fun hu=>k305 p27 hu
   let p29:=nn (fun hu=>k94 hu p26 p28)
   let p30:=fun hu=>k112 hu p29
   let p31:=fun hu=>k120 hu a5
   let p32:=nn (fun hu=>k2 p30 hu p31)
   let p33:=fun hu=>k116 p32 hu
   let p34:=fun hu=>k308 p27 hu
   let p35:=nn (fun hu=>k100 hu p33 p34)
   let p36:=fun hu=>k352 a3 hu
   let p37:=fun hu=>k310 hu p10
   let p38:=fun hu=>k209 p19 hu
   let p39:=nn (fun hu=>k53 hu p37 p38)
   let p40:=fun hu=>k261 hu p39
   let p41:=fun hu=>k110 p32 hu
   let p42:=nn (fun hu=>k35 p40 p41 hu)
   let p43:=fun hu=>k260 p42 hu
   k425 p35 a1 p36 p43
  have k443:c 0 = 1 → c 21 ≠ 0 → c 54 ≠ 2 → c 4 ≠ 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=nn (fun hu=>k100 hu p0 a2)
   let p2:=fun hu=>k110 a0 hu
   let p3:=nn (fun hu=>k35 a1 p2 hu)
   let p4:=fun hu=>k260 p3 hu
   k425 p1 a3 a4 p4
  have k444:c 4 ≠ 0 → c 50 ≠ 2 → c 39 = 1 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k436 hu a3
   let p2:=fun hu=>k398 hu a3
   let p3:=fun hu=>k434 hu p1 p2
   let p4:=nn (fun hu=>k403 hu p3 p2)
   let p5:=nn (fun hu=>k435 p4 hu)
   let p6:=fun hu=>k164 hu p5
   let p7:=nn (fun hu=>k14 p0 hu p6)
   let p8:=fun hu=>k165 p7 hu
   let p9:=fun hu=>k391 hu
   let p10:=fun hu=>k231 p5 hu
   let p11:=nn (fun hu=>k62 hu p9 p10)
   let p12:=fun hu=>k330 p11 hu
   let p13:=fun hu=>k405 hu a3
   let p14:=nn (fun hu=>k77 p12 hu p13)
   let p15:=fun hu=>k357 p14 hu
   let p16:=fun hu=>k442 hu a0 a1 a2 a3 a4
   let p17:=fun hu=>k352 a2 hu
   let p18:=fun hu=>k432 hu a1 p16 p17
   let p19:=nn (fun hu=>k6 a0 hu p18)
   let p20:=fun hu=>k140 p19 hu
   let p21:=fun hu=>k298 hu a2
   let p22:=fun hu=>k440 hu p20 p21 p14 a4
   let p23:=fun hu=>k211 hu a2
   let p24:=nn (fun hu=>k22 p22 p23 hu)
   let p25:=fun hu=>k215 p24 hu
   let p26:=nn (fun hu=>k87 hu p15 p25)
   let p27:=fun hu=>k366 hu p26
   let p28:=fun hu=>k310 hu p14
   let p29:=fun hu=>k209 p24 hu
   let p30:=nn (fun hu=>k53 hu p28 p29)
   let p31:=fun hu=>k261 hu p30
   let p32:=nn (fun hu=>k412 a2 hu p22 p15)
   let p33:=fun hu=>k308 p32 hu
   let p34:=fun hu=>k443 hu p31 p33 a0 p17
   let p35:=fun hu=>k120 hu a4
   let p36:=nn (fun hu=>k2 hu p34 p35)
   let p37:=fun hu=>k112 p36 hu
   let p38:=fun hu=>k305 p32 hu
   let p39:=nn (fun hu=>k94 p37 hu p38)
   let p40:=fun hu=>k370 hu p39
   let p41:=nn (fun hu=>k82 p27 p40 hu)
   let p42:=fun hu=>k344 hu p41
   let p43:=nn (fun hu=>k65 hu p8 p42)
   let p44:=fun hu=>k245 hu p43
   let p45:=fun hu=>k319 hu p39
   let p46:=fun hu=>k323 hu a4
   let p47:=nn (fun hu=>k55 hu p45 p46)
   let p48:=fun hu=>k219 hu p47
   let p49:=fun hu=>k224 hu p41
   let p50:=nn (fun hu=>k25 p48 hu p49)
   let p51:=fun hu=>k217 p50 hu
   let p52:=nn (fun hu=>k433 p16 a1 a0 hu p17)
   let p53:=fun hu=>k238 hu p52
   k30 p44 p51 p53
  have k445:c 21 ≠ 0 → c 4 = 0 → c 39 = 1 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k436 hu a3
   let p2:=fun hu=>k398 hu a3
   let p3:=fun hu=>k434 hu p1 p2
   let p4:=nn (fun hu=>k403 hu p3 p2)
   let p5:=nn (fun hu=>k435 p4 hu)
   let p6:=fun hu=>k164 hu p5
   let p7:=nn (fun hu=>k14 p0 hu p6)
   let p8:=fun hu=>k165 p7 hu
   let p9:=fun hu=>k391 hu
   let p10:=fun hu=>k231 p5 hu
   let p11:=nn (fun hu=>k62 hu p9 p10)
   let p12:=fun hu=>k330 p11 hu
   let p13:=fun hu=>k405 hu a3
   let p14:=nn (fun hu=>k77 p12 hu p13)
   let p15:=fun hu=>k357 p14 hu
   let p16:=fun hu=>k310 hu p14
   let p17:=fun hu=>k162 hu a4
   let p18:=fun hu=>k437 hu a0 p16 p17
   let p19:=fun hu=>k211 hu a2
   let p20:=nn (fun hu=>k22 p18 p19 hu)
   let p21:=fun hu=>k215 p20 hu
   let p22:=nn (fun hu=>k87 hu p15 p21)
   let p23:=fun hu=>k366 hu p22
   let p24:=fun hu=>k139 a1 hu
   let p25:=fun hu=>k209 p20 hu
   let p26:=nn (fun hu=>k53 hu p16 p25)
   let p27:=fun hu=>k312 p26 hu
   let p28:=fun hu=>k428 p5 hu p13 a4
   let p29:=nn (fun hu=>k104 p27 hu p28)
   let p30:=fun hu=>k295 hu p29
   let p31:=nn (fun hu=>k46 p24 p30 hu)
   let p32:=fun hu=>k260 hu p31
   let p33:=nn (fun hu=>k35 a0 hu p32)
   let p34:=fun hu=>k110 hu p33
   let p35:=fun hu=>k120 hu a4
   let p36:=nn (fun hu=>k2 hu p34 p35)
   let p37:=fun hu=>k112 p36 hu
   let p38:=nn (fun hu=>k412 a2 hu p18 p15)
   let p39:=fun hu=>k305 p38 hu
   let p40:=nn (fun hu=>k94 p37 hu p39)
   let p41:=fun hu=>k370 hu p40
   let p42:=nn (fun hu=>k82 p23 p41 hu)
   let p43:=fun hu=>k344 hu p42
   let p44:=nn (fun hu=>k65 hu p8 p43)
   let p45:=fun hu=>k245 hu p44
   let p46:=fun hu=>k319 hu p40
   let p47:=fun hu=>k323 hu a4
   let p48:=nn (fun hu=>k55 hu p46 p47)
   let p49:=fun hu=>k219 hu p48
   let p50:=fun hu=>k224 hu p42
   let p51:=nn (fun hu=>k25 p49 hu p50)
   let p52:=fun hu=>k217 p51 hu
   let p53:=fun hu=>k142 a1 hu
   let p54:=fun hu=>k328 hu p29
   let p55:=nn (fun hu=>k59 p53 p54 hu)
   let p56:=fun hu=>k241 hu p55
   k30 p45 p52 p56
  have k446:c 4 = 0 → c 39 = 1 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k436 hu a2
   let p2:=fun hu=>k398 hu a2
   let p3:=fun hu=>k434 hu p1 p2
   let p4:=nn (fun hu=>k403 hu p3 p2)
   let p5:=nn (fun hu=>k435 p4 hu)
   let p6:=fun hu=>k231 p5 hu
   let p7:=nn (fun hu=>k62 hu p0 p6)
   let p8:=fun hu=>k330 p7 hu
   let p9:=fun hu=>k405 hu a2
   let p10:=nn (fun hu=>k77 p8 hu p9)
   let p11:=fun hu=>k357 p10 hu
   let p12:=nn (fun hu=>k445 hu a0 a1 a2 a3)
   let p13:=fun hu=>k109 hu p12
   let p14:=fun hu=>k120 hu a3
   let p15:=nn (fun hu=>k2 p13 hu p14)
   let p16:=fun hu=>k116 p15 hu
   let p17:=fun hu=>k145 a0 hu
   let p18:=fun hu=>k352 a1 hu
   let p19:=nn (fun hu=>k84 p17 p18 hu)
   let p20:=fun hu=>k380 p19 hu
   let p21:=nn (fun hu=>k100 hu p16 p20)
   let p22:=fun hu=>k306 hu p21
   let p23:=fun hu=>k298 hu a1
   let p24:=nn (fun hu=>k50 p22 p23 hu)
   let p25:=fun hu=>k302 p24 hu
   let p26:=nn (fun hu=>k87 hu p11 p25)
   let p27:=fun hu=>k213 hu p26
   let p28:=fun hu=>k211 hu a1
   let p29:=fun hu=>k261 p12 hu
   let p30:=fun hu=>k310 hu p10
   let p31:=nn (fun hu=>k53 p29 p30 hu)
   let p32:=fun hu=>k209 hu p31
   k22 p27 p28 p32
  have k447:c 39 = 1 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k436 hu a1
   let p2:=fun hu=>k398 hu a1
   let p3:=fun hu=>k434 hu p1 p2
   let p4:=nn (fun hu=>k403 hu p3 p2)
   let p5:=nn (fun hu=>k435 p4 hu)
   let p6:=fun hu=>k231 p5 hu
   let p7:=nn (fun hu=>k62 hu p0 p6)
   let p8:=fun hu=>k330 p7 hu
   let p9:=fun hu=>k405 hu a1
   let p10:=nn (fun hu=>k77 p8 hu p9)
   let p11:=fun hu=>k310 hu p10
   let p12:=fun hu=>k446 hu a0 a1 a2
   let p13:=nn (fun hu=>k444 p12 hu a0 a1 a2)
   let p14:=fun hu=>k283 hu a0
   let p15:=fun hu=>k350 hu a2
   let p16:=nn (fun hu=>k430 p13 hu p14 p15)
   let p17:=fun hu=>k172 p16 hu
   let p18:=fun hu=>k439 hu p17 p12 a0 a1 a2
   let p19:=nn (fun hu=>k6 p12 hu p18)
   let p20:=fun hu=>k140 p19 hu
   let p21:=fun hu=>k298 hu a0
   let p22:=fun hu=>k440 hu p20 p21 p10 a2
   let p23:=fun hu=>k211 hu a0
   let p24:=nn (fun hu=>k22 p22 p23 hu)
   let p25:=fun hu=>k209 p24 hu
   let p26:=nn (fun hu=>k53 hu p11 p25)
   let p27:=fun hu=>k261 hu p26
   let p28:=fun hu=>k287 hu p13
   let p29:=nn (fun hu=>k42 hu p14 p28)
   let p30:=fun hu=>k157 hu p29
   let p31:=fun hu=>k162 hu a2
   let p32:=nn (fun hu=>k10 p30 hu p31)
   let p33:=fun hu=>k155 p32 hu
   let p34:=fun hu=>k352 a0 hu
   let p35:=fun hu=>k377 hu p13
   let p36:=nn (fun hu=>k84 hu p34 p35)
   let p37:=fun hu=>k378 p36 hu
   let p38:=fun hu=>k357 p10 hu
   let p39:=nn (fun hu=>k438 p22 p37 hu p17 a0 p38 a2)
   let p40:=fun hu=>k260 hu p39
   k35 p27 p33 p40
  have k448:c 27 = 1 → c 18 ≠ 0 → c 4 ≠ 0 → c 35 ≠ 1 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k295 a0 hu
   let p1:=nn (fun hu=>k104 hu p0 a4)
   let p2:=fun hu=>k327 hu p1
   let p3:=fun hu=>k140 hu a0
   let p4:=nn (fun hu=>k6 a2 p3 hu)
   let p5:=fun hu=>k144 p4 hu
   let p6:=nn (fun hu=>k59 p2 hu p5)
   let p7:=fun hu=>k240 hu p6
   let p8:=fun hu=>k336 hu p1
   let p9:=nn (fun hu=>k63 p8 a3 hu)
   let p10:=fun hu=>k244 hu p9
   k30 a1 p7 p10
  have k449:c 27 = 2 → c 4 ≠ 0 → c 48 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=nn (fun hu=>k100 hu a3 p0)
   let p2:=fun hu=>k378 hu p1
   let p3:=fun hu=>k141 hu a0
   let p4:=nn (fun hu=>k6 a1 hu p3)
   let p5:=fun hu=>k146 p4 hu
   k84 p2 p5 a2
  have k450:c 4 ≠ 0 → c 50 ≠ 0 → c 48 ≠ 2 → c 25 ≠ 1 → c 54 ≠ 1 → c 27 ≠ 0 → c 35 ≠ 1 → c 56 ≠ 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k449 hu a0 a2 a4
   let p1:=nn (fun hu=>k46 a5 hu p0)
   let p2:=nn (fun hu=>k448 p1 hu a0 a6 a7)
   let p3:=fun hu=>k236 p2 hu
   let p4:=fun hu=>k140 hu p1
   let p5:=nn (fun hu=>k6 a0 p4 hu)
   let p6:=fun hu=>k138 p5 hu
   let p7:=nn (fun hu=>k44 p3 hu p6)
   let p8:=fun hu=>k172 hu p2
   let p9:=fun hu=>k430 hu p8 a3 a8
   let p10:=nn (fun hu=>k90 a1 hu p9)
   k289 p7 p10
  have k451:c 50 ≠ 0 → c 48 ≠ 2 → c 38 ≠ 2 → c 25 ≠ 1 → c 54 ≠ 1 → c 27 ≠ 0 → c 35 ≠ 1 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k450 hu a0 a1 a3 a4 a5 a6 a7 a2)
   let p1:=fun hu=>k145 p0 hu
   let p2:=nn (fun hu=>k84 p1 hu a1)
   let p3:=fun hu=>k376 p2 hu
   let p4:=nn (fun hu=>k90 a0 p3 hu)
   let p5:=nn (fun hu=>k430 p4 hu a3 a2)
   let p6:=fun hu=>k172 p5 hu
   let p7:=fun hu=>k136 p0 hu
   let p8:=fun hu=>k290 hu p4
   let p9:=nn (fun hu=>k44 p7 hu p8)
   let p10:=fun hu=>k237 hu p9
   let p11:=nn (fun hu=>k30 p6 p10 hu)
   let p12:=fun hu=>k244 p11 hu
   let p13:=nn (fun hu=>k63 hu a6 p12)
   let p14:=fun hu=>k336 p13 hu
   let p15:=fun hu=>k142 p0 hu
   let p16:=fun hu=>k241 p11 hu
   let p17:=nn (fun hu=>k59 p15 hu p16)
   let p18:=fun hu=>k328 p17 hu
   k104 p14 p18 a7
  have k452:c 21 = 0 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 hu a0
   let p1:=fun hu=>k162 hu a2
   let p2:=nn (fun hu=>k10 p0 hu p1)
   let p3:=fun hu=>k158 p2 hu
   let p4:=fun hu=>k152 p2 hu
   let p5:=fun hu=>k261 a0 hu
   let p6:=fun hu=>k391 hu
   let p7:=fun hu=>k436 hu a1
   let p8:=fun hu=>k398 hu a1
   let p9:=fun hu=>k434 hu p7 p8
   let p10:=nn (fun hu=>k403 hu p9 p8)
   let p11:=nn (fun hu=>k435 p10 hu)
   let p12:=fun hu=>k231 p11 hu
   let p13:=nn (fun hu=>k62 hu p6 p12)
   let p14:=fun hu=>k330 p13 hu
   let p15:=fun hu=>k405 hu a1
   let p16:=nn (fun hu=>k77 p14 hu p15)
   let p17:=fun hu=>k310 hu p16
   let p18:=nn (fun hu=>k53 p5 p17 hu)
   let p19:=fun hu=>k209 hu p18
   let p20:=nn (fun hu=>k22 hu p4 p19)
   let p21:=fun hu=>k210 p20 hu
   let p22:=fun hu=>k447 hu a1 a2
   let p23:=nn (fun hu=>k72 p21 p22 hu)
   let p24:=fun hu=>k284 hu p23
   let p25:=nn (fun hu=>k42 hu p3 p24)
   let p26:=fun hu=>k353 p23 hu
   let p27:=fun hu=>k350 hu a2
   let p28:=fun hu=>k109 hu a0
   let p29:=fun hu=>k120 hu a2
   let p30:=nn (fun hu=>k2 p28 hu p29)
   let p31:=fun hu=>k116 p30 hu
   let p32:=fun hu=>k258 a0 hu
   let p33:=fun hu=>k334 hu p16
   let p34:=fun hu=>k428 p11 hu p15 a2
   let p35:=nn (fun hu=>k451 hu p26 p27 p3 p31 p32 p33 p34)
   k285 p25 p35
  have k453:c 21 = 2 → c 27 ≠ 0 → c 29 ≠ 1 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k263 a0 hu
   let p1:=nn (fun hu=>k53 hu a2 p0)
   let p2:=fun hu=>k312 p1 hu
   let p3:=fun hu=>k260 a0 hu
   let p4:=nn (fun hu=>k46 a1 hu p3)
   let p5:=fun hu=>k295 p4 hu
   k104 p2 p5 a3
  have k454:c 48 = 0 → c 27 ≠ 0 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k145 hu a0
   let p1:=fun hu=>k452 hu a2 a3
   let p2:=fun hu=>k391 hu
   let p3:=fun hu=>k436 hu a2
   let p4:=fun hu=>k398 hu a2
   let p5:=fun hu=>k434 hu p3 p4
   let p6:=nn (fun hu=>k403 hu p5 p4)
   let p7:=nn (fun hu=>k435 p6 hu)
   let p8:=fun hu=>k231 p7 hu
   let p9:=nn (fun hu=>k62 hu p2 p8)
   let p10:=fun hu=>k330 p9 hu
   let p11:=fun hu=>k405 hu a2
   let p12:=nn (fun hu=>k77 p10 hu p11)
   let p13:=fun hu=>k310 hu p12
   let p14:=fun hu=>k428 p7 hu p11 a3
   let p15:=fun hu=>k453 hu a1 p13 p14
   let p16:=nn (fun hu=>k35 p1 hu p15)
   let p17:=fun hu=>k259 p16 hu
   let p18:=nn (fun hu=>k46 a1 p17 hu)
   let p19:=fun hu=>k141 hu p18
   let p20:=nn (fun hu=>k6 p0 hu p19)
   let p21:=fun hu=>k137 p20 hu
   let p22:=fun hu=>k375 a0 hu
   let p23:=fun hu=>k447 hu a2 a3
   let p24:=fun hu=>k162 hu a3
   let p25:=fun hu=>k437 hu p1 p13 p24
   let p26:=fun hu=>k407 hu p23 p25 p24
   let p27:=fun hu=>k351 hu a0
   let p28:=nn (fun hu=>k72 p27 p23 hu)
   let p29:=fun hu=>k284 hu p28
   let p30:=nn (fun hu=>k42 p26 hu p29)
   let p31:=fun hu=>k286 p30 hu
   let p32:=nn (fun hu=>k90 p22 p31 hu)
   let p33:=fun hu=>k290 hu p32
   let p34:=nn (fun hu=>k44 hu p21 p33)
   let p35:=fun hu=>k236 hu p34
   let p36:=fun hu=>k280 p30 hu
   let p37:=fun hu=>k350 hu a3
   let p38:=nn (fun hu=>k68 hu p36 p37)
   let p39:=fun hu=>k175 hu p38
   let p40:=fun hu=>k180 hu p32
   let p41:=nn (fun hu=>k16 p39 hu p40)
   let p42:=fun hu=>k173 p41 hu
   let p43:=nn (fun hu=>k30 p35 p42 hu)
   let p44:=nn (fun hu=>k414 p43 p31 hu p26 p37)
   let p45:=fun hu=>k323 hu a3
   let p46:=nn (fun hu=>k406 p44 hu p35 p45)
   let p47:=fun hu=>k381 hu
   let p48:=fun hu=>k164 hu p7
   let p49:=nn (fun hu=>k14 p47 hu p48)
   let p50:=fun hu=>k165 p49 hu
   let p51:=fun hu=>k247 p43 hu
   let p52:=nn (fun hu=>k65 hu p50 p51)
   let p53:=fun hu=>k342 p52 hu
   let p54:=fun hu=>k85 a0 hu
   let p55:=nn (fun hu=>k449 p18 p0 p54 hu)
   let p56:=fun hu=>k307 hu p55
   let p57:=fun hu=>k299 hu p28
   let p58:=nn (fun hu=>k50 hu p56 p57)
   let p59:=fun hu=>k300 p58 hu
   let p60:=fun hu=>k357 p12 hu
   let p61:=nn (fun hu=>k87 p59 p60 hu)
   let p62:=fun hu=>k368 hu p61
   let p63:=nn (fun hu=>k82 p53 hu p62)
   k223 p46 p63
  have k455:c 27 ≠ 0 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k452 hu a1 a2
   let p1:=fun hu=>k391 hu
   let p2:=fun hu=>k436 hu a1
   let p3:=fun hu=>k398 hu a1
   let p4:=fun hu=>k434 hu p2 p3
   let p5:=nn (fun hu=>k403 hu p4 p3)
   let p6:=nn (fun hu=>k435 p5 hu)
   let p7:=fun hu=>k231 p6 hu
   let p8:=nn (fun hu=>k62 hu p1 p7)
   let p9:=fun hu=>k330 p8 hu
   let p10:=fun hu=>k405 hu a1
   let p11:=nn (fun hu=>k77 p9 hu p10)
   let p12:=fun hu=>k310 hu p11
   let p13:=fun hu=>k428 p6 hu p10 a2
   let p14:=fun hu=>k453 hu a0 p12 p13
   let p15:=nn (fun hu=>k35 p0 hu p14)
   let p16:=fun hu=>k110 hu p15
   let p17:=fun hu=>k120 hu a2
   let p18:=nn (fun hu=>k2 hu p16 p17)
   let p19:=fun hu=>k112 p18 hu
   let p20:=fun hu=>k447 hu a1 a2
   let p21:=fun hu=>k454 hu a0 a1 a2
   let p22:=fun hu=>k115 p18 hu
   let p23:=fun hu=>k259 p15 hu
   let p24:=nn (fun hu=>k46 a0 p23 hu)
   let p25:=fun hu=>k293 p24 hu
   let p26:=nn (fun hu=>k100 p22 hu p25)
   let p27:=fun hu=>k379 hu p26
   let p28:=nn (fun hu=>k84 p21 p27 hu)
   let p29:=fun hu=>k353 hu p28
   let p30:=nn (fun hu=>k72 hu p20 p29)
   let p31:=fun hu=>k297 hu p30
   let p32:=fun hu=>k307 hu p26
   let p33:=nn (fun hu=>k50 p31 p32 hu)
   let p34:=fun hu=>k305 p33 hu
   let p35:=nn (fun hu=>k94 p19 hu p34)
   let p36:=fun hu=>k357 p11 hu
   let p37:=fun hu=>k302 p33 hu
   let p38:=nn (fun hu=>k87 hu p36 p37)
   let p39:=fun hu=>k366 hu p38
   let p40:=fun hu=>k381 hu
   let p41:=fun hu=>k164 hu p6
   let p42:=nn (fun hu=>k14 p40 hu p41)
   let p43:=fun hu=>k165 p42 hu
   let p44:=fun hu=>k370 hu p35
   let p45:=nn (fun hu=>k82 p39 p44 hu)
   let p46:=fun hu=>k344 hu p45
   let p47:=nn (fun hu=>k65 hu p43 p46)
   let p48:=fun hu=>k245 hu p47
   let p49:=nn (fun hu=>k441 p35 p39 hu p48 a2)
   let p50:=fun hu=>k179 p49 hu
   let p51:=fun hu=>k377 p28 hu
   let p52:=nn (fun hu=>k90 hu p50 p51)
   let p53:=fun hu=>k288 hu p52
   let p54:=fun hu=>k319 hu p35
   let p55:=fun hu=>k323 hu a2
   let p56:=nn (fun hu=>k55 hu p54 p55)
   let p57:=fun hu=>k219 hu p56
   let p58:=fun hu=>k224 hu p45
   let p59:=nn (fun hu=>k25 p57 hu p58)
   let p60:=fun hu=>k217 p59 hu
   let p61:=nn (fun hu=>k30 p48 p60 hu)
   let p62:=fun hu=>k238 p61 hu
   let p63:=nn (fun hu=>k433 p53 p51 hu p62 p27)
   let p64:=fun hu=>k142 p63 hu
   let p65:=fun hu=>k334 hu p11
   let p66:=fun hu=>k244 p61 hu
   let p67:=nn (fun hu=>k63 hu p65 p66)
   let p68:=fun hu=>k336 p67 hu
   let p69:=nn (fun hu=>k104 p68 hu p13)
   let p70:=fun hu=>k328 hu p69
   let p71:=fun hu=>k241 p61 hu
   k59 p64 p70 p71
  have k456:c 48 = 2 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k436 hu a1
   let p2:=fun hu=>k398 hu a1
   let p3:=fun hu=>k434 hu p1 p2
   let p4:=nn (fun hu=>k403 hu p3 p2)
   let p5:=nn (fun hu=>k435 p4 hu)
   let p6:=fun hu=>k164 hu p5
   let p7:=nn (fun hu=>k14 p0 hu p6)
   let p8:=fun hu=>k165 p7 hu
   let p9:=fun hu=>k391 hu
   let p10:=fun hu=>k231 p5 hu
   let p11:=nn (fun hu=>k62 hu p9 p10)
   let p12:=fun hu=>k330 p11 hu
   let p13:=fun hu=>k405 hu a1
   let p14:=nn (fun hu=>k77 p12 hu p13)
   let p15:=fun hu=>k357 p14 hu
   let p16:=fun hu=>k447 hu a1 a2
   let p17:=fun hu=>k353 hu a0
   let p18:=nn (fun hu=>k72 hu p16 p17)
   let p19:=fun hu=>k297 hu p18
   let p20:=nn (fun hu=>k455 hu a1 a2)
   let p21:=fun hu=>k291 p20 hu
   let p22:=fun hu=>k380 a0 hu
   let p23:=nn (fun hu=>k100 p21 hu p22)
   let p24:=fun hu=>k307 hu p23
   let p25:=nn (fun hu=>k50 p19 p24 hu)
   let p26:=fun hu=>k302 p25 hu
   let p27:=nn (fun hu=>k87 hu p15 p26)
   let p28:=fun hu=>k366 hu p27
   let p29:=fun hu=>k452 hu a1 a2
   let p30:=fun hu=>k139 hu p20
   let p31:=fun hu=>k86 hu a0
   let p32:=fun hu=>k443 hu p29 p22 p30 p31
   let p33:=fun hu=>k120 hu a2
   let p34:=nn (fun hu=>k2 hu p32 p33)
   let p35:=fun hu=>k112 p34 hu
   let p36:=fun hu=>k305 p25 hu
   let p37:=nn (fun hu=>k94 p35 hu p36)
   let p38:=fun hu=>k370 hu p37
   let p39:=nn (fun hu=>k82 p28 p38 hu)
   let p40:=fun hu=>k344 hu p39
   let p41:=nn (fun hu=>k65 hu p8 p40)
   let p42:=fun hu=>k245 hu p41
   let p43:=fun hu=>k48 p20 hu
   let p44:=nn (fun hu=>k418 p18 p30 p31 hu p22 p15 p43 a2)
   let p45:=fun hu=>k217 p44 hu
   let p46:=fun hu=>k282 hu p18
   let p47:=fun hu=>k421 p31 p28 hu p46 p16 p22 p15 p42 p43 a2
   k30 p42 p45 p47
  have k457:c 39 = 0 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k436 hu a1
   let p2:=fun hu=>k398 hu a1
   let p3:=fun hu=>k434 hu p1 p2
   let p4:=nn (fun hu=>k403 hu p3 p2)
   let p5:=nn (fun hu=>k435 p4 hu)
   let p6:=fun hu=>k164 hu p5
   let p7:=nn (fun hu=>k14 p0 hu p6)
   let p8:=fun hu=>k165 p7 hu
   let p9:=nn (fun hu=>k455 hu a1 a2)
   let p10:=fun hu=>k294 p9 hu
   let p11:=fun hu=>k405 hu a1
   let p12:=fun hu=>k428 p5 hu p11 a2
   let p13:=nn (fun hu=>k104 p10 hu p12)
   let p14:=fun hu=>k328 hu p13
   let p15:=fun hu=>k139 hu p9
   let p16:=fun hu=>k351 a0 hu
   let p17:=fun hu=>k456 hu a1 a2
   let p18:=nn (fun hu=>k84 p16 hu p17)
   let p19:=fun hu=>k146 hu p18
   let p20:=nn (fun hu=>k6 p15 p19 hu)
   let p21:=fun hu=>k144 p20 hu
   let p22:=nn (fun hu=>k59 hu p14 p21)
   let p23:=fun hu=>k239 hu p22
   let p24:=fun hu=>k282 hu a0
   let p25:=fun hu=>k350 hu a2
   let p26:=nn (fun hu=>k415 p18 hu p24 p23 p21 p25)
   let p27:=fun hu=>k249 hu p26
   let p28:=nn (fun hu=>k30 p23 p27 hu)
   let p29:=fun hu=>k247 p28 hu
   let p30:=nn (fun hu=>k65 hu p8 p29)
   let p31:=fun hu=>k342 p30 hu
   let p32:=fun hu=>k323 hu a2
   let p33:=nn (fun hu=>k406 p26 hu p23 p32)
   let p34:=fun hu=>k223 p33 hu
   let p35:=fun hu=>k316 hu p26
   let p36:=nn (fun hu=>k55 hu p35 p32)
   let p37:=fun hu=>k318 p36 hu
   let p38:=fun hu=>k297 hu a0
   let p39:=fun hu=>k291 p9 hu
   let p40:=fun hu=>k379 p18 hu
   let p41:=nn (fun hu=>k100 p39 p40 hu)
   let p42:=fun hu=>k308 hu p41
   let p43:=nn (fun hu=>k50 p38 hu p42)
   let p44:=fun hu=>k304 p43 hu
   let p45:=nn (fun hu=>k94 p37 p44 hu)
   let p46:=fun hu=>k371 hu p45
   k82 p31 p34 p46
  have k458:c 44 = 1 → c 18 ≠ 0 → c 28 ≠ 2 → c 49 ≠ 1 → c 37 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k249 hu a0
   let p1:=nn (fun hu=>k30 a1 p0 hu)
   let p2:=fun hu=>k247 p1 hu
   let p3:=nn (fun hu=>k65 hu a4 p2)
   let p4:=fun hu=>k342 p3 hu
   let p5:=nn (fun hu=>k406 a0 hu a1 a5)
   let p6:=fun hu=>k223 p5 hu
   let p7:=nn (fun hu=>k82 p4 p6 hu)
   let p8:=fun hu=>k368 p7 hu
   let p9:=nn (fun hu=>k87 hu a3 p8)
   let p10:=fun hu=>k300 hu p9
   let p11:=fun hu=>k316 hu a0
   let p12:=nn (fun hu=>k55 hu p11 a5)
   let p13:=fun hu=>k318 p12 hu
   let p14:=fun hu=>k371 p7 hu
   let p15:=nn (fun hu=>k94 p13 hu p14)
   let p16:=fun hu=>k304 hu p15
   k50 p10 p16 a2
  have k459:c 18 = 1 → c 9 ≠ 0 → c 50 ≠ 1 → c 48 ≠ 2 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k16 a1 p0 hu)
   let p2:=fun hu=>k180 p1 hu
   let p3:=nn (fun hu=>k90 hu a2 p2)
   let p4:=fun hu=>k375 hu p3
   let p5:=nn (fun hu=>k84 p4 hu a3)
   let p6:=fun hu=>k146 hu p5
   let p7:=fun hu=>k288 hu p3
   let p8:=fun hu=>k237 a0 hu
   let p9:=nn (fun hu=>k44 p7 p8 hu)
   let p10:=fun hu=>k138 hu p9
   k6 a4 p6 p10
  have k460:c 18 ≠ 0 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k447 hu a1 a2
   let p1:=fun hu=>k452 hu a1 a2
   let p2:=nn (fun hu=>k455 hu a1 a2)
   let p3:=fun hu=>k294 p2 hu
   let p4:=fun hu=>k436 hu a1
   let p5:=fun hu=>k398 hu a1
   let p6:=fun hu=>k434 hu p4 p5
   let p7:=nn (fun hu=>k403 hu p6 p5)
   let p8:=nn (fun hu=>k435 p7 hu)
   let p9:=fun hu=>k405 hu a1
   let p10:=fun hu=>k428 p8 hu p9 a2
   let p11:=nn (fun hu=>k104 p3 hu p10)
   let p12:=fun hu=>k313 hu p11
   let p13:=fun hu=>k162 hu a2
   let p14:=fun hu=>k437 hu p1 p12 p13
   let p15:=fun hu=>k407 hu p0 p14 p13
   let p16:=fun hu=>k457 hu a1 a2
   let p17:=nn (fun hu=>k72 p16 p0 hu)
   let p18:=fun hu=>k284 hu p17
   let p19:=nn (fun hu=>k42 p15 hu p18)
   let p20:=fun hu=>k286 p19 hu
   let p21:=fun hu=>k299 hu p17
   let p22:=fun hu=>k212 hu p17
   let p23:=nn (fun hu=>k22 p14 hu p22)
   let p24:=fun hu=>k214 p23 hu
   let p25:=fun hu=>k381 hu
   let p26:=fun hu=>k164 hu p8
   let p27:=nn (fun hu=>k14 p25 hu p26)
   let p28:=fun hu=>k165 p27 hu
   let p29:=fun hu=>k323 hu a2
   let p30:=fun hu=>k458 hu a0 p21 p24 p28 p29
   let p31:=fun hu=>k350 hu a2
   let p32:=fun hu=>k414 hu p20 p30 p15 p31
   let p33:=nn (fun hu=>k30 a0 hu p32)
   let p34:=fun hu=>k280 p19 hu
   let p35:=nn (fun hu=>k68 hu p34 p31)
   let p36:=fun hu=>k175 hu p35
   let p37:=fun hu=>k456 hu a1 a2
   let p38:=fun hu=>k139 hu p2
   k459 p33 p36 p20 p37 p38
  have k461:c 57 = 2 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k455 hu a0 a1)
   let p1:=fun hu=>k139 hu p0
   let p2:=nn (fun hu=>k460 hu a0 a1)
   let p3:=fun hu=>k239 p2 hu
   let p4:=fun hu=>k294 p0 hu
   let p5:=fun hu=>k436 hu a0
   let p6:=fun hu=>k398 hu a0
   let p7:=fun hu=>k434 hu p5 p6
   let p8:=nn (fun hu=>k403 hu p7 p6)
   let p9:=nn (fun hu=>k435 p8 hu)
   let p10:=fun hu=>k405 hu a0
   let p11:=fun hu=>k428 p9 hu p10 a1
   let p12:=nn (fun hu=>k104 p4 hu p11)
   let p13:=fun hu=>k328 hu p12
   let p14:=nn (fun hu=>k59 p3 p13 hu)
   let p15:=fun hu=>k144 hu p14
   let p16:=nn (fun hu=>k6 p1 hu p15)
   let p17:=fun hu=>k146 p16 hu
   let p18:=fun hu=>k456 hu a0 a1
   let p19:=nn (fun hu=>k84 hu p17 p18)
   let p20:=fun hu=>k375 p19 hu
   let p21:=fun hu=>k447 hu a0 a1
   let p22:=fun hu=>k452 hu a0 a1
   let p23:=fun hu=>k313 hu p12
   let p24:=fun hu=>k162 hu a1
   let p25:=fun hu=>k437 hu p22 p23 p24
   let p26:=fun hu=>k407 hu p21 p25 p24
   let p27:=fun hu=>k457 hu a0 a1
   let p28:=nn (fun hu=>k72 p27 p21 hu)
   let p29:=fun hu=>k284 hu p28
   let p30:=nn (fun hu=>k42 p26 hu p29)
   let p31:=fun hu=>k286 p30 hu
   let p32:=fun hu=>k236 p2 hu
   let p33:=fun hu=>k137 p16 hu
   let p34:=nn (fun hu=>k44 p32 p33 hu)
   let p35:=fun hu=>k290 p34 hu
   k90 p20 p31 p35
  have k462:c 13 = 2 → c 22 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k195 hu a0
   let p2:=nn (fun hu=>k20 hu p0 p1)
   let p3:=fun hu=>k197 p2 hu
   let p4:=nn (fun hu=>k107 p3 hu a2)
   let p5:=fun hu=>k364 hu p4
   let p6:=fun hu=>k206 a0 hu
   let p7:=nn (fun hu=>k81 hu p5 p6)
   let p8:=fun hu=>k324 hu p7
   let p9:=fun hu=>k390 hu
   let p10:=fun hu=>k269 hu p4
   let p11:=nn (fun hu=>k39 a1 p10 hu)
   let p12:=fun hu=>k267 p11 hu
   k58 p8 p9 p12
  have k463:c 33 = 2 → c 2 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k383 hu
   let p1:=fun hu=>k134 hu a0
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k123 hu p2
   let p4:=nn (fun hu=>k4 p3 hu a1)
   let p5:=fun hu=>k126 p4 hu
   let p6:=fun hu=>k227 hu a0
   let p7:=nn (fun hu=>k28 hu p5 p6)
   let p8:=fun hu=>k189 hu p7
   let p9:=fun hu=>k386 hu
   let p10:=fun hu=>k129 p4 hu
   let p11:=nn (fun hu=>k34 a2 p10 hu)
   let p12:=fun hu=>k192 hu p11
   k19 p8 p9 p12
  have k464:c 45 = 0 → c 22 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 a0 hu
   let p1:=nn (fun hu=>k107 p0 hu a2)
   let p2:=fun hu=>k269 hu p1
   let p3:=fun hu=>k324 hu a0
   let p4:=fun hu=>k390 hu
   let p5:=nn (fun hu=>k58 p3 p4 hu)
   let p6:=fun hu=>k267 hu p5
   k39 a1 p2 p6
  have k465:c 16 = 0 → c 2 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k125 hu a0
   let p1:=nn (fun hu=>k4 p0 hu a1)
   let p2:=fun hu=>k129 p1 hu
   let p3:=fun hu=>k189 hu a0
   let p4:=fun hu=>k386 hu
   let p5:=nn (fun hu=>k19 p3 p4 hu)
   let p6:=fun hu=>k192 p5 hu
   k34 a2 p2 p6
  have k466:c 33 = 0 → c 45 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k199 hu a0
   let p1:=nn (fun hu=>k21 p0 hu a2)
   let p2:=fun hu=>k205 p1 hu
   let p3:=fun hu=>k167 hu a0
   let p4:=fun hu=>k385 hu
   let p5:=nn (fun hu=>k15 p3 p4 hu)
   let p6:=fun hu=>k170 p5 hu
   k81 a1 p2 p6
  have k467:c 2 ≠ 2 → c 20 ≠ 0 → c 33 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k463 hu a0 a1
   let p1:=nn (fun hu=>k61 a2 hu p0)
   let p2:=fun hu=>k200 hu p1
   let p3:=nn (fun hu=>k21 hu p2 a3)
   let p4:=fun hu=>k202 p3 hu
   let p5:=fun hu=>k392 hu
   let p6:=fun hu=>k465 hu a0 a1
   let p7:=fun hu=>k226 hu p1
   let p8:=nn (fun hu=>k28 p6 p7 hu)
   let p9:=fun hu=>k229 p8 hu
   k75 p4 p5 p9
  have k468:c 43 = 2 → c 33 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k393 hu
   let p1:=fun hu=>k394 hu
   let p2:=fun hu=>k360 a0 hu
   let p3:=nn (fun hu=>k98 hu p1 p2)
   let p4:=fun hu=>k256 hu p3
   let p5:=nn (fun hu=>k467 hu p4 a1 a2)
   let p6:=fun hu=>k132 p5 hu
   let p7:=nn (fun hu=>k76 hu p0 p6)
   let p8:=fun hu=>k183 hu p7
   let p9:=fun hu=>k130 p5 hu
   let p10:=nn (fun hu=>k34 p4 hu p9)
   let p11:=fun hu=>k181 hu p10
   let p12:=fun hu=>k187 hu a0
   k18 p8 p11 p12
  have k469:c 46 ≠ 1 → c 51 ≠ 1 → c 46 ≠ 0 → c 15 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k431 hu a0 a3 a4
   let p1:=nn (fun hu=>k82 a2 a0 hu)
   let p2:=fun hu=>k371 p1 hu
   k94 p0 a1 p2
  have k470:c 42 = 2 → c 49 ≠ 1 → c 28 ≠ 2 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k391 hu
   let p2:=fun hu=>k331 hu a0
   let p3:=nn (fun hu=>k62 hu p1 p2)
   let p4:=fun hu=>k230 hu p3
   let p5:=fun hu=>k381 hu
   let p6:=fun hu=>k245 a3 hu
   let p7:=fun hu=>k358 a0 hu
   let p8:=nn (fun hu=>k87 hu a1 p7)
   let p9:=fun hu=>k300 hu p8
   let p10:=nn (fun hu=>k50 p9 hu a2)
   let p11:=fun hu=>k304 p10 hu
   let p12:=fun hu=>k366 hu p8
   let p13:=fun hu=>k216 hu a3
   let p14:=fun hu=>k323 hu a4
   let p15:=nn (fun hu=>k469 hu p11 p12 p13 p14)
   let p16:=fun hu=>k343 hu p15
   let p17:=nn (fun hu=>k65 p6 p16 hu)
   let p18:=fun hu=>k166 hu p17
   let p19:=nn (fun hu=>k14 p5 hu p18)
   let p20:=fun hu=>k163 p19 hu
   let p21:=nn (fun hu=>k29 p4 p20 hu)
   let p22:=fun hu=>k235 p21 hu
   let p23:=nn (fun hu=>k103 hu p0 p22)
   let p24:=fun hu=>k361 hu p23
   let p25:=fun hu=>k382 hu
   let p26:=fun hu=>k233 p21 hu
   let p27:=nn (fun hu=>k64 p25 hu p26)
   let p28:=fun hu=>k339 p27 hu
   let p29:=fun hu=>k388 hu
   let p30:=fun hu=>k254 hu a0
   let p31:=nn (fun hu=>k33 hu p29 p30)
   let p32:=fun hu=>k251 p31 hu
   let p33:=fun hu=>k405 a0 hu
   let p34:=fun hu=>k464 hu p32 p33
   let p35:=fun hu=>k462 hu p32 p33
   let p36:=fun hu=>k466 hu p34 p35
   let p37:=fun hu=>k468 hu p36 p35
   k78 p24 p28 p37
  have k471:c 56 ≠ 2 → c 56 ≠ 1 → c 29 ≠ 1 → c 27 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k104 hu a1 a0)
   let p1:=fun hu=>k294 hu p0
   let p2:=fun hu=>k453 hu p1 a2 a0
   let p3:=nn (fun hu=>k35 a4 hu p2)
   let p4:=nn (fun hu=>k46 p1 hu a3)
   k259 p3 p4
  have k472:c 48 = 0 → c 50 ≠ 1 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k375 a0 hu
   let p1:=nn (fun hu=>k90 p0 a1 hu)
   let p2:=fun hu=>k172 hu a2
   let p3:=fun hu=>k350 hu a3
   let p4:=nn (fun hu=>k430 p1 p2 hu p3)
   let p5:=fun hu=>k158 hu p4
   let p6:=fun hu=>k162 hu a3
   let p7:=nn (fun hu=>k10 hu p5 p6)
   let p8:=fun hu=>k151 p7 hu
   let p9:=fun hu=>k351 hu a0
   let p10:=fun hu=>k283 p4 hu
   let p11:=nn (fun hu=>k72 p9 p10 hu)
   let p12:=fun hu=>k212 hu p11
   let p13:=nn (fun hu=>k22 p8 hu p12)
   let p14:=fun hu=>k208 p13 hu
   let p15:=fun hu=>k239 a2 hu
   let p16:=fun hu=>k145 hu a0
   let p17:=fun hu=>k236 a2 hu
   let p18:=fun hu=>k290 hu p1
   let p19:=nn (fun hu=>k44 p17 hu p18)
   let p20:=fun hu=>k137 hu p19
   let p21:=nn (fun hu=>k6 p16 p20 hu)
   let p22:=fun hu=>k144 p21 hu
   let p23:=nn (fun hu=>k59 p15 hu p22)
   let p24:=fun hu=>k328 p23 hu
   let p25:=fun hu=>k141 p21 hu
   let p26:=fun hu=>k154 p7 hu
   let p27:=nn (fun hu=>k471 hu p24 p14 p25 p26)
   let p28:=fun hu=>k314 hu p27
   let p29:=nn (fun hu=>k53 hu p14 p28)
   let p30:=fun hu=>k309 p29 hu
   let p31:=fun hu=>k242 a2 hu
   let p32:=fun hu=>k338 hu p27
   let p33:=nn (fun hu=>k63 p31 hu p32)
   let p34:=fun hu=>k334 p33 hu
   let p35:=fun hu=>k214 p13 hu
   let p36:=fun hu=>k299 hu p11
   let p37:=fun hu=>k470 hu p35 p36 a2 a3
   k77 p30 p34 p37
  have k473:c 56 = 2 → c 27 ≠ 0 → c 14 = 1 → c 54 ≠ 2 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k391 hu
   let p2:=fun hu=>k208 a2 hu
   let p3:=fun hu=>k314 hu a0
   let p4:=nn (fun hu=>k53 hu p2 p3)
   let p5:=fun hu=>k309 p4 hu
   let p6:=fun hu=>k242 a4 hu
   let p7:=fun hu=>k338 hu a0
   let p8:=nn (fun hu=>k63 p6 hu p7)
   let p9:=fun hu=>k334 p8 hu
   let p10:=nn (fun hu=>k77 p5 p9 hu)
   let p11:=fun hu=>k331 hu p10
   let p12:=nn (fun hu=>k62 hu p1 p11)
   let p13:=fun hu=>k230 hu p12
   let p14:=fun hu=>k381 hu
   let p15:=fun hu=>k245 a4 hu
   let p16:=fun hu=>k296 hu a0
   let p17:=nn (fun hu=>k46 a1 hu p16)
   let p18:=fun hu=>k292 p17 hu
   let p19:=nn (fun hu=>k100 hu p18 a3)
   let p20:=fun hu=>k115 hu p19
   let p21:=fun hu=>k120 hu a5
   let p22:=nn (fun hu=>k2 p20 hu p21)
   let p23:=fun hu=>k113 p22 hu
   let p24:=fun hu=>k214 a2 hu
   let p25:=fun hu=>k358 p10 hu
   let p26:=nn (fun hu=>k87 hu p24 p25)
   let p27:=fun hu=>k366 hu p26
   let p28:=fun hu=>k216 hu a4
   let p29:=fun hu=>k323 hu a5
   let p30:=nn (fun hu=>k469 hu p23 p27 p28 p29)
   let p31:=fun hu=>k343 hu p30
   let p32:=nn (fun hu=>k65 p15 p31 hu)
   let p33:=fun hu=>k166 hu p32
   let p34:=nn (fun hu=>k14 p14 hu p33)
   let p35:=fun hu=>k163 p34 hu
   let p36:=nn (fun hu=>k29 p13 p35 hu)
   let p37:=fun hu=>k235 p36 hu
   let p38:=nn (fun hu=>k103 hu p0 p37)
   let p39:=fun hu=>k361 hu p38
   let p40:=fun hu=>k382 hu
   let p41:=fun hu=>k233 p36 hu
   let p42:=nn (fun hu=>k64 p40 hu p41)
   let p43:=fun hu=>k339 p42 hu
   let p44:=fun hu=>k388 hu
   let p45:=fun hu=>k254 hu p10
   let p46:=nn (fun hu=>k33 hu p44 p45)
   let p47:=fun hu=>k251 p46 hu
   let p48:=fun hu=>k461 hu a5
   let p49:=fun hu=>k464 hu p47 p48
   let p50:=fun hu=>k462 hu p47 p48
   let p51:=fun hu=>k466 hu p49 p50
   let p52:=fun hu=>k468 hu p51 p50
   k78 p39 p43 p52
  have k474:c 33 = 1 → c 13 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k21 a1 p0 hu)
   let p2:=fun hu=>k397 p1 hu
   let p3:=nn (fun hu=>k403 a2 hu p2)
   let p4:=nn (fun hu=>k401 a0 hu a1)
   let p5:=fun hu=>k127 hu p4
   k434 p3 p5 p2
  have k475:c 20 ≠ 0 → c 2 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k403 a2 hu a0)
   k434 p0 a1 a0
  have k476:c 32 = 1 → c 14 = 1 → c 48 = 2 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k384 hu
   let p2:=fun hu=>k381 hu
   let p3:=fun hu=>k245 a3 hu
   let p4:=fun hu=>k214 a1 hu
   let p5:=fun hu=>k211 a1 hu
   let p6:=fun hu=>k353 hu a2
   let p7:=nn (fun hu=>k72 hu p5 p6)
   let p8:=fun hu=>k297 hu p7
   let p9:=fun hu=>k152 hu a1
   let p10:=fun hu=>k162 hu a4
   let p11:=nn (fun hu=>k10 hu p9 p10)
   let p12:=fun hu=>k154 p11 hu
   let p13:=fun hu=>k143 hu a0
   let p14:=fun hu=>k147 hu a2
   let p15:=nn (fun hu=>k6 hu p13 p14)
   let p16:=fun hu=>k139 p15 hu
   let p17:=fun hu=>k208 a1 hu
   let p18:=fun hu=>k380 a2 hu
   let p19:=fun hu=>k473 hu p16 a1 p18 a3 a4
   let p20:=fun hu=>k453 hu p16 p17 p19
   let p21:=nn (fun hu=>k35 p12 hu p20)
   let p22:=fun hu=>k110 hu p21
   let p23:=fun hu=>k120 hu a4
   let p24:=nn (fun hu=>k2 hu p22 p23)
   let p25:=fun hu=>k115 p24 hu
   let p26:=nn (fun hu=>k100 p25 hu p18)
   let p27:=fun hu=>k307 hu p26
   let p28:=nn (fun hu=>k50 p8 p27 hu)
   let p29:=fun hu=>k302 p28 hu
   let p30:=nn (fun hu=>k87 hu p4 p29)
   let p31:=fun hu=>k366 hu p30
   let p32:=fun hu=>k112 p24 hu
   let p33:=fun hu=>k305 p28 hu
   let p34:=nn (fun hu=>k94 p32 hu p33)
   let p35:=fun hu=>k370 hu p34
   let p36:=nn (fun hu=>k82 p31 p35 hu)
   let p37:=fun hu=>k344 hu p36
   let p38:=nn (fun hu=>k65 p3 hu p37)
   let p39:=fun hu=>k165 hu p38
   let p40:=nn (fun hu=>k14 p2 p39 hu)
   let p41:=fun hu=>k148 hu p40
   let p42:=nn (fun hu=>k9 hu p1 p41)
   let p43:=fun hu=>k149 p42 hu
   let p44:=fun hu=>k356 hu p30
   let p45:=fun hu=>k328 a0 hu
   let p46:=nn (fun hu=>k104 hu p45 p19)
   let p47:=fun hu=>k312 hu p46
   let p48:=nn (fun hu=>k53 p47 p17 hu)
   let p49:=fun hu=>k311 p48 hu
   let p50:=nn (fun hu=>k77 p44 hu p49)
   let p51:=fun hu=>k277 hu p50
   let p52:=nn (fun hu=>k41 p43 p51 hu)
   let p53:=fun hu=>k272 hu p52
   let p54:=nn (fun hu=>k40 hu p0 p53)
   let p55:=fun hu=>k274 p54 hu
   let p56:=fun hu=>k461 hu a4
   let p57:=nn (fun hu=>k107 p55 hu p56)
   let p58:=fun hu=>k364 hu p57
   let p59:=fun hu=>k269 hu p57
   let p60:=fun hu=>k265 hu p52
   let p61:=nn (fun hu=>k39 hu p59 p60)
   let p62:=fun hu=>k266 p61 hu
   let p63:=fun hu=>k390 hu
   let p64:=nn (fun hu=>k58 p62 p63 hu)
   let p65:=fun hu=>k325 p64 hu
   let p66:=nn (fun hu=>k81 hu p58 p65)
   let p67:=fun hu=>k204 hu p66
   let p68:=fun hu=>k164 p40 hu
   let p69:=fun hu=>k435 hu p68
   let p70:=fun hu=>k474 hu p67 p69
   let p71:=fun hu=>k169 hu p66
   let p72:=fun hu=>k385 hu
   let p73:=nn (fun hu=>k15 p71 p72 hu)
   let p74:=fun hu=>k168 p73 hu
   let p75:=nn (fun hu=>k61 hu p70 p74)
   let p76:=fun hu=>k225 hu p75
   let p77:=fun hu=>k133 hu p75
   let p78:=fun hu=>k383 hu
   let p79:=nn (fun hu=>k5 p77 p78 hu)
   let p80:=fun hu=>k124 hu p79
   let p81:=nn (fun hu=>k475 hu p80 p69)
   let p82:=fun hu=>k128 hu p81
   let p83:=nn (fun hu=>k4 p82 hu p80)
   let p84:=fun hu=>k126 p83 hu
   let p85:=fun hu=>k191 hu p81
   let p86:=fun hu=>k386 hu
   let p87:=nn (fun hu=>k19 p85 p86 hu)
   let p88:=fun hu=>k190 p87 hu
   k28 p76 p84 p88
  have k477:c 24 = 2 → c 45 ≠ 0 → c 57 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k272 hu a0
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k274 p2 hu
   let p4:=nn (fun hu=>k107 p3 hu a2)
   let p5:=fun hu=>k269 hu p4
   let p6:=fun hu=>k265 hu a0
   let p7:=nn (fun hu=>k39 hu p5 p6)
   let p8:=fun hu=>k266 p7 hu
   let p9:=fun hu=>k390 hu
   let p10:=fun hu=>k364 hu p4
   let p11:=nn (fun hu=>k81 a1 p10 hu)
   let p12:=fun hu=>k325 hu p11
   k58 p8 p9 p12
  have k478:c 0 = 0 → c 46 ≠ 2 → c 28 ≠ 0 → c 49 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k115 a0 hu
   let p1:=nn (fun hu=>k100 p0 hu a4)
   let p2:=fun hu=>k307 hu p1
   let p3:=nn (fun hu=>k50 a2 p2 hu)
   let p4:=fun hu=>k302 p3 hu
   let p5:=nn (fun hu=>k87 hu a3 p4)
   let p6:=fun hu=>k366 hu p5
   let p7:=fun hu=>k112 a0 hu
   let p8:=fun hu=>k305 p3 hu
   let p9:=nn (fun hu=>k94 p7 hu p8)
   let p10:=fun hu=>k370 hu p9
   k82 p6 p10 a1
  have k479:c 0 = 1 → c 56 ≠ 2 → c 21 ≠ 0 → c 29 ≠ 1 → c 54 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=nn (fun hu=>k35 a2 p0 hu)
   let p2:=nn (fun hu=>k443 a0 a2 a4 hu a5)
   let p3:=fun hu=>k139 p2 hu
   k453 p1 p3 a3 a1
  have k480:c 42 = 2 → c 56 ≠ 2 → c 29 ≠ 1 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a0
   let p1:=nn (fun hu=>k53 hu a2 p0)
   let p2:=fun hu=>k312 p1 hu
   let p3:=fun hu=>k335 hu a0
   let p4:=nn (fun hu=>k63 a3 hu p3)
   let p5:=fun hu=>k337 p4 hu
   k104 p2 p5 a1
  have k481:c 20 = 0 → c 33 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k128 hu a0
   let p1:=fun hu=>k133 hu a1
   let p2:=fun hu=>k383 hu
   let p3:=nn (fun hu=>k5 p1 p2 hu)
   let p4:=fun hu=>k124 hu p3
   let p5:=nn (fun hu=>k4 p0 hu p4)
   let p6:=fun hu=>k225 hu a1
   let p7:=fun hu=>k191 hu a0
   let p8:=fun hu=>k386 hu
   let p9:=nn (fun hu=>k19 p7 p8 hu)
   let p10:=fun hu=>k190 p9 hu
   let p11:=nn (fun hu=>k28 p6 hu p10)
   k126 p5 p11
  have k482:c 43 ≠ 2 → c 45 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k204 hu a1
   let p1:=fun hu=>k474 hu p0 a0
   let p2:=fun hu=>k169 hu a1
   let p3:=fun hu=>k385 hu
   let p4:=nn (fun hu=>k15 p2 p3 hu)
   let p5:=fun hu=>k168 p4 hu
   let p6:=nn (fun hu=>k61 hu p1 p5)
   let p7:=fun hu=>k481 hu p6
   let p8:=nn (fun hu=>k403 a0 hu p7)
   let p9:=fun hu=>k133 hu p6
   let p10:=fun hu=>k383 hu
   let p11:=nn (fun hu=>k5 p9 p10 hu)
   let p12:=fun hu=>k124 hu p11
   k434 p8 p12 p7
  have k483:c 14 = 1 → c 48 = 2 → c 48 ≠ 1 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k384 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k245 a3 hu
   let p3:=fun hu=>k239 a3 hu
   let p4:=fun hu=>k476 hu a0 a1 a3 a4
   let p5:=nn (fun hu=>k59 p3 p4 hu)
   let p6:=fun hu=>k329 p5 hu
   let p7:=fun hu=>k152 hu a0
   let p8:=fun hu=>k162 hu a4
   let p9:=nn (fun hu=>k10 hu p7 p8)
   let p10:=fun hu=>k154 p9 hu
   let p11:=fun hu=>k208 a0 hu
   let p12:=fun hu=>k380 a1 hu
   let p13:=fun hu=>k479 hu p6 p10 p11 p12 a2
   let p14:=fun hu=>k120 hu a4
   let p15:=nn (fun hu=>k2 hu p13 p14)
   let p16:=fun hu=>k211 a0 hu
   let p17:=fun hu=>k353 hu a1
   let p18:=nn (fun hu=>k72 hu p16 p17)
   let p19:=fun hu=>k297 hu p18
   let p20:=fun hu=>k214 a0 hu
   let p21:=nn (fun hu=>k478 p15 hu p19 p20 p12)
   let p22:=fun hu=>k344 hu p21
   let p23:=nn (fun hu=>k65 p2 hu p22)
   let p24:=fun hu=>k165 hu p23
   let p25:=nn (fun hu=>k14 p1 p24 hu)
   let p26:=fun hu=>k148 hu p25
   let p27:=nn (fun hu=>k9 hu p0 p26)
   let p28:=fun hu=>k149 p27 hu
   let p29:=fun hu=>k368 p21 hu
   let p30:=nn (fun hu=>k87 hu p20 p29)
   let p31:=fun hu=>k356 hu p30
   let p32:=fun hu=>k242 a3 hu
   let p33:=fun hu=>k480 hu p6 p11 p32
   let p34:=nn (fun hu=>k77 p31 hu p33)
   let p35:=fun hu=>k277 hu p34
   let p36:=fun hu=>k164 p25 hu
   let p37:=fun hu=>k435 hu p36
   let p38:=fun hu=>k482 p37 hu
   let p39:=fun hu=>k461 hu a4
   let p40:=fun hu=>k477 hu p38 p39
   k41 p28 p35 p40
  have k484:c 0 = 0 → c 49 ≠ 1 → c 29 ≠ 1 → c 46 ≠ 2 → c 48 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k380 a4 hu
   let p1:=nn (fun hu=>k478 a0 a3 hu a1 p0)
   let p2:=fun hu=>k297 p1 hu
   let p3:=fun hu=>k52 p1 hu
   let p4:=fun hu=>k109 a0 hu
   let p5:=fun hu=>k437 hu p4 a2 a5
   let p6:=fun hu=>k412 hu p3 p5 a1
   let p7:=fun hu=>k353 hu a4
   k72 p2 p6 p7
  have k485:c 45 = 0 → c 14 ≠ 1 → c 48 = 2 → c 48 ≠ 1 → c 37 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k391 hu
   let p1:=nn (fun hu=>k482 hu a0)
   let p2:=nn (fun hu=>k435 p1 hu)
   let p3:=fun hu=>k231 p2 hu
   let p4:=nn (fun hu=>k62 hu p0 p3)
   let p5:=fun hu=>k330 p4 hu
   let p6:=fun hu=>k461 hu a5
   let p7:=nn (fun hu=>k464 a0 hu p6)
   let p8:=fun hu=>k251 hu p7
   let p9:=fun hu=>k388 hu
   let p10:=nn (fun hu=>k33 p8 p9 hu)
   let p11:=fun hu=>k254 p10 hu
   let p12:=nn (fun hu=>k77 p5 hu p11)
   let p13:=fun hu=>k357 p12 hu
   let p14:=fun hu=>k310 hu p12
   let p15:=fun hu=>k381 hu
   let p16:=fun hu=>k164 hu p2
   let p17:=nn (fun hu=>k14 p15 hu p16)
   let p18:=fun hu=>k165 p17 hu
   let p19:=nn (fun hu=>k65 a4 p18 hu)
   let p20:=fun hu=>k344 p19 hu
   let p21:=fun hu=>k162 hu a5
   let p22:=fun hu=>k484 hu p13 p14 p20 a2 p21
   let p23:=fun hu=>k120 hu a5
   let p24:=nn (fun hu=>k2 p22 hu p23)
   let p25:=fun hu=>k116 p24 hu
   let p26:=fun hu=>k380 a2 hu
   let p27:=nn (fun hu=>k100 hu p25 p26)
   let p28:=fun hu=>k306 hu p27
   let p29:=fun hu=>k428 p2 hu p11 a5
   let p30:=nn (fun hu=>k479 p24 p29 hu p14 p26 a3)
   let p31:=fun hu=>k261 p30 hu
   let p32:=nn (fun hu=>k53 p31 p14 hu)
   let p33:=fun hu=>k209 hu p32
   let p34:=nn (fun hu=>k22 hu a1 p33)
   let p35:=fun hu=>k210 p34 hu
   let p36:=fun hu=>k353 hu a2
   let p37:=nn (fun hu=>k72 p35 hu p36)
   let p38:=fun hu=>k298 hu p37
   let p39:=fun hu=>k213 p34 hu
   let p40:=nn (fun hu=>k87 p39 p13 hu)
   let p41:=fun hu=>k302 hu p40
   k50 p28 p38 p41
  have k486:c 42 = 1 → c 29 ≠ 1 → c 48 = 2 → c 48 ≠ 1 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k357 a0 hu
   let p1:=fun hu=>k245 a4 hu
   let p2:=fun hu=>k381 hu
   let p3:=fun hu=>k277 hu a0
   let p4:=fun hu=>k483 hu a2 a3 a4 a5
   let p5:=fun hu=>k485 hu p4 a2 a3 p1 a5
   let p6:=fun hu=>k461 hu a5
   let p7:=fun hu=>k477 hu p5 p6
   let p8:=nn (fun hu=>k41 hu p3 p7)
   let p9:=fun hu=>k149 hu p8
   let p10:=fun hu=>k384 hu
   let p11:=nn (fun hu=>k9 p9 p10 hu)
   let p12:=fun hu=>k148 p11 hu
   let p13:=nn (fun hu=>k14 p2 hu p12)
   let p14:=fun hu=>k165 p13 hu
   let p15:=nn (fun hu=>k65 p1 p14 hu)
   let p16:=fun hu=>k344 p15 hu
   let p17:=fun hu=>k162 hu a5
   let p18:=fun hu=>k484 hu p0 a1 p16 a2 p17
   let p19:=fun hu=>k120 hu a5
   let p20:=nn (fun hu=>k2 p18 hu p19)
   let p21:=fun hu=>k116 p20 hu
   let p22:=fun hu=>k380 a2 hu
   let p23:=nn (fun hu=>k100 hu p21 p22)
   let p24:=fun hu=>k306 hu p23
   let p25:=fun hu=>k242 a4 hu
   let p26:=fun hu=>k334 hu a0
   let p27:=nn (fun hu=>k63 p25 p26 hu)
   let p28:=fun hu=>k338 p27 hu
   let p29:=nn (fun hu=>k479 p20 p28 hu a1 p22 a3)
   let p30:=fun hu=>k261 p29 hu
   let p31:=nn (fun hu=>k53 p30 a1 hu)
   let p32:=fun hu=>k209 hu p31
   let p33:=nn (fun hu=>k22 hu p4 p32)
   let p34:=fun hu=>k210 p33 hu
   let p35:=fun hu=>k353 hu a2
   let p36:=nn (fun hu=>k72 p34 hu p35)
   let p37:=fun hu=>k298 hu p36
   let p38:=fun hu=>k213 p33 hu
   let p39:=nn (fun hu=>k87 p38 p0 hu)
   let p40:=fun hu=>k302 hu p39
   k50 p24 p37 p40
  have k487:c 14 = 0 → c 28 ≠ 0 → c 51 ≠ 1 → c 39 ≠ 2 → c 15 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a3)
   let p2:=fun hu=>k298 hu p1
   let p3:=nn (fun hu=>k50 a1 p2 hu)
   let p4:=fun hu=>k305 p3 hu
   let p5:=nn (fun hu=>k94 hu a2 p4)
   let p6:=fun hu=>k213 a0 hu
   let p7:=fun hu=>k302 p3 hu
   let p8:=nn (fun hu=>k87 p6 hu p7)
   let p9:=fun hu=>k367 hu p8
   k431 p5 p9 a4 a5
  have k488:c 49 = 1 → c 28 ≠ 0 → c 51 ≠ 1 → c 15 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k301 hu a0
   let p1:=nn (fun hu=>k50 a1 p0 hu)
   let p2:=fun hu=>k367 hu a0
   let p3:=fun hu=>k431 hu p2 a3 a4
   let p4:=nn (fun hu=>k94 p3 a2 hu)
   k305 p1 p4
  have k489:c 0 = 1 → c 42 ≠ 1 → c 29 ≠ 1 → c 45 ≠ 0 → c 14 ≠ 1 → c 54 ≠ 2 → c 39 ≠ 2 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k391 hu
   let p2:=fun hu=>k116 a0 hu
   let p3:=nn (fun hu=>k100 hu p2 a5)
   let p4:=fun hu=>k306 hu p3
   let p5:=fun hu=>k113 a0 hu
   let p6:=fun hu=>k216 hu a7
   let p7:=fun hu=>k323 hu a8
   let p8:=fun hu=>k487 hu p4 p5 a6 p6 p7
   let p9:=nn (fun hu=>k22 p8 a4 hu)
   let p10:=fun hu=>k209 p9 hu
   let p11:=nn (fun hu=>k53 hu a2 p10)
   let p12:=fun hu=>k309 p11 hu
   let p13:=nn (fun hu=>k77 p12 a1 hu)
   let p14:=fun hu=>k331 hu p13
   let p15:=nn (fun hu=>k62 hu p1 p14)
   let p16:=fun hu=>k230 hu p15
   let p17:=fun hu=>k381 hu
   let p18:=fun hu=>k245 a7 hu
   let p19:=fun hu=>k488 hu p4 p5 p6 p7
   let p20:=fun hu=>k215 p9 hu
   let p21:=nn (fun hu=>k87 hu p19 p20)
   let p22:=fun hu=>k366 hu p21
   let p23:=nn (fun hu=>k469 hu p5 p22 p6 p7)
   let p24:=fun hu=>k343 hu p23
   let p25:=nn (fun hu=>k65 p18 p24 hu)
   let p26:=fun hu=>k166 hu p25
   let p27:=nn (fun hu=>k14 p17 hu p26)
   let p28:=fun hu=>k163 p27 hu
   let p29:=nn (fun hu=>k29 p16 p28 hu)
   let p30:=fun hu=>k235 p29 hu
   let p31:=nn (fun hu=>k103 hu p0 p30)
   let p32:=fun hu=>k361 hu p31
   let p33:=fun hu=>k382 hu
   let p34:=fun hu=>k233 p29 hu
   let p35:=nn (fun hu=>k64 p33 hu p34)
   let p36:=fun hu=>k339 p35 hu
   let p37:=fun hu=>k388 hu
   let p38:=fun hu=>k254 hu p13
   let p39:=nn (fun hu=>k33 hu p37 p38)
   let p40:=fun hu=>k251 p39 hu
   let p41:=fun hu=>k461 hu a8
   let p42:=fun hu=>k462 hu p40 p41
   let p43:=fun hu=>k466 hu a3 p42
   let p44:=fun hu=>k468 hu p43 p42
   k78 p32 p36 p44
  have k490:c 29 ≠ 1 → c 48 = 2 → c 48 ≠ 1 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k486 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k483 hu a1 a2 a3 a4
   let p2:=fun hu=>k245 a3 hu
   let p3:=fun hu=>k485 hu p1 a1 a2 p2 a4
   let p4:=fun hu=>k380 a1 hu
   let p5:=fun hu=>k353 hu a1
   let p6:=fun hu=>k489 hu p0 a0 p3 p1 p4 p5 a3 a4
   let p7:=fun hu=>k120 hu a4
   let p8:=nn (fun hu=>k2 hu p6 p7)
   let p9:=fun hu=>k115 p8 hu
   let p10:=nn (fun hu=>k100 p9 hu p4)
   let p11:=fun hu=>k292 hu p10
   let p12:=fun hu=>k109 p8 hu
   let p13:=fun hu=>k162 hu a4
   let p14:=fun hu=>k437 hu p12 a0 p13
   let p15:=nn (fun hu=>k22 p14 p1 hu)
   let p16:=fun hu=>k209 p15 hu
   let p17:=nn (fun hu=>k53 hu a0 p16)
   let p18:=fun hu=>k309 p17 hu
   let p19:=nn (fun hu=>k77 p18 p0 hu)
   let p20:=fun hu=>k242 a3 hu
   let p21:=nn (fun hu=>k480 p19 hu a0 p20)
   let p22:=fun hu=>k296 hu p21
   let p23:=nn (fun hu=>k46 hu p11 p22)
   let p24:=fun hu=>k139 hu p23
   let p25:=fun hu=>k239 a3 hu
   let p26:=fun hu=>k329 hu p21
   let p27:=nn (fun hu=>k59 p25 hu p26)
   let p28:=fun hu=>k143 hu p27
   let p29:=fun hu=>k147 hu a1
   k6 p24 p28 p29
  have k491:c 27 = 0 → c 56 ≠ 1 → c 4 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k139 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a2)
   let p2:=fun hu=>k143 p1 hu
   let p3:=fun hu=>k294 a0 hu
   let p4:=nn (fun hu=>k104 p3 a1 hu)
   let p5:=fun hu=>k329 hu p4
   k59 a3 p2 p5
  have k492:c 54 = 0 → c 42 ≠ 1 → c 45 ≠ 0 → c 14 ≠ 1 → c 39 ≠ 2 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k391 hu
   let p2:=fun hu=>k306 hu a0
   let p3:=fun hu=>k115 hu a0
   let p4:=fun hu=>k120 hu a6
   let p5:=nn (fun hu=>k2 p3 hu p4)
   let p6:=fun hu=>k113 p5 hu
   let p7:=fun hu=>k216 hu a5
   let p8:=fun hu=>k323 hu a6
   let p9:=fun hu=>k488 hu p2 p6 p7 p8
   let p10:=fun hu=>k487 hu p2 p6 a4 p7 p8
   let p11:=nn (fun hu=>k22 p10 a3 hu)
   let p12:=fun hu=>k215 p11 hu
   let p13:=nn (fun hu=>k87 hu p9 p12)
   let p14:=fun hu=>k356 hu p13
   let p15:=nn (fun hu=>k77 p14 a1 hu)
   let p16:=fun hu=>k331 hu p15
   let p17:=nn (fun hu=>k62 hu p1 p16)
   let p18:=fun hu=>k230 hu p17
   let p19:=fun hu=>k381 hu
   let p20:=fun hu=>k245 a5 hu
   let p21:=fun hu=>k366 hu p13
   let p22:=nn (fun hu=>k469 hu p6 p21 p7 p8)
   let p23:=fun hu=>k343 hu p22
   let p24:=nn (fun hu=>k65 p20 p23 hu)
   let p25:=fun hu=>k166 hu p24
   let p26:=nn (fun hu=>k14 p19 hu p25)
   let p27:=fun hu=>k163 p26 hu
   let p28:=nn (fun hu=>k29 p18 p27 hu)
   let p29:=fun hu=>k235 p28 hu
   let p30:=nn (fun hu=>k103 hu p0 p29)
   let p31:=fun hu=>k361 hu p30
   let p32:=fun hu=>k382 hu
   let p33:=fun hu=>k233 p28 hu
   let p34:=nn (fun hu=>k64 p32 hu p33)
   let p35:=fun hu=>k339 p34 hu
   let p36:=fun hu=>k388 hu
   let p37:=fun hu=>k254 hu p15
   let p38:=nn (fun hu=>k33 hu p36 p37)
   let p39:=fun hu=>k251 p38 hu
   let p40:=fun hu=>k461 hu a6
   let p41:=fun hu=>k462 hu p39 p40
   let p42:=fun hu=>k466 hu a2 p41
   let p43:=fun hu=>k468 hu p42 p41
   k78 p31 p35 p43
  have k493:c 48 ≠ 1 → c 48 ≠ 0 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k84 a1 a0 hu)
   let p1:=nn (fun hu=>k490 hu p0 a0 a2 a3)
   let p2:=fun hu=>k310 p1 hu
   let p3:=fun hu=>k483 hu p0 a0 a2 a3
   let p4:=fun hu=>k245 a2 hu
   let p5:=fun hu=>k485 hu p3 p0 a0 p4 a3
   let p6:=fun hu=>k353 hu p0
   let p7:=fun hu=>k492 hu p2 p5 p3 p6 a2 a3
   let p8:=fun hu=>k380 p0 hu
   let p9:=nn (fun hu=>k100 p7 hu p8)
   let p10:=fun hu=>k116 hu p9
   let p11:=fun hu=>k120 hu a3
   let p12:=nn (fun hu=>k2 hu p10 p11)
   let p13:=fun hu=>k109 p12 hu
   let p14:=fun hu=>k262 hu p1
   let p15:=fun hu=>k313 p1 hu
   let p16:=fun hu=>k147 hu p0
   let p17:=fun hu=>k239 a2 hu
   let p18:=fun hu=>k491 hu p15 p16 p17
   let p19:=fun hu=>k292 hu p9
   let p20:=nn (fun hu=>k46 p18 p19 hu)
   let p21:=fun hu=>k260 hu p20
   k35 p13 p14 p21
  have k494:c 39 = 0 → c 28 ≠ 2 → c 29 = 1 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k310 a2 hu
   let p1:=fun hu=>k297 hu a0
   let p2:=nn (fun hu=>k50 p1 hu a1)
   let p3:=fun hu=>k301 p2 hu
   let p4:=fun hu=>k470 hu p3 a1 a3 a4
   let p5:=nn (fun hu=>k77 hu p0 p4)
   let p6:=fun hu=>k210 hu a0
   let p7:=fun hu=>k208 hu a2
   let p8:=nn (fun hu=>k22 p6 p7 hu)
   let p9:=fun hu=>k215 p8 hu
   let p10:=nn (fun hu=>k87 hu p3 p9)
   k356 p5 p10
  have k495:c 39 = 2 → c 14 ≠ 1 → c 25 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k212 hu a0
   let p1:=nn (fun hu=>k22 hu a1 p0)
   let p2:=fun hu=>k151 hu p1
   let p3:=fun hu=>k284 hu a0
   let p4:=nn (fun hu=>k42 a2 hu p3)
   let p5:=fun hu=>k158 hu p4
   k10 p2 p5 a3
  have k496:c 29 = 1 → c 25 ≠ 0 → c 48 = 1 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k379 a2 hu
   let p1:=fun hu=>k352 hu a2
   let p2:=fun hu=>k208 hu a0
   let p3:=fun hu=>k162 hu a4
   let p4:=fun hu=>k495 hu p2 a1 p3
   let p5:=nn (fun hu=>k72 hu p1 p4)
   let p6:=nn (fun hu=>k494 p5 hu a0 a3 a4)
   let p7:=fun hu=>k308 p6 hu
   let p8:=nn (fun hu=>k100 hu p0 p7)
   let p9:=fun hu=>k310 a0 hu
   let p10:=nn (fun hu=>k492 p8 p9 hu p2 p4 a3 a4)
   let p11:=fun hu=>k461 hu a4
   let p12:=nn (fun hu=>k464 p10 hu p11)
   let p13:=fun hu=>k251 hu p12
   let p14:=fun hu=>k388 hu
   let p15:=nn (fun hu=>k33 p13 p14 hu)
   let p16:=fun hu=>k297 hu p5
   let p17:=fun hu=>k115 hu p8
   let p18:=fun hu=>k120 hu a4
   let p19:=nn (fun hu=>k2 p17 hu p18)
   let p20:=fun hu=>k113 p19 hu
   let p21:=fun hu=>k216 hu a3
   let p22:=fun hu=>k323 hu a4
   let p23:=fun hu=>k488 hu p16 p20 p21 p22
   let p24:=fun hu=>k210 hu p5
   let p25:=nn (fun hu=>k22 p24 p2 hu)
   let p26:=fun hu=>k215 p25 hu
   let p27:=nn (fun hu=>k87 hu p23 p26)
   let p28:=fun hu=>k356 hu p27
   let p29:=nn (fun hu=>k77 p28 p9 hu)
   k254 p15 p29
  have k497:c 42 ≠ 1 → c 42 ≠ 0 → c 14 ≠ 1 → c 28 ≠ 0 → c 39 ≠ 2 → c 54 ≠ 1 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k388 hu
   let p1:=nn (fun hu=>k77 a1 a0 hu)
   let p2:=fun hu=>k254 hu p1
   let p3:=nn (fun hu=>k33 hu p0 p2)
   let p4:=fun hu=>k251 p3 hu
   let p5:=fun hu=>k405 p1 hu
   let p6:=fun hu=>k464 hu p4 p5
   let p7:=fun hu=>k492 hu a0 p6 a2 a4 a6 a7
   let p8:=nn (fun hu=>k100 p7 a5 hu)
   let p9:=fun hu=>k308 hu p8
   let p10:=nn (fun hu=>k50 a3 hu p9)
   let p11:=nn (fun hu=>k470 p1 hu p9 a6 a7)
   k301 p10 p11
  have k498:c 14 ≠ 1 → c 39 ≠ 2 → c 29 ≠ 1 → c 48 = 1 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k352 hu a3
   let p1:=nn (fun hu=>k72 hu p0 a1)
   let p2:=fun hu=>k210 hu p1
   let p3:=nn (fun hu=>k22 p2 a0 hu)
   let p4:=fun hu=>k209 p3 hu
   let p5:=nn (fun hu=>k53 hu a2 p4)
   let p6:=fun hu=>k261 hu p5
   let p7:=fun hu=>k146 hu a3
   let p8:=fun hu=>k239 a4 hu
   let p9:=fun hu=>k312 p5 hu
   let p10:=fun hu=>k242 a4 hu
   let p11:=fun hu=>k309 p5 hu
   let p12:=fun hu=>k297 hu p1
   let p13:=fun hu=>k379 a3 hu
   let p14:=nn (fun hu=>k497 hu p11 a0 p12 a1 p13 a4 a5)
   let p15:=fun hu=>k334 hu p14
   let p16:=nn (fun hu=>k63 p10 p15 hu)
   let p17:=fun hu=>k338 p16 hu
   let p18:=nn (fun hu=>k104 p9 hu p17)
   let p19:=fun hu=>k328 hu p18
   let p20:=nn (fun hu=>k59 p8 p19 hu)
   let p21:=fun hu=>k144 hu p20
   let p22:=nn (fun hu=>k6 hu p7 p21)
   let p23:=fun hu=>k139 p22 hu
   let p24:=fun hu=>k453 hu p23 a2 p17
   let p25:=nn (fun hu=>k35 p6 hu p24)
   let p26:=fun hu=>k110 hu p25
   let p27:=fun hu=>k120 hu a5
   let p28:=nn (fun hu=>k2 hu p26 p27)
   let p29:=fun hu=>k295 hu p18
   let p30:=nn (fun hu=>k46 p23 p29 hu)
   let p31:=fun hu=>k293 p30 hu
   let p32:=nn (fun hu=>k100 hu p13 p31)
   k115 p28 p32
  have k499:c 54 = 0 → c 56 ≠ 2 → c 21 ≠ 0 → c 29 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k115 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a4)
   let p2:=fun hu=>k291 hu a0
   let p3:=fun hu=>k453 hu p2 a3 a1
   let p4:=nn (fun hu=>k35 a2 hu p3)
   k110 p1 p4
  have k500:c 56 ≠ 2 → c 21 ≠ 0 → c 29 ≠ 1 → c 48 = 1 → c 32 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k499 hu a0 a1 a2 a5
   let p1:=fun hu=>k379 a3 hu
   let p2:=nn (fun hu=>k100 p0 p1 hu)
   let p3:=fun hu=>k293 hu p2
   let p4:=nn (fun hu=>k471 a0 hu a2 p3 a1)
   let p5:=fun hu=>k295 hu p4
   let p6:=nn (fun hu=>k46 hu p5 p3)
   let p7:=fun hu=>k139 hu p6
   let p8:=fun hu=>k146 hu a3
   let p9:=fun hu=>k328 hu p4
   let p10:=nn (fun hu=>k59 a4 p9 hu)
   let p11:=fun hu=>k144 hu p10
   k6 p7 p8 p11
  have k501:c 14 = 1 → c 29 ≠ 1 → c 48 = 1 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k152 hu a0
   let p1:=fun hu=>k162 hu a4
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k154 p2 hu
   let p4:=fun hu=>k239 a3 hu
   let p5:=fun hu=>k120 hu a4
   let p6:=nn (fun hu=>k500 hu p3 a1 a2 p4 p5)
   let p7:=fun hu=>k314 hu p6
   let p8:=nn (fun hu=>k53 hu a1 p7)
   let p9:=fun hu=>k309 p8 hu
   let p10:=fun hu=>k242 a3 hu
   let p11:=fun hu=>k338 hu p6
   let p12:=nn (fun hu=>k63 p10 hu p11)
   let p13:=fun hu=>k334 p12 hu
   let p14:=nn (fun hu=>k77 p9 p13 hu)
   let p15:=fun hu=>k214 a0 hu
   let p16:=nn (fun hu=>k470 p14 p15 hu a3 a4)
   let p17:=fun hu=>k308 p16 hu
   let p18:=nn (fun hu=>k473 p6 hu a0 p17 a3 a4)
   let p19:=fun hu=>k379 a2 hu
   let p20:=nn (fun hu=>k100 hu p19 p17)
   k291 p18 p20
  have k502:c 25 ≠ 0 → c 48 = 1 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k496 hu a0 a1 a2 a3
   let p1:=fun hu=>k501 hu p0 a1 a2 a3
   let p2:=fun hu=>k162 hu a3
   let p3:=fun hu=>k495 hu p1 a0 p2
   k498 p1 p3 p0 a1 a2 a3
  have k503:c 50 ≠ 1 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k472 hu a0 a1 a2
   let p1:=nn (fun hu=>k493 hu p0 a1 a2)
   let p2:=nn (fun hu=>k502 hu p1 a1 a2)
   let p3:=fun hu=>k285 p2 hu
   let p4:=fun hu=>k172 hu a1
   let p5:=fun hu=>k43 p2 hu
   let p6:=fun hu=>k350 hu a2
   let p7:=fun hu=>k430 hu p4 p5 p6
   k90 p3 a0 p7
  have k504:c 21 = 0 → c 27 ≠ 1 → c 4 ≠ 0 → c 48 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k258 a0 hu
   let p1:=nn (fun hu=>k46 p0 a1 hu)
   let p2:=fun hu=>k109 hu a0
   let p3:=nn (fun hu=>k2 p2 hu a4)
   let p4:=fun hu=>k116 p3 hu
   k449 p1 a2 a3 p4
  have k505:c 29 ≠ 1 → c 25 = 0 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k384 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k245 a2 hu
   let p3:=nn (fun hu=>k503 hu a2 a3)
   let p4:=fun hu=>k376 hu p3
   let p5:=nn (fun hu=>k493 p4 hu a2 a3)
   let p6:=fun hu=>k145 hu p5
   let p7:=fun hu=>k172 hu a2
   let p8:=fun hu=>k43 a1 hu
   let p9:=fun hu=>k350 hu a3
   let p10:=fun hu=>k430 hu p7 p8 p9
   let p11:=fun hu=>k236 a2 hu
   let p12:=fun hu=>k432 hu p10 p11 p4
   let p13:=nn (fun hu=>k6 p6 hu p12)
   let p14:=fun hu=>k140 p13 hu
   let p15:=fun hu=>k490 a0 hu p4 a2 a3
   let p16:=fun hu=>k120 hu a3
   let p17:=fun hu=>k504 hu p14 p6 p15 p16
   let p18:=fun hu=>k162 hu a3
   let p19:=fun hu=>k437 hu p17 a0 p18
   let p20:=nn (fun hu=>k407 a1 hu p19 p18)
   let p21:=fun hu=>k157 hu a1
   let p22:=nn (fun hu=>k10 p21 hu p18)
   let p23:=fun hu=>k155 p22 hu
   let p24:=nn (fun hu=>k35 p17 p23 hu)
   let p25:=fun hu=>k263 p24 hu
   let p26:=nn (fun hu=>k53 hu a0 p25)
   let p27:=fun hu=>k309 p26 hu
   let p28:=fun hu=>k239 a2 hu
   let p29:=fun hu=>k143 p13 hu
   let p30:=nn (fun hu=>k59 p28 p29 hu)
   let p31:=fun hu=>k329 p30 hu
   let p32:=fun hu=>k242 a2 hu
   let p33:=fun hu=>k480 hu p31 a0 p32
   let p34:=nn (fun hu=>k77 p27 hu p33)
   let p35:=fun hu=>k357 p34 hu
   let p36:=nn (fun hu=>k412 p20 hu p19 p35)
   let p37:=fun hu=>k308 p36 hu
   let p38:=fun hu=>k443 hu p17 p37 p6 p4
   let p39:=nn (fun hu=>k2 hu p38 p16)
   let p40:=fun hu=>k52 hu p36
   let p41:=nn (fun hu=>k478 p39 hu p40 p35 p37)
   let p42:=fun hu=>k344 hu p41
   let p43:=nn (fun hu=>k65 p2 hu p42)
   let p44:=fun hu=>k165 hu p43
   let p45:=nn (fun hu=>k14 p1 p44 hu)
   let p46:=fun hu=>k148 hu p45
   let p47:=nn (fun hu=>k9 hu p0 p46)
   let p48:=fun hu=>k149 p47 hu
   let p49:=fun hu=>k277 hu p34
   let p50:=fun hu=>k164 p45 hu
   let p51:=fun hu=>k435 hu p50
   let p52:=fun hu=>k482 p51 hu
   let p53:=fun hu=>k461 hu a3
   let p54:=fun hu=>k477 hu p52 p53
   k41 p48 p49 p54
  have k506:c 25 = 0 → c 18 = 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k503 hu a1 a2)
   let p1:=fun hu=>k376 hu p0
   let p2:=nn (fun hu=>k493 p1 hu a1 a2)
   let p3:=fun hu=>k145 hu p2
   let p4:=fun hu=>k172 hu a1
   let p5:=fun hu=>k43 a0 hu
   let p6:=fun hu=>k350 hu a2
   let p7:=fun hu=>k430 hu p4 p5 p6
   let p8:=fun hu=>k236 a1 hu
   let p9:=fun hu=>k432 hu p7 p8 p1
   let p10:=nn (fun hu=>k6 p3 hu p9)
   let p11:=fun hu=>k140 p10 hu
   let p12:=fun hu=>k85 p2 hu
   let p13:=fun hu=>k120 hu a2
   let p14:=fun hu=>k504 hu p11 p3 p12 p13
   let p15:=fun hu=>k157 hu a0
   let p16:=fun hu=>k162 hu a2
   let p17:=nn (fun hu=>k10 p15 hu p16)
   let p18:=fun hu=>k155 p17 hu
   let p19:=nn (fun hu=>k35 p14 p18 hu)
   let p20:=nn (fun hu=>k505 hu a0 a1 a2)
   let p21:=fun hu=>k313 p20 hu
   let p22:=fun hu=>k239 a1 hu
   let p23:=fun hu=>k491 hu p21 p9 p22
   let p24:=nn (fun hu=>k46 p23 p11 hu)
   k260 p19 p24
  have k507:c 29 = 1 → c 21 ≠ 0 → c 27 ≠ 1 → c 4 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k262 hu a0
   let p1:=nn (fun hu=>k35 a1 p0 hu)
   let p2:=fun hu=>k313 a0 hu
   let p3:=fun hu=>k491 hu p2 a3 a4
   let p4:=nn (fun hu=>k46 p3 a2 hu)
   k260 p1 p4
  have k508:c 18 = 0 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k384 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k245 a0 hu
   let p3:=nn (fun hu=>k503 hu a0 a1)
   let p4:=fun hu=>k376 hu p3
   let p5:=nn (fun hu=>k493 p4 hu a0 a1)
   let p6:=fun hu=>k145 hu p5
   let p7:=fun hu=>k93 p3 hu
   let p8:=fun hu=>k236 a0 hu
   let p9:=fun hu=>k432 hu p7 p8 p4
   let p10:=nn (fun hu=>k6 p6 hu p9)
   let p11:=fun hu=>k140 p10 hu
   let p12:=fun hu=>k85 p5 hu
   let p13:=fun hu=>k120 hu a1
   let p14:=fun hu=>k504 hu p11 p6 p12 p13
   let p15:=fun hu=>k351 hu p5
   let p16:=fun hu=>k506 hu a0 a1
   let p17:=fun hu=>k286 hu p3
   let p18:=nn (fun hu=>k42 p16 p17 hu)
   let p19:=fun hu=>k284 p18 hu
   let p20:=nn (fun hu=>k72 p15 hu p19)
   let p21:=fun hu=>k239 a0 hu
   let p22:=fun hu=>k507 hu p14 p11 p9 p21
   let p23:=fun hu=>k162 hu a1
   let p24:=fun hu=>k437 hu p14 p22 p23
   let p25:=fun hu=>k211 hu p20
   let p26:=nn (fun hu=>k22 p24 p25 hu)
   let p27:=fun hu=>k209 p26 hu
   let p28:=nn (fun hu=>k53 hu p22 p27)
   let p29:=fun hu=>k309 p28 hu
   let p30:=fun hu=>k143 p10 hu
   let p31:=nn (fun hu=>k59 p21 p30 hu)
   let p32:=fun hu=>k329 p31 hu
   let p33:=fun hu=>k242 a0 hu
   let p34:=fun hu=>k480 hu p32 p22 p33
   let p35:=nn (fun hu=>k77 p29 hu p34)
   let p36:=fun hu=>k357 p35 hu
   let p37:=nn (fun hu=>k412 p20 hu p24 p36)
   let p38:=fun hu=>k308 p37 hu
   let p39:=fun hu=>k443 hu p14 p38 p6 p4
   let p40:=nn (fun hu=>k2 hu p39 p13)
   let p41:=fun hu=>k52 hu p37
   let p42:=nn (fun hu=>k478 p40 hu p41 p36 p38)
   let p43:=fun hu=>k344 hu p42
   let p44:=nn (fun hu=>k65 p2 hu p43)
   let p45:=fun hu=>k165 hu p44
   let p46:=nn (fun hu=>k14 p1 p45 hu)
   let p47:=fun hu=>k148 hu p46
   let p48:=nn (fun hu=>k9 hu p0 p47)
   let p49:=fun hu=>k149 p48 hu
   let p50:=fun hu=>k277 hu p35
   let p51:=fun hu=>k164 p46 hu
   let p52:=fun hu=>k435 hu p51
   let p53:=fun hu=>k482 p52 hu
   let p54:=fun hu=>k461 hu a1
   let p55:=fun hu=>k477 hu p53 p54
   k41 p49 p50 p55
  have k509:c 49 ≠ 1 → c 51 ≠ 0 → c 39 = 1 → c 9 ≠ 1 → c 14 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k412 a2 hu a4 a0)
   let p1:=fun hu=>k305 p0 hu
   let p2:=nn (fun hu=>k94 a1 hu p1)
   let p3:=fun hu=>k211 hu a2
   let p4:=nn (fun hu=>k22 a4 p3 hu)
   let p5:=fun hu=>k215 p4 hu
   let p6:=nn (fun hu=>k87 hu a0 p5)
   let p7:=fun hu=>k366 hu p6
   let p8:=fun hu=>k508 hu a5
   k441 p2 p7 a3 p8 a5
  have k510:c 17 = 2 → c 43 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k235 a0 hu
   let p2:=nn (fun hu=>k103 hu p0 p1)
   let p3:=fun hu=>k361 hu p2
   let p4:=fun hu=>k382 hu
   let p5:=fun hu=>k233 a0 hu
   let p6:=nn (fun hu=>k64 p4 hu p5)
   let p7:=fun hu=>k339 p6 hu
   k78 p3 p7 a1
  have k511:c 51 ≠ 0 → c 42 ≠ 0 → c 39 = 1 → c 18 = 1 → c 14 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k246 a3 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k391 hu
   let p3:=fun hu=>k173 hu a3
   let p4:=nn (fun hu=>k509 hu a0 a2 p3 a4 a5)
   let p5:=fun hu=>k357 hu p4
   let p6:=nn (fun hu=>k77 a1 p5 hu)
   let p7:=fun hu=>k331 hu p6
   let p8:=nn (fun hu=>k62 hu p2 p7)
   let p9:=fun hu=>k230 hu p8
   let p10:=fun hu=>k388 hu
   let p11:=fun hu=>k254 hu p6
   let p12:=nn (fun hu=>k33 hu p10 p11)
   let p13:=fun hu=>k251 p12 hu
   let p14:=fun hu=>k461 hu a5
   let p15:=fun hu=>k464 hu p13 p14
   let p16:=fun hu=>k462 hu p13 p14
   let p17:=fun hu=>k466 hu p15 p16
   let p18:=fun hu=>k468 hu p17 p16
   let p19:=fun hu=>k510 hu p18
   let p20:=nn (fun hu=>k29 p9 hu p19)
   let p21:=fun hu=>k163 hu p20
   let p22:=nn (fun hu=>k14 p1 p21 hu)
   let p23:=fun hu=>k166 p22 hu
   let p24:=nn (fun hu=>k65 hu p0 p23)
   let p25:=fun hu=>k342 p24 hu
   let p26:=fun hu=>k367 hu p4
   let p27:=nn (fun hu=>k82 p25 p26 hu)
   let p28:=fun hu=>k31 hu a3
   let p29:=fun hu=>k441 hu p25 p3 p28 a5
   let p30:=nn (fun hu=>k94 a0 p29 hu)
   k371 p27 p30
  have k512:c 39 = 1 → c 32 = 2 → c 48 ≠ 1 → c 21 ≠ 0 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k162 hu a5
   let p1:=fun hu=>k437 hu a3 a4 p0
   let p2:=fun hu=>k211 hu a0
   let p3:=nn (fun hu=>k22 p1 p2 hu)
   let p4:=fun hu=>k209 p3 hu
   let p5:=nn (fun hu=>k53 hu a4 p4)
   let p6:=fun hu=>k309 p5 hu
   let p7:=fun hu=>k508 hu a5
   let p8:=fun hu=>k241 hu a1
   let p9:=nn (fun hu=>k30 p7 hu p8)
   let p10:=nn (fun hu=>k511 hu p6 a0 p9 p1 a5)
   let p11:=fun hu=>k112 hu p10
   let p12:=fun hu=>k120 hu a5
   let p13:=nn (fun hu=>k2 p11 hu p12)
   let p14:=fun hu=>k329 a1 hu
   let p15:=fun hu=>k303 hu p10
   let p16:=fun hu=>k298 hu a0
   let p17:=nn (fun hu=>k50 p15 p16 hu)
   let p18:=fun hu=>k308 p17 hu
   k479 p13 p14 a3 a4 p18 a2
  have k513:c 48 ≠ 2 → c 25 ≠ 0 → c 39 ≠ 1 → c 18 = 1 → c 4 ≠ 0 → c 48 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k84 hu a5 a0)
   let p1:=fun hu=>k351 hu p0
   let p2:=nn (fun hu=>k72 p1 a2 hu)
   let p3:=fun hu=>k284 hu p2
   let p4:=nn (fun hu=>k42 a1 hu p3)
   let p5:=fun hu=>k286 p4 hu
   let p6:=nn (fun hu=>k459 a3 hu p5 a0 a4)
   let p7:=fun hu=>k280 p4 hu
   let p8:=nn (fun hu=>k68 hu p7 a6)
   k175 p6 p8
  have k514:c 4 ≠ 0 → c 48 ≠ 1 → c 4 ≠ 2 → c 32 ≠ 0 → c 21 ≠ 0 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k162 hu a6
   let p2:=fun hu=>k437 hu a4 a5 p1
   let p3:=nn (fun hu=>k6 a0 hu a2)
   let p4:=fun hu=>k143 p3 hu
   let p5:=nn (fun hu=>k59 a3 p4 hu)
   let p6:=fun hu=>k512 hu p5 a1 a4 a5 a6
   let p7:=fun hu=>k407 hu p6 p2 p1
   let p8:=fun hu=>k508 hu a6
   let p9:=fun hu=>k241 hu p5
   let p10:=nn (fun hu=>k30 p8 hu p9)
   let p11:=fun hu=>k350 hu a6
   let p12:=nn (fun hu=>k513 hu p7 p6 p10 a0 a1 p11)
   let p13:=fun hu=>k380 p12 hu
   let p14:=fun hu=>k443 hu a4 p13 a0 a1
   let p15:=fun hu=>k120 hu a6
   let p16:=nn (fun hu=>k2 hu p14 p15)
   let p17:=fun hu=>k112 p16 hu
   let p18:=fun hu=>k353 hu p12
   let p19:=nn (fun hu=>k72 hu p6 p18)
   let p20:=fun hu=>k297 hu p19
   let p21:=fun hu=>k329 p5 hu
   let p22:=fun hu=>k499 hu p21 a4 a5 p15
   let p23:=nn (fun hu=>k100 p22 hu p13)
   let p24:=fun hu=>k307 hu p23
   let p25:=nn (fun hu=>k50 p20 p24 hu)
   let p26:=fun hu=>k305 p25 hu
   let p27:=nn (fun hu=>k94 p17 hu p26)
   let p28:=fun hu=>k173 hu p10
   let p29:=nn (fun hu=>k441 p27 hu p28 p8 a6)
   let p30:=fun hu=>k83 p29 hu
   let p31:=nn (fun hu=>k478 p16 p30 p20 hu p13)
   let p32:=fun hu=>k214 hu p31
   let p33:=nn (fun hu=>k22 p2 p32 hu)
   let p34:=fun hu=>k209 p33 hu
   let p35:=nn (fun hu=>k53 hu a5 p34)
   let p36:=fun hu=>k309 p35 hu
   let p37:=fun hu=>k357 hu p31
   let p38:=nn (fun hu=>k77 p36 p37 hu)
   let p39:=fun hu=>k331 hu p38
   let p40:=nn (fun hu=>k62 hu p0 p39)
   let p41:=fun hu=>k230 hu p40
   let p42:=fun hu=>k381 hu
   let p43:=fun hu=>k342 hu p29
   let p44:=fun hu=>k246 p10 hu
   let p45:=nn (fun hu=>k65 p43 p44 hu)
   let p46:=fun hu=>k166 hu p45
   let p47:=nn (fun hu=>k14 p42 hu p46)
   let p48:=fun hu=>k163 p47 hu
   let p49:=fun hu=>k485 hu p32 p12 a1 p43 a6
   let p50:=fun hu=>k388 hu
   let p51:=fun hu=>k254 hu p38
   let p52:=nn (fun hu=>k33 hu p50 p51)
   let p53:=fun hu=>k251 p52 hu
   let p54:=fun hu=>k461 hu a6
   let p55:=fun hu=>k462 hu p53 p54
   let p56:=fun hu=>k466 hu p49 p55
   let p57:=fun hu=>k468 hu p56 p55
   let p58:=fun hu=>k510 hu p57
   k29 p41 p48 p58
  have k515:c 18 = 1 → c 51 = 1 → c 0 = 0 → c 48 = 2 → c 48 ≠ 1 → c 14 ≠ 0 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k173 hu a0
   let p2:=fun hu=>k31 hu a0
   let p3:=nn (fun hu=>k441 a1 hu p1 p2 a7)
   let p4:=fun hu=>k83 p3 hu
   let p5:=fun hu=>k162 hu a7
   let p6:=nn (fun hu=>k484 a2 hu a6 p4 a3 p5)
   let p7:=fun hu=>k214 hu p6
   let p8:=nn (fun hu=>k22 a5 p7 hu)
   let p9:=fun hu=>k209 p8 hu
   let p10:=nn (fun hu=>k53 hu a6 p9)
   let p11:=fun hu=>k309 p10 hu
   let p12:=fun hu=>k357 hu p6
   let p13:=nn (fun hu=>k77 p11 p12 hu)
   let p14:=fun hu=>k331 hu p13
   let p15:=nn (fun hu=>k62 hu p0 p14)
   let p16:=fun hu=>k230 hu p15
   let p17:=fun hu=>k381 hu
   let p18:=fun hu=>k342 hu p3
   let p19:=fun hu=>k246 a0 hu
   let p20:=nn (fun hu=>k65 p18 p19 hu)
   let p21:=fun hu=>k166 hu p20
   let p22:=nn (fun hu=>k14 p17 hu p21)
   let p23:=fun hu=>k163 p22 hu
   let p24:=fun hu=>k485 hu p7 a3 a4 p18 a7
   let p25:=fun hu=>k388 hu
   let p26:=fun hu=>k254 hu p13
   let p27:=nn (fun hu=>k33 hu p25 p26)
   let p28:=fun hu=>k251 p27 hu
   let p29:=fun hu=>k461 hu a7
   let p30:=fun hu=>k462 hu p28 p29
   let p31:=fun hu=>k466 hu p24 p30
   let p32:=fun hu=>k468 hu p31 p30
   let p33:=fun hu=>k510 hu p32
   k29 p16 p23 p33
  have k516:c 28 = 2 → c 0 = 0 → c 56 ≠ 2 → c 48 = 2 → c 48 ≠ 1 → c 32 ≠ 0 → c 14 ≠ 0 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k508 hu a8
   let p1:=fun hu=>k112 a1 hu
   let p2:=fun hu=>k305 a0 hu
   let p3:=nn (fun hu=>k94 p1 hu p2)
   let p4:=fun hu=>k515 hu p3 a1 a3 a4 a6 a7 a8
   let p5:=nn (fun hu=>k30 p0 p4 hu)
   let p6:=fun hu=>k241 p5 hu
   let p7:=nn (fun hu=>k59 a5 hu p6)
   let p8:=fun hu=>k328 p7 hu
   let p9:=nn (fun hu=>k104 hu p8 a2)
   let p10:=fun hu=>k336 hu p9
   let p11:=fun hu=>k244 p5 hu
   let p12:=nn (fun hu=>k63 p10 hu p11)
   let p13:=fun hu=>k334 p12 hu
   let p14:=fun hu=>k480 hu a2 a7 p10
   let p15:=nn (fun hu=>k77 hu p13 p14)
   let p16:=fun hu=>k356 p15 hu
   let p17:=fun hu=>k312 hu p9
   let p18:=nn (fun hu=>k53 p17 a7 hu)
   let p19:=fun hu=>k209 hu p18
   let p20:=nn (fun hu=>k22 a6 hu p19)
   let p21:=fun hu=>k214 p20 hu
   let p22:=fun hu=>k302 a0 hu
   k87 p16 p21 p22
  have k517:c 48 ≠ 1 → c 4 ≠ 2 → c 32 ≠ 0 → c 27 ≠ 1 → c 21 ≠ 0 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k162 hu a6
   let p1:=fun hu=>k437 hu a4 a5 p0
   let p2:=nn (fun hu=>k514 hu a0 a1 a2 a4 a5 a6)
   let p3:=fun hu=>k139 p2 hu
   let p4:=nn (fun hu=>k46 p3 a3 hu)
   let p5:=fun hu=>k296 p4 hu
   let p6:=fun hu=>k120 hu a6
   let p7:=fun hu=>k499 hu p5 a4 a5 p6
   let p8:=fun hu=>k293 p4 hu
   let p9:=nn (fun hu=>k100 p7 hu p8)
   let p10:=fun hu=>k307 hu p9
   let p11:=fun hu=>k479 hu p5 a4 a5 p8 a0
   let p12:=nn (fun hu=>k2 hu p11 p6)
   let p13:=fun hu=>k145 p2 hu
   let p14:=nn (fun hu=>k84 p13 a0 hu)
   let p15:=fun hu=>k516 hu p12 p5 p14 a0 a2 p1 a5 a6
   let p16:=nn (fun hu=>k50 hu p10 p15)
   let p17:=fun hu=>k297 p16 hu
   let p18:=fun hu=>k353 hu p14
   let p19:=nn (fun hu=>k72 p17 hu p18)
   let p20:=fun hu=>k211 hu p19
   let p21:=nn (fun hu=>k22 p1 p20 hu)
   let p22:=fun hu=>k209 p21 hu
   let p23:=nn (fun hu=>k53 hu a5 p22)
   let p24:=fun hu=>k512 p19 hu a0 a4 a5 a6
   let p25:=nn (fun hu=>k59 a2 hu p24)
   let p26:=fun hu=>k328 p25 hu
   let p27:=nn (fun hu=>k104 hu p26 p5)
   k312 p23 p27
  have k518:c 4 ≠ 2 → c 32 ≠ 0 → c 27 ≠ 1 → c 21 ≠ 0 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k517 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k146 hu p0
   let p2:=nn (fun hu=>k6 hu p1 a0)
   let p3:=fun hu=>k139 p2 hu
   let p4:=fun hu=>k120 hu a5
   let p5:=nn (fun hu=>k500 hu a3 a4 p0 a1 p4)
   let p6:=fun hu=>k296 hu p5
   k46 p3 a2 p6
  have k519:c 14 ≠ 1 → c 46 ≠ 1 → c 15 ≠ 0 → c 28 ≠ 2 → c 39 ≠ 1 → c 14 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k22 a5 a0 hu)
   let p1:=fun hu=>k212 p0 hu
   let p2:=nn (fun hu=>k72 hu a4 p1)
   let p3:=fun hu=>k297 hu p2
   let p4:=nn (fun hu=>k50 p3 hu a3)
   let p5:=fun hu=>k304 p4 hu
   let p6:=fun hu=>k323 hu a6
   let p7:=nn (fun hu=>k469 a1 p5 hu a2 p6)
   let p8:=fun hu=>k301 p4 hu
   let p9:=fun hu=>k215 p0 hu
   let p10:=nn (fun hu=>k87 hu p8 p9)
   k366 p7 p10
  have k520:c 48 = 1 → c 42 ≠ 0 → c 56 = 2 → c 18 = 2 → c 54 ≠ 0 → c 14 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k376 a0 hu
   let p1:=fun hu=>k352 hu a0
   let p2:=fun hu=>k162 hu a6
   let p3:=fun hu=>k407 hu p1 a5 p2
   let p4:=fun hu=>k350 hu a6
   let p5:=nn (fun hu=>k414 a3 p0 hu p3 p4)
   let p6:=fun hu=>k32 hu a3
   let p7:=fun hu=>k323 hu a6
   let p8:=nn (fun hu=>k406 p5 hu p6 p7)
   let p9:=fun hu=>k223 p8 hu
   let p10:=fun hu=>k26 hu p8
   let p11:=fun hu=>k379 a0 hu
   let p12:=nn (fun hu=>k100 a4 p11 hu)
   let p13:=fun hu=>k308 hu p12
   let p14:=nn (fun hu=>k519 hu p9 p10 p13 p1 a5 a6)
   let p15:=fun hu=>k214 p14 hu
   let p16:=fun hu=>k384 hu
   let p17:=fun hu=>k381 hu
   let p18:=nn (fun hu=>k458 p5 p6 p13 p15 hu p7)
   let p19:=fun hu=>k165 hu p18
   let p20:=nn (fun hu=>k14 p17 p19 hu)
   let p21:=fun hu=>k148 hu p20
   let p22:=nn (fun hu=>k9 hu p16 p21)
   let p23:=fun hu=>k149 p22 hu
   let p24:=fun hu=>k416 p12 a5 p15 p6 hu a2 a6
   let p25:=fun hu=>k435 hu p24
   let p26:=fun hu=>k482 p25 hu
   let p27:=fun hu=>k461 hu a6
   let p28:=fun hu=>k477 hu p26 p27
   let p29:=nn (fun hu=>k41 p23 hu p28)
   let p30:=fun hu=>k277 p29 hu
   let p31:=nn (fun hu=>k77 a1 p30 hu)
   let p32:=fun hu=>k358 p31 hu
   let p33:=nn (fun hu=>k87 hu p15 p32)
   let p34:=fun hu=>k300 hu p33
   let p35:=nn (fun hu=>k50 p34 hu p13)
   let p36:=fun hu=>k366 hu p33
   let p37:=nn (fun hu=>k469 p9 hu p36 p10 p7)
   k304 p35 p37
  have k521:c 14 = 1 → c 39 ≠ 0 → c 42 ≠ 0 → c 18 = 2 → c 14 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k214 a0 hu
   let p1:=fun hu=>k384 hu
   let p2:=fun hu=>k381 hu
   let p3:=fun hu=>k211 a0 hu
   let p4:=fun hu=>k162 hu a5
   let p5:=fun hu=>k407 hu p3 a4 p4
   let p6:=nn (fun hu=>k72 a1 p3 hu)
   let p7:=fun hu=>k284 hu p6
   let p8:=nn (fun hu=>k42 p5 hu p7)
   let p9:=fun hu=>k286 p8 hu
   let p10:=fun hu=>k350 hu a5
   let p11:=nn (fun hu=>k414 a3 p9 hu p5 p10)
   let p12:=fun hu=>k32 hu a3
   let p13:=fun hu=>k299 hu p6
   let p14:=fun hu=>k323 hu a5
   let p15:=nn (fun hu=>k458 p11 p12 p13 p0 hu p14)
   let p16:=fun hu=>k165 hu p15
   let p17:=nn (fun hu=>k14 p2 p16 hu)
   let p18:=fun hu=>k148 hu p17
   let p19:=nn (fun hu=>k9 hu p1 p18)
   let p20:=fun hu=>k149 p19 hu
   let p21:=fun hu=>k164 p17 hu
   let p22:=fun hu=>k435 hu p21
   let p23:=fun hu=>k482 p22 hu
   let p24:=fun hu=>k461 hu a5
   let p25:=fun hu=>k477 hu p23 p24
   let p26:=nn (fun hu=>k41 p20 hu p25)
   let p27:=fun hu=>k277 p26 hu
   let p28:=nn (fun hu=>k77 a2 p27 hu)
   let p29:=fun hu=>k358 p28 hu
   let p30:=nn (fun hu=>k87 hu p0 p29)
   let p31:=fun hu=>k300 hu p30
   let p32:=nn (fun hu=>k50 p31 hu p13)
   let p33:=fun hu=>k343 p15 hu
   let p34:=fun hu=>k366 hu p30
   let p35:=nn (fun hu=>k406 p11 hu p12 p14)
   let p36:=fun hu=>k26 hu p35
   let p37:=nn (fun hu=>k469 p33 hu p34 p36 p14)
   k304 p32 p37
  have k522:c 9 ≠ 0 → c 25 ≠ 1 → c 50 ≠ 0 → c 9 ≠ 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k16 a0 hu a3)
   let p1:=fun hu=>k179 p0 hu
   let p2:=fun hu=>k430 hu a0 a1 a4
   k90 a2 p1 p2
  have k523:c 32 ≠ 0 → c 27 ≠ 1 → c 21 ≠ 0 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k518 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k144 p0 hu
   let p2:=nn (fun hu=>k59 a0 hu p1)
   let p3:=fun hu=>k328 p2 hu
   let p4:=fun hu=>k141 p0 hu
   let p5:=nn (fun hu=>k471 hu p3 a3 p4 a2)
   let p6:=fun hu=>k314 hu p5
   let p7:=nn (fun hu=>k53 hu a3 p6)
   let p8:=fun hu=>k309 p7 hu
   let p9:=fun hu=>k508 hu a4
   let p10:=fun hu=>k240 hu p2
   let p11:=nn (fun hu=>k30 p9 p10 hu)
   let p12:=nn (fun hu=>k46 hu a1 p4)
   let p13:=fun hu=>k291 p12 hu
   let p14:=fun hu=>k162 hu a4
   let p15:=fun hu=>k437 hu a2 a3 p14
   let p16:=fun hu=>k520 hu p8 p5 p11 p13 p15 a4
   let p17:=fun hu=>k147 p0 hu
   let p18:=nn (fun hu=>k84 hu p16 p17)
   let p19:=fun hu=>k351 hu p18
   let p20:=fun hu=>k521 hu p19 p8 p11 p15 a4
   let p21:=nn (fun hu=>k22 p15 p20 hu)
   let p22:=fun hu=>k212 p21 hu
   let p23:=nn (fun hu=>k72 p19 hu p22)
   let p24:=fun hu=>k283 hu p23
   let p25:=fun hu=>k375 p18 hu
   let p26:=fun hu=>k174 hu p11
   let p27:=fun hu=>k350 hu a4
   let p28:=nn (fun hu=>k522 hu p24 p25 p26 p27)
   let p29:=fun hu=>k175 p28 hu
   let p30:=nn (fun hu=>k68 p29 hu p27)
   let p31:=fun hu=>k346 p30 hu
   let p32:=fun hu=>k250 p11 hu
   let p33:=nn (fun hu=>k79 hu p31 p32)
   let p34:=fun hu=>k315 hu p33
   let p35:=fun hu=>k323 hu a4
   let p36:=nn (fun hu=>k55 p34 hu p35)
   let p37:=fun hu=>k319 p36 hu
   let p38:=fun hu=>k220 hu p36
   let p39:=fun hu=>k218 hu p11
   let p40:=nn (fun hu=>k25 hu p38 p39)
   let p41:=fun hu=>k222 p40 hu
   let p42:=nn (fun hu=>k438 p15 p13 p4 p9 p23 hu a4)
   let p43:=fun hu=>k367 hu p42
   let p44:=nn (fun hu=>k82 p41 p43 hu)
   let p45:=fun hu=>k371 p44 hu
   let p46:=nn (fun hu=>k94 hu p37 p45)
   let p47:=fun hu=>k303 hu p46
   let p48:=fun hu=>k298 hu p23
   let p49:=nn (fun hu=>k429 p45 p11 p9 hu p23 p4 a4)
   let p50:=fun hu=>k308 hu p49
   k50 p47 p48 p50
  have k524:c 28 ≠ 2 → c 46 ≠ 0 → c 51 ≠ 1 → c 39 = 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k412 a3 a0 a4 hu)
   let p1:=fun hu=>k367 hu p0
   let p2:=nn (fun hu=>k82 a1 p1 hu)
   let p3:=fun hu=>k298 hu a3
   let p4:=nn (fun hu=>k50 hu p3 a0)
   let p5:=fun hu=>k303 p4 hu
   let p6:=nn (fun hu=>k94 p5 a2 hu)
   k371 p2 p6
  have k525:c 30 = 1 → c 15 ≠ 2 → c 39 = 1 → c 4 ≠ 0 → c 14 ≠ 0 → c 21 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k25 hu p0 a1)
   let p2:=fun hu=>k222 p1 hu
   let p3:=fun hu=>k319 a0 hu
   let p4:=nn (fun hu=>k524 hu p2 p3 a2 a4)
   let p5:=fun hu=>k308 p4 hu
   let p6:=fun hu=>k352 a2 hu
   let p7:=fun hu=>k443 hu a5 p5 a3 p6
   let p8:=nn (fun hu=>k2 hu p7 a6)
   let p9:=fun hu=>k305 p4 hu
   let p10:=nn (fun hu=>k94 hu p3 p9)
   k112 p8 p10
  have k526:c 18 = 2 → c 39 = 1 → c 4 ≠ 0 → c 14 ≠ 0 → c 21 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k218 hu a0
   let p1:=fun hu=>k120 hu a5
   let p2:=fun hu=>k525 hu p0 a1 a2 a3 a4 p1
   let p3:=fun hu=>k323 hu a5
   let p4:=nn (fun hu=>k55 hu p2 p3)
   let p5:=fun hu=>k315 p4 hu
   let p6:=fun hu=>k250 a0 hu
   let p7:=nn (fun hu=>k79 p5 hu p6)
   let p8:=fun hu=>k346 hu p7
   let p9:=fun hu=>k350 hu a5
   let p10:=nn (fun hu=>k68 hu p8 p9)
   let p11:=fun hu=>k175 hu p10
   let p12:=fun hu=>k283 hu a1
   let p13:=fun hu=>k430 hu p11 p12 p9
   let p14:=fun hu=>k238 a0 hu
   let p15:=fun hu=>k352 a1 hu
   let p16:=nn (fun hu=>k433 hu p13 a2 p14 p15)
   let p17:=fun hu=>k174 hu a0
   let p18:=nn (fun hu=>k522 p11 p12 hu p17 p9)
   k288 p16 p18
  have k527:c 39 = 1 → c 4 ≠ 0 → c 21 ≠ 0 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k162 hu a4
   let p1:=fun hu=>k437 hu a2 a3 p0
   let p2:=fun hu=>k211 hu a0
   let p3:=nn (fun hu=>k22 p1 p2 hu)
   let p4:=fun hu=>k209 p3 hu
   let p5:=nn (fun hu=>k53 hu a3 p4)
   let p6:=fun hu=>k309 p5 hu
   let p7:=fun hu=>k508 hu a4
   let p8:=fun hu=>k526 hu a0 a1 p1 a2 a4
   let p9:=nn (fun hu=>k30 p7 hu p8)
   let p10:=nn (fun hu=>k511 hu p6 a0 p9 p1 a4)
   let p11:=fun hu=>k112 hu p10
   let p12:=fun hu=>k120 hu a4
   let p13:=nn (fun hu=>k2 p11 hu p12)
   let p14:=fun hu=>k369 hu p10
   let p15:=fun hu=>k95 p10 hu
   let p16:=nn (fun hu=>k524 hu p14 p15 a0 p1)
   let p17:=fun hu=>k308 p16 hu
   let p18:=fun hu=>k352 a0 hu
   k443 p13 a2 p17 a1 p18
  have k528:c 18 = 1 → c 32 = 0 → c 21 ≠ 0 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k142 hu a1
   let p1:=fun hu=>k527 hu p0 a2 a3 a4
   let p2:=fun hu=>k162 hu a4
   let p3:=fun hu=>k437 hu a2 a3 p2
   let p4:=fun hu=>k407 hu p1 p3 p2
   let p5:=fun hu=>k249 a0 hu
   let p6:=fun hu=>k31 hu a0
   let p7:=fun hu=>k60 a1 hu
   let p8:=fun hu=>k350 hu a4
   let p9:=fun hu=>k415 hu p5 p4 p6 p7 p8
   let p10:=nn (fun hu=>k513 hu p4 p1 a0 p0 p9 p8)
   let p11:=fun hu=>k353 hu p10
   let p12:=nn (fun hu=>k72 hu p1 p11)
   let p13:=fun hu=>k297 hu p12
   let p14:=fun hu=>k380 p10 hu
   let p15:=fun hu=>k443 hu a2 p14 p0 p9
   let p16:=fun hu=>k120 hu a4
   let p17:=nn (fun hu=>k2 hu p15 p16)
   let p18:=fun hu=>k115 p17 hu
   let p19:=nn (fun hu=>k100 p18 hu p14)
   let p20:=fun hu=>k307 hu p19
   let p21:=fun hu=>k112 p17 hu
   let p22:=fun hu=>k515 a0 hu p17 p10 p9 p3 a3 a4
   let p23:=nn (fun hu=>k94 p21 p22 hu)
   let p24:=fun hu=>k305 hu p23
   k50 p13 p20 p24
  have k529:c 42 = 0 → c 35 ≠ 2 → c 56 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k333 hu a0
   let p1:=nn (fun hu=>k63 p0 hu a1)
   let p2:=fun hu=>k337 p1 hu
   let p3:=fun hu=>k309 hu a0
   let p4:=nn (fun hu=>k53 p3 a3 hu)
   let p5:=fun hu=>k314 p4 hu
   k104 a2 p2 p5
  have k530:c 39 ≠ 0 → c 42 ≠ 0 → c 18 = 2 → c 39 ≠ 1 → c 14 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k72 a0 a3 hu)
   let p1:=fun hu=>k162 hu a5
   let p2:=fun hu=>k407 hu a3 a4 p1
   let p3:=nn (fun hu=>k495 p0 hu p2 p1)
   k521 p3 a0 a1 a2 a4 a5
  have k531:c 48 ≠ 1 → c 48 ≠ 0 → c 28 ≠ 0 → c 44 ≠ 2 → c 26 ≠ 2 → c 9 ≠ 2 → c 4 ≠ 0 → c 21 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k84 a1 a0 hu)
   let p1:=fun hu=>k380 p0 hu
   let p2:=fun hu=>k443 hu a7 p1 a6 a0
   let p3:=fun hu=>k120 hu a8
   let p4:=nn (fun hu=>k2 hu p2 p3)
   let p5:=fun hu=>k112 p4 hu
   let p6:=fun hu=>k115 p4 hu
   let p7:=nn (fun hu=>k100 p6 hu p1)
   let p8:=fun hu=>k307 hu p7
   let p9:=nn (fun hu=>k50 a2 p8 hu)
   let p10:=fun hu=>k305 p9 hu
   let p11:=nn (fun hu=>k94 p5 hu p10)
   let p12:=fun hu=>k319 hu p11
   let p13:=fun hu=>k323 hu a8
   let p14:=nn (fun hu=>k55 hu p12 p13)
   let p15:=fun hu=>k377 p0 hu
   let p16:=nn (fun hu=>k433 hu p15 a6 a4 a0)
   let p17:=fun hu=>k288 p16 hu
   let p18:=nn (fun hu=>k90 p17 hu p15)
   let p19:=fun hu=>k286 hu p18
   let p20:=fun hu=>k350 hu a8
   let p21:=nn (fun hu=>k522 hu p19 p17 a5 p20)
   let p22:=fun hu=>k175 p21 hu
   let p23:=nn (fun hu=>k68 p22 hu p20)
   let p24:=fun hu=>k346 p23 hu
   let p25:=nn (fun hu=>k79 hu p24 a3)
   k315 p14 p25
  have k532:c 27 ≠ 1 → c 21 ≠ 0 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k384 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k508 hu a3
   let p3:=nn (fun hu=>k523 hu a0 a1 a2 a3)
   let p4:=fun hu=>k528 hu p3 a1 a2 a3
   let p5:=nn (fun hu=>k30 p2 p4 hu)
   let p6:=fun hu=>k244 p5 hu
   let p7:=fun hu=>k327 p3 hu
   let p8:=fun hu=>k529 hu p6 p7 a2
   let p9:=fun hu=>k142 hu p3
   let p10:=fun hu=>k162 hu a3
   let p11:=fun hu=>k437 hu a1 a2 p10
   let p12:=fun hu=>k526 p5 hu p9 p11 a1 a3
   let p13:=nn (fun hu=>k530 hu p8 p5 p12 p11 a3)
   let p14:=fun hu=>k351 p13 hu
   let p15:=fun hu=>k297 hu p13
   let p16:=fun hu=>k250 p5 hu
   let p17:=fun hu=>k238 p5 hu
   let p18:=fun hu=>k174 hu p5
   let p19:=nn (fun hu=>k531 hu p14 p15 p16 p17 p18 p9 a1 a3)
   let p20:=fun hu=>k376 p19 hu
   let p21:=fun hu=>k282 hu p13
   let p22:=fun hu=>k350 hu a3
   let p23:=nn (fun hu=>k414 p5 p20 hu p21 p22)
   let p24:=fun hu=>k86 p19 hu
   let p25:=fun hu=>k379 p19 hu
   let p26:=fun hu=>k449 hu p9 p24 p25
   let p27:=nn (fun hu=>k46 hu a0 p26)
   let p28:=fun hu=>k291 p27 hu
   let p29:=nn (fun hu=>k100 p28 p25 hu)
   let p30:=fun hu=>k308 hu p29
   let p31:=fun hu=>k323 hu a3
   let p32:=nn (fun hu=>k406 p23 hu p2 p31)
   let p33:=fun hu=>k223 p32 hu
   let p34:=fun hu=>k26 hu p32
   let p35:=nn (fun hu=>k519 hu p33 p34 p30 p12 p11 a3)
   let p36:=fun hu=>k214 p35 hu
   let p37:=nn (fun hu=>k458 p23 p2 p30 p36 hu p31)
   let p38:=fun hu=>k165 hu p37
   let p39:=nn (fun hu=>k14 p1 p38 hu)
   let p40:=fun hu=>k148 hu p39
   let p41:=nn (fun hu=>k9 hu p0 p40)
   let p42:=fun hu=>k149 p41 hu
   let p43:=nn (fun hu=>k50 p15 hu p30)
   let p44:=fun hu=>k304 p43 hu
   let p45:=nn (fun hu=>k469 p33 p44 hu p34 p31)
   let p46:=fun hu=>k366 p45 hu
   let p47:=nn (fun hu=>k87 p46 p36 hu)
   let p48:=fun hu=>k358 hu p47
   let p49:=nn (fun hu=>k77 p8 hu p48)
   let p50:=fun hu=>k277 hu p49
   let p51:=fun hu=>k164 p39 hu
   let p52:=fun hu=>k435 hu p51
   let p53:=fun hu=>k482 p52 hu
   let p54:=fun hu=>k461 hu a3
   let p55:=fun hu=>k477 hu p53 p54
   k41 p42 p50 p55
  have k533:c 4 ≠ 0 → c 39 = 0 → c 18 = 2 → c 42 ≠ 0 → c 56 = 2 → c 4 ≠ 1 → c 14 ≠ 0 → c 21 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k384 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k73 a1 hu
   let p3:=fun hu=>k351 a1 hu
   let p4:=fun hu=>k297 hu a1
   let p5:=fun hu=>k250 a2 hu
   let p6:=nn (fun hu=>k6 a0 a5 hu)
   let p7:=fun hu=>k138 p6 hu
   let p8:=fun hu=>k174 hu a2
   let p9:=nn (fun hu=>k531 hu p3 p4 p5 p7 p8 a0 a7 a8)
   let p10:=nn (fun hu=>k520 p9 a3 a4 a2 hu a6 a8)
   let p11:=fun hu=>k102 p10 hu
   let p12:=fun hu=>k115 hu p10
   let p13:=fun hu=>k120 hu a8
   let p14:=nn (fun hu=>k2 p12 hu p13)
   let p15:=fun hu=>k113 p14 hu
   let p16:=fun hu=>k376 p9 hu
   let p17:=fun hu=>k282 hu a1
   let p18:=fun hu=>k350 hu a8
   let p19:=nn (fun hu=>k414 a2 p16 hu p17 p18)
   let p20:=fun hu=>k32 hu a2
   let p21:=fun hu=>k323 hu a8
   let p22:=nn (fun hu=>k406 p19 hu p20 p21)
   let p23:=fun hu=>k26 hu p22
   let p24:=fun hu=>k488 hu p4 p15 p23 p21
   let p25:=nn (fun hu=>k422 p2 p11 a6 p24 p20 hu a4 a8)
   let p26:=fun hu=>k165 hu p25
   let p27:=nn (fun hu=>k14 p1 p26 hu)
   let p28:=fun hu=>k148 hu p27
   let p29:=nn (fun hu=>k9 hu p0 p28)
   let p30:=fun hu=>k223 p22 hu
   let p31:=nn (fun hu=>k469 p30 p15 hu p23 p21)
   let p32:=fun hu=>k366 p31 hu
   let p33:=nn (fun hu=>k87 p32 p24 hu)
   let p34:=fun hu=>k358 hu p33
   let p35:=nn (fun hu=>k77 a3 hu p34)
   let p36:=fun hu=>k277 hu p35
   let p37:=fun hu=>k83 p31 hu
   let p38:=fun hu=>k147 p6 hu
   let p39:=fun hu=>k316 hu p19
   let p40:=nn (fun hu=>k55 hu p39 p21)
   let p41:=fun hu=>k318 p40 hu
   let p42:=nn (fun hu=>k94 p41 p15 hu)
   let p43:=fun hu=>k305 hu p42
   let p44:=fun hu=>k413 p37 p17 p2 p38 p43 p24 p20 hu a4 a8
   let p45:=fun hu=>k435 hu p44
   let p46:=fun hu=>k482 p45 hu
   let p47:=fun hu=>k461 hu a8
   let p48:=fun hu=>k477 hu p46 p47
   let p49:=nn (fun hu=>k41 hu p36 p48)
   k149 p29 p49
  have k534:c 48 = 1 → c 44 = 1 → c 28 ≠ 0 → c 25 ≠ 0 → c 39 ≠ 1 → c 18 = 2 → c 42 ≠ 0 → c 56 = 2 → c 14 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k384 hu
   let p1:=fun hu=>k381 hu
   let p2:=nn (fun hu=>k520 a0 a6 a7 a5 hu a8 a9)
   let p3:=fun hu=>k102 p2 hu
   let p4:=fun hu=>k115 hu p2
   let p5:=fun hu=>k120 hu a9
   let p6:=nn (fun hu=>k2 p4 hu p5)
   let p7:=fun hu=>k113 p6 hu
   let p8:=fun hu=>k32 hu a5
   let p9:=fun hu=>k323 hu a9
   let p10:=nn (fun hu=>k406 a1 hu p8 p9)
   let p11:=fun hu=>k26 hu p10
   let p12:=fun hu=>k488 hu a2 p7 p11 p9
   let p13:=nn (fun hu=>k422 a4 p3 a8 p12 p8 hu a7 a9)
   let p14:=fun hu=>k165 hu p13
   let p15:=nn (fun hu=>k14 p1 p14 hu)
   let p16:=fun hu=>k148 hu p15
   let p17:=nn (fun hu=>k9 hu p0 p16)
   let p18:=fun hu=>k223 p10 hu
   let p19:=nn (fun hu=>k469 p18 p7 hu p11 p9)
   let p20:=fun hu=>k366 p19 hu
   let p21:=nn (fun hu=>k87 p20 p12 hu)
   let p22:=fun hu=>k358 hu p21
   let p23:=nn (fun hu=>k77 a6 hu p22)
   let p24:=fun hu=>k277 hu p23
   let p25:=fun hu=>k83 p19 hu
   let p26:=fun hu=>k86 a0 hu
   let p27:=fun hu=>k316 hu a1
   let p28:=nn (fun hu=>k55 hu p27 p9)
   let p29:=fun hu=>k318 p28 hu
   let p30:=nn (fun hu=>k94 p29 p7 hu)
   let p31:=fun hu=>k305 hu p30
   let p32:=fun hu=>k413 p25 a3 a4 p26 p31 p12 p8 hu a7 a9
   let p33:=fun hu=>k435 hu p32
   let p34:=fun hu=>k482 p33 hu
   let p35:=fun hu=>k461 hu a9
   let p36:=fun hu=>k477 hu p34 p35
   let p37:=nn (fun hu=>k41 hu p24 p36)
   k149 p17 p37
  have k535:c 39 = 0 → c 18 = 2 → c 42 ≠ 0 → c 56 = 2 → c 4 ≠ 1 → c 27 ≠ 2 → c 14 ≠ 0 → c 21 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k384 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k73 a0 hu
   let p3:=fun hu=>k351 a0 hu
   let p4:=nn (fun hu=>k533 hu a0 a1 a2 a3 a4 a6 a7 a8)
   let p5:=fun hu=>k136 p4 hu
   let p6:=fun hu=>k238 a1 hu
   let p7:=nn (fun hu=>k44 p5 hu p6)
   let p8:=fun hu=>k289 p7 hu
   let p9:=fun hu=>k282 hu a0
   let p10:=fun hu=>k350 hu a8
   let p11:=nn (fun hu=>k414 a1 p8 hu p9 p10)
   let p12:=fun hu=>k297 hu a0
   let p13:=fun hu=>k534 hu p11 p12 p9 p2 a1 a2 a3 a6 a8
   let p14:=nn (fun hu=>k84 p3 p13 hu)
   let p15:=fun hu=>k380 p14 hu
   let p16:=fun hu=>k377 p14 hu
   let p17:=fun hu=>k32 hu a1
   let p18:=nn (fun hu=>k423 p11 p16 hu p13 p15 p17 a5 a8)
   let p19:=fun hu=>k97 hu p18
   let p20:=fun hu=>k323 hu a8
   let p21:=nn (fun hu=>k406 p11 hu p17 p20)
   let p22:=fun hu=>k26 hu p21
   let p23:=fun hu=>k488 hu p12 p19 p22 p20
   let p24:=nn (fun hu=>k422 p2 p15 a6 p23 p17 hu a3 a8)
   let p25:=fun hu=>k165 hu p24
   let p26:=nn (fun hu=>k14 p1 p25 hu)
   let p27:=fun hu=>k148 hu p26
   let p28:=nn (fun hu=>k9 hu p0 p27)
   let p29:=fun hu=>k223 p21 hu
   let p30:=nn (fun hu=>k469 p29 p19 hu p22 p20)
   let p31:=fun hu=>k366 p30 hu
   let p32:=nn (fun hu=>k87 p31 p23 hu)
   let p33:=fun hu=>k358 hu p32
   let p34:=nn (fun hu=>k77 a2 hu p33)
   let p35:=fun hu=>k277 hu p34
   let p36:=fun hu=>k428 hu a3 p33 a8
   let p37:=fun hu=>k435 hu p36
   let p38:=fun hu=>k482 p37 hu
   let p39:=fun hu=>k461 hu a8
   let p40:=fun hu=>k477 hu p38 p39
   let p41:=nn (fun hu=>k41 hu p35 p40)
   k149 p28 p41
  have k536:c 18 = 2 → c 42 ≠ 0 → c 56 = 2 → c 54 ≠ 1 → c 4 ≠ 1 → c 27 ≠ 2 → c 14 ≠ 0 → c 21 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k535 hu a0 a1 a2 a4 a5 a6 a7 a8
   let p1:=nn (fun hu=>k530 p0 a1 a0 hu a6 a8)
   let p2:=nn (fun hu=>k526 a0 p1 hu a6 a7 a8)
   let p3:=fun hu=>k145 p2 hu
   let p4:=fun hu=>k352 p1 hu
   let p5:=nn (fun hu=>k84 p3 p4 hu)
   let p6:=fun hu=>k380 p5 hu
   let p7:=nn (fun hu=>k100 hu a3 p6)
   let p8:=fun hu=>k306 hu p7
   let p9:=fun hu=>k298 hu p1
   let p10:=fun hu=>k32 hu a0
   let p11:=nn (fun hu=>k429 hu a0 p10 p6 p1 a5 a8)
   let p12:=fun hu=>k305 hu p11
   k50 p8 p9 p12
  have k537:c 21 ≠ 0 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k508 hu a2
   let p1:=nn (fun hu=>k532 hu a0 a1 a2)
   let p2:=fun hu=>k295 p1 hu
   let p3:=fun hu=>k49 p1 hu
   let p4:=nn (fun hu=>k471 hu p2 a1 p3 a0)
   let p5:=fun hu=>k338 hu p4
   let p6:=fun hu=>k105 hu p4
   let p7:=fun hu=>k529 hu p5 p6 a1
   let p8:=fun hu=>k292 p1 hu
   let p9:=fun hu=>k140 hu p1
   let p10:=fun hu=>k162 hu a2
   let p11:=fun hu=>k437 hu a0 a1 p10
   let p12:=fun hu=>k536 hu p7 p4 p8 p9 p3 p11 a0 a2
   let p13:=nn (fun hu=>k30 p0 hu p12)
   let p14:=fun hu=>k528 p13 hu a0 a1 a2
   let p15:=fun hu=>k240 p13 hu
   let p16:=fun hu=>k329 hu p4
   k59 p14 p15 p16
  have k538:c 39 = 2 → c 35 ≠ 1 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k537 hu a2 a3)
   let p1:=fun hu=>k154 hu p0
   let p2:=fun hu=>k162 hu a3
   let p3:=nn (fun hu=>k10 p1 hu p2)
   let p4:=fun hu=>k152 p3 hu
   let p5:=nn (fun hu=>k495 a0 p4 hu p2)
   let p6:=fun hu=>k353 a0 hu
   let p7:=fun hu=>k350 hu a3
   let p8:=fun hu=>k158 p3 hu
   let p9:=fun hu=>k109 hu p0
   let p10:=fun hu=>k120 hu a3
   let p11:=nn (fun hu=>k2 p9 hu p10)
   let p12:=fun hu=>k116 p11 hu
   let p13:=fun hu=>k258 p0 hu
   let p14:=fun hu=>k261 p0 hu
   let p15:=nn (fun hu=>k53 p14 a2 hu)
   let p16:=fun hu=>k314 p15 hu
   let p17:=nn (fun hu=>k451 hu p6 p7 p8 p12 p13 a1 p16)
   k285 p5 p17
  have k539:c 42 = 1 → c 35 ≠ 1 → c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k537 hu a2 a3)
   let p1:=fun hu=>k154 hu p0
   let p2:=fun hu=>k162 hu a3
   let p3:=nn (fun hu=>k10 p1 hu p2)
   let p4:=fun hu=>k152 p3 hu
   let p5:=fun hu=>k261 p0 hu
   let p6:=nn (fun hu=>k53 p5 a2 hu)
   let p7:=fun hu=>k209 hu p6
   let p8:=nn (fun hu=>k22 hu p4 p7)
   let p9:=fun hu=>k210 p8 hu
   let p10:=fun hu=>k538 hu a1 a2 a3
   let p11:=nn (fun hu=>k72 p9 hu p10)
   let p12:=fun hu=>k298 hu p11
   let p13:=nn (fun hu=>k440 p8 hu p12 a0 a3)
   let p14:=fun hu=>k508 hu a3
   let p15:=fun hu=>k314 p6 hu
   let p16:=nn (fun hu=>k448 p13 p14 hu a1 p15)
   let p17:=fun hu=>k145 p16 hu
   let p18:=fun hu=>k352 p11 hu
   let p19:=nn (fun hu=>k84 p17 p18 hu)
   let p20:=fun hu=>k213 p8 hu
   let p21:=fun hu=>k357 a0 hu
   let p22:=nn (fun hu=>k87 p20 p21 hu)
   let p23:=fun hu=>k302 hu p22
   let p24:=nn (fun hu=>k50 hu p12 p23)
   let p25:=fun hu=>k306 p24 hu
   let p26:=fun hu=>k109 hu p0
   let p27:=fun hu=>k120 hu a3
   let p28:=nn (fun hu=>k2 p26 hu p27)
   let p29:=fun hu=>k116 p28 hu
   let p30:=nn (fun hu=>k100 p25 p29 hu)
   k380 p19 p30
  have k540:c 42 = 0 → c 57 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k330 hu a0
   let p1:=fun hu=>k391 hu
   let p2:=nn (fun hu=>k62 p0 p1 hu)
   let p3:=fun hu=>k231 hu p2
   let p4:=fun hu=>k435 hu p3
   let p5:=fun hu=>k482 p4 hu
   let p6:=fun hu=>k276 hu a0
   let p7:=fun hu=>k477 hu p5 a1
   let p8:=nn (fun hu=>k41 p6 hu p7)
   let p9:=fun hu=>k264 hu p8
   let p10:=fun hu=>k253 hu a0
   let p11:=fun hu=>k388 hu
   let p12:=nn (fun hu=>k33 p10 p11 hu)
   let p13:=fun hu=>k252 p12 hu
   let p14:=nn (fun hu=>k39 hu p9 p13)
   let p15:=fun hu=>k268 p14 hu
   let p16:=nn (fun hu=>k107 p15 hu a1)
   let p17:=fun hu=>k364 hu p16
   let p18:=fun hu=>k266 p14 hu
   let p19:=fun hu=>k390 hu
   let p20:=nn (fun hu=>k58 p18 p19 hu)
   let p21:=fun hu=>k325 p20 hu
   k81 p5 p17 p21
  have k541:c 29 ≠ 1 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k461 hu a1
   let p1:=fun hu=>k540 hu p0
   let p2:=nn (fun hu=>k537 hu a0 a1)
   let p3:=fun hu=>k261 p2 hu
   let p4:=nn (fun hu=>k53 p3 a0 hu)
   let p5:=fun hu=>k311 p4 hu
   let p6:=nn (fun hu=>k77 p1 hu p5)
   let p7:=fun hu=>k334 hu p6
   k539 p6 p7 a0 a1
  have k542:c 14 = 0 → c 18 = 1 → c 51 ≠ 1 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=fun hu=>k246 a1 hu
   let p2:=fun hu=>k381 hu
   let p3:=fun hu=>k391 hu
   let p4:=fun hu=>k461 hu a4
   let p5:=fun hu=>k540 hu p4
   let p6:=nn (fun hu=>k541 hu a4)
   let p7:=fun hu=>k310 p6 hu
   let p8:=nn (fun hu=>k77 p5 p7 hu)
   let p9:=fun hu=>k331 hu p8
   let p10:=nn (fun hu=>k62 hu p3 p9)
   let p11:=fun hu=>k230 hu p10
   let p12:=fun hu=>k388 hu
   let p13:=fun hu=>k254 hu p8
   let p14:=nn (fun hu=>k33 hu p12 p13)
   let p15:=fun hu=>k251 p14 hu
   let p16:=fun hu=>k464 hu p15 p4
   let p17:=fun hu=>k462 hu p15 p4
   let p18:=fun hu=>k466 hu p16 p17
   let p19:=fun hu=>k468 hu p18 p17
   let p20:=fun hu=>k510 hu p19
   let p21:=nn (fun hu=>k29 p11 hu p20)
   let p22:=fun hu=>k163 hu p21
   let p23:=nn (fun hu=>k14 p2 p22 hu)
   let p24:=fun hu=>k166 p23 hu
   let p25:=nn (fun hu=>k65 hu p1 p24)
   let p26:=fun hu=>k342 p25 hu
   let p27:=fun hu=>k213 a0 hu
   let p28:=fun hu=>k358 p8 hu
   let p29:=nn (fun hu=>k87 p27 hu p28)
   let p30:=fun hu=>k367 hu p29
   let p31:=nn (fun hu=>k82 p26 p30 hu)
   let p32:=fun hu=>k371 p31 hu
   let p33:=nn (fun hu=>k94 hu a2 p32)
   let p34:=fun hu=>k303 hu p33
   let p35:=fun hu=>k301 hu p29
   let p36:=nn (fun hu=>k50 p34 p35 hu)
   let p37:=fun hu=>k299 p36 hu
   let p38:=nn (fun hu=>k72 p0 hu p37)
   let p39:=fun hu=>k308 p36 hu
   let p40:=nn (fun hu=>k426 a1 p26 p32 hu p39 a3 a4)
   k352 p38 p40
  have k543:c 48 = 1 → c 14 ≠ 0 → c 44 ≠ 1 → c 32 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k352 hu a0
   let p1:=fun hu=>k162 hu a4
   let p2:=fun hu=>k407 hu p0 a1 p1
   let p3:=fun hu=>k350 hu a4
   let p4:=nn (fun hu=>k415 a0 a2 p2 hu a3 p3)
   k508 p4 a4
  have k544:c 18 = 1 → c 21 = 0 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k109 hu a1
   let p1:=fun hu=>k120 hu a3
   let p2:=nn (fun hu=>k2 p0 hu p1)
   let p3:=fun hu=>k113 p2 hu
   let p4:=fun hu=>k542 hu a0 p3 a2 a3
   let p5:=fun hu=>k249 a0 hu
   let p6:=fun hu=>k329 hu a2
   let p7:=fun hu=>k543 hu p4 p5 p6 a3
   let p8:=fun hu=>k240 a0 hu
   let p9:=nn (fun hu=>k59 hu p8 p6)
   let p10:=fun hu=>k142 hu p9
   let p11:=fun hu=>k258 a1 hu
   let p12:=fun hu=>k296 hu a2
   let p13:=nn (fun hu=>k46 p11 hu p12)
   let p14:=fun hu=>k140 hu p13
   let p15:=nn (fun hu=>k6 p10 p14 hu)
   let p16:=fun hu=>k147 p15 hu
   let p17:=nn (fun hu=>k84 hu p7 p16)
   let p18:=fun hu=>k351 hu p17
   let p19:=fun hu=>k154 hu a1
   let p20:=fun hu=>k162 hu a3
   let p21:=nn (fun hu=>k10 p19 hu p20)
   let p22:=fun hu=>k152 p21 hu
   let p23:=nn (fun hu=>k22 p4 p22 hu)
   let p24:=fun hu=>k212 p23 hu
   let p25:=nn (fun hu=>k72 p18 hu p24)
   let p26:=fun hu=>k298 hu p25
   let p27:=fun hu=>k425 hu p10 p7 p12
   let p28:=fun hu=>k116 p2 hu
   let p29:=nn (fun hu=>k100 p27 p28 hu)
   let p30:=fun hu=>k308 hu p29
   let p31:=nn (fun hu=>k50 hu p26 p30)
   let p32:=fun hu=>k461 hu a3
   let p33:=fun hu=>k540 hu p32
   let p34:=nn (fun hu=>k511 hu p33 p25 a0 p4 a3)
   k303 p31 p34
  have k545:c 28 = 2 → c 39 = 1 → c 18 = 2 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k305 a0 hu
   let p1:=fun hu=>k32 hu a2
   let p2:=fun hu=>k308 a0 hu
   k429 p0 a2 p1 p2 a1 a3 a4
  have k546:c 39 = 1 → c 48 ≠ 1 → c 14 ≠ 0 → c 18 = 2 → c 25 ≠ 1 → c 54 ≠ 1 → c 51 ≠ 1 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k298 hu a0
   let p1:=fun hu=>k545 hu a0 a3 a7 a8
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=fun hu=>k306 p2 hu
   let p4:=nn (fun hu=>k100 p3 a5 hu)
   let p5:=fun hu=>k380 hu p4
   let p6:=nn (fun hu=>k84 hu a1 p5)
   let p7:=fun hu=>k375 p6 hu
   let p8:=fun hu=>k174 hu a3
   let p9:=fun hu=>k350 hu a8
   let p10:=nn (fun hu=>k522 hu a4 p7 p8 p9)
   let p11:=fun hu=>k175 p10 hu
   let p12:=nn (fun hu=>k68 p11 hu p9)
   let p13:=nn (fun hu=>k524 p1 hu a6 a0 a2)
   let p14:=fun hu=>k222 hu p13
   let p15:=fun hu=>k218 hu a3
   let p16:=nn (fun hu=>k25 p14 hu p15)
   let p17:=fun hu=>k220 p16 hu
   let p18:=fun hu=>k323 hu a8
   let p19:=nn (fun hu=>k55 hu p17 p18)
   let p20:=fun hu=>k315 p19 hu
   let p21:=fun hu=>k250 a3 hu
   let p22:=nn (fun hu=>k79 p20 hu p21)
   k346 p12 p22
  have k547:c 48 ≠ 1 → c 14 ≠ 0 → c 18 = 2 → c 4 ≠ 1 → c 25 ≠ 1 → c 54 ≠ 1 → c 51 ≠ 1 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k541 hu a8)
   let p1:=fun hu=>k208 hu p0
   let p2:=fun hu=>k461 hu a8
   let p3:=fun hu=>k540 hu p2
   let p4:=fun hu=>k546 hu a0 a1 a2 a4 a5 a6 a7 a8
   let p5:=nn (fun hu=>k530 hu p3 a2 p4 a1 a8)
   let p6:=fun hu=>k351 p5 hu
   let p7:=nn (fun hu=>k84 p6 a0 hu)
   let p8:=fun hu=>k147 hu p7
   let p9:=nn (fun hu=>k6 hu a3 p8)
   let p10:=fun hu=>k136 p9 hu
   let p11:=fun hu=>k238 a2 hu
   let p12:=nn (fun hu=>k44 p10 hu p11)
   let p13:=fun hu=>k289 p12 hu
   let p14:=fun hu=>k162 hu a8
   let p15:=fun hu=>k407 hu p4 a1 p14
   let p16:=fun hu=>k350 hu a8
   let p17:=nn (fun hu=>k414 a2 p13 hu p15 p16)
   let p18:=fun hu=>k32 hu a2
   let p19:=fun hu=>k323 hu a8
   let p20:=nn (fun hu=>k406 p17 hu p18 p19)
   let p21:=fun hu=>k223 p20 hu
   let p22:=fun hu=>k26 hu p20
   let p23:=nn (fun hu=>k42 p15 a4 hu)
   let p24:=fun hu=>k287 p23 hu
   let p25:=fun hu=>k380 p7 hu
   let p26:=nn (fun hu=>k423 p17 p24 hu a0 p25 p18 a7 a8)
   let p27:=fun hu=>k305 hu p26
   k519 p1 p21 p22 p27 p4 a1 a8
  have k548:c 14 ≠ 0 → c 21 = 0 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k508 hu a3
   let p1:=fun hu=>k544 hu a1 a2 a3
   let p2:=nn (fun hu=>k30 p0 p1 hu)
   let p3:=fun hu=>k258 a1 hu
   let p4:=fun hu=>k296 hu a2
   let p5:=nn (fun hu=>k46 p3 hu p4)
   let p6:=fun hu=>k140 hu p5
   let p7:=fun hu=>k154 hu a1
   let p8:=fun hu=>k162 hu a3
   let p9:=nn (fun hu=>k10 p7 hu p8)
   let p10:=fun hu=>k158 p9 hu
   let p11:=fun hu=>k109 hu a1
   let p12:=fun hu=>k120 hu a3
   let p13:=nn (fun hu=>k2 p11 hu p12)
   let p14:=fun hu=>k116 p13 hu
   let p15:=fun hu=>k113 p13 hu
   let p16:=nn (fun hu=>k547 hu a0 p2 p6 p10 p14 p15 p4 a3)
   let p17:=fun hu=>k376 p16 hu
   let p18:=fun hu=>k352 hu p16
   let p19:=fun hu=>k407 hu p18 a0 p8
   let p20:=fun hu=>k350 hu a3
   let p21:=nn (fun hu=>k414 p2 p17 hu p19 p20)
   let p22:=fun hu=>k461 hu a3
   let p23:=fun hu=>k540 hu p22
   let p24:=nn (fun hu=>k534 p16 p21 hu p19 p18 p2 p23 a2 a0 a3)
   let p25:=nn (fun hu=>k530 hu p23 p2 p18 a0 a3)
   k297 p24 p25
  have k549:c 39 = 2 → c 46 ≠ 1 → c 28 ≠ 1 → c 44 ≠ 2 → c 15 ≠ 2 → c 51 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k541 hu a6)
   let p1:=fun hu=>k208 hu p0
   let p2:=fun hu=>k162 hu a6
   let p3:=nn (fun hu=>k495 a0 p1 hu p2)
   let p4:=fun hu=>k279 p3 hu
   let p5:=fun hu=>k350 hu a6
   let p6:=nn (fun hu=>k68 p4 hu p5)
   let p7:=fun hu=>k346 p6 hu
   let p8:=nn (fun hu=>k79 hu p7 a3)
   let p9:=fun hu=>k315 hu p8
   let p10:=fun hu=>k299 hu a0
   let p11:=nn (fun hu=>k50 hu a2 p10)
   let p12:=fun hu=>k303 p11 hu
   let p13:=nn (fun hu=>k94 p12 a5 hu)
   let p14:=fun hu=>k371 hu p13
   let p15:=nn (fun hu=>k82 hu a1 p14)
   let p16:=fun hu=>k222 hu p15
   let p17:=nn (fun hu=>k25 p16 hu a4)
   let p18:=fun hu=>k220 p17 hu
   let p19:=fun hu=>k323 hu a6
   k55 p9 p18 p19
  have k550:c 21 = 0 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k548 hu a0 a1 a2)
   let p1:=fun hu=>k213 p0 hu
   let p2:=fun hu=>k461 hu a2
   let p3:=fun hu=>k540 hu p2
   let p4:=nn (fun hu=>k541 hu a2)
   let p5:=fun hu=>k310 p4 hu
   let p6:=nn (fun hu=>k77 p3 p5 hu)
   let p7:=fun hu=>k358 p6 hu
   let p8:=nn (fun hu=>k87 p1 hu p7)
   let p9:=fun hu=>k367 hu p8
   let p10:=fun hu=>k301 hu p8
   let p11:=fun hu=>k210 p0 hu
   let p12:=fun hu=>k508 hu a2
   let p13:=fun hu=>k544 hu a0 a1 a2
   let p14:=nn (fun hu=>k30 p12 p13 hu)
   let p15:=fun hu=>k250 p14 hu
   let p16:=fun hu=>k218 hu p14
   let p17:=fun hu=>k109 hu a0
   let p18:=fun hu=>k120 hu a2
   let p19:=nn (fun hu=>k2 p17 hu p18)
   let p20:=fun hu=>k113 p19 hu
   let p21:=fun hu=>k549 hu p9 p10 p15 p16 p20 a2
   let p22:=nn (fun hu=>k72 p11 hu p21)
   let p23:=fun hu=>k296 hu a1
   let p24:=fun hu=>k545 hu p22 p14 p23 a2
   let p25:=nn (fun hu=>k50 hu p10 p24)
   let p26:=fun hu=>k303 p25 hu
   let p27:=nn (fun hu=>k94 p26 p20 hu)
   let p28:=fun hu=>k371 hu p27
   let p29:=nn (fun hu=>k82 hu p9 p28)
   let p30:=fun hu=>k222 hu p29
   let p31:=nn (fun hu=>k25 p30 hu p16)
   let p32:=fun hu=>k220 p31 hu
   let p33:=fun hu=>k323 hu a2
   let p34:=nn (fun hu=>k55 hu p32 p33)
   let p35:=fun hu=>k315 p34 hu
   let p36:=fun hu=>k154 hu a0
   let p37:=fun hu=>k162 hu a2
   let p38:=nn (fun hu=>k10 p36 hu p37)
   let p39:=fun hu=>k158 p38 hu
   let p40:=fun hu=>k352 p22 hu
   let p41:=fun hu=>k306 p25 hu
   let p42:=fun hu=>k116 p19 hu
   let p43:=nn (fun hu=>k100 p41 p42 hu)
   let p44:=fun hu=>k380 hu p43
   let p45:=nn (fun hu=>k84 hu p40 p44)
   let p46:=fun hu=>k375 p45 hu
   let p47:=fun hu=>k174 hu p14
   let p48:=fun hu=>k350 hu a2
   let p49:=nn (fun hu=>k522 hu p39 p46 p47 p48)
   let p50:=fun hu=>k175 p49 hu
   let p51:=nn (fun hu=>k68 p50 hu p48)
   let p52:=fun hu=>k346 p51 hu
   k79 p35 p52 p15
  have k551:c 18 = 2 → c 51 ≠ 1 → c 39 = 1 → c 27 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k298 hu a2
   let p1:=fun hu=>k545 hu a2 a0 a3 a4
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=fun hu=>k300 p2 hu
   let p4:=fun hu=>k461 hu a4
   let p5:=fun hu=>k540 hu p4
   let p6:=nn (fun hu=>k541 hu a4)
   let p7:=fun hu=>k310 p6 hu
   let p8:=nn (fun hu=>k77 p5 p7 hu)
   let p9:=fun hu=>k358 p8 hu
   let p10:=nn (fun hu=>k87 p3 hu p9)
   let p11:=fun hu=>k367 hu p10
   let p12:=fun hu=>k303 p2 hu
   let p13:=nn (fun hu=>k94 p12 a1 hu)
   let p14:=fun hu=>k371 hu p13
   let p15:=nn (fun hu=>k82 hu p11 p14)
   let p16:=fun hu=>k222 hu p15
   let p17:=fun hu=>k218 hu a0
   let p18:=nn (fun hu=>k25 p16 hu p17)
   let p19:=fun hu=>k220 p18 hu
   let p20:=fun hu=>k323 hu a4
   let p21:=nn (fun hu=>k55 hu p19 p20)
   let p22:=fun hu=>k315 p21 hu
   let p23:=fun hu=>k250 a0 hu
   let p24:=nn (fun hu=>k79 p22 hu p23)
   let p25:=fun hu=>k346 hu p24
   let p26:=fun hu=>k350 hu a4
   let p27:=nn (fun hu=>k68 hu p25 p26)
   let p28:=fun hu=>k175 hu p27
   let p29:=fun hu=>k283 hu a2
   let p30:=fun hu=>k174 hu a0
   let p31:=nn (fun hu=>k522 p28 p29 hu p30 p26)
   let p32:=fun hu=>k288 hu p31
   let p33:=fun hu=>k430 hu p28 p29 p26
   let p34:=fun hu=>k238 a0 hu
   let p35:=fun hu=>k352 a2 hu
   let p36:=nn (fun hu=>k433 p32 p33 hu p34 p35)
   let p37:=fun hu=>k139 p36 hu
   let p38:=nn (fun hu=>k46 p37 hu a3)
   let p39:=fun hu=>k306 p2 hu
   let p40:=fun hu=>k375 hu p31
   let p41:=nn (fun hu=>k84 p40 p35 hu)
   let p42:=fun hu=>k380 p41 hu
   let p43:=nn (fun hu=>k100 p39 hu p42)
   k292 p38 p43
  have k552:c 51 ≠ 1 → c 39 = 1 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k461 hu a3
   let p1:=fun hu=>k540 hu p0
   let p2:=fun hu=>k508 hu a3
   let p3:=fun hu=>k296 hu a2
   let p4:=fun hu=>k551 hu a0 a1 p3 a3
   let p5:=nn (fun hu=>k30 p2 hu p4)
   let p6:=fun hu=>k542 hu p5 a0 a2 a3
   let p7:=nn (fun hu=>k511 hu p1 a1 p5 p6 a3)
   let p8:=fun hu=>k369 hu p7
   let p9:=nn (fun hu=>k524 hu p8 a0 a1 p6)
   let p10:=fun hu=>k96 p7 hu
   let p11:=fun hu=>k352 a1 hu
   let p12:=nn (fun hu=>k426 p5 p8 p10 p11 hu a2 a3)
   k308 p9 p12
  have k553:c 18 = 1 → c 51 = 1 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k461 hu a2
   let p2:=fun hu=>k540 hu p1
   let p3:=nn (fun hu=>k541 hu a2)
   let p4:=fun hu=>k310 p3 hu
   let p5:=nn (fun hu=>k77 p2 p4 hu)
   let p6:=fun hu=>k331 hu p5
   let p7:=nn (fun hu=>k62 hu p0 p6)
   let p8:=fun hu=>k230 hu p7
   let p9:=fun hu=>k381 hu
   let p10:=fun hu=>k173 hu a0
   let p11:=fun hu=>k31 hu a0
   let p12:=nn (fun hu=>k441 a1 hu p10 p11 a2)
   let p13:=fun hu=>k342 hu p12
   let p14:=fun hu=>k246 a0 hu
   let p15:=nn (fun hu=>k65 p13 p14 hu)
   let p16:=fun hu=>k166 hu p15
   let p17:=nn (fun hu=>k14 p9 hu p16)
   let p18:=fun hu=>k163 p17 hu
   let p19:=fun hu=>k388 hu
   let p20:=fun hu=>k254 hu p5
   let p21:=nn (fun hu=>k33 hu p19 p20)
   let p22:=fun hu=>k251 p21 hu
   let p23:=fun hu=>k464 hu p22 p1
   let p24:=fun hu=>k462 hu p22 p1
   let p25:=fun hu=>k466 hu p23 p24
   let p26:=fun hu=>k468 hu p25 p24
   let p27:=fun hu=>k510 hu p26
   k29 p8 p18 p27
  have k554:c 39 = 1 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k283 hu a0
   let p1:=fun hu=>k352 a0 hu
   let p2:=nn (fun hu=>k552 hu a0 a1 a2)
   let p3:=fun hu=>k97 p2 hu
   let p4:=fun hu=>k508 hu a2
   let p5:=fun hu=>k553 hu p2 a2
   let p6:=nn (fun hu=>k30 p4 p5 hu)
   let p7:=fun hu=>k296 hu a1
   let p8:=nn (fun hu=>k429 p3 p6 p4 hu a0 p7 a2)
   let p9:=fun hu=>k380 hu p8
   let p10:=nn (fun hu=>k84 hu p1 p9)
   let p11:=fun hu=>k375 p10 hu
   let p12:=fun hu=>k174 hu p6
   let p13:=fun hu=>k350 hu a2
   let p14:=nn (fun hu=>k522 hu p0 p11 p12 p13)
   let p15:=fun hu=>k319 hu p2
   let p16:=fun hu=>k323 hu a2
   let p17:=nn (fun hu=>k55 hu p15 p16)
   let p18:=fun hu=>k315 p17 hu
   let p19:=fun hu=>k250 p6 hu
   let p20:=nn (fun hu=>k79 p18 hu p19)
   let p21:=fun hu=>k346 hu p20
   let p22:=nn (fun hu=>k68 hu p21 p13)
   k175 p14 p22
  have k555:c 51 = 1 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k461 hu a2
   let p1:=fun hu=>k540 hu p0
   let p2:=fun hu=>k508 hu a2
   let p3:=fun hu=>k553 hu a0 a2
   let p4:=nn (fun hu=>k30 p2 p3 hu)
   let p5:=fun hu=>k113 hu a0
   let p6:=fun hu=>k120 hu a2
   let p7:=nn (fun hu=>k2 hu p5 p6)
   let p8:=fun hu=>k115 p7 hu
   let p9:=fun hu=>k554 hu a1 a2
   let p10:=nn (fun hu=>k541 hu a2)
   let p11:=fun hu=>k208 hu p10
   let p12:=fun hu=>k319 hu a0
   let p13:=fun hu=>k323 hu a2
   let p14:=nn (fun hu=>k55 hu p12 p13)
   let p15:=fun hu=>k315 p14 hu
   let p16:=fun hu=>k250 p4 hu
   let p17:=nn (fun hu=>k79 p15 hu p16)
   let p18:=fun hu=>k346 hu p17
   let p19:=fun hu=>k350 hu a2
   let p20:=nn (fun hu=>k68 hu p18 p19)
   let p21:=fun hu=>k279 hu p20
   let p22:=fun hu=>k162 hu a2
   let p23:=fun hu=>k495 hu p11 p21 p22
   let p24:=nn (fun hu=>k72 hu p9 p23)
   let p25:=fun hu=>k210 hu p24
   let p26:=fun hu=>k520 hu p1 a1 p4 p8 p25 a2
   let p27:=fun hu=>k351 p24 hu
   let p28:=fun hu=>k297 hu p24
   let p29:=fun hu=>k238 p4 hu
   let p30:=fun hu=>k174 hu p4
   let p31:=fun hu=>k550 hu a1 a2
   let p32:=nn (fun hu=>k531 p26 p27 p28 p16 p29 p30 hu p31 a2)
   let p33:=fun hu=>k296 hu a1
   let p34:=nn (fun hu=>k535 p24 p4 p1 a1 hu p33 p25 p31 a2)
   k7 p32 p34
  have k556:c 44 = 1 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k541 hu a2)
   let p1:=fun hu=>k208 hu p0
   let p2:=fun hu=>k508 hu a2
   let p3:=fun hu=>k323 hu a2
   let p4:=nn (fun hu=>k406 a0 hu p2 p3)
   let p5:=fun hu=>k223 p4 hu
   let p6:=fun hu=>k316 hu a0
   let p7:=nn (fun hu=>k55 hu p6 p3)
   let p8:=fun hu=>k219 hu p7
   let p9:=fun hu=>k318 p7 hu
   let p10:=fun hu=>k555 hu a1 a2
   let p11:=nn (fun hu=>k94 p9 p10 hu)
   let p12:=fun hu=>k305 hu p11
   let p13:=fun hu=>k554 hu a1 a2
   let p14:=fun hu=>k346 hu a0
   let p15:=fun hu=>k350 hu a2
   let p16:=nn (fun hu=>k68 hu p14 p15)
   let p17:=fun hu=>k279 hu p16
   let p18:=fun hu=>k162 hu a2
   let p19:=fun hu=>k495 hu p1 p17 p18
   let p20:=nn (fun hu=>k72 hu p13 p19)
   let p21:=fun hu=>k210 hu p20
   k519 p1 p5 p8 p12 p13 p21 a2
  have k557:c 14 = 0 → c 18 = 2 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=fun hu=>k554 hu a2 a3
   let p2:=nn (fun hu=>k72 p0 p1 hu)
   let p3:=fun hu=>k461 hu a3
   let p4:=fun hu=>k540 hu p3
   let p5:=nn (fun hu=>k541 hu a3)
   let p6:=fun hu=>k310 p5 hu
   let p7:=nn (fun hu=>k77 p4 p6 hu)
   let p8:=fun hu=>k358 p7 hu
   let p9:=fun hu=>k284 hu p2
   let p10:=fun hu=>k174 hu a1
   let p11:=fun hu=>k299 hu p2
   let p12:=fun hu=>k32 hu a1
   let p13:=fun hu=>k408 hu p8 p9 p10 p11 p12 a3
   let p14:=fun hu=>k250 a1 hu
   let p15:=fun hu=>k218 hu a1
   let p16:=fun hu=>k555 hu a2 a3
   let p17:=nn (fun hu=>k549 p2 p13 hu p14 p15 p16 a3)
   let p18:=fun hu=>k213 a0 hu
   let p19:=nn (fun hu=>k87 p18 hu p8)
   k301 p17 p19
  have k558:c 18 = 2 → c 56 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k556 hu a1 a2
   let p1:=fun hu=>k554 hu a1 a2
   let p2:=fun hu=>k557 hu a0 a1 a2
   let p3:=fun hu=>k162 hu a2
   let p4:=fun hu=>k407 hu p1 p2 p3
   let p5:=fun hu=>k32 hu a0
   let p6:=fun hu=>k241 a0 hu
   let p7:=fun hu=>k350 hu a2
   let p8:=fun hu=>k415 hu p0 p4 p5 p6 p7
   let p9:=fun hu=>k461 hu a2
   let p10:=fun hu=>k540 hu p9
   let p11:=nn (fun hu=>k530 hu p10 a0 p1 p2 a2)
   let p12:=fun hu=>k351 p11 hu
   let p13:=fun hu=>k297 hu p11
   let p14:=fun hu=>k250 a0 hu
   let p15:=fun hu=>k238 a0 hu
   let p16:=fun hu=>k174 hu a0
   let p17:=fun hu=>k296 hu a1
   let p18:=fun hu=>k550 hu a1 a2
   let p19:=nn (fun hu=>k535 p11 a0 p10 a1 hu p17 p2 p18 a2)
   let p20:=fun hu=>k7 hu p19
   k531 p8 p12 p13 p14 p15 p16 p20 p18 a2
  have k559:c 56 = 2 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k554 hu a0 a1
   let p1:=fun hu=>k508 hu a1
   let p2:=fun hu=>k558 hu a0 a1
   let p3:=nn (fun hu=>k30 p1 hu p2)
   let p4:=fun hu=>k555 hu a0 a1
   let p5:=fun hu=>k542 hu p3 p4 a0 a1
   let p6:=nn (fun hu=>k541 hu a1)
   let p7:=fun hu=>k208 hu p6
   let p8:=nn (fun hu=>k22 p5 p7 hu)
   let p9:=fun hu=>k212 p8 hu
   let p10:=nn (fun hu=>k72 hu p0 p9)
   let p11:=fun hu=>k297 hu p10
   let p12:=fun hu=>k240 p3 hu
   let p13:=fun hu=>k329 hu a0
   let p14:=nn (fun hu=>k59 hu p12 p13)
   let p15:=fun hu=>k142 hu p14
   let p16:=fun hu=>k556 hu a0 a1
   let p17:=fun hu=>k543 hu p5 p16 p13 a1
   let p18:=fun hu=>k217 hu p3
   let p19:=fun hu=>k162 hu a1
   let p20:=fun hu=>k407 hu p0 p5 p19
   let p21:=fun hu=>k350 hu a1
   let p22:=nn (fun hu=>k513 hu p20 p0 p3 p15 p17 p21)
   let p23:=fun hu=>k380 p22 hu
   let p24:=fun hu=>k296 hu a0
   let p25:=nn (fun hu=>k418 p10 p15 p17 p18 p23 hu p24 a1)
   let p26:=fun hu=>k301 hu p25
   let p27:=nn (fun hu=>k50 p11 p26 hu)
   let p28:=fun hu=>k323 hu a1
   let p29:=nn (fun hu=>k488 p25 p11 p4 hu p28)
   let p30:=fun hu=>k222 p29 hu
   let p31:=nn (fun hu=>k426 p3 p30 hu p17 p23 a0 a1)
   k305 p27 p31
  have k560:c 44 ≠ 1 → c 48 ≠ 0 → c 25 ≠ 0 → c 14 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k541 hu a4)
   let p1:=fun hu=>k313 p0 hu
   let p2:=fun hu=>k559 hu a4
   let p3:=nn (fun hu=>k104 hu p1 p2)
   let p4:=fun hu=>k327 hu p3
   let p5:=fun hu=>k508 hu a4
   let p6:=fun hu=>k336 hu p3
   let p7:=fun hu=>k461 hu a4
   let p8:=fun hu=>k540 hu p7
   let p9:=fun hu=>k310 p0 hu
   let p10:=nn (fun hu=>k77 p8 p9 hu)
   let p11:=fun hu=>k335 hu p10
   let p12:=nn (fun hu=>k63 p6 hu p11)
   let p13:=fun hu=>k243 hu p12
   let p14:=nn (fun hu=>k30 p5 p13 hu)
   let p15:=fun hu=>k241 p14 hu
   let p16:=nn (fun hu=>k59 p4 hu p15)
   let p17:=fun hu=>k143 hu p16
   let p18:=fun hu=>k350 hu a4
   let p19:=fun hu=>k415 hu a0 a2 p5 p15 p18
   let p20:=nn (fun hu=>k84 a1 p19 hu)
   let p21:=fun hu=>k147 hu p20
   let p22:=nn (fun hu=>k6 hu p17 p21)
   let p23:=nn (fun hu=>k414 p14 hu a0 a2 p18)
   let p24:=fun hu=>k289 hu p23
   let p25:=fun hu=>k238 p14 hu
   let p26:=nn (fun hu=>k44 hu p24 p25)
   k136 p22 p26
  have k561:c 14 ≠ 0 → c 39 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k541 hu a2)
   let p1:=fun hu=>k208 hu p0
   let p2:=fun hu=>k162 hu a2
   let p3:=fun hu=>k407 hu a1 a0 p2
   let p4:=fun hu=>k495 hu p1 p3 p2
   let p5:=nn (fun hu=>k72 hu a1 p4)
   let p6:=fun hu=>k351 p5 hu
   let p7:=nn (fun hu=>k560 hu p6 p3 a0 a2)
   let p8:=fun hu=>k316 hu p7
   let p9:=fun hu=>k323 hu a2
   let p10:=nn (fun hu=>k55 hu p8 p9)
   let p11:=fun hu=>k318 p10 hu
   let p12:=fun hu=>k508 hu a2
   let p13:=nn (fun hu=>k406 p7 hu p12 p9)
   let p14:=fun hu=>k223 p13 hu
   let p15:=fun hu=>k26 hu p13
   let p16:=nn (fun hu=>k519 p1 p14 p15 hu a1 a0 a2)
   let p17:=fun hu=>k305 p16 hu
   let p18:=nn (fun hu=>k94 p11 hu p17)
   let p19:=fun hu=>k113 hu p18
   let p20:=fun hu=>k120 hu a2
   let p21:=nn (fun hu=>k2 hu p19 p20)
   let p22:=fun hu=>k115 p21 hu
   let p23:=fun hu=>k308 p16 hu
   let p24:=nn (fun hu=>k100 p22 hu p23)
   let p25:=fun hu=>k379 hu p24
   let p26:=fun hu=>k297 hu p5
   let p27:=fun hu=>k80 p7 hu
   let p28:=fun hu=>k313 p0 hu
   let p29:=fun hu=>k559 hu a2
   let p30:=nn (fun hu=>k104 hu p28 p29)
   let p31:=fun hu=>k336 hu p30
   let p32:=fun hu=>k461 hu a2
   let p33:=fun hu=>k540 hu p32
   let p34:=fun hu=>k310 p0 hu
   let p35:=nn (fun hu=>k77 p33 p34 hu)
   let p36:=fun hu=>k335 hu p35
   let p37:=nn (fun hu=>k63 p31 hu p36)
   let p38:=fun hu=>k243 hu p37
   let p39:=nn (fun hu=>k30 p12 p38 hu)
   let p40:=fun hu=>k238 p39 hu
   let p41:=fun hu=>k174 hu p39
   let p42:=fun hu=>k109 p21 hu
   let p43:=nn (fun hu=>k531 p25 p6 p26 p27 p40 p41 hu p42 a2)
   let p44:=fun hu=>k292 hu p24
   let p45:=fun hu=>k327 hu p30
   let p46:=nn (fun hu=>k507 p0 p42 p44 hu p45)
   k8 p43 p46
  have k562:c 39 ≠ 1 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k561 hu a0 a1)
   let p1:=fun hu=>k210 p0 hu
   let p2:=nn (fun hu=>k72 p1 a0 hu)
   let p3:=fun hu=>k23 p0 hu
   let p4:=fun hu=>k162 hu a1
   let p5:=nn (fun hu=>k495 p2 p3 hu p4)
   let p6:=fun hu=>k279 p5 hu
   let p7:=fun hu=>k350 hu a1
   let p8:=nn (fun hu=>k68 p6 hu p7)
   let p9:=fun hu=>k346 p8 hu
   let p10:=fun hu=>k508 hu a1
   let p11:=nn (fun hu=>k541 hu a1)
   let p12:=fun hu=>k313 p11 hu
   let p13:=fun hu=>k559 hu a1
   let p14:=nn (fun hu=>k104 hu p12 p13)
   let p15:=fun hu=>k336 hu p14
   let p16:=fun hu=>k461 hu a1
   let p17:=fun hu=>k540 hu p16
   let p18:=fun hu=>k310 p11 hu
   let p19:=nn (fun hu=>k77 p17 p18 hu)
   let p20:=fun hu=>k335 hu p19
   let p21:=nn (fun hu=>k63 p15 hu p20)
   let p22:=fun hu=>k243 hu p21
   let p23:=nn (fun hu=>k30 p10 p22 hu)
   let p24:=fun hu=>k250 p23 hu
   let p25:=nn (fun hu=>k79 hu p9 p24)
   let p26:=fun hu=>k315 hu p25
   let p27:=fun hu=>k213 p0 hu
   let p28:=fun hu=>k358 p19 hu
   let p29:=nn (fun hu=>k87 p27 hu p28)
   let p30:=fun hu=>k367 hu p29
   let p31:=fun hu=>k301 hu p29
   let p32:=fun hu=>k218 hu p23
   let p33:=nn (fun hu=>k549 p2 p30 p31 p24 p32 hu a1)
   let p34:=fun hu=>k319 hu p33
   let p35:=fun hu=>k323 hu a1
   k55 p26 p34 p35
  have k563:c 44 = 0 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k345 hu a0
   let p1:=fun hu=>k350 hu a1
   let p2:=nn (fun hu=>k68 p0 hu p1)
   let p3:=fun hu=>k176 hu p2
   let p4:=fun hu=>k248 hu a0
   let p5:=nn (fun hu=>k541 hu a1)
   let p6:=fun hu=>k313 p5 hu
   let p7:=fun hu=>k559 hu a1
   let p8:=nn (fun hu=>k104 hu p6 p7)
   let p9:=fun hu=>k336 hu p8
   let p10:=fun hu=>k461 hu a1
   let p11:=fun hu=>k540 hu p10
   let p12:=fun hu=>k310 p5 hu
   let p13:=nn (fun hu=>k77 p11 p12 hu)
   let p14:=fun hu=>k335 hu p13
   let p15:=nn (fun hu=>k63 p9 hu p14)
   let p16:=fun hu=>k243 hu p15
   let p17:=nn (fun hu=>k30 p4 p16 hu)
   let p18:=fun hu=>k174 hu p17
   let p19:=nn (fun hu=>k16 hu p3 p18)
   let p20:=fun hu=>k178 p19 hu
   let p21:=fun hu=>k327 hu p8
   let p22:=fun hu=>k241 p17 hu
   let p23:=nn (fun hu=>k59 p21 hu p22)
   let p24:=fun hu=>k143 hu p23
   let p25:=fun hu=>k315 hu a0
   let p26:=fun hu=>k323 hu a1
   let p27:=nn (fun hu=>k55 p25 hu p26)
   let p28:=fun hu=>k319 p27 hu
   let p29:=nn (fun hu=>k562 hu a1)
   let p30:=nn (fun hu=>k551 p17 p28 p29 hu a1)
   let p31:=fun hu=>k141 hu p30
   let p32:=nn (fun hu=>k6 hu p24 p31)
   let p33:=fun hu=>k136 p32 hu
   let p34:=fun hu=>k238 p17 hu
   let p35:=nn (fun hu=>k44 p33 hu p34)
   let p36:=fun hu=>k289 p35 hu
   let p37:=fun hu=>k145 p32 hu
   let p38:=fun hu=>k352 p29 hu
   let p39:=nn (fun hu=>k84 p37 p38 hu)
   let p40:=fun hu=>k377 p39 hu
   k90 p20 p36 p40
  have k564:c 51 ≠ 1 → c 49 = 1 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k563 hu a2
   let p1:=fun hu=>k508 hu a2
   let p2:=nn (fun hu=>k541 hu a2)
   let p3:=fun hu=>k313 p2 hu
   let p4:=fun hu=>k559 hu a2
   let p5:=nn (fun hu=>k104 hu p3 p4)
   let p6:=fun hu=>k336 hu p5
   let p7:=fun hu=>k461 hu a2
   let p8:=fun hu=>k540 hu p7
   let p9:=fun hu=>k357 hu a1
   let p10:=nn (fun hu=>k77 p8 p9 hu)
   let p11:=fun hu=>k335 hu p10
   let p12:=nn (fun hu=>k63 p6 hu p11)
   let p13:=fun hu=>k243 hu p12
   let p14:=nn (fun hu=>k30 p1 p13 hu)
   let p15:=fun hu=>k250 p14 hu
   let p16:=nn (fun hu=>k79 p0 hu p15)
   let p17:=fun hu=>k323 hu a2
   let p18:=nn (fun hu=>k406 p16 hu p1 p17)
   let p19:=fun hu=>k26 hu p18
   let p20:=nn (fun hu=>k488 a1 hu a0 p19 p17)
   let p21:=fun hu=>k306 p20 hu
   let p22:=nn (fun hu=>k562 hu a2)
   let p23:=nn (fun hu=>k551 p14 a0 p22 hu a2)
   let p24:=fun hu=>k49 hu p23
   let p25:=fun hu=>k141 hu p23
   let p26:=fun hu=>k327 hu p5
   let p27:=nn (fun hu=>k507 p2 hu p24 p25 p26)
   let p28:=fun hu=>k109 hu p27
   let p29:=fun hu=>k120 hu a2
   let p30:=nn (fun hu=>k2 p28 hu p29)
   let p31:=fun hu=>k116 p30 hu
   let p32:=fun hu=>k293 p23 hu
   k100 p21 p31 p32
  have k565:c 51 = 1 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k562 hu a1)
   let p1:=fun hu=>k352 p0 hu
   let p2:=fun hu=>k563 hu a1
   let p3:=fun hu=>k508 hu a1
   let p4:=fun hu=>k553 hu a0 a1
   let p5:=nn (fun hu=>k30 p3 p4 hu)
   let p6:=fun hu=>k250 p5 hu
   let p7:=nn (fun hu=>k79 p2 hu p6)
   let p8:=fun hu=>k97 a0 hu
   let p9:=fun hu=>k283 hu p0
   let p10:=fun hu=>k113 hu a0
   let p11:=fun hu=>k120 hu a1
   let p12:=nn (fun hu=>k2 hu p10 p11)
   let p13:=fun hu=>k109 p12 hu
   let p14:=nn (fun hu=>k541 hu a1)
   let p15:=fun hu=>k262 hu p14
   let p16:=nn (fun hu=>k35 p13 p15 hu)
   let p17:=fun hu=>k260 p16 hu
   let p18:=nn (fun hu=>k427 p7 p8 p1 p9 hu p3 p17 a1)
   let p19:=fun hu=>k380 hu p18
   let p20:=nn (fun hu=>k84 hu p1 p19)
   let p21:=fun hu=>k346 hu p7
   let p22:=fun hu=>k350 hu a1
   let p23:=nn (fun hu=>k68 hu p21 p22)
   let p24:=fun hu=>k175 hu p23
   let p25:=fun hu=>k174 hu p5
   let p26:=nn (fun hu=>k522 p24 p9 hu p25 p22)
   k375 p20 p26
  have k566:c 58 = 2 → False :=fun a0=>
   let p0:=fun hu=>k565 hu a0
   let p1:=nn (fun hu=>k562 hu a0)
   let p2:=fun hu=>k564 p0 hu a0
   let p3:=fun hu=>k461 hu a0
   let p4:=fun hu=>k540 hu p3
   let p5:=nn (fun hu=>k541 hu a0)
   let p6:=fun hu=>k310 p5 hu
   let p7:=nn (fun hu=>k77 p4 p6 hu)
   let p8:=fun hu=>k358 p7 hu
   let p9:=nn (fun hu=>k87 hu p2 p8)
   let p10:=fun hu=>k213 hu p9
   let p11:=nn (fun hu=>k412 p1 hu p10 p2)
   let p12:=fun hu=>k305 p11 hu
   let p13:=nn (fun hu=>k94 hu p0 p12)
   let p14:=fun hu=>k318 hu p13
   let p15:=fun hu=>k563 hu a0
   let p16:=fun hu=>k508 hu a0
   let p17:=fun hu=>k313 p5 hu
   let p18:=fun hu=>k559 hu a0
   let p19:=nn (fun hu=>k104 hu p17 p18)
   let p20:=fun hu=>k336 hu p19
   let p21:=fun hu=>k335 hu p7
   let p22:=nn (fun hu=>k63 p20 hu p21)
   let p23:=fun hu=>k243 hu p22
   let p24:=nn (fun hu=>k30 p16 p23 hu)
   let p25:=fun hu=>k250 p24 hu
   let p26:=nn (fun hu=>k79 p15 hu p25)
   let p27:=fun hu=>k316 hu p26
   let p28:=fun hu=>k323 hu a0
   k55 p14 p27 p28
  have k567:c 4 = 0 → c 50 ≠ 0 → c 26 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k136 a0 hu
   let p1:=nn (fun hu=>k44 p0 hu a2)
   let p2:=fun hu=>k289 p1 hu
   let p3:=fun hu=>k145 a0 hu
   let p4:=nn (fun hu=>k84 p3 a3 hu)
   let p5:=fun hu=>k377 p4 hu
   k90 a1 p2 p5
  have k568:c 28 = 0 → c 0 ≠ 0 → c 54 ≠ 2 → c 51 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 a0 hu
   let p1:=nn (fun hu=>k100 p0 hu a2)
   let p2:=fun hu=>k116 hu p1
   let p3:=fun hu=>k303 a0 hu
   let p4:=nn (fun hu=>k94 p3 a3 hu)
   let p5:=fun hu=>k114 hu p4
   k2 a1 p2 p5
  have k569:c 50 = 0 → c 6 ≠ 0 → c 9 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 hu a0
   let p1:=nn (fun hu=>k16 p0 hu a2)
   let p2:=fun hu=>k176 p1 hu
   let p3:=fun hu=>k285 hu a0
   let p4:=nn (fun hu=>k42 p3 a3 hu)
   let p5:=fun hu=>k281 p4 hu
   let p6:=nn (fun hu=>k68 hu p2 p5)
   let p7:=fun hu=>k348 p6 hu
   let p8:=fun hu=>k159 hu p4
   let p9:=nn (fun hu=>k10 a1 hu p8)
   let p10:=fun hu=>k161 p9 hu
   let p11:=fun hu=>k566 hu
   k108 p7 p10 p11
  have k570:c 21 = 0 → c 42 ≠ 1 → c 56 ≠ 2 → c 4 ≠ 2 → c 18 = 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k261 a0 hu
   let p1:=fun hu=>k154 hu a0
   let p2:=fun hu=>k174 hu a4
   let p3:=fun hu=>k283 hu a5
   let p4:=fun hu=>k569 hu p1 p2 p3
   let p5:=fun hu=>k238 a4 hu
   let p6:=fun hu=>k352 a5 hu
   let p7:=fun hu=>k567 hu p4 p5 p6
   let p8:=nn (fun hu=>k6 p7 hu a3)
   let p9:=fun hu=>k143 p8 hu
   let p10:=fun hu=>k241 a4 hu
   let p11:=nn (fun hu=>k59 hu p9 p10)
   let p12:=fun hu=>k327 p11 hu
   let p13:=nn (fun hu=>k104 p12 hu a2)
   let p14:=fun hu=>k313 hu p13
   let p15:=nn (fun hu=>k53 p0 p14 hu)
   let p16:=fun hu=>k244 a4 hu
   let p17:=fun hu=>k529 hu p16 p12 p14
   let p18:=nn (fun hu=>k77 p17 a1 hu)
   k311 p15 p18
  have k571:c 4 = 0 → c 27 ≠ 2 → c 26 ≠ 2 → c 9 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=nn (fun hu=>k46 p0 hu a1)
   let p2:=fun hu=>k292 p1 hu
   let p3:=fun hu=>k145 a0 hu
   let p4:=fun hu=>k352 a4 hu
   let p5:=nn (fun hu=>k84 p3 p4 hu)
   let p6:=fun hu=>k380 p5 hu
   let p7:=nn (fun hu=>k100 hu p2 p6)
   let p8:=fun hu=>k115 hu p7
   let p9:=nn (fun hu=>k567 a0 hu a2 p4)
   let p10:=fun hu=>k283 hu a4
   let p11:=nn (fun hu=>k569 p9 hu a3 p10)
   let p12:=fun hu=>k160 p11 hu
   let p13:=fun hu=>k566 hu
   let p14:=nn (fun hu=>k108 p12 hu p13)
   let p15:=fun hu=>k119 hu p14
   let p16:=fun hu=>k154 p11 hu
   let p17:=fun hu=>k259 hu p1
   let p18:=nn (fun hu=>k35 p16 p17 hu)
   let p19:=fun hu=>k111 hu p18
   k2 p8 p15 p19
  have k572:c 50 = 0 → c 4 ≠ 0 → c 26 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k288 hu a0
   let p1:=fun hu=>k92 a0 hu
   k433 p0 p1 a1 a2 a3
  have k573:c 42 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k540 a0 hu)
   let p1:=fun hu=>k398 hu p0
   let p2:=fun hu=>k436 hu p0
   let p3:=fun hu=>k330 hu a0
   let p4:=fun hu=>k391 hu
   let p5:=nn (fun hu=>k62 p3 p4 hu)
   let p6:=fun hu=>k231 hu p5
   let p7:=fun hu=>k435 hu p6
   k475 p1 p2 p7
  have k574:c 21 ≠ 0 → c 21 ≠ 1 → c 6 ≠ 0 → c 4 ≠ 0 → c 15 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k573 hu
   let p1:=nn (fun hu=>k35 a0 a1 hu)
   let p2:=fun hu=>k156 hu p1
   let p3:=nn (fun hu=>k10 a2 hu p2)
   let p4:=fun hu=>k161 p3 hu
   let p5:=fun hu=>k566 hu
   let p6:=nn (fun hu=>k108 hu p4 p5)
   let p7:=fun hu=>k321 hu p6
   let p8:=fun hu=>k298 hu a5
   let p9:=fun hu=>k118 hu p6
   let p10:=fun hu=>k111 hu p1
   let p11:=nn (fun hu=>k2 p9 hu p10)
   let p12:=fun hu=>k352 a5 hu
   let p13:=nn (fun hu=>k443 p11 a0 hu a3 p12)
   let p14:=fun hu=>k308 hu p13
   let p15:=nn (fun hu=>k50 hu p8 p14)
   let p16:=fun hu=>k303 p15 hu
   let p17:=fun hu=>k113 p11 hu
   let p18:=nn (fun hu=>k94 p16 p17 hu)
   let p19:=fun hu=>k320 hu p18
   let p20:=nn (fun hu=>k55 p7 hu p19)
   let p21:=nn (fun hu=>k525 p20 a4 a5 a3 hu a0 p10)
   let p22:=nn (fun hu=>k437 p21 a0 hu p2)
   let p23:=fun hu=>k310 p22 hu
   let p24:=nn (fun hu=>k77 p0 p23 hu)
   let p25:=fun hu=>k300 p15 hu
   let p26:=fun hu=>k220 hu p20
   let p27:=nn (fun hu=>k25 hu p26 a4)
   let p28:=fun hu=>k222 p27 hu
   let p29:=fun hu=>k371 hu p18
   let p30:=nn (fun hu=>k82 p28 hu p29)
   let p31:=fun hu=>k367 p30 hu
   let p32:=nn (fun hu=>k87 p25 p31 hu)
   k358 p24 p32
  have k575:c 21 = 0 → c 54 ≠ 0 → c 27 ≠ 2 → c 4 ≠ 0 → c 18 = 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k261 a0 hu
   let p1:=fun hu=>k573 hu
   let p2:=fun hu=>k258 a0 hu
   let p3:=nn (fun hu=>k46 p2 hu a2)
   let p4:=fun hu=>k292 p3 hu
   let p5:=nn (fun hu=>k100 a1 p4 hu)
   let p6:=fun hu=>k308 hu p5
   let p7:=nn (fun hu=>k50 hu a5 p6)
   let p8:=fun hu=>k300 p7 hu
   let p9:=fun hu=>k109 hu a0
   let p10:=fun hu=>k117 hu p5
   let p11:=nn (fun hu=>k2 p9 hu p10)
   let p12:=fun hu=>k119 p11 hu
   let p13:=fun hu=>k566 hu
   let p14:=nn (fun hu=>k108 hu p12 p13)
   let p15:=fun hu=>k321 hu p14
   let p16:=fun hu=>k303 p7 hu
   let p17:=fun hu=>k113 p11 hu
   let p18:=nn (fun hu=>k94 p16 p17 hu)
   let p19:=fun hu=>k320 hu p18
   let p20:=nn (fun hu=>k55 p15 hu p19)
   let p21:=fun hu=>k220 hu p20
   let p22:=fun hu=>k218 hu a4
   let p23:=nn (fun hu=>k25 hu p21 p22)
   let p24:=fun hu=>k222 p23 hu
   let p25:=fun hu=>k371 hu p18
   let p26:=nn (fun hu=>k82 p24 hu p25)
   let p27:=fun hu=>k367 p26 hu
   let p28:=nn (fun hu=>k87 p8 p27 hu)
   let p29:=fun hu=>k358 hu p28
   let p30:=nn (fun hu=>k77 p1 hu p29)
   let p31:=fun hu=>k310 hu p30
   let p32:=nn (fun hu=>k53 p0 p31 hu)
   let p33:=fun hu=>k32 hu a4
   let p34:=fun hu=>k334 hu p30
   let p35:=nn (fun hu=>k448 p3 p33 a3 p34 hu)
   k314 p32 p35
  have k576:c 7 = 2 → c 24 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k164 a0 hu
   let p1:=fun hu=>k435 hu p0
   let p2:=fun hu=>k384 hu
   let p3:=fun hu=>k148 hu a0
   let p4:=nn (fun hu=>k9 hu p2 p3)
   let p5:=fun hu=>k149 p4 hu
   let p6:=nn (fun hu=>k41 p5 a1 hu)
   let p7:=fun hu=>k482 p1 hu
   let p8:=nn (fun hu=>k477 p6 p7 hu)
   let p9:=fun hu=>k398 hu p8
   let p10:=nn (fun hu=>k403 p1 hu p9)
   let p11:=nn (fun hu=>k434 p10 hu p9)
   k436 p11 p8
  have k577:c 6 ≠ 0 → c 21 ≠ 0 → c 4 ≠ 0 → c 18 = 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k218 hu a3
   let p1:=nn (fun hu=>k574 a1 hu a0 a2 p0 a4)
   let p2:=fun hu=>k110 hu p1
   let p3:=fun hu=>k298 hu a4
   let p4:=fun hu=>k211 hu a4
   let p5:=fun hu=>k155 hu p1
   let p6:=nn (fun hu=>k10 a0 p5 hu)
   let p7:=fun hu=>k153 p6 hu
   let p8:=nn (fun hu=>k22 hu p4 p7)
   let p9:=fun hu=>k213 p8 hu
   let p10:=fun hu=>k573 hu
   let p11:=fun hu=>k207 p8 hu
   let p12:=fun hu=>k262 p1 hu
   let p13:=nn (fun hu=>k53 p11 p12 hu)
   let p14:=fun hu=>k311 p13 hu
   let p15:=nn (fun hu=>k77 p10 hu p14)
   let p16:=fun hu=>k357 p15 hu
   let p17:=nn (fun hu=>k87 p9 p16 hu)
   let p18:=fun hu=>k302 hu p17
   let p19:=nn (fun hu=>k50 hu p3 p18)
   let p20:=fun hu=>k303 p19 hu
   let p21:=fun hu=>k381 hu
   let p22:=fun hu=>k277 hu p15
   let p23:=fun hu=>k576 hu p22
   let p24:=nn (fun hu=>k14 p21 hu p23)
   let p25:=fun hu=>k165 p24 hu
   let p26:=fun hu=>k247 a3 hu
   let p27:=nn (fun hu=>k65 hu p25 p26)
   let p28:=fun hu=>k342 p27 hu
   let p29:=fun hu=>k368 hu p17
   let p30:=nn (fun hu=>k82 p28 hu p29)
   let p31:=fun hu=>k370 p30 hu
   let p32:=nn (fun hu=>k94 p20 p31 hu)
   let p33:=fun hu=>k114 hu p32
   let p34:=nn (fun hu=>k2 hu p2 p33)
   let p35:=fun hu=>k118 p34 hu
   let p36:=fun hu=>k223 hu p30
   let p37:=nn (fun hu=>k25 hu p36 p0)
   let p38:=fun hu=>k219 p37 hu
   let p39:=fun hu=>k320 hu p32
   let p40:=nn (fun hu=>k55 p38 hu p39)
   let p41:=fun hu=>k322 p40 hu
   let p42:=fun hu=>k566 hu
   k108 p35 p41 p42
  have k578:c 6 = 0 → c 50 ≠ 0 → c 9 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=nn (fun hu=>k42 p0 a3 hu)
   let p2:=fun hu=>k281 p1 hu
   let p3:=nn (fun hu=>k522 hu a3 a1 a2 p2)
   let p4:=fun hu=>k160 a0 hu
   let p5:=fun hu=>k566 hu
   let p6:=nn (fun hu=>k108 p4 hu p5)
   let p7:=fun hu=>k349 hu p6
   let p8:=nn (fun hu=>k68 hu p7 p2)
   k175 p3 p8
  have k579:c 42 = 1 → c 49 ≠ 0 → c 54 ≠ 2 → c 0 ≠ 0 → c 37 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k277 hu a0
   let p2:=fun hu=>k576 hu p1
   let p3:=nn (fun hu=>k14 p0 hu p2)
   let p4:=fun hu=>k165 p3 hu
   let p5:=nn (fun hu=>k65 hu p4 a4)
   let p6:=fun hu=>k342 p5 hu
   let p7:=fun hu=>k357 a0 hu
   let p8:=nn (fun hu=>k87 a1 p7 hu)
   let p9:=fun hu=>k368 hu p8
   let p10:=nn (fun hu=>k82 p6 hu p9)
   let p11:=fun hu=>k302 hu p8
   let p12:=nn (fun hu=>k50 hu a5 p11)
   let p13:=nn (fun hu=>k568 p12 a3 a2 hu)
   k370 p10 p13
  have k580:c 27 = 2 → c 42 ≠ 1 → c 21 = 0 → c 18 = 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k296 a0 hu
   let p1:=fun hu=>k141 hu a0
   k570 a2 a1 p0 p1 a3 a4
  have k581:c 27 ≠ 2 → c 4 ≠ 0 → c 18 = 2 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k352 a3 hu
   let p1:=fun hu=>k425 hu a1 p0 a0
   let p2:=fun hu=>k298 hu a3
   let p3:=fun hu=>k575 hu p1 a0 a1 a2 p2
   let p4:=nn (fun hu=>k577 hu p3 a1 a2 a3)
   let p5:=fun hu=>k238 a2 hu
   let p6:=fun hu=>k572 hu a1 p5 p0
   let p7:=fun hu=>k174 hu a2
   let p8:=fun hu=>k283 hu a3
   k578 p4 p6 p7 p8
  have k582:c 4 ≠ 0 → c 18 = 2 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k581 hu a0 a1 a2)
   let p1:=fun hu=>k238 a1 hu
   let p2:=fun hu=>k352 a2 hu
   let p3:=fun hu=>k572 hu a0 p1 p2
   let p4:=fun hu=>k174 hu a1
   let p5:=fun hu=>k283 hu a2
   let p6:=fun hu=>k578 hu p3 p4 p5
   let p7:=nn (fun hu=>k577 p6 hu a0 a1 a2)
   let p8:=nn (fun hu=>k580 p0 hu p7 a1 a2)
   let p9:=fun hu=>k293 p0 hu
   let p10:=fun hu=>k109 hu p7
   let p11:=fun hu=>k247 a1 hu
   let p12:=fun hu=>k298 hu a2
   let p13:=nn (fun hu=>k579 p8 hu p9 p10 p11 p12)
   let p14:=fun hu=>k213 hu p13
   let p15:=fun hu=>k211 hu a2
   let p16:=fun hu=>k261 p7 hu
   let p17:=fun hu=>k310 hu p8
   let p18:=nn (fun hu=>k53 p16 p17 hu)
   let p19:=fun hu=>k209 hu p18
   k22 p14 p15 p19
  have k583:c 18 = 2 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k582 hu a0 a1)
   let p1:=fun hu=>k142 p0 hu
   let p2:=fun hu=>k241 a0 hu
   let p3:=nn (fun hu=>k59 p1 hu p2)
   let p4:=fun hu=>k328 p3 hu
   let p5:=fun hu=>k238 a0 hu
   let p6:=fun hu=>k174 hu a0
   let p7:=nn (fun hu=>k571 p0 hu p5 p6 a1)
   let p8:=fun hu=>k296 p7 hu
   let p9:=nn (fun hu=>k104 hu p4 p8)
   let p10:=fun hu=>k312 hu p9
   let p11:=fun hu=>k352 a1 hu
   let p12:=nn (fun hu=>k567 p0 hu p5 p11)
   let p13:=fun hu=>k283 hu a1
   let p14:=nn (fun hu=>k569 p12 hu p6 p13)
   let p15:=fun hu=>k154 p14 hu
   let p16:=fun hu=>k49 hu p7
   let p17:=fun hu=>k8 p0 hu
   let p18:=fun hu=>k507 hu p15 p16 p17 p1
   let p19:=fun hu=>k151 p14 hu
   let p20:=fun hu=>k211 hu a1
   let p21:=nn (fun hu=>k22 p19 p20 hu)
   let p22:=fun hu=>k209 p21 hu
   k53 p10 p18 p22
  have k584:c 18 = 0 → c 6 = 0 → c 29 ≠ 1 → c 56 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k573 hu
   let p1:=fun hu=>k242 a0 hu
   let p2:=fun hu=>k480 hu a3 a2 p1
   let p3:=nn (fun hu=>k77 p0 hu p2)
   let p4:=fun hu=>k357 p3 hu
   let p5:=fun hu=>k151 a1 hu
   let p6:=fun hu=>k211 hu a4
   let p7:=nn (fun hu=>k22 p5 p6 hu)
   let p8:=fun hu=>k215 p7 hu
   let p9:=nn (fun hu=>k87 hu p4 p8)
   let p10:=fun hu=>k366 hu p9
   let p11:=fun hu=>k245 a0 hu
   let p12:=fun hu=>k381 hu
   let p13:=fun hu=>k277 hu p3
   let p14:=fun hu=>k576 hu p13
   let p15:=nn (fun hu=>k14 p12 hu p14)
   let p16:=fun hu=>k165 p15 hu
   let p17:=nn (fun hu=>k65 p11 p16 hu)
   let p18:=fun hu=>k344 p17 hu
   let p19:=nn (fun hu=>k82 p10 hu p18)
   let p20:=fun hu=>k370 p19 hu
   let p21:=nn (fun hu=>k412 a4 hu p5 p4)
   let p22:=fun hu=>k305 p21 hu
   let p23:=nn (fun hu=>k94 hu p20 p22)
   let p24:=fun hu=>k318 hu p23
   let p25:=fun hu=>k160 a1 hu
   let p26:=fun hu=>k508 a0 hu
   let p27:=nn (fun hu=>k108 p25 hu p26)
   let p28:=fun hu=>k322 hu p27
   let p29:=fun hu=>k216 hu a0
   let p30:=fun hu=>k223 hu p19
   let p31:=nn (fun hu=>k25 p29 p30 hu)
   let p32:=fun hu=>k221 p31 hu
   k55 p24 p28 p32
  have k585:c 49 ≠ 1 → c 46 ≠ 2 → c 51 ≠ 0 → c 14 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k211 hu a4
   let p1:=nn (fun hu=>k22 a3 p0 hu)
   let p2:=fun hu=>k215 p1 hu
   let p3:=nn (fun hu=>k87 hu a0 p2)
   let p4:=fun hu=>k366 hu p3
   let p5:=nn (fun hu=>k412 a4 hu a3 a0)
   let p6:=fun hu=>k305 p5 hu
   let p7:=nn (fun hu=>k94 a2 hu p6)
   let p8:=fun hu=>k370 hu p7
   k82 p4 p8 a1
  have k586:c 6 = 0 → c 29 ≠ 1 → c 56 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k160 a0 hu
   let p2:=fun hu=>k541 a1 hu
   let p3:=nn (fun hu=>k108 p1 hu p2)
   let p4:=fun hu=>k322 hu p3
   let p5:=fun hu=>k349 hu p3
   let p6:=fun hu=>k157 a0 hu
   let p7:=fun hu=>k283 hu a3
   let p8:=nn (fun hu=>k42 p6 p7 hu)
   let p9:=fun hu=>k281 p8 hu
   let p10:=nn (fun hu=>k68 hu p5 p9)
   let p11:=fun hu=>k345 p10 hu
   let p12:=fun hu=>k584 hu a0 a1 a2 a3
   let p13:=fun hu=>k583 hu a3
   let p14:=nn (fun hu=>k30 p12 hu p13)
   let p15:=fun hu=>k249 p14 hu
   let p16:=nn (fun hu=>k79 p11 p15 hu)
   let p17:=fun hu=>k317 hu p16
   let p18:=nn (fun hu=>k55 hu p4 p17)
   let p19:=fun hu=>k219 hu p18
   let p20:=fun hu=>k217 hu p14
   let p21:=nn (fun hu=>k25 p19 p20 hu)
   let p22:=fun hu=>k224 p21 hu
   let p23:=fun hu=>k318 p18 hu
   let p24:=fun hu=>k151 a0 hu
   let p25:=nn (fun hu=>k585 hu p22 p23 p24 a3)
   let p26:=fun hu=>k367 hu p25
   let p27:=nn (fun hu=>k82 hu p26 p22)
   let p28:=fun hu=>k342 hu p27
   let p29:=fun hu=>k246 p14 hu
   let p30:=nn (fun hu=>k65 p28 p29 hu)
   let p31:=fun hu=>k166 hu p30
   let p32:=nn (fun hu=>k14 p0 hu p31)
   let p33:=fun hu=>k391 hu
   let p34:=fun hu=>k573 hu
   let p35:=fun hu=>k357 hu p25
   let p36:=nn (fun hu=>k77 p34 p35 hu)
   let p37:=fun hu=>k331 hu p36
   let p38:=nn (fun hu=>k62 hu p33 p37)
   let p39:=fun hu=>k230 hu p38
   let p40:=fun hu=>k388 hu
   let p41:=fun hu=>k254 hu p36
   let p42:=nn (fun hu=>k33 hu p40 p41)
   let p43:=fun hu=>k251 p42 hu
   let p44:=fun hu=>k405 p36 hu
   let p45:=fun hu=>k464 hu p43 p44
   let p46:=fun hu=>k462 hu p43 p44
   let p47:=fun hu=>k466 hu p45 p46
   let p48:=fun hu=>k468 hu p47 p46
   let p49:=fun hu=>k510 hu p48
   let p50:=nn (fun hu=>k29 p39 hu p49)
   k163 p32 p50
  have k587:c 30 = 0 → c 37 ≠ 1 → c 28 ≠ 2 → c 49 ≠ 1 → c 9 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k315 a0 hu
   let p1:=fun hu=>k321 a0 hu
   let p2:=fun hu=>k566 hu
   let p3:=nn (fun hu=>k108 p1 hu p2)
   let p4:=fun hu=>k349 hu p3
   let p5:=nn (fun hu=>k68 a5 p4 hu)
   let p6:=fun hu=>k347 p5 hu
   let p7:=nn (fun hu=>k79 p0 hu p6)
   let p8:=fun hu=>k177 hu p5
   let p9:=nn (fun hu=>k16 hu a4 p8)
   let p10:=fun hu=>k172 p9 hu
   let p11:=fun hu=>k57 a0 hu
   k458 p7 p10 a2 a3 a1 p11
  have k588:c 30 = 1 → c 28 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k319 a0 hu
   let p1:=nn (fun hu=>k568 a1 hu a2 p0)
   let p2:=fun hu=>k322 a0 hu
   let p3:=fun hu=>k566 hu
   let p4:=nn (fun hu=>k108 hu p2 p3)
   k118 p1 p4
  have k589:c 18 = 0 → c 44 ≠ 2 → c 9 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k79 p0 hu a1)
   let p2:=fun hu=>k346 hu p1
   let p3:=fun hu=>k172 hu a0
   let p4:=nn (fun hu=>k16 p3 a2 hu)
   let p5:=fun hu=>k177 p4 hu
   k68 a3 p2 p5
  have k590:c 27 = 2 → c 4 = 0 → c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k573 hu
   let p2:=fun hu=>k211 hu a3
   let p3:=fun hu=>k49 hu a0
   let p4:=fun hu=>k8 a1 hu
   let p5:=fun hu=>k142 a1 hu
   let p6:=fun hu=>k507 hu a2 p3 p4 p5
   let p7:=fun hu=>k296 a0 hu
   let p8:=fun hu=>k586 hu p6 p7 a3
   let p9:=fun hu=>k260 hu a0
   let p10:=nn (fun hu=>k35 a2 hu p9)
   let p11:=fun hu=>k155 hu p10
   let p12:=nn (fun hu=>k10 p8 p11 hu)
   let p13:=fun hu=>k153 p12 hu
   let p14:=nn (fun hu=>k22 hu p2 p13)
   let p15:=fun hu=>k207 p14 hu
   let p16:=nn (fun hu=>k53 p15 p6 hu)
   let p17:=fun hu=>k311 p16 hu
   let p18:=nn (fun hu=>k77 p1 hu p17)
   let p19:=fun hu=>k277 hu p18
   let p20:=fun hu=>k576 hu p19
   let p21:=nn (fun hu=>k14 p0 hu p20)
   let p22:=fun hu=>k165 p21 hu
   let p23:=fun hu=>k213 p14 hu
   let p24:=fun hu=>k357 p18 hu
   let p25:=nn (fun hu=>k87 p23 p24 hu)
   let p26:=fun hu=>k302 hu p25
   let p27:=fun hu=>k283 hu a3
   let p28:=fun hu=>k159 p12 hu
   let p29:=nn (fun hu=>k42 hu p27 p28)
   let p30:=fun hu=>k285 p29 hu
   let p31:=fun hu=>k145 a1 hu
   let p32:=fun hu=>k352 a3 hu
   let p33:=nn (fun hu=>k84 p31 p32 hu)
   let p34:=fun hu=>k377 p33 hu
   let p35:=nn (fun hu=>k90 p30 hu p34)
   let p36:=fun hu=>k179 hu p35
   let p37:=fun hu=>k279 p29 hu
   let p38:=fun hu=>k587 hu p22 p26 p24 p36 p37
   let p39:=fun hu=>k298 hu a3
   let p40:=nn (fun hu=>k50 hu p39 p26)
   let p41:=fun hu=>k293 a0 hu
   let p42:=fun hu=>k588 hu p40 p41
   let p43:=nn (fun hu=>k55 p38 p42 hu)
   let p44:=fun hu=>k317 p43 hu
   let p45:=fun hu=>k589 hu p44 p36 p37
   let p46:=fun hu=>k583 hu a3
   let p47:=nn (fun hu=>k30 p45 hu p46)
   let p48:=fun hu=>k217 hu p47
   let p49:=fun hu=>k221 hu p43
   let p50:=nn (fun hu=>k25 hu p48 p49)
   let p51:=fun hu=>k303 p40 hu
   let p52:=fun hu=>k320 p43 hu
   let p53:=nn (fun hu=>k94 p51 hu p52)
   let p54:=fun hu=>k370 hu p53
   let p55:=fun hu=>k368 hu p25
   let p56:=nn (fun hu=>k82 hu p54 p55)
   k222 p50 p56
  have k591:c 18 = 1 → c 21 = 2 → c 56 ≠ 1 → c 27 ≠ 0 → c 26 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k410 a0 a5 a4 hu)
   let p1:=fun hu=>k329 p0 hu
   let p2:=nn (fun hu=>k104 hu a2 p1)
   let p3:=fun hu=>k336 hu p2
   let p4:=fun hu=>k243 a0 hu
   let p5:=nn (fun hu=>k63 p3 p4 hu)
   let p6:=fun hu=>k573 hu
   let p7:=nn (fun hu=>k453 a1 a3 hu p1)
   let p8:=fun hu=>k310 p7 hu
   let p9:=nn (fun hu=>k77 p6 p8 hu)
   k335 p5 p9
  have k592:c 9 = 1 → c 6 ≠ 0 → c 50 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k17 a0 hu
   let p1:=fun hu=>k569 hu a1 p0 a3
   let p2:=fun hu=>k179 a0 hu
   k90 p1 p2 a2
  have k593:c 42 = 2 → c 17 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k391 hu
   let p1:=fun hu=>k331 hu a0
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k230 hu p2
   let p4:=fun hu=>k388 hu
   let p5:=fun hu=>k254 hu a0
   let p6:=nn (fun hu=>k33 hu p4 p5)
   let p7:=fun hu=>k251 p6 hu
   let p8:=fun hu=>k405 a0 hu
   let p9:=fun hu=>k464 hu p7 p8
   let p10:=fun hu=>k462 hu p7 p8
   let p11:=fun hu=>k466 hu p9 p10
   let p12:=fun hu=>k468 hu p11 p10
   let p13:=fun hu=>k510 hu p12
   k29 p3 a1 p13
  have k594:c 4 = 0 → c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=fun hu=>k590 hu a0 a1 a2
   let p2:=nn (fun hu=>k46 p0 hu p1)
   let p3:=fun hu=>k259 hu p2
   let p4:=nn (fun hu=>k35 a1 p3 hu)
   let p5:=fun hu=>k295 p2 hu
   let p6:=fun hu=>k136 a0 hu
   let p7:=fun hu=>k7 a0 hu
   let p8:=fun hu=>k591 hu p4 p5 p0 p6 p7
   let p9:=fun hu=>k583 hu a2
   let p10:=nn (fun hu=>k30 hu p8 p9)
   let p11:=fun hu=>k242 p10 hu
   let p12:=fun hu=>k573 hu
   let p13:=fun hu=>k381 hu
   let p14:=fun hu=>k245 p10 hu
   let p15:=fun hu=>k292 p2 hu
   let p16:=fun hu=>k145 a0 hu
   let p17:=fun hu=>k352 a2 hu
   let p18:=nn (fun hu=>k84 p16 p17 hu)
   let p19:=fun hu=>k380 p18 hu
   let p20:=nn (fun hu=>k100 hu p15 p19)
   let p21:=fun hu=>k115 hu p20
   let p22:=fun hu=>k111 hu p4
   let p23:=nn (fun hu=>k2 p21 hu p22)
   let p24:=fun hu=>k113 p23 hu
   let p25:=fun hu=>k306 hu p20
   let p26:=fun hu=>k298 hu a2
   let p27:=nn (fun hu=>k50 p25 p26 hu)
   let p28:=fun hu=>k305 p27 hu
   let p29:=nn (fun hu=>k94 hu p24 p28)
   let p30:=fun hu=>k216 hu p10
   let p31:=fun hu=>k119 p23 hu
   let p32:=fun hu=>k566 hu
   let p33:=nn (fun hu=>k108 hu p31 p32)
   let p34:=fun hu=>k160 hu p33
   let p35:=fun hu=>k377 p18 hu
   let p36:=fun hu=>k283 hu a2
   let p37:=fun hu=>k592 hu p34 p35 p36
   let p38:=fun hu=>k348 hu p33
   let p39:=nn (fun hu=>k589 p10 hu p37 p38)
   let p40:=fun hu=>k317 hu p39
   let p41:=nn (fun hu=>k431 p29 hu p30 p40)
   let p42:=fun hu=>k343 hu p41
   let p43:=nn (fun hu=>k65 p14 p42 hu)
   let p44:=fun hu=>k166 hu p43
   let p45:=nn (fun hu=>k14 p13 hu p44)
   let p46:=fun hu=>k163 p45 hu
   let p47:=fun hu=>k593 hu p46
   let p48:=nn (fun hu=>k77 p12 hu p47)
   let p49:=fun hu=>k334 hu p48
   let p50:=nn (fun hu=>k63 p11 p49 hu)
   let p51:=fun hu=>k310 hu p48
   let p52:=nn (fun hu=>k453 p4 p0 p51 hu)
   k338 p50 p52
  have k595:c 54 ≠ 2 → c 30 = 1 → c 0 ≠ 0 → c 30 ≠ 2 → c 6 ≠ 0 → c 15 ≠ 0 → c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k319 a1 hu
   let p1:=fun hu=>k568 hu a2 a0 p0
   let p2:=fun hu=>k74 a7 hu
   let p3:=fun hu=>k487 hu p1 p0 p2 a5 a3
   let p4:=fun hu=>k211 hu a7
   let p5:=nn (fun hu=>k22 p3 p4 hu)
   let p6:=fun hu=>k153 hu p5
   let p7:=nn (fun hu=>k10 a4 hu p6)
   let p8:=fun hu=>k594 hu a6 a7
   let p9:=fun hu=>k352 a7 hu
   let p10:=fun hu=>k443 hu a6 a0 p8 p9
   let p11:=nn (fun hu=>k2 a2 p10 hu)
   let p12:=fun hu=>k111 p11 hu
   let p13:=nn (fun hu=>k35 a6 hu p12)
   k155 p7 p13
  have k596:c 44 = 2 → c 38 ≠ 0 → c 18 = 0 → c 42 = 1 → c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k347 hu a0
   let p1:=nn (fun hu=>k68 a1 hu p0)
   let p2:=fun hu=>k349 p1 hu
   let p3:=fun hu=>k508 a2 hu
   let p4:=nn (fun hu=>k108 hu p2 p3)
   let p5:=fun hu=>k118 hu p4
   let p6:=fun hu=>k321 hu p4
   let p7:=fun hu=>k317 hu a0
   let p8:=nn (fun hu=>k55 p6 hu p7)
   let p9:=fun hu=>k310 hu a3
   let p10:=fun hu=>k242 a2 hu
   let p11:=fun hu=>k334 hu a3
   let p12:=nn (fun hu=>k63 p10 p11 hu)
   let p13:=fun hu=>k338 p12 hu
   let p14:=fun hu=>k586 hu p9 p13 a5
   let p15:=fun hu=>k216 hu a2
   let p16:=nn (fun hu=>k595 hu p8 p5 p7 p14 p15 a4 a5)
   let p17:=fun hu=>k117 hu p16
   let p18:=nn (fun hu=>k2 p5 hu p17)
   let p19:=fun hu=>k110 p18 hu
   let p20:=fun hu=>k308 hu p16
   let p21:=fun hu=>k357 a3 hu
   let p22:=nn (fun hu=>k412 a5 p20 hu p21)
   let p23:=nn (fun hu=>k437 p22 a4 p9 hu)
   let p24:=fun hu=>k156 p23 hu
   k35 a4 p19 p24
  have k597:c 4 = 2 → c 56 ≠ 2 → c 32 ≠ 0 → c 29 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k144 a0 hu
   let p1:=nn (fun hu=>k59 a2 hu p0)
   let p2:=fun hu=>k141 a0 hu
   let p3:=nn (fun hu=>k471 a1 hu a3 p2 a4)
   k328 p1 p3
  have k598:c 38 = 0 → c 6 ≠ 0 → c 25 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k348 a0 hu
   let p1:=fun hu=>k566 hu
   let p2:=nn (fun hu=>k108 p0 hu p1)
   let p3:=fun hu=>k161 hu p2
   let p4:=fun hu=>k279 hu a0
   let p5:=nn (fun hu=>k42 p4 a2 hu)
   let p6:=fun hu=>k159 hu p5
   k10 a1 p3 p6
  have k599:c 18 = 0 → c 42 = 1 → c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k310 hu a1
   let p1:=fun hu=>k242 a0 hu
   let p2:=fun hu=>k334 hu a1
   let p3:=nn (fun hu=>k63 p1 p2 hu)
   let p4:=fun hu=>k338 p3 hu
   let p5:=fun hu=>k586 hu p0 p4 a3
   let p6:=fun hu=>k283 hu a3
   let p7:=fun hu=>k598 hu p5 p6
   let p8:=fun hu=>k596 hu p7 a0 a1 a2 a3
   let p9:=nn (fun hu=>k589 a0 p8 hu p7)
   let p10:=fun hu=>k236 a0 hu
   let p11:=fun hu=>k594 hu a2 a3
   let p12:=fun hu=>k239 a0 hu
   let p13:=fun hu=>k597 hu p4 p12 p0 a2
   let p14:=nn (fun hu=>k6 p11 hu p13)
   let p15:=fun hu=>k137 p14 hu
   let p16:=nn (fun hu=>k44 p10 p15 hu)
   let p17:=fun hu=>k290 p16 hu
   k592 p9 p5 p17 p6
  have k600:c 58 = 1 → c 30 ≠ 0 → c 6 ≠ 0 → c 15 ≠ 1 → c 49 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k298 hu a5
   let p1:=fun hu=>k211 hu a5
   let p2:=fun hu=>k161 hu a0
   let p3:=nn (fun hu=>k10 a2 p2 hu)
   let p4:=fun hu=>k153 p3 hu
   let p5:=nn (fun hu=>k22 hu p1 p4)
   let p6:=fun hu=>k213 p5 hu
   let p7:=nn (fun hu=>k87 p6 a4 hu)
   let p8:=fun hu=>k302 hu p7
   let p9:=nn (fun hu=>k50 hu p0 p8)
   let p10:=fun hu=>k303 p9 hu
   let p11:=fun hu=>k322 hu a0
   let p12:=nn (fun hu=>k55 a1 p11 hu)
   let p13:=fun hu=>k221 hu p12
   let p14:=nn (fun hu=>k25 hu a3 p13)
   let p15:=fun hu=>k222 p14 hu
   let p16:=fun hu=>k368 hu p7
   let p17:=nn (fun hu=>k82 p15 hu p16)
   let p18:=fun hu=>k370 p17 hu
   let p19:=fun hu=>k320 p12 hu
   k94 p10 p18 p19
  have k601:c 6 = 2 → c 0 ≠ 0 → c 30 ≠ 0 → c 42 = 1 → c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k599 hu a3 a4 a5
   let p1:=fun hu=>k583 hu a5
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k217 hu p2
   let p4:=fun hu=>k298 hu a5
   let p5:=fun hu=>k211 hu a5
   let p6:=fun hu=>k153 a0 hu
   let p7:=nn (fun hu=>k22 hu p5 p6)
   let p8:=fun hu=>k213 p7 hu
   let p9:=fun hu=>k357 a3 hu
   let p10:=nn (fun hu=>k87 p8 p9 hu)
   let p11:=fun hu=>k302 hu p10
   let p12:=nn (fun hu=>k50 hu p4 p11)
   let p13:=fun hu=>k156 a0 hu
   let p14:=nn (fun hu=>k35 a4 hu p13)
   let p15:=fun hu=>k110 hu p14
   let p16:=nn (fun hu=>k2 a1 p15 hu)
   let p17:=fun hu=>k117 p16 hu
   let p18:=fun hu=>k588 hu p12 p17
   let p19:=nn (fun hu=>k55 a2 p18 hu)
   let p20:=fun hu=>k221 hu p19
   let p21:=nn (fun hu=>k25 hu p3 p20)
   let p22:=nn (fun hu=>k568 p12 a1 p17 hu)
   let p23:=fun hu=>k370 hu p22
   let p24:=fun hu=>k368 hu p10
   let p25:=nn (fun hu=>k82 hu p23 p24)
   k222 p21 p25
  have k602:c 30 ≠ 0 → c 6 ≠ 0 → c 42 = 1 → c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k599 hu a2 a3 a4
   let p1:=fun hu=>k583 hu a4
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k217 hu p2
   let p4:=fun hu=>k357 a2 hu
   let p5:=fun hu=>k600 hu a0 a1 p3 p4 a4
   let p6:=fun hu=>k310 hu a2
   let p7:=fun hu=>k541 p6 hu
   let p8:=nn (fun hu=>k108 hu p5 p7)
   let p9:=fun hu=>k118 hu p8
   let p10:=fun hu=>k601 hu p9 a0 a2 a3 a4
   let p11:=nn (fun hu=>k10 a1 hu p10)
   let p12:=fun hu=>k155 p11 hu
   let p13:=nn (fun hu=>k35 a3 p12 hu)
   let p14:=fun hu=>k111 hu p13
   let p15:=nn (fun hu=>k2 p9 hu p14)
   let p16:=fun hu=>k437 hu a3 p6 p10
   let p17:=nn (fun hu=>k412 a4 hu p16 p4)
   let p18:=fun hu=>k308 p17 hu
   let p19:=fun hu=>k594 hu a3 a4
   let p20:=fun hu=>k352 a4 hu
   k443 p15 a3 p18 p19 p20
  have k603:c 6 ≠ 0 → c 42 = 1 → c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k283 hu a3
   let p1:=fun hu=>k598 hu a0 p0
   let p2:=nn (fun hu=>k602 hu a0 a1 a2 a3)
   let p3:=fun hu=>k321 p2 hu
   let p4:=fun hu=>k310 hu a1
   let p5:=fun hu=>k541 p4 hu
   let p6:=nn (fun hu=>k108 p3 hu p5)
   let p7:=fun hu=>k349 hu p6
   let p8:=fun hu=>k315 p2 hu
   let p9:=fun hu=>k599 hu a1 a2 a3
   let p10:=fun hu=>k583 hu a3
   let p11:=nn (fun hu=>k30 p9 hu p10)
   let p12:=fun hu=>k249 p11 hu
   let p13:=nn (fun hu=>k79 p8 p12 hu)
   let p14:=fun hu=>k347 hu p13
   k68 p1 p7 p14
  have k604:c 42 = 1 → c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k603 hu a0 a1 a2)
   let p1:=fun hu=>k160 p0 hu
   let p2:=fun hu=>k310 hu a0
   let p3:=fun hu=>k541 p2 hu
   let p4:=nn (fun hu=>k108 p1 hu p3)
   let p5:=fun hu=>k322 hu p4
   let p6:=fun hu=>k349 hu p4
   let p7:=fun hu=>k157 p0 hu
   let p8:=fun hu=>k283 hu a2
   let p9:=nn (fun hu=>k42 p7 p8 hu)
   let p10:=fun hu=>k281 p9 hu
   let p11:=nn (fun hu=>k68 hu p6 p10)
   let p12:=fun hu=>k345 p11 hu
   let p13:=fun hu=>k599 hu a0 a1 a2
   let p14:=fun hu=>k583 hu a2
   let p15:=nn (fun hu=>k30 p13 hu p14)
   let p16:=fun hu=>k249 p15 hu
   let p17:=nn (fun hu=>k79 p12 p16 hu)
   let p18:=fun hu=>k317 hu p17
   let p19:=nn (fun hu=>k55 hu p5 p18)
   let p20:=fun hu=>k219 hu p19
   let p21:=fun hu=>k217 hu p15
   let p22:=nn (fun hu=>k25 p20 p21 hu)
   let p23:=fun hu=>k357 a0 hu
   let p24:=fun hu=>k318 p19 hu
   let p25:=fun hu=>k151 p0 hu
   let p26:=nn (fun hu=>k585 p23 hu p24 p25 a2)
   k224 p22 p26
  have k605:c 18 = 0 → c 50 ≠ 2 → c 42 = 2 → c 4 ≠ 0 → c 21 ≠ 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=fun hu=>k335 hu a2
   let p2:=nn (fun hu=>k63 p0 hu p1)
   let p3:=fun hu=>k337 p2 hu
   let p4:=fun hu=>k236 a0 hu
   let p5:=fun hu=>k432 hu a1 p4 a5
   let p6:=fun hu=>k239 a0 hu
   let p7:=fun hu=>k491 hu p3 p5 p6
   let p8:=nn (fun hu=>k6 a3 hu p5)
   let p9:=fun hu=>k140 p8 hu
   let p10:=nn (fun hu=>k46 p7 p9 hu)
   let p11:=fun hu=>k296 p10 hu
   let p12:=fun hu=>k507 hu a4 p9 p5 p6
   k480 a2 p11 p12 p0
  have k606:c 6 = 0 → c 30 = 0 → c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=fun hu=>k283 hu a3
   let p2:=nn (fun hu=>k42 p0 p1 hu)
   let p3:=fun hu=>k287 p2 hu
   let p4:=fun hu=>k573 hu
   let p5:=fun hu=>k604 hu a2 a3
   let p6:=nn (fun hu=>k77 p4 p5 hu)
   let p7:=fun hu=>k594 hu a2 a3
   let p8:=fun hu=>k352 a3 hu
   let p9:=fun hu=>k605 hu p3 p6 p7 a2 p8
   let p10:=fun hu=>k583 hu a3
   let p11:=nn (fun hu=>k30 p9 hu p10)
   let p12:=fun hu=>k246 p11 hu
   let p13:=fun hu=>k381 hu
   let p14:=nn (fun hu=>k593 p6 hu)
   let p15:=fun hu=>k163 hu p14
   let p16:=nn (fun hu=>k14 p13 p15 hu)
   let p17:=fun hu=>k166 p16 hu
   let p18:=nn (fun hu=>k65 hu p12 p17)
   let p19:=fun hu=>k342 p18 hu
   let p20:=fun hu=>k219 hu a1
   let p21:=fun hu=>k217 hu p11
   let p22:=nn (fun hu=>k25 p20 p21 hu)
   let p23:=fun hu=>k224 p22 hu
   let p24:=fun hu=>k318 a1 hu
   let p25:=fun hu=>k151 a0 hu
   let p26:=nn (fun hu=>k585 hu p23 p24 p25 a3)
   let p27:=fun hu=>k367 hu p26
   k82 p19 p27 p23
  have k607:c 6 = 2 → c 29 ≠ 2 → c 21 ≠ 0 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k22 hu a3 p0)
   let p2:=fun hu=>k207 p1 hu
   let p3:=fun hu=>k156 a0 hu
   let p4:=nn (fun hu=>k35 a2 hu p3)
   let p5:=fun hu=>k262 p4 hu
   k53 p2 p5 a1
  have k608:c 58 = 1 → c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k349 hu a0
   let p1:=fun hu=>k161 hu a0
   let p2:=fun hu=>k573 hu
   let p3:=fun hu=>k604 hu a1 a2
   let p4:=nn (fun hu=>k77 p2 p3 hu)
   let p5:=fun hu=>k311 hu p4
   let p6:=fun hu=>k211 hu a2
   let p7:=fun hu=>k607 hu p5 a1 p6
   let p8:=nn (fun hu=>k10 hu p1 p7)
   let p9:=fun hu=>k157 p8 hu
   let p10:=fun hu=>k283 hu a2
   let p11:=nn (fun hu=>k42 p9 p10 hu)
   let p12:=fun hu=>k281 p11 hu
   let p13:=nn (fun hu=>k68 hu p0 p12)
   let p14:=fun hu=>k345 p13 hu
   let p15:=fun hu=>k287 p11 hu
   let p16:=fun hu=>k594 hu a1 a2
   let p17:=fun hu=>k352 a2 hu
   let p18:=fun hu=>k605 hu p15 p4 p16 a1 p17
   let p19:=fun hu=>k583 hu a2
   let p20:=nn (fun hu=>k30 p18 hu p19)
   let p21:=fun hu=>k249 p20 hu
   let p22:=fun hu=>k606 p8 hu a1 a2
   let p23:=fun hu=>k322 hu a0
   let p24:=nn (fun hu=>k55 p22 p23 hu)
   let p25:=fun hu=>k317 p24 hu
   k79 p14 p21 p25
  have k609:c 21 ≠ 0 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k298 hu a1
   let p1:=fun hu=>k608 hu a0 a1
   let p2:=fun hu=>k566 hu
   let p3:=nn (fun hu=>k108 hu p1 p2)
   let p4:=fun hu=>k118 hu p3
   let p5:=fun hu=>k160 hu p3
   let p6:=fun hu=>k573 hu
   let p7:=fun hu=>k604 hu a0 a1
   let p8:=nn (fun hu=>k77 p6 p7 hu)
   let p9:=fun hu=>k311 hu p8
   let p10:=fun hu=>k211 hu a1
   let p11:=fun hu=>k607 hu p9 a0 p10
   let p12:=nn (fun hu=>k10 p5 hu p11)
   let p13:=fun hu=>k155 p12 hu
   let p14:=nn (fun hu=>k35 a0 p13 hu)
   let p15:=fun hu=>k111 hu p14
   let p16:=nn (fun hu=>k2 p4 hu p15)
   let p17:=fun hu=>k594 hu a0 a1
   let p18:=fun hu=>k352 a1 hu
   let p19:=nn (fun hu=>k443 p16 a0 hu p17 p18)
   let p20:=fun hu=>k308 hu p19
   let p21:=nn (fun hu=>k50 hu p0 p20)
   let p22:=fun hu=>k300 p21 hu
   let p23:=fun hu=>k358 p8 hu
   let p24:=nn (fun hu=>k87 p22 hu p23)
   let p25:=fun hu=>k367 hu p24
   let p26:=fun hu=>k113 p16 hu
   let p27:=nn (fun hu=>k574 a0 p13 p5 p17 hu a1)
   let p28:=fun hu=>k27 hu p27
   let p29:=fun hu=>k221 p27 hu
   let p30:=nn (fun hu=>k469 p25 p26 hu p28 p29)
   let p31:=fun hu=>k342 hu p30
   let p32:=fun hu=>k381 hu
   let p33:=nn (fun hu=>k593 p8 hu)
   let p34:=fun hu=>k163 hu p33
   let p35:=nn (fun hu=>k14 p32 p34 hu)
   let p36:=fun hu=>k166 p35 hu
   let p37:=nn (fun hu=>k65 p31 hu p36)
   let p38:=fun hu=>k246 hu p37
   let p39:=fun hu=>k583 hu a1
   let p40:=nn (fun hu=>k30 hu p38 p39)
   let p41:=nn (fun hu=>k605 p40 hu p8 p17 a0 p18)
   let p42:=fun hu=>k172 hu p40
   let p43:=fun hu=>k283 hu a1
   let p44:=fun hu=>k248 p40 hu
   let p45:=fun hu=>k321 hu p3
   let p46:=nn (fun hu=>k55 p45 hu p29)
   let p47:=fun hu=>k316 p46 hu
   let p48:=nn (fun hu=>k79 p44 p47 hu)
   let p49:=fun hu=>k347 hu p48
   k430 p41 p42 p43 p49
  have k610:c 50 = 2 → c 4 ≠ 0 → c 18 = 0 → c 30 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k298 hu a4
   let p1:=fun hu=>k352 a4 hu
   let p2:=fun hu=>k377 hu a0
   let p3:=nn (fun hu=>k84 hu p1 p2)
   let p4:=fun hu=>k378 p3 hu
   let p5:=nn (fun hu=>k609 hu a4)
   let p6:=fun hu=>k258 p5 hu
   let p7:=fun hu=>k236 a2 hu
   let p8:=fun hu=>k290 hu a0
   let p9:=nn (fun hu=>k44 p7 hu p8)
   let p10:=fun hu=>k137 hu p9
   let p11:=nn (fun hu=>k6 a1 p10 hu)
   let p12:=fun hu=>k141 p11 hu
   let p13:=nn (fun hu=>k46 p6 hu p12)
   let p14:=fun hu=>k292 p13 hu
   let p15:=nn (fun hu=>k100 p4 p14 hu)
   let p16:=fun hu=>k308 hu p15
   let p17:=nn (fun hu=>k50 hu p0 p16)
   let p18:=fun hu=>k303 p17 hu
   let p19:=fun hu=>k109 hu p5
   let p20:=fun hu=>k117 hu p15
   let p21:=nn (fun hu=>k2 p19 hu p20)
   let p22:=fun hu=>k113 p21 hu
   let p23:=fun hu=>k248 a2 hu
   let p24:=fun hu=>k172 hu a2
   let p25:=fun hu=>k283 hu a4
   let p26:=nn (fun hu=>k430 a0 p24 p25 hu)
   let p27:=fun hu=>k347 p26 hu
   let p28:=nn (fun hu=>k79 p23 hu p27)
   let p29:=fun hu=>k316 hu p28
   let p30:=nn (fun hu=>k55 a3 p29 hu)
   let p31:=fun hu=>k320 p30 hu
   k94 p18 p22 p31
  have k611:c 4 ≠ 0 → c 46 ≠ 1 → c 18 = 0 → c 30 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k609 hu a4)
   let p1:=fun hu=>k109 hu p0
   let p2:=fun hu=>k258 p0 hu
   let p3:=fun hu=>k610 hu a0 a2 a3 a4
   let p4:=fun hu=>k236 a2 hu
   let p5:=fun hu=>k352 a4 hu
   let p6:=fun hu=>k432 hu p3 p4 p5
   let p7:=nn (fun hu=>k6 a0 hu p6)
   let p8:=fun hu=>k140 p7 hu
   let p9:=nn (fun hu=>k46 p2 p8 hu)
   let p10:=fun hu=>k293 p9 hu
   let p11:=fun hu=>k154 hu p0
   let p12:=fun hu=>k283 hu a4
   let p13:=fun hu=>k592 hu p11 p3 p12
   let p14:=fun hu=>k598 hu p11 p12
   let p15:=nn (fun hu=>k589 a2 hu p13 p14)
   let p16:=fun hu=>k317 hu p15
   let p17:=nn (fun hu=>k55 a3 hu p16)
   let p18:=fun hu=>k319 p17 hu
   let p19:=fun hu=>k568 hu p1 p10 p18
   let p20:=fun hu=>k298 hu a4
   let p21:=nn (fun hu=>k50 p19 p20 hu)
   let p22:=fun hu=>k216 hu a2
   let p23:=fun hu=>k431 hu a1 p22 p16
   let p24:=nn (fun hu=>k94 p23 p18 hu)
   k305 p21 p24
  have k612:c 18 = 0 → c 30 ≠ 0 → c 37 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k609 hu a3)
   let p1:=fun hu=>k109 hu p0
   let p2:=fun hu=>k245 a0 hu
   let p3:=nn (fun hu=>k65 p2 hu a2)
   let p4:=fun hu=>k343 p3 hu
   let p5:=nn (fun hu=>k611 hu p4 a0 a1 a3)
   let p6:=fun hu=>k145 p5 hu
   let p7:=fun hu=>k352 a3 hu
   let p8:=nn (fun hu=>k84 p6 p7 hu)
   let p9:=fun hu=>k380 p8 hu
   let p10:=fun hu=>k154 hu p0
   let p11:=fun hu=>k377 p8 hu
   let p12:=fun hu=>k283 hu a3
   let p13:=fun hu=>k592 hu p10 p11 p12
   let p14:=fun hu=>k598 hu p10 p12
   let p15:=nn (fun hu=>k589 a0 hu p13 p14)
   let p16:=fun hu=>k317 hu p15
   let p17:=nn (fun hu=>k55 a1 hu p16)
   let p18:=fun hu=>k319 p17 hu
   let p19:=fun hu=>k568 hu p1 p9 p18
   let p20:=fun hu=>k298 hu a3
   let p21:=nn (fun hu=>k50 p19 p20 hu)
   let p22:=fun hu=>k216 hu a0
   let p23:=fun hu=>k431 hu p4 p22 p16
   let p24:=nn (fun hu=>k94 p23 p18 hu)
   k305 p21 p24
  have k613:c 18 = 1 → c 42 = 2 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=fun hu=>k381 hu
   let p2:=nn (fun hu=>k593 a1 hu)
   let p3:=fun hu=>k163 hu p2
   let p4:=nn (fun hu=>k14 p1 p3 hu)
   let p5:=fun hu=>k166 p4 hu
   let p6:=nn (fun hu=>k65 hu p0 p5)
   let p7:=fun hu=>k342 p6 hu
   let p8:=fun hu=>k298 hu a2
   let p9:=fun hu=>k240 a0 hu
   let p10:=fun hu=>k243 a0 hu
   let p11:=fun hu=>k335 hu a1
   let p12:=nn (fun hu=>k63 hu p10 p11)
   let p13:=fun hu=>k336 p12 hu
   let p14:=nn (fun hu=>k609 hu a2)
   let p15:=fun hu=>k261 p14 hu
   let p16:=fun hu=>k311 hu a1
   let p17:=nn (fun hu=>k53 p15 hu p16)
   let p18:=fun hu=>k313 p17 hu
   let p19:=nn (fun hu=>k104 p13 p18 hu)
   let p20:=fun hu=>k329 hu p19
   let p21:=nn (fun hu=>k59 hu p9 p20)
   let p22:=fun hu=>k142 hu p21
   let p23:=fun hu=>k352 a2 hu
   let p24:=fun hu=>k296 hu p19
   let p25:=fun hu=>k425 hu p22 p23 p24
   let p26:=fun hu=>k258 p14 hu
   let p27:=nn (fun hu=>k46 p26 hu p24)
   let p28:=fun hu=>k292 p27 hu
   let p29:=nn (fun hu=>k100 p25 p28 hu)
   let p30:=fun hu=>k308 hu p29
   let p31:=nn (fun hu=>k50 hu p8 p30)
   let p32:=fun hu=>k300 p31 hu
   let p33:=fun hu=>k358 a1 hu
   let p34:=nn (fun hu=>k87 p32 hu p33)
   let p35:=fun hu=>k367 hu p34
   let p36:=fun hu=>k303 p31 hu
   let p37:=fun hu=>k109 hu p14
   let p38:=fun hu=>k117 hu p29
   let p39:=nn (fun hu=>k2 p37 hu p38)
   let p40:=fun hu=>k113 p39 hu
   let p41:=nn (fun hu=>k94 p36 p40 hu)
   let p42:=fun hu=>k371 hu p41
   k82 p7 p35 p42
  have k614:c 42 = 2 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k609 hu a1)
   let p1:=fun hu=>k258 p0 hu
   let p2:=fun hu=>k352 a1 hu
   let p3:=fun hu=>k613 hu a0 a1
   let p4:=fun hu=>k583 hu a1
   let p5:=nn (fun hu=>k30 hu p3 p4)
   let p6:=fun hu=>k154 hu p0
   let p7:=fun hu=>k283 hu a1
   let p8:=fun hu=>k598 hu p6 p7
   let p9:=fun hu=>k381 hu
   let p10:=nn (fun hu=>k593 a0 hu)
   let p11:=fun hu=>k163 hu p10
   let p12:=nn (fun hu=>k14 p9 p11 hu)
   let p13:=fun hu=>k166 p12 hu
   let p14:=nn (fun hu=>k612 p5 hu p13 a1)
   let p15:=fun hu=>k321 p14 hu
   let p16:=fun hu=>k566 hu
   let p17:=nn (fun hu=>k108 p15 hu p16)
   let p18:=fun hu=>k349 hu p17
   let p19:=nn (fun hu=>k68 p8 p18 hu)
   let p20:=fun hu=>k347 p19 hu
   let p21:=nn (fun hu=>k589 p5 p20 hu p8)
   let p22:=nn (fun hu=>k592 p21 p6 hu p7)
   let p23:=fun hu=>k377 hu p22
   let p24:=nn (fun hu=>k84 hu p2 p23)
   let p25:=fun hu=>k378 p24 hu
   let p26:=fun hu=>k109 hu p0
   let p27:=fun hu=>k119 hu p17
   let p28:=nn (fun hu=>k2 p26 p27 hu)
   let p29:=fun hu=>k117 p28 hu
   let p30:=nn (fun hu=>k100 p25 hu p29)
   let p31:=fun hu=>k292 hu p30
   let p32:=fun hu=>k177 hu p19
   let p33:=fun hu=>k569 hu p6 p32 p7
   let p34:=fun hu=>k290 hu p22
   let p35:=fun hu=>k567 hu p33 p34 p2
   let p36:=fun hu=>k236 p5 hu
   let p37:=nn (fun hu=>k44 p36 hu p34)
   let p38:=fun hu=>k137 hu p37
   let p39:=nn (fun hu=>k6 p35 p38 hu)
   let p40:=fun hu=>k141 p39 hu
   k46 p1 p31 p40
  have k615:c 54 ≠ 2 → c 4 ≠ 0 → c 18 = 0 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k236 a2 hu
   let p1:=nn (fun hu=>k609 hu a3)
   let p2:=fun hu=>k258 p1 hu
   let p3:=fun hu=>k298 hu a3
   let p4:=fun hu=>k211 hu a3
   let p5:=fun hu=>k261 p1 hu
   let p6:=fun hu=>k573 hu
   let p7:=fun hu=>k614 hu a3
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=fun hu=>k310 hu p8
   let p10:=nn (fun hu=>k53 p5 p9 hu)
   let p11:=fun hu=>k209 hu p10
   let p12:=nn (fun hu=>k22 hu p4 p11)
   let p13:=fun hu=>k213 p12 hu
   let p14:=fun hu=>k357 p8 hu
   let p15:=nn (fun hu=>k87 p13 p14 hu)
   let p16:=fun hu=>k302 hu p15
   let p17:=nn (fun hu=>k50 hu p3 p16)
   let p18:=fun hu=>k306 p17 hu
   let p19:=nn (fun hu=>k100 p18 hu a0)
   let p20:=fun hu=>k292 hu p19
   let p21:=nn (fun hu=>k46 p2 p20 hu)
   let p22:=fun hu=>k141 hu p21
   let p23:=nn (fun hu=>k6 a1 hu p22)
   let p24:=fun hu=>k137 p23 hu
   let p25:=fun hu=>k109 hu p1
   let p26:=nn (fun hu=>k568 p17 p25 a0 hu)
   let p27:=fun hu=>k370 hu p26
   let p28:=nn (fun hu=>k611 a1 p27 a2 hu a3)
   let p29:=fun hu=>k381 hu
   let p30:=fun hu=>k277 hu p8
   let p31:=fun hu=>k576 hu p30
   let p32:=nn (fun hu=>k14 p29 hu p31)
   let p33:=fun hu=>k165 p32 hu
   let p34:=fun hu=>k154 hu p1
   let p35:=fun hu=>k283 hu a3
   let p36:=fun hu=>k598 hu p34 p35
   let p37:=nn (fun hu=>k587 p28 p33 p16 p14 hu p36)
   let p38:=nn (fun hu=>k592 p37 p34 hu p35)
   let p39:=fun hu=>k290 hu p38
   k44 p0 p24 p39
  have k616:c 4 ≠ 0 → c 18 = 0 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k609 hu a2)
   let p1:=nn (fun hu=>k615 hu a0 a1 a2)
   let p2:=fun hu=>k380 hu p1
   let p3:=fun hu=>k117 hu p1
   let p4:=nn (fun hu=>k504 p0 hu a0 p2 p3)
   let p5:=fun hu=>k140 hu p4
   let p6:=nn (fun hu=>k6 a0 p5 hu)
   let p7:=fun hu=>k236 a1 hu
   let p8:=fun hu=>k352 a2 hu
   let p9:=nn (fun hu=>k432 p6 hu p7 p8)
   let p10:=fun hu=>k109 hu p0
   let p11:=nn (fun hu=>k2 p10 hu p3)
   let p12:=fun hu=>k119 p11 hu
   let p13:=fun hu=>k508 a1 hu
   let p14:=nn (fun hu=>k108 hu p12 p13)
   let p15:=fun hu=>k321 hu p14
   k610 p9 a0 a1 p15 a2
  have k617:c 18 = 0 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k298 hu a1
   let p1:=fun hu=>k211 hu a1
   let p2:=nn (fun hu=>k609 hu a1)
   let p3:=fun hu=>k261 p2 hu
   let p4:=fun hu=>k573 hu
   let p5:=fun hu=>k614 hu a1
   let p6:=nn (fun hu=>k77 p4 hu p5)
   let p7:=fun hu=>k310 hu p6
   let p8:=nn (fun hu=>k53 p3 p7 hu)
   let p9:=fun hu=>k209 hu p8
   let p10:=nn (fun hu=>k22 hu p1 p9)
   let p11:=fun hu=>k213 p10 hu
   let p12:=fun hu=>k357 p6 hu
   let p13:=nn (fun hu=>k87 p11 p12 hu)
   let p14:=fun hu=>k302 hu p13
   let p15:=nn (fun hu=>k50 hu p0 p14)
   let p16:=fun hu=>k109 hu p2
   let p17:=nn (fun hu=>k616 hu a0 a1)
   let p18:=fun hu=>k145 p17 hu
   let p19:=fun hu=>k352 a1 hu
   let p20:=nn (fun hu=>k84 p18 p19 hu)
   let p21:=fun hu=>k380 p20 hu
   let p22:=fun hu=>k381 hu
   let p23:=fun hu=>k277 hu p6
   let p24:=fun hu=>k576 hu p23
   let p25:=nn (fun hu=>k14 p22 hu p24)
   let p26:=fun hu=>k165 p25 hu
   let p27:=fun hu=>k154 hu p2
   let p28:=fun hu=>k377 p20 hu
   let p29:=fun hu=>k283 hu a1
   let p30:=fun hu=>k592 hu p27 p28 p29
   let p31:=fun hu=>k598 hu p27 p29
   let p32:=fun hu=>k587 hu p26 p14 p12 p30 p31
   let p33:=nn (fun hu=>k589 a0 hu p30 p31)
   let p34:=fun hu=>k317 hu p33
   let p35:=nn (fun hu=>k55 p32 hu p34)
   let p36:=fun hu=>k319 p35 hu
   k568 p15 p16 p21 p36
  have k618:c 54 ≠ 2 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k617 hu a1
   let p1:=fun hu=>k583 hu a1
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k217 hu p2
   let p4:=fun hu=>k246 p2 hu
   let p5:=fun hu=>k211 hu a1
   let p6:=nn (fun hu=>k609 hu a1)
   let p7:=fun hu=>k261 p6 hu
   let p8:=fun hu=>k573 hu
   let p9:=fun hu=>k614 hu a1
   let p10:=nn (fun hu=>k77 p8 hu p9)
   let p11:=fun hu=>k310 hu p10
   let p12:=nn (fun hu=>k53 p7 p11 hu)
   let p13:=fun hu=>k209 hu p12
   let p14:=nn (fun hu=>k22 hu p5 p13)
   let p15:=fun hu=>k213 p14 hu
   let p16:=fun hu=>k357 p10 hu
   let p17:=nn (fun hu=>k87 p15 p16 hu)
   let p18:=fun hu=>k302 hu p17
   let p19:=fun hu=>k173 hu p2
   let p20:=fun hu=>k154 hu p6
   let p21:=fun hu=>k283 hu a1
   let p22:=fun hu=>k598 hu p20 p21
   let p23:=fun hu=>k587 hu p4 p18 p16 p19 p22
   let p24:=fun hu=>k298 hu a1
   let p25:=nn (fun hu=>k50 hu p24 p18)
   let p26:=fun hu=>k588 hu p25 a0
   let p27:=nn (fun hu=>k55 p23 p26 hu)
   let p28:=fun hu=>k221 hu p27
   let p29:=nn (fun hu=>k25 hu p3 p28)
   let p30:=fun hu=>k109 hu p6
   let p31:=nn (fun hu=>k568 p25 p30 a0 hu)
   let p32:=fun hu=>k370 hu p31
   let p33:=nn (fun hu=>k579 p10 p15 a0 p30 hu p24)
   let p34:=fun hu=>k344 p33 hu
   let p35:=nn (fun hu=>k82 hu p32 p34)
   k222 p29 p35
  have k619:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k609 hu a0)
   let p1:=fun hu=>k258 p0 hu
   let p2:=nn (fun hu=>k618 hu a0)
   let p3:=fun hu=>k293 hu p2
   let p4:=nn (fun hu=>k46 p1 hu p3)
   let p5:=fun hu=>k617 hu a0
   let p6:=fun hu=>k352 a0 hu
   let p7:=fun hu=>k380 hu p2
   let p8:=nn (fun hu=>k84 hu p6 p7)
   let p9:=fun hu=>k145 hu p8
   let p10:=fun hu=>k583 hu a0
   let p11:=nn (fun hu=>k30 p5 hu p10)
   let p12:=fun hu=>k243 p11 hu
   let p13:=fun hu=>k261 p0 hu
   let p14:=fun hu=>k573 hu
   let p15:=fun hu=>k614 hu a0
   let p16:=nn (fun hu=>k77 p14 hu p15)
   let p17:=fun hu=>k310 hu p16
   let p18:=nn (fun hu=>k53 p13 p17 hu)
   let p19:=fun hu=>k314 p18 hu
   k448 p4 p5 p9 p12 p19
  have k620:c 42 = 2 → c 0 = 0 → c 28 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k118 a1 hu
   let p1:=fun hu=>k566 hu
   let p2:=nn (fun hu=>k108 p0 hu p1)
   let p3:=fun hu=>k161 hu p2
   let p4:=fun hu=>k311 hu a0
   let p5:=fun hu=>k109 a1 hu
   let p6:=fun hu=>k300 a2 hu
   let p7:=fun hu=>k358 a0 hu
   let p8:=nn (fun hu=>k87 p6 hu p7)
   let p9:=fun hu=>k214 hu p8
   let p10:=fun hu=>k607 hu p4 p5 p9
   let p11:=nn (fun hu=>k10 hu p3 p10)
   let p12:=fun hu=>k297 a2 hu
   let p13:=fun hu=>k609 p5 hu
   let p14:=nn (fun hu=>k72 p12 p13 hu)
   let p15:=fun hu=>k212 hu p14
   let p16:=nn (fun hu=>k22 hu p9 p15)
   k151 p11 p16
  have k621:c 18 = 0 → c 35 ≠ 1 → c 29 ≠ 1 → c 21 ≠ 0 → c 44 ≠ 2 → c 25 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=nn (fun hu=>k63 p0 a1 hu)
   let p2:=fun hu=>k338 p1 hu
   let p3:=fun hu=>k239 a0 hu
   let p4:=fun hu=>k117 hu a6
   let p5:=fun hu=>k500 p2 a3 a2 hu p3 p4
   let p6:=fun hu=>k380 hu a6
   let p7:=nn (fun hu=>k84 hu p5 p6)
   let p8:=fun hu=>k375 p7 hu
   let p9:=fun hu=>k236 a0 hu
   let p10:=fun hu=>k145 hu p7
   let p11:=fun hu=>k597 hu p2 p3 a2 a3
   let p12:=nn (fun hu=>k6 p10 hu p11)
   let p13:=fun hu=>k137 p12 hu
   let p14:=nn (fun hu=>k44 p9 p13 hu)
   let p15:=fun hu=>k290 p14 hu
   let p16:=nn (fun hu=>k90 p8 hu p15)
   let p17:=fun hu=>k179 hu p16
   let p18:=nn (fun hu=>k589 a0 a4 p17 hu)
   let p19:=fun hu=>k286 hu p16
   let p20:=nn (fun hu=>k598 p18 hu p19)
   let p21:=nn (fun hu=>k42 hu p19 a5)
   k157 p20 p21
  have k622:c 30 = 2 → c 28 = 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k573 hu
   let p1:=fun hu=>k303 a1 hu
   let p2:=fun hu=>k320 a0 hu
   let p3:=nn (fun hu=>k94 p1 hu p2)
   let p4:=fun hu=>k113 hu p3
   let p5:=fun hu=>k117 hu a2
   let p6:=nn (fun hu=>k2 hu p4 p5)
   let p7:=fun hu=>k620 hu p6 a1
   let p8:=nn (fun hu=>k77 p0 hu p7)
   let p9:=fun hu=>k334 hu p8
   let p10:=fun hu=>k310 hu p8
   let p11:=fun hu=>k109 p6 hu
   let p12:=fun hu=>k317 a0 hu
   let p13:=fun hu=>k297 a1 hu
   let p14:=fun hu=>k619 hu
   let p15:=nn (fun hu=>k72 p13 p14 hu)
   let p16:=fun hu=>k284 hu p15
   let p17:=fun hu=>k621 hu p9 p10 p11 p12 p16 a2
   let p18:=fun hu=>k370 hu p3
   let p19:=fun hu=>k300 a1 hu
   let p20:=fun hu=>k357 p8 hu
   let p21:=nn (fun hu=>k87 p19 p20 hu)
   let p22:=fun hu=>k368 hu p21
   let p23:=nn (fun hu=>k82 hu p18 p22)
   let p24:=fun hu=>k222 hu p23
   let p25:=fun hu=>k221 hu a0
   let p26:=nn (fun hu=>k25 p24 hu p25)
   let p27:=fun hu=>k217 p26 hu
   let p28:=fun hu=>k342 hu p23
   let p29:=fun hu=>k381 hu
   let p30:=fun hu=>k277 hu p8
   let p31:=fun hu=>k576 hu p30
   let p32:=nn (fun hu=>k14 p29 hu p31)
   let p33:=fun hu=>k165 p32 hu
   let p34:=nn (fun hu=>k65 p28 p33 hu)
   let p35:=fun hu=>k247 hu p34
   k30 p17 p27 p35
  have k623:c 21 ≠ 0 → c 21 ≠ 1 → c 6 ≠ 0 → c 46 ≠ 2 → c 44 ≠ 1 → c 15 ≠ 1 → c 39 = 2 → c 49 ≠ 0 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k573 hu
   let p1:=nn (fun hu=>k35 a0 a1 hu)
   let p2:=fun hu=>k156 hu p1
   let p3:=nn (fun hu=>k10 a2 hu p2)
   let p4:=fun hu=>k152 p3 hu
   let p5:=fun hu=>k212 hu a6
   let p6:=nn (fun hu=>k22 hu p4 p5)
   let p7:=nn (fun hu=>k437 p6 a0 hu p2)
   let p8:=fun hu=>k310 p7 hu
   let p9:=nn (fun hu=>k77 p0 p8 hu)
   let p10:=fun hu=>k358 p9 hu
   let p11:=nn (fun hu=>k87 a7 hu p10)
   let p12:=fun hu=>k367 hu p11
   let p13:=nn (fun hu=>k82 hu p12 a3)
   let p14:=fun hu=>k342 hu p13
   let p15:=fun hu=>k381 hu
   let p16:=nn (fun hu=>k593 p9 hu)
   let p17:=fun hu=>k163 hu p16
   let p18:=nn (fun hu=>k14 p15 p17 hu)
   let p19:=fun hu=>k166 p18 hu
   let p20:=nn (fun hu=>k65 p14 hu p19)
   let p21:=fun hu=>k246 hu p20
   let p22:=fun hu=>k222 hu p13
   let p23:=nn (fun hu=>k25 p22 a5 hu)
   let p24:=fun hu=>k218 p23 hu
   let p25:=nn (fun hu=>k30 hu p21 p24)
   let p26:=fun hu=>k172 hu p25
   let p27:=fun hu=>k158 p3 hu
   let p28:=fun hu=>k248 p25 hu
   let p29:=nn (fun hu=>k79 p28 a4 hu)
   let p30:=fun hu=>k347 hu p29
   let p31:=fun hu=>k430 hu p26 p27 p30
   let p32:=nn (fun hu=>k495 a6 p4 hu p2)
   let p33:=fun hu=>k285 p32 hu
   let p34:=nn (fun hu=>k90 p33 hu p31)
   let p35:=fun hu=>k376 hu p34
   let p36:=nn (fun hu=>k605 p25 p31 p9 hu a0 p35)
   let p37:=nn (fun hu=>k84 hu p35 a8)
   k145 p36 p37
  have k624:c 18 = 0 → c 4 ≠ 1 → c 38 ≠ 0 → c 44 ≠ 1 → c 25 ≠ 2 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k172 hu a0
   let p1:=fun hu=>k248 a0 hu
   let p2:=nn (fun hu=>k79 p1 a3 hu)
   let p3:=fun hu=>k347 hu p2
   let p4:=nn (fun hu=>k68 a2 hu p3)
   let p5:=fun hu=>k280 hu p4
   let p6:=fun hu=>k430 hu p0 p5 p3
   let p7:=fun hu=>k236 a0 hu
   let p8:=nn (fun hu=>k42 hu p5 a4)
   let p9:=fun hu=>k285 p8 hu
   let p10:=nn (fun hu=>k90 p9 hu p6)
   let p11:=fun hu=>k376 hu p10
   let p12:=fun hu=>k432 hu p6 p7 p11
   let p13:=nn (fun hu=>k6 hu a1 p12)
   let p14:=nn (fun hu=>k84 hu p11 a5)
   k145 p13 p14
  have k625:c 18 = 2 → c 56 ≠ 1 → c 29 ≠ 0 → c 46 ≠ 2 → c 15 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k573 hu
   let p1:=fun hu=>k218 hu a0
   let p2:=nn (fun hu=>k25 hu a4 p1)
   let p3:=fun hu=>k222 p2 hu
   let p4:=nn (fun hu=>k82 p3 hu a3)
   let p5:=fun hu=>k367 p4 hu
   let p6:=nn (fun hu=>k87 a5 p5 hu)
   let p7:=fun hu=>k358 hu p6
   let p8:=nn (fun hu=>k77 p0 hu p7)
   let p9:=fun hu=>k334 hu p8
   let p10:=fun hu=>k244 a0 hu
   let p11:=nn (fun hu=>k63 hu p9 p10)
   let p12:=fun hu=>k336 p11 hu
   let p13:=fun hu=>k310 hu p8
   let p14:=nn (fun hu=>k53 a2 p13 hu)
   let p15:=fun hu=>k314 p14 hu
   k104 p12 a1 p15
  have k626:c 50 = 0 → c 9 ≠ 1 → c 38 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k285 hu a0
   let p1:=nn (fun hu=>k42 p0 hu a3)
   let p2:=fun hu=>k280 p1 hu
   let p3:=fun hu=>k178 hu a0
   let p4:=nn (fun hu=>k16 p3 a1 hu)
   let p5:=fun hu=>k177 p4 hu
   k68 a2 p2 p5
  have k627:c 42 = 2 → c 37 ≠ 1 → c 46 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k358 a0 hu
   let p1:=nn (fun hu=>k87 a3 hu p0)
   let p2:=fun hu=>k367 hu p1
   let p3:=nn (fun hu=>k82 hu p2 a2)
   let p4:=fun hu=>k342 hu p3
   let p5:=fun hu=>k381 hu
   let p6:=nn (fun hu=>k593 a0 hu)
   let p7:=fun hu=>k163 hu p6
   let p8:=nn (fun hu=>k14 p5 p7 hu)
   let p9:=fun hu=>k166 p8 hu
   k65 p4 a1 p9
  have k628:c 28 = 0 → c 30 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k622 hu a0 a2
   let p1:=nn (fun hu=>k55 a1 hu p0)
   let p2:=fun hu=>k322 p1 hu
   let p3:=fun hu=>k566 hu
   let p4:=nn (fun hu=>k108 hu p2 p3)
   let p5:=fun hu=>k118 hu p4
   let p6:=fun hu=>k117 hu a2
   let p7:=nn (fun hu=>k2 p5 hu p6)
   let p8:=fun hu=>k110 p7 hu
   let p9:=fun hu=>k160 hu p4
   let p10:=fun hu=>k303 a0 hu
   let p11:=fun hu=>k319 p1 hu
   let p12:=nn (fun hu=>k94 p10 p11 hu)
   let p13:=fun hu=>k371 hu p12
   let p14:=fun hu=>k316 p1 hu
   let p15:=fun hu=>k220 hu p1
   let p16:=fun hu=>k297 a0 hu
   let p17:=fun hu=>k619 hu
   let p18:=nn (fun hu=>k72 p16 p17 hu)
   let p19:=fun hu=>k300 a0 hu
   let p20:=fun hu=>k380 hu a2
   let p21:=nn (fun hu=>k623 hu p8 p9 p13 p14 p15 p18 p19 p20)
   let p22:=fun hu=>k258 p21 hu
   let p23:=fun hu=>k293 hu a2
   let p24:=nn (fun hu=>k46 p22 hu p23)
   let p25:=fun hu=>k140 hu p24
   let p26:=fun hu=>k348 hu p4
   let p27:=fun hu=>k284 hu p18
   let p28:=fun hu=>k624 hu p25 p26 p14 p27 p20
   let p29:=fun hu=>k295 p24 hu
   let p30:=fun hu=>k261 p21 hu
   let p31:=fun hu=>k625 hu p29 p30 p13 p15 p19
   let p32:=nn (fun hu=>k30 p28 hu p31)
   let p33:=fun hu=>k173 hu p32
   let p34:=fun hu=>k626 hu p33 p26 p27
   let p35:=fun hu=>k243 p32 hu
   let p36:=fun hu=>k573 hu
   let p37:=fun hu=>k246 p32 hu
   let p38:=fun hu=>k627 hu p37 p13 p19
   let p39:=nn (fun hu=>k77 p36 hu p38)
   let p40:=fun hu=>k310 hu p39
   let p41:=nn (fun hu=>k53 p30 p40 hu)
   let p42:=fun hu=>k314 p41 hu
   let p43:=nn (fun hu=>k448 p24 p28 hu p35 p42)
   let p44:=fun hu=>k145 p43 hu
   let p45:=nn (fun hu=>k84 p44 hu p20)
   let p46:=fun hu=>k376 p45 hu
   let p47:=fun hu=>k136 p43 hu
   let p48:=fun hu=>k237 p32 hu
   let p49:=nn (fun hu=>k44 p47 p48 hu)
   let p50:=fun hu=>k290 p49 hu
   k90 p34 p46 p50
  have k629:c 25 = 2 → c 6 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k619 hu
   let p1:=fun hu=>k284 a0 hu
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k159 hu a0
   let p5:=nn (fun hu=>k10 a1 hu p4)
   let p6:=fun hu=>k152 p5 hu
   k22 p3 p6 a2
  have k630:c 21 = 0 → c 4 ≠ 0 → c 29 ≠ 1 → c 18 = 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu a4
   let p1:=fun hu=>k117 hu a4
   let p2:=nn (fun hu=>k504 a0 hu a1 p0 p1)
   let p3:=fun hu=>k31 hu a3
   let p4:=fun hu=>k243 a3 hu
   let p5:=fun hu=>k261 a0 hu
   let p6:=nn (fun hu=>k53 p5 a2 hu)
   let p7:=fun hu=>k314 p6 hu
   k448 p2 p3 a1 p4 p7
  have k631:c 58 = 1 → c 51 ≠ 1 → c 30 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k119 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a3)
   let p2:=fun hu=>k112 p1 hu
   let p3:=fun hu=>k322 hu a0
   let p4:=nn (fun hu=>k55 a2 p3 hu)
   let p5:=fun hu=>k320 p4 hu
   k94 p2 a1 p5
  have k632:c 21 ≠ 0 → c 29 ≠ 1 → c 18 = 1 → c 58 = 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k609 a0 hu
   let p1:=fun hu=>k160 hu a3
   let p2:=fun hu=>k118 hu a3
   let p3:=fun hu=>k117 hu a4
   let p4:=nn (fun hu=>k2 p2 hu p3)
   let p5:=fun hu=>k110 p4 hu
   let p6:=nn (fun hu=>k35 a0 p5 hu)
   let p7:=fun hu=>k156 hu p6
   let p8:=nn (fun hu=>k10 p1 hu p7)
   let p9:=fun hu=>k152 p8 hu
   let p10:=fun hu=>k437 hu a0 a1 p7
   let p11:=fun hu=>k407 hu p0 p10 p7
   let p12:=fun hu=>k495 hu p9 p11 p7
   let p13:=nn (fun hu=>k72 hu p0 p12)
   let p14:=fun hu=>k351 p13 hu
   let p15:=fun hu=>k380 hu a4
   let p16:=nn (fun hu=>k84 p14 hu p15)
   let p17:=fun hu=>k249 a2 hu
   let p18:=fun hu=>k31 hu a2
   let p19:=fun hu=>k158 p8 hu
   let p20:=nn (fun hu=>k42 p11 p19 hu)
   let p21:=fun hu=>k281 p20 hu
   let p22:=nn (fun hu=>k415 p16 p17 p11 p18 hu p21)
   let p23:=fun hu=>k329 p22 hu
   let p24:=fun hu=>k60 hu p22
   k500 p23 a0 a1 p16 p24 p3
  have k633:c 29 ≠ 1 → c 18 = 1 → c 58 = 0 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k173 hu a1
   let p1:=fun hu=>k348 hu a2
   let p2:=fun hu=>k160 hu a2
   let p3:=nn (fun hu=>k632 hu a0 a1 a2 a3)
   let p4:=fun hu=>k261 p3 hu
   let p5:=nn (fun hu=>k53 p4 a0 hu)
   let p6:=fun hu=>k209 hu p5
   let p7:=fun hu=>k629 hu p2 p6
   let p8:=fun hu=>k626 hu p0 p1 p7
   let p9:=nn (fun hu=>k630 p3 hu a0 a1 a3)
   let p10:=fun hu=>k145 p9 hu
   let p11:=fun hu=>k380 hu a3
   let p12:=nn (fun hu=>k84 p10 hu p11)
   let p13:=fun hu=>k376 p12 hu
   let p14:=fun hu=>k136 p9 hu
   let p15:=fun hu=>k237 a1 hu
   let p16:=nn (fun hu=>k44 p14 p15 hu)
   let p17:=fun hu=>k290 p16 hu
   k90 p8 p13 p17
  have k634:c 18 = 1 → c 30 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k619 hu
   let p1:=fun hu=>k628 hu a1 a2
   let p2:=fun hu=>k308 hu a2
   let p3:=nn (fun hu=>k50 p1 hu p2)
   let p4:=fun hu=>k301 p3 hu
   let p5:=fun hu=>k573 hu
   let p6:=fun hu=>k304 p3 hu
   let p7:=fun hu=>k117 hu a2
   let p8:=fun hu=>k631 hu p6 a1 p7
   let p9:=fun hu=>k566 hu
   let p10:=nn (fun hu=>k108 hu p8 p9)
   let p11:=nn (fun hu=>k633 hu a0 p10 a2)
   let p12:=fun hu=>k310 p11 hu
   let p13:=nn (fun hu=>k77 p5 p12 hu)
   let p14:=fun hu=>k358 p13 hu
   let p15:=nn (fun hu=>k87 hu p4 p14)
   let p16:=fun hu=>k213 hu p15
   let p17:=fun hu=>k208 hu p11
   let p18:=nn (fun hu=>k22 p16 p17 hu)
   let p19:=fun hu=>k212 p18 hu
   let p20:=nn (fun hu=>k72 hu p0 p19)
   let p21:=fun hu=>k351 p20 hu
   let p22:=fun hu=>k380 hu a2
   let p23:=nn (fun hu=>k84 p21 hu p22)
   let p24:=fun hu=>k249 a0 hu
   let p25:=fun hu=>k153 hu p18
   let p26:=fun hu=>k407 hu p0 p16 p25
   let p27:=fun hu=>k31 hu a0
   let p28:=fun hu=>k243 a0 hu
   let p29:=fun hu=>k335 hu p13
   let p30:=nn (fun hu=>k63 hu p28 p29)
   let p31:=fun hu=>k336 p30 hu
   let p32:=fun hu=>k313 p11 hu
   let p33:=nn (fun hu=>k104 p31 p32 hu)
   let p34:=fun hu=>k329 hu p33
   let p35:=fun hu=>k160 hu p10
   let p36:=nn (fun hu=>k10 p35 hu p25)
   let p37:=fun hu=>k158 p36 hu
   let p38:=nn (fun hu=>k42 p26 p37 hu)
   let p39:=fun hu=>k281 p38 hu
   k415 p23 p24 p26 p27 p34 p39
  have k635:c 14 = 2 → c 37 ≠ 2 → c 46 ≠ 0 → c 14 ≠ 0 → c 18 ≠ 1 → c 38 ≠ 0 → c 6 ≠ 0 → c 51 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k619 hu
   let p1:=fun hu=>k212 a0 hu
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k351 p2 hu
   let p4:=nn (fun hu=>k84 p3 hu a8)
   let p5:=fun hu=>k376 p4 hu
   let p6:=fun hu=>k282 hu p2
   let p7:=fun hu=>k153 hu a0
   let p8:=nn (fun hu=>k10 a6 hu p7)
   let p9:=fun hu=>k158 p8 hu
   let p10:=nn (fun hu=>k42 p6 p9 hu)
   let p11:=fun hu=>k281 p10 hu
   let p12:=nn (fun hu=>k68 a5 hu p11)
   let p13:=fun hu=>k346 p12 hu
   let p14:=fun hu=>k414 hu p5 p13 p6 p11
   let p15:=nn (fun hu=>k30 hu a4 p14)
   let p16:=fun hu=>k245 p15 hu
   let p17:=nn (fun hu=>k65 p16 hu a1)
   let p18:=fun hu=>k343 p17 hu
   let p19:=fun hu=>k216 hu p15
   let p20:=fun hu=>k287 p10 hu
   let p21:=fun hu=>k592 hu a6 p20 p9
   let p22:=nn (fun hu=>k589 p15 hu p21 a5)
   let p23:=fun hu=>k317 hu p22
   k469 p18 a7 a2 p19 p23
  have k636:c 42 = 2 → c 18 ≠ 1 → c 21 ≠ 1 → c 38 ≠ 0 → c 6 ≠ 0 → c 51 ≠ 1 → c 49 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k358 a0 hu
   let p1:=nn (fun hu=>k87 hu a6 p0)
   let p2:=fun hu=>k213 hu p1
   let p3:=fun hu=>k381 hu
   let p4:=nn (fun hu=>k593 a0 hu)
   let p5:=fun hu=>k163 hu p4
   let p6:=nn (fun hu=>k14 p3 p5 hu)
   let p7:=fun hu=>k166 p6 hu
   let p8:=fun hu=>k366 hu p1
   let p9:=fun hu=>k635 hu p7 p8 p2 a1 a3 a4 a5 a7
   let p10:=nn (fun hu=>k22 p2 hu p9)
   let p11:=fun hu=>k208 p10 hu
   let p12:=fun hu=>k311 hu a0
   let p13:=nn (fun hu=>k53 hu p11 p12)
   let p14:=fun hu=>k261 hu p13
   let p15:=fun hu=>k152 hu p10
   let p16:=nn (fun hu=>k10 a4 p15 hu)
   let p17:=fun hu=>k156 p16 hu
   k35 p14 a2 p17
  have k637:c 21 = 0 → c 25 ≠ 2 → c 30 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k109 hu a0
   let p1:=fun hu=>k117 hu a3
   let p2:=nn (fun hu=>k2 p0 hu p1)
   let p3:=fun hu=>k113 p2 hu
   let p4:=fun hu=>k634 hu a2 a3
   let p5:=fun hu=>k258 a0 hu
   let p6:=fun hu=>k293 hu a3
   let p7:=nn (fun hu=>k46 p5 hu p6)
   let p8:=fun hu=>k295 p7 hu
   let p9:=fun hu=>k261 a0 hu
   let p10:=fun hu=>k573 hu
   let p11:=fun hu=>k36 a0 hu
   let p12:=fun hu=>k119 p2 hu
   let p13:=fun hu=>k566 hu
   let p14:=nn (fun hu=>k108 hu p12 p13)
   let p15:=fun hu=>k348 hu p14
   let p16:=fun hu=>k154 hu a0
   let p17:=fun hu=>k628 hu a2 a3
   let p18:=fun hu=>k308 hu a3
   let p19:=nn (fun hu=>k50 p17 hu p18)
   let p20:=fun hu=>k301 p19 hu
   let p21:=fun hu=>k380 hu a3
   let p22:=fun hu=>k636 hu p4 p11 p15 p16 p3 p20 p21
   let p23:=nn (fun hu=>k77 p10 hu p22)
   let p24:=fun hu=>k310 hu p23
   let p25:=nn (fun hu=>k53 p9 p24 hu)
   let p26:=fun hu=>k314 p25 hu
   let p27:=nn (fun hu=>k104 hu p8 p26)
   let p28:=fun hu=>k336 hu p27
   let p29:=fun hu=>k334 hu p23
   let p30:=nn (fun hu=>k63 p28 p29 hu)
   let p31:=fun hu=>k244 hu p30
   let p32:=nn (fun hu=>k30 hu p4 p31)
   let p33:=fun hu=>k140 hu p7
   let p34:=nn (fun hu=>k624 p32 p33 p15 hu a1 p21)
   let p35:=fun hu=>k316 hu p34
   let p36:=nn (fun hu=>k55 a2 p35 hu)
   let p37:=fun hu=>k320 p36 hu
   let p38:=nn (fun hu=>k94 hu p3 p37)
   let p39:=fun hu=>k369 hu p38
   let p40:=fun hu=>k216 hu p32
   let p41:=fun hu=>k221 hu p36
   let p42:=nn (fun hu=>k25 p40 hu p41)
   let p43:=fun hu=>k223 p42 hu
   let p44:=fun hu=>k245 p32 hu
   let p45:=fun hu=>k381 hu
   let p46:=fun hu=>k277 hu p23
   let p47:=fun hu=>k576 hu p46
   let p48:=nn (fun hu=>k14 p45 hu p47)
   let p49:=fun hu=>k165 p48 hu
   let p50:=nn (fun hu=>k65 p44 p49 hu)
   let p51:=fun hu=>k344 p50 hu
   k82 p39 p43 p51
  have k638:c 14 ≠ 2 → c 30 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k628 hu a1 a2
   let p1:=fun hu=>k308 hu a2
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k304 p2 hu
   let p4:=fun hu=>k117 hu a2
   let p5:=fun hu=>k631 hu p3 a1 p4
   let p6:=fun hu=>k566 hu
   let p7:=nn (fun hu=>k108 hu p5 p6)
   let p8:=fun hu=>k160 hu p7
   let p9:=fun hu=>k629 hu p8 a0
   let p10:=fun hu=>k637 hu p9 a1 a2
   let p11:=fun hu=>k118 hu p7
   let p12:=nn (fun hu=>k2 p11 hu p4)
   let p13:=fun hu=>k110 p12 hu
   let p14:=nn (fun hu=>k35 p10 p13 hu)
   let p15:=fun hu=>k156 hu p14
   let p16:=nn (fun hu=>k10 p8 hu p15)
   let p17:=fun hu=>k573 hu
   let p18:=fun hu=>k634 hu a1 a2
   let p19:=fun hu=>k348 hu p7
   let p20:=fun hu=>k301 p2 hu
   let p21:=fun hu=>k380 hu a2
   let p22:=fun hu=>k636 hu p18 p13 p19 p8 p3 p20 p21
   let p23:=nn (fun hu=>k77 p17 hu p22)
   let p24:=fun hu=>k310 hu p23
   let p25:=fun hu=>k437 hu p10 p24 p15
   let p26:=nn (fun hu=>k22 p25 hu a0)
   k152 p16 p26
  have k639:c 30 ≠ 0 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k634 hu a0 a1
   let p1:=nn (fun hu=>k638 hu a0 a1)
   let p2:=fun hu=>k628 hu a0 a1
   let p3:=fun hu=>k308 hu a1
   let p4:=nn (fun hu=>k50 p2 hu p3)
   let p5:=fun hu=>k301 p4 hu
   let p6:=fun hu=>k215 p1 hu
   let p7:=nn (fun hu=>k87 hu p5 p6)
   let p8:=fun hu=>k366 hu p7
   let p9:=fun hu=>k24 hu p1
   let p10:=fun hu=>k304 p4 hu
   let p11:=fun hu=>k117 hu a1
   let p12:=fun hu=>k631 hu p10 a0 p11
   let p13:=fun hu=>k566 hu
   let p14:=nn (fun hu=>k108 hu p12 p13)
   let p15:=fun hu=>k348 hu p14
   let p16:=fun hu=>k160 hu p14
   let p17:=fun hu=>k380 hu a1
   let p18:=nn (fun hu=>k635 p1 hu p8 p9 p0 p15 p16 p10 p17)
   let p19:=fun hu=>k247 hu p18
   let p20:=nn (fun hu=>k30 hu p0 p19)
   let p21:=fun hu=>k242 p20 hu
   let p22:=fun hu=>k573 hu
   let p23:=fun hu=>k118 hu p14
   let p24:=nn (fun hu=>k2 p23 hu p11)
   let p25:=fun hu=>k110 p24 hu
   let p26:=fun hu=>k636 hu p0 p25 p15 p16 p10 p5 p17
   let p27:=nn (fun hu=>k77 p22 hu p26)
   let p28:=fun hu=>k334 hu p27
   let p29:=nn (fun hu=>k63 p21 p28 hu)
   let p30:=fun hu=>k338 p29 hu
   let p31:=fun hu=>k310 hu p27
   let p32:=fun hu=>k209 p1 hu
   let p33:=nn (fun hu=>k53 hu p31 p32)
   let p34:=fun hu=>k261 hu p33
   let p35:=fun hu=>k619 hu
   let p36:=fun hu=>k212 p1 hu
   let p37:=nn (fun hu=>k72 hu p35 p36)
   let p38:=fun hu=>k351 p37 hu
   let p39:=nn (fun hu=>k84 p38 hu p17)
   let p40:=fun hu=>k239 p20 hu
   k500 p30 p34 p31 p39 p40 p11
  have k640:c 46 = 1 → c 44 ≠ 2 → c 6 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k573 hu
   let p1:=nn (fun hu=>k639 hu a3)
   let p2:=fun hu=>k315 p1 hu
   let p3:=nn (fun hu=>k79 p2 hu a1)
   let p4:=fun hu=>k223 hu a0
   let p5:=fun hu=>k57 p1 hu
   let p6:=nn (fun hu=>k406 p3 p4 hu p5)
   let p7:=fun hu=>k321 p1 hu
   let p8:=fun hu=>k162 a2 hu
   let p9:=nn (fun hu=>k108 p7 hu p8)
   let p10:=fun hu=>k119 hu p9
   let p11:=fun hu=>k117 hu a3
   let p12:=nn (fun hu=>k2 hu p10 p11)
   let p13:=fun hu=>k109 p12 hu
   let p14:=fun hu=>k156 a2 hu
   let p15:=nn (fun hu=>k35 p13 hu p14)
   let p16:=fun hu=>k262 p15 hu
   let p17:=fun hu=>k159 a2 hu
   let p18:=nn (fun hu=>k621 p6 hu p16 p13 a1 p17 a3)
   let p19:=fun hu=>k334 p18 hu
   let p20:=fun hu=>k381 hu
   let p21:=fun hu=>k245 p6 hu
   let p22:=fun hu=>k343 hu a0
   let p23:=nn (fun hu=>k65 p21 p22 hu)
   let p24:=fun hu=>k166 hu p23
   let p25:=nn (fun hu=>k14 p20 hu p24)
   let p26:=fun hu=>k163 p25 hu
   let p27:=fun hu=>k593 hu p26
   k77 p0 p19 p27
  have k641:c 42 = 1 → c 44 ≠ 2 → c 49 ≠ 1 → c 6 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k639 hu a4)
   let p1:=fun hu=>k321 p0 hu
   let p2:=fun hu=>k162 a3 hu
   let p3:=nn (fun hu=>k108 p1 hu p2)
   let p4:=fun hu=>k119 hu p3
   let p5:=fun hu=>k117 hu a4
   let p6:=nn (fun hu=>k2 hu p4 p5)
   let p7:=fun hu=>k315 p0 hu
   let p8:=nn (fun hu=>k79 p7 hu a1)
   let p9:=fun hu=>k308 hu a4
   let p10:=fun hu=>k381 hu
   let p11:=fun hu=>k277 hu a0
   let p12:=fun hu=>k576 hu p11
   let p13:=nn (fun hu=>k14 p10 hu p12)
   let p14:=fun hu=>k165 p13 hu
   let p15:=fun hu=>k57 p0 hu
   let p16:=nn (fun hu=>k458 p8 hu p9 a2 p14 p15)
   let p17:=fun hu=>k334 hu a0
   let p18:=fun hu=>k310 hu a0
   let p19:=fun hu=>k159 a3 hu
   let p20:=nn (fun hu=>k621 p16 p17 p18 hu a1 p19 a4)
   k109 p6 p20
  have k642:c 44 ≠ 2 → c 49 ≠ 1 → c 6 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k573 hu
   let p1:=fun hu=>k641 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k77 p0 p1 hu)
   let p3:=fun hu=>k358 p2 hu
   let p4:=nn (fun hu=>k87 hu a1 p3)
   let p5:=fun hu=>k300 hu p4
   let p6:=fun hu=>k308 hu a3
   let p7:=nn (fun hu=>k50 p5 hu p6)
   let p8:=fun hu=>k640 hu a0 a2 a3
   let p9:=fun hu=>k366 hu p4
   let p10:=nn (fun hu=>k639 hu a3)
   let p11:=fun hu=>k219 hu p10
   let p12:=fun hu=>k57 p10 hu
   let p13:=nn (fun hu=>k469 p8 hu p9 p11 p12)
   k304 p7 p13
  have k643:c 42 = 2 → c 37 ≠ 0 → c 49 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k381 hu
   let p1:=nn (fun hu=>k593 a0 hu)
   let p2:=fun hu=>k163 hu p1
   let p3:=nn (fun hu=>k14 p0 p2 hu)
   let p4:=fun hu=>k166 p3 hu
   let p5:=nn (fun hu=>k65 a1 hu p4)
   let p6:=fun hu=>k358 a0 hu
   let p7:=nn (fun hu=>k87 hu a2 p6)
   let p8:=fun hu=>k300 hu p7
   let p9:=fun hu=>k308 hu a3
   let p10:=nn (fun hu=>k50 p8 hu p9)
   let p11:=fun hu=>k304 p10 hu
   let p12:=fun hu=>k366 hu p7
   let p13:=nn (fun hu=>k639 hu a3)
   let p14:=fun hu=>k219 hu p13
   let p15:=fun hu=>k57 p13 hu
   let p16:=nn (fun hu=>k469 hu p11 p12 p14 p15)
   k343 p5 p16
  have k644:c 18 = 0 → c 50 ≠ 1 → c 49 ≠ 1 → c 21 = 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=fun hu=>k259 a3 hu
   let p2:=fun hu=>k293 hu a4
   let p3:=nn (fun hu=>k46 hu p1 p2)
   let p4:=fun hu=>k139 hu p3
   let p5:=fun hu=>k242 a0 hu
   let p6:=fun hu=>k573 hu
   let p7:=fun hu=>k245 a0 hu
   let p8:=fun hu=>k643 hu p7 a2 a4
   let p9:=nn (fun hu=>k77 p6 hu p8)
   let p10:=fun hu=>k334 hu p9
   let p11:=nn (fun hu=>k63 p5 p10 hu)
   let p12:=fun hu=>k338 p11 hu
   let p13:=fun hu=>k239 a0 hu
   let p14:=fun hu=>k262 a3 hu
   let p15:=fun hu=>k36 hu a3
   let p16:=fun hu=>k597 hu p12 p13 p14 p15
   let p17:=nn (fun hu=>k6 p4 hu p16)
   let p18:=fun hu=>k137 p17 hu
   let p19:=nn (fun hu=>k44 p0 p18 hu)
   let p20:=fun hu=>k117 hu a4
   let p21:=fun hu=>k500 p12 p15 p14 hu p13 p20
   let p22:=fun hu=>k380 hu a4
   let p23:=nn (fun hu=>k84 hu p21 p22)
   let p24:=fun hu=>k375 p23 hu
   let p25:=nn (fun hu=>k90 p24 a1 hu)
   k290 p19 p25
  have k645:c 49 ≠ 1 → c 6 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k639 hu a2)
   let p1:=fun hu=>k321 p0 hu
   let p2:=fun hu=>k566 hu
   let p3:=nn (fun hu=>k108 p1 hu p2)
   let p4:=fun hu=>k349 hu p3
   let p5:=fun hu=>k161 hu p3
   let p6:=nn (fun hu=>k10 a1 p5 hu)
   let p7:=nn (fun hu=>k642 hu a0 p6 a2)
   let p8:=fun hu=>k347 hu p7
   let p9:=nn (fun hu=>k68 hu p4 p8)
   let p10:=nn (fun hu=>k598 p9 a1 hu)
   let p11:=fun hu=>k286 p10 hu
   let p12:=fun hu=>k119 hu p3
   let p13:=fun hu=>k117 hu a2
   let p14:=nn (fun hu=>k2 hu p12 p13)
   let p15:=fun hu=>k109 p14 hu
   let p16:=fun hu=>k156 p6 hu
   let p17:=nn (fun hu=>k35 p15 hu p16)
   let p18:=fun hu=>k644 hu p11 a0 p17 a2
   let p19:=fun hu=>k175 hu p9
   let p20:=fun hu=>k380 hu a2
   let p21:=fun hu=>k259 p17 hu
   let p22:=fun hu=>k293 hu a2
   let p23:=nn (fun hu=>k46 hu p21 p22)
   let p24:=fun hu=>k139 hu p23
   let p25:=fun hu=>k459 hu p19 p11 p20 p24
   let p26:=fun hu=>k250 hu p7
   k30 p18 p25 p26
  have k646:c 6 ≠ 0 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k573 hu
   let p1:=nn (fun hu=>k645 hu a0 a1)
   let p2:=fun hu=>k357 hu p1
   let p3:=nn (fun hu=>k77 p0 p2 hu)
   let p4:=fun hu=>k301 hu p1
   let p5:=fun hu=>k308 hu a1
   let p6:=nn (fun hu=>k50 hu p4 p5)
   let p7:=fun hu=>k620 p3 hu p6
   let p8:=nn (fun hu=>k639 hu a1)
   let p9:=fun hu=>k321 p8 hu
   let p10:=fun hu=>k566 hu
   let p11:=nn (fun hu=>k108 p9 hu p10)
   let p12:=fun hu=>k119 hu p11
   let p13:=fun hu=>k117 hu a1
   k2 p7 p12 p13
  have k647:c 49 = 1 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k301 hu a0
   let p1:=fun hu=>k308 hu a1
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=fun hu=>k297 p2 hu
   let p4:=fun hu=>k619 hu
   let p5:=fun hu=>k214 hu a0
   let p6:=nn (fun hu=>k646 hu a1)
   let p7:=fun hu=>k157 p6 hu
   let p8:=fun hu=>k12 p6 hu
   let p9:=fun hu=>k495 hu p5 p7 p8
   k72 p3 p4 p9
  have k648:c 42 = 2 → c 14 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k646 hu a2)
   let p1:=fun hu=>k154 p0 hu
   let p2:=fun hu=>k614 a0 hu
   let p3:=fun hu=>k157 p0 hu
   let p4:=fun hu=>k12 p0 hu
   let p5:=fun hu=>k495 hu a1 p3 p4
   let p6:=nn (fun hu=>k72 hu p2 p5)
   let p7:=fun hu=>k351 p6 hu
   let p8:=fun hu=>k380 hu a2
   let p9:=nn (fun hu=>k84 p7 hu p8)
   let p10:=fun hu=>k647 hu a2
   let p11:=nn (fun hu=>k643 a0 hu p10 a2)
   let p12:=fun hu=>k245 hu p11
   let p13:=fun hu=>k308 hu a2
   let p14:=fun hu=>k66 p11 hu
   let p15:=nn (fun hu=>k639 hu a2)
   let p16:=fun hu=>k57 p15 hu
   let p17:=fun hu=>k458 hu p12 p13 p10 p14 p16
   let p18:=fun hu=>k315 p15 hu
   let p19:=nn (fun hu=>k79 p18 p17 hu)
   let p20:=fun hu=>k347 hu p19
   let p21:=nn (fun hu=>k415 p9 p17 p3 p12 hu p20)
   let p22:=fun hu=>k329 p21 hu
   let p23:=fun hu=>k60 hu p21
   let p24:=fun hu=>k117 hu a2
   let p25:=nn (fun hu=>k500 p22 p1 hu p9 p23 p24)
   let p26:=fun hu=>k144 hu p21
   let p27:=nn (fun hu=>k507 p25 p1 hu p26 p23)
   let p28:=fun hu=>k259 hu p27
   let p29:=fun hu=>k250 hu p19
   let p30:=nn (fun hu=>k30 p12 hu p29)
   let p31:=fun hu=>k295 p27 hu
   let p32:=fun hu=>k47 hu p27
   let p33:=fun hu=>k160 p0 hu
   let p34:=fun hu=>k566 hu
   let p35:=nn (fun hu=>k108 p33 hu p34)
   let p36:=fun hu=>k349 hu p35
   let p37:=nn (fun hu=>k68 hu p36 p20)
   let p38:=fun hu=>k175 hu p37
   let p39:=fun hu=>k376 p9 hu
   let p40:=nn (fun hu=>k459 p30 p38 p39 p8 hu)
   let p41:=fun hu=>k136 p40 hu
   let p42:=fun hu=>k146 hu p9
   let p43:=fun hu=>k591 p30 hu p31 p32 p41 p42
   k35 p1 p28 p43
  have k649:c 32 = 2 → c 14 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k619 hu
   let p1:=nn (fun hu=>k646 hu a2)
   let p2:=fun hu=>k157 p1 hu
   let p3:=fun hu=>k12 p1 hu
   let p4:=fun hu=>k495 hu a1 p2 p3
   let p5:=nn (fun hu=>k72 hu p0 p4)
   let p6:=fun hu=>k329 a0 hu
   let p7:=fun hu=>k154 p1 hu
   let p8:=fun hu=>k573 hu
   let p9:=fun hu=>k648 hu a1 a2
   let p10:=nn (fun hu=>k77 p8 hu p9)
   let p11:=fun hu=>k310 hu p10
   let p12:=fun hu=>k60 hu a0
   let p13:=fun hu=>k117 hu a2
   let p14:=fun hu=>k500 p6 p7 p11 hu p12 p13
   let p15:=fun hu=>k380 hu a2
   let p16:=nn (fun hu=>k84 hu p14 p15)
   k351 p5 p16
  have k650:c 18 ≠ 0 → c 14 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k619 hu
   let p1:=nn (fun hu=>k646 hu a2)
   let p2:=fun hu=>k157 p1 hu
   let p3:=fun hu=>k12 p1 hu
   let p4:=fun hu=>k495 hu a1 p2 p3
   let p5:=nn (fun hu=>k72 hu p0 p4)
   let p6:=fun hu=>k351 p5 hu
   let p7:=fun hu=>k380 hu a2
   let p8:=nn (fun hu=>k84 p6 hu p7)
   let p9:=fun hu=>k308 hu a2
   let p10:=fun hu=>k647 hu a2
   let p11:=fun hu=>k381 hu
   let p12:=fun hu=>k573 hu
   let p13:=fun hu=>k648 hu a1 a2
   let p14:=nn (fun hu=>k77 p12 hu p13)
   let p15:=fun hu=>k277 hu p14
   let p16:=fun hu=>k576 hu p15
   let p17:=nn (fun hu=>k14 p11 hu p16)
   let p18:=fun hu=>k165 p17 hu
   let p19:=nn (fun hu=>k639 hu a2)
   let p20:=fun hu=>k57 p19 hu
   let p21:=fun hu=>k458 hu a0 p9 p10 p18 p20
   let p22:=fun hu=>k649 hu a1 a2
   let p23:=fun hu=>k315 p19 hu
   let p24:=nn (fun hu=>k79 p23 p21 hu)
   let p25:=fun hu=>k347 hu p24
   k415 p8 p21 p2 a0 p22 p25
  have k651:c 14 ≠ 1 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k650 hu a0 a1)
   let p1:=fun hu=>k242 p0 hu
   let p2:=fun hu=>k573 hu
   let p3:=fun hu=>k648 hu a0 a1
   let p4:=nn (fun hu=>k77 p2 hu p3)
   let p5:=fun hu=>k334 hu p4
   let p6:=nn (fun hu=>k63 p1 p5 hu)
   let p7:=fun hu=>k338 p6 hu
   let p8:=fun hu=>k239 p0 hu
   let p9:=fun hu=>k649 hu a0 a1
   let p10:=nn (fun hu=>k59 p8 hu p9)
   let p11:=fun hu=>k328 p10 hu
   let p12:=fun hu=>k310 hu p4
   let p13:=fun hu=>k293 hu a1
   let p14:=nn (fun hu=>k646 hu a1)
   let p15:=fun hu=>k154 p14 hu
   k471 p7 p11 p12 p13 p15
  have k652:c 18 = 0 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=fun hu=>k573 hu
   let p2:=fun hu=>k245 a0 hu
   let p3:=fun hu=>k647 hu a1
   let p4:=fun hu=>k643 hu p2 p3 a1
   let p5:=nn (fun hu=>k77 p1 hu p4)
   let p6:=fun hu=>k334 hu p5
   let p7:=nn (fun hu=>k63 p0 p6 hu)
   let p8:=fun hu=>k338 p7 hu
   let p9:=nn (fun hu=>k646 hu a1)
   let p10:=fun hu=>k154 p9 hu
   let p11:=nn (fun hu=>k651 hu a1)
   let p12:=fun hu=>k208 p11 hu
   let p13:=fun hu=>k239 a0 hu
   let p14:=fun hu=>k117 hu a1
   let p15:=fun hu=>k500 p8 p10 p12 hu p13 p14
   let p16:=fun hu=>k380 hu a1
   let p17:=nn (fun hu=>k84 hu p15 p16)
   let p18:=fun hu=>k375 p17 hu
   let p19:=fun hu=>k157 p9 hu
   let p20:=fun hu=>k351 hu p17
   let p21:=fun hu=>k617 a0 hu
   let p22:=nn (fun hu=>k72 p20 p21 hu)
   let p23:=fun hu=>k284 hu p22
   let p24:=nn (fun hu=>k42 p19 hu p23)
   let p25:=fun hu=>k286 p24 hu
   let p26:=fun hu=>k236 a0 hu
   let p27:=fun hu=>k145 hu p17
   let p28:=fun hu=>k597 hu p8 p13 p12 p10
   let p29:=nn (fun hu=>k6 p27 hu p28)
   let p30:=fun hu=>k137 p29 hu
   let p31:=nn (fun hu=>k44 p26 p30 hu)
   let p32:=fun hu=>k290 p31 hu
   k90 p18 p25 p32
  have k653:c 18 = 1 → c 48 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k639 hu a2)
   let p1:=fun hu=>k246 a0 hu
   let p2:=fun hu=>k308 hu a2
   let p3:=fun hu=>k647 hu a2
   let p4:=fun hu=>k173 hu a0
   let p5:=nn (fun hu=>k587 p0 p1 p2 p3 p4 hu)
   let p6:=fun hu=>k380 hu a2
   let p7:=nn (fun hu=>k646 hu a2)
   let p8:=fun hu=>k157 p7 hu
   let p9:=fun hu=>k619 hu
   let p10:=nn (fun hu=>k84 hu a1 p6)
   let p11:=fun hu=>k145 hu p10
   let p12:=nn (fun hu=>k513 p6 p8 p9 a0 p11 a1 hu)
   k70 p5 p12
  have k654:c 37 = 1 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k165 hu a0
   let p2:=nn (fun hu=>k14 p0 p1 hu)
   let p3:=nn (fun hu=>k576 p2 hu)
   let p4:=fun hu=>k573 hu
   let p5:=fun hu=>k66 hu a0
   let p6:=fun hu=>k647 hu a1
   let p7:=fun hu=>k643 hu p5 p6 a1
   let p8:=nn (fun hu=>k77 p4 hu p7)
   k277 p3 p8
  have k655:c 54 = 2 → False :=fun a0=>
   let p0:=fun hu=>k652 hu a0
   let p1:=nn (fun hu=>k639 hu a0)
   let p2:=fun hu=>k315 p1 hu
   let p3:=fun hu=>k308 hu a0
   let p4:=fun hu=>k647 hu a0
   let p5:=fun hu=>k654 hu a0
   let p6:=fun hu=>k57 p1 hu
   let p7:=fun hu=>k458 hu p0 p3 p4 p5 p6
   let p8:=nn (fun hu=>k79 p2 p7 hu)
   let p9:=fun hu=>k250 hu p8
   let p10:=nn (fun hu=>k30 p0 hu p9)
   let p11:=nn (fun hu=>k653 p10 hu a0)
   let p12:=nn (fun hu=>k646 hu a0)
   let p13:=fun hu=>k157 p12 hu
   let p14:=fun hu=>k347 hu p8
   let p15:=nn (fun hu=>k415 p11 p7 p13 p0 hu p14)
   let p16:=fun hu=>k329 p15 hu
   let p17:=fun hu=>k154 p12 hu
   let p18:=nn (fun hu=>k651 hu a0)
   let p19:=fun hu=>k208 p18 hu
   let p20:=fun hu=>k60 hu p15
   let p21:=fun hu=>k117 hu a0
   k500 p16 p17 p19 p11 p20 p21
  have k656:c 21 ≠ 0 → c 50 = 0 → c 56 ≠ 2 → c 32 ≠ 0 → c 51 ≠ 1 → c 48 = 1 → c 30 ≠ 2 → c 9 ≠ 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k500 a2 a0 a8 a5 a3 hu)
   let p1:=fun hu=>k114 p0 hu
   let p2:=nn (fun hu=>k94 hu a4 p1)
   let p3:=fun hu=>k318 hu p2
   let p4:=nn (fun hu=>k55 p3 hu a6)
   let p5:=fun hu=>k322 p4 hu
   let p6:=fun hu=>k541 a8 hu
   let p7:=nn (fun hu=>k108 hu p5 p6)
   let p8:=fun hu=>k160 hu p7
   let p9:=fun hu=>k111 p0 hu
   let p10:=nn (fun hu=>k35 a0 hu p9)
   let p11:=fun hu=>k155 hu p10
   let p12:=nn (fun hu=>k10 p8 p11 hu)
   let p13:=fun hu=>k348 hu p7
   let p14:=nn (fun hu=>k626 a1 a7 p13 hu)
   let p15:=nn (fun hu=>k629 p14 p8 hu)
   k153 p12 p15
  have k657:c 58 = 1 → c 51 ≠ 1 → c 0 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k322 hu a0
   let p1:=nn (fun hu=>k55 hu p0 a3)
   let p2:=fun hu=>k318 p1 hu
   let p3:=fun hu=>k119 hu a0
   let p4:=nn (fun hu=>k2 a2 p3 hu)
   let p5:=fun hu=>k114 p4 hu
   k94 p2 a1 p5
  have k658:c 4 = 0 → c 51 ≠ 1 → c 48 = 1 → c 30 ≠ 2 → c 18 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k376 a2 hu
   let p1:=fun hu=>k136 a0 hu
   let p2:=fun hu=>k237 a4 hu
   let p3:=nn (fun hu=>k44 p1 p2 hu)
   let p4:=fun hu=>k290 p3 hu
   let p5:=nn (fun hu=>k90 hu p0 p4)
   let p6:=fun hu=>k7 a0 hu
   let p7:=nn (fun hu=>k410 a4 p6 p1 hu)
   let p8:=fun hu=>k329 p7 hu
   let p9:=fun hu=>k142 a0 hu
   let p10:=fun hu=>k173 hu a4
   let p11:=nn (fun hu=>k656 hu p5 p8 p9 a1 a2 a3 p10 a5)
   let p12:=fun hu=>k261 p11 hu
   let p13:=fun hu=>k379 a2 hu
   let p14:=fun hu=>k655 hu
   let p15:=nn (fun hu=>k100 hu p13 p14)
   let p16:=fun hu=>k115 hu p15
   let p17:=fun hu=>k657 hu a1 p16 a3
   let p18:=fun hu=>k541 a5 hu
   let p19:=nn (fun hu=>k108 hu p17 p18)
   let p20:=fun hu=>k348 hu p19
   let p21:=nn (fun hu=>k626 p5 p10 p20 hu)
   let p22:=fun hu=>k160 hu p19
   let p23:=nn (fun hu=>k629 p21 p22 hu)
   let p24:=fun hu=>k209 p23 hu
   k53 p12 a5 p24
  have k659:c 48 = 1 → c 25 ≠ 0 → c 30 ≠ 2 → c 28 ≠ 2 → c 18 = 1 → c 42 = 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k310 hu a5
   let p1:=fun hu=>k379 a0 hu
   let p2:=fun hu=>k655 hu
   let p3:=nn (fun hu=>k100 hu p1 p2)
   let p4:=fun hu=>k291 hu p3
   let p5:=fun hu=>k306 hu p3
   let p6:=nn (fun hu=>k50 p5 hu a3)
   let p7:=fun hu=>k304 p6 hu
   let p8:=fun hu=>k658 hu p7 a0 a2 a4 p0
   let p9:=fun hu=>k146 hu a0
   let p10:=nn (fun hu=>k6 p8 p9 hu)
   let p11:=fun hu=>k141 p10 hu
   let p12:=nn (fun hu=>k46 p4 hu p11)
   let p13:=fun hu=>k243 a4 hu
   let p14:=nn (fun hu=>k448 p12 a6 p8 p13 hu)
   let p15:=fun hu=>k314 hu p14
   let p16:=nn (fun hu=>k53 hu p0 p15)
   let p17:=fun hu=>k261 hu p16
   let p18:=fun hu=>k259 hu p12
   let p19:=fun hu=>k115 hu p3
   let p20:=fun hu=>k657 hu p7 p19 a2
   let p21:=fun hu=>k541 p0 hu
   let p22:=nn (fun hu=>k108 hu p20 p21)
   let p23:=fun hu=>k160 hu p22
   let p24:=fun hu=>k249 a4 hu
   let p25:=fun hu=>k144 p10 hu
   let p26:=nn (fun hu=>k415 a0 p24 a1 a6 p25 hu)
   let p27:=fun hu=>k281 hu p26
   let p28:=nn (fun hu=>k42 a1 hu p27)
   let p29:=fun hu=>k158 hu p28
   let p30:=nn (fun hu=>k10 p23 p29 hu)
   let p31:=fun hu=>k156 p30 hu
   k35 p17 p18 p31
  have k660:c 25 ≠ 2 → c 50 ≠ 2 → c 38 ≠ 0 → c 25 ≠ 0 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k626 hu a4 a2 a0
   let p1:=nn (fun hu=>k42 a3 hu a0)
   let p2:=fun hu=>k286 p1 hu
   k90 p0 p2 a1
  have k661:c 28 = 1 → c 48 ≠ 1 → c 25 ≠ 0 → c 30 ≠ 2 → c 18 = 1 → c 46 ≠ 2 → c 42 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k307 a0 hu
   let p1:=fun hu=>k653 a4 a1 hu
   let p2:=nn (fun hu=>k100 hu p0 p1)
   let p3:=fun hu=>k310 hu a6
   let p4:=fun hu=>k378 hu p2
   let p5:=nn (fun hu=>k84 p4 a1 hu)
   let p6:=fun hu=>k377 p5 hu
   let p7:=fun hu=>k304 a0 hu
   let p8:=fun hu=>k115 hu p2
   let p9:=fun hu=>k657 hu p7 p8 a3
   let p10:=fun hu=>k541 p3 hu
   let p11:=nn (fun hu=>k108 hu p9 p10)
   let p12:=fun hu=>k348 hu p11
   let p13:=fun hu=>k173 hu a4
   let p14:=nn (fun hu=>k660 hu p6 p12 a2 p13)
   let p15:=fun hu=>k160 hu p11
   let p16:=nn (fun hu=>k629 p14 p15 hu)
   let p17:=fun hu=>k209 p16 hu
   let p18:=nn (fun hu=>k53 hu p3 p17)
   let p19:=fun hu=>k261 hu p18
   let p20:=fun hu=>k159 hu p14
   let p21:=nn (fun hu=>k10 p15 hu p20)
   let p22:=fun hu=>k155 p21 hu
   let p23:=nn (fun hu=>k35 p19 p22 hu)
   let p24:=fun hu=>k260 p23 hu
   let p25:=nn (fun hu=>k425 p2 hu a1 p24)
   let p26:=fun hu=>k7 p25 hu
   let p27:=fun hu=>k136 p25 hu
   let p28:=fun hu=>k291 hu p2
   let p29:=nn (fun hu=>k453 p23 p28 p3 hu)
   let p30:=fun hu=>k329 hu p29
   k410 a4 p26 p27 p30
  have k662:c 25 ≠ 0 → c 30 ≠ 2 → c 28 ≠ 2 → c 37 = 2 → c 42 = 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k247 hu a3
   let p1:=nn (fun hu=>k30 a5 hu p0)
   let p2:=fun hu=>k659 hu a0 a1 a2 p1 a4 a5
   let p3:=fun hu=>k344 a3 hu
   let p4:=fun hu=>k661 hu p2 a0 a1 p1 p3 a4
   let p5:=nn (fun hu=>k50 hu p4 a2)
   let p6:=fun hu=>k655 hu
   let p7:=fun hu=>k588 hu p5 p6
   let p8:=nn (fun hu=>k55 hu p7 a1)
   let p9:=fun hu=>k67 hu a3
   let p10:=fun hu=>k357 a4 hu
   let p11:=fun hu=>k173 hu p1
   let p12:=nn (fun hu=>k587 p8 p9 a2 p10 p11 hu)
   let p13:=fun hu=>k175 hu p12
   let p14:=fun hu=>k297 p5 hu
   let p15:=fun hu=>k619 hu
   let p16:=nn (fun hu=>k72 p14 p15 hu)
   let p17:=fun hu=>k284 hu p16
   let p18:=nn (fun hu=>k42 a0 hu p17)
   let p19:=fun hu=>k286 p18 hu
   let p20:=fun hu=>k353 p16 hu
   let p21:=nn (fun hu=>k84 hu p2 p20)
   let p22:=fun hu=>k145 hu p21
   k459 p1 p13 p19 p20 p22
  have k663:c 30 ≠ 2 → c 28 ≠ 2 → c 37 = 2 → c 42 = 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k662 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k619 hu
   let p2:=fun hu=>k310 hu a3
   let p3:=fun hu=>k67 hu a2
   let p4:=fun hu=>k357 a3 hu
   let p5:=fun hu=>k247 hu a2
   let p6:=nn (fun hu=>k30 a4 hu p5)
   let p7:=fun hu=>k173 hu p6
   let p8:=fun hu=>k279 p0 hu
   let p9:=fun hu=>k587 hu p3 a1 p4 p7 p8
   let p10:=nn (fun hu=>k55 p9 hu a0)
   let p11:=fun hu=>k655 hu
   let p12:=fun hu=>k588 p10 hu p11
   let p13:=nn (fun hu=>k50 p12 hu a1)
   let p14:=fun hu=>k307 p13 hu
   let p15:=nn (fun hu=>k100 hu p14 p11)
   let p16:=fun hu=>k291 hu p15
   let p17:=fun hu=>k319 p10 hu
   let p18:=fun hu=>k378 hu p15
   let p19:=fun hu=>k282 p0 hu
   let p20:=nn (fun hu=>k72 p19 p1 hu)
   let p21:=fun hu=>k353 p20 hu
   let p22:=nn (fun hu=>k84 p18 hu p21)
   let p23:=fun hu=>k658 hu p17 p22 a0 p6 p2
   let p24:=fun hu=>k146 hu p22
   let p25:=nn (fun hu=>k6 p23 p24 hu)
   let p26:=fun hu=>k141 p25 hu
   let p27:=nn (fun hu=>k46 p16 hu p26)
   let p28:=fun hu=>k334 hu a3
   let p29:=nn (fun hu=>k448 p27 a4 p23 p28 hu)
   let p30:=fun hu=>k314 hu p29
   let p31:=nn (fun hu=>k53 hu p2 p30)
   let p32:=fun hu=>k207 hu p31
   let p33:=nn (fun hu=>k407 p0 p1 p32 hu)
   let p34:=fun hu=>k261 hu p31
   let p35:=fun hu=>k259 hu p27
   let p36:=nn (fun hu=>k35 p34 p35 hu)
   k156 p33 p36
  have k664:c 25 = 0 → c 54 ≠ 1 → c 26 ≠ 1 → c 42 = 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k619 hu
   let p1:=fun hu=>k310 hu a3
   let p2:=fun hu=>k157 hu a0
   let p3:=fun hu=>k646 p2 hu
   let p4:=nn (fun hu=>k100 hu a1 p3)
   let p5:=fun hu=>k291 hu p4
   let p6:=fun hu=>k285 a0 hu
   let p7:=fun hu=>k378 hu p4
   let p8:=fun hu=>k282 a0 hu
   let p9:=nn (fun hu=>k72 p8 p0 hu)
   let p10:=fun hu=>k353 p9 hu
   let p11:=nn (fun hu=>k84 p7 hu p10)
   let p12:=fun hu=>k376 p11 hu
   let p13:=nn (fun hu=>k90 p6 p12 hu)
   let p14:=fun hu=>k290 hu p13
   let p15:=nn (fun hu=>k44 hu a2 p14)
   let p16:=fun hu=>k136 hu p15
   let p17:=fun hu=>k449 hu p16 p10 a1
   let p18:=nn (fun hu=>k46 p5 hu p17)
   let p19:=fun hu=>k334 hu a3
   let p20:=nn (fun hu=>k448 p18 a4 p16 p19 hu)
   let p21:=fun hu=>k314 hu p20
   let p22:=nn (fun hu=>k53 hu p1 p21)
   let p23:=fun hu=>k207 hu p22
   let p24:=nn (fun hu=>k407 a0 p0 p23 hu)
   let p25:=fun hu=>k261 hu p22
   let p26:=fun hu=>k259 hu p18
   let p27:=nn (fun hu=>k35 p25 p26 hu)
   k156 p24 p27
  have k665:c 4 ≠ 0 → c 48 ≠ 2 → c 54 ≠ 1 → c 51 ≠ 1 → c 30 ≠ 0 → c 18 = 1 → c 42 = 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k237 a5 hu
   let p1:=fun hu=>k664 hu a2 p0 a6 a7
   let p2:=fun hu=>k639 a4 hu
   let p3:=nn (fun hu=>k100 hu a2 p2)
   let p4:=fun hu=>k449 hu a0 a1 a2
   let p5:=nn (fun hu=>k425 p3 a0 hu p4)
   let p6:=fun hu=>k249 a5 hu
   let p7:=fun hu=>k291 hu p3
   let p8:=nn (fun hu=>k46 p7 hu p4)
   let p9:=fun hu=>k140 hu p8
   let p10:=nn (fun hu=>k6 a0 p9 hu)
   let p11:=fun hu=>k144 p10 hu
   let p12:=nn (fun hu=>k415 p5 p6 p1 a7 p11 hu)
   let p13:=fun hu=>k281 hu p12
   let p14:=nn (fun hu=>k42 p1 hu p13)
   let p15:=fun hu=>k158 hu p14
   let p16:=fun hu=>k310 hu a6
   let p17:=fun hu=>k243 a5 hu
   let p18:=nn (fun hu=>k448 p8 a7 a0 p17 hu)
   let p19:=fun hu=>k314 hu p18
   let p20:=nn (fun hu=>k53 hu p16 p19)
   let p21:=fun hu=>k261 hu p20
   let p22:=fun hu=>k259 hu p8
   let p23:=nn (fun hu=>k35 p21 p22 hu)
   let p24:=fun hu=>k156 hu p23
   let p25:=nn (fun hu=>k10 hu p15 p24)
   let p26:=fun hu=>k111 hu p23
   let p27:=fun hu=>k631 hu a3 a4 p26
   let p28:=fun hu=>k541 p16 hu
   let p29:=nn (fun hu=>k108 hu p27 p28)
   k160 p25 p29
  have k666:c 48 ≠ 2 → c 54 ≠ 1 → c 51 ≠ 1 → c 38 ≠ 0 → c 30 ≠ 0 → c 18 = 1 → c 42 = 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k665 hu a0 a1 a2 a4 a5 a6 a7)
   let p1:=fun hu=>k136 p0 hu
   let p2:=fun hu=>k237 a5 hu
   let p3:=nn (fun hu=>k44 p1 p2 hu)
   let p4:=fun hu=>k290 p3 hu
   let p5:=fun hu=>k664 hu a1 p2 a6 a7
   let p6:=fun hu=>k173 hu a5
   let p7:=nn (fun hu=>k660 hu p4 a3 p5 p6)
   let p8:=fun hu=>k281 p7 hu
   let p9:=nn (fun hu=>k68 a3 hu p8)
   let p10:=fun hu=>k349 p9 hu
   let p11:=fun hu=>k310 hu a6
   let p12:=fun hu=>k541 p11 hu
   let p13:=nn (fun hu=>k108 hu p10 p12)
   let p14:=fun hu=>k160 hu p13
   let p15:=fun hu=>k159 hu p7
   let p16:=nn (fun hu=>k10 p14 hu p15)
   let p17:=fun hu=>k155 p16 hu
   let p18:=fun hu=>k139 p0 hu
   let p19:=fun hu=>k7 p0 hu
   let p20:=nn (fun hu=>k410 a5 p19 p1 hu)
   let p21:=fun hu=>k329 p20 hu
   let p22:=fun hu=>k453 hu p18 p11 p21
   let p23:=nn (fun hu=>k35 hu p17 p22)
   let p24:=nn (fun hu=>k629 p7 p14 hu)
   let p25:=fun hu=>k209 p24 hu
   let p26:=nn (fun hu=>k53 hu p11 p25)
   k261 p23 p26
  have k667:c 28 ≠ 2 → c 37 = 2 → c 42 = 1 → c 44 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k247 hu a1
   let p1:=nn (fun hu=>k30 a4 hu p0)
   let p2:=fun hu=>k217 hu p1
   let p3:=nn (fun hu=>k663 hu a0 a1 a2 a4)
   let p4:=fun hu=>k221 hu p3
   let p5:=nn (fun hu=>k25 hu p2 p4)
   let p6:=fun hu=>k222 p5 hu
   let p7:=fun hu=>k344 a1 hu
   let p8:=nn (fun hu=>k82 p6 hu p7)
   let p9:=fun hu=>k370 p8 hu
   let p10:=fun hu=>k320 p3 hu
   let p11:=nn (fun hu=>k94 hu p9 p10)
   let p12:=fun hu=>k303 hu p11
   let p13:=nn (fun hu=>k50 p12 hu a0)
   let p14:=fun hu=>k307 p13 hu
   let p15:=fun hu=>k655 hu
   let p16:=nn (fun hu=>k100 hu p14 p15)
   let p17:=fun hu=>k317 p3 hu
   let p18:=nn (fun hu=>k79 hu a3 p17)
   let p19:=fun hu=>k345 hu p18
   let p20:=fun hu=>k57 hu p3
   let p21:=nn (fun hu=>k666 hu p14 p9 p19 p20 p1 a2 a4)
   let p22:=fun hu=>k86 hu p21
   let p23:=fun hu=>k310 hu a2
   let p24:=fun hu=>k377 p21 hu
   let p25:=fun hu=>k237 p1 hu
   let p26:=fun hu=>k664 hu p14 p25 a2 a4
   let p27:=fun hu=>k173 hu p1
   let p28:=nn (fun hu=>k660 hu p24 p19 p26 p27)
   let p29:=fun hu=>k281 p28 hu
   let p30:=nn (fun hu=>k68 p19 hu p29)
   let p31:=fun hu=>k349 p30 hu
   let p32:=fun hu=>k541 p23 hu
   let p33:=nn (fun hu=>k108 hu p31 p32)
   let p34:=fun hu=>k160 hu p33
   let p35:=nn (fun hu=>k629 p28 p34 hu)
   let p36:=fun hu=>k209 p35 hu
   let p37:=nn (fun hu=>k53 hu p23 p36)
   let p38:=fun hu=>k261 hu p37
   let p39:=fun hu=>k159 hu p28
   let p40:=nn (fun hu=>k10 p34 hu p39)
   let p41:=fun hu=>k155 p40 hu
   let p42:=nn (fun hu=>k35 p38 p41 hu)
   let p43:=fun hu=>k260 p42 hu
   let p44:=nn (fun hu=>k425 p16 hu p22 p43)
   let p45:=fun hu=>k7 p44 hu
   let p46:=fun hu=>k136 p44 hu
   let p47:=fun hu=>k291 hu p16
   let p48:=nn (fun hu=>k453 p42 p47 p23 hu)
   let p49:=fun hu=>k329 hu p48
   k410 p1 p45 p46 p49
  have k668:c 58 = 1 → c 50 ≠ 2 → c 51 ≠ 1 → c 25 ≠ 0 → c 0 ≠ 0 → c 9 ≠ 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k657 a0 a2 a4 hu)
   let p1:=fun hu=>k317 p0 hu
   let p2:=nn (fun hu=>k79 hu a6 p1)
   let p3:=fun hu=>k345 hu p2
   let p4:=nn (fun hu=>k660 hu a1 p3 a3 a5)
   let p5:=fun hu=>k349 hu a0
   let p6:=nn (fun hu=>k68 p3 p5 hu)
   k281 p4 p6
  have k669:c 48 = 2 → c 51 ≠ 1 → c 25 ≠ 0 → c 0 ≠ 0 → c 18 = 1 → c 29 ≠ 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k377 a0 hu
   let p1:=fun hu=>k173 hu a4
   let p2:=fun hu=>k668 hu p0 a1 a2 a3 p1 a6
   let p3:=fun hu=>k541 a5 hu
   let p4:=nn (fun hu=>k108 hu p2 p3)
   let p5:=fun hu=>k348 hu p4
   let p6:=nn (fun hu=>k660 hu p0 p5 a2 p1)
   let p7:=fun hu=>k160 hu p4
   let p8:=nn (fun hu=>k629 p6 p7 hu)
   let p9:=fun hu=>k209 p8 hu
   let p10:=nn (fun hu=>k53 hu a5 p9)
   let p11:=fun hu=>k261 hu p10
   let p12:=fun hu=>k159 hu p6
   let p13:=nn (fun hu=>k10 p7 hu p12)
   let p14:=fun hu=>k155 p13 hu
   let p15:=nn (fun hu=>k35 p11 p14 hu)
   let p16:=fun hu=>k111 hu p15
   let p17:=nn (fun hu=>k2 a3 hu p16)
   let p18:=fun hu=>k380 a0 hu
   let p19:=fun hu=>k86 hu a0
   let p20:=nn (fun hu=>k443 p17 p11 p18 hu p19)
   let p21:=fun hu=>k7 p20 hu
   let p22:=fun hu=>k136 p20 hu
   let p23:=nn (fun hu=>k479 p17 hu p11 a5 p18 p19)
   let p24:=fun hu=>k329 hu p23
   k410 a4 p21 p22 p24
  have k670:c 37 = 2 → c 42 = 1 → c 44 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k357 a1 hu
   let p1:=nn (fun hu=>k667 hu a0 a1 a2 a3)
   let p2:=fun hu=>k302 p1 hu
   let p3:=nn (fun hu=>k87 hu p0 p2)
   let p4:=fun hu=>k366 hu p3
   let p5:=fun hu=>k344 a0 hu
   let p6:=nn (fun hu=>k82 p4 hu p5)
   let p7:=fun hu=>k370 p6 hu
   let p8:=fun hu=>k619 hu
   let p9:=fun hu=>k299 p1 hu
   let p10:=nn (fun hu=>k72 hu p8 p9)
   let p11:=fun hu=>k282 hu p10
   let p12:=fun hu=>k52 hu p1
   let p13:=fun hu=>k655 hu
   let p14:=fun hu=>k478 hu p5 p12 p0 p13
   let p15:=fun hu=>k247 hu a0
   let p16:=nn (fun hu=>k30 a3 hu p15)
   let p17:=fun hu=>k310 hu a1
   let p18:=fun hu=>k669 hu p7 p11 p14 p16 p17 a2
   let p19:=fun hu=>k351 p10 hu
   let p20:=nn (fun hu=>k84 p19 hu p18)
   let p21:=fun hu=>k379 p20 hu
   let p22:=fun hu=>k305 p1 hu
   let p23:=nn (fun hu=>k94 hu p7 p22)
   let p24:=fun hu=>k318 hu p23
   let p25:=nn (fun hu=>k665 hu p18 p21 p7 p24 p16 a1 a3)
   let p26:=nn (fun hu=>k658 p25 p7 p20 hu p16 p17)
   let p27:=nn (fun hu=>k666 p18 p21 p7 hu p24 p16 a1 a3)
   let p28:=fun hu=>k345 p27 hu
   let p29:=nn (fun hu=>k79 p28 a2 hu)
   k317 p26 p29
  have k671:c 38 = 0 → c 51 ≠ 1 → c 48 ≠ 2 → c 25 ≠ 0 → c 18 = 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k619 hu
   let p1:=fun hu=>k348 a0 hu
   let p2:=fun hu=>k566 hu
   let p3:=nn (fun hu=>k108 p1 hu p2)
   let p4:=fun hu=>k345 a0 hu
   let p5:=nn (fun hu=>k79 p4 a5 hu)
   let p6:=fun hu=>k317 hu p5
   let p7:=nn (fun hu=>k657 p3 a1 hu p6)
   let p8:=fun hu=>k115 p7 hu
   let p9:=fun hu=>k655 hu
   let p10:=nn (fun hu=>k100 p8 hu p9)
   let p11:=fun hu=>k379 hu p10
   let p12:=fun hu=>k70 a0 hu
   let p13:=nn (fun hu=>k513 a2 a3 p0 a4 hu p11 p12)
   let p14:=nn (fun hu=>k84 hu p11 a2)
   k145 p13 p14
  have k672:c 0 = 0 → c 46 ≠ 2 → c 38 ≠ 0 → c 51 ≠ 1 → c 9 ≠ 1 → c 42 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=fun hu=>k310 hu a5
   let p2:=fun hu=>k541 p1 hu
   let p3:=nn (fun hu=>k108 p0 hu p2)
   let p4:=fun hu=>k381 hu
   let p5:=fun hu=>k277 hu a5
   let p6:=fun hu=>k576 hu p5
   let p7:=nn (fun hu=>k14 p4 hu p6)
   let p8:=fun hu=>k165 p7 hu
   let p9:=fun hu=>k112 a0 hu
   let p10:=nn (fun hu=>k94 p9 a3 hu)
   let p11:=fun hu=>k305 hu p10
   let p12:=fun hu=>k357 a5 hu
   let p13:=fun hu=>k587 hu p8 p11 p12 a4 a2
   let p14:=fun hu=>k3 a0 hu
   k631 p3 a3 p13 p14
  have k673:c 7 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k14 hu a0 a1)
   k381 p0
  have k674:c 39 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k72 a1 hu a0)
   k619 p0
  have k675:c 42 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k77 hu a1 a0)
   k573 p0
  have k676:c 54 ≠ 1 → c 54 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k100 a1 a0 hu)
   k655 p0
  have k677:c 58 ≠ 0 → c 58 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k108 a0 a1 hu)
   k566 p0
  have k678:c 6 ≠ 2 → c 14 ≠ 0 → c 25 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k407 a2 hu a1 a0)
   k619 p0
  have k679:c 0 = 1 → c 4 ≠ 0 → c 48 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k443 a0 a3 hu a1 a2)
   k655 p0
  have k680:c 0 = 0 → c 28 ≠ 0 → c 46 ≠ 2 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k478 a0 a2 a1 a3 hu)
   k655 p0
  have k681:c 4 ≠ 0 → c 48 ≠ 1 → c 38 ≠ 2 → c 48 ≠ 2 → c 25 ≠ 0 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k513 a3 a4 hu a5 a0 a1 a2)
   k619 p0
  have k682:c 0 ≠ 0 → c 28 = 0 → c 51 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k568 a1 a0 hu a2)
   k655 p0
  have k683:c 49 ≠ 0 → c 28 ≠ 1 → c 0 ≠ 0 → c 42 = 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k579 a3 a0 hu a2 a4 a1)
   k655 p0
  have k684:c 30 = 1 → c 28 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k56 hu a0
   let p1:=nn (fun hu=>k588 a0 a1 hu)
   k639 p0 p1
  have k685:c 54 = 1 → c 28 ≠ 0 → c 48 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k307 hu a0
   let p1:=nn (fun hu=>k50 a1 p0 hu)
   let p2:=fun hu=>k299 p1 hu
   let p3:=fun hu=>k379 hu a0
   let p4:=nn (fun hu=>k84 hu p3 a2)
   let p5:=fun hu=>k351 hu p4
   k674 p2 p5
  have k686:c 0 ≠ 0 → c 38 ≠ 0 → c 51 ≠ 1 → c 48 ≠ 2 → c 18 = 1 → c 42 = 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k682 a0 hu a2
   let p1:=fun hu=>k685 hu p0 a3
   let p2:=nn (fun hu=>k666 a3 p1 a2 a1 hu a4 a5 a6)
   let p3:=fun hu=>k321 p2 hu
   let p4:=fun hu=>k57 p2 hu
   let p5:=fun hu=>k657 hu a2 a0 p4
   k677 p3 p5
  have k687:c 51 ≠ 1 → c 48 ≠ 2 → c 25 ≠ 0 → c 18 = 1 → c 42 = 1 → c 44 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k671 hu a0 a1 a2 a3 a5
   let p1:=nn (fun hu=>k686 hu p0 a0 a1 a3 a4 a6)
   let p2:=fun hu=>k173 hu a3
   let p3:=nn (fun hu=>k672 p1 hu p0 a0 p2 a4)
   let p4:=fun hu=>k112 p1 hu
   let p5:=nn (fun hu=>k94 p4 a0 hu)
   k371 p3 p5
  have k688:c 4 ≠ 0 → c 21 ≠ 2 → c 54 ≠ 1 → c 48 ≠ 2 → c 42 = 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k676 a2 hu)
   let p1:=fun hu=>k291 hu p0
   let p2:=fun hu=>k449 hu a0 a3 a2
   let p3:=nn (fun hu=>k46 p1 hu p2)
   let p4:=fun hu=>k259 hu p3
   let p5:=nn (fun hu=>k35 hu p4 a1)
   let p6:=fun hu=>k261 p5 hu
   let p7:=fun hu=>k310 hu a4
   let p8:=fun hu=>k334 hu a4
   let p9:=nn (fun hu=>k448 p3 a5 a0 p8 hu)
   let p10:=fun hu=>k314 hu p9
   k53 p6 p7 p10
  have k689:c 48 ≠ 2 → c 25 ≠ 0 → c 18 = 1 → c 42 = 1 → c 44 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k217 hu a2
   let p1:=fun hu=>k246 a2 hu
   let p2:=fun hu=>k670 hu a3 a4 a5
   let p3:=nn (fun hu=>k65 hu p1 p2)
   let p4:=fun hu=>k342 p3 hu
   let p5:=nn (fun hu=>k687 hu a0 a1 a2 a3 a4 a5)
   let p6:=fun hu=>k370 hu p5
   let p7:=nn (fun hu=>k82 p4 p6 hu)
   let p8:=fun hu=>k224 hu p7
   let p9:=nn (fun hu=>k25 hu p0 p8)
   let p10:=fun hu=>k219 p9 hu
   let p11:=fun hu=>k319 hu p5
   let p12:=nn (fun hu=>k55 p10 p11 hu)
   let p13:=fun hu=>k317 p12 hu
   let p14:=nn (fun hu=>k79 hu a4 p13)
   let p15:=fun hu=>k345 hu p14
   let p16:=fun hu=>k357 a3 hu
   let p17:=fun hu=>k368 p7 hu
   let p18:=nn (fun hu=>k87 hu p16 p17)
   let p19:=fun hu=>k300 hu p18
   let p20:=fun hu=>k685 hu p19 a0
   let p21:=nn (fun hu=>k676 p20 hu)
   let p22:=fun hu=>k115 hu p21
   let p23:=fun hu=>k113 hu p5
   let p24:=nn (fun hu=>k2 p22 p23 hu)
   let p25:=fun hu=>k111 p24 hu
   let p26:=nn (fun hu=>k688 hu p25 p20 a0 a3 a5)
   let p27:=fun hu=>k136 p26 hu
   let p28:=fun hu=>k237 a2 hu
   let p29:=nn (fun hu=>k44 p27 p28 hu)
   let p30:=fun hu=>k290 p29 hu
   let p31:=fun hu=>k173 hu a2
   let p32:=nn (fun hu=>k660 hu p30 p15 a1 p31)
   let p33:=fun hu=>k281 p32 hu
   let p34:=nn (fun hu=>k68 p15 hu p33)
   let p35:=fun hu=>k349 p34 hu
   let p36:=nn (fun hu=>k677 hu p35)
   let p37:=fun hu=>k160 hu p36
   let p38:=fun hu=>k159 hu p32
   let p39:=nn (fun hu=>k10 p37 hu p38)
   let p40:=fun hu=>k155 p39 hu
   let p41:=nn (fun hu=>k35 hu p40 p25)
   let p42:=fun hu=>k310 hu a3
   let p43:=nn (fun hu=>k629 p32 p37 hu)
   let p44:=fun hu=>k209 p43 hu
   let p45:=nn (fun hu=>k53 hu p42 p44)
   k261 p41 p45
  have k690:c 0 ≠ 0 → c 48 = 2 → c 25 ≠ 0 → c 18 = 1 → c 46 ≠ 0 → c 29 ≠ 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k217 hu a3
   let p1:=nn (fun hu=>k669 a1 hu a2 a0 a3 a5 a6)
   let p2:=fun hu=>k370 hu p1
   let p3:=nn (fun hu=>k82 a4 p2 hu)
   let p4:=fun hu=>k224 hu p3
   let p5:=nn (fun hu=>k25 hu p0 p4)
   let p6:=fun hu=>k219 p5 hu
   let p7:=fun hu=>k319 hu p1
   let p8:=nn (fun hu=>k55 p6 p7 hu)
   let p9:=fun hu=>k317 p8 hu
   let p10:=nn (fun hu=>k79 hu a6 p9)
   let p11:=fun hu=>k345 hu p10
   let p12:=fun hu=>k377 a1 hu
   let p13:=fun hu=>k173 hu a3
   let p14:=nn (fun hu=>k660 hu p12 p11 a2 p13)
   let p15:=fun hu=>k281 p14 hu
   let p16:=nn (fun hu=>k68 p11 hu p15)
   let p17:=fun hu=>k349 p16 hu
   let p18:=nn (fun hu=>k677 hu p17)
   let p19:=fun hu=>k160 hu p18
   let p20:=fun hu=>k159 hu p14
   let p21:=nn (fun hu=>k10 p19 hu p20)
   let p22:=fun hu=>k155 p21 hu
   let p23:=fun hu=>k113 hu p1
   let p24:=nn (fun hu=>k2 a0 p23 hu)
   let p25:=fun hu=>k111 p24 hu
   let p26:=nn (fun hu=>k35 hu p22 p25)
   let p27:=nn (fun hu=>k629 p14 p19 hu)
   let p28:=fun hu=>k209 p27 hu
   let p29:=nn (fun hu=>k53 hu a5 p28)
   k261 p26 p29
  have k691:c 25 ≠ 0 → c 18 = 1 → c 42 = 1 → c 44 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k689 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k377 p0 hu
   let p2:=fun hu=>k217 hu a1
   let p3:=fun hu=>k246 a1 hu
   let p4:=fun hu=>k670 hu a2 a3 a4
   let p5:=nn (fun hu=>k65 hu p3 p4)
   let p6:=fun hu=>k342 p5 hu
   let p7:=fun hu=>k310 hu a2
   let p8:=nn (fun hu=>k690 hu p0 a0 a1 p6 p7 a3)
   let p9:=fun hu=>k353 hu p0
   let p10:=nn (fun hu=>k674 p9 hu)
   let p11:=fun hu=>k297 hu p10
   let p12:=fun hu=>k357 a2 hu
   let p13:=nn (fun hu=>k680 p8 p11 hu p12)
   let p14:=fun hu=>k224 hu p13
   let p15:=nn (fun hu=>k25 hu p2 p14)
   let p16:=fun hu=>k219 p15 hu
   let p17:=fun hu=>k118 p8 hu
   let p18:=nn (fun hu=>k677 p17 hu)
   let p19:=fun hu=>k322 hu p18
   let p20:=nn (fun hu=>k55 p16 p19 hu)
   let p21:=fun hu=>k317 p20 hu
   let p22:=nn (fun hu=>k79 hu a3 p21)
   let p23:=fun hu=>k345 hu p22
   let p24:=fun hu=>k173 hu a1
   let p25:=nn (fun hu=>k660 hu p1 p23 a0 p24)
   let p26:=fun hu=>k349 hu p18
   let p27:=nn (fun hu=>k68 p23 p26 hu)
   k281 p25 p27
  have k692:c 18 = 1 → c 42 = 1 → c 44 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=fun hu=>k670 hu a1 a2 a3
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k342 p2 hu
   let p4:=nn (fun hu=>k691 hu a0 a1 a2 a3)
   let p5:=fun hu=>k237 a0 hu
   let p6:=nn (fun hu=>k664 p4 hu p5 a1 a3)
   let p7:=fun hu=>k282 p4 hu
   let p8:=nn (fun hu=>k674 hu p7)
   let p9:=fun hu=>k353 p8 hu
   let p10:=nn (fun hu=>k685 p6 hu p9)
   let p11:=fun hu=>k300 p10 hu
   let p12:=fun hu=>k357 a1 hu
   let p13:=nn (fun hu=>k87 p11 p12 hu)
   let p14:=fun hu=>k368 hu p13
   let p15:=nn (fun hu=>k82 p3 hu p14)
   let p16:=fun hu=>k307 hu p6
   let p17:=nn (fun hu=>k683 p11 p16 hu a1 p1)
   let p18:=fun hu=>k279 p4 hu
   let p19:=fun hu=>k173 hu a0
   let p20:=nn (fun hu=>k672 p17 p14 p18 hu p19 a1)
   k370 p15 p20
  have k693:c 0 = 0 → c 38 ≠ 0 → c 30 ≠ 0 → c 56 ≠ 0 → c 32 ≠ 2 → c 26 ≠ 2 → c 46 ≠ 0 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=nn (fun hu=>k677 p0 hu)
   let p2:=fun hu=>k349 hu p1
   let p3:=nn (fun hu=>k68 a1 p2 hu)
   let p4:=fun hu=>k281 hu p3
   let p5:=fun hu=>k115 a0 hu
   let p6:=nn (fun hu=>k676 hu p5)
   let p7:=fun hu=>k3 a0 hu
   let p8:=nn (fun hu=>k631 p1 hu a2 p7)
   let p9:=fun hu=>k370 hu p8
   let p10:=nn (fun hu=>k82 a6 p9 hu)
   let p11:=fun hu=>k368 p10 hu
   let p12:=nn (fun hu=>k87 hu a7 p11)
   let p13:=fun hu=>k300 hu p12
   let p14:=nn (fun hu=>k685 p6 p13 hu)
   let p15:=fun hu=>k377 p14 hu
   let p16:=fun hu=>k307 hu p6
   let p17:=nn (fun hu=>k50 p13 p16 hu)
   let p18:=fun hu=>k299 p17 hu
   let p19:=nn (fun hu=>k674 p18 hu)
   let p20:=fun hu=>k282 hu p19
   let p21:=nn (fun hu=>k660 p4 p15 a1 p20 hu)
   let p22:=fun hu=>k179 p21 hu
   let p23:=nn (fun hu=>k90 hu p22 p15)
   let p24:=fun hu=>k288 hu p23
   let p25:=fun hu=>k379 hu p6
   let p26:=nn (fun hu=>k433 p24 p15 hu a5 p25)
   let p27:=fun hu=>k142 p26 hu
   let p28:=nn (fun hu=>k59 p27 hu a4)
   let p29:=fun hu=>k328 p28 hu
   let p30:=fun hu=>k139 p26 hu
   let p31:=fun hu=>k292 hu p6
   let p32:=nn (fun hu=>k46 p30 p31 hu)
   let p33:=fun hu=>k296 p32 hu
   k104 a3 p29 p33
  have k694:c 54 = 1 → c 28 ≠ 0 → c 50 ≠ 1 → c 56 ≠ 0 → c 32 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k685 a0 a1 hu)
   let p1:=fun hu=>k377 p0 hu
   let p2:=nn (fun hu=>k90 hu a2 p1)
   let p3:=fun hu=>k288 hu p2
   let p4:=fun hu=>k379 hu a0
   let p5:=nn (fun hu=>k433 p3 p1 hu a5 p4)
   let p6:=fun hu=>k142 p5 hu
   let p7:=nn (fun hu=>k59 p6 hu a4)
   let p8:=fun hu=>k328 p7 hu
   let p9:=fun hu=>k139 p5 hu
   let p10:=fun hu=>k292 hu a0
   let p11:=nn (fun hu=>k46 p9 p10 hu)
   let p12:=fun hu=>k296 p11 hu
   k104 a3 p8 p12
  have k695:c 56 = 2 → c 21 ≠ 2 → c 27 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k314 hu a0
   let p1:=nn (fun hu=>k53 hu a3 p0)
   let p2:=fun hu=>k261 hu p1
   let p3:=fun hu=>k296 hu a0
   let p4:=nn (fun hu=>k46 a2 hu p3)
   let p5:=fun hu=>k259 hu p4
   k35 p2 p5 a1
  have k696:c 56 = 1 → c 54 ≠ 1 → c 50 ≠ 1 → c 18 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k328 hu a0
   let p1:=fun hu=>k241 a3 hu
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k142 hu p2
   let p4:=fun hu=>k238 a3 hu
   let p5:=nn (fun hu=>k676 a1 hu)
   let p6:=fun hu=>k291 hu p5
   let p7:=fun hu=>k295 hu a0
   let p8:=nn (fun hu=>k46 p6 p7 hu)
   let p9:=nn (fun hu=>k449 p8 p3 hu a1)
   let p10:=fun hu=>k86 hu p9
   let p11:=fun hu=>k572 hu p3 p4 p10
   let p12:=fun hu=>k377 p9 hu
   k90 p11 a2 p12
  have k697:c 21 = 2 → c 6 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k156 hu a0
   let p1:=nn (fun hu=>k10 hu a1 p0)
   let p2:=fun hu=>k160 p1 hu
   let p3:=fun hu=>k111 hu a0
   let p4:=nn (fun hu=>k2 a2 hu p3)
   let p5:=fun hu=>k119 p4 hu
   k677 p2 p5
  have k698:c 54 = 1 → c 50 ≠ 1 → c 0 ≠ 0 → c 56 ≠ 0 → c 32 ≠ 2 → c 26 ≠ 2 → c 37 ≠ 2 → c 42 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k694 a0 hu a1 a3 a4 a5)
   let p1:=fun hu=>k307 hu a0
   let p2:=nn (fun hu=>k683 hu p1 a2 a7 a6)
   k300 p0 p2
  have k699:c 9 = 1 → c 25 ≠ 0 → c 0 ≠ 0 → c 38 ≠ 0 → c 18 = 2 → c 37 ≠ 2 → c 42 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k334 hu a6
   let p1:=fun hu=>k244 a4 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k336 p2 hu
   let p4:=fun hu=>k179 a0 hu
   let p5:=fun hu=>k241 a4 hu
   let p6:=fun hu=>k238 a4 hu
   let p7:=fun hu=>k698 hu p4 a2 p3 p5 p6 a5 a6
   let p8:=fun hu=>k696 hu p7 p4 a4
   let p9:=nn (fun hu=>k104 p3 p8 hu)
   let p10:=fun hu=>k176 a0 hu
   let p11:=nn (fun hu=>k68 a3 p10 hu)
   let p12:=fun hu=>k281 hu p11
   let p13:=nn (fun hu=>k42 a1 hu p12)
   let p14:=fun hu=>k158 hu p13
   let p15:=fun hu=>k697 hu p14 a2
   let p16:=nn (fun hu=>k676 p7 hu)
   let p17:=fun hu=>k291 hu p16
   let p18:=fun hu=>k310 hu a6
   k695 p9 p15 p17 p18
  have k700:c 50 ≠ 1 → c 54 ≠ 1 → c 25 ≠ 0 → c 0 ≠ 0 → c 56 ≠ 0 → c 18 = 2 → c 29 ≠ 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k696 hu a1 a0 a5
   let p1:=nn (fun hu=>k104 a4 p0 hu)
   let p2:=nn (fun hu=>k676 a1 hu)
   let p3:=fun hu=>k291 hu p2
   let p4:=nn (fun hu=>k695 p1 hu p3 a6)
   let p5:=nn (fun hu=>k697 p4 hu a3)
   let p6:=nn (fun hu=>k414 a5 a0 a7 a2 hu)
   let p7:=fun hu=>k281 hu p6
   let p8:=nn (fun hu=>k42 a2 hu p7)
   k158 p5 p8
  have k701:c 54 ≠ 1 → c 9 ≠ 1 → c 25 ≠ 0 → c 0 ≠ 0 → c 56 ≠ 0 → c 18 = 2 → c 29 ≠ 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k700 hu a0 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k91 hu p0
   let p2:=fun hu=>k174 hu a5
   let p3:=fun hu=>k286 hu p0
   let p4:=fun hu=>k578 hu p1 p2 p3
   let p5:=fun hu=>k93 p0 hu
   let p6:=nn (fun hu=>k16 hu a1 p2)
   let p7:=fun hu=>k175 p6 hu
   let p8:=nn (fun hu=>k660 hu p5 p7 a2 a1)
   let p9:=fun hu=>k159 hu p8
   let p10:=nn (fun hu=>k10 p4 hu p9)
   let p11:=fun hu=>k155 p10 hu
   let p12:=nn (fun hu=>k676 a0 hu)
   let p13:=fun hu=>k238 a5 hu
   let p14:=fun hu=>k376 hu p0
   let p15:=fun hu=>k567 hu p1 p13 p14
   let p16:=nn (fun hu=>k425 p12 p15 p14 hu)
   let p17:=fun hu=>k260 hu p16
   let p18:=nn (fun hu=>k35 hu p11 p17)
   let p19:=nn (fun hu=>k629 p8 p4 hu)
   let p20:=fun hu=>k209 p19 hu
   let p21:=nn (fun hu=>k53 hu a6 p20)
   k261 p18 p21
  have k702:c 25 ≠ 0 → c 18 = 2 → c 37 ≠ 2 → c 42 = 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k250 a1 hu
   let p1:=nn (fun hu=>k79 hu a4 p0)
   let p2:=fun hu=>k345 hu p1
   let p3:=fun hu=>k315 hu p1
   let p4:=fun hu=>k334 hu a3
   let p5:=fun hu=>k244 a1 hu
   let p6:=nn (fun hu=>k63 hu p4 p5)
   let p7:=fun hu=>k336 p6 hu
   let p8:=fun hu=>k241 a1 hu
   let p9:=fun hu=>k238 a1 hu
   let p10:=fun hu=>k277 hu a3
   let p11:=fun hu=>k576 hu p10
   let p12:=nn (fun hu=>k673 hu p11)
   let p13:=fun hu=>k165 p12 hu
   let p14:=nn (fun hu=>k65 hu p13 a2)
   let p15:=fun hu=>k342 p14 hu
   let p16:=fun hu=>k357 a3 hu
   let p17:=fun hu=>k693 hu p2 p3 p7 p8 p9 p15 p16
   let p18:=fun hu=>k699 hu a0 p17 p2 a1 a2 a3
   let p19:=fun hu=>k174 hu a1
   let p20:=nn (fun hu=>k16 hu p18 p19)
   let p21:=fun hu=>k178 p20 hu
   let p22:=fun hu=>k310 hu a3
   let p23:=nn (fun hu=>k701 hu p18 a0 p17 p7 a1 p22 a4)
   let p24:=nn (fun hu=>k698 p23 hu p17 p7 p8 p9 a2 a3)
   let p25:=fun hu=>k286 hu p24
   let p26:=fun hu=>k578 hu p21 p19 p25
   let p27:=fun hu=>k93 p24 hu
   let p28:=nn (fun hu=>k660 hu p27 p2 a0 p18)
   let p29:=fun hu=>k159 hu p28
   let p30:=nn (fun hu=>k10 p26 hu p29)
   let p31:=fun hu=>k155 p30 hu
   let p32:=fun hu=>k116 hu p23
   let p33:=nn (fun hu=>k2 p17 p32 hu)
   let p34:=fun hu=>k111 p33 hu
   let p35:=nn (fun hu=>k35 hu p31 p34)
   let p36:=nn (fun hu=>k629 p28 p26 hu)
   let p37:=fun hu=>k209 p36 hu
   let p38:=nn (fun hu=>k53 hu p22 p37)
   k261 p35 p38
  have k703:c 54 = 1 → c 48 ≠ 2 → c 0 ≠ 0 → c 37 ≠ 2 → c 42 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k685 a0 hu a1)
   let p1:=fun hu=>k307 hu a0
   let p2:=nn (fun hu=>k683 hu p1 a2 a4 a3)
   k300 p0 p2
  have k704:c 42 = 1 → c 44 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k334 hu a0
   let p1:=fun hu=>k692 hu a0 a1 a2
   let p2:=nn (fun hu=>k30 a2 p1 hu)
   let p3:=fun hu=>k244 p2 hu
   let p4:=nn (fun hu=>k63 hu p0 p3)
   let p5:=fun hu=>k336 p4 hu
   let p6:=fun hu=>k670 hu a0 a1 a2
   let p7:=nn (fun hu=>k702 hu p2 p6 a0 a1)
   let p8:=fun hu=>k282 p7 hu
   let p9:=nn (fun hu=>k674 hu p8)
   let p10:=fun hu=>k353 p9 hu
   let p11:=fun hu=>k279 p7 hu
   let p12:=fun hu=>k250 p2 hu
   let p13:=nn (fun hu=>k79 hu a1 p12)
   let p14:=fun hu=>k315 hu p13
   let p15:=fun hu=>k241 p2 hu
   let p16:=fun hu=>k238 p2 hu
   let p17:=fun hu=>k277 hu a0
   let p18:=fun hu=>k576 hu p17
   let p19:=nn (fun hu=>k673 hu p18)
   let p20:=fun hu=>k165 p19 hu
   let p21:=nn (fun hu=>k65 hu p20 p6)
   let p22:=fun hu=>k342 p21 hu
   let p23:=fun hu=>k357 a0 hu
   let p24:=fun hu=>k693 hu p11 p14 p5 p15 p16 p22 p23
   let p25:=fun hu=>k703 hu p10 p24 p6 a0
   let p26:=nn (fun hu=>k664 p7 p25 hu a0 a2)
   let p27:=fun hu=>k289 p26 hu
   let p28:=fun hu=>k696 hu p25 p27 p2
   let p29:=nn (fun hu=>k104 p5 p28 hu)
   let p30:=nn (fun hu=>k676 p25 hu)
   let p31:=fun hu=>k291 hu p30
   let p32:=fun hu=>k310 hu a0
   let p33:=nn (fun hu=>k695 p29 hu p31 p32)
   let p34:=nn (fun hu=>k697 p33 hu p24)
   let p35:=fun hu=>k13 p34 hu
   let p36:=fun hu=>k314 hu p29
   let p37:=nn (fun hu=>k53 hu p32 p36)
   let p38:=fun hu=>k207 hu p37
   k678 p35 p38 p7
  have k705:c 56 = 1 → c 48 ≠ 2 → c 54 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k676 a2 hu)
   let p1:=fun hu=>k291 hu p0
   let p2:=fun hu=>k295 hu a0
   let p3:=fun hu=>k328 hu a0
   let p4:=nn (fun hu=>k59 hu p3 a3)
   let p5:=fun hu=>k142 hu p4
   let p6:=fun hu=>k449 hu p5 a1 a2
   k46 p1 p2 p6
  have k706:c 14 = 1 → c 56 = 2 → c 27 ≠ 0 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=nn (fun hu=>k695 a1 hu a2 p0)
   let p2:=fun hu=>k152 hu a0
   k697 p1 p2 a3
  have k707:c 48 ≠ 2 → c 14 ≠ 0 → c 54 ≠ 1 → c 0 ≠ 0 → c 32 ≠ 2 → c 56 ≠ 0 → c 44 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k705 hu a0 a2 a4
   let p1:=nn (fun hu=>k104 a5 p0 hu)
   let p2:=nn (fun hu=>k676 a2 hu)
   let p3:=fun hu=>k291 hu p2
   let p4:=fun hu=>k706 hu p1 p3 a3
   let p5:=nn (fun hu=>k22 a1 p4 hu)
   let p6:=fun hu=>k153 hu p5
   let p7:=fun hu=>k678 p6 a1 hu
   let p8:=fun hu=>k378 hu p2
   let p9:=nn (fun hu=>k84 p8 hu a0)
   let p10:=nn (fun hu=>k415 p9 a6 p7 a7 a4 hu)
   let p11:=fun hu=>k281 hu p10
   let p12:=nn (fun hu=>k42 p7 hu p11)
   let p13:=fun hu=>k158 hu p12
   let p14:=nn (fun hu=>k10 hu p13 p6)
   let p15:=fun hu=>k296 hu p1
   let p16:=nn (fun hu=>k46 p3 hu p15)
   let p17:=fun hu=>k259 hu p16
   let p18:=fun hu=>k697 hu p13 a3
   let p19:=nn (fun hu=>k35 hu p17 p18)
   k154 p14 p19
  have k708:c 56 = 2 → c 25 ≠ 0 → c 48 ≠ 1 → c 14 ≠ 0 → c 54 = 0 → c 0 ≠ 0 → c 32 ≠ 2 → c 26 ≠ 2 → c 44 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k296 hu a0
   let p1:=nn (fun hu=>k425 a4 hu a2 p0)
   let p2:=fun hu=>k7 p1 hu
   let p3:=fun hu=>k136 p1 hu
   let p4:=fun hu=>k410 hu p2 p3 a6
   let p5:=nn (fun hu=>k30 a9 p4 hu)
   let p6:=nn (fun hu=>k567 p1 hu a7 a2)
   let p7:=fun hu=>k91 p6 hu
   let p8:=nn (fun hu=>k414 p5 p7 a8 a1 hu)
   let p9:=fun hu=>k281 hu p8
   let p10:=nn (fun hu=>k42 a1 hu p9)
   let p11:=fun hu=>k158 hu p10
   let p12:=fun hu=>k291 hu a4
   let p13:=fun hu=>k706 hu a0 p12 a5
   let p14:=nn (fun hu=>k22 a3 p13 hu)
   let p15:=fun hu=>k153 hu p14
   let p16:=nn (fun hu=>k10 hu p11 p15)
   let p17:=nn (fun hu=>k46 p12 hu p0)
   let p18:=fun hu=>k259 hu p17
   let p19:=fun hu=>k697 hu p11 a5
   let p20:=nn (fun hu=>k35 hu p18 p19)
   k154 p16 p20
  have k709:c 14 ≠ 0 → c 46 ≠ 0 → c 54 ≠ 1 → c 0 ≠ 0 → c 32 ≠ 2 → c 26 ≠ 2 → c 56 ≠ 0 → c 44 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k707 hu a0 a2 a3 a4 a6 a7 a8)
   let p1:=fun hu=>k353 hu p0
   let p2:=nn (fun hu=>k674 p1 hu)
   let p3:=fun hu=>k282 hu p2
   let p4:=fun hu=>k86 hu p0
   let p5:=nn (fun hu=>k676 a2 hu)
   let p6:=fun hu=>k708 hu p3 p4 a0 p5 a3 a4 a5 a7 a8
   let p7:=nn (fun hu=>k104 a6 hu p6)
   let p8:=fun hu=>k313 hu p7
   let p9:=fun hu=>k690 a3 p0 p3 hu a1 p8 a7
   let p10:=nn (fun hu=>k30 a8 p9 hu)
   let p11:=nn (fun hu=>k701 a2 hu p3 a3 a6 p10 p8 a7)
   let p12:=nn (fun hu=>k696 p7 a2 hu p10)
   k179 p11 p12
  have k710:c 14 = 0 → c 28 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k213 a0 hu
   let p1:=nn (fun hu=>k87 p0 hu a2)
   let p2:=fun hu=>k301 hu p1
   let p3:=fun hu=>k210 a0 hu
   let p4:=nn (fun hu=>k674 hu p3)
   let p5:=fun hu=>k299 hu p4
   k50 a1 p2 p5
  have k711:c 54 ≠ 1 → c 0 ≠ 0 → c 32 ≠ 2 → c 26 ≠ 2 → c 56 ≠ 0 → c 44 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k676 a0 hu)
   let p1:=fun hu=>k306 hu p0
   let p2:=fun hu=>k704 hu a5 a6
   let p3:=nn (fun hu=>k675 hu p2)
   let p4:=fun hu=>k358 p3 hu
   let p5:=fun hu=>k710 hu p1 p4
   let p6:=nn (fun hu=>k707 hu p5 a0 a1 a2 a4 a5 a6)
   let p7:=fun hu=>k353 hu p6
   let p8:=nn (fun hu=>k674 p7 hu)
   let p9:=fun hu=>k282 hu p8
   let p10:=nn (fun hu=>k709 p5 hu a0 a1 a2 a3 a4 a5 a6)
   let p11:=fun hu=>k83 p10 hu
   let p12:=fun hu=>k366 p10 hu
   let p13:=nn (fun hu=>k627 p3 hu p11 p12)
   let p14:=fun hu=>k246 hu p13
   let p15:=nn (fun hu=>k30 a6 p14 hu)
   let p16:=fun hu=>k86 hu p6
   let p17:=fun hu=>k708 hu p9 p16 p5 p0 a1 a2 a3 a5 a6
   let p18:=nn (fun hu=>k104 a4 hu p17)
   let p19:=fun hu=>k313 hu p18
   let p20:=nn (fun hu=>k701 a0 hu p9 a1 a4 p15 p19 a5)
   let p21:=nn (fun hu=>k696 p18 a0 hu p15)
   k179 p20 p21
  have k712:c 18 = 2 → c 4 ≠ 0 → c 25 ≠ 1 → c 50 ≠ 0 → c 56 ≠ 0 → c 6 ≠ 2 → c 29 ≠ 2 → c 21 ≠ 2 → c 28 ≠ 1 → c 54 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k174 hu a0
   let p1:=fun hu=>k578 hu a3 p0 a2
   let p2:=nn (fun hu=>k10 p1 hu a5)
   let p3:=fun hu=>k155 p2 hu
   let p4:=nn (fun hu=>k35 hu p3 a7)
   let p5:=fun hu=>k261 p4 hu
   let p6:=nn (fun hu=>k53 p5 hu a6)
   let p7:=fun hu=>k313 p6 hu
   let p8:=nn (fun hu=>k575 p4 a9 hu a1 a0 a8)
   let p9:=fun hu=>k296 p8 hu
   k104 a4 p7 p9
  have k713:c 29 = 1 → c 46 ≠ 0 → c 56 ≠ 0 → c 42 = 2 → c 44 ≠ 1 → c 15 ≠ 1 → c 9 ≠ 1 → c 50 ≠ 2 → c 54 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k116 hu a8
   let p1:=fun hu=>k292 hu a8
   let p2:=fun hu=>k313 a0 hu
   let p3:=nn (fun hu=>k104 a2 p2 hu)
   let p4:=fun hu=>k296 hu p3
   let p5:=nn (fun hu=>k46 hu p1 p4)
   let p6:=fun hu=>k258 hu p5
   let p7:=fun hu=>k262 hu a0
   let p8:=nn (fun hu=>k35 p6 p7 hu)
   let p9:=fun hu=>k111 hu p8
   let p10:=nn (fun hu=>k2 hu p0 p9)
   let p11:=fun hu=>k112 p10 hu
   let p12:=fun hu=>k620 a3 p10 hu
   let p13:=fun hu=>k307 hu a8
   let p14:=nn (fun hu=>k50 p12 p13 hu)
   let p15:=fun hu=>k305 p14 hu
   let p16:=nn (fun hu=>k94 p11 hu p15)
   let p17:=fun hu=>k370 hu p16
   let p18:=nn (fun hu=>k82 a1 p17 hu)
   let p19:=fun hu=>k224 hu p18
   let p20:=nn (fun hu=>k25 hu a5 p19)
   let p21:=fun hu=>k219 p20 hu
   let p22:=fun hu=>k118 p10 hu
   let p23:=nn (fun hu=>k677 p22 hu)
   let p24:=fun hu=>k322 hu p23
   let p25:=nn (fun hu=>k55 p21 p24 hu)
   let p26:=fun hu=>k317 p25 hu
   let p27:=nn (fun hu=>k79 hu a4 p26)
   let p28:=fun hu=>k345 hu p27
   let p29:=fun hu=>k54 a0 hu
   let p30:=fun hu=>k208 hu a0
   let p31:=fun hu=>k607 hu p29 p6 p30
   let p32:=fun hu=>k358 a3 hu
   let p33:=fun hu=>k710 hu p12 p32
   let p34:=fun hu=>k678 p31 p33 hu
   let p35:=nn (fun hu=>k660 hu a7 p28 p34 a6)
   let p36:=fun hu=>k349 hu p23
   let p37:=nn (fun hu=>k68 p28 p36 hu)
   k281 p35 p37
  have k714:c 0 = 0 → c 25 ≠ 0 → c 46 ≠ 0 → c 42 = 2 → c 44 ≠ 1 → c 15 ≠ 1 → c 9 ≠ 1 → c 50 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k112 a0 hu
   let p1:=fun hu=>k620 a3 a0 hu
   let p2:=nn (fun hu=>k50 p1 a8 hu)
   let p3:=fun hu=>k305 p2 hu
   let p4:=nn (fun hu=>k94 p0 hu p3)
   let p5:=fun hu=>k370 hu p4
   let p6:=nn (fun hu=>k82 a2 p5 hu)
   let p7:=fun hu=>k224 hu p6
   let p8:=nn (fun hu=>k25 hu a5 p7)
   let p9:=fun hu=>k219 p8 hu
   let p10:=fun hu=>k118 a0 hu
   let p11:=nn (fun hu=>k677 p10 hu)
   let p12:=fun hu=>k322 hu p11
   let p13:=nn (fun hu=>k55 p9 p12 hu)
   let p14:=fun hu=>k317 p13 hu
   let p15:=nn (fun hu=>k79 hu a4 p14)
   let p16:=fun hu=>k345 hu p15
   let p17:=nn (fun hu=>k660 hu a7 p16 a1 a6)
   let p18:=fun hu=>k349 hu p11
   let p19:=nn (fun hu=>k68 p16 p18 hu)
   k281 p17 p19
  have k715:c 6 ≠ 2 → c 42 = 2 → c 18 = 1 → c 50 ≠ 2 → c 54 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k246 a2 hu
   let p1:=nn (fun hu=>k593 a1 hu)
   let p2:=fun hu=>k163 hu p1
   let p3:=nn (fun hu=>k673 p2 hu)
   let p4:=fun hu=>k166 p3 hu
   let p5:=nn (fun hu=>k65 hu p0 p4)
   let p6:=fun hu=>k342 p5 hu
   let p7:=fun hu=>k243 a2 hu
   let p8:=fun hu=>k335 hu a1
   let p9:=nn (fun hu=>k63 hu p7 p8)
   let p10:=fun hu=>k336 p9 hu
   let p11:=fun hu=>k249 a2 hu
   let p12:=fun hu=>k217 hu a2
   let p13:=fun hu=>k173 hu a2
   let p14:=fun hu=>k713 hu p6 p10 a1 p11 p12 p13 a3 a4
   let p15:=fun hu=>k311 hu a1
   let p16:=nn (fun hu=>k53 hu p14 p15)
   let p17:=fun hu=>k261 hu p16
   let p18:=fun hu=>k207 hu p16
   let p19:=fun hu=>k678 a0 p18 hu
   let p20:=fun hu=>k307 hu a4
   let p21:=fun hu=>k714 hu p19 p6 a1 p11 p12 p13 a3 p20
   let p22:=fun hu=>k116 hu a4
   let p23:=nn (fun hu=>k2 p21 p22 hu)
   let p24:=fun hu=>k111 p23 hu
   let p25:=nn (fun hu=>k35 p17 hu p24)
   let p26:=fun hu=>k155 hu p25
   let p27:=nn (fun hu=>k10 hu p26 a0)
   let p28:=fun hu=>k379 hu a4
   let p29:=fun hu=>k690 p21 hu p19 a2 p6 p14 p11
   let p30:=nn (fun hu=>k84 hu p28 p29)
   let p31:=fun hu=>k375 p30 hu
   let p32:=fun hu=>k145 hu p30
   let p33:=nn (fun hu=>k681 p32 p28 hu p29 p19 a2)
   let p34:=fun hu=>k177 hu p33
   let p35:=nn (fun hu=>k90 p31 hu a3)
   let p36:=fun hu=>k286 hu p35
   k578 p27 p31 p34 p36
  have k716:c 26 = 2 → c 18 ≠ 0 → c 54 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k238 hu a0
   let p1:=nn (fun hu=>k30 a1 hu p0)
   let p2:=fun hu=>k249 p1 hu
   let p3:=fun hu=>k704 hu p2 a1
   let p4:=nn (fun hu=>k675 hu p3)
   let p5:=fun hu=>k290 a0 hu
   let p6:=nn (fun hu=>k715 hu p4 p1 p5 a2)
   let p7:=fun hu=>k311 hu p4
   let p8:=fun hu=>k246 p1 hu
   let p9:=nn (fun hu=>k593 p4 hu)
   let p10:=fun hu=>k163 hu p9
   let p11:=nn (fun hu=>k673 p10 hu)
   let p12:=fun hu=>k166 p11 hu
   let p13:=nn (fun hu=>k65 hu p8 p12)
   let p14:=fun hu=>k342 p13 hu
   let p15:=fun hu=>k243 p1 hu
   let p16:=fun hu=>k335 hu p4
   let p17:=nn (fun hu=>k63 hu p15 p16)
   let p18:=fun hu=>k336 p17 hu
   let p19:=fun hu=>k217 hu p1
   let p20:=fun hu=>k173 hu p1
   let p21:=fun hu=>k713 hu p14 p18 p4 p2 p19 p20 p5 a2
   let p22:=nn (fun hu=>k53 hu p21 p7)
   let p23:=fun hu=>k261 hu p22
   let p24:=nn (fun hu=>k607 p6 p7 p23 hu)
   let p25:=fun hu=>k214 p24 hu
   let p26:=fun hu=>k358 p4 hu
   let p27:=nn (fun hu=>k87 hu p25 p26)
   let p28:=fun hu=>k300 hu p27
   let p29:=nn (fun hu=>k685 a2 p28 hu)
   let p30:=fun hu=>k307 hu a2
   let p31:=nn (fun hu=>k50 p28 p30 hu)
   let p32:=fun hu=>k299 p31 hu
   let p33:=nn (fun hu=>k674 p32 hu)
   let p34:=fun hu=>k282 hu p33
   let p35:=nn (fun hu=>k690 hu p29 p34 p1 p14 p21 p2)
   k714 p35 p34 p14 p4 p2 p19 p20 p5 p30
  have k717:c 48 = 2 → c 0 ≠ 0 → c 18 = 1 → c 54 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k249 a2 hu
   let p1:=fun hu=>k31 hu a2
   let p2:=fun hu=>k704 hu p0 p1
   let p3:=nn (fun hu=>k675 hu p2)
   let p4:=fun hu=>k377 a0 hu
   let p5:=nn (fun hu=>k715 hu p3 a2 p4 a3)
   let p6:=fun hu=>k159 p5 hu
   let p7:=fun hu=>k12 hu p5
   let p8:=fun hu=>k237 a2 hu
   let p9:=fun hu=>k716 hu p1 a3
   let p10:=nn (fun hu=>k44 hu p8 p9)
   let p11:=fun hu=>k288 p10 hu
   let p12:=nn (fun hu=>k90 p11 hu p4)
   let p13:=fun hu=>k286 hu p12
   let p14:=fun hu=>k598 hu p7 p13
   let p15:=fun hu=>k353 hu a0
   let p16:=nn (fun hu=>k674 p15 hu)
   let p17:=fun hu=>k282 hu p16
   let p18:=fun hu=>k173 hu a2
   k660 p6 p4 p14 p17 p18
  have k718:c 14 ≠ 1 → c 6 = 2 → c 18 = 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k249 a2 hu
   let p1:=fun hu=>k31 hu a2
   let p2:=fun hu=>k704 hu p0 p1
   let p3:=nn (fun hu=>k675 hu p2)
   let p4:=fun hu=>k311 hu p3
   let p5:=nn (fun hu=>k607 a1 p4 hu a0)
   let p6:=fun hu=>k258 p5 hu
   let p7:=nn (fun hu=>k46 p6 a3 hu)
   let p8:=fun hu=>k243 a2 hu
   let p9:=fun hu=>k335 hu p3
   let p10:=nn (fun hu=>k63 hu p8 p9)
   let p11:=fun hu=>k336 p10 hu
   let p12:=fun hu=>k153 a1 hu
   let p13:=nn (fun hu=>k22 hu a0 p12)
   let p14:=fun hu=>k207 p13 hu
   let p15:=nn (fun hu=>k53 p14 hu p4)
   let p16:=fun hu=>k313 p15 hu
   let p17:=nn (fun hu=>k104 p11 p16 hu)
   k296 p7 p17
  have k719:c 48 = 2 → c 18 = 1 → c 54 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k249 a1 hu
   let p1:=fun hu=>k31 hu a1
   let p2:=fun hu=>k704 hu p0 p1
   let p3:=nn (fun hu=>k675 hu p2)
   let p4:=fun hu=>k246 a1 hu
   let p5:=nn (fun hu=>k717 a0 hu a1 a2)
   let p6:=fun hu=>k353 hu a0
   let p7:=nn (fun hu=>k674 p6 hu)
   let p8:=fun hu=>k282 hu p7
   let p9:=fun hu=>k217 hu a1
   let p10:=fun hu=>k173 hu a1
   let p11:=fun hu=>k377 a0 hu
   let p12:=fun hu=>k307 hu a2
   let p13:=nn (fun hu=>k714 p5 p8 hu p3 p0 p9 p10 p11 p12)
   let p14:=fun hu=>k83 p13 hu
   let p15:=fun hu=>k366 p13 hu
   k627 p3 p4 p14 p15
  have k720:c 18 = 1 → c 54 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k719 hu a0 a1
   let p1:=nn (fun hu=>k685 a1 hu p0)
   let p2:=fun hu=>k300 p1 hu
   let p3:=fun hu=>k249 a0 hu
   let p4:=fun hu=>k31 hu a0
   let p5:=fun hu=>k704 hu p3 p4
   let p6:=nn (fun hu=>k675 hu p5)
   let p7:=fun hu=>k358 p6 hu
   let p8:=nn (fun hu=>k87 p2 hu p7)
   let p9:=fun hu=>k214 hu p8
   let p10:=fun hu=>k379 hu a1
   let p11:=nn (fun hu=>k84 hu p10 p0)
   let p12:=fun hu=>k351 hu p11
   let p13:=nn (fun hu=>k674 hu p12)
   let p14:=fun hu=>k212 hu p13
   let p15:=nn (fun hu=>k22 hu p9 p14)
   let p16:=fun hu=>k151 hu p15
   let p17:=fun hu=>k292 hu a1
   let p18:=fun hu=>k718 p9 hu a0 p17
   let p19:=nn (fun hu=>k10 p16 hu p18)
   let p20:=fun hu=>k155 p19 hu
   let p21:=fun hu=>k620 p6 hu p1
   let p22:=fun hu=>k116 hu a1
   let p23:=nn (fun hu=>k2 p21 p22 hu)
   let p24:=fun hu=>k111 p23 hu
   let p25:=nn (fun hu=>k35 hu p20 p24)
   let p26:=fun hu=>k258 p25 hu
   let p27:=fun hu=>k243 a0 hu
   let p28:=fun hu=>k335 hu p6
   let p29:=nn (fun hu=>k63 hu p27 p28)
   let p30:=fun hu=>k336 p29 hu
   let p31:=fun hu=>k207 p15 hu
   let p32:=fun hu=>k311 hu p6
   let p33:=nn (fun hu=>k53 p31 hu p32)
   let p34:=fun hu=>k313 p33 hu
   let p35:=nn (fun hu=>k104 p30 p34 hu)
   let p36:=fun hu=>k296 hu p35
   k46 p26 p17 p36
  have k721:c 42 = 2 → c 28 = 0 → c 44 ≠ 1 → c 21 ≠ 2 → c 54 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k300 a1 hu
   let p1:=fun hu=>k358 a0 hu
   let p2:=nn (fun hu=>k87 p0 hu p1)
   let p3:=fun hu=>k214 hu p2
   let p4:=fun hu=>k297 a1 hu
   let p5:=nn (fun hu=>k674 hu p4)
   let p6:=fun hu=>k212 hu p5
   let p7:=nn (fun hu=>k22 hu p3 p6)
   let p8:=fun hu=>k151 hu p7
   let p9:=fun hu=>k379 hu a4
   let p10:=fun hu=>k353 p5 hu
   let p11:=nn (fun hu=>k84 hu p9 p10)
   let p12:=fun hu=>k375 p11 hu
   let p13:=fun hu=>k720 hu a4
   let p14:=fun hu=>k207 p7 hu
   let p15:=fun hu=>k311 hu a0
   let p16:=nn (fun hu=>k53 p14 hu p15)
   let p17:=fun hu=>k313 p16 hu
   let p18:=fun hu=>k262 hu p16
   let p19:=nn (fun hu=>k35 hu p18 a3)
   let p20:=fun hu=>k258 p19 hu
   let p21:=fun hu=>k292 hu a4
   let p22:=nn (fun hu=>k46 p20 p21 hu)
   let p23:=fun hu=>k296 p22 hu
   let p24:=nn (fun hu=>k104 hu p17 p23)
   let p25:=fun hu=>k327 hu p24
   let p26:=fun hu=>k145 hu p11
   let p27:=fun hu=>k141 hu p22
   let p28:=nn (fun hu=>k6 p26 hu p27)
   let p29:=fun hu=>k143 p28 hu
   let p30:=nn (fun hu=>k59 p25 p29 hu)
   let p31:=fun hu=>k241 hu p30
   let p32:=nn (fun hu=>k30 hu p13 p31)
   let p33:=fun hu=>k236 p32 hu
   let p34:=fun hu=>k137 p28 hu
   let p35:=nn (fun hu=>k44 p33 p34 hu)
   let p36:=fun hu=>k290 p35 hu
   let p37:=nn (fun hu=>k90 p12 hu p36)
   let p38:=fun hu=>k286 hu p37
   let p39:=fun hu=>k598 hu p8 p38
   let p40:=fun hu=>k248 p32 hu
   let p41:=nn (fun hu=>k79 p40 a2 hu)
   let p42:=fun hu=>k347 hu p41
   let p43:=nn (fun hu=>k68 p39 hu p42)
   let p44:=fun hu=>k684 hu a1
   let p45:=fun hu=>k317 hu p41
   let p46:=nn (fun hu=>k55 hu p44 p45)
   let p47:=fun hu=>k321 p46 hu
   let p48:=nn (fun hu=>k677 p47 hu)
   k349 p43 p48
  have k722:c 28 = 0 → c 44 ≠ 1 → c 21 ≠ 2 → c 54 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k379 hu a3
   let p1:=fun hu=>k297 a0 hu
   let p2:=nn (fun hu=>k674 hu p1)
   let p3:=fun hu=>k353 p2 hu
   let p4:=nn (fun hu=>k84 hu p0 p3)
   let p5:=fun hu=>k145 hu p4
   let p6:=fun hu=>k721 hu a0 a1 a2 a3
   let p7:=nn (fun hu=>k675 p6 hu)
   let p8:=nn (fun hu=>k704 p7 a1 hu)
   let p9:=fun hu=>k236 p8 hu
   let p10:=fun hu=>k375 p4 hu
   let p11:=fun hu=>k684 hu a0
   let p12:=fun hu=>k248 p8 hu
   let p13:=nn (fun hu=>k79 p12 a1 hu)
   let p14:=fun hu=>k317 hu p13
   let p15:=nn (fun hu=>k55 hu p11 p14)
   let p16:=fun hu=>k321 p15 hu
   let p17:=nn (fun hu=>k677 p16 hu)
   let p18:=fun hu=>k349 hu p17
   let p19:=fun hu=>k347 hu p13
   let p20:=nn (fun hu=>k68 hu p18 p19)
   let p21:=fun hu=>k279 hu p20
   let p22:=fun hu=>k284 hu p2
   let p23:=nn (fun hu=>k42 p21 hu p22)
   let p24:=fun hu=>k286 p23 hu
   let p25:=nn (fun hu=>k90 p10 p24 hu)
   let p26:=fun hu=>k290 hu p25
   let p27:=nn (fun hu=>k44 p9 hu p26)
   let p28:=fun hu=>k137 hu p27
   let p29:=nn (fun hu=>k6 p5 p28 hu)
   let p30:=fun hu=>k242 p8 hu
   let p31:=fun hu=>k334 hu p7
   let p32:=nn (fun hu=>k63 p30 p31 hu)
   let p33:=fun hu=>k338 p32 hu
   let p34:=fun hu=>k239 p8 hu
   let p35:=fun hu=>k310 hu p7
   let p36:=nn (fun hu=>k597 p29 p33 p34 p35 hu)
   let p37:=fun hu=>k292 hu a3
   let p38:=fun hu=>k141 p29 hu
   let p39:=nn (fun hu=>k46 hu p37 p38)
   k258 p36 p39
  have k723:c 42 = 1 → c 25 ≠ 0 → c 49 ≠ 2 → c 50 ≠ 2 → c 44 ≠ 1 → c 21 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k357 a0 hu
   let p1:=nn (fun hu=>k87 hu p0 a2)
   let p2:=fun hu=>k366 hu p1
   let p3:=nn (fun hu=>k704 a0 a4 hu)
   let p4:=fun hu=>k245 p3 hu
   let p5:=fun hu=>k277 hu a0
   let p6:=fun hu=>k576 hu p5
   let p7:=nn (fun hu=>k673 hu p6)
   let p8:=fun hu=>k165 p7 hu
   let p9:=nn (fun hu=>k65 p4 p8 hu)
   let p10:=fun hu=>k344 p9 hu
   let p11:=nn (fun hu=>k82 p2 hu p10)
   let p12:=fun hu=>k370 p11 hu
   let p13:=fun hu=>k248 p3 hu
   let p14:=nn (fun hu=>k79 p13 a4 hu)
   let p15:=fun hu=>k317 hu p14
   let p16:=fun hu=>k657 hu p12 a6 p15
   let p17:=nn (fun hu=>k677 hu p16)
   let p18:=fun hu=>k160 hu p17
   let p19:=fun hu=>k348 hu p17
   let p20:=fun hu=>k347 hu p14
   let p21:=nn (fun hu=>k68 p19 hu p20)
   let p22:=fun hu=>k176 hu p21
   let p23:=nn (fun hu=>k660 hu a3 p19 a1 p22)
   let p24:=fun hu=>k159 hu p23
   let p25:=nn (fun hu=>k10 p18 hu p24)
   let p26:=fun hu=>k155 p25 hu
   let p27:=nn (fun hu=>k35 hu p26 a5)
   let p28:=fun hu=>k310 hu a0
   let p29:=nn (fun hu=>k629 p23 p18 hu)
   let p30:=fun hu=>k209 p29 hu
   let p31:=nn (fun hu=>k53 hu p28 p30)
   k261 p27 p31
  have k724:c 54 = 1 → c 48 ≠ 2 → c 0 ≠ 2 → c 42 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a2)
   let p2:=nn (fun hu=>k685 a0 hu a1)
   k620 a3 p1 p2
  have k725:c 18 = 2 → c 25 ≠ 1 → c 6 ≠ 0 → c 4 = 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=nn (fun hu=>k567 a3 hu p0 a4)
   let p2:=fun hu=>k174 hu a0
   k569 p1 a2 p2 a1
  have k726:c 54 = 0 → c 48 = 2 → c 21 = 2 → c 42 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu a0
   let p1:=fun hu=>k260 a2 hu
   let p2:=nn (fun hu=>k46 p0 hu p1)
   let p3:=fun hu=>k295 p2 hu
   let p4:=fun hu=>k86 hu a1
   let p5:=nn (fun hu=>k425 a0 hu p4 p1)
   let p6:=fun hu=>k136 p5 hu
   let p7:=fun hu=>k7 p5 hu
   let p8:=fun hu=>k591 hu a2 p3 p0 p6 p7
   let p9:=fun hu=>k115 hu a0
   let p10:=nn (fun hu=>k697 a2 hu p9)
   let p11:=fun hu=>k158 p10 hu
   let p12:=fun hu=>k11 hu p10
   let p13:=fun hu=>k725 hu p11 p12 p5 p4
   let p14:=nn (fun hu=>k30 hu p8 p13)
   let p15:=fun hu=>k245 p14 hu
   let p16:=nn (fun hu=>k593 a3 hu)
   let p17:=fun hu=>k163 hu p16
   let p18:=nn (fun hu=>k673 p17 hu)
   let p19:=fun hu=>k166 p18 hu
   let p20:=nn (fun hu=>k65 p15 hu p19)
   let p21:=fun hu=>k343 p20 hu
   let p22:=fun hu=>k111 hu a2
   let p23:=nn (fun hu=>k2 p9 hu p22)
   let p24:=fun hu=>k113 p23 hu
   let p25:=fun hu=>k216 hu p14
   let p26:=fun hu=>k377 a1 hu
   let p27:=fun hu=>k592 hu p12 p26 p11
   let p28:=fun hu=>k598 hu p12 p11
   let p29:=nn (fun hu=>k589 p14 hu p27 p28)
   let p30:=fun hu=>k317 hu p29
   let p31:=nn (fun hu=>k469 p21 p24 hu p25 p30)
   let p32:=fun hu=>k306 hu a0
   let p33:=fun hu=>k488 hu p32 p24 p25 p30
   let p34:=fun hu=>k358 a3 hu
   let p35:=nn (fun hu=>k87 hu p33 p34)
   k366 p31 p35
  have k727:c 48 = 2 → c 21 = 2 → c 42 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k726 hu a0 a1 a2
   let p1:=nn (fun hu=>k676 hu p0)
   let p2:=fun hu=>k116 hu p1
   let p3:=fun hu=>k111 hu a1
   let p4:=nn (fun hu=>k2 hu p2 p3)
   let p5:=fun hu=>k118 p4 hu
   let p6:=nn (fun hu=>k677 p5 hu)
   let p7:=fun hu=>k161 hu p6
   let p8:=fun hu=>k156 hu a1
   let p9:=nn (fun hu=>k10 hu p7 p8)
   let p10:=fun hu=>k292 hu p1
   let p11:=fun hu=>k260 a1 hu
   let p12:=nn (fun hu=>k46 hu p10 p11)
   let p13:=fun hu=>k139 hu p12
   let p14:=fun hu=>k377 a0 hu
   let p15:=fun hu=>k37 hu a1
   let p16:=fun hu=>k86 hu a0
   let p17:=fun hu=>k605 hu p14 a2 p13 p15 p16
   let p18:=fun hu=>k716 hu p17 p1
   let p19:=fun hu=>k572 hu p13 p18 p16
   let p20:=fun hu=>k720 hu p1
   let p21:=nn (fun hu=>k30 p17 p20 hu)
   let p22:=fun hu=>k174 hu p21
   let p23:=fun hu=>k353 hu a0
   let p24:=nn (fun hu=>k674 p23 hu)
   let p25:=fun hu=>k297 hu p24
   let p26:=fun hu=>k294 p12 hu
   let p27:=fun hu=>k241 p21 hu
   let p28:=nn (fun hu=>k694 p1 p25 hu p26 p27 p18)
   let p29:=fun hu=>k286 hu p28
   k578 p9 p19 p22 p29
  have k728:c 21 = 2 → c 42 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k727 hu a0 a1
   let p1:=fun hu=>k111 hu a0
   let p2:=fun hu=>k724 hu p0 p1 a1
   let p3:=nn (fun hu=>k676 p2 hu)
   let p4:=fun hu=>k306 hu p3
   let p5:=fun hu=>k291 hu p3
   let p6:=fun hu=>k260 a0 hu
   let p7:=nn (fun hu=>k46 p5 hu p6)
   let p8:=fun hu=>k295 p7 hu
   let p9:=fun hu=>k378 hu p3
   let p10:=nn (fun hu=>k84 p9 hu p0)
   let p11:=fun hu=>k376 p10 hu
   let p12:=fun hu=>k156 hu a0
   let p13:=fun hu=>k358 a1 hu
   let p14:=fun hu=>k710 hu p4 p13
   let p15:=fun hu=>k678 p12 p14 hu
   let p16:=fun hu=>k115 hu p3
   let p17:=nn (fun hu=>k697 a0 hu p16)
   let p18:=fun hu=>k158 p17 hu
   let p19:=nn (fun hu=>k42 p15 p18 hu)
   let p20:=fun hu=>k287 p19 hu
   let p21:=nn (fun hu=>k90 hu p11 p20)
   let p22:=fun hu=>k288 hu p21
   let p23:=fun hu=>k140 hu p7
   let p24:=fun hu=>k591 hu a0 p8 p5 p22 p23
   let p25:=fun hu=>k38 hu a0
   let p26:=fun hu=>k11 hu p17
   let p27:=fun hu=>k598 hu p26 p18
   let p28:=nn (fun hu=>k2 p16 hu p1)
   let p29:=fun hu=>k113 p28 hu
   let p30:=nn (fun hu=>k636 a1 p24 p25 p27 p26 p29 hu p0)
   let p31:=fun hu=>k301 hu p30
   let p32:=nn (fun hu=>k50 p4 p31 hu)
   let p33:=fun hu=>k152 p17 hu
   let p34:=nn (fun hu=>k22 p14 p33 hu)
   let p35:=nn (fun hu=>k593 a1 hu)
   let p36:=fun hu=>k163 hu p35
   let p37:=nn (fun hu=>k673 p36 hu)
   let p38:=fun hu=>k166 p37 hu
   let p39:=nn (fun hu=>k635 p34 p38 hu p14 p24 p27 p26 p29 p0)
   let p40:=fun hu=>k369 p39 hu
   let p41:=nn (fun hu=>k94 p40 p29 hu)
   k305 p32 p41
  have k729:c 21 ≠ 1 → c 28 ≠ 0 → c 48 ≠ 2 → c 25 ≠ 1 → c 6 ≠ 0 → c 18 = 0 → c 42 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k31 a5 hu
   let p1:=fun hu=>k598 hu a4 a3
   let p2:=fun hu=>k358 a6 hu
   let p3:=fun hu=>k710 hu a1 p2
   let p4:=fun hu=>k728 hu a6
   let p5:=nn (fun hu=>k35 hu a0 p4)
   let p6:=fun hu=>k261 p5 hu
   let p7:=fun hu=>k311 hu a6
   let p8:=nn (fun hu=>k53 p6 hu p7)
   let p9:=fun hu=>k208 hu p8
   let p10:=nn (fun hu=>k22 p3 p9 hu)
   let p11:=fun hu=>k153 hu p10
   let p12:=nn (fun hu=>k10 a4 hu p11)
   let p13:=fun hu=>k161 p12 hu
   let p14:=nn (fun hu=>k677 hu p13)
   let p15:=fun hu=>k321 hu p14
   let p16:=fun hu=>k678 p11 p3 hu
   let p17:=nn (fun hu=>k42 p16 a3 hu)
   let p18:=fun hu=>k287 p17 hu
   let p19:=fun hu=>k592 hu a4 p18 a3
   let p20:=nn (fun hu=>k589 a5 hu p19 p1)
   let p21:=fun hu=>k317 hu p20
   let p22:=nn (fun hu=>k55 p15 hu p21)
   let p23:=fun hu=>k319 p22 hu
   let p24:=fun hu=>k216 hu a5
   let p25:=fun hu=>k488 hu a1 p23 p24 p21
   k636 a6 p0 a0 p1 a4 p23 p25 a2
  have k730:c 54 = 0 → c 48 ≠ 2 → c 25 ≠ 1 → c 6 ≠ 0 → c 18 = 0 → c 42 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k306 hu a0
   let p1:=nn (fun hu=>k729 hu p0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k262 p1 hu
   let p3:=fun hu=>k242 a4 hu
   let p4:=nn (fun hu=>k480 a5 hu p2 p3)
   let p5:=fun hu=>k728 hu a5
   let p6:=fun hu=>k291 hu a0
   k695 p4 p5 p6 p2
  have k731:c 48 ≠ 2 → c 25 ≠ 1 → c 6 ≠ 0 → c 18 = 0 → c 42 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k730 hu a0 a1 a2 a3 a4
   let p1:=nn (fun hu=>k676 hu p0)
   let p2:=nn (fun hu=>k685 p1 hu a0)
   let p3:=fun hu=>k300 p2 hu
   let p4:=fun hu=>k358 a4 hu
   let p5:=nn (fun hu=>k87 p3 hu p4)
   let p6:=fun hu=>k214 hu p5
   let p7:=fun hu=>k297 p2 hu
   let p8:=nn (fun hu=>k674 hu p7)
   let p9:=fun hu=>k212 hu p8
   let p10:=nn (fun hu=>k22 hu p6 p9)
   let p11:=fun hu=>k207 p10 hu
   let p12:=fun hu=>k311 hu a4
   let p13:=nn (fun hu=>k53 p11 hu p12)
   let p14:=fun hu=>k262 hu p13
   let p15:=fun hu=>k728 hu a4
   let p16:=nn (fun hu=>k35 hu p14 p15)
   let p17:=fun hu=>k292 hu p1
   let p18:=fun hu=>k379 hu p1
   let p19:=nn (fun hu=>k84 hu p18 a0)
   let p20:=fun hu=>k145 hu p19
   let p21:=fun hu=>k236 a3 hu
   let p22:=nn (fun hu=>k722 p2 hu p15 p1)
   let p23:=fun hu=>k80 p22 hu
   let p24:=fun hu=>k598 hu a2 a1
   let p25:=nn (fun hu=>k589 a3 p23 hu p24)
   let p26:=nn (fun hu=>k592 p25 a2 hu a1)
   let p27:=fun hu=>k290 hu p26
   let p28:=nn (fun hu=>k44 p21 hu p27)
   let p29:=fun hu=>k137 hu p28
   let p30:=nn (fun hu=>k6 p20 p29 hu)
   let p31:=fun hu=>k141 p30 hu
   let p32:=nn (fun hu=>k46 hu p17 p31)
   k258 p16 p32
  have k732:c 25 ≠ 1 → c 6 ≠ 0 → c 18 = 0 → c 42 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k245 a2 hu
   let p1:=nn (fun hu=>k593 a3 hu)
   let p2:=fun hu=>k163 hu p1
   let p3:=nn (fun hu=>k673 p2 hu)
   let p4:=fun hu=>k166 p3 hu
   let p5:=nn (fun hu=>k65 p0 hu p4)
   let p6:=fun hu=>k343 p5 hu
   let p7:=fun hu=>k598 hu a1 a0
   let p8:=fun hu=>k172 hu a2
   let p9:=nn (fun hu=>k731 hu a0 a1 a2 a3)
   let p10:=fun hu=>k377 p9 hu
   let p11:=fun hu=>k592 hu a1 p10 a0
   let p12:=nn (fun hu=>k16 p8 p11 hu)
   let p13:=fun hu=>k177 p12 hu
   let p14:=nn (fun hu=>k68 p7 hu p13)
   let p15:=fun hu=>k349 p14 hu
   let p16:=nn (fun hu=>k677 hu p15)
   let p17:=fun hu=>k321 hu p16
   let p18:=nn (fun hu=>k589 a2 hu p11 p7)
   let p19:=fun hu=>k317 hu p18
   let p20:=nn (fun hu=>k55 p17 hu p19)
   let p21:=fun hu=>k319 p20 hu
   let p22:=fun hu=>k216 hu a2
   let p23:=nn (fun hu=>k469 p6 p21 hu p22 p19)
   let p24:=fun hu=>k353 hu p9
   let p25:=nn (fun hu=>k674 p24 hu)
   let p26:=fun hu=>k297 hu p25
   let p27:=fun hu=>k488 hu p26 p21 p22 p19
   let p28:=fun hu=>k358 a3 hu
   let p29:=nn (fun hu=>k87 hu p27 p28)
   k366 p23 p29
  have k733:c 56 = 2 → c 29 ≠ 1 → c 4 ≠ 2 → c 21 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k106 hu a0
   let p1:=fun hu=>k491 hu p0 a2 a4
   k695 a0 a3 p1 a1
  have k734:c 27 = 0 → c 46 ≠ 2 → c 42 = 1 → c 49 ≠ 1 → c 28 ≠ 0 → c 50 ≠ 2 → c 48 ≠ 1 → c 21 ≠ 2 → c 25 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=nn (fun hu=>k676 hu p0)
   let p2:=fun hu=>k307 hu p1
   let p3:=nn (fun hu=>k50 a4 p2 hu)
   let p4:=fun hu=>k302 p3 hu
   let p5:=nn (fun hu=>k87 hu a3 p4)
   let p6:=fun hu=>k366 hu p5
   let p7:=nn (fun hu=>k82 p6 hu a1)
   let p8:=fun hu=>k370 p7 hu
   let p9:=fun hu=>k680 hu a4 a1 a3
   let p10:=fun hu=>k139 hu a0
   let p11:=fun hu=>k258 hu a0
   let p12:=fun hu=>k679 hu p10 a6 p11
   let p13:=nn (fun hu=>k2 p9 p12 hu)
   let p14:=fun hu=>k114 p13 hu
   let p15:=nn (fun hu=>k94 hu p8 p14)
   let p16:=fun hu=>k318 hu p15
   let p17:=nn (fun hu=>k723 a2 a8 p4 a5 hu a7 p9)
   let p18:=fun hu=>k316 hu p17
   let p19:=fun hu=>k223 hu p7
   let p20:=nn (fun hu=>k25 a9 p19 hu)
   let p21:=fun hu=>k221 p20 hu
   k55 p16 p18 p21
  have k735:c 49 ≠ 2 → c 0 ≠ 0 → c 46 ≠ 2 → c 42 = 1 → c 49 ≠ 1 → c 50 ≠ 2 → c 21 ≠ 2 → c 25 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k723 a3 a7 a0 a5 hu a6 a1)
   let p1:=fun hu=>k316 hu p0
   let p2:=nn (fun hu=>k87 hu a4 a0)
   let p3:=fun hu=>k366 hu p2
   let p4:=nn (fun hu=>k82 p3 hu a2)
   let p5:=fun hu=>k223 hu p4
   let p6:=nn (fun hu=>k25 a8 p5 hu)
   let p7:=fun hu=>k221 p6 hu
   let p8:=nn (fun hu=>k55 hu p1 p7)
   let p9:=fun hu=>k370 p4 hu
   let p10:=fun hu=>k657 hu p9 a1 p7
   let p11:=nn (fun hu=>k677 hu p10)
   k321 p8 p11
  have k736:c 30 ≠ 2 → c 51 ≠ 1 → c 0 ≠ 0 → c 38 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k657 hu a1 a2 a0
   let p1:=nn (fun hu=>k677 hu p0)
   let p2:=fun hu=>k321 hu p1
   let p3:=nn (fun hu=>k55 p2 hu a0)
   let p4:=fun hu=>k316 p3 hu
   let p5:=fun hu=>k348 hu p1
   let p6:=nn (fun hu=>k68 p5 a3 hu)
   let p7:=fun hu=>k347 p6 hu
   k79 a4 p4 p7
  have k737:c 48 = 2 → c 21 ≠ 2 → c 14 ≠ 2 → c 38 ≠ 1 → c 25 ≠ 0 → c 18 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k353 hu a0
   let p1:=nn (fun hu=>k674 p0 hu)
   let p2:=fun hu=>k297 hu p1
   let p3:=fun hu=>k245 a5 hu
   let p4:=fun hu=>k210 hu p1
   let p5:=nn (fun hu=>k22 p4 hu a2)
   let p6:=fun hu=>k208 p5 hu
   let p7:=fun hu=>k147 hu a0
   let p8:=fun hu=>k239 a5 hu
   let p9:=fun hu=>k733 hu p6 p7 a1 p8
   let p10:=fun hu=>k242 a5 hu
   let p11:=fun hu=>k480 hu p9 p6 p10
   let p12:=nn (fun hu=>k675 p11 hu)
   let p13:=fun hu=>k277 hu p12
   let p14:=fun hu=>k576 hu p13
   let p15:=nn (fun hu=>k673 hu p14)
   let p16:=fun hu=>k165 p15 hu
   let p17:=nn (fun hu=>k65 p3 p16 hu)
   let p18:=fun hu=>k344 p17 hu
   let p19:=fun hu=>k214 p5 hu
   let p20:=fun hu=>k680 hu p2 p18 p19
   let p21:=fun hu=>k377 a0 hu
   let p22:=fun hu=>k216 hu a5
   let p23:=nn (fun hu=>k735 hu p20 p18 p12 p19 p21 a1 a4 p22)
   let p24:=fun hu=>k302 hu p23
   let p25:=nn (fun hu=>k50 p2 hu p24)
   let p26:=fun hu=>k304 p25 hu
   let p27:=fun hu=>k248 a5 hu
   let p28:=nn (fun hu=>k736 hu p26 p20 a3 p27)
   let p29:=fun hu=>k320 p28 hu
   let p30:=nn (fun hu=>k94 hu p26 p29)
   let p31:=fun hu=>k369 hu p30
   let p32:=fun hu=>k221 hu p28
   let p33:=nn (fun hu=>k25 p22 hu p32)
   let p34:=fun hu=>k223 p33 hu
   k82 p31 p34 p18
  have k738:c 46 = 2 → c 27 ≠ 0 → c 0 ≠ 0 → c 28 ≠ 0 → c 14 ≠ 2 → c 18 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k245 a5 hu
   let p1:=fun hu=>k344 hu a0
   let p2:=nn (fun hu=>k65 p0 hu p1)
   let p3:=fun hu=>k165 hu p2
   let p4:=nn (fun hu=>k673 p3 hu)
   let p5:=nn (fun hu=>k576 p4 hu)
   let p6:=fun hu=>k368 a0 hu
   let p7:=fun hu=>k710 hu a3 p6
   let p8:=nn (fun hu=>k22 p7 hu a4)
   let p9:=fun hu=>k706 p8 hu a1 a2
   let p10:=fun hu=>k208 p8 hu
   let p11:=fun hu=>k242 a5 hu
   let p12:=fun hu=>k480 hu p9 p10 p11
   let p13:=nn (fun hu=>k675 p12 hu)
   k277 p5 p13
  have k739:c 30 = 2 → c 49 ≠ 1 → c 46 ≠ 2 → c 28 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k221 hu a0
   let p1:=nn (fun hu=>k25 a4 hu p0)
   let p2:=fun hu=>k223 p1 hu
   let p3:=nn (fun hu=>k82 hu p2 a2)
   let p4:=fun hu=>k369 p3 hu
   let p5:=fun hu=>k320 a0 hu
   let p6:=nn (fun hu=>k94 p4 hu p5)
   let p7:=fun hu=>k304 hu p6
   let p8:=fun hu=>k366 p3 hu
   let p9:=nn (fun hu=>k87 p8 a1 hu)
   let p10:=fun hu=>k302 hu p9
   k50 a3 p7 p10
  have k740:c 49 ≠ 1 → c 46 ≠ 2 → c 0 ≠ 0 → c 28 ≠ 0 → c 38 ≠ 1 → c 18 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k216 hu a5
   let p1:=fun hu=>k739 hu a0 a1 a3 p0
   let p2:=fun hu=>k248 a5 hu
   let p3:=nn (fun hu=>k736 p1 hu a2 a4 p2)
   let p4:=fun hu=>k370 hu p3
   let p5:=nn (fun hu=>k82 hu p4 a1)
   let p6:=fun hu=>k366 p5 hu
   let p7:=fun hu=>k304 hu p3
   let p8:=nn (fun hu=>k50 a3 p7 hu)
   let p9:=fun hu=>k302 p8 hu
   k87 p6 a0 p9
  have k741:c 28 ≠ 0 → c 48 ≠ 2 → c 14 ≠ 2 → c 38 ≠ 1 → c 18 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k685 hu a0 a1
   let p1:=nn (fun hu=>k676 p0 hu)
   let p2:=fun hu=>k291 hu p1
   let p3:=fun hu=>k115 hu p1
   let p4:=fun hu=>k738 hu p2 p3 a0 a2 a4
   let p5:=nn (fun hu=>k740 hu p4 p3 a0 a3 a4)
   let p6:=fun hu=>k89 p5 hu
   let p7:=fun hu=>k710 hu a0 p6
   let p8:=fun hu=>k214 hu p5
   k22 p7 p8 a2
  have k742:c 25 = 1 → c 6 ≠ 0 → c 18 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k242 a2 hu
   let p1:=fun hu=>k158 hu a0
   let p2:=nn (fun hu=>k10 a1 p1 hu)
   let p3:=fun hu=>k156 p2 hu
   let p4:=fun hu=>k153 p2 hu
   let p5:=fun hu=>k280 a0 hu
   let p6:=fun hu=>k43 hu a0
   let p7:=fun hu=>k737 hu p3 p4 p5 p6 a2
   let p8:=nn (fun hu=>k741 hu p7 p4 p5 a2)
   let p9:=fun hu=>k306 p8 hu
   let p10:=nn (fun hu=>k676 hu p9)
   let p11:=fun hu=>k292 hu p10
   let p12:=fun hu=>k379 hu p10
   let p13:=nn (fun hu=>k84 hu p12 p7)
   let p14:=fun hu=>k145 hu p13
   let p15:=fun hu=>k236 a2 hu
   let p16:=fun hu=>k375 p13 hu
   let p17:=fun hu=>k286 a0 hu
   let p18:=nn (fun hu=>k90 p16 p17 hu)
   let p19:=fun hu=>k290 hu p18
   let p20:=nn (fun hu=>k44 p15 hu p19)
   let p21:=fun hu=>k137 hu p20
   let p22:=nn (fun hu=>k6 p14 p21 hu)
   let p23:=fun hu=>k141 p22 hu
   let p24:=nn (fun hu=>k46 hu p11 p23)
   let p25:=fun hu=>k294 p24 hu
   let p26:=fun hu=>k239 a2 hu
   let p27:=fun hu=>k144 p22 hu
   let p28:=nn (fun hu=>k59 p26 hu p27)
   let p29:=fun hu=>k328 p28 hu
   let p30:=nn (fun hu=>k104 p25 p29 hu)
   let p31:=fun hu=>k338 hu p30
   let p32:=nn (fun hu=>k63 p0 hu p31)
   let p33:=fun hu=>k334 p32 hu
   let p34:=nn (fun hu=>k675 hu p33)
   let p35:=fun hu=>k300 p8 hu
   let p36:=fun hu=>k314 hu p30
   let p37:=fun hu=>k258 hu p24
   let p38:=nn (fun hu=>k607 p2 p36 p37 hu)
   let p39:=fun hu=>k214 p38 hu
   let p40:=nn (fun hu=>k87 p35 p39 hu)
   k358 p34 p40
  have k743:c 9 ≠ 1 → c 28 = 0 → c 6 ≠ 0 → c 18 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k742 hu a2 a3
   let p1:=fun hu=>k598 hu a2 p0
   let p2:=fun hu=>k172 hu a3
   let p3:=nn (fun hu=>k16 p2 a0 hu)
   let p4:=fun hu=>k177 p3 hu
   let p5:=nn (fun hu=>k68 p1 hu p4)
   let p6:=fun hu=>k346 p5 hu
   let p7:=fun hu=>k306 a1 hu
   let p8:=nn (fun hu=>k676 hu p7)
   let p9:=nn (fun hu=>k722 a1 p6 hu p8)
   let p10:=fun hu=>k156 hu p9
   let p11:=fun hu=>k37 hu p9
   let p12:=fun hu=>k732 p0 a2 a3 hu
   let p13:=nn (fun hu=>k675 p12 hu)
   let p14:=fun hu=>k310 hu p13
   let p15:=fun hu=>k437 hu p11 p14 p10
   let p16:=fun hu=>k297 a1 hu
   let p17:=nn (fun hu=>k674 hu p16)
   let p18:=fun hu=>k284 hu p17
   let p19:=fun hu=>k180 p3 hu
   let p20:=nn (fun hu=>k660 p18 p19 p1 hu a0)
   k678 p10 p15 p20
  have k744:c 28 = 0 → c 6 ≠ 0 → c 18 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 a0 hu
   let p1:=nn (fun hu=>k676 hu p0)
   let p2:=fun hu=>k379 hu p1
   let p3:=fun hu=>k297 a0 hu
   let p4:=nn (fun hu=>k674 hu p3)
   let p5:=fun hu=>k353 p4 hu
   let p6:=nn (fun hu=>k84 hu p2 p5)
   let p7:=fun hu=>k145 hu p6
   let p8:=fun hu=>k236 a2 hu
   let p9:=nn (fun hu=>k743 hu a0 a1 a2)
   let p10:=fun hu=>k742 hu a1 a2
   let p11:=nn (fun hu=>k592 p9 a1 hu p10)
   let p12:=fun hu=>k290 hu p11
   let p13:=nn (fun hu=>k44 p8 hu p12)
   let p14:=fun hu=>k137 hu p13
   let p15:=nn (fun hu=>k6 p7 p14 hu)
   let p16:=fun hu=>k242 a2 hu
   let p17:=fun hu=>k732 p10 a1 a2 hu
   let p18:=nn (fun hu=>k675 p17 hu)
   let p19:=fun hu=>k334 hu p18
   let p20:=nn (fun hu=>k63 p16 p19 hu)
   let p21:=fun hu=>k338 p20 hu
   let p22:=fun hu=>k239 a2 hu
   let p23:=fun hu=>k310 hu p18
   let p24:=nn (fun hu=>k597 p15 p21 p22 p23 hu)
   let p25:=fun hu=>k292 hu p1
   let p26:=fun hu=>k141 p15 hu
   let p27:=nn (fun hu=>k46 hu p25 p26)
   k258 p24 p27
  have k745:c 27 = 0 → c 50 ≠ 2 → c 28 ≠ 0 → c 46 ≠ 2 → c 42 = 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k357 a4 hu
   let p1:=fun hu=>k291 a0 hu
   let p2:=nn (fun hu=>k676 hu p1)
   let p3:=nn (fun hu=>k685 p2 a2 hu)
   let p4:=fun hu=>k86 hu p3
   let p5:=fun hu=>k680 hu a2 a3 p0
   let p6:=fun hu=>k116 hu p2
   let p7:=nn (fun hu=>k2 p5 p6 hu)
   let p8:=fun hu=>k111 p7 hu
   let p9:=fun hu=>k353 hu p3
   let p10:=nn (fun hu=>k674 p9 hu)
   let p11:=fun hu=>k282 hu p10
   k734 a0 a3 a4 p0 a2 a1 p4 p8 p11 a5
  have k746:c 54 = 1 → c 21 ≠ 2 → c 50 ≠ 2 → c 28 ≠ 0 → c 46 ≠ 2 → c 42 = 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k307 hu a0
   let p1:=nn (fun hu=>k50 a3 p0 hu)
   let p2:=fun hu=>k302 p1 hu
   let p3:=fun hu=>k357 a5 hu
   let p4:=fun hu=>k680 hu a3 a4 p3
   let p5:=nn (fun hu=>k735 p2 p4 a4 a5 p3 a2 a1 hu a6)
   let p6:=fun hu=>k299 p1 hu
   let p7:=nn (fun hu=>k674 p6 hu)
   k282 p5 p7
  have k747:c 25 ≠ 0 → c 21 ≠ 2 → c 50 ≠ 2 → c 44 ≠ 1 → c 0 ≠ 0 → c 42 = 1 → c 25 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k42 a0 a6 hu)
   let p1:=nn (fun hu=>k629 p0 a7 hu)
   let p2:=nn (fun hu=>k723 a5 a0 hu a2 a3 a1 a4)
   k215 p1 p2
  have k748:c 6 ≠ 0 → c 18 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k172 hu a1
   let p1:=fun hu=>k742 hu a0 a1
   let p2:=fun hu=>k732 p1 a0 a1 hu
   let p3:=nn (fun hu=>k675 p2 hu)
   let p4:=fun hu=>k357 p3 hu
   let p5:=fun hu=>k245 a1 hu
   let p6:=fun hu=>k277 hu p3
   let p7:=fun hu=>k576 hu p6
   let p8:=nn (fun hu=>k673 hu p7)
   let p9:=fun hu=>k165 p8 hu
   let p10:=nn (fun hu=>k65 p5 p9 hu)
   let p11:=fun hu=>k344 p10 hu
   let p12:=fun hu=>k744 hu a0 a1
   let p13:=fun hu=>k680 hu p12 p11 p4
   let p14:=nn (fun hu=>k740 p4 p11 p13 p12 hu a1)
   let p15:=fun hu=>k71 p14 hu
   let p16:=fun hu=>k430 hu p0 p1 p15
   let p17:=fun hu=>k216 hu a1
   let p18:=fun hu=>k745 hu p16 p12 p11 p3 p17
   let p19:=fun hu=>k310 hu p3
   let p20:=fun hu=>k242 a1 hu
   let p21:=fun hu=>k334 hu p3
   let p22:=nn (fun hu=>k63 p20 p21 hu)
   let p23:=fun hu=>k338 p22 hu
   let p24:=fun hu=>k453 hu p18 p19 p23
   let p25:=fun hu=>k346 p14 hu
   let p26:=nn (fun hu=>k747 hu p24 p16 p25 p13 p3 p1 a0)
   let p27:=fun hu=>k282 p26 hu
   let p28:=nn (fun hu=>k674 hu p27)
   let p29:=fun hu=>k285 p26 hu
   let p30:=fun hu=>k746 hu p24 p16 p12 p11 p3 p17
   let p31:=nn (fun hu=>k451 p29 hu p15 p1 p30 p18 p21 p23)
   k353 p28 p31
  have k749:c 46 ≠ 2 → c 49 ≠ 1 → c 28 ≠ 0 → c 18 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k748 hu a3)
   let p1:=fun hu=>k160 p0 hu
   let p2:=fun hu=>k680 hu a2 a0 a1
   let p3:=nn (fun hu=>k740 a1 a0 p2 a2 hu a3)
   let p4:=fun hu=>k349 p3 hu
   k677 p1 p4
  have k750:c 42 = 2 → c 27 ≠ 0 → c 18 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k748 hu a2)
   let p1:=fun hu=>k154 p0 hu
   let p2:=fun hu=>k728 hu a0
   let p3:=nn (fun hu=>k35 p1 hu p2)
   let p4:=fun hu=>k262 p3 hu
   let p5:=fun hu=>k242 a2 hu
   let p6:=nn (fun hu=>k480 a0 hu p4 p5)
   k695 p6 p2 a1 p4
  have k751:c 42 = 1 → c 28 ≠ 0 → c 18 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k245 a2 hu
   let p1:=fun hu=>k277 hu a0
   let p2:=fun hu=>k576 hu p1
   let p3:=nn (fun hu=>k673 hu p2)
   let p4:=fun hu=>k165 p3 hu
   let p5:=fun hu=>k357 a0 hu
   let p6:=nn (fun hu=>k749 hu p5 a1 a2)
   let p7:=fun hu=>k344 hu p6
   k65 p0 p4 p7
  have k752:c 28 ≠ 0 → c 18 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k751 hu a0 a1
   let p1:=nn (fun hu=>k675 hu p0)
   let p2:=nn (fun hu=>k748 hu a1)
   let p3:=fun hu=>k154 p2 hu
   let p4:=fun hu=>k728 hu p1
   let p5:=nn (fun hu=>k35 p3 hu p4)
   let p6:=fun hu=>k262 p5 hu
   let p7:=fun hu=>k242 a1 hu
   let p8:=nn (fun hu=>k480 p1 hu p6 p7)
   let p9:=fun hu=>k239 a1 hu
   let p10:=nn (fun hu=>k733 p8 p6 hu p4 p9)
   let p11:=nn (fun hu=>k750 p1 hu a1)
   let p12:=fun hu=>k291 p11 hu
   let p13:=nn (fun hu=>k676 hu p12)
   let p14:=nn (fun hu=>k685 p13 a0 hu)
   k147 p10 p14
  have k753:c 18 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k752 hu a0)
   let p1:=fun hu=>k306 p0 hu
   let p2:=nn (fun hu=>k676 hu p1)
   let p3:=fun hu=>k379 hu p2
   let p4:=fun hu=>k297 p0 hu
   let p5:=nn (fun hu=>k674 hu p4)
   let p6:=fun hu=>k353 p5 hu
   let p7:=nn (fun hu=>k84 hu p3 p6)
   let p8:=fun hu=>k145 hu p7
   let p9:=fun hu=>k236 a0 hu
   let p10:=fun hu=>k375 p7 hu
   let p11:=nn (fun hu=>k748 hu a0)
   let p12:=fun hu=>k157 p11 hu
   let p13:=fun hu=>k284 hu p5
   let p14:=nn (fun hu=>k42 p12 hu p13)
   let p15:=fun hu=>k286 p14 hu
   let p16:=nn (fun hu=>k90 p10 p15 hu)
   let p17:=fun hu=>k290 hu p16
   let p18:=nn (fun hu=>k44 p9 hu p17)
   let p19:=fun hu=>k137 hu p18
   let p20:=nn (fun hu=>k6 p8 p19 hu)
   let p21:=fun hu=>k242 a0 hu
   let p22:=fun hu=>k300 p0 hu
   let p23:=fun hu=>k12 p11 hu
   let p24:=nn (fun hu=>k495 p5 hu p12 p23)
   let p25:=fun hu=>k214 p24 hu
   let p26:=nn (fun hu=>k87 p22 p25 hu)
   let p27:=fun hu=>k358 hu p26
   let p28:=nn (fun hu=>k675 p27 hu)
   let p29:=fun hu=>k334 hu p28
   let p30:=nn (fun hu=>k63 p21 p29 hu)
   let p31:=fun hu=>k338 p30 hu
   let p32:=fun hu=>k239 a0 hu
   let p33:=fun hu=>k208 p24 hu
   let p34:=fun hu=>k154 p11 hu
   k597 p20 p31 p32 p33 p34
  have k754:c 28 = 0 → c 42 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=fun hu=>k51 a0 hu
   let p2:=fun hu=>k753 hu
   let p3:=fun hu=>k306 a0 hu
   let p4:=nn (fun hu=>k676 hu p3)
   let p5:=fun hu=>k720 hu p4
   let p6:=nn (fun hu=>k30 p2 p5 hu)
   let p7:=fun hu=>k247 p6 hu
   let p8:=nn (fun hu=>k683 p0 p1 hu a1 p7)
   let p9:=fun hu=>k118 p8 hu
   let p10:=nn (fun hu=>k677 p9 hu)
   let p11:=fun hu=>k277 hu a1
   let p12:=fun hu=>k576 hu p11
   let p13:=nn (fun hu=>k673 hu p12)
   let p14:=fun hu=>k165 p13 hu
   let p15:=nn (fun hu=>k65 hu p14 p7)
   let p16:=fun hu=>k342 p15 hu
   let p17:=fun hu=>k357 a1 hu
   let p18:=nn (fun hu=>k87 p0 p17 hu)
   let p19:=fun hu=>k368 hu p18
   let p20:=nn (fun hu=>k82 p16 hu p19)
   let p21:=fun hu=>k370 p20 hu
   let p22:=nn (fun hu=>k704 a1 hu p2)
   let p23:=fun hu=>k52 a0 hu
   let p24:=nn (fun hu=>k458 p22 p2 p23 p17 p14 hu)
   let p25:=fun hu=>k57 hu p24
   let p26:=fun hu=>k3 p8 hu
   k631 p10 p21 p25 p26
  have k755:c 56 ≠ 1 → c 49 = 2 → c 46 ≠ 2 → c 42 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k753 hu
   let p1:=nn (fun hu=>k704 a3 hu p0)
   let p2:=fun hu=>k249 hu p1
   let p3:=nn (fun hu=>k30 p0 p2 hu)
   let p4:=fun hu=>k302 hu a1
   let p5:=fun hu=>k89 hu a1
   let p6:=fun hu=>k277 hu a3
   let p7:=fun hu=>k576 hu p6
   let p8:=nn (fun hu=>k673 hu p7)
   let p9:=fun hu=>k165 p8 hu
   let p10:=nn (fun hu=>k458 p1 p0 p4 p5 p9 hu)
   let p11:=fun hu=>k754 hu a3
   let p12:=nn (fun hu=>k739 p10 p5 a2 p11 hu)
   let p13:=fun hu=>k26 p12 hu
   let p14:=fun hu=>k88 hu a1
   let p15:=nn (fun hu=>k625 p3 a0 hu a2 p13 p14)
   let p16:=fun hu=>k312 p15 hu
   let p17:=nn (fun hu=>k104 p16 a0 hu)
   let p18:=nn (fun hu=>k50 p11 hu p4)
   let p19:=fun hu=>k307 p18 hu
   let p20:=nn (fun hu=>k676 p19 hu)
   let p21:=fun hu=>k291 hu p20
   let p22:=fun hu=>k310 hu a3
   let p23:=nn (fun hu=>k695 p17 hu p21 p22)
   let p24:=fun hu=>k207 hu p15
   let p25:=fun hu=>k215 hu a1
   let p26:=nn (fun hu=>k22 p24 hu p25)
   let p27:=fun hu=>k152 hu p26
   let p28:=fun hu=>k680 hu p11 a2 p5
   k697 p23 p27 p28
  have k756:c 49 = 2 → c 46 ≠ 2 → c 42 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k755 hu a0 a1 a2)
   let p1:=fun hu=>k754 hu a2
   let p2:=fun hu=>k302 hu a0
   let p3:=nn (fun hu=>k50 p1 hu p2)
   let p4:=fun hu=>k307 p3 hu
   let p5:=fun hu=>k753 hu
   let p6:=nn (fun hu=>k704 a2 hu p5)
   let p7:=fun hu=>k249 hu p6
   let p8:=nn (fun hu=>k30 p5 p7 hu)
   let p9:=nn (fun hu=>k696 p0 p4 hu p8)
   let p10:=fun hu=>k91 hu p9
   let p11:=fun hu=>k174 hu p8
   let p12:=fun hu=>k286 hu p9
   let p13:=fun hu=>k578 hu p10 p11 p12
   let p14:=fun hu=>k215 hu a0
   let p15:=fun hu=>k629 hu p13 p14
   let p16:=fun hu=>k93 p9 hu
   let p17:=fun hu=>k598 hu p13 p12
   let p18:=fun hu=>k179 hu p9
   let p19:=nn (fun hu=>k660 p15 p16 p17 hu p18)
   let p20:=fun hu=>k289 hu p9
   k664 p19 p4 p20 a2 p5
  have k757:c 50 = 1 → c 54 ≠ 1 → c 42 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k753 hu
   let p1:=nn (fun hu=>k704 a2 hu p0)
   let p2:=fun hu=>k346 hu p1
   let p3:=fun hu=>k289 hu a0
   let p4:=fun hu=>k664 hu a1 p3 a2 p0
   let p5:=fun hu=>k286 hu a0
   let p6:=nn (fun hu=>k42 p4 p5 hu)
   let p7:=fun hu=>k281 p6 hu
   let p8:=nn (fun hu=>k68 hu p2 p7)
   let p9:=fun hu=>k175 hu p8
   let p10:=fun hu=>k91 hu a0
   let p11:=fun hu=>k249 hu p1
   let p12:=nn (fun hu=>k30 p0 p11 hu)
   let p13:=fun hu=>k174 hu p12
   k522 p9 p5 p10 p13 p7
  have k758:c 21 = 2 → c 14 ≠ 0 → c 0 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k156 hu a0
   let p1:=fun hu=>k678 p0 a1 hu
   let p2:=nn (fun hu=>k697 a0 hu a2)
   let p3:=fun hu=>k158 p2 hu
   let p4:=nn (fun hu=>k42 p1 p3 hu)
   let p5:=fun hu=>k11 hu p2
   let p6:=fun hu=>k598 hu p5 p3
   let p7:=nn (fun hu=>k68 p6 a3 hu)
   k281 p4 p7
  have k759:c 50 ≠ 1 → c 21 ≠ 2 → c 42 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k334 hu a2
   let p1:=fun hu=>k753 hu
   let p2:=nn (fun hu=>k704 a2 hu p1)
   let p3:=fun hu=>k249 hu p2
   let p4:=nn (fun hu=>k30 p1 p3 hu)
   let p5:=fun hu=>k244 p4 hu
   let p6:=nn (fun hu=>k63 hu p0 p5)
   let p7:=fun hu=>k336 p6 hu
   let p8:=fun hu=>k754 hu a2
   let p9:=fun hu=>k241 p4 hu
   let p10:=fun hu=>k238 p4 hu
   let p11:=fun hu=>k694 hu p8 a0 p7 p9 p10
   let p12:=fun hu=>k696 hu p11 a0 p4
   let p13:=nn (fun hu=>k104 p7 p12 hu)
   let p14:=fun hu=>k310 hu a2
   let p15:=nn (fun hu=>k695 p13 a1 hu p14)
   let p16:=nn (fun hu=>k676 p11 hu)
   k291 p15 p16
  have k760:c 38 ≠ 0 → c 25 ≠ 0 → c 9 ≠ 1 → c 50 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k68 a0 a4 hu)
   let p1:=fun hu=>k281 hu p0
   k660 p1 a3 a0 a1 a2
  have k761:c 50 = 1 → c 42 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k91 hu a0
   let p1:=fun hu=>k753 hu
   let p2:=nn (fun hu=>k757 a0 hu a1)
   let p3:=fun hu=>k720 hu p2
   let p4:=nn (fun hu=>k30 p1 p3 hu)
   let p5:=fun hu=>k174 hu p4
   let p6:=fun hu=>k286 hu a0
   let p7:=fun hu=>k578 hu p0 p5 p6
   let p8:=fun hu=>k598 hu p7 p6
   let p9:=fun hu=>k179 hu a0
   let p10:=fun hu=>k93 a0 hu
   let p11:=nn (fun hu=>k704 a1 hu p1)
   let p12:=fun hu=>k346 hu p11
   let p13:=nn (fun hu=>k760 p8 hu p9 p10 p12)
   let p14:=fun hu=>k754 hu a1
   let p15:=fun hu=>k307 hu p2
   let p16:=nn (fun hu=>k50 p14 p15 hu)
   let p17:=fun hu=>k299 p16 hu
   let p18:=nn (fun hu=>k674 p17 hu)
   k282 p13 p18
  have k762:c 42 = 1 → False :=fun a0=>
   let p0:=fun hu=>k761 hu a0
   let p1:=nn (fun hu=>k759 p0 hu a0)
   let p2:=fun hu=>k37 hu p1
   let p3:=fun hu=>k310 hu a0
   let p4:=fun hu=>k156 hu p1
   let p5:=fun hu=>k437 hu p2 p3 p4
   let p6:=fun hu=>k753 hu
   let p7:=nn (fun hu=>k704 a0 hu p6)
   let p8:=fun hu=>k346 hu p7
   let p9:=nn (fun hu=>k758 p1 p5 hu p8)
   let p10:=fun hu=>k115 p9 hu
   let p11:=nn (fun hu=>k676 hu p10)
   let p12:=fun hu=>k754 hu a0
   let p13:=fun hu=>k263 p1 hu
   let p14:=nn (fun hu=>k53 hu p3 p13)
   let p15:=fun hu=>k312 p14 hu
   let p16:=fun hu=>k249 hu p7
   let p17:=nn (fun hu=>k30 p6 p16 hu)
   let p18:=fun hu=>k241 p17 hu
   let p19:=fun hu=>k238 p17 hu
   k694 p11 p12 p0 p15 p18 p19
  have k763:c 42 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k675 a0 hu)
   k762 p0
  have k764:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k263 hu a0
   let p1:=fun hu=>k311 a0 hu
   let p2:=nn (fun hu=>k675 p1 hu)
   let p3:=nn (fun hu=>k759 hu p0 p2)
   k761 p3 p2
  have k765:c 35 = 2 → False :=fun a0=>
   let p0:=fun hu=>k335 a0 hu
   let p1:=nn (fun hu=>k675 p0 hu)
   k762 p1
  have k766:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k368 hu a0
   let p1:=fun hu=>k358 hu a0
   let p2:=nn (fun hu=>k675 p1 hu)
   k756 a0 p0 p2
  have k767:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k728 a0 hu
   k763 p0
  have k768:c 7 = 1 → False :=fun a0=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=fun hu=>k593 hu p0
   let p2:=nn (fun hu=>k675 p1 hu)
   k762 p2
  have k769:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k166 hu a0
   let p1:=nn (fun hu=>k673 hu p0)
   k768 p1
  have k770:c 38 = 0 → c 9 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k753 hu
   let p1:=fun hu=>k175 hu a0
   let p2:=nn (fun hu=>k16 p1 a1 hu)
   let p3:=fun hu=>k174 p2 hu
   let p4:=nn (fun hu=>k30 p0 hu p3)
   let p5:=fun hu=>k246 p4 hu
   let p6:=fun hu=>k769 hu
   let p7:=nn (fun hu=>k65 hu p5 p6)
   let p8:=fun hu=>k342 p7 hu
   let p9:=fun hu=>k348 a0 hu
   let p10:=nn (fun hu=>k677 p9 hu)
   let p11:=fun hu=>k720 p4 hu
   let p12:=nn (fun hu=>k676 p11 hu)
   let p13:=fun hu=>k115 hu p12
   let p14:=fun hu=>k345 a0 hu
   let p15:=fun hu=>k249 p4 hu
   let p16:=nn (fun hu=>k79 p14 p15 hu)
   let p17:=fun hu=>k317 hu p16
   let p18:=nn (fun hu=>k657 p10 hu p13 p17)
   let p19:=fun hu=>k370 hu p18
   let p20:=fun hu=>k322 hu p10
   let p21:=nn (fun hu=>k55 hu p20 p17)
   let p22:=fun hu=>k219 hu p21
   let p23:=fun hu=>k217 hu p4
   let p24:=nn (fun hu=>k25 p22 p23 hu)
   let p25:=fun hu=>k224 p24 hu
   k82 p8 p19 p25
  have k771:c 18 = 1 → c 44 ≠ 1 → c 4 ≠ 1 → c 54 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k237 a0 hu
   let p1:=nn (fun hu=>k44 hu p0 a4)
   let p2:=fun hu=>k136 hu p1
   let p3:=nn (fun hu=>k6 p2 a2 hu)
   let p4:=nn (fun hu=>k676 a3 hu)
   let p5:=fun hu=>k115 hu p4
   let p6:=fun hu=>k243 a0 hu
   let p7:=fun hu=>k765 hu
   let p8:=nn (fun hu=>k63 hu p6 p7)
   let p9:=fun hu=>k336 p8 hu
   let p10:=fun hu=>k31 hu a0
   let p11:=nn (fun hu=>k711 a3 p5 hu a4 p9 a1 p10)
   k144 p3 p11
  have k772:c 29 = 1 → c 14 ≠ 0 → c 6 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k262 hu a0
   let p1:=fun hu=>k310 a0 hu
   let p2:=nn (fun hu=>k675 hu p1)
   let p3:=fun hu=>k728 hu p2
   let p4:=nn (fun hu=>k35 hu p0 p3)
   let p5:=fun hu=>k154 hu p4
   let p6:=fun hu=>k208 hu a0
   let p7:=nn (fun hu=>k22 a1 p6 hu)
   let p8:=fun hu=>k153 hu p7
   k10 p5 a2 p8
  have k773:c 54 ≠ 1 → c 6 ≠ 1 → c 48 ≠ 2 → c 26 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k753 hu
   let p1:=nn (fun hu=>k676 a0 hu)
   let p2:=fun hu=>k306 hu p1
   let p3:=fun hu=>k766 hu
   let p4:=fun hu=>k710 hu p2 p3
   let p5:=fun hu=>k772 hu p4 a1
   let p6:=fun hu=>k764 hu
   let p7:=nn (fun hu=>k53 hu p5 p6)
   let p8:=fun hu=>k312 p7 hu
   let p9:=fun hu=>k767 hu
   let p10:=fun hu=>k291 hu p1
   let p11:=fun hu=>k695 hu p9 p10 p5
   let p12:=nn (fun hu=>k104 p8 hu p11)
   let p13:=fun hu=>k696 p12 a0 a4 hu
   let p14:=nn (fun hu=>k30 p0 hu p13)
   let p15:=fun hu=>k249 p14 hu
   let p16:=fun hu=>k378 hu p1
   let p17:=nn (fun hu=>k84 p16 hu a2)
   let p18:=fun hu=>k146 hu p17
   k771 p14 p15 p18 a0 a3
  have k774:c 25 ≠ 0 → c 9 ≠ 1 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k770 hu a1 a3
   let p1:=nn (fun hu=>k68 p0 a3 hu)
   let p2:=fun hu=>k281 hu p1
   let p3:=nn (fun hu=>k42 a0 hu p2)
   let p4:=fun hu=>k158 hu p3
   let p5:=nn (fun hu=>k660 p2 hu p0 a0 a1)
   let p6:=fun hu=>k377 hu p5
   let p7:=fun hu=>k290 hu p5
   let p8:=nn (fun hu=>k773 hu p4 p6 p7 a2)
   let p9:=nn (fun hu=>k685 p8 hu p6)
   let p10:=fun hu=>k300 p9 hu
   let p11:=fun hu=>k766 hu
   let p12:=nn (fun hu=>k87 p10 hu p11)
   let p13:=fun hu=>k214 hu p12
   let p14:=fun hu=>k297 p9 hu
   let p15:=nn (fun hu=>k674 hu p14)
   let p16:=fun hu=>k212 hu p15
   let p17:=nn (fun hu=>k22 hu p13 p16)
   let p18:=fun hu=>k207 p17 hu
   let p19:=fun hu=>k764 hu
   let p20:=nn (fun hu=>k53 p18 hu p19)
   let p21:=fun hu=>k313 p20 hu
   let p22:=nn (fun hu=>k495 p15 p13 a0 hu)
   let p23:=nn (fun hu=>k607 p22 p19 hu p13)
   let p24:=fun hu=>k101 hu p8
   let p25:=fun hu=>k626 hu a1 p0 p2
   let p26:=fun hu=>k379 hu p8
   let p27:=fun hu=>k567 hu p25 p7 p26
   let p28:=fun hu=>k753 hu
   let p29:=fun hu=>k720 hu p8
   let p30:=nn (fun hu=>k30 p28 p29 hu)
   let p31:=fun hu=>k307 hu p8
   let p32:=nn (fun hu=>k575 p23 p24 hu p27 p30 p31)
   let p33:=fun hu=>k296 p32 hu
   let p34:=nn (fun hu=>k104 hu p21 p33)
   let p35:=fun hu=>k327 hu p34
   let p36:=fun hu=>k141 hu p32
   let p37:=nn (fun hu=>k6 p27 hu p36)
   let p38:=fun hu=>k143 p37 hu
   let p39:=fun hu=>k241 p30 hu
   k59 p35 p38 p39
  have k775:c 54 = 1 → c 14 ≠ 2 → c 48 ≠ 2 → c 26 ≠ 2 → c 50 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k685 a0 hu a2)
   let p1:=fun hu=>k300 p0 hu
   let p2:=fun hu=>k766 hu
   let p3:=nn (fun hu=>k87 p1 hu p2)
   let p4:=fun hu=>k214 hu p3
   let p5:=nn (fun hu=>k22 hu p4 a1)
   let p6:=fun hu=>k207 p5 hu
   let p7:=fun hu=>k764 hu
   let p8:=nn (fun hu=>k53 p6 hu p7)
   let p9:=fun hu=>k313 p8 hu
   let p10:=fun hu=>k262 hu p8
   let p11:=fun hu=>k767 hu
   let p12:=nn (fun hu=>k35 hu p10 p11)
   let p13:=fun hu=>k101 hu a0
   let p14:=fun hu=>k379 hu a0
   let p15:=fun hu=>k567 hu a4 a3 p14
   let p16:=fun hu=>k753 hu
   let p17:=fun hu=>k720 hu a0
   let p18:=nn (fun hu=>k30 p16 p17 hu)
   let p19:=fun hu=>k307 hu a0
   let p20:=nn (fun hu=>k575 p12 p13 hu p15 p18 p19)
   let p21:=fun hu=>k296 p20 hu
   let p22:=nn (fun hu=>k104 hu p9 p21)
   let p23:=fun hu=>k327 hu p22
   let p24:=fun hu=>k141 hu p20
   let p25:=nn (fun hu=>k6 p15 hu p24)
   let p26:=fun hu=>k143 p25 hu
   let p27:=fun hu=>k241 p18 hu
   k59 p23 p26 p27
  have k776:c 9 ≠ 1 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k774 hu a0 a1 a2)
   let p1:=fun hu=>k282 p0 hu
   let p2:=nn (fun hu=>k674 hu p1)
   let p3:=fun hu=>k212 hu p2
   let p4:=fun hu=>k353 p2 hu
   let p5:=fun hu=>k285 p0 hu
   let p6:=nn (fun hu=>k90 p5 a1 hu)
   let p7:=fun hu=>k290 hu p6
   let p8:=fun hu=>k775 hu p3 p4 p7 p5
   let p9:=nn (fun hu=>k773 p8 hu p4 p7 a1)
   let p10:=fun hu=>k13 p9 hu
   let p11:=nn (fun hu=>k678 p10 hu p0)
   let p12:=nn (fun hu=>k676 p8 hu)
   let p13:=fun hu=>k306 hu p12
   let p14:=fun hu=>k766 hu
   k710 p11 p13 p14
  have k777:c 50 = 2 → c 54 ≠ 1 → c 26 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k676 a1 hu)
   let p1:=fun hu=>k306 hu p0
   let p2:=fun hu=>k766 hu
   let p3:=fun hu=>k710 hu p1 p2
   let p4:=fun hu=>k377 hu a0
   let p5:=nn (fun hu=>k773 a1 hu p4 a2 a3)
   let p6:=fun hu=>k152 p5 hu
   let p7:=nn (fun hu=>k22 p3 p6 hu)
   let p8:=fun hu=>k212 p7 hu
   let p9:=fun hu=>k158 p5 hu
   let p10:=fun hu=>k287 hu a0
   let p11:=nn (fun hu=>k42 hu p9 p10)
   let p12:=fun hu=>k282 p11 hu
   k674 p8 p12
  have k778:c 6 = 1 → c 50 = 0 → c 9 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k11 hu a0
   let p1:=fun hu=>k158 a0 hu
   k569 a1 p0 a2 p1
  have k779:c 54 ≠ 1 → c 18 = 2 → c 9 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k676 a0 hu)
   let p1:=fun hu=>k306 hu p0
   let p2:=fun hu=>k766 hu
   let p3:=fun hu=>k710 hu p1 p2
   let p4:=fun hu=>k238 a1 hu
   let p5:=fun hu=>k777 hu a0 p4 a3
   let p6:=nn (fun hu=>k90 hu a3 p5)
   let p7:=fun hu=>k778 hu p6 a2
   let p8:=fun hu=>k772 hu p3 p7
   let p9:=fun hu=>k764 hu
   let p10:=nn (fun hu=>k53 hu p8 p9)
   let p11:=fun hu=>k312 p10 hu
   let p12:=fun hu=>k696 hu a0 a3 a1
   let p13:=fun hu=>k767 hu
   let p14:=fun hu=>k291 hu p0
   let p15:=fun hu=>k695 hu p13 p14 p8
   k104 p11 p12 p15
  have k780:c 50 = 0 → c 48 ≠ 1 → c 27 ≠ 1 → c 32 ≠ 2 → c 26 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k375 hu a0
   let p1:=nn (fun hu=>k84 p0 a1 hu)
   let p2:=fun hu=>k353 hu p1
   let p3:=nn (fun hu=>k674 p2 hu)
   let p4:=fun hu=>k210 hu p3
   let p5:=fun hu=>k778 hu a0 a5
   let p6:=fun hu=>k772 hu p4 p5
   let p7:=fun hu=>k764 hu
   let p8:=nn (fun hu=>k53 hu p6 p7)
   let p9:=fun hu=>k288 hu a0
   let p10:=fun hu=>k92 a0 hu
   let p11:=nn (fun hu=>k433 p9 p10 hu a4 a1)
   let p12:=fun hu=>k142 p11 hu
   let p13:=nn (fun hu=>k59 p12 hu a3)
   let p14:=fun hu=>k328 p13 hu
   let p15:=fun hu=>k139 p11 hu
   let p16:=nn (fun hu=>k46 p15 a2 hu)
   let p17:=fun hu=>k296 p16 hu
   let p18:=nn (fun hu=>k104 hu p14 p17)
   k312 p8 p18
  have k781:c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k753 hu
   let p1:=nn (fun hu=>k776 hu a0 a1)
   let p2:=fun hu=>k173 p1 hu
   let p3:=nn (fun hu=>k30 p0 p2 hu)
   let p4:=fun hu=>k17 p1 hu
   let p5:=nn (fun hu=>k779 hu p3 p4 a0)
   let p6:=fun hu=>k379 hu p5
   let p7:=fun hu=>k292 hu p5
   let p8:=fun hu=>k241 p3 hu
   let p9:=fun hu=>k238 p3 hu
   let p10:=fun hu=>k780 hu p6 p7 p8 p9 p4
   let p11:=nn (fun hu=>k90 p10 a0 hu)
   let p12:=fun hu=>k377 hu p11
   let p13:=nn (fun hu=>k775 p5 hu p12 p9 p10)
   let p14:=fun hu=>k212 p13 hu
   let p15:=nn (fun hu=>k685 p5 hu p12)
   let p16:=fun hu=>k297 p15 hu
   k674 p14 p16
  have k782:c 38 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k781 hu a0)
   let p1:=fun hu=>k376 hu p0
   let p2:=fun hu=>k179 hu p0
   let p3:=fun hu=>k770 hu p2 a0
   let p4:=nn (fun hu=>k68 p3 a0 hu)
   let p5:=fun hu=>k281 hu p4
   let p6:=fun hu=>k93 p0 hu
   let p7:=nn (fun hu=>k660 p5 p6 p3 hu p2)
   let p8:=fun hu=>k282 p7 hu
   let p9:=nn (fun hu=>k674 hu p8)
   let p10:=fun hu=>k353 p9 hu
   let p11:=nn (fun hu=>k84 hu p1 p10)
   let p12:=fun hu=>k378 p11 hu
   let p13:=nn (fun hu=>k676 hu p12)
   let p14:=fun hu=>k212 hu p9
   let p15:=fun hu=>k753 hu
   let p16:=fun hu=>k716 hu p15 p13
   let p17:=fun hu=>k91 hu p0
   k775 p13 p14 p10 p16 p17
  have k783:c 38 = 0 → False :=fun a0=>
   let p0:=fun hu=>k69 a0 hu
   k782 p0
  have k784:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k71 hu a0
   k782 p0
  have k785:c 9 = 1 → False :=fun a0=>
   let p0:=fun hu=>k179 a0 hu
   let p1:=fun hu=>k176 a0 hu
   k781 p0 p1
  have k786:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=fun hu=>k280 a0 hu
   k781 p0 p1
  have k787:c 44 = 1 → False :=fun a0=>
   let p0:=fun hu=>k346 hu a0
   k782 p0
  have k788:c 58 = 1 → False :=fun a0=>
   let p0:=fun hu=>k349 hu a0
   k782 p0
  have k789:c 6 = 0 → False :=fun a0=>
   let p0:=fun hu=>k160 a0 hu
   let p1:=nn (fun hu=>k677 p0 hu)
   k788 p1
  have k790:c 54 = 1 → False :=fun a0=>
   let p0:=fun hu=>k753 hu
   let p1:=fun hu=>k720 hu a0
   let p2:=nn (fun hu=>k30 p0 p1 hu)
   let p3:=fun hu=>k786 hu
   let p4:=fun hu=>k789 hu
   let p5:=fun hu=>k379 hu a0
   let p6:=fun hu=>k725 p2 p3 p4 hu p5
   let p7:=fun hu=>k787 hu
   let p8:=fun hu=>k767 hu
   let p9:=fun hu=>k722 hu p7 p8 a0
   let p10:=nn (fun hu=>k685 a0 p9 hu)
   let p11:=fun hu=>k147 hu p10
   let p12:=nn (fun hu=>k6 p6 hu p11)
   let p13:=fun hu=>k143 p12 hu
   let p14:=fun hu=>k241 p2 hu
   let p15:=nn (fun hu=>k59 hu p13 p14)
   let p16:=fun hu=>k174 hu p2
   let p17:=fun hu=>k569 hu p4 p16 p3
   let p18:=fun hu=>k377 p10 hu
   let p19:=fun hu=>k783 hu
   let p20:=fun hu=>k307 hu a0
   let p21:=nn (fun hu=>k50 p9 p20 hu)
   let p22:=fun hu=>k299 p21 hu
   let p23:=nn (fun hu=>k674 p22 hu)
   let p24:=fun hu=>k282 hu p23
   let p25:=fun hu=>k785 hu
   let p26:=nn (fun hu=>k660 hu p18 p19 p24 p25)
   let p27:=fun hu=>k159 hu p26
   let p28:=fun hu=>k764 hu
   let p29:=fun hu=>k101 hu a0
   let p30:=nn (fun hu=>k712 p2 p6 p3 p17 hu p27 p28 p8 p20 p29)
   k327 p15 p30
  have k791:c 54 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k676 hu a0)
   k790 p0
  have k792:c 27 = 0 → False :=fun a0=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=nn (fun hu=>k676 hu p0)
   k790 p1
  have k793:c 48 = 0 → False :=fun a0=>
   let p0:=fun hu=>k378 a0 hu
   let p1:=nn (fun hu=>k676 hu p0)
   k790 p1
  have k794:c 50 ≠ 0 → c 48 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k753 hu
   let p1:=fun hu=>k789 hu
   let p2:=fun hu=>k793 hu
   let p3:=nn (fun hu=>k84 p2 a1 hu)
   let p4:=fun hu=>k377 p3 hu
   let p5:=fun hu=>k783 hu
   let p6:=fun hu=>k353 hu p3
   let p7:=nn (fun hu=>k674 p6 hu)
   let p8:=fun hu=>k282 hu p7
   let p9:=fun hu=>k785 hu
   let p10:=nn (fun hu=>k660 hu p4 p5 p8 p9)
   let p11:=fun hu=>k159 hu p10
   let p12:=nn (fun hu=>k10 p1 hu p11)
   let p13:=fun hu=>k155 p12 hu
   let p14:=fun hu=>k767 hu
   let p15:=nn (fun hu=>k35 hu p13 p14)
   let p16:=fun hu=>k261 p15 hu
   let p17:=fun hu=>k764 hu
   let p18:=nn (fun hu=>k53 p16 hu p17)
   let p19:=fun hu=>k313 p18 hu
   let p20:=nn (fun hu=>k791 hu)
   let p21:=fun hu=>k567 hu a0 a2 a1
   let p22:=nn (fun hu=>k425 p20 p21 a1 hu)
   let p23:=fun hu=>k296 p22 hu
   let p24:=nn (fun hu=>k104 hu p19 p23)
   let p25:=fun hu=>k336 hu p24
   let p26:=fun hu=>k765 hu
   let p27:=nn (fun hu=>k63 p25 hu p26)
   let p28:=fun hu=>k243 hu p27
   let p29:=fun hu=>k327 hu p24
   let p30:=fun hu=>k147 hu p3
   let p31:=nn (fun hu=>k6 p21 hu p30)
   let p32:=fun hu=>k143 p31 hu
   let p33:=nn (fun hu=>k59 p29 p32 hu)
   let p34:=fun hu=>k241 hu p33
   k30 p0 p28 p34
  have k795:c 50 = 1 → c 26 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k91 hu a0
   let p1:=fun hu=>k376 hu a0
   k794 p0 p1 a1
  have k796:c 26 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k753 hu
   let p1:=fun hu=>k795 hu a0
   let p2:=fun hu=>k787 hu
   let p3:=nn (fun hu=>k90 hu p1 a1)
   let p4:=fun hu=>k285 hu p3
   let p5:=fun hu=>k784 hu
   let p6:=fun hu=>k414 hu p1 p2 p4 p5
   let p7:=nn (fun hu=>k30 p0 hu p6)
   let p8:=fun hu=>k288 hu p3
   let p9:=nn (fun hu=>k44 p8 hu a0)
   k237 p7 p9
  have k797:c 56 = 2 → c 26 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k753 hu
   let p1:=fun hu=>k238 hu a1
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k792 hu
   let p4:=fun hu=>k296 hu a0
   let p5:=nn (fun hu=>k46 p3 hu p4)
   let p6:=fun hu=>k140 hu p5
   let p7:=fun hu=>k45 hu a1
   let p8:=fun hu=>k329 hu a0
   k410 p2 p6 p7 p8
  have k798:c 50 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k789 hu
   let p1:=fun hu=>k753 hu
   let p2:=nn (fun hu=>k796 hu a0)
   let p3:=fun hu=>k238 hu p2
   let p4:=nn (fun hu=>k30 p1 hu p3)
   let p5:=fun hu=>k243 p4 hu
   let p6:=fun hu=>k765 hu
   let p7:=nn (fun hu=>k63 hu p5 p6)
   let p8:=fun hu=>k336 p7 hu
   let p9:=fun hu=>k797 hu p2
   let p10:=nn (fun hu=>k104 p8 hu p9)
   let p11:=fun hu=>k313 hu p10
   let p12:=fun hu=>k764 hu
   let p13:=nn (fun hu=>k53 hu p11 p12)
   let p14:=fun hu=>k261 hu p13
   let p15:=fun hu=>k767 hu
   let p16:=nn (fun hu=>k35 p14 hu p15)
   let p17:=fun hu=>k155 hu p16
   let p18:=nn (fun hu=>k10 p0 p17 hu)
   let p19:=fun hu=>k159 p18 hu
   let p20:=fun hu=>k783 hu
   let p21:=fun hu=>k785 hu
   let p22:=nn (fun hu=>k660 p19 a0 p20 hu p21)
   let p23:=fun hu=>k282 p22 hu
   let p24:=nn (fun hu=>k674 hu p23)
   let p25:=fun hu=>k626 hu p21 p20 p19
   let p26:=fun hu=>k784 hu
   let p27:=fun hu=>k786 hu
   let p28:=fun hu=>k790 hu
   let p29:=fun hu=>k792 hu
   let p30:=nn (fun hu=>k451 p25 hu p26 p27 p28 p29 p5 p9)
   k353 p24 p30
  have k799:c 50 = 1 → False :=fun a0=>
   let p0:=fun hu=>k93 a0 hu
   k798 p0
  have k800:c 26 = 2 → False :=fun a0=>
   let p0:=fun hu=>k290 a0 hu
   k798 p0
  have k801:False :=
   let p0:=nn (fun hu=>k798 hu)
   let p1:=fun hu=>k790 hu
   let p2:=fun hu=>k800 hu
   let p3:=fun hu=>k799 hu
   k777 p0 p1 p2 p3
  exact k801
