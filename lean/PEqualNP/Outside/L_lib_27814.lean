import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27814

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

end PEqualNP.Outside.L_lib_27814

open PEqualNP.Outside.L_lib_27814 in
theorem PEqualNP.Outside.L_lib_27814 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 34), (0, 39), (0, 56), (1, 4), (1, 42), (1, 45), (1, 53), (2, 17), (2, 22), (2, 33), (3, 24), (3, 37), (3, 50), (4, 26), (4, 28), (4, 40), (5, 7), (5, 29), (5, 30), (5, 42), (6, 30), (6, 36), (6, 42), (6, 53), (7, 27), (7, 44), (8, 13), (8, 17), (8, 43), (8, 52), (9, 18), (9, 21), (9, 25), (9, 35), (10, 15), (10, 20), (10, 50), (11, 17), (11, 18), (11, 21), (11, 52), (12, 13), (12, 38), (12, 46), (12, 56), (13, 47), (13, 55), (14, 37), (14, 50), (14, 54), (15, 32), (15, 34), (15, 51), (16, 27), (16, 36), (16, 53), (17, 48), (18, 26), (18, 30), (18, 36), (18, 39), (19, 27), (19, 33), (19, 44), (20, 34), (20, 38), (20, 56), (21, 37), (21, 54), (22, 34), (22, 48), (22, 51), (23, 47), (23, 50), (23, 54), (24, 32), (24, 35), (24, 51), (25, 39), (25, 41), (25, 43), (26, 45), (26, 49), (27, 28), (27, 29), (27, 31), (27, 40), (28, 53), (29, 49), (30, 49), (31, 33), (31, 36), (32, 50), (33, 45), (35, 37), (35, 41), (38, 50), (39, 55), (40, 49), (41, 48), (41, 51), (42, 44), (43, 48), (43, 55), (44, 45), (46, 47), (46, 50), (47, 52), (52, 54), (55, 56)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 9) (col0 18) (col0 n)
  have h : ∀ e ∈ [(0, 2), (0, 34), (0, 39), (0, 56), (1, 4), (1, 42), (1, 45), (1, 53), (2, 17), (2, 22), (2, 33), (3, 24), (3, 37), (3, 50), (4, 26), (4, 28), (4, 40), (5, 7), (5, 29), (5, 30), (5, 42), (6, 30), (6, 36), (6, 42), (6, 53), (7, 27), (7, 44), (8, 13), (8, 17), (8, 43), (8, 52), (9, 18), (9, 21), (9, 25), (9, 35), (10, 15), (10, 20), (10, 50), (11, 17), (11, 18), (11, 21), (11, 52), (12, 13), (12, 38), (12, 46), (12, 56), (13, 47), (13, 55), (14, 37), (14, 50), (14, 54), (15, 32), (15, 34), (15, 51), (16, 27), (16, 36), (16, 53), (17, 48), (18, 26), (18, 30), (18, 36), (18, 39), (19, 27), (19, 33), (19, 44), (20, 34), (20, 38), (20, 56), (21, 37), (21, 54), (22, 34), (22, 48), (22, 51), (23, 47), (23, 50), (23, 54), (24, 32), (24, 35), (24, 51), (25, 39), (25, 41), (25, 43), (26, 45), (26, 49), (27, 28), (27, 29), (27, 31), (27, 40), (28, 53), (29, 49), (30, 49), (31, 33), (31, 36), (32, 50), (33, 45), (35, 37), (35, 41), (38, 50), (39, 55), (40, 49), (41, 48), (41, 51), (42, 44), (43, 48), (43, 55), (44, 45), (46, 47), (46, 50), (47, 52), (52, 54), (55, 56)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 9) (col0 18) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 9 = 0 := perm_left (col0 9) (col0 18)
  have cv0 : c 18 = 1 := perm_right (col0 9) (col0 18) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e110 := (peel h).1
  have k0 : c 9 ≠ 0 → False := fun h => h cu0
  have k1 : c 18 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k9 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k10 : c 6 = 0 → c 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k11 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k12 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k15 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k16 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k17 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k18 : c 13 = 1 → c 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k19 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k20 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k21 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k22 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k23 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k24 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k25 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k26 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k27 : c 20 = 1 → c 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k28 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k29 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k30 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k31 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k32 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k33 : c 24 = 1 → c 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k34 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k35 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k36 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k37 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k38 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k39 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k40 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k41 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k42 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k43 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k44 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k45 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k46 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k47 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k48 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k49 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k50 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k51 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k52 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k53 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k54 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k56 : c 43 = 1 → c 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k58 : c 44 = 0 → c 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k59 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k60 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k61 : c 46 = 1 → c 46 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k62 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k63 : c 47 = 0 → c 47 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k64 : c 47 = 0 → c 47 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k65 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k66 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k67 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k68 : c 50 = 1 → c 50 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k69 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k70 : c 51 = 0 → c 51 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k71 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k72 : c 52 = 1 → c 52 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k73 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k74 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k75 : c 54 = 1 → c 54 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k76 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k77 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k78 : c 24 = 0 → c 51 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k79 : c 24 = 1 → c 51 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k80 : c 24 = 2 → c 51 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k81 : c 6 = 0 → c 53 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k82 : c 6 = 1 → c 53 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k83 : c 6 = 2 → c 53 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k84 : c 10 = 0 → c 20 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k85 : c 10 = 1 → c 20 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k86 : c 10 = 2 → c 20 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k87 : c 11 = 0 → c 52 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k88 : c 11 = 2 → c 52 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k89 : c 11 = 1 → c 18 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k90 : c 24 = 1 → c 35 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k91 : c 24 = 2 → c 35 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k92 : c 12 = 0 → c 46 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k93 : c 12 = 1 → c 46 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k94 : c 12 = 2 → c 46 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k95 : c 8 = 0 → c 43 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k96 : c 8 = 1 → c 43 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k97 : c 8 = 2 → c 43 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k98 : c 15 = 0 → c 51 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k99 : c 15 = 1 → c 51 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k100 : c 15 = 2 → c 51 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k101 : c 6 = 0 → c 30 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k102 : c 6 = 2 → c 30 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k103 : c 42 = 0 → c 44 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k104 : c 42 = 1 → c 44 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k105 : c 42 = 2 → c 44 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k106 : c 20 = 0 → c 38 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k107 : c 20 = 1 → c 38 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k108 : c 20 = 2 → c 38 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k109 : c 13 = 0 → c 55 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k110 : c 13 = 1 → c 55 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k111 : c 13 = 2 → c 55 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k112 : c 21 = 1 → c 54 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k113 : c 21 = 2 → c 54 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k114 : c 27 = 0 → c 29 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k115 : c 27 = 2 → c 29 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k116 : c 3 = 1 → c 50 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k117 : c 3 = 2 → c 50 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k118 : c 19 = 0 → c 44 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k119 : c 19 = 1 → c 44 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k120 : c 19 = 2 → c 44 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k121 : c 25 = 1 → c 43 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k122 : c 25 = 2 → c 43 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k123 : c 1 = 0 → c 42 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k124 : c 1 = 1 → c 42 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k125 : c 1 = 2 → c 42 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k126 : c 7 = 0 → c 44 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k127 : c 7 = 1 → c 44 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k128 : c 7 = 2 → c 44 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k129 : c 7 = 0 → c 27 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k130 : c 7 = 1 → c 27 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k131 : c 7 = 2 → c 27 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k132 : c 6 = 0 → c 36 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k133 : c 6 = 2 → c 36 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k134 : c 1 = 0 → c 4 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k135 : c 1 = 1 → c 4 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k136 : c 1 = 2 → c 4 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k137 : c 31 = 0 → c 36 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k138 : c 31 = 2 → c 36 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k139 : c 8 = 0 → c 13 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k140 : c 8 = 1 → c 13 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k141 : c 8 = 2 → c 13 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k142 : c 55 = 0 → c 56 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k143 : c 55 = 1 → c 56 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k144 : c 55 = 2 → c 56 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k145 : c 10 = 0 → c 15 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k146 : c 10 = 1 → c 15 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k147 : c 10 = 2 → c 15 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k148 : c 8 = 0 → c 52 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k149 : c 8 = 1 → c 52 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k150 : c 8 = 2 → c 52 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k151 : c 0 = 0 → c 39 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k152 : c 0 = 2 → c 39 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k153 : c 46 = 0 → c 50 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k154 : c 46 = 1 → c 50 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k155 : c 46 = 2 → c 50 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k156 : c 32 = 0 → c 50 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k157 : c 32 = 1 → c 50 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k158 : c 32 = 2 → c 50 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k159 : c 12 = 0 → c 13 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k160 : c 12 = 1 → c 13 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k161 : c 12 = 2 → c 13 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k162 : c 0 = 0 → c 56 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k163 : c 0 = 1 → c 56 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k164 : c 0 = 2 → c 56 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k165 : c 4 = 0 → c 28 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k166 : c 4 = 1 → c 28 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k167 : c 4 = 2 → c 28 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k168 : c 40 = 0 → c 49 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k169 : c 40 = 1 → c 49 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k170 : c 40 = 2 → c 49 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k171 : c 12 = 0 → c 56 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k172 : c 12 = 1 → c 56 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k173 : c 12 = 2 → c 56 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k174 : c 1 = 0 → c 53 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k175 : c 1 = 1 → c 53 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k176 : c 1 = 2 → c 53 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k177 : c 23 = 0 → c 47 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k178 : c 23 = 1 → c 47 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k179 : c 23 = 2 → c 47 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k180 : c 43 = 0 → c 55 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k181 : c 43 = 1 → c 55 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k182 : c 43 = 2 → c 55 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k183 : c 31 = 0 → c 33 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k184 : c 31 = 2 → c 33 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k185 : c 18 = 1 → c 36 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k186 : c 30 = 0 → c 49 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k187 : c 30 = 2 → c 49 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k188 : c 41 = 0 → c 48 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k189 : c 41 = 1 → c 48 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k190 : c 41 = 2 → c 48 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k191 : c 35 = 1 → c 41 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k192 : c 35 = 2 → c 41 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k193 : c 2 = 1 → c 33 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k194 : c 6 = 0 → c 42 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k195 : c 6 = 1 → c 42 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k196 : c 6 = 2 → c 42 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k197 : c 2 = 0 → c 22 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k198 : c 2 = 1 → c 22 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k199 : c 2 = 2 → c 22 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k200 : c 3 = 0 → c 37 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k201 : c 3 = 1 → c 37 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k202 : c 3 = 2 → c 37 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k203 : c 11 = 0 → c 17 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k204 : c 11 = 2 → c 17 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k205 : c 26 = 0 → c 49 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k206 : c 26 = 2 → c 49 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k207 : c 15 = 0 → c 34 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k208 : c 15 = 1 → c 34 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k209 : c 15 = 2 → c 34 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k210 : c 27 = 1 → c 31 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k211 : c 11 = 2 → c 21 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k212 : c 28 = 0 → c 53 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k213 : c 28 = 1 → c 53 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k214 : c 28 = 2 → c 53 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k215 : c 17 = 0 → c 48 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k216 : c 17 = 1 → c 48 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k217 : c 17 = 2 → c 48 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k218 : c 29 = 0 → c 49 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k219 : c 29 = 1 → c 49 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k220 : c 29 = 2 → c 49 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k221 : c 25 = 2 → c 39 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k222 : c 23 = 0 → c 54 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k223 : c 23 = 1 → c 54 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k224 : c 23 = 2 → c 54 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k225 : c 4 = 0 → c 40 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k226 : c 4 = 1 → c 40 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k227 : c 4 = 2 → c 40 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k228 : c 19 = 0 → c 27 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k229 : c 19 = 1 → c 27 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k230 : c 19 = 2 → c 27 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k231 : c 16 = 0 → c 53 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k232 : c 16 = 1 → c 53 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k233 : c 16 = 2 → c 53 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k234 : c 33 = 0 → c 45 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k235 : c 33 = 2 → c 45 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k236 : c 18 = 1 → c 39 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k237 : c 0 = 0 → c 2 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k238 : c 0 = 2 → c 2 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k239 : c 47 = 0 → c 52 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k240 : c 47 = 1 → c 52 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k241 : c 47 = 2 → c 52 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k242 : c 27 = 0 → c 28 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k243 : c 27 = 1 → c 28 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k244 : c 27 = 2 → c 28 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k245 : c 16 = 0 → c 36 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k246 : c 16 = 2 → c 36 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k247 : c 10 = 0 → c 50 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k248 : c 10 = 1 → c 50 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k249 : c 10 = 2 → c 50 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k250 : c 22 = 0 → c 51 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k251 : c 22 = 1 → c 51 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k252 : c 22 = 2 → c 51 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k253 : c 12 = 0 → c 38 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k254 : c 12 = 1 → c 38 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k255 : c 12 = 2 → c 38 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k256 : c 9 = 0 → c 35 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k257 : c 41 = 0 → c 51 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k258 : c 41 = 1 → c 51 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k259 : c 41 = 2 → c 51 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k260 : c 27 = 0 → c 40 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k261 : c 27 = 1 → c 40 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k262 : c 27 = 2 → c 40 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k263 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k264 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k265 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k266 : c 22 = 0 → c 34 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k267 : c 22 = 1 → c 34 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k268 : c 22 = 2 → c 34 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k269 : c 9 = 0 → c 21 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k270 : c 20 = 0 → c 56 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k271 : c 20 = 1 → c 56 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k272 : c 20 = 2 → c 56 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k273 : c 18 = 1 → c 30 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k274 : c 52 = 0 → c 54 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k275 : c 52 = 1 → c 54 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k276 : c 52 = 2 → c 54 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k277 : c 14 = 0 → c 37 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k278 : c 14 = 1 → c 37 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k279 : c 14 = 2 → c 37 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k280 : c 14 = 1 → c 50 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k281 : c 14 = 2 → c 50 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k282 : c 2 = 0 → c 17 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k283 : c 2 = 2 → c 17 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k284 : c 24 = 0 → c 32 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k285 : c 24 = 1 → c 32 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k286 : c 24 = 2 → c 32 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k287 : c 38 = 0 → c 50 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k288 : c 38 = 1 → c 50 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k289 : c 38 = 2 → c 50 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k290 : c 5 = 0 → c 42 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k291 : c 5 = 1 → c 42 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k292 : c 5 = 2 → c 42 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k293 : c 25 = 1 → c 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k294 : c 25 = 2 → c 41 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k295 : c 5 = 0 → c 30 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k296 : c 5 = 2 → c 30 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k297 : c 4 = 0 → c 26 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k298 : c 4 = 2 → c 26 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k299 : c 1 = 0 → c 45 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k300 : c 1 = 1 → c 45 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k301 : c 1 = 2 → c 45 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k302 : c 3 = 0 → c 24 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k303 : c 3 = 1 → c 24 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k304 : c 3 = 2 → c 24 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k305 : c 19 = 0 → c 33 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k306 : c 19 = 2 → c 33 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k307 : c 20 = 0 → c 34 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k308 : c 20 = 1 → c 34 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k309 : c 20 = 2 → c 34 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k310 : c 44 = 0 → c 45 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k311 : c 44 = 1 → c 45 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k312 : c 44 = 2 → c 45 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k313 : c 8 = 0 → c 17 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k314 : c 8 = 1 → c 17 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k315 : c 8 = 2 → c 17 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k316 : c 13 = 0 → c 47 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k317 : c 13 = 1 → c 47 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k318 : c 13 = 2 → c 47 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k319 : c 15 = 0 → c 32 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k320 : c 15 = 1 → c 32 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k321 : c 15 = 2 → c 32 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k322 : c 39 = 0 → c 55 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k323 : c 39 = 2 → c 55 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k324 : c 16 = 0 → c 27 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k325 : c 16 = 1 → c 27 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k326 : c 16 = 2 → c 27 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k327 : c 23 = 0 → c 50 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k328 : c 23 = 1 → c 50 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k329 : c 23 = 2 → c 50 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k330 : c 43 = 0 → c 48 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k331 : c 43 = 1 → c 48 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k332 : c 43 = 2 → c 48 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k333 : c 46 = 0 → c 47 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k334 : c 46 = 1 → c 47 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k335 : c 46 = 2 → c 47 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k336 : c 21 = 1 → c 37 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k337 : c 21 = 2 → c 37 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k338 : c 22 = 0 → c 48 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k339 : c 22 = 1 → c 48 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k340 : c 22 = 2 → c 48 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k341 : c 35 = 1 → c 37 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k342 : c 35 = 2 → c 37 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k343 : c 5 = 0 → c 7 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k344 : c 5 = 1 → c 7 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k345 : c 5 = 2 → c 7 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k346 : c 9 = 0 → c 25 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k347 : c 5 = 0 → c 29 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k348 : c 5 = 1 → c 29 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k349 : c 5 = 2 → c 29 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k350 : c 18 = 1 → c 26 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k351 : c 26 = 0 → c 45 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k352 : c 26 = 2 → c 45 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k353 : c 14 = 0 → c 54 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k354 : c 14 = 1 → c 54 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k355 : c 14 = 2 → c 54 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k356:c 11 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k89 a0 p0
  have k357:c 36 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k185 p0 a0
  have k358:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k236 p0 a0
  have k359:c 35 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k256 p0 a0
  have k360:c 21 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k269 p0 a0
  have k361:c 30 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k273 p0 a0
  have k362:c 25 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k346 p0 a0
  have k363:c 26 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k350 p0 a0
  have k364:c 24 = 1 → c 3 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k303 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a1)
   let p2:=fun hu=>k200 p1 hu
   let p3:=fun hu=>k359 hu
   let p4:=fun hu=>k90 a0 hu
   let p5:=nn (fun hu=>k45 p3 p4 hu)
   let p6:=fun hu=>k342 p5 hu
   k47 p2 a2 p6
  have k365:c 27 = 1 → c 31 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k325 hu a0
   let p1:=nn (fun hu=>k22 hu p0 a2)
   let p2:=fun hu=>k245 p1 hu
   let p3:=fun hu=>k357 hu
   let p4:=fun hu=>k210 a0 hu
   let p5:=nn (fun hu=>k41 a1 p4 hu)
   let p6:=fun hu=>k138 p5 hu
   k46 p2 p3 p6
  have k366:c 44 = 1 → c 27 ≠ 1 → c 19 ≠ 0 → c 49 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k187 hu a3
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k295 hu p2
   let p4:=fun hu=>k119 hu a0
   let p5:=nn (fun hu=>k24 a2 p4 hu)
   let p6:=fun hu=>k230 p5 hu
   let p7:=nn (fun hu=>k36 hu a1 p6)
   let p8:=fun hu=>k114 p7 hu
   let p9:=fun hu=>k220 hu a3
   let p10:=nn (fun hu=>k39 p8 hu p9)
   let p11:=fun hu=>k348 hu p10
   let p12:=fun hu=>k129 hu p7
   let p13:=fun hu=>k127 hu a0
   let p14:=nn (fun hu=>k11 p12 p13 hu)
   let p15:=fun hu=>k345 hu p14
   k8 p3 p11 p15
  have k367:c 45 = 2 → c 42 ≠ 1 → c 49 = 2 → c 33 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k187 hu a2
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k295 hu p2
   let p4:=fun hu=>k235 hu a0
   let p5:=nn (fun hu=>k43 hu a3 p4)
   let p6:=fun hu=>k183 hu p5
   let p7:=fun hu=>k365 hu p6 a4
   let p8:=fun hu=>k305 hu p5
   let p9:=fun hu=>k366 hu p7 p8 a2
   let p10:=fun hu=>k312 hu a0
   let p11:=nn (fun hu=>k57 hu p9 p10)
   let p12:=fun hu=>k103 hu p11
   let p13:=nn (fun hu=>k53 p12 a1 hu)
   let p14:=fun hu=>k292 hu p13
   let p15:=nn (fun hu=>k8 p3 hu p14)
   let p16:=fun hu=>k348 p15 hu
   let p17:=fun hu=>k220 hu a2
   let p18:=nn (fun hu=>k39 hu p16 p17)
   let p19:=fun hu=>k114 hu p18
   let p20:=fun hu=>k126 hu p11
   let p21:=fun hu=>k344 p15 hu
   let p22:=nn (fun hu=>k11 p20 p21 hu)
   let p23:=fun hu=>k131 p22 hu
   k36 p19 p7 p23
  have k368:c 49 = 2 → c 33 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k187 hu a0
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k295 hu p2
   let p4:=fun hu=>k363 hu
   let p5:=fun hu=>k206 hu a0
   let p6:=nn (fun hu=>k35 hu p4 p5)
   let p7:=fun hu=>k351 p6 hu
   let p8:=fun hu=>k101 hu p2
   let p9:=fun hu=>k83 hu a2
   let p10:=nn (fun hu=>k9 p8 hu p9)
   let p11:=fun hu=>k195 p10 hu
   let p12:=fun hu=>k233 hu a2
   let p13:=fun hu=>k367 hu p11 a0 a1 p12
   let p14:=nn (fun hu=>k59 p7 hu p13)
   let p15:=fun hu=>k300 hu p14
   let p16:=fun hu=>k176 hu a2
   let p17:=nn (fun hu=>k3 hu p15 p16)
   let p18:=fun hu=>k123 p17 hu
   let p19:=nn (fun hu=>k53 p18 p11 hu)
   let p20:=fun hu=>k292 hu p19
   let p21:=nn (fun hu=>k8 p3 hu p20)
   let p22:=fun hu=>k348 p21 hu
   let p23:=fun hu=>k220 hu a0
   let p24:=nn (fun hu=>k39 hu p22 p23)
   let p25:=fun hu=>k114 hu p24
   let p26:=fun hu=>k311 hu p14
   let p27:=fun hu=>k105 p19 hu
   let p28:=nn (fun hu=>k57 hu p26 p27)
   let p29:=fun hu=>k126 hu p28
   let p30:=fun hu=>k344 p21 hu
   let p31:=nn (fun hu=>k11 p29 p30 hu)
   let p32:=fun hu=>k131 p31 hu
   let p33:=nn (fun hu=>k36 p25 hu p32)
   let p34:=nn (fun hu=>k365 p33 hu p12)
   let p35:=fun hu=>k183 p34 hu
   let p36:=fun hu=>k118 hu p28
   let p37:=fun hu=>k229 hu p33
   let p38:=nn (fun hu=>k24 p36 p37 hu)
   let p39:=fun hu=>k306 p38 hu
   k43 p35 a1 p39
  have k369:c 1 = 1 → c 4 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a2)
   let p2:=fun hu=>k351 hu p1
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k135 a0 hu
   let p5:=nn (fun hu=>k7 a1 p4 hu)
   let p6:=fun hu=>k298 p5 hu
   k35 p2 p3 p6
  have k370:c 44 = 2 → c 42 ≠ 0 → c 7 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k105 hu a0
   let p1:=nn (fun hu=>k53 a1 hu p0)
   let p2:=fun hu=>k195 hu p1
   let p3:=nn (fun hu=>k9 hu p2 a3)
   let p4:=fun hu=>k101 p3 hu
   let p5:=fun hu=>k361 hu
   let p6:=fun hu=>k128 hu a0
   let p7:=nn (fun hu=>k11 hu a2 p6)
   let p8:=fun hu=>k343 hu p7
   let p9:=fun hu=>k291 hu p1
   let p10:=nn (fun hu=>k8 p8 p9 hu)
   let p11:=fun hu=>k296 p10 hu
   k40 p4 p5 p11
  have k371:c 27 = 1 → c 33 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k229 hu a0
   let p1:=fun hu=>k306 hu a1
   let p2:=nn (fun hu=>k24 hu p0 p1)
   let p3:=fun hu=>k118 p2 hu
   let p4:=fun hu=>k243 a0 hu
   let p5:=fun hu=>k214 hu a2
   let p6:=nn (fun hu=>k38 hu p4 p5)
   let p7:=fun hu=>k165 hu p6
   let p8:=fun hu=>k235 a1 hu
   let p9:=fun hu=>k369 hu p7 p8
   let p10:=fun hu=>k176 hu a2
   let p11:=nn (fun hu=>k3 hu p9 p10)
   let p12:=fun hu=>k123 p11 hu
   let p13:=fun hu=>k130 hu a0
   let p14:=fun hu=>k83 hu a2
   let p15:=fun hu=>k370 hu p12 p13 p14
   let p16:=nn (fun hu=>k57 p3 hu p15)
   let p17:=fun hu=>k299 p11 hu
   let p18:=nn (fun hu=>k59 p17 hu p8)
   k311 p16 p18
  have k372:c 7 ≠ 1 → c 44 ≠ 1 → c 42 ≠ 0 → c 7 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k11 hu a0 a3)
   let p1:=fun hu=>k126 p0 hu
   let p2:=fun hu=>k370 hu a2 a0 a4
   k57 p1 a1 p2
  have k373:c 5 = 2 → c 42 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k296 a0 hu
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k101 hu p2
   let p4:=fun hu=>k292 a0 hu
   let p5:=nn (fun hu=>k53 a1 hu p4)
   let p6:=fun hu=>k195 hu p5
   k9 p3 p6 a2
  have k374:c 1 = 0 → c 27 = 2 → c 45 ≠ 2 → c 49 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k134 a0 hu
   let p1:=fun hu=>k299 a0 hu
   let p2:=nn (fun hu=>k59 p1 hu a2)
   let p3:=fun hu=>k311 hu p2
   let p4:=fun hu=>k123 a0 hu
   let p5:=fun hu=>k131 hu a1
   let p6:=nn (fun hu=>k372 hu p3 p4 p5 a4)
   let p7:=fun hu=>k344 hu p6
   let p8:=fun hu=>k373 hu p4 a4
   let p9:=nn (fun hu=>k8 hu p7 p8)
   let p10:=fun hu=>k347 p9 hu
   let p11:=fun hu=>k115 a1 hu
   let p12:=nn (fun hu=>k39 p10 hu p11)
   let p13:=fun hu=>k219 p12 hu
   let p14:=nn (fun hu=>k66 hu p13 a3)
   let p15:=fun hu=>k168 hu p14
   let p16:=fun hu=>k262 a1 hu
   let p17:=nn (fun hu=>k51 p15 hu p16)
   let p18:=fun hu=>k226 hu p17
   let p19:=fun hu=>k205 hu p14
   let p20:=fun hu=>k363 hu
   let p21:=nn (fun hu=>k35 p19 p20 hu)
   let p22:=fun hu=>k298 hu p21
   k7 p0 p18 p22
  have k375:c 27 = 2 → c 45 ≠ 2 → c 49 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k83 hu a3
   let p1:=fun hu=>k374 hu a0 a1 a2 p0
   let p2:=fun hu=>k176 hu a3
   let p3:=nn (fun hu=>k3 p1 hu p2)
   let p4:=fun hu=>k300 p3 hu
   let p5:=nn (fun hu=>k59 hu p4 a1)
   let p6:=fun hu=>k310 hu p5
   let p7:=nn (fun hu=>k369 p3 hu a1)
   let p8:=fun hu=>k225 p7 hu
   let p9:=fun hu=>k262 a0 hu
   let p10:=nn (fun hu=>k51 p8 hu p9)
   let p11:=fun hu=>k169 p10 hu
   let p12:=nn (fun hu=>k66 hu p11 a2)
   let p13:=fun hu=>k218 hu p12
   let p14:=fun hu=>k115 a0 hu
   let p15:=nn (fun hu=>k39 p13 hu p14)
   let p16:=fun hu=>k348 hu p15
   let p17:=fun hu=>k186 hu p12
   let p18:=fun hu=>k361 hu
   let p19:=nn (fun hu=>k40 p17 p18 hu)
   let p20:=fun hu=>k296 hu p19
   let p21:=nn (fun hu=>k8 hu p16 p20)
   let p22:=fun hu=>k343 p21 hu
   let p23:=fun hu=>k131 hu a0
   let p24:=nn (fun hu=>k11 p22 hu p23)
   let p25:=fun hu=>k127 p24 hu
   let p26:=fun hu=>k290 p21 hu
   let p27:=fun hu=>k124 p3 hu
   let p28:=nn (fun hu=>k53 p26 p27 hu)
   let p29:=fun hu=>k105 p28 hu
   k57 p6 p25 p29
  have k376:c 5 = 2 → c 29 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k296 a0 hu
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k186 p2 hu
   let p4:=fun hu=>k349 a0 hu
   let p5:=nn (fun hu=>k39 a1 hu p4)
   let p6:=fun hu=>k219 p5 hu
   k66 p3 p6 a2
  have k377:c 1 = 1 → c 42 ≠ 0 → c 44 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a3)
   let p2:=fun hu=>k310 hu p1
   let p3:=fun hu=>k124 a0 hu
   let p4:=nn (fun hu=>k53 a1 p3 hu)
   let p5:=fun hu=>k105 p4 hu
   k57 p2 a2 p5
  have k378:c 4 = 2 → c 40 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k298 a0 hu
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k205 p2 hu
   let p4:=fun hu=>k227 a0 hu
   let p5:=nn (fun hu=>k51 a1 hu p4)
   let p6:=fun hu=>k169 p5 hu
   k66 p3 p6 a2
  have k379:c 33 = 2 → c 49 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k371 hu a0 a2
   let p1:=fun hu=>k235 a0 hu
   let p2:=fun hu=>k375 hu p1 a1 a2
   let p3:=nn (fun hu=>k36 hu p0 p2)
   let p4:=fun hu=>k129 hu p3
   let p5:=fun hu=>k242 p3 hu
   let p6:=fun hu=>k214 hu a2
   let p7:=nn (fun hu=>k38 p5 hu p6)
   let p8:=fun hu=>k166 hu p7
   let p9:=fun hu=>k260 p3 hu
   let p10:=fun hu=>k378 hu p9 a1
   let p11:=nn (fun hu=>k7 hu p8 p10)
   let p12:=fun hu=>k134 hu p11
   let p13:=fun hu=>k176 hu a2
   let p14:=nn (fun hu=>k3 p12 hu p13)
   let p15:=fun hu=>k228 hu p3
   let p16:=fun hu=>k306 hu a0
   let p17:=nn (fun hu=>k24 p15 hu p16)
   let p18:=fun hu=>k119 p17 hu
   let p19:=nn (fun hu=>k377 p14 hu p18 p1)
   let p20:=fun hu=>k290 hu p19
   let p21:=fun hu=>k114 p3 hu
   let p22:=fun hu=>k376 hu p21 a1
   let p23:=nn (fun hu=>k8 p20 hu p22)
   let p24:=fun hu=>k344 p23 hu
   let p25:=fun hu=>k103 p19 hu
   let p26:=nn (fun hu=>k57 p25 p18 hu)
   let p27:=fun hu=>k128 hu p26
   k11 p4 p24 p27
  have k380:c 4 = 0 → c 45 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k134 hu a0
   let p1:=nn (fun hu=>k3 p0 hu a2)
   let p2:=fun hu=>k300 p1 hu
   let p3:=fun hu=>k297 a0 hu
   let p4:=fun hu=>k363 hu
   let p5:=nn (fun hu=>k35 p3 p4 hu)
   let p6:=fun hu=>k352 p5 hu
   k59 a1 p2 p6
  have k381:c 4 = 1 → c 33 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k368 hu a1 a2
   let p1:=fun hu=>k379 hu p0 a2
   let p2:=nn (fun hu=>k43 hu a1 p1)
   let p3:=fun hu=>k305 hu p2
   let p4:=fun hu=>k166 a0 hu
   let p5:=fun hu=>k214 hu a2
   let p6:=nn (fun hu=>k38 hu p4 p5)
   let p7:=fun hu=>k242 hu p6
   let p8:=fun hu=>k183 hu p2
   let p9:=fun hu=>k233 hu a2
   let p10:=fun hu=>k365 hu p8 p9
   let p11:=nn (fun hu=>k36 p7 p10 hu)
   let p12:=fun hu=>k230 hu p11
   let p13:=nn (fun hu=>k24 p3 hu p12)
   let p14:=fun hu=>k119 p13 hu
   let p15:=fun hu=>k135 hu a0
   let p16:=fun hu=>k176 hu a2
   let p17:=nn (fun hu=>k3 hu p15 p16)
   let p18:=fun hu=>k123 p17 hu
   let p19:=fun hu=>k131 hu p11
   let p20:=fun hu=>k83 hu a2
   let p21:=nn (fun hu=>k372 hu p14 p18 p19 p20)
   let p22:=fun hu=>k344 hu p21
   let p23:=fun hu=>k373 hu p18 p20
   let p24:=nn (fun hu=>k8 hu p22 p23)
   let p25:=fun hu=>k226 a0 hu
   let p26:=fun hu=>k262 p11 hu
   let p27:=nn (fun hu=>k51 hu p25 p26)
   let p28:=fun hu=>k168 p27 hu
   let p29:=nn (fun hu=>k66 p28 hu p0)
   let p30:=fun hu=>k219 hu p29
   let p31:=fun hu=>k115 p11 hu
   let p32:=nn (fun hu=>k39 hu p30 p31)
   k347 p24 p32
  have k382:c 33 ≠ 1 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k368 hu a0 a1
   let p1:=fun hu=>k379 hu p0 a1
   let p2:=nn (fun hu=>k43 hu a0 p1)
   let p3:=fun hu=>k234 p2 hu
   let p4:=fun hu=>k176 hu a1
   let p5:=fun hu=>k380 hu p3 p4
   let p6:=fun hu=>k381 hu a0 a1
   let p7:=nn (fun hu=>k7 p5 p6 hu)
   let p8:=nn (fun hu=>k378 p7 hu p0)
   let p9:=fun hu=>k168 p8 hu
   let p10:=nn (fun hu=>k66 p9 hu p0)
   let p11:=fun hu=>k219 hu p10
   let p12:=fun hu=>k260 hu p8
   let p13:=fun hu=>k183 hu p2
   let p14:=fun hu=>k233 hu a1
   let p15:=fun hu=>k365 hu p13 p14
   let p16:=nn (fun hu=>k36 p12 p15 hu)
   let p17:=fun hu=>k115 p16 hu
   let p18:=nn (fun hu=>k39 hu p11 p17)
   let p19:=fun hu=>k347 hu p18
   let p20:=fun hu=>k305 hu p2
   let p21:=fun hu=>k230 hu p16
   let p22:=nn (fun hu=>k24 p20 hu p21)
   let p23:=fun hu=>k119 p22 hu
   let p24:=nn (fun hu=>k375 p16 hu p0 a1)
   let p25:=fun hu=>k312 hu p24
   let p26:=nn (fun hu=>k57 hu p23 p25)
   let p27:=fun hu=>k103 hu p26
   let p28:=fun hu=>k83 hu a1
   let p29:=fun hu=>k373 hu p27 p28
   let p30:=nn (fun hu=>k8 p19 hu p29)
   let p31:=fun hu=>k131 hu p16
   let p32:=nn (fun hu=>k372 hu p23 p27 p31 p28)
   k344 p30 p32
  have k383:c 8 = 0 → c 51 = 2 → c 2 ≠ 1 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k95 a0 hu
   let p2:=nn (fun hu=>k55 p1 a3 hu)
   let p3:=fun hu=>k122 hu p2
   let p4:=nn (fun hu=>k34 p0 hu p3)
   let p5:=fun hu=>k293 p4 hu
   let p6:=fun hu=>k259 hu a1
   let p7:=nn (fun hu=>k52 hu p5 p6)
   let p8:=fun hu=>k188 p7 hu
   let p9:=fun hu=>k332 p2 hu
   let p10:=nn (fun hu=>k65 p8 hu p9)
   let p11:=fun hu=>k339 hu p10
   let p12:=fun hu=>k252 hu a1
   let p13:=nn (fun hu=>k29 hu p11 p12)
   let p14:=fun hu=>k197 hu p13
   let p15:=fun hu=>k313 a0 hu
   let p16:=fun hu=>k216 hu p10
   let p17:=nn (fun hu=>k23 p15 p16 hu)
   let p18:=fun hu=>k283 hu p17
   k5 p14 a2 p18
  have k384:c 50 = 2 → c 38 ≠ 1 → c 15 ≠ 2 → c 24 ≠ 2 → c 37 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k289 hu a0
   let p1:=nn (fun hu=>k48 hu a1 p0)
   let p2:=fun hu=>k106 hu p1
   let p3:=nn (fun hu=>k25 p2 hu a5)
   let p4:=fun hu=>k85 hu p3
   let p5:=fun hu=>k249 hu a0
   let p6:=nn (fun hu=>k13 hu p4 p5)
   let p7:=fun hu=>k117 hu a0
   let p8:=fun hu=>k364 hu p7 a4
   let p9:=nn (fun hu=>k32 hu p8 a3)
   let p10:=fun hu=>k284 p9 hu
   let p11:=fun hu=>k158 hu a0
   let p12:=nn (fun hu=>k42 p10 hu p11)
   let p13:=fun hu=>k320 hu p12
   let p14:=nn (fun hu=>k20 hu p13 a2)
   k145 p6 p14
  have k385:c 51 = 2 → c 52 = 1 → c 2 ≠ 1 → c 54 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k110 hu a4
   let p1:=fun hu=>k181 hu a4
   let p2:=fun hu=>k383 hu a0 a2 p1
   let p3:=fun hu=>k149 hu a1
   let p4:=nn (fun hu=>k12 p2 p3 hu)
   let p5:=fun hu=>k141 p4 hu
   let p6:=nn (fun hu=>k17 hu p0 p5)
   let p7:=fun hu=>k159 hu p6
   let p8:=fun hu=>k173 hu a5
   let p9:=nn (fun hu=>k15 p7 hu p8)
   let p10:=fun hu=>k93 p9 hu
   let p11:=fun hu=>k316 p6 hu
   let p12:=fun hu=>k240 hu a1
   let p13:=nn (fun hu=>k62 p11 p12 hu)
   let p14:=fun hu=>k335 hu p13
   let p15:=nn (fun hu=>k60 hu p10 p14)
   let p16:=fun hu=>k153 p15 hu
   let p17:=fun hu=>k254 p9 hu
   let p18:=fun hu=>k100 hu a0
   let p19:=fun hu=>k80 hu a0
   let p20:=fun hu=>k360 hu
   let p21:=fun hu=>k113 hu a3
   let p22:=nn (fun hu=>k28 p20 hu p21)
   let p23:=fun hu=>k336 p22 hu
   let p24:=fun hu=>k272 hu a5
   let p25:=fun hu=>k384 hu p17 p18 p19 p23 p24
   let p26:=nn (fun hu=>k67 p16 hu p25)
   let p27:=fun hu=>k116 hu p26
   let p28:=fun hu=>k280 hu p26
   let p29:=fun hu=>k355 hu a3
   let p30:=nn (fun hu=>k19 hu p28 p29)
   let p31:=fun hu=>k277 p30 hu
   let p32:=nn (fun hu=>k47 p31 p23 hu)
   let p33:=fun hu=>k202 hu p32
   let p34:=nn (fun hu=>k6 hu p27 p33)
   let p35:=fun hu=>k364 hu p33 p23
   let p36:=nn (fun hu=>k32 hu p35 p19)
   k302 p34 p36
  have k386:c 22 = 0 → c 48 ≠ 2 → c 17 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k338 a0 hu
   let p1:=nn (fun hu=>k65 p0 hu a1)
   let p2:=fun hu=>k216 hu p1
   let p3:=fun hu=>k197 hu a0
   let p4:=nn (fun hu=>k5 p3 a3 hu)
   let p5:=fun hu=>k283 p4 hu
   k23 a2 p2 p5
  have k387:c 22 = 2 → c 34 ≠ 0 → c 2 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k199 hu a0
   let p1:=nn (fun hu=>k5 hu a2 p0)
   let p2:=fun hu=>k237 hu p1
   let p3:=fun hu=>k268 a0 hu
   let p4:=nn (fun hu=>k44 a1 hu p3)
   let p5:=fun hu=>k264 hu p4
   k2 p2 p5 a3
  have k388:c 8 = 0 → c 22 = 0 → c 2 ≠ 1 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k95 a0 hu
   let p1:=nn (fun hu=>k55 p0 a3 hu)
   let p2:=fun hu=>k313 a0 hu
   let p3:=nn (fun hu=>k386 a1 hu p2 a2)
   k332 p1 p3
  have k389:c 13 = 0 → c 46 ≠ 0 → c 47 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k159 hu a0
   let p1:=nn (fun hu=>k15 p0 hu a3)
   let p2:=fun hu=>k93 p1 hu
   let p3:=fun hu=>k316 a0 hu
   let p4:=nn (fun hu=>k62 p3 a2 hu)
   let p5:=fun hu=>k335 hu p4
   k60 a1 p2 p5
  have k390:c 50 = 0 → c 51 = 1 → c 52 = 1 → c 2 ≠ 1 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k247 hu a0
   let p1:=fun hu=>k149 hu a2
   let p2:=fun hu=>k153 hu a0
   let p3:=fun hu=>k240 hu a2
   let p4:=fun hu=>k173 hu a5
   let p5:=fun hu=>k389 hu p2 p3 p4
   let p6:=fun hu=>k110 hu a4
   let p7:=nn (fun hu=>k17 p5 p6 hu)
   let p8:=fun hu=>k141 hu p7
   let p9:=nn (fun hu=>k12 hu p1 p8)
   let p10:=fun hu=>k181 hu a4
   let p11:=fun hu=>k388 p9 hu a3 p10
   let p12:=fun hu=>k251 hu a1
   let p13:=nn (fun hu=>k29 p11 p12 hu)
   let p14:=fun hu=>k164 hu a5
   let p15:=nn (fun hu=>k387 p13 hu a3 p14)
   let p16:=fun hu=>k307 hu p15
   let p17:=fun hu=>k272 hu a5
   let p18:=nn (fun hu=>k25 p16 hu p17)
   let p19:=fun hu=>k85 hu p18
   let p20:=fun hu=>k207 hu p15
   let p21:=fun hu=>k99 hu a1
   let p22:=nn (fun hu=>k20 p20 p21 hu)
   let p23:=fun hu=>k147 hu p22
   k13 p0 p19 p23
  have k391:c 24 = 0 → c 50 ≠ 2 → c 52 = 1 → c 2 ≠ 1 → c 54 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k78 a0 hu
   let p1:=fun hu=>k385 hu a2 a3 a4 a5 a6
   let p2:=nn (fun hu=>k69 p0 hu p1)
   let p3:=fun hu=>k390 hu p2 a2 a3 a5 a6
   let p4:=nn (fun hu=>k67 p3 hu a1)
   let p5:=fun hu=>k280 hu p4
   let p6:=fun hu=>k355 hu a4
   let p7:=nn (fun hu=>k19 hu p5 p6)
   let p8:=fun hu=>k277 p7 hu
   let p9:=fun hu=>k360 hu
   let p10:=fun hu=>k113 hu a4
   let p11:=nn (fun hu=>k28 p9 hu p10)
   let p12:=fun hu=>k336 p11 hu
   let p13:=fun hu=>k302 hu a0
   let p14:=fun hu=>k116 hu p4
   let p15:=nn (fun hu=>k6 p13 p14 hu)
   let p16:=fun hu=>k202 p15 hu
   k47 p8 p12 p16
  have k392:c 24 = 1 → c 50 ≠ 2 → c 51 ≠ 2 → c 47 ≠ 1 → c 8 ≠ 1 → c 54 = 2 → c 55 = 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k181 hu a6
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k79 a0 hu
   let p3:=nn (fun hu=>k69 hu p2 a2)
   let p4:=fun hu=>k257 hu p3
   let p5:=fun hu=>k359 hu
   let p6:=fun hu=>k90 a0 hu
   let p7:=nn (fun hu=>k45 p5 p6 hu)
   let p8:=fun hu=>k192 p7 hu
   let p9:=nn (fun hu=>k52 p4 hu p8)
   let p10:=fun hu=>k293 hu p9
   let p11:=nn (fun hu=>k34 p1 p10 hu)
   let p12:=fun hu=>k122 p11 hu
   let p13:=nn (fun hu=>k55 hu p0 p12)
   let p14:=fun hu=>k95 hu p13
   let p15:=nn (fun hu=>k12 p14 a4 hu)
   let p16:=fun hu=>k360 hu
   let p17:=fun hu=>k113 hu a5
   let p18:=nn (fun hu=>k28 p16 hu p17)
   let p19:=fun hu=>k336 p18 hu
   let p20:=fun hu=>k342 p7 hu
   let p21:=nn (fun hu=>k47 hu p19 p20)
   let p22:=fun hu=>k277 hu p21
   let p23:=fun hu=>k355 hu a5
   let p24:=nn (fun hu=>k19 p22 hu p23)
   let p25:=fun hu=>k280 p24 hu
   let p26:=nn (fun hu=>k67 hu p25 a1)
   let p27:=fun hu=>k153 hu p26
   let p28:=fun hu=>k389 hu p27 a3 a7
   let p29:=fun hu=>k110 hu a6
   let p30:=nn (fun hu=>k17 p28 p29 hu)
   k141 p15 p30
  have k393:c 50 = 0 → c 32 ≠ 2 → c 51 ≠ 2 → c 52 = 1 → c 2 ≠ 1 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k390 a0 hu a3 a4 a5 a6
   let p1:=nn (fun hu=>k69 hu p0 a2)
   let p2:=fun hu=>k250 hu p1
   let p3:=fun hu=>k247 hu a0
   let p4:=fun hu=>k98 hu p1
   let p5:=fun hu=>k156 hu a0
   let p6:=nn (fun hu=>k42 p5 hu a1)
   let p7:=fun hu=>k320 hu p6
   let p8:=nn (fun hu=>k20 p4 p7 hu)
   let p9:=fun hu=>k147 hu p8
   let p10:=nn (fun hu=>k13 p3 hu p9)
   let p11:=fun hu=>k85 p10 hu
   let p12:=fun hu=>k272 hu a6
   let p13:=nn (fun hu=>k25 hu p11 p12)
   let p14:=fun hu=>k307 p13 hu
   let p15:=fun hu=>k164 hu a6
   let p16:=fun hu=>k387 hu p14 a4 p15
   let p17:=nn (fun hu=>k29 p2 hu p16)
   let p18:=fun hu=>k209 p8 hu
   let p19:=nn (fun hu=>k44 p14 hu p18)
   k267 p17 p19
  have k394:c 51 = 0 → c 48 ≠ 0 → c 17 ≠ 2 → c 41 ≠ 1 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k257 hu a0
   let p1:=nn (fun hu=>k52 p0 a3 hu)
   let p2:=fun hu=>k190 p1 hu
   let p3:=nn (fun hu=>k65 a1 hu p2)
   let p4:=fun hu=>k216 hu p3
   let p5:=nn (fun hu=>k23 hu p4 a2)
   let p6:=fun hu=>k282 hu p5
   let p7:=fun hu=>k250 hu a0
   let p8:=fun hu=>k339 hu p3
   let p9:=nn (fun hu=>k29 p7 p8 hu)
   let p10:=fun hu=>k199 hu p9
   k5 p6 a4 p10
  have k395:c 50 ≠ 2 → c 52 = 1 → c 2 ≠ 1 → c 54 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k391 hu a0 a1 a2 a3 a4 a5
   let p1:=fun hu=>k385 hu a1 a2 a3 a4 a5
   let p2:=fun hu=>k240 hu a1
   let p3:=fun hu=>k149 hu a1
   let p4:=fun hu=>k173 hu a5
   let p5:=fun hu=>k392 hu a0 p1 p2 p3 a3 a4 p4
   let p6:=nn (fun hu=>k32 p0 p5 hu)
   let p7:=fun hu=>k286 p6 hu
   let p8:=fun hu=>k393 hu p7 p1 a1 a2 a4 a5
   let p9:=nn (fun hu=>k67 p8 hu a0)
   let p10:=fun hu=>k248 hu p9
   let p11:=fun hu=>k157 hu p9
   let p12:=nn (fun hu=>k42 hu p11 p7)
   let p13:=fun hu=>k319 hu p12
   let p14:=fun hu=>k181 hu a4
   let p15:=fun hu=>k110 hu a4
   let p16:=fun hu=>k328 hu p9
   let p17:=fun hu=>k224 hu a3
   let p18:=nn (fun hu=>k31 hu p16 p17)
   let p19:=fun hu=>k177 p18 hu
   let p20:=nn (fun hu=>k62 p19 p2 hu)
   let p21:=fun hu=>k318 hu p20
   let p22:=nn (fun hu=>k17 hu p15 p21)
   let p23:=fun hu=>k139 hu p22
   let p24:=nn (fun hu=>k12 p23 p3 hu)
   let p25:=fun hu=>k97 p24 hu
   let p26:=nn (fun hu=>k55 hu p14 p25)
   let p27:=fun hu=>k330 p26 hu
   let p28:=fun hu=>k315 p24 hu
   let p29:=fun hu=>k359 hu
   let p30:=fun hu=>k91 p6 hu
   let p31:=nn (fun hu=>k45 p29 hu p30)
   let p32:=fun hu=>k191 p31 hu
   let p33:=fun hu=>k394 hu p27 p28 p32 a2
   let p34:=nn (fun hu=>k69 p33 hu p1)
   let p35:=fun hu=>k99 hu p34
   let p36:=nn (fun hu=>k20 p13 p35 hu)
   let p37:=fun hu=>k147 hu p36
   let p38:=nn (fun hu=>k13 hu p10 p37)
   let p39:=fun hu=>k84 p38 hu
   let p40:=fun hu=>k272 hu a5
   let p41:=nn (fun hu=>k25 p39 hu p40)
   let p42:=fun hu=>k308 p41 hu
   let p43:=fun hu=>k209 p36 hu
   let p44:=nn (fun hu=>k44 hu p42 p43)
   let p45:=fun hu=>k266 hu p44
   let p46:=fun hu=>k251 hu p34
   let p47:=nn (fun hu=>k29 p45 p46 hu)
   let p48:=fun hu=>k199 hu p47
   let p49:=nn (fun hu=>k5 hu a2 p48)
   let p50:=fun hu=>k282 p49 hu
   let p51:=fun hu=>k340 p47 hu
   let p52:=nn (fun hu=>k65 p27 hu p51)
   let p53:=fun hu=>k216 hu p52
   k23 p50 p53 p28
  have k396:c 22 = 2 → c 38 ≠ 2 → c 46 ≠ 2 → c 47 ≠ 1 → c 8 ≠ 1 → c 2 ≠ 1 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k181 hu a6
   let p1:=fun hu=>k110 hu a6
   let p2:=fun hu=>k164 hu a7
   let p3:=nn (fun hu=>k387 a0 hu a5 p2)
   let p4:=fun hu=>k307 hu p3
   let p5:=fun hu=>k272 hu a7
   let p6:=nn (fun hu=>k25 p4 hu p5)
   let p7:=fun hu=>k107 p6 hu
   let p8:=nn (fun hu=>k48 hu p7 a1)
   let p9:=fun hu=>k253 hu p8
   let p10:=fun hu=>k173 hu a7
   let p11:=nn (fun hu=>k15 p9 hu p10)
   let p12:=fun hu=>k93 p11 hu
   let p13:=nn (fun hu=>k60 hu p12 a2)
   let p14:=fun hu=>k333 p13 hu
   let p15:=nn (fun hu=>k62 p14 a3 hu)
   let p16:=fun hu=>k318 hu p15
   let p17:=nn (fun hu=>k17 hu p1 p16)
   let p18:=fun hu=>k139 hu p17
   let p19:=nn (fun hu=>k12 p18 a4 hu)
   let p20:=fun hu=>k97 p19 hu
   let p21:=nn (fun hu=>k55 hu p0 p20)
   let p22:=fun hu=>k330 p21 hu
   let p23:=fun hu=>k199 hu a0
   let p24:=nn (fun hu=>k5 hu a5 p23)
   let p25:=fun hu=>k282 p24 hu
   let p26:=fun hu=>k315 p19 hu
   let p27:=nn (fun hu=>k23 p25 hu p26)
   let p28:=fun hu=>k216 p27 hu
   let p29:=fun hu=>k340 a0 hu
   k65 p22 p28 p29
  have k397:c 51 = 1 → c 22 ≠ 2 → c 38 ≠ 2 → c 10 ≠ 2 → c 8 ≠ 1 → c 2 ≠ 1 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k110 hu a6
   let p1:=fun hu=>k251 hu a0
   let p2:=nn (fun hu=>k29 hu p1 a1)
   let p3:=fun hu=>k181 hu a6
   let p4:=fun hu=>k388 hu p2 a5 p3
   let p5:=nn (fun hu=>k12 p4 a4 hu)
   let p6:=fun hu=>k141 p5 hu
   let p7:=nn (fun hu=>k17 hu p0 p6)
   let p8:=fun hu=>k159 hu p7
   let p9:=fun hu=>k173 hu a7
   let p10:=nn (fun hu=>k15 p8 hu p9)
   let p11:=fun hu=>k254 p10 hu
   let p12:=nn (fun hu=>k48 hu p11 a2)
   let p13:=fun hu=>k106 hu p12
   let p14:=fun hu=>k272 hu a7
   let p15:=nn (fun hu=>k25 p13 hu p14)
   let p16:=fun hu=>k85 hu p15
   let p17:=nn (fun hu=>k13 hu p16 a3)
   let p18:=fun hu=>k145 p17 hu
   let p19:=fun hu=>k99 hu a0
   let p20:=fun hu=>k266 p2 hu
   let p21:=fun hu=>k308 p15 hu
   let p22:=nn (fun hu=>k44 p20 p21 hu)
   let p23:=fun hu=>k209 hu p22
   k20 p18 p19 p23
  have k398:c 52 = 1 → c 2 ≠ 1 → c 54 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k395 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k289 hu p0
   let p2:=fun hu=>k155 hu p0
   let p3:=fun hu=>k240 hu a0
   let p4:=fun hu=>k149 hu a0
   let p5:=fun hu=>k396 hu p1 p2 p3 p4 a1 a3 a4
   let p6:=fun hu=>k249 hu p0
   let p7:=fun hu=>k397 hu p5 p1 p6 p4 a1 a3 a4
   let p8:=fun hu=>k385 hu a0 a1 a2 a3 a4
   let p9:=nn (fun hu=>k69 hu p7 p8)
   let p10:=fun hu=>k98 hu p9
   let p11:=fun hu=>k250 hu p9
   let p12:=nn (fun hu=>k29 p11 hu p5)
   let p13:=fun hu=>k339 p12 hu
   let p14:=fun hu=>k257 hu p9
   let p15:=fun hu=>k359 hu
   let p16:=fun hu=>k78 hu p9
   let p17:=fun hu=>k117 hu p0
   let p18:=fun hu=>k360 hu
   let p19:=fun hu=>k113 hu a2
   let p20:=nn (fun hu=>k28 p18 hu p19)
   let p21:=fun hu=>k336 p20 hu
   let p22:=fun hu=>k364 hu p17 p21
   let p23:=nn (fun hu=>k32 p16 p22 hu)
   let p24:=fun hu=>k91 p23 hu
   let p25:=nn (fun hu=>k45 p15 hu p24)
   let p26:=fun hu=>k191 p25 hu
   let p27:=nn (fun hu=>k52 p14 p26 hu)
   let p28:=fun hu=>k190 p27 hu
   let p29:=nn (fun hu=>k65 hu p13 p28)
   let p30:=fun hu=>k330 hu p29
   let p31:=fun hu=>k181 hu a3
   let p32:=nn (fun hu=>k55 p30 p31 hu)
   let p33:=fun hu=>k97 hu p32
   let p34:=nn (fun hu=>k12 hu p4 p33)
   let p35:=fun hu=>k139 p34 hu
   let p36:=fun hu=>k110 hu a3
   let p37:=nn (fun hu=>k17 p35 p36 hu)
   let p38:=fun hu=>k318 p37 hu
   let p39:=nn (fun hu=>k62 hu p3 p38)
   let p40:=fun hu=>k333 hu p39
   let p41:=nn (fun hu=>k60 p40 hu p2)
   let p42:=fun hu=>k93 hu p41
   let p43:=fun hu=>k173 hu a4
   let p44:=nn (fun hu=>k15 hu p42 p43)
   let p45:=fun hu=>k253 p44 hu
   let p46:=nn (fun hu=>k48 p45 hu p1)
   let p47:=fun hu=>k107 hu p46
   let p48:=fun hu=>k272 hu a4
   let p49:=nn (fun hu=>k25 hu p47 p48)
   let p50:=fun hu=>k84 hu p49
   let p51:=nn (fun hu=>k13 p50 hu p6)
   let p52:=fun hu=>k146 p51 hu
   let p53:=fun hu=>k307 p49 hu
   let p54:=fun hu=>k267 p12 hu
   let p55:=nn (fun hu=>k44 p53 p54 hu)
   let p56:=fun hu=>k209 hu p55
   k20 p10 p52 p56
  have k399:c 50 = 2 → c 38 ≠ 0 → c 47 ≠ 0 → c 13 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k289 hu a0
   let p1:=nn (fun hu=>k48 a1 hu p0)
   let p2:=fun hu=>k254 hu p1
   let p3:=nn (fun hu=>k15 hu p2 a4)
   let p4:=fun hu=>k92 p3 hu
   let p5:=fun hu=>k155 hu a0
   let p6:=nn (fun hu=>k60 p4 hu p5)
   let p7:=fun hu=>k334 p6 hu
   let p8:=fun hu=>k159 p3 hu
   let p9:=nn (fun hu=>k17 p8 a3 hu)
   let p10:=fun hu=>k318 p9 hu
   k62 a2 p7 p10
  have k400:c 50 = 1 → c 10 ≠ 0 → c 48 ≠ 0 → c 17 ≠ 2 → c 2 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k157 hu a0
   let p1:=fun hu=>k116 hu a0
   let p2:=fun hu=>k280 hu a0
   let p3:=fun hu=>k355 hu a5
   let p4:=nn (fun hu=>k19 hu p2 p3)
   let p5:=fun hu=>k277 p4 hu
   let p6:=fun hu=>k360 hu
   let p7:=fun hu=>k113 hu a5
   let p8:=nn (fun hu=>k28 p6 hu p7)
   let p9:=fun hu=>k336 p8 hu
   let p10:=nn (fun hu=>k47 p5 p9 hu)
   let p11:=fun hu=>k202 hu p10
   let p12:=nn (fun hu=>k6 hu p1 p11)
   let p13:=fun hu=>k302 p12 hu
   let p14:=fun hu=>k364 hu p11 p9
   let p15:=nn (fun hu=>k32 p13 p14 hu)
   let p16:=fun hu=>k286 p15 hu
   let p17:=nn (fun hu=>k42 hu p0 p16)
   let p18:=fun hu=>k319 hu p17
   let p19:=fun hu=>k359 hu
   let p20:=fun hu=>k342 hu p10
   let p21:=nn (fun hu=>k45 p19 hu p20)
   let p22:=fun hu=>k191 p21 hu
   let p23:=fun hu=>k394 hu a2 a3 p22 a4
   let p24:=fun hu=>k80 p15 hu
   let p25:=nn (fun hu=>k69 p23 hu p24)
   let p26:=fun hu=>k99 hu p25
   let p27:=fun hu=>k248 hu a0
   let p28:=nn (fun hu=>k13 a1 p27 hu)
   let p29:=fun hu=>k147 p28 hu
   k20 p18 p26 p29
  have k401:c 50 = 0 → c 47 ≠ 0 → c 23 ≠ 2 → c 13 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k153 hu a0
   let p1:=fun hu=>k327 hu a0
   let p2:=nn (fun hu=>k31 p1 hu a2)
   let p3:=fun hu=>k178 p2 hu
   let p4:=fun hu=>k389 hu p0 p3 a4
   let p5:=nn (fun hu=>k17 p4 a3 hu)
   let p6:=nn (fun hu=>k62 a1 p3 hu)
   k318 p5 p6
  have k402:c 50 = 1 → c 34 ≠ 0 → c 48 ≠ 0 → c 17 ≠ 2 → c 2 ≠ 1 → c 54 = 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k280 hu a0
   let p2:=fun hu=>k355 hu a5
   let p3:=nn (fun hu=>k19 hu p1 p2)
   let p4:=fun hu=>k277 p3 hu
   let p5:=fun hu=>k360 hu
   let p6:=fun hu=>k113 hu a5
   let p7:=nn (fun hu=>k28 p5 hu p6)
   let p8:=fun hu=>k336 p7 hu
   let p9:=nn (fun hu=>k47 p4 p8 hu)
   let p10:=fun hu=>k342 hu p9
   let p11:=nn (fun hu=>k45 p0 hu p10)
   let p12:=fun hu=>k191 p11 hu
   let p13:=fun hu=>k394 hu a2 a3 p12 a4
   let p14:=nn (fun hu=>k400 a0 hu a2 a3 a4 a5)
   let p15:=fun hu=>k145 p14 hu
   let p16:=fun hu=>k84 p14 hu
   let p17:=nn (fun hu=>k25 p16 hu a6)
   let p18:=fun hu=>k308 p17 hu
   let p19:=nn (fun hu=>k44 a1 p18 hu)
   let p20:=fun hu=>k209 hu p19
   let p21:=nn (fun hu=>k20 p15 hu p20)
   let p22:=fun hu=>k99 p21 hu
   let p23:=fun hu=>k116 hu a0
   let p24:=fun hu=>k202 hu p9
   let p25:=nn (fun hu=>k6 hu p23 p24)
   let p26:=fun hu=>k302 p25 hu
   let p27:=fun hu=>k364 hu p24 p8
   let p28:=nn (fun hu=>k32 p26 p27 hu)
   let p29:=fun hu=>k80 p28 hu
   k69 p13 p22 p29
  have k403:c 34 ≠ 0 → c 48 ≠ 0 → c 17 ≠ 2 → c 47 ≠ 0 → c 2 ≠ 1 → c 54 = 2 → c 13 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k224 hu a5
   let p1:=fun hu=>k173 hu a7
   let p2:=fun hu=>k401 hu a3 p0 a6 p1
   let p3:=fun hu=>k272 hu a7
   let p4:=fun hu=>k402 hu a0 a1 a2 a4 a5 p3
   let p5:=nn (fun hu=>k67 p2 p4 hu)
   let p6:=nn (fun hu=>k399 p5 hu a3 a6 p1)
   let p7:=fun hu=>k106 hu p6
   let p8:=nn (fun hu=>k25 p7 hu p3)
   let p9:=fun hu=>k85 hu p8
   let p10:=fun hu=>k249 hu p5
   let p11:=nn (fun hu=>k13 hu p9 p10)
   let p12:=fun hu=>k145 p11 hu
   let p13:=fun hu=>k308 p8 hu
   let p14:=nn (fun hu=>k44 a0 p13 hu)
   let p15:=fun hu=>k209 hu p14
   let p16:=nn (fun hu=>k20 p12 hu p15)
   let p17:=fun hu=>k99 p16 hu
   let p18:=fun hu=>k49 p6 hu
   let p19:=fun hu=>k360 hu
   let p20:=fun hu=>k113 hu a5
   let p21:=nn (fun hu=>k28 p19 hu p20)
   let p22:=fun hu=>k336 p21 hu
   let p23:=nn (fun hu=>k384 p5 p18 p15 hu p22 p3)
   let p24:=fun hu=>k80 p23 hu
   let p25:=nn (fun hu=>k69 hu p17 p24)
   let p26:=fun hu=>k359 hu
   let p27:=fun hu=>k91 p23 hu
   let p28:=nn (fun hu=>k45 p26 hu p27)
   let p29:=fun hu=>k191 p28 hu
   k394 p25 a1 a2 p29 a4
  have k404:c 24 = 2 → c 51 ≠ 1 → c 48 ≠ 0 → c 17 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k80 a0 hu
   let p1:=nn (fun hu=>k69 hu a1 p0)
   let p2:=fun hu=>k359 hu
   let p3:=fun hu=>k91 a0 hu
   let p4:=nn (fun hu=>k45 p2 hu p3)
   let p5:=fun hu=>k191 p4 hu
   k394 p1 a2 a3 p5 a4
  have k405:c 50 = 2 → c 24 ≠ 2 → c 38 ≠ 1 → c 51 ≠ 1 → c 37 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k117 hu a0
   let p1:=fun hu=>k364 hu p0 a4
   let p2:=nn (fun hu=>k32 hu p1 a1)
   let p3:=fun hu=>k78 p2 hu
   let p4:=nn (fun hu=>k384 a0 a2 hu a1 a4 a5)
   let p5:=fun hu=>k100 p4 hu
   k69 p3 a3 p5
  have k406:c 48 ≠ 0 → c 22 ≠ 2 → c 17 ≠ 2 → c 47 ≠ 0 → c 2 ≠ 1 → c 54 = 2 → c 13 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k224 hu a5
   let p1:=fun hu=>k173 hu a7
   let p2:=fun hu=>k401 hu a3 p0 a6 p1
   let p3:=nn (fun hu=>k403 hu a0 a2 a3 a4 a5 a6 a7)
   let p4:=fun hu=>k266 hu p3
   let p5:=nn (fun hu=>k29 p4 hu a1)
   let p6:=fun hu=>k251 p5 hu
   let p7:=fun hu=>k404 hu p6 a0 a2 a4
   let p8:=fun hu=>k307 hu p3
   let p9:=fun hu=>k272 hu a7
   let p10:=nn (fun hu=>k25 p8 hu p9)
   let p11:=fun hu=>k107 p10 hu
   let p12:=fun hu=>k360 hu
   let p13:=fun hu=>k113 hu a5
   let p14:=nn (fun hu=>k28 p12 hu p13)
   let p15:=fun hu=>k336 p14 hu
   let p16:=fun hu=>k405 hu p7 p11 p6 p15 p9
   let p17:=nn (fun hu=>k67 p2 hu p16)
   let p18:=fun hu=>k116 hu p17
   let p19:=fun hu=>k280 hu p17
   let p20:=fun hu=>k355 hu a5
   let p21:=nn (fun hu=>k19 hu p19 p20)
   let p22:=fun hu=>k277 p21 hu
   let p23:=nn (fun hu=>k47 p22 p15 hu)
   let p24:=fun hu=>k202 hu p23
   let p25:=nn (fun hu=>k6 hu p18 p24)
   let p26:=fun hu=>k364 hu p24 p15
   let p27:=nn (fun hu=>k32 hu p26 p7)
   k302 p25 p27
  have k407:c 48 = 0 → c 52 = 0 → c 43 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k148 hu a1
   let p1:=fun hu=>k330 hu a0
   let p2:=nn (fun hu=>k55 p1 a2 hu)
   let p3:=fun hu=>k97 hu p2
   let p4:=nn (fun hu=>k12 p0 hu p3)
   let p5:=fun hu=>k215 hu a0
   let p6:=fun hu=>k87 hu a1
   let p7:=fun hu=>k356 hu
   let p8:=nn (fun hu=>k14 p6 p7 hu)
   let p9:=fun hu=>k204 p8 hu
   let p10:=nn (fun hu=>k23 p5 hu p9)
   k314 p4 p10
  have k408:c 48 ≠ 0 → c 17 ≠ 2 → c 56 = 2 → c 47 ≠ 0 → c 2 ≠ 1 → c 54 = 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k406 a0 hu a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k199 hu p0
   let p2:=nn (fun hu=>k5 hu a4 p1)
   let p3:=fun hu=>k282 p2 hu
   let p4:=fun hu=>k340 p0 hu
   let p5:=nn (fun hu=>k65 a0 hu p4)
   let p6:=fun hu=>k216 hu p5
   k23 p3 p6 a1
  have k409:c 2 ≠ 1 → c 54 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k398 hu a0 a1 a2 a3
   let p1:=fun hu=>k276 hu a1
   let p2:=nn (fun hu=>k71 hu p0 p1)
   let p3:=fun hu=>k87 hu p2
   let p4:=fun hu=>k356 hu
   let p5:=nn (fun hu=>k14 p3 p4 hu)
   let p6:=fun hu=>k181 hu a2
   let p7:=fun hu=>k407 hu p2 p6
   let p8:=fun hu=>k239 hu p2
   let p9:=fun hu=>k110 hu a2
   let p10:=nn (fun hu=>k408 p7 hu a3 p8 a0 a1 p9)
   k204 p5 p10
  have k410:c 50 = 1 → c 51 ≠ 0 → c 15 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 hu a0
   let p1:=fun hu=>k116 hu a0
   let p2:=fun hu=>k280 hu a0
   let p3:=fun hu=>k355 hu a3
   let p4:=nn (fun hu=>k19 hu p2 p3)
   let p5:=fun hu=>k277 p4 hu
   let p6:=fun hu=>k360 hu
   let p7:=fun hu=>k113 hu a3
   let p8:=nn (fun hu=>k28 p6 hu p7)
   let p9:=fun hu=>k336 p8 hu
   let p10:=nn (fun hu=>k47 p5 p9 hu)
   let p11:=fun hu=>k202 hu p10
   let p12:=nn (fun hu=>k6 hu p1 p11)
   let p13:=fun hu=>k302 p12 hu
   let p14:=fun hu=>k364 hu p11 p9
   let p15:=nn (fun hu=>k32 p13 p14 hu)
   let p16:=fun hu=>k286 p15 hu
   let p17:=nn (fun hu=>k42 hu p0 p16)
   let p18:=fun hu=>k319 hu p17
   let p19:=fun hu=>k80 p15 hu
   let p20:=nn (fun hu=>k69 a1 hu p19)
   let p21:=fun hu=>k99 hu p20
   k20 p18 p21 a2
  have k411:c 5 = 1 → c 19 ≠ 1 → c 44 ≠ 1 → c 42 ≠ 0 → c 27 ≠ 0 → c 28 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k344 a0 hu
   let p1:=fun hu=>k291 a0 hu
   let p2:=nn (fun hu=>k53 a3 p1 hu)
   let p3:=fun hu=>k196 hu p2
   let p4:=nn (fun hu=>k372 p0 a2 a3 hu p3)
   let p5:=fun hu=>k131 p4 hu
   let p6:=nn (fun hu=>k36 a4 hu p5)
   let p7:=fun hu=>k243 p6 hu
   let p8:=nn (fun hu=>k38 hu p7 a5)
   let p9:=fun hu=>k212 p8 hu
   let p10:=fun hu=>k382 a6 hu
   let p11:=nn (fun hu=>k73 p9 hu p10)
   let p12:=fun hu=>k82 hu p11
   let p13:=nn (fun hu=>k9 hu p12 p3)
   let p14:=fun hu=>k357 hu
   let p15:=fun hu=>k105 p2 hu
   let p16:=nn (fun hu=>k57 hu a2 p15)
   let p17:=fun hu=>k118 hu p16
   let p18:=nn (fun hu=>k24 p17 a1 hu)
   let p19:=fun hu=>k306 p18 hu
   let p20:=nn (fun hu=>k43 hu a6 p19)
   let p21:=fun hu=>k183 hu p20
   let p22:=fun hu=>k210 p6 hu
   let p23:=nn (fun hu=>k41 p21 p22 hu)
   let p24:=fun hu=>k138 p23 hu
   let p25:=nn (fun hu=>k46 hu p14 p24)
   k132 p13 p25
  have k412:c 19 ≠ 1 → c 44 ≠ 1 → c 42 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 0 → c 4 = 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k167 a5 hu
   let p2:=fun hu=>k411 hu a0 a1 a2 a4 p1 a6
   let p3:=nn (fun hu=>k8 a3 p2 hu)
   let p4:=nn (fun hu=>k373 p3 a2 hu)
   let p5:=fun hu=>k133 p4 hu
   let p6:=nn (fun hu=>k46 hu p0 p5)
   let p7:=fun hu=>k137 hu p6
   let p8:=fun hu=>k245 hu p6
   let p9:=fun hu=>k292 p3 hu
   let p10:=nn (fun hu=>k53 a2 hu p9)
   let p11:=fun hu=>k124 hu p10
   let p12:=fun hu=>k136 hu a5
   let p13:=nn (fun hu=>k3 hu p11 p12)
   let p14:=fun hu=>k174 p13 hu
   let p15:=fun hu=>k382 a6 hu
   let p16:=nn (fun hu=>k73 p14 hu p15)
   let p17:=fun hu=>k232 hu p16
   let p18:=nn (fun hu=>k22 p8 p17 hu)
   let p19:=fun hu=>k326 p18 hu
   let p20:=nn (fun hu=>k36 a4 hu p19)
   let p21:=fun hu=>k210 p20 hu
   let p22:=nn (fun hu=>k41 p7 p21 hu)
   let p23:=fun hu=>k184 p22 hu
   let p24:=nn (fun hu=>k43 hu a6 p23)
   let p25:=fun hu=>k305 hu p24
   let p26:=fun hu=>k130 hu p20
   let p27:=fun hu=>k345 p3 hu
   let p28:=nn (fun hu=>k11 hu p26 p27)
   let p29:=fun hu=>k126 p28 hu
   let p30:=nn (fun hu=>k57 p29 a1 hu)
   let p31:=fun hu=>k120 hu p30
   k24 p25 a0 p31
  have k413:c 5 = 2 → c 16 ≠ 2 → c 42 ≠ 0 → c 1 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k357 hu
   let p1:=nn (fun hu=>k373 a0 a2 hu)
   let p2:=fun hu=>k133 p1 hu
   let p3:=nn (fun hu=>k46 hu p0 p2)
   let p4:=fun hu=>k245 hu p3
   let p5:=nn (fun hu=>k22 p4 hu a1)
   let p6:=fun hu=>k292 a0 hu
   let p7:=nn (fun hu=>k53 a2 hu p6)
   let p8:=fun hu=>k124 hu p7
   let p9:=nn (fun hu=>k3 hu p8 a3)
   let p10:=fun hu=>k174 p9 hu
   let p11:=nn (fun hu=>k73 p10 hu a4)
   k232 p5 p11
  have k414:c 44 ≠ 1 → c 42 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 0 → c 4 = 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k412 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k229 p0 hu
   let p2:=nn (fun hu=>k36 a3 p1 hu)
   let p3:=fun hu=>k326 hu p2
   let p4:=fun hu=>k136 hu a4
   let p5:=fun hu=>k382 a5 hu
   let p6:=fun hu=>k413 hu p3 a1 p4 p5
   let p7:=nn (fun hu=>k8 a2 hu p6)
   let p8:=fun hu=>k344 p7 hu
   let p9:=fun hu=>k131 hu p2
   let p10:=nn (fun hu=>k372 p8 a0 a1 p9 hu)
   let p11:=fun hu=>k291 p7 hu
   let p12:=nn (fun hu=>k53 a1 p11 hu)
   k196 p10 p12
  have k415:c 42 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 0 → c 4 = 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k298 a3 hu
   let p3:=nn (fun hu=>k35 hu p1 p2)
   let p4:=fun hu=>k351 p3 hu
   let p5:=nn (fun hu=>k414 hu a0 a1 a2 a3 a4)
   let p6:=fun hu=>k311 p5 hu
   let p7:=nn (fun hu=>k59 p4 p6 hu)
   let p8:=fun hu=>k235 hu p7
   let p9:=nn (fun hu=>k43 hu a4 p8)
   let p10:=fun hu=>k183 hu p9
   let p11:=fun hu=>k305 hu p9
   let p12:=fun hu=>k119 hu p5
   let p13:=nn (fun hu=>k24 p11 p12 hu)
   let p14:=fun hu=>k230 p13 hu
   let p15:=nn (fun hu=>k36 a2 hu p14)
   let p16:=fun hu=>k210 p15 hu
   let p17:=nn (fun hu=>k41 p10 p16 hu)
   let p18:=fun hu=>k138 p17 hu
   let p19:=nn (fun hu=>k46 hu p0 p18)
   let p20:=fun hu=>k132 hu p19
   let p21:=fun hu=>k243 p15 hu
   let p22:=fun hu=>k167 a3 hu
   let p23:=nn (fun hu=>k38 hu p21 p22)
   let p24:=fun hu=>k212 p23 hu
   let p25:=fun hu=>k382 a4 hu
   let p26:=nn (fun hu=>k73 p24 hu p25)
   let p27:=fun hu=>k82 hu p26
   let p28:=fun hu=>k104 hu p5
   let p29:=nn (fun hu=>k53 a0 p28 hu)
   let p30:=fun hu=>k196 hu p29
   k9 p20 p27 p30
  have k416:c 42 = 0 → c 27 ≠ 0 → c 4 = 2 → c 4 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k123 hu a0
   let p1:=fun hu=>k136 hu a2
   let p2:=nn (fun hu=>k3 p0 hu p1)
   let p3:=nn (fun hu=>k369 p2 a3 hu)
   let p4:=fun hu=>k235 hu p3
   let p5:=nn (fun hu=>k43 hu a4 p4)
   let p6:=fun hu=>k305 hu p5
   let p7:=fun hu=>k103 a0 hu
   let p8:=fun hu=>k312 hu p3
   let p9:=nn (fun hu=>k57 p7 hu p8)
   let p10:=fun hu=>k119 hu p9
   let p11:=nn (fun hu=>k24 p6 p10 hu)
   let p12:=fun hu=>k175 p2 hu
   let p13:=fun hu=>k382 a4 hu
   let p14:=nn (fun hu=>k73 hu p12 p13)
   let p15:=fun hu=>k212 hu p14
   let p16:=fun hu=>k167 a2 hu
   let p17:=nn (fun hu=>k38 p15 hu p16)
   let p18:=fun hu=>k243 hu p17
   let p19:=nn (fun hu=>k36 a1 p18 hu)
   k230 p11 p19
  have k417:c 27 = 1 → c 6 ≠ 2 → c 42 ≠ 0 → c 4 = 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k229 hu a0
   let p1:=fun hu=>k243 a0 hu
   let p2:=fun hu=>k167 a3 hu
   let p3:=nn (fun hu=>k38 hu p1 p2)
   let p4:=fun hu=>k212 p3 hu
   let p5:=fun hu=>k382 a4 hu
   let p6:=nn (fun hu=>k73 p4 hu p5)
   let p7:=fun hu=>k82 hu p6
   let p8:=nn (fun hu=>k9 hu p7 a1)
   let p9:=fun hu=>k132 p8 hu
   let p10:=fun hu=>k357 hu
   let p11:=nn (fun hu=>k46 p9 p10 hu)
   let p12:=fun hu=>k246 hu p11
   let p13:=nn (fun hu=>k365 a0 hu p12)
   let p14:=fun hu=>k183 p13 hu
   let p15:=nn (fun hu=>k43 p14 a4 hu)
   let p16:=fun hu=>k306 hu p15
   let p17:=nn (fun hu=>k24 hu p0 p16)
   let p18:=fun hu=>k118 p17 hu
   let p19:=fun hu=>k363 hu
   let p20:=fun hu=>k298 a3 hu
   let p21:=nn (fun hu=>k35 hu p19 p20)
   let p22:=fun hu=>k351 p21 hu
   let p23:=fun hu=>k235 p15 hu
   let p24:=nn (fun hu=>k59 p22 hu p23)
   let p25:=fun hu=>k311 hu p24
   let p26:=fun hu=>k130 hu a0
   let p27:=fun hu=>k370 hu a2 p26 a1
   k57 p18 p25 p27
  have k418:c 27 ≠ 0 → c 4 = 2 → c 4 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k416 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k415 p0 hu a0 a1 a3)
   let p2:=fun hu=>k347 p1 hu
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k298 a1 hu
   let p5:=nn (fun hu=>k35 hu p3 p4)
   let p6:=fun hu=>k205 p5 hu
   let p7:=fun hu=>k295 p1 hu
   let p8:=fun hu=>k361 hu
   let p9:=nn (fun hu=>k40 p7 p8 hu)
   let p10:=fun hu=>k187 p9 hu
   let p11:=nn (fun hu=>k66 p6 hu p10)
   let p12:=fun hu=>k219 hu p11
   let p13:=fun hu=>k102 hu p9
   let p14:=fun hu=>k417 hu p13 p0 a1 a3
   let p15:=nn (fun hu=>k36 a0 p14 hu)
   let p16:=fun hu=>k115 p15 hu
   k39 p2 p12 p16
  have k419:c 4 = 2 → c 4 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k418 hu a0 a1 a2)
   let p1:=fun hu=>k242 p0 hu
   let p2:=fun hu=>k167 a0 hu
   let p3:=nn (fun hu=>k38 p1 hu p2)
   let p4:=fun hu=>k213 p3 hu
   let p5:=fun hu=>k382 a2 hu
   let p6:=nn (fun hu=>k73 hu p4 p5)
   let p7:=fun hu=>k174 hu p6
   let p8:=fun hu=>k136 hu a0
   let p9:=nn (fun hu=>k3 p7 hu p8)
   let p10:=fun hu=>k124 p9 hu
   let p11:=fun hu=>k361 hu
   let p12:=fun hu=>k260 p0 hu
   let p13:=nn (fun hu=>k378 a0 p12 hu)
   let p14:=fun hu=>k187 hu p13
   let p15:=nn (fun hu=>k40 hu p11 p14)
   let p16:=fun hu=>k295 hu p15
   let p17:=fun hu=>k114 p0 hu
   let p18:=fun hu=>k220 hu p13
   let p19:=nn (fun hu=>k39 p17 hu p18)
   let p20:=fun hu=>k348 hu p19
   let p21:=nn (fun hu=>k8 p16 p20 hu)
   let p22:=fun hu=>k292 p21 hu
   let p23:=nn (fun hu=>k53 hu p10 p22)
   let p24:=fun hu=>k103 p23 hu
   let p25:=fun hu=>k37 p0 hu
   let p26:=fun hu=>k228 hu p0
   let p27:=fun hu=>k366 hu p25 p26 p13
   let p28:=nn (fun hu=>k369 p9 a1 hu)
   let p29:=fun hu=>k312 hu p28
   k57 p24 p27 p29
  have k420:c 27 = 0 → c 45 ≠ 2 → c 5 ≠ 0 → c 44 ≠ 0 → c 40 ≠ 1 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k129 hu a0
   let p1:=fun hu=>k114 a0 hu
   let p2:=fun hu=>k260 a0 hu
   let p3:=nn (fun hu=>k51 p2 a4 hu)
   let p4:=fun hu=>k170 p3 hu
   let p5:=fun hu=>k376 hu p1 p4
   let p6:=nn (fun hu=>k8 a2 hu p5)
   let p7:=fun hu=>k344 p6 hu
   let p8:=nn (fun hu=>k11 p0 p7 hu)
   let p9:=fun hu=>k128 p8 hu
   let p10:=nn (fun hu=>k57 a3 hu p9)
   let p11:=fun hu=>k311 p10 hu
   let p12:=nn (fun hu=>k59 hu p11 a1)
   let p13:=fun hu=>k234 hu p12
   let p14:=fun hu=>k228 hu a0
   let p15:=fun hu=>k119 hu p10
   let p16:=nn (fun hu=>k24 p14 p15 hu)
   let p17:=fun hu=>k306 p16 hu
   k43 p13 a5 p17
  have k421:c 36 = 2 → c 16 ≠ 1 → c 6 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 hu a0
   let p1:=nn (fun hu=>k22 hu a1 p0)
   let p2:=fun hu=>k231 p1 hu
   let p3:=fun hu=>k133 hu a0
   let p4:=nn (fun hu=>k9 a2 hu p3)
   let p5:=fun hu=>k82 p4 hu
   k73 p2 p5 a3
  have k422:c 27 = 1 → c 45 ≠ 2 → c 6 ≠ 0 → c 44 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k325 hu a0
   let p2:=fun hu=>k382 a4 hu
   let p3:=fun hu=>k421 hu p1 a2 p2
   let p4:=nn (fun hu=>k46 hu p0 p3)
   let p5:=fun hu=>k137 hu p4
   let p6:=fun hu=>k210 a0 hu
   let p7:=nn (fun hu=>k41 p5 p6 hu)
   let p8:=fun hu=>k184 p7 hu
   let p9:=nn (fun hu=>k43 hu a4 p8)
   let p10:=fun hu=>k234 p9 hu
   let p11:=nn (fun hu=>k59 p10 hu a1)
   let p12:=fun hu=>k311 hu p11
   let p13:=fun hu=>k305 hu p9
   let p14:=fun hu=>k229 hu a0
   let p15:=nn (fun hu=>k24 p13 p14 hu)
   let p16:=fun hu=>k120 p15 hu
   k57 a3 p12 p16
  have k423:c 42 = 0 → c 4 = 1 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k166 a1 hu
   let p1:=fun hu=>k123 hu a0
   let p2:=fun hu=>k135 hu a1
   let p3:=nn (fun hu=>k3 p1 p2 hu)
   let p4:=fun hu=>k301 p3 hu
   let p5:=fun hu=>k290 hu a0
   let p6:=fun hu=>k103 a0 hu
   let p7:=fun hu=>k226 a1 hu
   let p8:=fun hu=>k420 hu p4 p5 p6 p7 a2
   let p9:=fun hu=>k194 hu a0
   let p10:=fun hu=>k422 hu p4 p9 p6 a2
   let p11:=nn (fun hu=>k36 p8 p10 hu)
   let p12:=fun hu=>k244 p11 hu
   let p13:=nn (fun hu=>k38 hu p0 p12)
   let p14:=fun hu=>k212 p13 hu
   let p15:=fun hu=>k382 a2 hu
   let p16:=nn (fun hu=>k73 p14 hu p15)
   let p17:=fun hu=>k232 hu p16
   let p18:=fun hu=>k326 hu p11
   let p19:=nn (fun hu=>k22 hu p17 p18)
   let p20:=fun hu=>k357 hu
   let p21:=fun hu=>k421 hu p17 p9 p15
   let p22:=nn (fun hu=>k46 hu p20 p21)
   k245 p19 p22
  have k424:c 6 = 1 → c 42 ≠ 0 → c 1 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k82 a0 hu
   let p1:=nn (fun hu=>k73 hu p0 a3)
   let p2:=fun hu=>k174 hu p1
   let p3:=fun hu=>k195 a0 hu
   let p4:=nn (fun hu=>k53 a1 p3 hu)
   let p5:=fun hu=>k125 hu p4
   k3 p2 a2 p5
  have k425:c 27 = 0 → c 5 = 2 → c 40 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k260 a0 hu
   let p1:=nn (fun hu=>k51 p0 a2 hu)
   let p2:=fun hu=>k114 a0 hu
   let p3:=nn (fun hu=>k376 a1 p2 hu)
   k170 p1 p3
  have k426:c 36 = 0 → c 27 ≠ 1 → c 6 ≠ 1 → c 42 ≠ 0 → c 40 ≠ 1 → c 28 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k132 hu a0
   let p2:=nn (fun hu=>k9 p1 a2 hu)
   let p3:=fun hu=>k102 p2 hu
   let p4:=nn (fun hu=>k40 hu p0 p3)
   let p5:=fun hu=>k295 hu p4
   let p6:=fun hu=>k196 p2 hu
   let p7:=nn (fun hu=>k53 a3 hu p6)
   let p8:=fun hu=>k291 hu p7
   let p9:=nn (fun hu=>k8 p5 p8 hu)
   let p10:=fun hu=>k425 hu p9 a4
   let p11:=nn (fun hu=>k36 p10 a1 hu)
   let p12:=fun hu=>k244 p11 hu
   let p13:=nn (fun hu=>k38 hu a5 p12)
   let p14:=fun hu=>k212 p13 hu
   let p15:=fun hu=>k245 hu a0
   let p16:=fun hu=>k326 hu p11
   let p17:=nn (fun hu=>k22 p15 hu p16)
   let p18:=fun hu=>k232 p17 hu
   k73 p14 p18 a6
  have k427:c 27 ≠ 1 → c 4 = 1 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k226 a1 hu
   let p1:=fun hu=>k423 hu a1 a2
   let p2:=fun hu=>k135 hu a1
   let p3:=fun hu=>k382 a2 hu
   let p4:=fun hu=>k424 hu p1 p2 p3
   let p5:=fun hu=>k166 a1 hu
   let p6:=fun hu=>k426 hu a0 p4 p1 p0 p5 p3
   let p7:=fun hu=>k357 hu
   let p8:=nn (fun hu=>k46 p6 p7 hu)
   let p9:=fun hu=>k133 hu p8
   let p10:=nn (fun hu=>k9 hu p4 p9)
   let p11:=fun hu=>k81 p10 hu
   let p12:=nn (fun hu=>k73 p11 hu p3)
   let p13:=fun hu=>k232 hu p12
   let p14:=fun hu=>k246 hu p8
   let p15:=nn (fun hu=>k22 hu p13 p14)
   let p16:=fun hu=>k324 p15 hu
   let p17:=nn (fun hu=>k36 p16 a0 hu)
   let p18:=fun hu=>k262 p17 hu
   let p19:=nn (fun hu=>k51 hu p0 p18)
   let p20:=fun hu=>k168 p19 hu
   let p21:=fun hu=>k101 p10 hu
   let p22:=fun hu=>k361 hu
   let p23:=nn (fun hu=>k40 p21 p22 hu)
   let p24:=fun hu=>k187 p23 hu
   let p25:=nn (fun hu=>k66 p20 hu p24)
   let p26:=fun hu=>k219 hu p25
   let p27:=fun hu=>k115 p17 hu
   let p28:=nn (fun hu=>k39 hu p26 p27)
   let p29:=fun hu=>k347 hu p28
   let p30:=fun hu=>k373 hu p1 p9
   let p31:=nn (fun hu=>k8 p29 hu p30)
   let p32:=fun hu=>k344 p31 hu
   let p33:=fun hu=>k131 hu p17
   let p34:=nn (fun hu=>k372 p32 hu p1 p33 p9)
   let p35:=fun hu=>k119 hu p34
   let p36:=fun hu=>k230 hu p17
   let p37:=nn (fun hu=>k24 hu p35 p36)
   let p38:=fun hu=>k305 p37 hu
   let p39:=nn (fun hu=>k43 p38 a2 hu)
   let p40:=fun hu=>k291 p31 hu
   let p41:=nn (fun hu=>k53 p1 p40 hu)
   let p42:=fun hu=>k125 hu p41
   let p43:=nn (fun hu=>k3 hu p2 p42)
   let p44:=nn (fun hu=>k374 p43 p17 hu p24 p9)
   k235 p39 p44
  have k428:c 42 = 2 → c 4 = 1 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k427 hu a1 a2)
   let p1:=fun hu=>k229 hu p0
   let p2:=fun hu=>k54 hu a0
   let p3:=fun hu=>k135 hu a1
   let p4:=fun hu=>k382 a2 hu
   let p5:=fun hu=>k424 hu p2 p3 p4
   let p6:=fun hu=>k196 hu a0
   let p7:=nn (fun hu=>k9 hu p5 p6)
   let p8:=fun hu=>k132 p7 hu
   let p9:=fun hu=>k357 hu
   let p10:=nn (fun hu=>k46 p8 p9 hu)
   let p11:=fun hu=>k246 hu p10
   let p12:=nn (fun hu=>k365 p0 hu p11)
   let p13:=fun hu=>k183 p12 hu
   let p14:=nn (fun hu=>k43 p13 a2 hu)
   let p15:=fun hu=>k306 hu p14
   let p16:=nn (fun hu=>k24 hu p1 p15)
   let p17:=fun hu=>k118 p16 hu
   let p18:=fun hu=>k125 hu a0
   let p19:=nn (fun hu=>k3 hu p3 p18)
   let p20:=fun hu=>k299 p19 hu
   let p21:=fun hu=>k235 p14 hu
   let p22:=nn (fun hu=>k59 p20 hu p21)
   let p23:=fun hu=>k311 hu p22
   let p24:=fun hu=>k105 a0 hu
   k57 p17 p23 p24
  have k429:c 5 = 2 → c 4 = 1 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k427 hu a1 a2)
   let p1:=fun hu=>k130 hu p0
   let p2:=fun hu=>k345 a0 hu
   let p3:=nn (fun hu=>k11 hu p1 p2)
   let p4:=fun hu=>k126 p3 hu
   let p5:=fun hu=>k423 hu a1 a2
   let p6:=fun hu=>k292 a0 hu
   let p7:=nn (fun hu=>k53 p5 hu p6)
   let p8:=fun hu=>k104 p7 hu
   let p9:=nn (fun hu=>k57 p4 p8 hu)
   let p10:=fun hu=>k361 hu
   let p11:=fun hu=>k296 a0 hu
   let p12:=nn (fun hu=>k40 hu p10 p11)
   let p13:=fun hu=>k101 hu p12
   let p14:=nn (fun hu=>k422 p0 hu p13 p4 a2)
   k312 p9 p14
  have k430:c 4 = 1 → c 33 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k427 hu a0 a1)
   let p1:=fun hu=>k423 hu a0 a1
   let p2:=fun hu=>k135 hu a0
   let p3:=fun hu=>k382 a1 hu
   let p4:=fun hu=>k424 hu p1 p2 p3
   let p5:=fun hu=>k428 hu a0 a1
   let p6:=nn (fun hu=>k53 p1 hu p5)
   let p7:=fun hu=>k291 hu p6
   let p8:=fun hu=>k429 hu a0 a1
   let p9:=nn (fun hu=>k8 hu p7 p8)
   let p10:=fun hu=>k295 p9 hu
   let p11:=fun hu=>k361 hu
   let p12:=nn (fun hu=>k40 p10 p11 hu)
   let p13:=fun hu=>k102 hu p12
   let p14:=nn (fun hu=>k9 hu p4 p13)
   let p15:=fun hu=>k132 p14 hu
   let p16:=fun hu=>k357 hu
   let p17:=nn (fun hu=>k46 p15 p16 hu)
   let p18:=fun hu=>k246 hu p17
   let p19:=nn (fun hu=>k365 p0 hu p18)
   let p20:=fun hu=>k104 p6 hu
   let p21:=fun hu=>k343 p9 hu
   let p22:=fun hu=>k130 hu p0
   let p23:=nn (fun hu=>k11 p21 p22 hu)
   let p24:=fun hu=>k128 p23 hu
   let p25:=nn (fun hu=>k57 hu p20 p24)
   let p26:=fun hu=>k118 hu p25
   let p27:=fun hu=>k229 hu p0
   let p28:=nn (fun hu=>k24 p26 p27 hu)
   let p29:=fun hu=>k306 p28 hu
   let p30:=nn (fun hu=>k43 hu a1 p29)
   k183 p19 p30
  have k431:c 4 = 0 → c 6 = 0 → c 42 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k134 hu a0
   let p1:=fun hu=>k81 a1 hu
   let p2:=fun hu=>k382 a3 hu
   let p3:=nn (fun hu=>k73 p1 hu p2)
   let p4:=fun hu=>k175 hu p3
   let p5:=nn (fun hu=>k3 p0 p4 hu)
   let p6:=fun hu=>k125 p5 hu
   let p7:=nn (fun hu=>k53 a2 hu p6)
   let p8:=fun hu=>k104 p7 hu
   let p9:=fun hu=>k232 hu p3
   let p10:=fun hu=>k132 a1 hu
   let p11:=fun hu=>k357 hu
   let p12:=nn (fun hu=>k46 p10 p11 hu)
   let p13:=fun hu=>k246 hu p12
   let p14:=nn (fun hu=>k22 hu p9 p13)
   let p15:=fun hu=>k324 p14 hu
   let p16:=fun hu=>k165 a0 hu
   let p17:=fun hu=>k213 hu p3
   let p18:=nn (fun hu=>k38 p16 p17 hu)
   let p19:=fun hu=>k244 hu p18
   let p20:=nn (fun hu=>k36 p15 hu p19)
   let p21:=fun hu=>k130 hu p20
   let p22:=fun hu=>k10 a1 hu
   let p23:=fun hu=>k370 hu a2 p21 p22
   let p24:=nn (fun hu=>k57 hu p8 p23)
   let p25:=fun hu=>k118 hu p24
   let p26:=fun hu=>k229 hu p20
   let p27:=nn (fun hu=>k24 p25 p26 hu)
   let p28:=nn (fun hu=>k365 p20 hu p13)
   let p29:=fun hu=>k183 p28 hu
   let p30:=nn (fun hu=>k43 p29 a3 hu)
   k306 p27 p30
  have k432:c 4 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k430 hu a1
   let p1:=fun hu=>k419 hu a0 a1
   k7 a0 p0 p1
  have k433:c 6 ≠ 2 → c 42 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k432 hu a2)
   let p1:=fun hu=>k225 p0 hu
   let p2:=fun hu=>k431 p0 hu a1 a2
   let p3:=nn (fun hu=>k9 p2 hu a0)
   let p4:=fun hu=>k382 a2 hu
   let p5:=nn (fun hu=>k424 p3 a1 hu p4)
   let p6:=fun hu=>k297 p0 hu
   let p7:=fun hu=>k363 hu
   let p8:=nn (fun hu=>k35 p6 p7 hu)
   let p9:=fun hu=>k352 p8 hu
   let p10:=nn (fun hu=>k377 p5 a1 hu p9)
   let p11:=fun hu=>k119 hu p10
   let p12:=fun hu=>k4 p5 hu
   let p13:=nn (fun hu=>k380 p0 hu p12)
   let p14:=fun hu=>k234 hu p13
   let p15:=nn (fun hu=>k43 p14 a2 hu)
   let p16:=fun hu=>k306 hu p15
   let p17:=nn (fun hu=>k24 hu p11 p16)
   let p18:=fun hu=>k228 p17 hu
   let p19:=fun hu=>k58 hu p10
   let p20:=fun hu=>k422 hu p9 p2 p19 a2
   let p21:=nn (fun hu=>k36 p18 p20 hu)
   let p22:=fun hu=>k262 p21 hu
   let p23:=nn (fun hu=>k51 p1 hu p22)
   let p24:=fun hu=>k169 p23 hu
   let p25:=fun hu=>k206 p8 hu
   let p26:=nn (fun hu=>k66 hu p24 p25)
   let p27:=fun hu=>k218 hu p26
   let p28:=fun hu=>k127 hu p10
   let p29:=fun hu=>k131 hu p21
   let p30:=nn (fun hu=>k11 hu p28 p29)
   let p31:=fun hu=>k343 hu p30
   let p32:=fun hu=>k373 hu a1 a0
   let p33:=nn (fun hu=>k8 p31 hu p32)
   let p34:=fun hu=>k348 p33 hu
   let p35:=fun hu=>k115 p21 hu
   k39 p27 p34 p35
  have k434:c 42 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k361 hu
   let p1:=nn (fun hu=>k433 hu a0 a1)
   let p2:=fun hu=>k102 p1 hu
   let p3:=nn (fun hu=>k40 hu p0 p2)
   let p4:=fun hu=>k295 hu p3
   let p5:=fun hu=>k196 p1 hu
   let p6:=nn (fun hu=>k53 a0 hu p5)
   let p7:=fun hu=>k291 hu p6
   let p8:=nn (fun hu=>k8 p4 p7 hu)
   let p9:=fun hu=>k186 p3 hu
   let p10:=nn (fun hu=>k432 hu a1)
   let p11:=fun hu=>k297 p10 hu
   let p12:=fun hu=>k363 hu
   let p13:=nn (fun hu=>k35 p11 p12 hu)
   let p14:=fun hu=>k206 p13 hu
   let p15:=nn (fun hu=>k66 p9 hu p14)
   let p16:=fun hu=>k169 hu p15
   let p17:=fun hu=>k425 hu p8 p16
   let p18:=fun hu=>k225 p10 hu
   let p19:=nn (fun hu=>k51 p18 p16 hu)
   let p20:=fun hu=>k262 hu p19
   let p21:=nn (fun hu=>k36 p17 hu p20)
   let p22:=fun hu=>k130 hu p21
   let p23:=fun hu=>k345 p8 hu
   let p24:=nn (fun hu=>k11 hu p22 p23)
   let p25:=fun hu=>k352 p13 hu
   let p26:=fun hu=>k10 hu p1
   let p27:=nn (fun hu=>k422 p21 p25 p26 hu a1)
   k126 p24 p27
  have k435:c 40 ≠ 1 → c 33 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k432 hu a1)
   let p1:=fun hu=>k297 p0 hu
   let p2:=fun hu=>k363 hu
   let p3:=nn (fun hu=>k35 p1 p2 hu)
   let p4:=fun hu=>k352 p3 hu
   let p5:=nn (fun hu=>k434 hu a1)
   let p6:=fun hu=>k290 hu p5
   let p7:=fun hu=>k103 p5 hu
   let p8:=fun hu=>k420 hu p4 p6 p7 a0 a1
   let p9:=fun hu=>k194 hu p5
   let p10:=fun hu=>k422 hu p4 p9 p7 a1
   let p11:=fun hu=>k225 p0 hu
   let p12:=nn (fun hu=>k51 p11 a0 hu)
   let p13:=fun hu=>k262 hu p12
   k36 p8 p10 p13
  have k436:c 33 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k434 hu a0)
   let p1:=fun hu=>k103 p0 hu
   let p2:=nn (fun hu=>k435 hu a0)
   let p3:=fun hu=>k261 hu p2
   let p4:=fun hu=>k169 p2 hu
   let p5:=nn (fun hu=>k432 hu a0)
   let p6:=fun hu=>k297 p5 hu
   let p7:=fun hu=>k363 hu
   let p8:=nn (fun hu=>k35 p6 p7 hu)
   let p9:=fun hu=>k206 p8 hu
   let p10:=nn (fun hu=>k66 hu p4 p9)
   let p11:=fun hu=>k218 hu p10
   let p12:=fun hu=>k290 hu p0
   let p13:=fun hu=>k376 hu p11 p9
   let p14:=nn (fun hu=>k8 p12 hu p13)
   let p15:=fun hu=>k348 p14 hu
   let p16:=nn (fun hu=>k39 p11 p15 hu)
   let p17:=fun hu=>k115 hu p16
   let p18:=nn (fun hu=>k36 hu p3 p17)
   let p19:=fun hu=>k129 hu p18
   let p20:=fun hu=>k344 p14 hu
   let p21:=nn (fun hu=>k11 p19 p20 hu)
   let p22:=fun hu=>k128 p21 hu
   let p23:=nn (fun hu=>k57 p1 hu p22)
   let p24:=fun hu=>k311 p23 hu
   let p25:=fun hu=>k352 p8 hu
   let p26:=nn (fun hu=>k59 hu p24 p25)
   let p27:=fun hu=>k234 hu p26
   let p28:=fun hu=>k228 hu p18
   let p29:=fun hu=>k119 hu p23
   let p30:=nn (fun hu=>k24 p28 p29 hu)
   let p31:=fun hu=>k306 p30 hu
   k43 p27 a0 p31
  have k437:c 2 = 1 → False :=fun a0=>
   let p0:=fun hu=>k193 a0 hu
   k436 p0
  have k438:c 15 = 0 → c 51 ≠ 2 → c 50 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k98 a0 hu
   let p1:=nn (fun hu=>k69 p0 hu a1)
   let p2:=fun hu=>k207 a0 hu
   let p3:=fun hu=>k437 hu
   let p4:=fun hu=>k164 hu a4
   let p5:=fun hu=>k387 hu p2 p3 p4
   let p6:=fun hu=>k289 hu a2
   let p7:=fun hu=>k249 hu a2
   let p8:=nn (fun hu=>k397 p1 p5 p6 p7 hu p3 a3 a4)
   let p9:=fun hu=>k314 p8 hu
   let p10:=fun hu=>k251 hu p1
   let p11:=nn (fun hu=>k29 hu p10 p5)
   let p12:=fun hu=>k197 hu p11
   let p13:=nn (fun hu=>k5 p12 p3 hu)
   let p14:=fun hu=>k283 p13 hu
   let p15:=nn (fun hu=>k23 hu p9 p14)
   let p16:=fun hu=>k203 hu p15
   let p17:=fun hu=>k356 hu
   let p18:=fun hu=>k145 hu a0
   let p19:=nn (fun hu=>k13 p18 hu p7)
   let p20:=fun hu=>k85 p19 hu
   let p21:=fun hu=>k272 hu a4
   let p22:=nn (fun hu=>k25 hu p20 p21)
   let p23:=fun hu=>k106 p22 hu
   let p24:=fun hu=>k110 hu a3
   let p25:=fun hu=>k173 hu a4
   let p26:=nn (fun hu=>k399 a2 p23 hu p24 p25)
   let p27:=fun hu=>k239 p26 hu
   let p28:=fun hu=>k149 p8 hu
   let p29:=nn (fun hu=>k71 p27 p28 hu)
   let p30:=fun hu=>k88 hu p29
   k14 p16 p17 p30
  have k439:c 54 = 1 → c 37 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k354 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a2)
   let p2:=fun hu=>k277 p1 hu
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k112 hu a0
   let p5:=nn (fun hu=>k28 p3 p4 hu)
   let p6:=fun hu=>k337 p5 hu
   k47 p2 a1 p6
  have k440:c 48 = 0 → c 8 ≠ 0 → c 52 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k407 a0 hu a3
   let p1:=nn (fun hu=>k71 p0 hu a2)
   let p2:=fun hu=>k149 hu p1
   let p3:=fun hu=>k330 hu a0
   let p4:=nn (fun hu=>k55 p3 a3 hu)
   let p5:=fun hu=>k97 hu p4
   k12 a1 p2 p5
  have k441:c 15 = 1 → c 24 = 2 → c 50 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k99 a0 hu
   let p1:=fun hu=>k80 a1 hu
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=fun hu=>k250 hu p2
   let p4:=fun hu=>k289 hu a2
   let p5:=fun hu=>k155 hu a2
   let p6:=fun hu=>k359 hu
   let p7:=fun hu=>k91 a1 hu
   let p8:=nn (fun hu=>k45 p6 hu p7)
   let p9:=fun hu=>k341 p8 hu
   let p10:=fun hu=>k281 hu a2
   let p11:=fun hu=>k439 hu p9 p10
   let p12:=fun hu=>k437 hu
   let p13:=fun hu=>k409 p12 hu a3 a4
   let p14:=nn (fun hu=>k74 hu p11 p13)
   let p15:=fun hu=>k222 hu p14
   let p16:=fun hu=>k329 hu a2
   let p17:=nn (fun hu=>k31 p15 hu p16)
   let p18:=fun hu=>k178 p17 hu
   let p19:=fun hu=>k274 hu p14
   let p20:=fun hu=>k146 hu a0
   let p21:=fun hu=>k249 hu a2
   let p22:=nn (fun hu=>k13 hu p20 p21)
   let p23:=fun hu=>k84 p22 hu
   let p24:=fun hu=>k272 hu a4
   let p25:=nn (fun hu=>k25 p23 hu p24)
   let p26:=fun hu=>k107 p25 hu
   let p27:=nn (fun hu=>k48 hu p26 p4)
   let p28:=fun hu=>k253 hu p27
   let p29:=fun hu=>k173 hu a4
   let p30:=nn (fun hu=>k15 p28 hu p29)
   let p31:=fun hu=>k93 p30 hu
   let p32:=nn (fun hu=>k60 hu p31 p5)
   let p33:=fun hu=>k333 p32 hu
   let p34:=nn (fun hu=>k62 p33 p18 hu)
   let p35:=fun hu=>k241 p34 hu
   let p36:=nn (fun hu=>k71 p19 hu p35)
   let p37:=fun hu=>k149 hu p36
   let p38:=fun hu=>k396 hu p4 p5 p18 p37 p12 a3 a4
   let p39:=nn (fun hu=>k29 p3 hu p38)
   let p40:=fun hu=>k110 hu a3
   let p41:=fun hu=>k318 hu p34
   let p42:=nn (fun hu=>k17 hu p40 p41)
   let p43:=fun hu=>k139 hu p42
   let p44:=fun hu=>k181 hu a3
   let p45:=fun hu=>k440 hu p43 p35 p44
   let p46:=fun hu=>k257 hu p2
   let p47:=fun hu=>k191 p8 hu
   let p48:=nn (fun hu=>k52 p46 p47 hu)
   let p49:=fun hu=>k190 p48 hu
   let p50:=nn (fun hu=>k65 p45 hu p49)
   k339 p39 p50
  have k442:c 52 = 1 → c 24 = 2 → c 50 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k240 hu a0
   let p1:=fun hu=>k289 hu a2
   let p2:=fun hu=>k155 hu a2
   let p3:=fun hu=>k149 hu a0
   let p4:=fun hu=>k437 hu
   let p5:=fun hu=>k396 hu p1 p2 p0 p3 p4 a3 a4
   let p6:=fun hu=>k249 hu a2
   let p7:=fun hu=>k397 hu p5 p1 p6 p3 p4 a3 a4
   let p8:=fun hu=>k80 a1 hu
   let p9:=nn (fun hu=>k69 hu p7 p8)
   let p10:=fun hu=>k250 hu p9
   let p11:=nn (fun hu=>k29 p10 hu p5)
   let p12:=fun hu=>k339 p11 hu
   let p13:=fun hu=>k257 hu p9
   let p14:=fun hu=>k359 hu
   let p15:=fun hu=>k91 a1 hu
   let p16:=nn (fun hu=>k45 p14 hu p15)
   let p17:=fun hu=>k191 p16 hu
   let p18:=nn (fun hu=>k52 p13 p17 hu)
   let p19:=fun hu=>k190 p18 hu
   let p20:=nn (fun hu=>k65 hu p12 p19)
   let p21:=fun hu=>k72 a0 hu
   let p22:=fun hu=>k181 hu a3
   let p23:=nn (fun hu=>k440 p20 hu p21 p22)
   let p24:=fun hu=>k139 p23 hu
   let p25:=fun hu=>k110 hu a3
   let p26:=nn (fun hu=>k17 p24 p25 hu)
   let p27:=fun hu=>k318 p26 hu
   let p28:=nn (fun hu=>k62 hu p0 p27)
   let p29:=fun hu=>k333 hu p28
   let p30:=fun hu=>k267 p11 hu
   let p31:=fun hu=>k438 hu p8 a2 a3 a4
   let p32:=fun hu=>k441 hu a1 a2 a3 a4
   let p33:=nn (fun hu=>k20 p31 p32 hu)
   let p34:=fun hu=>k209 p33 hu
   let p35:=nn (fun hu=>k44 hu p30 p34)
   let p36:=fun hu=>k307 hu p35
   let p37:=fun hu=>k272 hu a4
   let p38:=nn (fun hu=>k25 p36 hu p37)
   let p39:=fun hu=>k107 p38 hu
   let p40:=nn (fun hu=>k48 hu p39 p1)
   let p41:=fun hu=>k253 hu p40
   let p42:=fun hu=>k173 hu a4
   let p43:=nn (fun hu=>k15 p41 hu p42)
   let p44:=fun hu=>k93 p43 hu
   k60 p29 p44 p2
  have k443:c 24 = 2 → c 50 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k359 hu
   let p2:=fun hu=>k91 a0 hu
   let p3:=nn (fun hu=>k45 p1 hu p2)
   let p4:=fun hu=>k341 p3 hu
   let p5:=fun hu=>k281 hu a1
   let p6:=fun hu=>k439 hu p4 p5
   let p7:=fun hu=>k437 hu
   let p8:=fun hu=>k409 p7 hu a2 a3
   let p9:=nn (fun hu=>k74 hu p6 p8)
   let p10:=fun hu=>k274 hu p9
   let p11:=fun hu=>k442 hu a0 a1 a2 a3
   let p12:=nn (fun hu=>k71 p10 p11 hu)
   let p13:=fun hu=>k88 hu p12
   let p14:=nn (fun hu=>k14 hu p0 p13)
   let p15:=fun hu=>k203 p14 hu
   let p16:=fun hu=>k222 hu p9
   let p17:=fun hu=>k329 hu a1
   let p18:=nn (fun hu=>k31 p16 hu p17)
   let p19:=fun hu=>k178 p18 hu
   let p20:=fun hu=>k241 hu p12
   let p21:=nn (fun hu=>k62 hu p19 p20)
   let p22:=fun hu=>k333 hu p21
   let p23:=fun hu=>k155 hu a1
   let p24:=nn (fun hu=>k60 p22 hu p23)
   let p25:=fun hu=>k93 hu p24
   let p26:=fun hu=>k173 hu a3
   let p27:=nn (fun hu=>k15 hu p25 p26)
   let p28:=fun hu=>k253 p27 hu
   let p29:=fun hu=>k289 hu a1
   let p30:=nn (fun hu=>k48 p28 hu p29)
   let p31:=fun hu=>k107 hu p30
   let p32:=fun hu=>k272 hu a3
   let p33:=nn (fun hu=>k25 hu p31 p32)
   let p34:=fun hu=>k307 p33 hu
   let p35:=fun hu=>k80 a0 hu
   let p36:=fun hu=>k438 hu p35 a1 a2 a3
   let p37:=fun hu=>k441 hu a0 a1 a2 a3
   let p38:=nn (fun hu=>k20 p36 p37 hu)
   let p39:=fun hu=>k209 p38 hu
   let p40:=nn (fun hu=>k44 p34 hu p39)
   let p41:=fun hu=>k267 hu p40
   let p42:=fun hu=>k164 hu a3
   let p43:=fun hu=>k387 hu p34 p7 p42
   let p44:=nn (fun hu=>k29 hu p41 p43)
   let p45:=fun hu=>k181 hu a2
   let p46:=fun hu=>k388 hu p44 p7 p45
   let p47:=fun hu=>k150 hu p12
   let p48:=nn (fun hu=>k12 p46 hu p47)
   let p49:=fun hu=>k314 p48 hu
   let p50:=nn (fun hu=>k386 p44 hu p15 p7)
   let p51:=fun hu=>k217 hu p50
   k23 p15 p49 p51
  have k444:c 47 = 0 → c 51 ≠ 2 → c 22 ≠ 0 → c 24 ≠ 2 → c 23 ≠ 2 → c 38 ≠ 2 → c 14 ≠ 2 → c 46 ≠ 2 → c 3 ≠ 2 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k333 hu a0
   let p1:=nn (fun hu=>k60 p0 hu a7)
   let p2:=fun hu=>k93 hu p1
   let p3:=fun hu=>k173 hu a10
   let p4:=nn (fun hu=>k15 hu p2 p3)
   let p5:=fun hu=>k253 p4 hu
   let p6:=nn (fun hu=>k48 p5 hu a5)
   let p7:=fun hu=>k107 hu p6
   let p8:=fun hu=>k272 hu a10
   let p9:=nn (fun hu=>k25 hu p7 p8)
   let p10:=fun hu=>k307 p9 hu
   let p11:=fun hu=>k437 hu
   let p12:=fun hu=>k164 hu a10
   let p13:=fun hu=>k387 hu p10 p11 p12
   let p14:=nn (fun hu=>k29 a2 hu p13)
   let p15:=fun hu=>k177 hu a0
   let p16:=nn (fun hu=>k31 p15 hu a4)
   let p17:=fun hu=>k223 p16 hu
   let p18:=nn (fun hu=>k74 hu p17 a9)
   let p19:=fun hu=>k353 hu p18
   let p20:=nn (fun hu=>k19 p19 hu a6)
   let p21:=fun hu=>k278 p20 hu
   let p22:=fun hu=>k364 hu a8 p21
   let p23:=nn (fun hu=>k32 hu p22 a3)
   let p24:=fun hu=>k78 p23 hu
   let p25:=nn (fun hu=>k69 p24 hu a1)
   k251 p14 p25
  have k445:c 41 = 1 → c 48 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=nn (fun hu=>k65 hu p0 a1)
   let p2:=fun hu=>k330 hu p1
   let p3:=fun hu=>k362 hu
   let p4:=fun hu=>k293 hu a0
   let p5:=nn (fun hu=>k34 p3 p4 hu)
   let p6:=fun hu=>k122 p5 hu
   k55 p2 a2 p6
  have k446:c 41 = 2 → c 22 ≠ 0 → c 47 ≠ 2 → c 24 ≠ 2 → c 23 ≠ 2 → c 38 ≠ 2 → c 14 ≠ 2 → c 46 ≠ 2 → c 3 ≠ 2 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k259 a0 hu
   let p1:=fun hu=>k444 hu p0 a1 a3 a4 a5 a6 a7 a8 a9 a10
   let p2:=nn (fun hu=>k62 p1 hu a2)
   let p3:=fun hu=>k178 hu p2
   let p4:=nn (fun hu=>k31 hu p3 a4)
   let p5:=fun hu=>k359 hu
   let p6:=fun hu=>k192 hu a0
   let p7:=nn (fun hu=>k45 p5 hu p6)
   let p8:=fun hu=>k341 p7 hu
   let p9:=fun hu=>k439 hu p8 a6
   let p10:=nn (fun hu=>k74 hu p9 a9)
   k222 p4 p10
  have k447:c 48 ≠ 2 → c 52 = 2 → c 50 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k88 hu a1
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k203 p2 hu
   let p4:=fun hu=>k437 hu
   let p5:=fun hu=>k386 hu a0 p3 p4
   let p6:=fun hu=>k181 hu a3
   let p7:=fun hu=>k445 hu a0 p6
   let p8:=fun hu=>k241 hu a1
   let p9:=fun hu=>k443 hu a2 a3 a4
   let p10:=fun hu=>k329 hu a2
   let p11:=fun hu=>k289 hu a2
   let p12:=fun hu=>k281 hu a2
   let p13:=fun hu=>k155 hu a2
   let p14:=fun hu=>k117 hu a2
   let p15:=fun hu=>k276 a1 hu
   let p16:=fun hu=>k446 hu p5 p8 p9 p10 p11 p12 p13 p14 p15 a4
   let p17:=nn (fun hu=>k52 hu p7 p16)
   let p18:=fun hu=>k188 p17 hu
   let p19:=nn (fun hu=>k65 p18 hu a0)
   let p20:=fun hu=>k339 hu p19
   let p21:=nn (fun hu=>k29 p5 p20 hu)
   let p22:=fun hu=>k252 p21 hu
   let p23:=fun hu=>k444 hu p22 p5 p9 p10 p11 p12 p13 p14 p15 a4
   let p24:=nn (fun hu=>k62 p23 hu p8)
   let p25:=fun hu=>k178 hu p24
   let p26:=nn (fun hu=>k31 hu p25 p10)
   let p27:=fun hu=>k222 p26 hu
   let p28:=nn (fun hu=>k74 p27 hu p15)
   let p29:=fun hu=>k257 p17 hu
   let p30:=nn (fun hu=>k69 p29 hu p22)
   let p31:=fun hu=>k79 hu p30
   let p32:=nn (fun hu=>k32 hu p31 p9)
   let p33:=fun hu=>k302 hu p32
   let p34:=nn (fun hu=>k6 p33 hu p14)
   let p35:=fun hu=>k201 p34 hu
   k439 p28 p35 p12
  have k448:c 52 = 2 → c 50 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k181 hu a2
   let p1:=nn (fun hu=>k447 hu a0 a1 a2 a3)
   let p2:=fun hu=>k332 hu p1
   let p3:=nn (fun hu=>k55 hu p0 p2)
   let p4:=fun hu=>k95 hu p3
   let p5:=fun hu=>k356 hu
   let p6:=fun hu=>k88 hu a0
   let p7:=nn (fun hu=>k14 hu p5 p6)
   let p8:=fun hu=>k203 p7 hu
   let p9:=fun hu=>k217 hu p1
   let p10:=nn (fun hu=>k23 p8 hu p9)
   let p11:=fun hu=>k314 hu p10
   let p12:=fun hu=>k150 hu a0
   k12 p4 p11 p12
  have k449:c 52 = 0 → c 54 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k274 a0 hu
   let p2:=nn (fun hu=>k74 p1 hu a1)
   let p3:=fun hu=>k112 hu p2
   let p4:=fun hu=>k87 hu a0
   let p5:=fun hu=>k356 hu
   let p6:=nn (fun hu=>k14 p4 p5 hu)
   let p7:=fun hu=>k211 p6 hu
   k28 p0 p3 p7
  have k450:c 50 = 2 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k117 hu a0
   let p1:=fun hu=>k437 hu
   let p2:=fun hu=>k409 p1 hu a1 a2
   let p3:=fun hu=>k449 hu p2
   let p4:=fun hu=>k448 hu a0 a1 a2
   let p5:=nn (fun hu=>k71 p3 hu p4)
   let p6:=fun hu=>k275 p5 hu
   let p7:=nn (fun hu=>k74 hu p6 p2)
   let p8:=fun hu=>k353 hu p7
   let p9:=fun hu=>k281 hu a0
   let p10:=nn (fun hu=>k19 p8 hu p9)
   let p11:=fun hu=>k278 p10 hu
   let p12:=fun hu=>k364 hu p0 p11
   let p13:=fun hu=>k443 hu a0 a1 a2
   let p14:=nn (fun hu=>k32 hu p12 p13)
   let p15:=fun hu=>k78 p14 hu
   let p16:=fun hu=>k289 hu a0
   let p17:=fun hu=>k155 hu a0
   let p18:=fun hu=>k240 hu p5
   let p19:=fun hu=>k149 hu p5
   let p20:=fun hu=>k396 hu p16 p17 p18 p19 p1 a1 a2
   let p21:=fun hu=>k249 hu a0
   let p22:=fun hu=>k397 hu p20 p16 p21 p19 p1 a1 a2
   let p23:=nn (fun hu=>k69 p15 p22 hu)
   let p24:=fun hu=>k181 hu a1
   let p25:=fun hu=>k383 hu p23 p1 p24
   let p26:=nn (fun hu=>k12 p25 p19 hu)
   let p27:=fun hu=>k272 hu a2
   let p28:=nn (fun hu=>k405 a0 p13 hu p22 p11 p27)
   let p29:=fun hu=>k254 hu p28
   let p30:=fun hu=>k173 hu a2
   let p31:=nn (fun hu=>k15 hu p29 p30)
   let p32:=fun hu=>k159 p31 hu
   let p33:=fun hu=>k110 hu a1
   let p34:=nn (fun hu=>k17 p32 p33 hu)
   k141 p26 p34
  have k451:c 13 = 0 → c 23 ≠ 0 → c 47 ≠ 1 → c 50 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k316 a0 hu
   let p1:=nn (fun hu=>k62 p0 a2 hu)
   let p2:=fun hu=>k179 hu p1
   let p3:=nn (fun hu=>k31 a1 hu p2)
   let p4:=nn (fun hu=>k389 a0 hu a2 a4)
   let p5:=fun hu=>k153 p4 hu
   let p6:=nn (fun hu=>k67 p5 hu a3)
   k328 p3 p6
  have k452:c 50 = 0 → c 52 = 1 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k437 hu
   let p2:=fun hu=>k390 a0 hu a1 p1 a2 a3
   let p3:=fun hu=>k149 hu a1
   let p4:=fun hu=>k153 hu a0
   let p5:=fun hu=>k240 hu a1
   let p6:=fun hu=>k173 hu a3
   let p7:=fun hu=>k389 hu p4 p5 p6
   let p8:=fun hu=>k110 hu a2
   let p9:=nn (fun hu=>k17 p7 p8 hu)
   let p10:=fun hu=>k141 hu p9
   let p11:=nn (fun hu=>k12 hu p3 p10)
   let p12:=fun hu=>k181 hu a2
   let p13:=fun hu=>k383 p11 hu p1 p12
   let p14:=nn (fun hu=>k69 hu p2 p13)
   let p15:=fun hu=>k78 hu p14
   let p16:=nn (fun hu=>k393 a0 hu p13 a1 p1 a2 a3)
   let p17:=fun hu=>k286 hu p16
   let p18:=nn (fun hu=>k32 p15 hu p17)
   let p19:=fun hu=>k90 p18 hu
   let p20:=fun hu=>k257 hu p14
   let p21:=fun hu=>k95 p11 hu
   let p22:=nn (fun hu=>k55 p21 p12 hu)
   let p23:=fun hu=>k332 p22 hu
   let p24:=fun hu=>k445 hu p23 p12
   let p25:=nn (fun hu=>k52 p20 p24 hu)
   let p26:=fun hu=>k192 hu p25
   k45 p0 p19 p26
  have k453:c 51 = 0 → c 24 ≠ 2 → c 41 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k78 hu a0
   let p2:=nn (fun hu=>k32 p1 hu a1)
   let p3:=fun hu=>k90 p2 hu
   let p4:=fun hu=>k257 hu a0
   let p5:=nn (fun hu=>k52 p4 a2 hu)
   let p6:=fun hu=>k192 hu p5
   k45 p0 p3 p6
  have k454:c 24 ≠ 2 → c 32 ≠ 1 → c 41 ≠ 1 → c 22 ≠ 0 → c 51 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k453 hu a0 a2
   let p1:=nn (fun hu=>k69 p0 hu a4)
   let p2:=fun hu=>k251 hu p1
   let p3:=nn (fun hu=>k29 a3 p2 hu)
   let p4:=fun hu=>k437 hu
   let p5:=nn (fun hu=>k387 p3 hu p4 a5)
   let p6:=fun hu=>k207 hu p5
   let p7:=fun hu=>k99 hu p1
   let p8:=fun hu=>k79 hu p1
   let p9:=nn (fun hu=>k32 hu p8 a0)
   let p10:=fun hu=>k284 p9 hu
   let p11:=nn (fun hu=>k42 p10 a1 hu)
   let p12:=fun hu=>k321 hu p11
   k20 p6 p7 p12
  have k455:c 52 = 1 → c 55 = 1 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k452 hu a0 a1 a2
   let p1:=fun hu=>k450 hu a1 a2
   let p2:=nn (fun hu=>k67 p0 hu p1)
   let p3:=fun hu=>k116 hu p2
   let p4:=fun hu=>k157 hu p2
   let p5:=fun hu=>k149 hu a0
   let p6:=fun hu=>k275 a0 hu
   let p7:=fun hu=>k437 hu
   let p8:=fun hu=>k409 p7 hu a1 a2
   let p9:=nn (fun hu=>k74 hu p6 p8)
   let p10:=fun hu=>k222 hu p9
   let p11:=fun hu=>k240 hu a0
   let p12:=fun hu=>k173 hu a2
   let p13:=fun hu=>k451 hu p10 p11 p1 p12
   let p14:=fun hu=>k110 hu a1
   let p15:=nn (fun hu=>k17 p13 p14 hu)
   let p16:=fun hu=>k141 hu p15
   let p17:=nn (fun hu=>k12 hu p5 p16)
   let p18:=fun hu=>k95 p17 hu
   let p19:=fun hu=>k181 hu a1
   let p20:=nn (fun hu=>k55 p18 p19 hu)
   let p21:=fun hu=>k332 p20 hu
   let p22:=fun hu=>k445 hu p21 p19
   let p23:=fun hu=>k388 p17 hu p7 p19
   let p24:=fun hu=>k383 p17 hu p7 p19
   let p25:=fun hu=>k164 hu a2
   let p26:=nn (fun hu=>k454 hu p4 p22 p23 p24 p25)
   let p27:=fun hu=>k304 hu p26
   let p28:=nn (fun hu=>k6 hu p3 p27)
   let p29:=fun hu=>k200 p28 hu
   let p30:=fun hu=>k359 hu
   let p31:=fun hu=>k91 p26 hu
   let p32:=nn (fun hu=>k45 p30 hu p31)
   let p33:=fun hu=>k341 p32 hu
   let p34:=fun hu=>k353 hu p9
   let p35:=fun hu=>k280 hu p2
   let p36:=nn (fun hu=>k19 p34 p35 hu)
   let p37:=fun hu=>k279 p36 hu
   k47 p29 p33 p37
  have k456:c 50 = 1 → c 24 = 2 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k280 hu a0
   let p1:=fun hu=>k116 hu a0
   let p2:=fun hu=>k304 hu a1
   let p3:=nn (fun hu=>k6 hu p1 p2)
   let p4:=fun hu=>k200 p3 hu
   let p5:=fun hu=>k359 hu
   let p6:=fun hu=>k91 a1 hu
   let p7:=nn (fun hu=>k45 p5 hu p6)
   let p8:=fun hu=>k341 p7 hu
   let p9:=nn (fun hu=>k47 p4 p8 hu)
   let p10:=fun hu=>k279 hu p9
   let p11:=nn (fun hu=>k19 hu p0 p10)
   let p12:=fun hu=>k439 hu p8 p10
   let p13:=nn (fun hu=>k74 hu p12 a2)
   k353 p11 p13
  have k457:c 34 = 0 → c 15 ≠ 1 → c 10 ≠ 0 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k307 hu a0
   let p1:=nn (fun hu=>k25 p0 hu a3)
   let p2:=fun hu=>k85 hu p1
   let p3:=fun hu=>k207 hu a0
   let p4:=nn (fun hu=>k20 p3 a1 hu)
   let p5:=fun hu=>k147 hu p4
   k13 a2 p2 p5
  have k458:c 22 = 1 → c 34 ≠ 0 → c 15 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k69 hu p0 a3)
   let p2:=fun hu=>k98 hu p1
   let p3:=fun hu=>k267 a0 hu
   let p4:=nn (fun hu=>k44 a1 p3 hu)
   let p5:=fun hu=>k209 hu p4
   k20 p2 a2 p5
  have k459:c 22 = 0 → c 17 ≠ 0 → c 8 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k388 hu a0 p0 a3
   let p2:=nn (fun hu=>k12 p1 hu a2)
   let p3:=fun hu=>k197 hu a0
   let p4:=nn (fun hu=>k5 p3 p0 hu)
   let p5:=fun hu=>k283 p4 hu
   let p6:=nn (fun hu=>k23 a1 hu p5)
   k314 p2 p6
  have k460:c 48 = 2 → c 17 ≠ 0 → c 8 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k332 hu a0
   let p1:=nn (fun hu=>k55 hu a3 p0)
   let p2:=fun hu=>k95 hu p1
   let p3:=fun hu=>k217 hu a0
   let p4:=nn (fun hu=>k23 a1 hu p3)
   let p5:=fun hu=>k314 hu p4
   k12 p2 p5 a2
  have k461:c 22 = 1 → c 41 ≠ 1 → c 48 ≠ 2 → c 50 ≠ 2 → c 54 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=fun hu=>k339 a0 hu
   let p2:=nn (fun hu=>k65 hu p1 a2)
   let p3:=fun hu=>k188 hu p2
   let p4:=nn (fun hu=>k52 p3 a1 hu)
   let p5:=fun hu=>k259 p4 hu
   let p6:=nn (fun hu=>k69 hu p0 p5)
   let p7:=nn (fun hu=>k453 p6 hu a1)
   let p8:=fun hu=>k456 hu p7 a4
   let p9:=nn (fun hu=>k67 hu p8 a3)
   let p10:=fun hu=>k156 hu p9
   let p11:=fun hu=>k286 p7 hu
   let p12:=nn (fun hu=>k42 p10 hu p11)
   let p13:=fun hu=>k320 hu p12
   let p14:=fun hu=>k247 hu p9
   let p15:=fun hu=>k457 hu p13 p14 a5
   k458 a0 p15 p13 p5
  have k462:c 32 = 1 → c 34 = 0 → c 50 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k320 hu a0
   let p1:=nn (fun hu=>k457 a1 p0 hu a3)
   let p2:=fun hu=>k157 a0 hu
   let p3:=nn (fun hu=>k67 hu p2 a2)
   k247 p1 p3
  have k463:c 55 = 1 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k437 hu
   let p2:=fun hu=>k409 p1 hu a0 a1
   let p3:=fun hu=>k449 hu p2
   let p4:=fun hu=>k455 hu a0 a1
   let p5:=nn (fun hu=>k71 p3 p4 hu)
   let p6:=fun hu=>k88 hu p5
   let p7:=nn (fun hu=>k14 hu p0 p6)
   let p8:=fun hu=>k203 p7 hu
   let p9:=fun hu=>k150 hu p5
   let p10:=fun hu=>k181 hu a0
   let p11:=fun hu=>k459 hu p8 p9 p10
   let p12:=fun hu=>k460 hu p8 p9 p10
   let p13:=fun hu=>k445 hu p12 p10
   let p14:=fun hu=>k450 hu a0 a1
   let p15:=fun hu=>k272 hu a1
   let p16:=fun hu=>k461 hu p13 p12 p14 p2 p15
   let p17:=nn (fun hu=>k29 p11 p16 hu)
   let p18:=fun hu=>k164 hu a1
   let p19:=nn (fun hu=>k387 p17 hu p1 p18)
   let p20:=fun hu=>k462 hu p19 p14 p15
   let p21:=fun hu=>k252 p17 hu
   let p22:=nn (fun hu=>k454 hu p20 p13 p11 p21 p18)
   let p23:=fun hu=>k456 hu p22 p2
   let p24:=nn (fun hu=>k67 hu p23 p14)
   let p25:=fun hu=>k156 hu p24
   let p26:=fun hu=>k286 p22 hu
   k42 p25 p20 p26
  have k464:c 50 = 2 → c 37 ≠ 1 → c 38 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k289 hu a0
   let p1:=nn (fun hu=>k48 hu a2 p0)
   let p2:=fun hu=>k253 hu p1
   let p3:=fun hu=>k173 hu a3
   let p4:=nn (fun hu=>k15 p2 hu p3)
   let p5:=fun hu=>k93 p4 hu
   let p6:=fun hu=>k155 hu a0
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k333 p7 hu
   let p9:=fun hu=>k463 hu a3
   let p10:=fun hu=>k144 hu a3
   let p11:=nn (fun hu=>k76 hu p9 p10)
   let p12:=fun hu=>k109 hu p11
   let p13:=fun hu=>k160 p4 hu
   let p14:=nn (fun hu=>k17 p12 p13 hu)
   let p15:=fun hu=>k318 p14 hu
   let p16:=nn (fun hu=>k62 p8 hu p15)
   let p17:=fun hu=>k240 p16 hu
   let p18:=fun hu=>k178 hu p16
   let p19:=fun hu=>k329 hu a0
   let p20:=nn (fun hu=>k31 hu p18 p19)
   let p21:=fun hu=>k222 p20 hu
   let p22:=fun hu=>k281 hu a0
   let p23:=fun hu=>k439 hu a1 p22
   let p24:=nn (fun hu=>k74 p21 p23 hu)
   let p25:=fun hu=>k276 hu p24
   let p26:=nn (fun hu=>k71 hu p17 p25)
   let p27:=fun hu=>k87 hu p26
   let p28:=fun hu=>k356 hu
   let p29:=nn (fun hu=>k14 p27 p28 hu)
   let p30:=fun hu=>k362 hu
   let p31:=fun hu=>k322 hu p11
   let p32:=fun hu=>k358 hu
   let p33:=nn (fun hu=>k50 p31 p32 hu)
   let p34:=fun hu=>k221 hu p33
   let p35:=nn (fun hu=>k34 p30 hu p34)
   let p36:=fun hu=>k121 p35 hu
   let p37:=fun hu=>k407 hu p26 p36
   let p38:=fun hu=>k437 hu
   let p39:=nn (fun hu=>k408 p37 hu a3 p8 p38 p24 p13)
   k204 p29 p39
  have k465:c 47 = 2 → c 46 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu a0
   let p1:=nn (fun hu=>k60 hu a1 p0)
   let p2:=fun hu=>k92 hu p1
   let p3:=fun hu=>k173 hu a2
   let p4:=nn (fun hu=>k15 p2 hu p3)
   let p5:=fun hu=>k463 hu a2
   let p6:=fun hu=>k144 hu a2
   let p7:=nn (fun hu=>k76 hu p5 p6)
   let p8:=fun hu=>k109 hu p7
   let p9:=fun hu=>k318 hu a0
   let p10:=nn (fun hu=>k17 p8 hu p9)
   k160 p4 p10
  have k466:c 32 ≠ 1 → c 22 = 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k463 hu a2
   let p2:=fun hu=>k144 hu a2
   let p3:=nn (fun hu=>k76 hu p1 p2)
   let p4:=fun hu=>k322 hu p3
   let p5:=fun hu=>k358 hu
   let p6:=nn (fun hu=>k50 p4 p5 hu)
   let p7:=fun hu=>k221 hu p6
   let p8:=nn (fun hu=>k34 p0 hu p7)
   let p9:=fun hu=>k293 p8 hu
   let p10:=fun hu=>k30 hu a1
   let p11:=fun hu=>k252 a1 hu
   let p12:=fun hu=>k164 hu a2
   let p13:=nn (fun hu=>k454 hu a0 p9 p10 p11 p12)
   let p14:=fun hu=>k286 p13 hu
   let p15:=nn (fun hu=>k42 hu a0 p14)
   let p16:=fun hu=>k156 p15 hu
   let p17:=fun hu=>k359 hu
   let p18:=fun hu=>k91 p13 hu
   let p19:=nn (fun hu=>k45 p17 hu p18)
   let p20:=fun hu=>k341 p19 hu
   let p21:=fun hu=>k437 hu
   let p22:=nn (fun hu=>k387 a1 hu p21 p12)
   let p23:=fun hu=>k307 hu p22
   let p24:=fun hu=>k272 hu a2
   let p25:=nn (fun hu=>k25 p23 hu p24)
   let p26:=fun hu=>k107 p25 hu
   let p27:=fun hu=>k464 hu p20 p26 a2
   let p28:=nn (fun hu=>k67 p16 hu p27)
   let p29:=fun hu=>k328 hu p28
   let p30:=nn (fun hu=>k456 p28 p13 hu)
   let p31:=fun hu=>k224 hu p30
   let p32:=nn (fun hu=>k31 hu p29 p31)
   let p33:=fun hu=>k177 p32 hu
   let p34:=fun hu=>k154 hu p28
   let p35:=fun hu=>k465 hu p34 a2
   let p36:=nn (fun hu=>k62 p33 hu p35)
   let p37:=fun hu=>k240 p36 hu
   let p38:=fun hu=>k276 hu p30
   let p39:=nn (fun hu=>k71 hu p37 p38)
   let p40:=fun hu=>k87 hu p39
   let p41:=fun hu=>k356 hu
   let p42:=nn (fun hu=>k14 p40 p41 hu)
   let p43:=fun hu=>k121 p8 hu
   let p44:=fun hu=>k407 hu p39 p43
   let p45:=fun hu=>k317 hu p36
   let p46:=nn (fun hu=>k408 p44 hu a2 p33 p21 p30 p45)
   k204 p42 p46
  have k467:c 22 = 2 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k466 hu a0 a1)
   let p1:=fun hu=>k437 hu
   let p2:=fun hu=>k164 hu a1
   let p3:=nn (fun hu=>k387 a0 hu p1 p2)
   let p4:=fun hu=>k272 hu a1
   let p5:=nn (fun hu=>k462 p0 p3 hu p4)
   let p6:=fun hu=>k320 hu p0
   let p7:=nn (fun hu=>k457 p3 p6 hu p4)
   let p8:=fun hu=>k84 p7 hu
   let p9:=nn (fun hu=>k25 p8 hu p4)
   let p10:=fun hu=>k107 p9 hu
   let p11:=nn (fun hu=>k464 p5 hu p10 a1)
   let p12:=fun hu=>k201 hu p11
   let p13:=fun hu=>k117 hu p5
   let p14:=nn (fun hu=>k6 hu p12 p13)
   let p15:=fun hu=>k302 p14 hu
   let p16:=fun hu=>k285 hu p0
   let p17:=fun hu=>k359 hu
   let p18:=fun hu=>k341 hu p11
   let p19:=nn (fun hu=>k45 p17 p18 hu)
   let p20:=fun hu=>k91 hu p19
   k32 p15 p16 p20
  have k468:c 37 = 1 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k463 hu a1
   let p1:=fun hu=>k144 hu a1
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k180 hu p2
   let p4:=fun hu=>k362 hu
   let p5:=fun hu=>k322 hu p2
   let p6:=fun hu=>k358 hu
   let p7:=nn (fun hu=>k50 p5 p6 hu)
   let p8:=fun hu=>k221 hu p7
   let p9:=nn (fun hu=>k34 p4 hu p8)
   let p10:=fun hu=>k121 p9 hu
   let p11:=nn (fun hu=>k55 p3 p10 hu)
   let p12:=fun hu=>k332 p11 hu
   let p13:=fun hu=>k356 hu
   let p14:=fun hu=>k360 hu
   let p15:=fun hu=>k336 hu a0
   let p16:=nn (fun hu=>k28 p14 p15 hu)
   let p17:=fun hu=>k211 hu p16
   let p18:=nn (fun hu=>k14 hu p13 p17)
   let p19:=fun hu=>k203 p18 hu
   let p20:=fun hu=>k437 hu
   let p21:=fun hu=>k386 hu p12 p19 p20
   let p22:=fun hu=>k467 hu a1
   let p23:=nn (fun hu=>k29 p21 hu p22)
   let p24:=fun hu=>k293 p9 hu
   let p25:=fun hu=>k359 hu
   let p26:=fun hu=>k341 hu a0
   let p27:=nn (fun hu=>k45 p25 p26 hu)
   let p28:=fun hu=>k192 p27 hu
   let p29:=nn (fun hu=>k52 hu p24 p28)
   let p30:=fun hu=>k188 p29 hu
   let p31:=nn (fun hu=>k65 p30 hu p12)
   k339 p23 p31
  have k469:c 22 = 0 → c 50 = 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k468 hu a2
   let p1:=nn (fun hu=>k464 a1 p0 hu a2)
   let p2:=fun hu=>k49 hu p1
   let p3:=fun hu=>k437 hu
   let p4:=fun hu=>k362 hu
   let p5:=fun hu=>k463 hu a2
   let p6:=fun hu=>k144 hu a2
   let p7:=nn (fun hu=>k76 hu p5 p6)
   let p8:=fun hu=>k322 hu p7
   let p9:=fun hu=>k358 hu
   let p10:=nn (fun hu=>k50 p8 p9 hu)
   let p11:=fun hu=>k221 hu p10
   let p12:=nn (fun hu=>k34 p4 hu p11)
   let p13:=fun hu=>k121 p12 hu
   let p14:=fun hu=>k388 hu a0 p3 p13
   let p15:=fun hu=>k180 hu p7
   let p16:=nn (fun hu=>k55 p15 p13 hu)
   let p17:=fun hu=>k97 hu p16
   let p18:=nn (fun hu=>k12 p14 hu p17)
   let p19:=fun hu=>k140 p18 hu
   let p20:=fun hu=>k173 hu a2
   let p21:=nn (fun hu=>k399 a1 p2 hu p19 p20)
   let p22:=fun hu=>k239 p21 hu
   let p23:=fun hu=>k149 p18 hu
   let p24:=fun hu=>k332 p16 hu
   let p25:=nn (fun hu=>k386 a0 p24 hu p3)
   let p26:=fun hu=>k203 hu p25
   let p27:=fun hu=>k356 hu
   let p28:=nn (fun hu=>k14 p26 p27 hu)
   let p29:=fun hu=>k88 p28 hu
   k71 p22 p23 p29
  have k470:c 50 = 2 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k469 hu a0 a1
   let p1:=fun hu=>k467 hu a1
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k339 p2 hu
   let p4:=fun hu=>k463 hu a1
   let p5:=fun hu=>k144 hu a1
   let p6:=nn (fun hu=>k76 hu p4 p5)
   let p7:=fun hu=>k180 hu p6
   let p8:=fun hu=>k362 hu
   let p9:=fun hu=>k322 hu p6
   let p10:=fun hu=>k358 hu
   let p11:=nn (fun hu=>k50 p9 p10 hu)
   let p12:=fun hu=>k221 hu p11
   let p13:=nn (fun hu=>k34 p8 hu p12)
   let p14:=fun hu=>k121 p13 hu
   let p15:=nn (fun hu=>k55 p7 p14 hu)
   let p16:=fun hu=>k332 p15 hu
   let p17:=nn (fun hu=>k65 hu p3 p16)
   let p18:=fun hu=>k188 hu p17
   let p19:=fun hu=>k293 p13 hu
   let p20:=fun hu=>k468 hu a1
   let p21:=nn (fun hu=>k464 a0 p20 hu a1)
   let p22:=fun hu=>k107 hu p21
   let p23:=fun hu=>k272 hu a1
   let p24:=nn (fun hu=>k25 hu p22 p23)
   let p25:=fun hu=>k307 p24 hu
   let p26:=fun hu=>k84 hu p24
   let p27:=fun hu=>k249 hu a0
   let p28:=nn (fun hu=>k13 p26 hu p27)
   let p29:=fun hu=>k146 p28 hu
   let p30:=nn (fun hu=>k458 p2 p25 p29 hu)
   let p31:=fun hu=>k259 hu p30
   k52 p18 p19 p31
  have k471:c 50 = 1 → c 22 = 1 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k328 hu a0
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k463 hu a2
   let p3:=fun hu=>k144 hu a2
   let p4:=nn (fun hu=>k76 hu p2 p3)
   let p5:=fun hu=>k322 hu p4
   let p6:=fun hu=>k358 hu
   let p7:=nn (fun hu=>k50 p5 p6 hu)
   let p8:=fun hu=>k221 hu p7
   let p9:=nn (fun hu=>k34 p1 hu p8)
   let p10:=fun hu=>k293 p9 hu
   let p11:=fun hu=>k180 hu p4
   let p12:=fun hu=>k121 p9 hu
   let p13:=nn (fun hu=>k55 p11 p12 hu)
   let p14:=fun hu=>k332 p13 hu
   let p15:=fun hu=>k68 a0 hu
   let p16:=fun hu=>k272 hu a2
   let p17:=nn (fun hu=>k461 a1 p10 p14 p15 hu p16)
   let p18:=fun hu=>k224 hu p17
   let p19:=nn (fun hu=>k31 hu p0 p18)
   let p20:=fun hu=>k177 p19 hu
   let p21:=fun hu=>k339 a1 hu
   let p22:=nn (fun hu=>k65 hu p21 p14)
   let p23:=fun hu=>k407 p22 hu p12
   let p24:=fun hu=>k276 hu p17
   let p25:=nn (fun hu=>k71 p23 hu p24)
   let p26:=fun hu=>k240 hu p25
   let p27:=fun hu=>k154 hu a0
   let p28:=fun hu=>k465 hu p27 a2
   k62 p20 p26 p28
  have k472:c 22 = 1 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k471 hu a0 a1
   let p1:=fun hu=>k470 hu a1
   let p2:=nn (fun hu=>k67 hu p0 p1)
   let p3:=fun hu=>k156 hu p2
   let p4:=fun hu=>k251 a0 hu
   let p5:=fun hu=>k339 a0 hu
   let p6:=fun hu=>k463 hu a1
   let p7:=fun hu=>k144 hu a1
   let p8:=nn (fun hu=>k76 hu p6 p7)
   let p9:=fun hu=>k180 hu p8
   let p10:=fun hu=>k362 hu
   let p11:=fun hu=>k322 hu p8
   let p12:=fun hu=>k358 hu
   let p13:=nn (fun hu=>k50 p11 p12 hu)
   let p14:=fun hu=>k221 hu p13
   let p15:=nn (fun hu=>k34 p10 hu p14)
   let p16:=fun hu=>k121 p15 hu
   let p17:=nn (fun hu=>k55 p9 p16 hu)
   let p18:=fun hu=>k332 p17 hu
   let p19:=nn (fun hu=>k65 hu p5 p18)
   let p20:=fun hu=>k188 hu p19
   let p21:=fun hu=>k293 p15 hu
   let p22:=nn (fun hu=>k52 p20 p21 hu)
   let p23:=fun hu=>k259 p22 hu
   let p24:=nn (fun hu=>k69 hu p4 p23)
   let p25:=nn (fun hu=>k453 p24 hu p21)
   let p26:=fun hu=>k286 p25 hu
   let p27:=nn (fun hu=>k42 p3 hu p26)
   let p28:=fun hu=>k320 hu p27
   let p29:=fun hu=>k247 hu p2
   let p30:=fun hu=>k272 hu a1
   let p31:=fun hu=>k457 hu p28 p29 p30
   k458 a0 p31 p28 p23
  have k473:c 56 = 2 → False :=fun a0=>
   let p0:=fun hu=>k472 hu a0
   let p1:=fun hu=>k467 hu a0
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k437 hu
   let p4:=fun hu=>k362 hu
   let p5:=fun hu=>k463 hu a0
   let p6:=fun hu=>k144 hu a0
   let p7:=nn (fun hu=>k76 hu p5 p6)
   let p8:=fun hu=>k322 hu p7
   let p9:=fun hu=>k358 hu
   let p10:=nn (fun hu=>k50 p8 p9 hu)
   let p11:=fun hu=>k221 hu p10
   let p12:=nn (fun hu=>k34 p4 hu p11)
   let p13:=fun hu=>k121 p12 hu
   let p14:=fun hu=>k388 hu p2 p3 p13
   let p15:=fun hu=>k180 hu p7
   let p16:=nn (fun hu=>k55 p15 p13 hu)
   let p17:=fun hu=>k97 hu p16
   let p18:=nn (fun hu=>k12 p14 hu p17)
   let p19:=fun hu=>k149 p18 hu
   let p20:=fun hu=>k332 p16 hu
   let p21:=nn (fun hu=>k386 p2 p20 hu p3)
   let p22:=fun hu=>k203 hu p21
   let p23:=fun hu=>k356 hu
   let p24:=nn (fun hu=>k14 p22 p23 hu)
   let p25:=fun hu=>k88 p24 hu
   let p26:=nn (fun hu=>k71 hu p19 p25)
   let p27:=fun hu=>k266 p2 hu
   let p28:=fun hu=>k338 p2 hu
   let p29:=fun hu=>k197 hu p2
   let p30:=nn (fun hu=>k5 p29 p3 hu)
   let p31:=fun hu=>k283 p30 hu
   let p32:=fun hu=>k239 hu p26
   let p33:=fun hu=>k140 p18 hu
   let p34:=fun hu=>k403 p27 p28 p31 p32 p3 hu p33 a0
   k449 p26 p34
  have k474:c 12 ≠ 2 → c 47 ≠ 0 → c 23 ≠ 2 → c 43 ≠ 1 → c 8 ≠ 0 → c 50 = 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k401 a5 a1 a2 hu a0)
   let p1:=fun hu=>k160 hu p0
   let p2:=nn (fun hu=>k15 hu p1 a0)
   let p3:=fun hu=>k171 p2 hu
   let p4:=fun hu=>k473 hu
   let p5:=nn (fun hu=>k77 p3 hu p4)
   let p6:=fun hu=>k163 hu p5
   let p7:=nn (fun hu=>k2 hu p6 a6)
   let p8:=fun hu=>k151 p7 hu
   let p9:=fun hu=>k358 hu
   let p10:=fun hu=>k140 hu p0
   let p11:=nn (fun hu=>k12 a4 p10 hu)
   let p12:=fun hu=>k97 p11 hu
   let p13:=nn (fun hu=>k55 hu a3 p12)
   let p14:=fun hu=>k180 p13 hu
   let p15:=fun hu=>k110 p0 hu
   let p16:=nn (fun hu=>k76 p14 p15 hu)
   let p17:=fun hu=>k323 hu p16
   k50 p8 p9 p17
  have k475:c 47 ≠ 0 → c 23 ≠ 2 → c 43 ≠ 1 → c 8 ≠ 0 → c 20 ≠ 2 → c 50 = 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k287 hu a5
   let p1:=nn (fun hu=>k474 hu a0 a1 a2 a3 a5 a6)
   let p2:=fun hu=>k255 p1 hu
   let p3:=nn (fun hu=>k48 p0 hu p2)
   let p4:=fun hu=>k107 hu p3
   let p5:=nn (fun hu=>k25 hu p4 a4)
   let p6:=fun hu=>k270 p5 hu
   let p7:=fun hu=>k473 hu
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=fun hu=>k143 hu p8
   let p10:=fun hu=>k163 hu p8
   let p11:=nn (fun hu=>k2 hu p10 a6)
   let p12:=fun hu=>k151 p11 hu
   let p13:=fun hu=>k358 hu
   let p14:=nn (fun hu=>k50 p12 p13 hu)
   let p15:=fun hu=>k323 p14 hu
   let p16:=nn (fun hu=>k76 hu p9 p15)
   let p17:=fun hu=>k109 hu p16
   let p18:=fun hu=>k161 p1 hu
   let p19:=nn (fun hu=>k17 p17 hu p18)
   let p20:=fun hu=>k140 hu p19
   let p21:=fun hu=>k180 hu p16
   let p22:=nn (fun hu=>k55 p21 a2 hu)
   let p23:=fun hu=>k97 hu p22
   k12 a3 p20 p23
  have k476:c 47 = 0 → c 52 ≠ 2 → c 43 ≠ 1 → c 8 ≠ 0 → c 20 ≠ 2 → c 38 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k239 a0 hu
   let p2:=nn (fun hu=>k71 p1 hu a1)
   let p3:=fun hu=>k149 hu p2
   let p4:=nn (fun hu=>k12 a3 p3 hu)
   let p5:=fun hu=>k97 p4 hu
   let p6:=nn (fun hu=>k55 hu a2 p5)
   let p7:=fun hu=>k180 p6 hu
   let p8:=fun hu=>k316 hu a0
   let p9:=fun hu=>k141 p4 hu
   let p10:=nn (fun hu=>k17 p8 hu p9)
   let p11:=fun hu=>k110 p10 hu
   let p12:=nn (fun hu=>k76 p7 p11 hu)
   let p13:=fun hu=>k323 hu p12
   let p14:=nn (fun hu=>k50 hu p0 p13)
   let p15:=fun hu=>k151 hu p14
   let p16:=nn (fun hu=>k2 p15 hu a6)
   let p17:=fun hu=>k163 p16 hu
   let p18:=fun hu=>k473 hu
   let p19:=nn (fun hu=>k77 hu p17 p18)
   let p20:=fun hu=>k270 hu p19
   let p21:=nn (fun hu=>k25 p20 hu a4)
   let p22:=fun hu=>k107 p21 hu
   let p23:=fun hu=>k171 hu p19
   let p24:=fun hu=>k160 hu p10
   let p25:=nn (fun hu=>k15 p23 p24 hu)
   let p26:=fun hu=>k255 p25 hu
   k48 a5 p22 p26
  have k477:c 52 = 2 → c 43 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k88 hu a0
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k150 hu a0
   let p4:=nn (fun hu=>k459 a2 hu p3 a1)
   k203 p2 p4
  have k478:c 43 ≠ 1 → c 20 ≠ 2 → c 50 = 0 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k477 hu a0 a3
   let p1:=fun hu=>k437 hu
   let p2:=fun hu=>k388 hu a3 p1 a0
   let p3:=fun hu=>k287 hu a2
   let p4:=fun hu=>k197 hu a3
   let p5:=nn (fun hu=>k5 p4 p1 hu)
   let p6:=fun hu=>k238 hu p5
   let p7:=fun hu=>k476 hu p0 a0 p2 a1 p3 p6
   let p8:=nn (fun hu=>k475 p7 hu a0 p2 a1 a2 p6)
   let p9:=fun hu=>k179 p8 hu
   let p10:=nn (fun hu=>k62 p7 hu p9)
   let p11:=fun hu=>k224 p8 hu
   let p12:=fun hu=>k449 hu p11
   let p13:=nn (fun hu=>k71 p12 hu p0)
   k240 p10 p13
  have k479:c 20 ≠ 2 → c 50 = 0 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k362 hu
   let p2:=nn (fun hu=>k478 hu a0 a1 a2)
   let p3:=fun hu=>k121 hu p2
   let p4:=nn (fun hu=>k34 p1 p3 hu)
   let p5:=fun hu=>k221 p4 hu
   let p6:=nn (fun hu=>k50 hu p0 p5)
   let p7:=fun hu=>k151 hu p6
   let p8:=fun hu=>k197 hu a2
   let p9:=fun hu=>k437 hu
   let p10:=nn (fun hu=>k5 p8 p9 hu)
   let p11:=fun hu=>k238 hu p10
   let p12:=nn (fun hu=>k2 p7 hu p11)
   let p13:=fun hu=>k163 p12 hu
   let p14:=fun hu=>k473 hu
   let p15:=nn (fun hu=>k77 hu p13 p14)
   let p16:=fun hu=>k171 hu p15
   let p17:=fun hu=>k287 hu a1
   let p18:=fun hu=>k270 hu p15
   let p19:=nn (fun hu=>k25 p18 hu a0)
   let p20:=fun hu=>k107 p19 hu
   let p21:=nn (fun hu=>k48 p17 p20 hu)
   let p22:=fun hu=>k255 hu p21
   let p23:=nn (fun hu=>k15 p16 hu p22)
   let p24:=fun hu=>k160 p23 hu
   let p25:=fun hu=>k322 p6 hu
   let p26:=fun hu=>k181 p2 hu
   let p27:=nn (fun hu=>k76 p25 p26 hu)
   let p28:=fun hu=>k111 hu p27
   let p29:=nn (fun hu=>k17 hu p24 p28)
   let p30:=fun hu=>k316 p29 hu
   let p31:=nn (fun hu=>k401 a1 p30 hu p24 p22)
   let p32:=fun hu=>k224 p31 hu
   let p33:=fun hu=>k449 hu p32
   let p34:=fun hu=>k153 hu a1
   let p35:=nn (fun hu=>k389 p29 p34 hu p22)
   let p36:=fun hu=>k240 p35 hu
   let p37:=fun hu=>k139 hu p29
   let p38:=fun hu=>k96 hu p2
   let p39:=nn (fun hu=>k12 p37 p38 hu)
   let p40:=fun hu=>k150 p39 hu
   k71 p33 p36 p40
  have k480:c 50 = 0 → c 22 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k266 a1 hu
   let p3:=nn (fun hu=>k479 hu a0 a1)
   let p4:=fun hu=>k309 p3 hu
   let p5:=nn (fun hu=>k44 p2 hu p4)
   let p6:=fun hu=>k264 hu p5
   let p7:=fun hu=>k197 hu a1
   let p8:=nn (fun hu=>k5 p7 p0 hu)
   let p9:=fun hu=>k238 hu p8
   let p10:=nn (fun hu=>k2 hu p6 p9)
   let p11:=fun hu=>k151 p10 hu
   let p12:=fun hu=>k358 hu
   let p13:=nn (fun hu=>k50 p11 p12 hu)
   let p14:=fun hu=>k221 hu p13
   let p15:=nn (fun hu=>k34 p1 hu p14)
   let p16:=fun hu=>k121 p15 hu
   let p17:=fun hu=>k388 hu a1 p0 p16
   let p18:=fun hu=>k162 p10 hu
   let p19:=fun hu=>k473 hu
   let p20:=nn (fun hu=>k77 p18 hu p19)
   let p21:=fun hu=>k143 hu p20
   let p22:=fun hu=>k323 p13 hu
   let p23:=nn (fun hu=>k76 hu p21 p22)
   let p24:=fun hu=>k180 hu p23
   let p25:=nn (fun hu=>k55 p24 p16 hu)
   let p26:=fun hu=>k97 hu p25
   let p27:=nn (fun hu=>k12 p17 hu p26)
   let p28:=fun hu=>k149 p27 hu
   let p29:=fun hu=>k477 hu p16 a1
   let p30:=nn (fun hu=>k71 hu p28 p29)
   let p31:=fun hu=>k239 hu p30
   let p32:=fun hu=>k140 p27 hu
   let p33:=fun hu=>k109 hu p23
   let p34:=nn (fun hu=>k17 p33 p32 hu)
   let p35:=fun hu=>k161 hu p34
   let p36:=nn (fun hu=>k401 a0 p31 hu p32 p35)
   let p37:=nn (fun hu=>k449 p30 hu)
   k224 p36 p37
  have k481:c 54 = 2 → c 43 ≠ 1 → c 50 = 1 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k388 hu a3 p0 a1
   let p2:=fun hu=>k266 a3 hu
   let p3:=fun hu=>k250 a3 hu
   let p4:=nn (fun hu=>k410 a2 p3 hu a0)
   let p5:=fun hu=>k209 p4 hu
   let p6:=nn (fun hu=>k44 p2 hu p5)
   let p7:=fun hu=>k264 hu p6
   let p8:=fun hu=>k197 hu a3
   let p9:=nn (fun hu=>k5 p8 p0 hu)
   let p10:=fun hu=>k238 hu p9
   let p11:=nn (fun hu=>k2 hu p7 p10)
   let p12:=fun hu=>k162 p11 hu
   let p13:=fun hu=>k473 hu
   let p14:=nn (fun hu=>k77 p12 hu p13)
   let p15:=fun hu=>k143 hu p14
   let p16:=fun hu=>k151 p11 hu
   let p17:=fun hu=>k358 hu
   let p18:=nn (fun hu=>k50 p16 p17 hu)
   let p19:=fun hu=>k323 p18 hu
   let p20:=nn (fun hu=>k76 hu p15 p19)
   let p21:=fun hu=>k109 hu p20
   let p22:=fun hu=>k288 hu a2
   let p23:=fun hu=>k338 a3 hu
   let p24:=fun hu=>k283 p9 hu
   let p25:=nn (fun hu=>k402 a2 p2 p23 p24 p0 a0 hu)
   let p26:=fun hu=>k108 p25 hu
   let p27:=nn (fun hu=>k48 hu p22 p26)
   let p28:=fun hu=>k253 hu p27
   let p29:=fun hu=>k172 hu p14
   let p30:=nn (fun hu=>k15 p28 p29 hu)
   let p31:=fun hu=>k161 p30 hu
   let p32:=nn (fun hu=>k17 p21 hu p31)
   let p33:=fun hu=>k140 hu p32
   let p34:=fun hu=>k180 hu p20
   let p35:=nn (fun hu=>k55 p34 a1 hu)
   let p36:=fun hu=>k97 hu p35
   k12 p1 p33 p36
  have k482:c 43 ≠ 1 → c 50 = 1 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k481 hu a0 a1 a2
   let p1:=fun hu=>k449 hu p0
   let p2:=fun hu=>k477 hu a0 a2
   let p3:=nn (fun hu=>k71 p1 hu p2)
   let p4:=fun hu=>k240 hu p3
   let p5:=fun hu=>k275 p3 hu
   let p6:=nn (fun hu=>k74 hu p5 p0)
   let p7:=fun hu=>k222 hu p6
   let p8:=fun hu=>k328 hu a1
   let p9:=nn (fun hu=>k31 p7 p8 hu)
   let p10:=fun hu=>k179 p9 hu
   let p11:=nn (fun hu=>k62 hu p4 p10)
   let p12:=fun hu=>k437 hu
   let p13:=fun hu=>k388 hu a2 p12 a0
   let p14:=fun hu=>k316 hu p11
   let p15:=fun hu=>k149 hu p3
   let p16:=nn (fun hu=>k12 p13 p15 hu)
   let p17:=fun hu=>k141 p16 hu
   let p18:=nn (fun hu=>k17 p14 hu p17)
   let p19:=fun hu=>k160 hu p18
   let p20:=fun hu=>k333 hu p11
   let p21:=fun hu=>k154 hu a1
   let p22:=nn (fun hu=>k60 p20 p21 hu)
   let p23:=fun hu=>k94 hu p22
   let p24:=nn (fun hu=>k15 hu p19 p23)
   let p25:=fun hu=>k253 p24 hu
   let p26:=fun hu=>k197 hu a2
   let p27:=nn (fun hu=>k5 p26 p12 hu)
   let p28:=fun hu=>k238 hu p27
   let p29:=nn (fun hu=>k476 p11 p2 a0 p13 hu p25 p28)
   let p30:=fun hu=>k288 hu a1
   let p31:=nn (fun hu=>k48 p25 p30 hu)
   k108 p29 p31
  have k483:c 47 = 0 → c 12 ≠ 0 → c 13 ≠ 2 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k316 hu a0
   let p1:=nn (fun hu=>k17 p0 hu a2)
   let p2:=fun hu=>k160 hu p1
   let p3:=fun hu=>k333 hu a0
   let p4:=nn (fun hu=>k60 p3 a3 hu)
   let p5:=fun hu=>k94 hu p4
   k15 a1 p2 p5
  have k484:c 47 = 2 → c 54 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k179 hu a0
   let p1:=nn (fun hu=>k31 hu a2 p0)
   let p2:=fun hu=>k222 p1 hu
   let p3:=fun hu=>k449 hu a1
   let p4:=fun hu=>k241 a0 hu
   let p5:=nn (fun hu=>k71 p3 hu p4)
   let p6:=fun hu=>k275 p5 hu
   k74 p2 p6 a1
  have k485:c 50 = 1 → c 22 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k362 hu
   let p2:=nn (fun hu=>k482 hu a0 a1)
   let p3:=fun hu=>k121 hu p2
   let p4:=nn (fun hu=>k34 p1 p3 hu)
   let p5:=fun hu=>k221 p4 hu
   let p6:=nn (fun hu=>k50 hu p0 p5)
   let p7:=fun hu=>k151 hu p6
   let p8:=fun hu=>k197 hu a1
   let p9:=fun hu=>k437 hu
   let p10:=nn (fun hu=>k5 p8 p9 hu)
   let p11:=fun hu=>k238 hu p10
   let p12:=nn (fun hu=>k2 p7 hu p11)
   let p13:=fun hu=>k163 p12 hu
   let p14:=fun hu=>k473 hu
   let p15:=nn (fun hu=>k77 hu p13 p14)
   let p16:=fun hu=>k171 hu p15
   let p17:=fun hu=>k322 p6 hu
   let p18:=fun hu=>k181 p2 hu
   let p19:=nn (fun hu=>k76 p17 p18 hu)
   let p20:=fun hu=>k111 hu p19
   let p21:=fun hu=>k154 hu a0
   let p22:=fun hu=>k483 hu p16 p20 p21
   let p23:=fun hu=>k266 a1 hu
   let p24:=fun hu=>k338 a1 hu
   let p25:=fun hu=>k283 p10 hu
   let p26:=fun hu=>k264 p12 hu
   let p27:=nn (fun hu=>k44 p23 p26 hu)
   let p28:=fun hu=>k309 hu p27
   let p29:=fun hu=>k402 a0 p23 p24 p25 p9 hu p28
   let p30:=fun hu=>k328 hu a0
   let p31:=fun hu=>k484 hu p29 p30
   let p32:=nn (fun hu=>k62 p22 hu p31)
   let p33:=fun hu=>k317 hu p32
   let p34:=nn (fun hu=>k17 hu p33 p20)
   let p35:=fun hu=>k139 hu p34
   let p36:=fun hu=>k96 hu p2
   let p37:=fun hu=>k449 hu p29
   let p38:=fun hu=>k240 p32 hu
   let p39:=nn (fun hu=>k71 p37 p38 hu)
   let p40:=fun hu=>k150 hu p39
   k12 p35 p36 p40
  have k486:c 52 = 2 → c 13 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k362 hu
   let p2:=nn (fun hu=>k477 a0 hu a2)
   let p3:=fun hu=>k121 hu p2
   let p4:=nn (fun hu=>k34 p1 p3 hu)
   let p5:=fun hu=>k221 p4 hu
   let p6:=nn (fun hu=>k50 hu p0 p5)
   let p7:=fun hu=>k322 p6 hu
   let p8:=fun hu=>k181 p2 hu
   let p9:=fun hu=>k96 hu p2
   let p10:=fun hu=>k150 hu a0
   let p11:=nn (fun hu=>k12 hu p9 p10)
   let p12:=fun hu=>k139 p11 hu
   let p13:=nn (fun hu=>k17 p12 a1 hu)
   let p14:=fun hu=>k111 p13 hu
   k76 p7 p8 p14
  have k487:c 12 ≠ 2 → c 47 = 1 → c 47 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k480 hu a3
   let p1:=fun hu=>k485 hu a3
   let p2:=nn (fun hu=>k67 p0 p1 hu)
   let p3:=fun hu=>k317 hu a1
   let p4:=nn (fun hu=>k399 p2 hu a2 p3 a0)
   let p5:=fun hu=>k106 hu p4
   let p6:=fun hu=>k266 a3 hu
   let p7:=fun hu=>k334 hu a1
   let p8:=fun hu=>k155 hu p2
   let p9:=nn (fun hu=>k60 hu p7 p8)
   let p10:=fun hu=>k92 hu p9
   let p11:=nn (fun hu=>k15 p10 hu a0)
   let p12:=fun hu=>k172 p11 hu
   let p13:=fun hu=>k473 hu
   let p14:=nn (fun hu=>k77 hu p12 p13)
   let p15:=fun hu=>k162 hu p14
   let p16:=fun hu=>k197 hu a3
   let p17:=fun hu=>k437 hu
   let p18:=nn (fun hu=>k5 p16 p17 hu)
   let p19:=fun hu=>k238 hu p18
   let p20:=nn (fun hu=>k2 p15 hu p19)
   let p21:=fun hu=>k264 p20 hu
   let p22:=nn (fun hu=>k44 p6 p21 hu)
   let p23:=fun hu=>k309 hu p22
   let p24:=nn (fun hu=>k25 p5 hu p23)
   let p25:=fun hu=>k85 hu p24
   let p26:=fun hu=>k249 hu p2
   let p27:=nn (fun hu=>k13 hu p25 p26)
   let p28:=fun hu=>k49 p4 hu
   let p29:=fun hu=>k209 hu p22
   let p30:=fun hu=>k360 hu
   let p31:=fun hu=>k240 a1 hu
   let p32:=fun hu=>k486 hu p3 a3
   let p33:=nn (fun hu=>k71 hu p31 p32)
   let p34:=nn (fun hu=>k449 p33 hu)
   let p35:=fun hu=>k113 hu p34
   let p36:=nn (fun hu=>k28 p30 hu p35)
   let p37:=fun hu=>k336 p36 hu
   let p38:=nn (fun hu=>k384 p2 p28 p29 hu p37 p23)
   let p39:=fun hu=>k338 a3 hu
   let p40:=fun hu=>k283 p18 hu
   let p41:=nn (fun hu=>k404 p38 hu p39 p40 p17)
   let p42:=fun hu=>k99 hu p41
   let p43:=nn (fun hu=>k20 hu p42 p29)
   k145 p27 p43
  have k488:c 56 = 0 → c 15 ≠ 2 → c 37 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k270 hu a0
   let p1:=fun hu=>k266 a3 hu
   let p2:=fun hu=>k162 hu a0
   let p3:=fun hu=>k197 hu a3
   let p4:=fun hu=>k437 hu
   let p5:=nn (fun hu=>k5 p3 p4 hu)
   let p6:=fun hu=>k238 hu p5
   let p7:=nn (fun hu=>k2 p2 hu p6)
   let p8:=fun hu=>k264 p7 hu
   let p9:=nn (fun hu=>k44 p1 p8 hu)
   let p10:=fun hu=>k309 hu p9
   let p11:=nn (fun hu=>k25 p0 hu p10)
   let p12:=fun hu=>k85 hu p11
   let p13:=fun hu=>k480 hu a3
   let p14:=fun hu=>k485 hu a3
   let p15:=nn (fun hu=>k67 p13 p14 hu)
   let p16:=fun hu=>k249 hu p15
   let p17:=nn (fun hu=>k13 hu p12 p16)
   let p18:=fun hu=>k145 p17 hu
   let p19:=fun hu=>k107 p11 hu
   let p20:=nn (fun hu=>k384 p15 p19 a1 hu a2 p10)
   let p21:=fun hu=>k338 a3 hu
   let p22:=fun hu=>k283 p5 hu
   let p23:=nn (fun hu=>k404 p20 hu p21 p22 p4)
   let p24:=fun hu=>k99 hu p23
   k20 p18 p24 a1
  have k489:c 56 = 1 → c 55 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k163 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a2)
   let p2:=fun hu=>k151 p1 hu
   let p3:=fun hu=>k358 hu
   let p4:=fun hu=>k143 hu a0
   let p5:=nn (fun hu=>k76 a1 p4 hu)
   let p6:=fun hu=>k323 hu p5
   k50 p2 p3 p6
  have k490:c 47 = 1 → c 47 ≠ 0 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k266 a2 hu
   let p1:=fun hu=>k317 hu a0
   let p2:=nn (fun hu=>k487 hu a0 a1 a2)
   let p3:=fun hu=>k161 p2 hu
   let p4:=nn (fun hu=>k17 hu p1 p3)
   let p5:=fun hu=>k109 p4 hu
   let p6:=fun hu=>k197 hu a2
   let p7:=fun hu=>k437 hu
   let p8:=nn (fun hu=>k5 p6 p7 hu)
   let p9:=fun hu=>k238 hu p8
   let p10:=fun hu=>k489 hu p5 p9
   let p11:=fun hu=>k473 hu
   let p12:=nn (fun hu=>k77 hu p10 p11)
   let p13:=fun hu=>k162 hu p12
   let p14:=nn (fun hu=>k2 p13 hu p9)
   let p15:=fun hu=>k264 p14 hu
   let p16:=fun hu=>k360 hu
   let p17:=fun hu=>k240 a0 hu
   let p18:=fun hu=>k486 hu p1 a2
   let p19:=nn (fun hu=>k71 hu p17 p18)
   let p20:=nn (fun hu=>k449 p19 hu)
   let p21:=fun hu=>k113 hu p20
   let p22:=nn (fun hu=>k28 p16 hu p21)
   let p23:=fun hu=>k336 p22 hu
   let p24:=nn (fun hu=>k488 p12 hu p23 a2)
   let p25:=fun hu=>k209 p24 hu
   k44 p0 p15 p25
  have k491:c 37 = 1 → c 47 = 2 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k336 hu a0
   let p2:=nn (fun hu=>k28 p0 p1 hu)
   let p3:=fun hu=>k113 p2 hu
   let p4:=nn (fun hu=>k484 a1 p3 hu)
   let p5:=fun hu=>k278 hu a0
   let p6:=nn (fun hu=>k19 hu p5 a2)
   let p7:=fun hu=>k353 p6 hu
   let p8:=nn (fun hu=>k74 p7 hu p3)
   k223 p4 p8
  have k492:c 56 = 0 → c 37 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k162 hu a0
   let p1:=fun hu=>k197 hu a2
   let p2:=fun hu=>k437 hu
   let p3:=nn (fun hu=>k5 p1 p2 hu)
   let p4:=fun hu=>k238 hu p3
   let p5:=nn (fun hu=>k2 p0 hu p4)
   let p6:=fun hu=>k266 a2 hu
   let p7:=nn (fun hu=>k488 a0 hu a1 a2)
   let p8:=fun hu=>k209 p7 hu
   let p9:=nn (fun hu=>k44 p6 hu p8)
   k264 p5 p9
  have k493:c 47 = 2 → c 22 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k480 hu a1
   let p3:=fun hu=>k485 hu a1
   let p4:=nn (fun hu=>k67 p2 p3 hu)
   let p5:=fun hu=>k281 hu p4
   let p6:=fun hu=>k491 hu a0 p5
   let p7:=fun hu=>k492 hu p6 a1
   let p8:=fun hu=>k473 hu
   let p9:=nn (fun hu=>k77 p7 hu p8)
   let p10:=fun hu=>k163 hu p9
   let p11:=fun hu=>k197 hu a1
   let p12:=nn (fun hu=>k5 p11 p0 hu)
   let p13:=fun hu=>k238 hu p12
   let p14:=nn (fun hu=>k2 hu p10 p13)
   let p15:=fun hu=>k151 p14 hu
   let p16:=fun hu=>k358 hu
   let p17:=nn (fun hu=>k50 p15 p16 hu)
   let p18:=fun hu=>k221 hu p17
   let p19:=nn (fun hu=>k34 p1 hu p18)
   let p20:=fun hu=>k121 p19 hu
   let p21:=fun hu=>k388 hu a1 p0 p20
   let p22:=nn (fun hu=>k489 p9 hu p13)
   let p23:=fun hu=>k109 hu p22
   let p24:=fun hu=>k318 hu a0
   let p25:=nn (fun hu=>k17 p23 hu p24)
   let p26:=fun hu=>k140 hu p25
   let p27:=nn (fun hu=>k12 p21 p26 hu)
   let p28:=fun hu=>k180 hu p22
   let p29:=nn (fun hu=>k55 p28 p20 hu)
   k97 p27 p29
  have k494:c 47 ≠ 0 → c 22 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k490 hu a0 a1
   let p1:=fun hu=>k493 hu a1
   k62 a0 p0 p1
  have k495:c 55 = 0 → c 22 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k322 hu a0
   let p3:=fun hu=>k358 hu
   let p4:=nn (fun hu=>k50 p2 p3 hu)
   let p5:=fun hu=>k221 hu p4
   let p6:=nn (fun hu=>k34 p1 hu p5)
   let p7:=fun hu=>k121 p6 hu
   let p8:=fun hu=>k388 hu a1 p0 p7
   let p9:=nn (fun hu=>k494 hu a1)
   let p10:=fun hu=>k239 p9 hu
   let p11:=fun hu=>k477 hu p7 a1
   let p12:=nn (fun hu=>k71 p10 hu p11)
   let p13:=fun hu=>k149 hu p12
   let p14:=fun hu=>k180 hu a0
   let p15:=nn (fun hu=>k55 p14 p7 hu)
   let p16:=fun hu=>k97 hu p15
   k12 p8 p13 p16
  have k496:c 22 = 0 → False :=fun a0=>
   let p0:=fun hu=>k495 hu a0
   let p1:=fun hu=>k197 hu a0
   let p2:=fun hu=>k437 hu
   let p3:=nn (fun hu=>k5 p1 p2 hu)
   let p4:=fun hu=>k238 hu p3
   let p5:=fun hu=>k489 hu p0 p4
   let p6:=fun hu=>k473 hu
   let p7:=nn (fun hu=>k77 hu p5 p6)
   let p8:=nn (fun hu=>k492 p7 hu a0)
   let p9:=fun hu=>k278 hu p8
   let p10:=fun hu=>k480 hu a0
   let p11:=fun hu=>k485 hu a0
   let p12:=nn (fun hu=>k67 p10 p11 hu)
   let p13:=fun hu=>k281 hu p12
   let p14:=nn (fun hu=>k19 hu p9 p13)
   let p15:=fun hu=>k353 p14 hu
   let p16:=nn (fun hu=>k494 hu a0)
   let p17:=fun hu=>k177 hu p16
   let p18:=fun hu=>k329 hu p12
   let p19:=nn (fun hu=>k31 p17 hu p18)
   let p20:=fun hu=>k223 p19 hu
   let p21:=fun hu=>k360 hu
   let p22:=fun hu=>k336 hu p8
   let p23:=nn (fun hu=>k28 p21 p22 hu)
   let p24:=fun hu=>k113 p23 hu
   k74 p15 p20 p24
  have k497:c 47 = 0 → c 48 ≠ 2 → c 54 ≠ 2 → c 13 ≠ 1 → c 41 ≠ 1 → c 12 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k251 a6 hu
   let p1:=fun hu=>k339 a6 hu
   let p2:=nn (fun hu=>k65 hu p1 a1)
   let p3:=fun hu=>k188 hu p2
   let p4:=nn (fun hu=>k52 p3 a4 hu)
   let p5:=fun hu=>k259 p4 hu
   let p6:=nn (fun hu=>k69 hu p0 p5)
   let p7:=nn (fun hu=>k453 p6 hu a4)
   let p8:=fun hu=>k456 hu p7 a2
   let p9:=fun hu=>k333 hu a0
   let p10:=fun hu=>k316 hu a0
   let p11:=nn (fun hu=>k17 p10 a3 hu)
   let p12:=fun hu=>k161 hu p11
   let p13:=nn (fun hu=>k15 a5 hu p12)
   let p14:=fun hu=>k93 p13 hu
   let p15:=nn (fun hu=>k60 p9 p14 hu)
   let p16:=fun hu=>k155 p15 hu
   let p17:=nn (fun hu=>k67 hu p8 p16)
   let p18:=fun hu=>k287 hu p17
   let p19:=fun hu=>k254 p13 hu
   let p20:=nn (fun hu=>k461 a6 a4 a1 p16 a2 hu)
   let p21:=fun hu=>k108 p20 hu
   k48 p18 p19 p21
  have k498:c 50 ≠ 2 → c 38 ≠ 1 → c 48 ≠ 2 → c 54 ≠ 2 → c 41 ≠ 1 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k461 a5 a4 a2 a0 a3 hu)
   let p1:=fun hu=>k108 p0 hu
   let p2:=nn (fun hu=>k48 hu a1 p1)
   let p3:=fun hu=>k287 p2 hu
   let p4:=nn (fun hu=>k67 p3 hu a0)
   let p5:=fun hu=>k251 a5 hu
   let p6:=fun hu=>k339 a5 hu
   let p7:=nn (fun hu=>k65 hu p6 a2)
   let p8:=fun hu=>k188 hu p7
   let p9:=nn (fun hu=>k52 p8 a4 hu)
   let p10:=fun hu=>k259 p9 hu
   let p11:=nn (fun hu=>k69 hu p5 p10)
   let p12:=nn (fun hu=>k453 p11 hu a4)
   k456 p4 p12 a3
  have k499:c 50 = 2 → c 23 ≠ 1 → c 37 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu a0
   let p1:=nn (fun hu=>k31 hu a1 p0)
   let p2:=fun hu=>k281 hu a0
   let p3:=fun hu=>k439 hu a2 p2
   let p4:=nn (fun hu=>k74 hu p3 a3)
   k222 p1 p4
  have k500:c 8 ≠ 2 → c 8 ≠ 0 → c 13 ≠ 1 → c 41 ≠ 1 → c 43 ≠ 1 → c 12 ≠ 0 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k356 hu
   let p1:=nn (fun hu=>k12 a1 hu a0)
   let p2:=fun hu=>k149 p1 hu
   let p3:=nn (fun hu=>k71 a6 p2 hu)
   let p4:=fun hu=>k88 hu p3
   let p5:=nn (fun hu=>k14 hu p0 p4)
   let p6:=fun hu=>k203 p5 hu
   let p7:=fun hu=>k460 hu p6 a0 a4
   let p8:=fun hu=>k276 p3 hu
   let p9:=fun hu=>k497 hu p7 p8 a2 a3 a5 a7
   let p10:=fun hu=>k241 hu p3
   let p11:=nn (fun hu=>k62 p9 hu p10)
   let p12:=fun hu=>k178 hu p11
   let p13:=fun hu=>k359 hu
   let p14:=fun hu=>k339 a7 hu
   let p15:=nn (fun hu=>k65 hu p14 p7)
   let p16:=fun hu=>k188 hu p15
   let p17:=nn (fun hu=>k52 p16 a3 hu)
   let p18:=fun hu=>k192 hu p17
   let p19:=nn (fun hu=>k45 p13 hu p18)
   let p20:=fun hu=>k341 p19 hu
   let p21:=fun hu=>k499 hu p12 p20 p8
   let p22:=nn (fun hu=>k498 p21 hu p7 p8 a3 a7)
   let p23:=fun hu=>k254 hu p22
   let p24:=fun hu=>k251 a7 hu
   let p25:=fun hu=>k259 p17 hu
   let p26:=nn (fun hu=>k69 hu p24 p25)
   let p27:=nn (fun hu=>k453 p26 hu a3)
   let p28:=fun hu=>k456 hu p27 p8
   let p29:=nn (fun hu=>k67 hu p28 p21)
   let p30:=fun hu=>k153 hu p29
   let p31:=fun hu=>k334 hu p11
   let p32:=nn (fun hu=>k60 p30 p31 hu)
   let p33:=fun hu=>k94 hu p32
   k15 a5 p23 p33
  have k501:c 50 = 0 → c 23 ≠ 2 → c 15 ≠ 2 → c 47 ≠ 0 → c 8 ≠ 0 → c 43 ≠ 1 → c 0 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k475 a3 a1 a5 a4 hu a0 a6)
   let p1:=fun hu=>k309 p0 hu
   let p2:=nn (fun hu=>k44 hu a7 p1)
   let p3:=fun hu=>k207 hu p2
   let p4:=fun hu=>k247 hu a0
   let p5:=fun hu=>k86 hu p0
   let p6:=nn (fun hu=>k13 p4 hu p5)
   let p7:=fun hu=>k146 p6 hu
   k20 p3 p7 a2
  have k502:c 50 = 2 → c 15 ≠ 2 → c 47 = 2 → c 24 ≠ 2 → c 20 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k117 hu a0
   let p1:=fun hu=>k281 hu a0
   let p2:=fun hu=>k491 hu a2 p1
   let p3:=fun hu=>k364 hu p0 p2
   let p4:=nn (fun hu=>k32 hu p3 a3)
   let p5:=fun hu=>k284 p4 hu
   let p6:=fun hu=>k158 hu a0
   let p7:=nn (fun hu=>k42 p5 hu p6)
   let p8:=fun hu=>k320 hu p7
   let p9:=nn (fun hu=>k20 hu p8 a1)
   let p10:=fun hu=>k145 hu p9
   let p11:=fun hu=>k249 hu a0
   let p12:=nn (fun hu=>k13 p10 hu p11)
   let p13:=fun hu=>k85 p12 hu
   let p14:=fun hu=>k207 p9 hu
   let p15:=nn (fun hu=>k44 p14 a5 hu)
   let p16:=fun hu=>k309 hu p15
   k25 a4 p13 p16
  have k503:c 50 ≠ 2 → c 38 ≠ 1 → c 47 ≠ 2 → c 48 ≠ 2 → c 51 ≠ 2 → c 41 ≠ 1 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k498 a0 a1 a3 hu a5 a7)
   let p1:=fun hu=>k276 hu p0
   let p2:=nn (fun hu=>k71 a6 hu p1)
   let p3:=fun hu=>k240 hu p2
   let p4:=nn (fun hu=>k62 hu p3 a2)
   let p5:=fun hu=>k177 hu p4
   let p6:=fun hu=>k224 hu p0
   let p7:=nn (fun hu=>k31 p5 hu p6)
   let p8:=fun hu=>k328 p7 hu
   let p9:=nn (fun hu=>k67 hu p8 a0)
   let p10:=fun hu=>k156 hu p9
   let p11:=fun hu=>k251 a7 hu
   let p12:=nn (fun hu=>k69 hu p11 a4)
   let p13:=nn (fun hu=>k453 p12 hu a5)
   let p14:=fun hu=>k286 p13 hu
   let p15:=nn (fun hu=>k42 p10 hu p14)
   let p16:=fun hu=>k320 hu p15
   let p17:=fun hu=>k247 hu p9
   let p18:=fun hu=>k287 hu p9
   let p19:=nn (fun hu=>k48 p18 a1 hu)
   let p20:=fun hu=>k108 hu p19
   let p21:=fun hu=>k457 hu p16 p17 p20
   k458 a7 p21 p16 a4
  have k504:c 43 ≠ 1 → c 41 = 1 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k88 hu a2
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=nn (fun hu=>k445 a1 hu a0)
   let p4:=fun hu=>k150 hu a2
   let p5:=nn (fun hu=>k460 p3 hu p4 a0)
   k203 p2 p5
  have k505:c 43 = 1 → c 8 ≠ 2 → c 13 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k96 hu a0
   let p1:=nn (fun hu=>k12 hu p0 a1)
   let p2:=fun hu=>k139 p1 hu
   let p3:=fun hu=>k181 a0 hu
   let p4:=nn (fun hu=>k76 a3 p3 hu)
   let p5:=fun hu=>k111 hu p4
   k17 p2 a2 p5
  have k506:c 47 = 1 → c 50 = 2 → c 55 ≠ 0 → c 52 ≠ 0 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k240 a0 hu
   let p2:=nn (fun hu=>k71 a3 p1 hu)
   let p3:=fun hu=>k88 hu p2
   let p4:=nn (fun hu=>k14 hu p0 p3)
   let p5:=fun hu=>k203 p4 hu
   let p6:=fun hu=>k150 hu p2
   let p7:=fun hu=>k317 hu a0
   let p8:=fun hu=>k505 hu p6 p7 a2
   let p9:=fun hu=>k460 hu p5 p6 p8
   let p10:=nn (fun hu=>k65 hu a4 p9)
   let p11:=fun hu=>k188 hu p10
   let p12:=fun hu=>k504 p8 hu p2
   let p13:=fun hu=>k359 hu
   let p14:=fun hu=>k178 hu a0
   let p15:=fun hu=>k276 p2 hu
   let p16:=nn (fun hu=>k499 a1 p14 hu p15)
   let p17:=fun hu=>k341 hu p16
   let p18:=nn (fun hu=>k45 p13 p17 hu)
   let p19:=fun hu=>k192 p18 hu
   k52 p11 p12 p19
  have k507:c 15 = 0 → c 10 ≠ 2 → c 20 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k145 hu a0
   let p1:=nn (fun hu=>k13 p0 hu a1)
   let p2:=fun hu=>k85 p1 hu
   let p3:=fun hu=>k207 a0 hu
   let p4:=nn (fun hu=>k44 p3 a3 hu)
   let p5:=fun hu=>k309 hu p4
   k25 a2 p2 p5
  have k508:c 37 = 1 → c 54 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k278 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a2)
   let p2:=fun hu=>k353 p1 hu
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k336 hu a0
   let p5:=nn (fun hu=>k28 p3 p4 hu)
   let p6:=fun hu=>k113 p5 hu
   k74 p2 a1 p6
  have k509:c 24 = 0 → c 15 ≠ 0 → c 32 ≠ 2 → c 51 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k284 a0 hu
   let p1:=nn (fun hu=>k42 p0 hu a2)
   let p2:=fun hu=>k320 hu p1
   let p3:=fun hu=>k78 a0 hu
   let p4:=nn (fun hu=>k69 p3 a3 hu)
   let p5:=fun hu=>k100 hu p4
   k20 a1 p2 p5
  have k510:c 47 = 0 → c 50 = 2 → c 56 = 0 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 a3 hu
   let p1:=fun hu=>k251 a3 hu
   let p2:=fun hu=>k249 hu a1
   let p3:=fun hu=>k270 hu a2
   let p4:=fun hu=>k267 a3 hu
   let p5:=fun hu=>k507 hu p2 p3 p4
   let p6:=fun hu=>k158 hu a1
   let p7:=fun hu=>k509 hu p5 p6 p1
   let p8:=fun hu=>k117 hu a1
   let p9:=fun hu=>k177 hu a0
   let p10:=fun hu=>k329 hu a1
   let p11:=nn (fun hu=>k31 p9 hu p10)
   let p12:=fun hu=>k223 p11 hu
   let p13:=fun hu=>k281 hu a1
   let p14:=fun hu=>k508 hu p12 p13
   let p15:=fun hu=>k364 hu p8 p14
   let p16:=nn (fun hu=>k32 p7 p15 hu)
   let p17:=fun hu=>k80 p16 hu
   let p18:=nn (fun hu=>k69 hu p1 p17)
   let p19:=fun hu=>k257 hu p18
   let p20:=fun hu=>k359 hu
   let p21:=fun hu=>k91 p16 hu
   let p22:=nn (fun hu=>k45 p20 hu p21)
   let p23:=fun hu=>k191 p22 hu
   let p24:=nn (fun hu=>k52 p19 p23 hu)
   let p25:=fun hu=>k190 p24 hu
   let p26:=nn (fun hu=>k65 hu p0 p25)
   let p27:=fun hu=>k330 hu p26
   let p28:=fun hu=>k362 hu
   let p29:=fun hu=>k294 hu p24
   let p30:=nn (fun hu=>k34 p28 hu p29)
   let p31:=fun hu=>k121 p30 hu
   let p32:=fun hu=>k142 hu a2
   let p33:=fun hu=>k316 hu a0
   let p34:=fun hu=>k171 hu a2
   let p35:=fun hu=>k333 hu a0
   let p36:=fun hu=>k155 hu a1
   let p37:=nn (fun hu=>k60 p35 hu p36)
   let p38:=fun hu=>k93 hu p37
   let p39:=nn (fun hu=>k15 p34 p38 hu)
   let p40:=fun hu=>k161 p39 hu
   let p41:=nn (fun hu=>k17 p33 hu p40)
   let p42:=fun hu=>k110 p41 hu
   let p43:=nn (fun hu=>k76 p32 p42 hu)
   let p44:=fun hu=>k182 hu p43
   k55 p27 p31 p44
  have k511:c 50 = 2 → c 56 = 0 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 a3 hu
   let p1:=fun hu=>k251 a3 hu
   let p2:=fun hu=>k249 hu a0
   let p3:=fun hu=>k270 hu a1
   let p4:=fun hu=>k267 a3 hu
   let p5:=fun hu=>k507 hu p2 p3 p4
   let p6:=fun hu=>k158 hu a0
   let p7:=fun hu=>k509 hu p5 p6 p1
   let p8:=fun hu=>k117 hu a0
   let p9:=fun hu=>k510 hu a0 a1 a3
   let p10:=fun hu=>k142 hu a1
   let p11:=fun hu=>k506 hu a0 p10 a2 p0
   let p12:=nn (fun hu=>k62 p9 p11 hu)
   let p13:=fun hu=>k281 hu a0
   let p14:=fun hu=>k491 hu p12 p13
   let p15:=fun hu=>k364 hu p8 p14
   let p16:=nn (fun hu=>k32 p7 p15 hu)
   let p17:=fun hu=>k80 p16 hu
   let p18:=nn (fun hu=>k69 hu p1 p17)
   let p19:=fun hu=>k257 hu p18
   let p20:=fun hu=>k359 hu
   let p21:=fun hu=>k91 p16 hu
   let p22:=nn (fun hu=>k45 p20 hu p21)
   let p23:=fun hu=>k191 p22 hu
   let p24:=nn (fun hu=>k52 p19 p23 hu)
   let p25:=fun hu=>k190 p24 hu
   let p26:=nn (fun hu=>k65 hu p0 p25)
   let p27:=fun hu=>k241 p12 hu
   let p28:=fun hu=>k362 hu
   let p29:=fun hu=>k294 hu p24
   let p30:=nn (fun hu=>k34 p28 hu p29)
   let p31:=fun hu=>k121 p30 hu
   let p32:=nn (fun hu=>k440 p26 hu p27 p31)
   let p33:=fun hu=>k139 p32 hu
   let p34:=fun hu=>k318 hu p12
   let p35:=nn (fun hu=>k17 p33 hu p34)
   let p36:=fun hu=>k330 hu p26
   let p37:=nn (fun hu=>k55 p36 p31 hu)
   let p38:=fun hu=>k182 p37 hu
   let p39:=nn (fun hu=>k76 p10 hu p38)
   k110 p35 p39
  have k512:c 51 ≠ 2 → c 24 ≠ 1 → c 56 = 0 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k171 hu a2
   let p1:=fun hu=>k339 a4 hu
   let p2:=fun hu=>k251 a4 hu
   let p3:=nn (fun hu=>k69 hu p2 a0)
   let p4:=fun hu=>k257 hu p3
   let p5:=fun hu=>k359 hu
   let p6:=fun hu=>k78 hu p3
   let p7:=nn (fun hu=>k32 p6 a1 hu)
   let p8:=fun hu=>k91 p7 hu
   let p9:=nn (fun hu=>k45 p5 hu p8)
   let p10:=fun hu=>k191 p9 hu
   let p11:=nn (fun hu=>k52 p4 p10 hu)
   let p12:=fun hu=>k190 p11 hu
   let p13:=nn (fun hu=>k65 hu p1 p12)
   let p14:=fun hu=>k330 hu p13
   let p15:=fun hu=>k362 hu
   let p16:=fun hu=>k294 hu p11
   let p17:=nn (fun hu=>k34 p15 hu p16)
   let p18:=fun hu=>k121 p17 hu
   let p19:=nn (fun hu=>k55 p14 p18 hu)
   let p20:=fun hu=>k97 hu p19
   let p21:=fun hu=>k142 hu a2
   let p22:=fun hu=>k182 p19 hu
   let p23:=nn (fun hu=>k76 p21 hu p22)
   let p24:=fun hu=>k110 hu p23
   let p25:=nn (fun hu=>k500 p20 hu p24 p10 p18 p0 a3 a4)
   let p26:=fun hu=>k139 p25 hu
   let p27:=nn (fun hu=>k17 p26 p24 hu)
   let p28:=fun hu=>k161 hu p27
   let p29:=nn (fun hu=>k15 p0 hu p28)
   let p30:=fun hu=>k511 hu a2 a3 a4
   let p31:=fun hu=>k318 p27 hu
   let p32:=nn (fun hu=>k503 p30 hu p31 p12 a0 p10 a3 a4)
   k254 p29 p32
  have k513:c 13 ≠ 1 → c 41 ≠ 1 → c 43 ≠ 1 → c 51 = 2 → c 56 = 0 → c 0 ≠ 2 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k198 hu a7
   let p1:=fun hu=>k383 hu a3 p0 a2
   let p2:=fun hu=>k171 hu a4
   let p3:=nn (fun hu=>k500 hu p1 a0 a1 a2 p2 a6 a7)
   let p4:=fun hu=>k141 p3 hu
   let p5:=nn (fun hu=>k17 hu a0 p4)
   let p6:=fun hu=>k316 p5 hu
   let p7:=fun hu=>k150 p3 hu
   let p8:=nn (fun hu=>k71 a6 hu p7)
   let p9:=fun hu=>k240 hu p8
   let p10:=nn (fun hu=>k62 p6 p9 hu)
   let p11:=fun hu=>k179 hu p10
   let p12:=fun hu=>k100 hu a3
   let p13:=fun hu=>k267 a7 hu
   let p14:=fun hu=>k501 hu p11 p12 p6 p1 a2 a5 p13
   let p15:=fun hu=>k511 hu a4 a6 a7
   let p16:=nn (fun hu=>k67 p14 hu p15)
   let p17:=fun hu=>k70 hu a3
   let p18:=fun hu=>k410 p16 p17 p12 hu
   let p19:=fun hu=>k328 hu p16
   k484 p10 p18 p19
  have k514:c 47 = 2 → c 43 ≠ 1 → c 51 = 2 → c 50 ≠ 2 → c 0 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k179 hu a0
   let p1:=fun hu=>k100 hu a2
   let p2:=fun hu=>k64 hu a0
   let p3:=fun hu=>k437 hu
   let p4:=fun hu=>k383 hu a2 p3 a1
   let p5:=fun hu=>k501 hu p0 p1 p2 p4 a1 a4 a5
   let p6:=nn (fun hu=>k67 p5 hu a3)
   let p7:=fun hu=>k70 hu a2
   let p8:=fun hu=>k410 p6 p7 p1 hu
   let p9:=fun hu=>k328 hu p6
   k484 a0 p8 p9
  have k515:c 13 = 1 → c 47 ≠ 2 → c 8 ≠ 0 → c 43 ≠ 1 → c 15 ≠ 2 → c 50 ≠ 2 → c 20 ≠ 0 → c 12 ≠ 0 → c 0 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a1)
   let p2:=fun hu=>k18 a0 hu
   let p3:=nn (fun hu=>k483 p1 a7 p2 hu)
   let p4:=fun hu=>k154 p3 hu
   let p5:=nn (fun hu=>k67 hu p4 a5)
   let p6:=fun hu=>k247 hu p5
   let p7:=fun hu=>k140 hu a0
   let p8:=nn (fun hu=>k12 a2 p7 hu)
   let p9:=fun hu=>k150 p8 hu
   let p10:=fun hu=>k287 hu p5
   let p11:=nn (fun hu=>k476 p1 p9 a3 a2 hu p10 a8)
   let p12:=fun hu=>k86 hu p11
   let p13:=nn (fun hu=>k13 p6 hu p12)
   let p14:=fun hu=>k507 hu p12 a6 a9
   let p15:=nn (fun hu=>k20 p14 hu a4)
   k146 p13 p15
  have k516:c 43 ≠ 1 → c 51 = 2 → c 56 = 0 → c 0 ≠ 2 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k511 hu a2 a4 a5
   let p1:=fun hu=>k267 a5 hu
   let p2:=fun hu=>k514 hu a0 a1 p0 a3 p1
   let p3:=fun hu=>k198 hu a5
   let p4:=fun hu=>k383 hu a1 p3 a0
   let p5:=fun hu=>k100 hu a1
   let p6:=fun hu=>k270 hu a2
   let p7:=fun hu=>k171 hu a2
   let p8:=fun hu=>k515 hu p2 p4 a0 p5 p0 p6 p7 a3 p1
   let p9:=nn (fun hu=>k513 p8 hu a0 a1 a2 a3 a4 a5)
   let p10:=fun hu=>k504 a0 p9 hu
   let p11:=nn (fun hu=>k71 a4 hu p10)
   let p12:=fun hu=>k240 hu p11
   let p13:=nn (fun hu=>k62 hu p12 p2)
   let p14:=fun hu=>k316 hu p13
   let p15:=fun hu=>k149 hu p11
   let p16:=nn (fun hu=>k12 p4 p15 hu)
   let p17:=fun hu=>k141 p16 hu
   k17 p14 p8 p17
  have k517:c 46 = 1 → c 15 ≠ 2 → c 50 ≠ 2 → c 20 ≠ 0 → c 12 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=nn (fun hu=>k67 hu p0 a2)
   let p2:=fun hu=>k247 hu p1
   let p3:=fun hu=>k287 hu p1
   let p4:=fun hu=>k93 hu a0
   let p5:=nn (fun hu=>k15 a4 p4 hu)
   let p6:=fun hu=>k255 p5 hu
   let p7:=nn (fun hu=>k48 p3 hu p6)
   let p8:=fun hu=>k107 hu p7
   let p9:=nn (fun hu=>k25 a3 p8 hu)
   let p10:=fun hu=>k86 hu p9
   let p11:=nn (fun hu=>k13 p2 hu p10)
   let p12:=fun hu=>k507 hu p10 a3 a5
   let p13:=nn (fun hu=>k20 p12 hu a1)
   k146 p11 p13
  have k518:c 47 = 1 → c 43 = 1 → c 55 ≠ 0 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k317 hu a0
   let p1:=nn (fun hu=>k505 a1 hu p0 a2)
   let p2:=fun hu=>k240 a0 hu
   let p3:=nn (fun hu=>k71 a3 p2 hu)
   k150 p1 p3
  have k519:c 51 = 2 → c 56 = 0 → c 0 ≠ 2 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k171 hu a1
   let p1:=fun hu=>k142 hu a1
   let p2:=nn (fun hu=>k516 hu a0 a1 a2 a3 a4)
   let p3:=fun hu=>k181 p2 hu
   let p4:=nn (fun hu=>k76 p1 p3 hu)
   let p5:=fun hu=>k111 hu p4
   let p6:=fun hu=>k100 hu a0
   let p7:=fun hu=>k511 hu a1 a3 a4
   let p8:=fun hu=>k270 hu a1
   let p9:=fun hu=>k267 a4 hu
   let p10:=fun hu=>k517 hu p6 p7 p8 p0 p9
   let p11:=fun hu=>k483 hu p0 p5 p10
   let p12:=fun hu=>k518 hu p2 p1 a3
   let p13:=nn (fun hu=>k62 p11 p12 hu)
   let p14:=fun hu=>k335 hu p13
   let p15:=nn (fun hu=>k60 hu p10 p14)
   let p16:=fun hu=>k153 p15 hu
   let p17:=nn (fun hu=>k67 p16 hu p7)
   let p18:=fun hu=>k70 hu a0
   let p19:=fun hu=>k410 p17 p18 p6 hu
   let p20:=fun hu=>k328 hu p17
   k484 p13 p19 p20
  have k520:c 50 = 1 → c 54 ≠ 1 → c 47 = 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k280 hu a0
   let p1:=fun hu=>k328 hu a0
   let p2:=nn (fun hu=>k484 a2 hu p1)
   let p3:=fun hu=>k355 hu p2
   let p4:=nn (fun hu=>k19 hu p0 p3)
   let p5:=fun hu=>k491 hu a2 p3
   let p6:=nn (fun hu=>k47 hu p5 a3)
   k277 p4 p6
  have k521:c 47 = 2 → c 37 ≠ 2 → c 32 ≠ 1 → c 50 ≠ 2 → c 20 ≠ 0 → c 12 ≠ 0 → c 52 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=nn (fun hu=>k71 a6 hu p0)
   let p2:=fun hu=>k275 p1 hu
   let p3:=fun hu=>k520 hu p2 a0 a1
   let p4:=nn (fun hu=>k67 hu p3 a3)
   let p5:=fun hu=>k153 hu p4
   let p6:=fun hu=>k335 hu a0
   let p7:=nn (fun hu=>k60 p5 hu p6)
   let p8:=fun hu=>k156 hu p4
   let p9:=nn (fun hu=>k42 p8 a2 hu)
   let p10:=fun hu=>k321 hu p9
   k517 p7 p10 a3 a4 a5 a7
  have k522:c 47 = 1 → c 41 = 1 → c 55 ≠ 0 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k518 a0 hu a2 a3
   let p1:=fun hu=>k240 a0 hu
   let p2:=nn (fun hu=>k71 a3 p1 hu)
   k504 p0 a1 p2
  have k523:c 46 = 1 → c 32 ≠ 1 → c 50 ≠ 2 → c 20 ≠ 0 → c 12 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=nn (fun hu=>k67 hu p0 a2)
   let p2:=fun hu=>k156 hu p1
   let p3:=nn (fun hu=>k517 a0 hu a2 a3 a4 a5)
   let p4:=fun hu=>k321 p3 hu
   k42 p2 a1 p4
  have k524:c 56 = 0 → c 0 ≠ 2 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k251 a3 hu
   let p1:=fun hu=>k519 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=nn (fun hu=>k512 p1 hu a0 a2 a3)
   let p4:=fun hu=>k33 p3 hu
   let p5:=nn (fun hu=>k453 p2 p4 hu)
   let p6:=fun hu=>k142 hu a0
   let p7:=fun hu=>k522 hu p5 p6 a2
   let p8:=fun hu=>k359 hu
   let p9:=fun hu=>k90 p3 hu
   let p10:=nn (fun hu=>k45 p8 p9 hu)
   let p11:=fun hu=>k342 p10 hu
   let p12:=fun hu=>k285 p3 hu
   let p13:=fun hu=>k511 hu a0 a2 a3
   let p14:=fun hu=>k270 hu a0
   let p15:=fun hu=>k171 hu a0
   let p16:=fun hu=>k267 a3 hu
   let p17:=fun hu=>k521 hu p11 p12 p13 p14 p15 a2 p16
   let p18:=nn (fun hu=>k62 hu p7 p17)
   let p19:=fun hu=>k523 hu p12 p13 p14 p15 p16
   let p20:=nn (fun hu=>k483 p18 p15 hu p19)
   let p21:=fun hu=>k141 hu p20
   let p22:=fun hu=>k18 hu p20
   let p23:=fun hu=>k505 hu p21 p22 p6
   let p24:=fun hu=>k362 hu
   let p25:=fun hu=>k293 hu p5
   let p26:=nn (fun hu=>k34 p24 p25 hu)
   let p27:=fun hu=>k122 p26 hu
   let p28:=nn (fun hu=>k55 hu p23 p27)
   let p29:=fun hu=>k95 hu p28
   let p30:=nn (fun hu=>k12 p29 hu p21)
   let p31:=fun hu=>k504 p23 p5 hu
   let p32:=nn (fun hu=>k71 a2 hu p31)
   k149 p30 p32
  have k525:c 0 ≠ 2 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k524 hu a0 a1 a2
   let p1:=fun hu=>k472 a2 hu
   let p2:=nn (fun hu=>k77 p0 hu p1)
   let p3:=fun hu=>k172 hu p2
   let p4:=fun hu=>k271 hu p2
   let p5:=fun hu=>k163 hu p2
   let p6:=nn (fun hu=>k2 hu p5 a0)
   let p7:=fun hu=>k263 p6 hu
   let p8:=fun hu=>k267 a2 hu
   let p9:=nn (fun hu=>k44 p7 p8 hu)
   let p10:=fun hu=>k309 hu p9
   let p11:=nn (fun hu=>k25 hu p4 p10)
   let p12:=fun hu=>k106 p11 hu
   let p13:=fun hu=>k339 a2 hu
   let p14:=nn (fun hu=>k489 p2 hu a0)
   let p15:=fun hu=>k180 hu p14
   let p16:=fun hu=>k362 hu
   let p17:=fun hu=>k151 p6 hu
   let p18:=fun hu=>k358 hu
   let p19:=nn (fun hu=>k50 p17 p18 hu)
   let p20:=fun hu=>k221 hu p19
   let p21:=nn (fun hu=>k34 p16 hu p20)
   let p22:=fun hu=>k121 p21 hu
   let p23:=nn (fun hu=>k55 p15 p22 hu)
   let p24:=fun hu=>k332 p23 hu
   let p25:=nn (fun hu=>k65 hu p13 p24)
   let p26:=fun hu=>k188 hu p25
   let p27:=fun hu=>k293 p21 hu
   let p28:=nn (fun hu=>k52 p26 p27 hu)
   let p29:=fun hu=>k259 p28 hu
   let p30:=nn (fun hu=>k458 a2 p7 hu p29)
   let p31:=fun hu=>k320 p30 hu
   let p32:=fun hu=>k251 a2 hu
   let p33:=nn (fun hu=>k69 hu p32 p29)
   let p34:=nn (fun hu=>k453 p33 hu p27)
   let p35:=fun hu=>k286 p34 hu
   let p36:=nn (fun hu=>k42 hu p31 p35)
   let p37:=fun hu=>k156 p36 hu
   let p38:=fun hu=>k84 hu p11
   let p39:=fun hu=>k146 hu p30
   let p40:=nn (fun hu=>k13 p38 p39 hu)
   let p41:=fun hu=>k249 p40 hu
   let p42:=nn (fun hu=>k67 p37 hu p41)
   let p43:=fun hu=>k288 hu p42
   let p44:=nn (fun hu=>k48 p12 p43 hu)
   let p45:=fun hu=>k255 hu p44
   let p46:=nn (fun hu=>k15 hu p3 p45)
   let p47:=fun hu=>k154 hu p42
   let p48:=nn (fun hu=>k503 p41 p43 hu p24 p29 p27 a1 a2)
   let p49:=fun hu=>k335 hu p48
   let p50:=nn (fun hu=>k60 hu p47 p49)
   k92 p46 p50
  have k526:c 41 = 2 → c 43 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=nn (fun hu=>k65 hu a2 p0)
   let p2:=fun hu=>k330 hu p1
   let p3:=fun hu=>k362 hu
   let p4:=fun hu=>k294 hu a0
   let p5:=nn (fun hu=>k34 p3 hu p4)
   let p6:=fun hu=>k121 p5 hu
   k55 p2 p6 a1
  have k527:c 51 ≠ 0 → c 47 ≠ 1 → c 50 ≠ 2 → c 38 ≠ 2 → c 10 ≠ 2 → c 13 ≠ 2 → c 15 ≠ 0 → c 51 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k69 a0 a7 hu)
   let p1:=fun hu=>k100 hu p0
   let p2:=nn (fun hu=>k20 a6 hu p1)
   let p3:=fun hu=>k146 hu p2
   let p4:=nn (fun hu=>k13 hu p3 a4)
   let p5:=fun hu=>k247 p4 hu
   let p6:=nn (fun hu=>k67 p5 hu a2)
   let p7:=fun hu=>k410 p6 a0 p1 hu
   let p8:=fun hu=>k328 hu p6
   let p9:=fun hu=>k484 hu p7 p8
   let p10:=nn (fun hu=>k62 hu a1 p9)
   let p11:=fun hu=>k288 hu p6
   let p12:=nn (fun hu=>k48 hu p11 a3)
   let p13:=fun hu=>k253 hu p12
   let p14:=fun hu=>k154 hu p6
   k483 p10 p13 a5 p14
  have k528:c 12 ≠ 0 → c 37 ≠ 2 → c 32 ≠ 1 → c 47 ≠ 1 → c 50 ≠ 2 → c 13 ≠ 2 → c 20 ≠ 0 → c 52 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k521 hu a1 a2 a4 a6 a0 a7 a8
   let p1:=nn (fun hu=>k62 hu a3 p0)
   let p2:=fun hu=>k523 hu a2 a4 a6 a0 a8
   k483 p1 a0 a5 p2
  have k529:c 43 ≠ 1 → c 50 ≠ 2 → c 56 = 1 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k267 a4 hu
   let p1:=nn (fun hu=>k525 hu a3 a4)
   let p2:=fun hu=>k265 p1 hu
   let p3:=nn (fun hu=>k44 hu p0 p2)
   let p4:=fun hu=>k207 hu p3
   let p5:=fun hu=>k359 hu
   let p6:=fun hu=>k358 hu
   let p7:=fun hu=>k152 p1 hu
   let p8:=nn (fun hu=>k50 hu p6 p7)
   let p9:=fun hu=>k322 p8 hu
   let p10:=fun hu=>k143 hu a2
   let p11:=nn (fun hu=>k76 p9 p10 hu)
   let p12:=fun hu=>k182 hu p11
   let p13:=nn (fun hu=>k55 hu a0 p12)
   let p14:=fun hu=>k330 p13 hu
   let p15:=fun hu=>k339 a4 hu
   let p16:=nn (fun hu=>k65 p14 p15 hu)
   let p17:=fun hu=>k198 hu a4
   let p18:=fun hu=>k238 p1 hu
   let p19:=nn (fun hu=>k5 hu p17 p18)
   let p20:=fun hu=>k282 p19 hu
   let p21:=nn (fun hu=>k460 p16 p20 hu a0)
   let p22:=fun hu=>k150 p21 hu
   let p23:=nn (fun hu=>k71 a3 hu p22)
   let p24:=fun hu=>k240 hu p23
   let p25:=fun hu=>k307 hu p3
   let p26:=fun hu=>k271 hu a2
   let p27:=nn (fun hu=>k25 p25 p26 hu)
   let p28:=fun hu=>k108 p27 hu
   let p29:=fun hu=>k86 hu p27
   let p30:=fun hu=>k111 hu p11
   let p31:=fun hu=>k251 a4 hu
   let p32:=nn (fun hu=>k527 hu p24 a1 p28 p29 p30 p4 p31)
   let p33:=fun hu=>k78 hu p32
   let p34:=fun hu=>k217 hu p16
   let p35:=fun hu=>k404 hu p31 p14 p34 p17
   let p36:=nn (fun hu=>k32 p33 hu p35)
   let p37:=fun hu=>k90 p36 hu
   let p38:=nn (fun hu=>k45 p5 p37 hu)
   let p39:=fun hu=>k342 p38 hu
   let p40:=fun hu=>k285 p36 hu
   let p41:=nn (fun hu=>k528 hu p39 p40 p24 a1 p30 p25 a3 p0)
   let p42:=fun hu=>k253 p41 hu
   let p43:=nn (fun hu=>k48 p42 hu p28)
   let p44:=fun hu=>k288 p43 hu
   let p45:=nn (fun hu=>k67 hu p44 a1)
   let p46:=fun hu=>k247 hu p45
   let p47:=nn (fun hu=>k13 p46 hu p29)
   let p48:=fun hu=>k146 p47 hu
   let p49:=fun hu=>k156 hu p45
   let p50:=nn (fun hu=>k42 p49 p40 hu)
   let p51:=fun hu=>k321 hu p50
   k20 p4 p48 p51
  have k530:c 50 ≠ 2 → c 56 = 1 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k267 a3 hu
   let p1:=nn (fun hu=>k525 hu a2 a3)
   let p2:=fun hu=>k265 p1 hu
   let p3:=nn (fun hu=>k44 hu p0 p2)
   let p4:=fun hu=>k207 hu p3
   let p5:=fun hu=>k359 hu
   let p6:=nn (fun hu=>k529 hu a0 a1 a2 a3)
   let p7:=fun hu=>k358 hu
   let p8:=fun hu=>k152 p1 hu
   let p9:=nn (fun hu=>k50 hu p7 p8)
   let p10:=fun hu=>k322 p9 hu
   let p11:=fun hu=>k518 hu p6 p10 a2
   let p12:=fun hu=>k307 hu p3
   let p13:=fun hu=>k271 hu a1
   let p14:=nn (fun hu=>k25 p12 p13 hu)
   let p15:=fun hu=>k108 p14 hu
   let p16:=fun hu=>k86 hu p14
   let p17:=fun hu=>k143 hu a1
   let p18:=nn (fun hu=>k76 p10 p17 hu)
   let p19:=fun hu=>k111 hu p18
   let p20:=fun hu=>k251 a3 hu
   let p21:=nn (fun hu=>k527 hu p11 a0 p15 p16 p19 p4 p20)
   let p22:=fun hu=>k257 hu p21
   let p23:=fun hu=>k56 p6 hu
   let p24:=fun hu=>k339 a3 hu
   let p25:=fun hu=>k526 hu p23 p24
   let p26:=nn (fun hu=>k52 p22 hu p25)
   let p27:=fun hu=>k191 hu p26
   let p28:=nn (fun hu=>k45 p5 p27 hu)
   let p29:=fun hu=>k342 p28 hu
   let p30:=fun hu=>k78 hu p21
   let p31:=fun hu=>k91 hu p28
   let p32:=nn (fun hu=>k32 p30 hu p31)
   let p33:=fun hu=>k285 p32 hu
   let p34:=nn (fun hu=>k528 hu p29 p33 p11 a0 p19 p12 a2 p0)
   let p35:=fun hu=>k253 p34 hu
   let p36:=nn (fun hu=>k48 p35 hu p15)
   let p37:=fun hu=>k288 p36 hu
   let p38:=nn (fun hu=>k67 hu p37 a0)
   let p39:=fun hu=>k247 hu p38
   let p40:=nn (fun hu=>k13 p39 hu p16)
   let p41:=fun hu=>k146 p40 hu
   let p42:=fun hu=>k156 hu p38
   let p43:=nn (fun hu=>k42 p42 p33 hu)
   let p44:=fun hu=>k321 hu p43
   k20 p4 p41 p44
  have k531:c 37 = 1 → c 47 ≠ 1 → c 23 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k491 a0 hu a3
   let p1:=nn (fun hu=>k62 hu a1 p0)
   let p2:=fun hu=>k177 hu p1
   let p3:=nn (fun hu=>k508 a0 hu a3)
   let p4:=fun hu=>k223 hu p3
   k31 p2 p4 a2
  have k532:c 56 = 1 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k251 a2 hu
   let p1:=fun hu=>k267 a2 hu
   let p2:=nn (fun hu=>k525 hu a1 a2)
   let p3:=fun hu=>k265 p2 hu
   let p4:=nn (fun hu=>k44 hu p1 p3)
   let p5:=fun hu=>k207 hu p4
   let p6:=nn (fun hu=>k530 hu a0 a1 a2)
   let p7:=fun hu=>k158 hu p6
   let p8:=fun hu=>k509 hu p5 p7 p0
   let p9:=fun hu=>k117 hu p6
   let p10:=fun hu=>k358 hu
   let p11:=fun hu=>k152 p2 hu
   let p12:=nn (fun hu=>k50 hu p10 p11)
   let p13:=fun hu=>k322 p12 hu
   let p14:=fun hu=>k339 a2 hu
   let p15:=fun hu=>k506 hu p6 p13 a1 p14
   let p16:=fun hu=>k329 hu p6
   let p17:=fun hu=>k281 hu p6
   let p18:=fun hu=>k531 hu p15 p16 p17
   let p19:=fun hu=>k364 hu p9 p18
   let p20:=nn (fun hu=>k32 p8 p19 hu)
   let p21:=fun hu=>k80 p20 hu
   let p22:=nn (fun hu=>k69 hu p0 p21)
   let p23:=fun hu=>k257 hu p22
   let p24:=fun hu=>k359 hu
   let p25:=fun hu=>k91 p20 hu
   let p26:=nn (fun hu=>k45 p24 hu p25)
   let p27:=fun hu=>k191 p26 hu
   let p28:=fun hu=>k143 hu a0
   let p29:=nn (fun hu=>k76 p13 p28 hu)
   let p30:=fun hu=>k182 hu p29
   let p31:=fun hu=>k526 hu p30 p14
   k52 p23 p27 p31
  have k533:c 46 = 2 → c 51 = 2 → c 47 ≠ 1 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k198 hu a4
   let p1:=fun hu=>k335 a0 hu
   let p2:=nn (fun hu=>k62 hu a2 p1)
   let p3:=fun hu=>k532 hu a3 a4
   let p4:=fun hu=>k472 a4 hu
   let p5:=nn (fun hu=>k77 hu p3 p4)
   let p6:=fun hu=>k171 hu p5
   let p7:=fun hu=>k61 hu a0
   let p8:=nn (fun hu=>k483 p2 p6 hu p7)
   let p9:=fun hu=>k141 hu p8
   let p10:=fun hu=>k18 hu p8
   let p11:=fun hu=>k142 hu p5
   let p12:=fun hu=>k505 hu p9 p10 p11
   let p13:=fun hu=>k383 hu a1 p0 p12
   let p14:=nn (fun hu=>k12 p13 hu p9)
   let p15:=nn (fun hu=>k500 p9 p13 p10 hu p12 p6 a3 a4)
   let p16:=fun hu=>k504 p12 p15 hu
   let p17:=nn (fun hu=>k71 a3 hu p16)
   k149 p14 p17
  have k534:c 51 = 2 → c 47 ≠ 1 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k100 hu a0
   let p1:=fun hu=>k532 hu a2 a3
   let p2:=fun hu=>k472 a3 hu
   let p3:=nn (fun hu=>k77 hu p1 p2)
   let p4:=fun hu=>k511 hu p3 a2 a3
   let p5:=fun hu=>k270 hu p3
   let p6:=fun hu=>k171 hu p3
   let p7:=fun hu=>k267 a3 hu
   let p8:=fun hu=>k517 hu p0 p4 p5 p6 p7
   let p9:=fun hu=>k533 hu a0 a1 a2 a3
   let p10:=nn (fun hu=>k60 hu p8 p9)
   let p11:=fun hu=>k333 p10 hu
   let p12:=nn (fun hu=>k62 p11 a1 hu)
   let p13:=fun hu=>k153 p10 hu
   let p14:=nn (fun hu=>k67 p13 hu p4)
   let p15:=fun hu=>k70 hu a0
   let p16:=fun hu=>k410 p14 p15 p0 hu
   let p17:=fun hu=>k328 hu p14
   k484 p12 p16 p17
  have k535:c 47 ≠ 1 → c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k251 a2 hu
   let p1:=fun hu=>k534 hu a0 a1 a2
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=fun hu=>k532 hu a1 a2
   let p4:=fun hu=>k472 a2 hu
   let p5:=nn (fun hu=>k77 hu p3 p4)
   let p6:=nn (fun hu=>k512 p1 hu p5 a1 a2)
   let p7:=fun hu=>k33 p6 hu
   let p8:=nn (fun hu=>k453 p2 p7 hu)
   let p9:=fun hu=>k171 hu p5
   let p10:=fun hu=>k359 hu
   let p11:=fun hu=>k90 p6 hu
   let p12:=nn (fun hu=>k45 p10 p11 hu)
   let p13:=fun hu=>k342 p12 hu
   let p14:=fun hu=>k285 p6 hu
   let p15:=fun hu=>k511 hu p5 a1 a2
   let p16:=fun hu=>k270 hu p5
   let p17:=fun hu=>k267 a2 hu
   let p18:=nn (fun hu=>k528 p9 p13 p14 a0 p15 hu p16 a1 p17)
   let p19:=fun hu=>k141 hu p18
   let p20:=fun hu=>k18 hu p18
   let p21:=fun hu=>k142 hu p5
   let p22:=fun hu=>k505 hu p19 p20 p21
   let p23:=nn (fun hu=>k445 p8 hu p22)
   let p24:=fun hu=>k198 hu a2
   let p25:=nn (fun hu=>k525 hu a1 a2)
   let p26:=fun hu=>k238 p25 hu
   let p27:=nn (fun hu=>k5 hu p24 p26)
   let p28:=fun hu=>k282 p27 hu
   k460 p23 p28 p19 p22
  have k536:c 52 ≠ 0 → c 22 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k532 hu a0 a1
   let p1:=fun hu=>k472 a1 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=nn (fun hu=>k535 hu a0 a1)
   let p5:=fun hu=>k142 hu p2
   let p6:=fun hu=>k339 a1 hu
   let p7:=fun hu=>k506 p4 hu p5 a0 p6
   let p8:=fun hu=>k198 hu a1
   let p9:=nn (fun hu=>k525 hu a0 a1)
   let p10:=fun hu=>k238 p9 hu
   let p11:=nn (fun hu=>k5 hu p8 p10)
   let p12:=fun hu=>k282 p11 hu
   let p13:=fun hu=>k240 p4 hu
   let p14:=nn (fun hu=>k71 a0 p13 hu)
   let p15:=fun hu=>k150 hu p14
   let p16:=fun hu=>k518 p4 hu p5 a0
   let p17:=fun hu=>k460 hu p12 p15 p16
   let p18:=fun hu=>k276 p14 hu
   let p19:=fun hu=>k522 p4 hu p5 a0
   let p20:=nn (fun hu=>k498 p7 hu p17 p18 p19 a1)
   let p21:=fun hu=>k254 hu p20
   let p22:=nn (fun hu=>k15 p3 p21 hu)
   let p23:=fun hu=>k317 hu p4
   let p24:=nn (fun hu=>k500 p15 hu p23 p19 p16 p3 a0 a1)
   let p25:=fun hu=>k139 p24 hu
   let p26:=nn (fun hu=>k17 p25 p23 hu)
   k161 p22 p26
  have k537:c 50 = 1 → c 22 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k116 hu a0
   let p1:=fun hu=>k280 hu a0
   let p2:=nn (fun hu=>k536 hu a1)
   let p3:=nn (fun hu=>k449 p2 hu)
   let p4:=fun hu=>k355 hu p3
   let p5:=nn (fun hu=>k19 hu p1 p4)
   let p6:=fun hu=>k277 p5 hu
   let p7:=fun hu=>k75 hu p3
   let p8:=fun hu=>k508 hu p7 p4
   let p9:=nn (fun hu=>k47 p6 p8 hu)
   let p10:=fun hu=>k202 hu p9
   let p11:=nn (fun hu=>k6 hu p0 p10)
   let p12:=fun hu=>k302 p11 hu
   let p13:=fun hu=>k364 hu p10 p8
   let p14:=nn (fun hu=>k32 p12 p13 hu)
   let p15:=fun hu=>k251 a1 hu
   let p16:=fun hu=>k87 hu p2
   let p17:=fun hu=>k356 hu
   let p18:=nn (fun hu=>k14 p16 p17 hu)
   let p19:=fun hu=>k204 p18 hu
   let p20:=fun hu=>k198 hu a1
   let p21:=nn (fun hu=>k404 p14 p15 hu p19 p20)
   let p22:=fun hu=>k188 hu p21
   let p23:=fun hu=>k359 hu
   let p24:=fun hu=>k342 hu p9
   let p25:=nn (fun hu=>k45 p23 hu p24)
   let p26:=fun hu=>k191 p25 hu
   let p27:=nn (fun hu=>k407 p21 p2 hu)
   let p28:=fun hu=>k56 p27 hu
   let p29:=fun hu=>k339 a1 hu
   let p30:=fun hu=>k526 hu p28 p29
   k52 p22 p26 p30
  have k538:c 24 = 2 → c 22 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k251 a1 hu
   let p1:=fun hu=>k80 a0 hu
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=nn (fun hu=>k536 hu a1)
   let p4:=fun hu=>k87 hu p3
   let p5:=fun hu=>k356 hu
   let p6:=nn (fun hu=>k14 p4 p5 hu)
   let p7:=fun hu=>k204 p6 hu
   let p8:=fun hu=>k359 hu
   let p9:=fun hu=>k91 a0 hu
   let p10:=nn (fun hu=>k45 p8 hu p9)
   let p11:=fun hu=>k191 p10 hu
   let p12:=fun hu=>k198 hu a1
   let p13:=nn (fun hu=>k394 p2 hu p7 p11 p12)
   let p14:=nn (fun hu=>k407 p13 p3 hu)
   let p15:=fun hu=>k257 hu p2
   let p16:=nn (fun hu=>k52 p15 p11 hu)
   let p17:=fun hu=>k339 a1 hu
   let p18:=nn (fun hu=>k526 p16 hu p17)
   k56 p14 p18
  have k539:c 47 = 1 → c 22 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k317 hu a0
   let p1:=fun hu=>k178 hu a0
   let p2:=nn (fun hu=>k536 hu a1)
   let p3:=nn (fun hu=>k449 p2 hu)
   let p4:=fun hu=>k224 hu p3
   let p5:=nn (fun hu=>k31 hu p1 p4)
   let p6:=fun hu=>k327 p5 hu
   let p7:=fun hu=>k537 hu a1
   let p8:=nn (fun hu=>k67 p6 p7 hu)
   let p9:=fun hu=>k117 hu p8
   let p10:=fun hu=>k75 hu p3
   let p11:=fun hu=>k355 hu p3
   let p12:=fun hu=>k508 hu p10 p11
   let p13:=fun hu=>k364 hu p9 p12
   let p14:=fun hu=>k538 hu a1
   let p15:=nn (fun hu=>k32 hu p13 p14)
   let p16:=fun hu=>k158 hu p8
   let p17:=fun hu=>k251 a1 hu
   let p18:=nn (fun hu=>k509 p15 hu p16 p17)
   let p19:=fun hu=>k249 hu p8
   let p20:=fun hu=>k267 a1 hu
   let p21:=nn (fun hu=>k507 p18 p19 hu p20)
   let p22:=fun hu=>k106 p21 hu
   let p23:=fun hu=>k63 hu a0
   let p24:=nn (fun hu=>k399 p8 p22 p23 p0 hu)
   let p25:=fun hu=>k161 p24 hu
   let p26:=nn (fun hu=>k17 hu p0 p25)
   let p27:=fun hu=>k270 p21 hu
   let p28:=fun hu=>k472 a1 hu
   let p29:=nn (fun hu=>k77 p27 hu p28)
   let p30:=fun hu=>k207 p18 hu
   let p31:=nn (fun hu=>k44 p30 p20 hu)
   let p32:=fun hu=>k265 hu p31
   let p33:=nn (fun hu=>k489 p29 hu p32)
   k109 p26 p33
  have k540:c 20 = 0 → c 22 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k270 a0 hu
   let p1:=fun hu=>k472 a1 hu
   let p2:=nn (fun hu=>k77 p0 hu p1)
   let p3:=fun hu=>k307 a0 hu
   let p4:=fun hu=>k267 a1 hu
   let p5:=nn (fun hu=>k44 p3 p4 hu)
   let p6:=fun hu=>k265 hu p5
   let p7:=nn (fun hu=>k489 p2 hu p6)
   let p8:=fun hu=>k180 hu p7
   let p9:=fun hu=>k362 hu
   let p10:=fun hu=>k163 hu p2
   let p11:=nn (fun hu=>k2 hu p10 p6)
   let p12:=fun hu=>k151 p11 hu
   let p13:=fun hu=>k358 hu
   let p14:=nn (fun hu=>k50 p12 p13 hu)
   let p15:=fun hu=>k221 hu p14
   let p16:=nn (fun hu=>k34 p9 hu p15)
   let p17:=fun hu=>k121 p16 hu
   let p18:=nn (fun hu=>k536 hu a1)
   let p19:=fun hu=>k148 hu p18
   let p20:=fun hu=>k109 hu p7
   let p21:=fun hu=>k239 hu p18
   let p22:=fun hu=>k539 hu a1
   let p23:=nn (fun hu=>k62 p21 p22 hu)
   let p24:=fun hu=>k318 hu p23
   let p25:=nn (fun hu=>k17 p20 hu p24)
   let p26:=fun hu=>k140 hu p25
   let p27:=nn (fun hu=>k12 p19 p26 hu)
   let p28:=fun hu=>k97 p27 hu
   k55 p8 p17 p28
  have k541:c 51 ≠ 0 → c 22 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k539 hu a1
   let p1:=fun hu=>k251 a1 hu
   let p2:=nn (fun hu=>k69 a0 p1 hu)
   let p3:=fun hu=>k100 hu p2
   let p4:=nn (fun hu=>k536 hu a1)
   let p5:=fun hu=>k239 hu p4
   let p6:=nn (fun hu=>k62 p5 p0 hu)
   let p7:=fun hu=>k538 hu a1
   let p8:=fun hu=>k540 hu a1
   let p9:=fun hu=>k267 a1 hu
   let p10:=fun hu=>k502 hu p3 p6 p7 p8 p9
   let p11:=fun hu=>k537 hu a1
   let p12:=nn (fun hu=>k67 hu p11 p10)
   let p13:=fun hu=>k153 hu p12
   let p14:=fun hu=>k335 hu p6
   let p15:=nn (fun hu=>k60 p13 hu p14)
   let p16:=nn (fun hu=>k517 p15 p3 p10 p8 hu p9)
   let p17:=fun hu=>k171 p16 hu
   let p18:=fun hu=>k472 a1 hu
   let p19:=nn (fun hu=>k77 p17 hu p18)
   let p20:=fun hu=>k271 hu p19
   let p21:=nn (fun hu=>k25 p8 p20 hu)
   let p22:=fun hu=>k108 p21 hu
   let p23:=fun hu=>k86 hu p21
   let p24:=fun hu=>k318 hu p6
   let p25:=fun hu=>k507 hu p23 p8 p9
   k527 a0 p0 p10 p22 p23 p24 p25 p1
  have k542:c 22 = 1 → False :=fun a0=>
   let p0:=fun hu=>k540 hu a0
   let p1:=fun hu=>k537 hu a0
   let p2:=nn (fun hu=>k541 hu a0)
   let p3:=fun hu=>k78 hu p2
   let p4:=fun hu=>k538 hu a0
   let p5:=nn (fun hu=>k32 p3 hu p4)
   let p6:=nn (fun hu=>k536 hu a0)
   let p7:=fun hu=>k239 hu p6
   let p8:=fun hu=>k539 hu a0
   let p9:=nn (fun hu=>k62 p7 p8 hu)
   let p10:=nn (fun hu=>k449 p6 hu)
   let p11:=fun hu=>k355 hu p10
   let p12:=fun hu=>k491 hu p9 p11
   let p13:=nn (fun hu=>k364 p5 hu p12)
   let p14:=fun hu=>k117 p13 hu
   let p15:=nn (fun hu=>k67 hu p1 p14)
   let p16:=fun hu=>k153 hu p15
   let p17:=fun hu=>k335 hu p9
   let p18:=nn (fun hu=>k60 p16 hu p17)
   let p19:=fun hu=>k156 hu p15
   let p20:=fun hu=>k285 p5 hu
   let p21:=nn (fun hu=>k42 p19 p20 hu)
   let p22:=fun hu=>k321 hu p21
   let p23:=fun hu=>k267 a0 hu
   let p24:=nn (fun hu=>k517 p18 p22 p14 p0 hu p23)
   let p25:=fun hu=>k171 p24 hu
   let p26:=fun hu=>k472 a0 hu
   let p27:=nn (fun hu=>k77 p25 hu p26)
   let p28:=fun hu=>k271 hu p27
   let p29:=fun hu=>k247 hu p15
   let p30:=fun hu=>k98 hu p2
   let p31:=nn (fun hu=>k20 p30 hu p22)
   let p32:=fun hu=>k146 hu p31
   let p33:=nn (fun hu=>k13 p29 p32 hu)
   let p34:=fun hu=>k86 p33 hu
   k25 p0 p28 p34
  have k543:c 22 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k496 hu
   let p1:=fun hu=>k542 hu
   k29 p0 p1 a0
  have k544:c 2 = 2 → False :=fun a0=>
   let p0:=fun hu=>k199 a0 hu
   k543 p0
  have k545:c 51 = 2 → False :=fun a0=>
   let p0:=fun hu=>k252 hu a0
   k543 p0
  have k546:c 34 = 2 → False :=fun a0=>
   let p0:=fun hu=>k268 hu a0
   k543 p0
  have k547:c 48 = 2 → False :=fun a0=>
   let p0:=fun hu=>k340 hu a0
   k543 p0
  have k548:c 2 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k544 hu
   k5 a0 p0 p1
  have k549:c 0 = 0 → False :=fun a0=>
   let p0:=fun hu=>k237 a0 hu
   k548 p0
  have k550:c 17 = 0 → False :=fun a0=>
   let p0:=fun hu=>k282 hu a0
   k548 p0
  have k551:c 15 = 1 → c 47 = 2 → c 10 ≠ 2 → c 50 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k146 hu a0
   let p1:=nn (fun hu=>k13 hu p0 a2)
   let p2:=fun hu=>k247 p1 hu
   let p3:=nn (fun hu=>k67 p2 hu a3)
   let p4:=fun hu=>k328 hu p3
   let p5:=nn (fun hu=>k484 a1 hu p4)
   let p6:=fun hu=>k75 hu p5
   let p7:=fun hu=>k359 hu
   let p8:=fun hu=>k99 a0 hu
   let p9:=fun hu=>k545 hu
   let p10:=nn (fun hu=>k69 hu p8 p9)
   let p11:=fun hu=>k78 hu p10
   let p12:=nn (fun hu=>k32 p11 hu a4)
   let p13:=fun hu=>k90 p12 hu
   let p14:=nn (fun hu=>k45 p7 p13 hu)
   let p15:=fun hu=>k342 p14 hu
   k520 p3 p6 a1 p15
  have k552:c 51 ≠ 1 → c 32 ≠ 2 → c 47 = 2 → c 15 ≠ 0 → c 50 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k509 hu a3 a1 a0
   let p1:=nn (fun hu=>k32 p0 hu a5)
   let p2:=fun hu=>k285 p1 hu
   let p3:=nn (fun hu=>k42 hu p2 a1)
   let p4:=fun hu=>k156 p3 hu
   let p5:=nn (fun hu=>k67 p4 hu a4)
   let p6:=fun hu=>k359 hu
   let p7:=fun hu=>k90 p1 hu
   let p8:=nn (fun hu=>k45 p6 p7 hu)
   let p9:=fun hu=>k342 p8 hu
   let p10:=nn (fun hu=>k520 p5 hu a2 p9)
   let p11:=fun hu=>k328 hu p5
   let p12:=nn (fun hu=>k484 a2 hu p11)
   k75 p10 p12
  have k553:c 48 = 1 → c 52 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k550 hu
   let p2:=fun hu=>k216 hu a0
   let p3:=nn (fun hu=>k23 p1 p2 hu)
   let p4:=fun hu=>k204 hu p3
   let p5:=nn (fun hu=>k14 hu p0 p4)
   let p6:=fun hu=>k87 p5 hu
   let p7:=fun hu=>k331 hu a0
   let p8:=nn (fun hu=>k55 hu p7 a2)
   let p9:=fun hu=>k95 hu p8
   let p10:=fun hu=>k315 hu p3
   let p11:=nn (fun hu=>k12 p9 hu p10)
   let p12:=fun hu=>k149 p11 hu
   k71 p6 p12 a1
  have k554:c 47 = 2 → c 10 ≠ 2 → c 15 ≠ 0 → c 43 ≠ 2 → c 50 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=fun hu=>k553 hu p0 a3
   let p2:=fun hu=>k547 hu
   let p3:=nn (fun hu=>k65 hu p1 p2)
   let p4:=fun hu=>k188 hu p3
   let p5:=fun hu=>k526 hu a3 p1
   let p6:=nn (fun hu=>k52 p4 hu p5)
   let p7:=fun hu=>k551 hu a0 a1 a4 a5
   let p8:=nn (fun hu=>k20 a2 p7 hu)
   let p9:=fun hu=>k321 p8 hu
   let p10:=nn (fun hu=>k552 hu p9 a0 a2 a4 a5)
   k258 p6 p10
  have k555:c 50 = 1 → c 41 = 1 → c 47 ≠ 2 → c 38 ≠ 2 → c 56 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k280 hu a0
   let p1:=fun hu=>k288 hu a0
   let p2:=nn (fun hu=>k48 hu p1 a3)
   let p3:=fun hu=>k253 hu p2
   let p4:=fun hu=>k172 hu a4
   let p5:=nn (fun hu=>k15 p3 p4 hu)
   let p6:=fun hu=>k161 p5 hu
   let p7:=fun hu=>k154 hu a0
   let p8:=fun hu=>k483 hu p3 p6 p7
   let p9:=nn (fun hu=>k62 p8 hu a2)
   let p10:=fun hu=>k547 hu
   let p11:=nn (fun hu=>k445 a1 p10 hu)
   let p12:=fun hu=>k358 hu
   let p13:=fun hu=>k549 hu
   let p14:=fun hu=>k163 hu a4
   let p15:=nn (fun hu=>k2 p13 p14 hu)
   let p16:=fun hu=>k152 p15 hu
   let p17:=nn (fun hu=>k50 hu p12 p16)
   let p18:=fun hu=>k322 p17 hu
   let p19:=nn (fun hu=>k518 p9 p11 p18 hu)
   let p20:=nn (fun hu=>k449 p19 hu)
   let p21:=fun hu=>k355 hu p20
   let p22:=nn (fun hu=>k19 hu p0 p21)
   let p23:=fun hu=>k75 hu p20
   let p24:=fun hu=>k508 hu p23 p21
   let p25:=fun hu=>k359 hu
   let p26:=fun hu=>k191 hu a1
   let p27:=nn (fun hu=>k45 p25 p26 hu)
   let p28:=fun hu=>k342 p27 hu
   let p29:=nn (fun hu=>k47 hu p24 p28)
   k277 p22 p29
  have k556:c 41 = 1 → c 34 = 0 → c 56 = 1 → c 50 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k207 hu a1
   let p1:=fun hu=>k307 hu a1
   let p2:=fun hu=>k271 hu a2
   let p3:=nn (fun hu=>k25 p1 p2 hu)
   let p4:=fun hu=>k86 hu p3
   let p5:=fun hu=>k362 hu
   let p6:=fun hu=>k293 hu a0
   let p7:=nn (fun hu=>k34 p5 p6 hu)
   let p8:=fun hu=>k122 p7 hu
   let p9:=fun hu=>k554 hu p4 p0 p8 a3 a4
   let p10:=fun hu=>k108 p3 hu
   let p11:=fun hu=>k555 hu a0 p9 p10 a2
   let p12:=nn (fun hu=>k67 hu p11 a3)
   let p13:=fun hu=>k247 hu p12
   let p14:=nn (fun hu=>k13 p13 hu p4)
   let p15:=fun hu=>k146 p14 hu
   let p16:=fun hu=>k156 hu p12
   let p17:=fun hu=>k258 a0 hu
   let p18:=fun hu=>k545 hu
   let p19:=nn (fun hu=>k69 hu p17 p18)
   let p20:=fun hu=>k78 hu p19
   let p21:=nn (fun hu=>k32 p20 hu a4)
   let p22:=fun hu=>k285 p21 hu
   let p23:=nn (fun hu=>k42 p16 p22 hu)
   let p24:=fun hu=>k321 hu p23
   k20 p0 p15 p24
  have k557:c 13 = 0 → c 46 ≠ 0 → c 47 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k316 a0 hu
   let p1:=nn (fun hu=>k62 p0 hu a2)
   let p2:=fun hu=>k334 hu p1
   let p3:=fun hu=>k159 hu a0
   let p4:=nn (fun hu=>k15 p3 a3 hu)
   let p5:=fun hu=>k94 p4 hu
   k60 a1 p2 p5
  have k558:c 48 = 1 → c 8 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k331 hu a0
   let p1:=nn (fun hu=>k55 hu p0 a2)
   let p2:=fun hu=>k95 hu p1
   let p3:=nn (fun hu=>k553 a0 hu a2)
   let p4:=fun hu=>k150 hu p3
   k12 p2 a1 p4
  have k559:c 34 = 0 → c 56 = 1 → c 50 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k556 hu a0 a1 a2 a3
   let p1:=fun hu=>k453 hu a3 p0
   let p2:=fun hu=>k545 hu
   let p3:=nn (fun hu=>k69 p1 hu p2)
   let p4:=fun hu=>k79 hu p3
   let p5:=nn (fun hu=>k32 hu p4 a3)
   let p6:=fun hu=>k284 p5 hu
   let p7:=fun hu=>k207 hu a0
   let p8:=fun hu=>k99 hu p3
   let p9:=nn (fun hu=>k20 p7 p8 hu)
   let p10:=fun hu=>k321 p9 hu
   let p11:=nn (fun hu=>k42 p6 hu p10)
   let p12:=fun hu=>k157 p11 hu
   let p13:=nn (fun hu=>k67 hu p12 a2)
   let p14:=fun hu=>k153 hu p13
   let p15:=fun hu=>k307 hu a0
   let p16:=fun hu=>k271 hu a1
   let p17:=nn (fun hu=>k25 p15 p16 hu)
   let p18:=fun hu=>k86 hu p17
   let p19:=fun hu=>k358 hu
   let p20:=fun hu=>k263 hu a0
   let p21:=fun hu=>k163 hu a1
   let p22:=nn (fun hu=>k2 p20 p21 hu)
   let p23:=fun hu=>k152 p22 hu
   let p24:=nn (fun hu=>k50 hu p19 p23)
   let p25:=fun hu=>k322 p24 hu
   let p26:=fun hu=>k143 hu a1
   let p27:=nn (fun hu=>k76 p25 p26 hu)
   let p28:=fun hu=>k182 hu p27
   let p29:=fun hu=>k554 hu p18 p7 p28 a2 a3
   let p30:=fun hu=>k172 hu a1
   let p31:=fun hu=>k557 hu p14 p29 p30
   let p32:=fun hu=>k111 hu p27
   let p33:=nn (fun hu=>k17 p31 hu p32)
   let p34:=fun hu=>k140 hu p33
   let p35:=fun hu=>k558 hu p34 p28
   let p36:=fun hu=>k547 hu
   let p37:=nn (fun hu=>k65 hu p35 p36)
   let p38:=fun hu=>k188 hu p37
   let p39:=fun hu=>k526 hu p28 p35
   k52 p38 p0 p39
  have k560:c 41 = 1 → c 56 = 1 → c 50 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k258 a0 hu
   let p1:=fun hu=>k545 hu
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=fun hu=>k78 hu p2
   let p4:=nn (fun hu=>k32 p3 hu a3)
   let p5:=fun hu=>k285 p4 hu
   let p6:=fun hu=>k98 hu p2
   let p7:=fun hu=>k559 hu a1 a2 a3
   let p8:=fun hu=>k546 hu
   let p9:=nn (fun hu=>k44 p7 hu p8)
   let p10:=fun hu=>k208 hu p9
   let p11:=nn (fun hu=>k20 p6 p10 hu)
   let p12:=fun hu=>k321 p11 hu
   let p13:=nn (fun hu=>k42 hu p5 p12)
   let p14:=fun hu=>k156 p13 hu
   let p15:=nn (fun hu=>k67 p14 hu a2)
   let p16:=fun hu=>k248 hu p15
   let p17:=fun hu=>k147 hu p11
   let p18:=nn (fun hu=>k13 hu p16 p17)
   let p19:=fun hu=>k84 p18 hu
   let p20:=fun hu=>k271 hu a1
   let p21:=fun hu=>k552 p0 p12 hu p6 a2 a3
   let p22:=nn (fun hu=>k555 p15 a0 p21 hu a1)
   let p23:=fun hu=>k108 hu p22
   k25 p19 p20 p23
  have k561:c 48 ≠ 1 → c 41 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k526 hu a2 a0
   let p1:=nn (fun hu=>k52 hu a1 p0)
   let p2:=fun hu=>k547 hu
   let p3:=nn (fun hu=>k65 hu a0 p2)
   k188 p1 p3
  have k562:c 50 = 1 → c 38 ≠ 2 → c 32 ≠ 0 → c 15 ≠ 1 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k157 hu a0
   let p1:=nn (fun hu=>k42 a2 p0 hu)
   let p2:=fun hu=>k321 hu p1
   let p3:=nn (fun hu=>k20 hu a3 p2)
   let p4:=fun hu=>k145 hu p3
   let p5:=fun hu=>k248 hu a0
   let p6:=fun hu=>k288 hu a0
   let p7:=nn (fun hu=>k48 hu p6 a1)
   let p8:=fun hu=>k106 hu p7
   let p9:=nn (fun hu=>k25 p8 a4 hu)
   let p10:=fun hu=>k86 hu p9
   k13 p4 p5 p10
  have k563:c 56 = 1 → c 50 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k560 hu a0 a1 a2
   let p1:=fun hu=>k358 hu
   let p2:=fun hu=>k549 hu
   let p3:=fun hu=>k163 hu a0
   let p4:=nn (fun hu=>k2 p2 p3 hu)
   let p5:=fun hu=>k152 p4 hu
   let p6:=nn (fun hu=>k50 hu p1 p5)
   let p7:=fun hu=>k322 p6 hu
   let p8:=fun hu=>k143 hu a0
   let p9:=nn (fun hu=>k76 p7 p8 hu)
   let p10:=fun hu=>k182 hu p9
   let p11:=nn (fun hu=>k561 hu p0 p10)
   let p12:=nn (fun hu=>k558 p11 hu p10)
   let p13:=fun hu=>k140 p12 hu
   let p14:=fun hu=>k111 hu p9
   let p15:=nn (fun hu=>k17 hu p13 p14)
   let p16:=nn (fun hu=>k553 p11 hu p10)
   let p17:=fun hu=>k241 hu p16
   let p18:=fun hu=>k172 hu a0
   let p19:=nn (fun hu=>k557 p15 hu p17 p18)
   let p20:=fun hu=>k153 p19 hu
   let p21:=fun hu=>k159 hu p15
   let p22:=nn (fun hu=>k15 p21 p18 hu)
   let p23:=fun hu=>k255 p22 hu
   let p24:=fun hu=>k453 hu a2 p0
   let p25:=fun hu=>k545 hu
   let p26:=nn (fun hu=>k69 p24 hu p25)
   let p27:=fun hu=>k79 hu p26
   let p28:=nn (fun hu=>k32 hu p27 a2)
   let p29:=fun hu=>k284 p28 hu
   let p30:=fun hu=>k559 hu a0 a1 a2
   let p31:=fun hu=>k546 hu
   let p32:=nn (fun hu=>k44 p30 hu p31)
   let p33:=fun hu=>k208 hu p32
   let p34:=fun hu=>k271 hu a0
   let p35:=fun hu=>k562 hu p23 p29 p33 p34
   k67 p20 p35 a1
  have k564:c 43 ≠ 2 → c 13 ≠ 2 → c 12 ≠ 1 → c 41 ≠ 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k561 hu a3 a0)
   let p1:=nn (fun hu=>k553 p0 hu a0)
   let p2:=fun hu=>k241 hu p1
   let p3:=fun hu=>k557 hu a4 p2 a2
   let p4:=nn (fun hu=>k558 p0 hu a0)
   let p5:=fun hu=>k140 p4 hu
   k17 p3 p5 a1
  have k565:c 12 ≠ 1 → c 41 ≠ 1 → c 46 ≠ 0 → c 56 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k142 hu a3
   let p1:=fun hu=>k171 hu a3
   let p2:=nn (fun hu=>k15 p1 a0 hu)
   let p3:=fun hu=>k161 p2 hu
   let p4:=nn (fun hu=>k564 hu p3 a0 a1 a2)
   let p5:=fun hu=>k182 p4 hu
   let p6:=nn (fun hu=>k76 p0 hu p5)
   let p7:=fun hu=>k110 hu p6
   let p8:=nn (fun hu=>k17 hu p7 p3)
   let p9:=fun hu=>k139 hu p8
   let p10:=fun hu=>k97 hu p4
   let p11:=nn (fun hu=>k12 p9 hu p10)
   let p12:=fun hu=>k149 p11 hu
   let p13:=nn (fun hu=>k557 p8 a2 hu a0)
   let p14:=fun hu=>k241 p13 hu
   let p15:=nn (fun hu=>k71 hu p12 p14)
   let p16:=fun hu=>k87 hu p15
   let p17:=fun hu=>k356 hu
   let p18:=fun hu=>k550 hu
   let p19:=fun hu=>k314 p11 hu
   let p20:=nn (fun hu=>k23 p18 p19 hu)
   let p21:=fun hu=>k204 hu p20
   k14 p16 p17 p21
  have k566:c 20 ≠ 2 → c 15 ≠ 1 → c 10 ≠ 0 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k457 hu a1 a2 a0
   let p1:=nn (fun hu=>k25 a3 hu a0)
   let p2:=fun hu=>k308 p1 hu
   let p3:=fun hu=>k546 hu
   k44 p0 p2 p3
  have k567:c 15 ≠ 1 → c 50 = 0 → c 56 = 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k156 hu a1
   let p1:=fun hu=>k287 hu a1
   let p2:=fun hu=>k247 hu a1
   let p3:=fun hu=>k270 hu a2
   let p4:=nn (fun hu=>k566 hu a0 p2 p3)
   let p5:=fun hu=>k108 p4 hu
   let p6:=nn (fun hu=>k48 p1 hu p5)
   let p7:=fun hu=>k254 hu p6
   let p8:=fun hu=>k153 hu a1
   let p9:=nn (fun hu=>k565 p7 hu p8 a2)
   let p10:=fun hu=>k258 p9 hu
   let p11:=fun hu=>k545 hu
   let p12:=nn (fun hu=>k69 hu p10 p11)
   let p13:=fun hu=>k78 hu p12
   let p14:=nn (fun hu=>k32 p13 hu a3)
   let p15:=fun hu=>k285 p14 hu
   let p16:=fun hu=>k98 hu p12
   let p17:=nn (fun hu=>k20 p16 a0 hu)
   let p18:=fun hu=>k321 p17 hu
   k42 p0 p15 p18
  have k568:c 50 = 0 → c 50 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k563 hu a1 a2
   let p1:=fun hu=>k473 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=nn (fun hu=>k567 hu a0 p2 a2)
   let p5:=fun hu=>k99 p4 hu
   let p6:=fun hu=>k545 hu
   let p7:=nn (fun hu=>k69 hu p5 p6)
   let p8:=nn (fun hu=>k453 p7 a2 hu)
   let p9:=fun hu=>k547 hu
   let p10:=nn (fun hu=>k445 p8 p9 hu)
   let p11:=fun hu=>k153 hu a0
   let p12:=fun hu=>k21 p4 hu
   let p13:=fun hu=>k270 hu p2
   let p14:=fun hu=>k208 p4 hu
   let p15:=fun hu=>k517 hu p12 a1 p13 p3 p14
   let p16:=nn (fun hu=>k60 p11 p15 hu)
   let p17:=fun hu=>k94 hu p16
   let p18:=nn (fun hu=>k15 p3 hu p17)
   let p19:=fun hu=>k160 p18 hu
   let p20:=fun hu=>k142 hu p2
   let p21:=nn (fun hu=>k505 p10 hu p19 p20)
   let p22:=fun hu=>k141 p21 hu
   let p23:=fun hu=>k483 hu p3 p22 p15
   let p24:=fun hu=>k335 p16 hu
   let p25:=nn (fun hu=>k62 p23 hu p24)
   let p26:=nn (fun hu=>k518 p25 p10 p20 hu)
   let p27:=nn (fun hu=>k401 a0 p23 hu p19 p17)
   let p28:=fun hu=>k224 p27 hu
   k449 p26 p28
  have k569:c 54 = 2 → c 37 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k355 hu a0
   let p1:=nn (fun hu=>k19 hu a2 p0)
   let p2:=fun hu=>k75 hu a0
   let p3:=fun hu=>k508 hu p2 p0
   let p4:=nn (fun hu=>k47 hu p3 a1)
   k277 p1 p4
  have k570:c 15 = 1 → c 50 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k563 hu a1 a2
   let p1:=fun hu=>k473 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k359 hu
   let p5:=fun hu=>k99 a0 hu
   let p6:=fun hu=>k545 hu
   let p7:=nn (fun hu=>k69 hu p5 p6)
   let p8:=fun hu=>k78 hu p7
   let p9:=nn (fun hu=>k32 p8 hu a2)
   let p10:=fun hu=>k90 p9 hu
   let p11:=nn (fun hu=>k45 p4 p10 hu)
   let p12:=fun hu=>k342 p11 hu
   let p13:=fun hu=>k320 a0 hu
   let p14:=nn (fun hu=>k453 p7 a2 hu)
   let p15:=fun hu=>k547 hu
   let p16:=nn (fun hu=>k445 p14 p15 hu)
   let p17:=fun hu=>k142 hu p2
   let p18:=fun hu=>k568 hu a1 a2
   let p19:=nn (fun hu=>k67 p18 hu a1)
   let p20:=fun hu=>k280 hu p19
   let p21:=fun hu=>k569 hu p12 p20
   let p22:=fun hu=>k449 hu p21
   let p23:=fun hu=>k518 hu p16 p17 p22
   let p24:=fun hu=>k181 p16 hu
   let p25:=nn (fun hu=>k76 p17 p24 hu)
   let p26:=fun hu=>k111 hu p25
   let p27:=fun hu=>k270 hu p2
   let p28:=fun hu=>k208 a0 hu
   k528 p3 p12 p13 p23 a1 p26 p27 p22 p28
  have k571:c 41 = 1 → c 47 ≠ 2 → c 52 ≠ 0 → c 46 ≠ 1 → c 12 ≠ 0 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k547 hu
   let p1:=nn (fun hu=>k445 a0 p0 hu)
   let p2:=fun hu=>k522 hu a0 a5 a2
   let p3:=nn (fun hu=>k62 hu p2 a1)
   let p4:=nn (fun hu=>k483 p3 a4 hu a3)
   let p5:=fun hu=>k141 hu p4
   let p6:=fun hu=>k18 hu p4
   k505 p1 p5 p6 a5
  have k572:c 10 ≠ 0 → c 15 ≠ 1 → c 10 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k13 a0 a2 hu)
   let p1:=fun hu=>k86 p0 hu
   k566 p1 a1 a0 a3
  have k573:c 50 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k568 hu a0 a1
   let p1:=nn (fun hu=>k67 p0 hu a0)
   let p2:=fun hu=>k157 hu p1
   let p3:=fun hu=>k570 hu a0 a1
   let p4:=fun hu=>k248 hu p1
   let p5:=fun hu=>k563 hu a0 a1
   let p6:=fun hu=>k473 hu
   let p7:=nn (fun hu=>k77 hu p5 p6)
   let p8:=fun hu=>k270 hu p7
   let p9:=nn (fun hu=>k572 hu p3 p4 p8)
   let p10:=fun hu=>k145 p9 hu
   let p11:=nn (fun hu=>k20 p10 p3 hu)
   let p12:=fun hu=>k321 p11 hu
   let p13:=nn (fun hu=>k42 hu p2 p12)
   let p14:=fun hu=>k284 hu p13
   let p15:=nn (fun hu=>k32 p14 hu a1)
   let p16:=fun hu=>k79 p15 hu
   let p17:=fun hu=>k545 hu
   let p18:=nn (fun hu=>k69 hu p16 p17)
   let p19:=nn (fun hu=>k453 p18 a1 hu)
   let p20:=fun hu=>k552 p16 p12 hu p10 a0 a1
   let p21:=fun hu=>k154 hu p1
   let p22:=fun hu=>k171 hu p7
   let p23:=fun hu=>k142 hu p7
   let p24:=nn (fun hu=>k571 p19 p20 hu p21 p22 p23)
   let p25:=fun hu=>k359 hu
   let p26:=fun hu=>k90 p15 hu
   let p27:=nn (fun hu=>k45 p25 p26 hu)
   let p28:=fun hu=>k342 p27 hu
   let p29:=fun hu=>k280 hu p1
   let p30:=fun hu=>k569 hu p28 p29
   k449 p24 p30
  have k574:c 52 = 0 → c 15 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k550 hu
   let p1:=fun hu=>k87 hu a0
   let p2:=fun hu=>k356 hu
   let p3:=nn (fun hu=>k14 p1 p2 hu)
   let p4:=fun hu=>k204 p3 hu
   let p5:=nn (fun hu=>k23 p0 hu p4)
   let p6:=fun hu=>k216 p5 hu
   let p7:=fun hu=>k148 hu a0
   let p8:=fun hu=>k314 hu p5
   let p9:=nn (fun hu=>k12 p7 p8 hu)
   let p10:=fun hu=>k97 p9 hu
   let p11:=nn (fun hu=>k561 p6 hu p10)
   let p12:=nn (fun hu=>k573 hu a2)
   let p13:=fun hu=>k117 hu p12
   let p14:=nn (fun hu=>k449 a0 hu)
   let p15:=fun hu=>k75 hu p14
   let p16:=fun hu=>k281 hu p12
   let p17:=fun hu=>k508 hu p15 p16
   let p18:=fun hu=>k364 hu p13 p17
   let p19:=nn (fun hu=>k32 hu p18 a2)
   let p20:=fun hu=>k158 hu p12
   let p21:=nn (fun hu=>k509 p19 a1 p20 hu)
   k258 p11 p21
  have k575:c 43 ≠ 2 → c 41 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k553 hu a2 a0
   k561 p0 a1 a0
  have k576:c 54 = 2 → c 15 ≠ 0 → c 56 = 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k574 hu a1 a3
   let p1:=fun hu=>k276 hu a0
   let p2:=nn (fun hu=>k71 p0 hu p1)
   let p3:=fun hu=>k240 hu p2
   let p4:=fun hu=>k149 hu p2
   let p5:=nn (fun hu=>k573 hu a3)
   let p6:=fun hu=>k117 hu p5
   let p7:=fun hu=>k75 hu a0
   let p8:=fun hu=>k355 hu a0
   let p9:=fun hu=>k508 hu p7 p8
   let p10:=fun hu=>k364 hu p6 p9
   let p11:=nn (fun hu=>k32 hu p10 a3)
   let p12:=fun hu=>k158 hu p5
   let p13:=nn (fun hu=>k509 p11 a1 p12 hu)
   let p14:=fun hu=>k258 hu p13
   let p15:=nn (fun hu=>k575 hu p14 p1)
   let p16:=fun hu=>k97 hu p15
   let p17:=nn (fun hu=>k12 hu p4 p16)
   let p18:=fun hu=>k139 p17 hu
   let p19:=fun hu=>k142 hu a2
   let p20:=fun hu=>k182 p15 hu
   let p21:=nn (fun hu=>k76 p19 hu p20)
   let p22:=fun hu=>k110 hu p21
   let p23:=nn (fun hu=>k17 p18 p22 hu)
   let p24:=fun hu=>k318 p23 hu
   let p25:=nn (fun hu=>k62 hu p3 p24)
   let p26:=fun hu=>k333 hu p25
   let p27:=fun hu=>k171 hu a2
   let p28:=fun hu=>k161 hu p23
   let p29:=nn (fun hu=>k15 p27 hu p28)
   let p30:=fun hu=>k93 p29 hu
   let p31:=fun hu=>k155 hu p5
   k60 p26 p30 p31
  have k577:c 13 = 2 → c 47 ≠ 1 → c 12 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k318 a0 hu
   let p1:=nn (fun hu=>k62 hu a1 p0)
   let p2:=fun hu=>k333 hu p1
   let p3:=fun hu=>k161 hu a0
   let p4:=nn (fun hu=>k15 a2 hu p3)
   let p5:=fun hu=>k93 p4 hu
   k60 p2 p5 a3
  have k578:c 43 = 2 → c 13 ≠ 2 → c 47 ≠ 1 → c 52 ≠ 0 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=nn (fun hu=>k76 a4 hu p0)
   let p2:=fun hu=>k110 hu p1
   let p3:=nn (fun hu=>k17 hu p2 a1)
   let p4:=fun hu=>k139 hu p3
   let p5:=fun hu=>k97 hu a0
   let p6:=nn (fun hu=>k12 p4 hu p5)
   let p7:=fun hu=>k149 p6 hu
   let p8:=fun hu=>k316 p3 hu
   let p9:=nn (fun hu=>k62 p8 a2 hu)
   let p10:=fun hu=>k241 p9 hu
   k71 a3 p7 p10
  have k579:c 41 ≠ 1 → c 15 ≠ 0 → c 56 = 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k573 hu a3)
   let p1:=fun hu=>k453 hu a3 a0
   let p2:=fun hu=>k545 hu
   let p3:=nn (fun hu=>k69 p1 hu p2)
   let p4:=fun hu=>k79 hu p3
   let p5:=nn (fun hu=>k32 hu p4 a3)
   let p6:=fun hu=>k302 hu p5
   let p7:=fun hu=>k117 hu p0
   let p8:=nn (fun hu=>k6 p6 hu p7)
   let p9:=fun hu=>k201 p8 hu
   let p10:=fun hu=>k576 hu a1 a2 a3
   let p11:=nn (fun hu=>k499 p0 hu p9 p10)
   let p12:=fun hu=>k178 p11 hu
   let p13:=fun hu=>k171 hu a2
   let p14:=fun hu=>k155 hu p0
   let p15:=fun hu=>k577 hu p12 p13 p14
   let p16:=fun hu=>k574 hu a1 a3
   let p17:=fun hu=>k142 hu a2
   let p18:=fun hu=>k578 hu p15 p12 p16 p17
   let p19:=nn (fun hu=>k575 p18 a0 hu)
   let p20:=fun hu=>k241 hu p19
   let p21:=nn (fun hu=>k62 hu p12 p20)
   let p22:=fun hu=>k316 hu p21
   let p23:=nn (fun hu=>k561 hu a0 p18)
   let p24:=nn (fun hu=>k558 p23 hu p18)
   let p25:=fun hu=>k140 p24 hu
   k17 p22 p25 p15
  have k580:c 15 ≠ 0 → c 56 = 0 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k573 hu a2)
   let p1:=fun hu=>k158 hu p0
   let p2:=nn (fun hu=>k579 hu a0 a1 a2)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k509 hu a0 p1 p3
   let p5:=nn (fun hu=>k32 p4 hu a2)
   let p6:=fun hu=>k117 hu p0
   let p7:=fun hu=>k142 hu a1
   let p8:=fun hu=>k574 hu a0 a2
   let p9:=fun hu=>k189 p2 hu
   let p10:=fun hu=>k506 hu p0 p7 p8 p9
   let p11:=fun hu=>k329 hu p0
   let p12:=fun hu=>k281 hu p0
   let p13:=fun hu=>k531 hu p10 p11 p12
   k364 p5 p6 p13
  have k581:c 43 ≠ 2 → c 13 ≠ 2 → c 47 ≠ 1 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k575 a0 a3 hu)
   let p1:=fun hu=>k241 hu p0
   let p2:=nn (fun hu=>k62 hu a2 p1)
   let p3:=fun hu=>k316 hu p2
   let p4:=nn (fun hu=>k561 hu a3 a0)
   let p5:=nn (fun hu=>k558 p4 hu a0)
   let p6:=fun hu=>k140 p5 hu
   k17 p3 p6 a1
  have k582:c 43 ≠ 1 → c 52 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k550 hu
   let p1:=fun hu=>k407 hu a1 a0
   let p2:=fun hu=>k547 hu
   let p3:=nn (fun hu=>k65 p1 hu p2)
   let p4:=fun hu=>k216 hu p3
   let p5:=fun hu=>k87 hu a1
   let p6:=fun hu=>k356 hu
   let p7:=nn (fun hu=>k14 p5 p6 hu)
   let p8:=fun hu=>k204 p7 hu
   k23 p0 p4 p8
  have k583:c 47 ≠ 1 → c 41 ≠ 1 → c 12 ≠ 0 → c 55 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k577 hu a0 a2 a4
   let p1:=nn (fun hu=>k581 hu p0 a0 a1)
   let p2:=fun hu=>k56 hu p1
   let p3:=nn (fun hu=>k578 p1 p0 a0 hu a3)
   k582 p2 p3
  have k584:c 56 = 0 → c 24 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k580 hu a0 a1)
   let p1:=fun hu=>k98 p0 hu
   let p2:=fun hu=>k545 hu
   let p3:=nn (fun hu=>k69 p1 hu p2)
   let p4:=fun hu=>k258 hu p3
   let p5:=nn (fun hu=>k573 hu a1)
   let p6:=fun hu=>k171 hu a0
   let p7:=fun hu=>k142 hu a0
   let p8:=fun hu=>k155 hu p5
   let p9:=nn (fun hu=>k583 hu p4 p6 p7 p8)
   let p10:=fun hu=>k178 hu p9
   let p11:=fun hu=>k79 hu p3
   let p12:=nn (fun hu=>k32 hu p11 a1)
   let p13:=fun hu=>k302 hu p12
   let p14:=fun hu=>k117 hu p5
   let p15:=nn (fun hu=>k6 p13 hu p14)
   let p16:=fun hu=>k201 p15 hu
   let p17:=nn (fun hu=>k499 p5 p10 p16 hu)
   let p18:=fun hu=>k276 hu p17
   let p19:=nn (fun hu=>k575 hu p4 p18)
   let p20:=fun hu=>k56 hu p19
   let p21:=fun hu=>k240 p9 hu
   let p22:=nn (fun hu=>k71 hu p21 p18)
   k582 p20 p22
  have k585:c 52 = 0 → c 24 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k582 hu a0)
   let p1:=fun hu=>k331 p0 hu
   let p2:=fun hu=>k56 p0 hu
   let p3:=nn (fun hu=>k561 p1 hu p2)
   let p4:=nn (fun hu=>k574 a0 hu a1)
   let p5:=fun hu=>k98 p4 hu
   let p6:=fun hu=>k545 hu
   let p7:=nn (fun hu=>k69 p5 hu p6)
   k258 p3 p7
  have k586:c 41 = 1 → c 24 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k258 a0 hu
   let p1:=fun hu=>k545 hu
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=fun hu=>k78 hu p2
   let p4:=nn (fun hu=>k32 p3 hu a1)
   let p5:=nn (fun hu=>k573 hu a1)
   let p6:=fun hu=>k117 hu p5
   let p7:=nn (fun hu=>k364 p4 p6 hu)
   let p8:=fun hu=>k358 hu
   let p9:=fun hu=>k362 hu
   let p10:=fun hu=>k293 hu a0
   let p11:=nn (fun hu=>k34 p9 p10 hu)
   let p12:=fun hu=>k221 p11 hu
   let p13:=nn (fun hu=>k50 hu p8 p12)
   let p14:=fun hu=>k322 p13 hu
   let p15:=fun hu=>k585 hu a1
   let p16:=fun hu=>k189 a0 hu
   let p17:=fun hu=>k506 hu p5 p14 p15 p16
   let p18:=fun hu=>k329 hu p5
   let p19:=fun hu=>k281 hu p5
   k531 p7 p17 p18 p19
  have k587:c 24 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k573 hu a0)
   let p1:=fun hu=>k358 hu
   let p2:=fun hu=>k549 hu
   let p3:=fun hu=>k584 hu a0
   let p4:=fun hu=>k473 hu
   let p5:=nn (fun hu=>k77 p3 hu p4)
   let p6:=fun hu=>k163 hu p5
   let p7:=nn (fun hu=>k2 p2 p6 hu)
   let p8:=fun hu=>k152 p7 hu
   let p9:=nn (fun hu=>k50 hu p1 p8)
   let p10:=fun hu=>k322 p9 hu
   let p11:=fun hu=>k143 hu p5
   let p12:=nn (fun hu=>k76 p10 p11 hu)
   let p13:=fun hu=>k182 hu p12
   let p14:=fun hu=>k111 hu p12
   let p15:=fun hu=>k586 hu a0
   let p16:=nn (fun hu=>k581 p13 p14 hu p15)
   let p17:=fun hu=>k178 hu p16
   let p18:=fun hu=>k453 hu a0 p15
   let p19:=fun hu=>k545 hu
   let p20:=nn (fun hu=>k69 p18 hu p19)
   let p21:=fun hu=>k79 hu p20
   let p22:=nn (fun hu=>k32 hu p21 a0)
   let p23:=fun hu=>k302 hu p22
   let p24:=fun hu=>k117 hu p0
   let p25:=nn (fun hu=>k6 p23 hu p24)
   let p26:=fun hu=>k201 p25 hu
   let p27:=nn (fun hu=>k575 p13 p15 hu)
   let p28:=fun hu=>k276 p27 hu
   k499 p0 p17 p26 p28
  have k588:c 35 = 2 → False :=fun a0=>
   let p0:=fun hu=>k91 hu a0
   k587 p0
  have k589:c 32 = 2 → False :=fun a0=>
   let p0:=fun hu=>k158 a0 hu
   let p1:=fun hu=>k286 hu a0
   k573 p0 p1
  have k590:c 35 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k588 hu
   k45 p0 a0 p1
  have k591:c 41 = 1 → False :=fun a0=>
   let p0:=fun hu=>k191 hu a0
   k590 p0
  have k592:c 37 = 1 → False :=fun a0=>
   let p0:=fun hu=>k341 hu a0
   k590 p0
  have k593:c 12 = 1 → c 20 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k172 a0 hu
   let p1:=fun hu=>k473 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k270 hu p2
   let p4:=fun hu=>k254 a0 hu
   let p5:=nn (fun hu=>k48 a2 p4 hu)
   let p6:=fun hu=>k108 hu p5
   k25 p3 a1 p6
  have k594:c 12 ≠ 1 → c 43 ≠ 2 → c 55 ≠ 0 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k591 hu
   let p1:=fun hu=>k565 a0 p0 a3 hu
   let p2:=fun hu=>k473 hu
   let p3:=nn (fun hu=>k77 p1 hu p2)
   let p4:=fun hu=>k143 hu p3
   let p5:=nn (fun hu=>k564 a1 hu a0 p0 a3)
   let p6:=fun hu=>k111 p5 hu
   k76 a2 p4 p6
  have k595:c 20 = 1 → c 10 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k27 a0 hu
   let p1:=fun hu=>k26 hu a0
   k566 p0 a2 a1 p1
  have k596:c 55 ≠ 0 → c 12 ≠ 1 → c 46 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k594 a1 hu a0 a2)
   let p1:=fun hu=>k182 p0 hu
   let p2:=nn (fun hu=>k76 a0 hu p1)
   let p3:=fun hu=>k591 hu
   let p4:=fun hu=>k565 a1 p3 a2 hu
   let p5:=fun hu=>k473 hu
   let p6:=nn (fun hu=>k77 p4 hu p5)
   k143 p2 p6
  have k597:c 12 ≠ 1 → c 46 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k549 hu
   let p1:=nn (fun hu=>k596 hu a0 a1)
   let p2:=fun hu=>k142 p1 hu
   let p3:=fun hu=>k473 hu
   let p4:=nn (fun hu=>k77 p2 hu p3)
   let p5:=fun hu=>k163 hu p4
   let p6:=fun hu=>k322 hu p1
   let p7:=fun hu=>k358 hu
   let p8:=nn (fun hu=>k50 p6 p7 hu)
   let p9:=fun hu=>k152 hu p8
   k2 p0 p5 p9
  have k598:c 50 = 0 → c 15 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k153 hu a0
   let p1:=nn (fun hu=>k597 hu p0)
   let p2:=fun hu=>k247 hu a0
   let p3:=fun hu=>k595 hu p2 a1
   let p4:=fun hu=>k287 hu a0
   k593 p1 p3 p4
  have k599:c 55 = 0 → False :=fun a0=>
   let p0:=fun hu=>k549 hu
   let p1:=fun hu=>k142 a0 hu
   let p2:=fun hu=>k473 hu
   let p3:=nn (fun hu=>k77 p1 hu p2)
   let p4:=fun hu=>k163 hu p3
   let p5:=fun hu=>k322 hu a0
   let p6:=fun hu=>k358 hu
   let p7:=nn (fun hu=>k50 p5 p6 hu)
   let p8:=fun hu=>k152 hu p7
   k2 p0 p4 p8
  have k600:c 47 = 1 → c 50 ≠ 0 → c 52 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k587 hu)
   let p1:=fun hu=>k240 a0 hu
   let p2:=nn (fun hu=>k71 a2 p1 hu)
   let p3:=fun hu=>k276 p2 hu
   let p4:=fun hu=>k456 hu p0 p3
   let p5:=fun hu=>k178 hu a0
   let p6:=fun hu=>k592 hu
   let p7:=fun hu=>k499 hu p5 p6 p3
   k67 a1 p4 p7
  have k601:c 50 = 1 → c 47 ≠ 1 → c 52 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k328 hu a0
   let p1:=fun hu=>k68 a0 hu
   let p2:=nn (fun hu=>k573 p1 hu)
   let p3:=nn (fun hu=>k456 a0 p2 hu)
   let p4:=fun hu=>k224 hu p3
   let p5:=nn (fun hu=>k31 hu p0 p4)
   let p6:=fun hu=>k177 p5 hu
   let p7:=fun hu=>k591 hu
   let p8:=fun hu=>k276 hu p3
   let p9:=nn (fun hu=>k575 hu p7 p8)
   let p10:=fun hu=>k599 hu
   let p11:=nn (fun hu=>k578 p9 hu a1 a2 p10)
   let p12:=fun hu=>k318 p11 hu
   k62 p6 a1 p12
  have k602:c 12 = 0 → False :=fun a0=>
   let p0:=fun hu=>k16 a0 hu
   let p1:=fun hu=>k92 a0 hu
   k597 p0 p1
  have k603:c 50 ≠ 0 → c 52 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k600 hu a0 a1
   let p1:=fun hu=>k602 hu
   let p2:=fun hu=>k601 hu p0 a1
   let p3:=nn (fun hu=>k67 a0 p2 hu)
   let p4:=fun hu=>k155 hu p3
   let p5:=fun hu=>k577 hu p0 p1 p4
   let p6:=fun hu=>k599 hu
   let p7:=fun hu=>k578 hu p5 p0 a1 p6
   let p8:=fun hu=>k591 hu
   k581 p7 p5 p0 p8
  have k604:c 50 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k598 a0 hu)
   let p1:=fun hu=>k156 hu a0
   let p2:=fun hu=>k589 hu
   let p3:=nn (fun hu=>k42 p1 hu p2)
   k320 p0 p3
  have k605:c 43 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k582 a0 hu
   let p1:=nn (fun hu=>k603 hu p0)
   k604 p1
  have k606:c 43 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k605 hu)
   let p1:=fun hu=>k331 p0 hu
   let p2:=fun hu=>k591 hu
   k561 p1 p2 a0
  have k607:False :=
   let p0:=nn (fun hu=>k605 hu)
   let p1:=nn (fun hu=>k606 hu)
   k56 p0 p1
  exact k607
