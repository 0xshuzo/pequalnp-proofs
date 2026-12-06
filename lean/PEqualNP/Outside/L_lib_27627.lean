import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27627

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

end PEqualNP.Outside.L_lib_27627

open PEqualNP.Outside.L_lib_27627 in
theorem PEqualNP.Outside.L_lib_27627 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 5), (0, 11), (0, 13), (0, 16), (0, 17), (0, 19), (0, 20), (0, 45), (0, 50), (1, 15), (1, 25), (1, 28), (1, 32), (2, 4), (2, 18), (2, 37), (2, 48), (3, 15), (3, 40), (3, 43), (3, 49), (4, 10), (4, 32), (4, 39), (5, 8), (5, 52), (6, 10), (6, 22), (6, 24), (6, 46), (7, 30), (7, 36), (7, 42), (8, 13), (8, 23), (8, 44), (9, 16), (9, 20), (9, 27), (9, 38), (10, 14), (10, 18), (11, 28), (11, 51), (12, 28), (12, 32), (12, 39), (12, 51), (13, 26), (14, 21), (14, 39), (14, 46), (15, 31), (15, 37), (16, 51), (17, 26), (17, 47), (18, 24), (18, 44), (19, 25), (19, 28), (20, 52), (21, 29), (21, 33), (21, 38), (21, 43), (22, 35), (22, 47), (22, 49), (23, 41), (23, 48), (23, 52), (24, 26), (24, 47), (25, 31), (25, 45), (26, 44), (27, 34), (27, 41), (27, 52), (29, 33), (29, 36), (30, 33), (30, 42), (31, 35), (31, 49), (32, 37), (33, 34), (33, 42), (34, 42), (35, 45), (35, 50), (36, 42), (37, 40), (38, 39), (38, 51), (40, 41), (40, 48), (41, 43), (43, 46), (44, 48), (46, 49), (47, 50)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 4) (col0 10) (col0 n)
  have h : ∀ e ∈ [(0, 5), (0, 11), (0, 13), (0, 16), (0, 17), (0, 19), (0, 20), (0, 45), (0, 50), (1, 15), (1, 25), (1, 28), (1, 32), (2, 4), (2, 18), (2, 37), (2, 48), (3, 15), (3, 40), (3, 43), (3, 49), (4, 10), (4, 32), (4, 39), (5, 8), (5, 52), (6, 10), (6, 22), (6, 24), (6, 46), (7, 30), (7, 36), (7, 42), (8, 13), (8, 23), (8, 44), (9, 16), (9, 20), (9, 27), (9, 38), (10, 14), (10, 18), (11, 28), (11, 51), (12, 28), (12, 32), (12, 39), (12, 51), (13, 26), (14, 21), (14, 39), (14, 46), (15, 31), (15, 37), (16, 51), (17, 26), (17, 47), (18, 24), (18, 44), (19, 25), (19, 28), (20, 52), (21, 29), (21, 33), (21, 38), (21, 43), (22, 35), (22, 47), (22, 49), (23, 41), (23, 48), (23, 52), (24, 26), (24, 47), (25, 31), (25, 45), (26, 44), (27, 34), (27, 41), (27, 52), (29, 33), (29, 36), (30, 33), (30, 42), (31, 35), (31, 49), (32, 37), (33, 34), (33, 42), (34, 42), (35, 45), (35, 50), (36, 42), (37, 40), (38, 39), (38, 51), (40, 41), (40, 48), (41, 43), (43, 46), (44, 48), (46, 49), (47, 50)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 10) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 4 = 0 := perm_left (col0 4) (col0 10)
  have cv0 : c 10 = 1 := perm_right (col0 4) (col0 10) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e102 := (peel h).1
  have k0 : c 4 ≠ 0 → False := fun h => h cu0
  have k1 : c 10 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k6 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 3 = 0 → c 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k12 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k13 : c 8 = 0 → c 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k14 : c 8 = 0 → c 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k16 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k17 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k18 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k19 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k20 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k21 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k22 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k23 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k24 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k25 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k26 : c 16 = 1 → c 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k27 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k28 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k29 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k30 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k31 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k32 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k33 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k34 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k35 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k36 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k37 : c 23 = 0 → c 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k38 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k39 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k40 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k41 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k42 : c 25 = 0 → c 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k43 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k45 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k46 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k48 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k49 : c 27 = 1 → c 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k51 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k52 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k53 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k54 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k55 : c 31 = 0 → c 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k56 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k58 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k59 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k60 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k61 : c 35 = 0 → c 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k62 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k63 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k64 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k65 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k66 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k67 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k68 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k69 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k70 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k71 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k73 : c 41 = 0 → c 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k74 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k75 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k76 : c 43 = 0 → c 43 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k77 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k78 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k79 : c 44 = 1 → c 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k80 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k81 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k82 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k83 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k84 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k85 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k86 : c 47 = 1 → c 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k87 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k88 : c 48 = 0 → c 48 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k89 : c 48 = 0 → c 48 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k90 : c 48 = 1 → c 48 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k91 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k92 : c 49 = 0 → c 49 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k93 : c 49 = 0 → c 49 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k94 : c 49 = 1 → c 49 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k95 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k96 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k97 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k98 : c 52 = 1 → c 52 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k99 : c 40 = 0 → c 48 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k100 : c 40 = 1 → c 48 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k101 : c 40 = 2 → c 48 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k102 : c 19 = 0 → c 28 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k103 : c 19 = 1 → c 28 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k104 : c 19 = 2 → c 28 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k105 : c 4 = 0 → c 39 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k106 : c 41 = 0 → c 43 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k107 : c 41 = 1 → c 43 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k108 : c 41 = 2 → c 43 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k109 : c 15 = 0 → c 31 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k110 : c 15 = 1 → c 31 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k111 : c 15 = 2 → c 31 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k112 : c 6 = 0 → c 46 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k113 : c 6 = 2 → c 46 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k114 : c 35 = 0 → c 45 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k115 : c 35 = 1 → c 45 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k116 : c 35 = 2 → c 45 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k117 : c 23 = 0 → c 41 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k118 : c 23 = 1 → c 41 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k119 : c 23 = 2 → c 41 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k120 : c 33 = 0 → c 34 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k121 : c 33 = 1 → c 34 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k122 : c 33 = 2 → c 34 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k123 : c 0 = 0 → c 17 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k124 : c 0 = 1 → c 17 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k125 : c 0 = 2 → c 17 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k126 : c 3 = 0 → c 15 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k127 : c 3 = 1 → c 15 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k128 : c 3 = 2 → c 15 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k129 : c 46 = 0 → c 49 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k130 : c 46 = 1 → c 49 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k131 : c 46 = 2 → c 49 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k132 : c 27 = 0 → c 34 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k133 : c 27 = 1 → c 34 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k134 : c 27 = 2 → c 34 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k135 : c 0 = 0 → c 20 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k136 : c 0 = 1 → c 20 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k137 : c 0 = 2 → c 20 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k138 : c 38 = 1 → c 39 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k139 : c 38 = 2 → c 39 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k140 : c 2 = 1 → c 37 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k141 : c 2 = 2 → c 37 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k142 : c 15 = 0 → c 37 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k143 : c 15 = 1 → c 37 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k144 : c 15 = 2 → c 37 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k145 : c 6 = 1 → c 10 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k146 : c 4 = 0 → c 32 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k147 : c 27 = 0 → c 52 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k148 : c 27 = 1 → c 52 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k149 : c 27 = 2 → c 52 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k150 : c 9 = 0 → c 20 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k151 : c 9 = 1 → c 20 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k152 : c 9 = 2 → c 20 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k153 : c 17 = 0 → c 26 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k154 : c 17 = 1 → c 26 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k155 : c 17 = 2 → c 26 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k156 : c 1 = 0 → c 15 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k157 : c 1 = 1 → c 15 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k158 : c 1 = 2 → c 15 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k159 : c 17 = 0 → c 47 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k160 : c 17 = 1 → c 47 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k161 : c 17 = 2 → c 47 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k162 : c 18 = 0 → c 44 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k163 : c 18 = 2 → c 44 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k164 : c 0 = 0 → c 5 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k165 : c 0 = 1 → c 5 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k166 : c 0 = 2 → c 5 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k167 : c 12 = 0 → c 28 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k168 : c 12 = 1 → c 28 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k169 : c 12 = 2 → c 28 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k170 : c 9 = 0 → c 27 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k171 : c 9 = 1 → c 27 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k172 : c 9 = 2 → c 27 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k173 : c 22 = 0 → c 49 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k174 : c 22 = 1 → c 49 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k175 : c 22 = 2 → c 49 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k176 : c 25 = 0 → c 31 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k177 : c 25 = 1 → c 31 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k178 : c 25 = 2 → c 31 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k179 : c 47 = 0 → c 50 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k180 : c 47 = 1 → c 50 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k181 : c 47 = 2 → c 50 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k182 : c 30 = 0 → c 42 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k183 : c 30 = 1 → c 42 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k184 : c 30 = 2 → c 42 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k185 : c 5 = 0 → c 52 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k186 : c 5 = 1 → c 52 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k187 : c 5 = 2 → c 52 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k188 : c 8 = 0 → c 44 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k189 : c 8 = 1 → c 44 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k190 : c 8 = 2 → c 44 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k191 : c 0 = 0 → c 45 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k192 : c 0 = 1 → c 45 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k193 : c 0 = 2 → c 45 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k194 : c 21 = 0 → c 43 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k195 : c 21 = 1 → c 43 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k196 : c 21 = 2 → c 43 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k197 : c 24 = 0 → c 26 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k198 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k199 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k200 : c 16 = 0 → c 51 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k201 : c 16 = 1 → c 51 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k202 : c 16 = 2 → c 51 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k203 : c 29 = 0 → c 36 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k204 : c 29 = 1 → c 36 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k205 : c 29 = 2 → c 36 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k206 : c 10 = 1 → c 18 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k207 : c 22 = 0 → c 47 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k208 : c 22 = 1 → c 47 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k209 : c 22 = 2 → c 47 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k210 : c 35 = 0 → c 50 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k211 : c 35 = 1 → c 50 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k212 : c 35 = 2 → c 50 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k213 : c 18 = 0 → c 24 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k214 : c 18 = 2 → c 24 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k215 : c 11 = 0 → c 51 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k216 : c 11 = 1 → c 51 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k217 : c 11 = 2 → c 51 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k218 : c 37 = 0 → c 40 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k219 : c 37 = 1 → c 40 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k220 : c 37 = 2 → c 40 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k221 : c 25 = 0 → c 45 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k222 : c 25 = 1 → c 45 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k223 : c 25 = 2 → c 45 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k224 : c 38 = 0 → c 51 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k225 : c 38 = 1 → c 51 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k226 : c 38 = 2 → c 51 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k227 : c 43 = 0 → c 46 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k228 : c 43 = 1 → c 46 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k229 : c 43 = 2 → c 46 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k230 : c 27 = 0 → c 41 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k231 : c 27 = 1 → c 41 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k232 : c 27 = 2 → c 41 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k233 : c 9 = 0 → c 16 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k234 : c 9 = 1 → c 16 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k235 : c 9 = 2 → c 16 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k236 : c 7 = 0 → c 36 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k237 : c 7 = 1 → c 36 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k238 : c 7 = 2 → c 36 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k239 : c 2 = 0 → c 4 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k240 : c 29 = 0 → c 33 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k241 : c 29 = 1 → c 33 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k242 : c 29 = 2 → c 33 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k243 : c 31 = 0 → c 35 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k244 : c 31 = 1 → c 35 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k245 : c 31 = 2 → c 35 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k246 : c 1 = 0 → c 28 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k247 : c 1 = 1 → c 28 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k248 : c 1 = 2 → c 28 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k249 : c 10 = 1 → c 14 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k250 : c 32 = 1 → c 37 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k251 : c 32 = 2 → c 37 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k252 : c 31 = 0 → c 49 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k253 : c 31 = 1 → c 49 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k254 : c 31 = 2 → c 49 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k255 : c 14 = 0 → c 46 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k256 : c 14 = 2 → c 46 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k257 : c 8 = 0 → c 13 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k258 : c 8 = 1 → c 13 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k259 : c 8 = 2 → c 13 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k260 : c 3 = 0 → c 40 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k261 : c 3 = 1 → c 40 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k262 : c 3 = 2 → c 40 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k263 : c 2 = 1 → c 48 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k264 : c 2 = 2 → c 48 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k265 : c 6 = 0 → c 24 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k266 : c 6 = 2 → c 24 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k267 : c 0 = 0 → c 50 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k268 : c 0 = 1 → c 50 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k269 : c 0 = 2 → c 50 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k270 : c 6 = 0 → c 22 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k271 : c 6 = 2 → c 22 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k272 : c 44 = 0 → c 48 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k273 : c 44 = 1 → c 48 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k274 : c 44 = 2 → c 48 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k275 : c 33 = 0 → c 42 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k276 : c 33 = 1 → c 42 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k277 : c 33 = 2 → c 42 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k278 : c 5 = 0 → c 8 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k279 : c 5 = 1 → c 8 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k280 : c 5 = 2 → c 8 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k281 : c 13 = 0 → c 26 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k282 : c 13 = 1 → c 26 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k283 : c 13 = 2 → c 26 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k284 : c 23 = 0 → c 48 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k285 : c 23 = 1 → c 48 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k286 : c 23 = 2 → c 48 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k287 : c 20 = 0 → c 52 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k288 : c 20 = 1 → c 52 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k289 : c 20 = 2 → c 52 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k290 : c 30 = 0 → c 33 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k291 : c 30 = 1 → c 33 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k292 : c 30 = 2 → c 33 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k293 : c 3 = 0 → c 43 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k294 : c 3 = 1 → c 43 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k295 : c 3 = 2 → c 43 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k296 : c 14 = 2 → c 39 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k297 : c 7 = 0 → c 30 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k298 : c 7 = 1 → c 30 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k299 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k300 : c 1 = 0 → c 25 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k301 : c 1 = 1 → c 25 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k302 : c 1 = 2 → c 25 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k303 : c 0 = 0 → c 11 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k304 : c 0 = 1 → c 11 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k305 : c 0 = 2 → c 11 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k306 : c 34 = 0 → c 42 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k307 : c 34 = 1 → c 42 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k308 : c 34 = 2 → c 42 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k309 : c 40 = 0 → c 41 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k310 : c 40 = 1 → c 41 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k311 : c 40 = 2 → c 41 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k312 : c 21 = 0 → c 33 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k313 : c 21 = 1 → c 33 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k314 : c 21 = 2 → c 33 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k315 : c 12 = 1 → c 39 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k316 : c 12 = 2 → c 39 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k317 : c 7 = 0 → c 42 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k318 : c 7 = 1 → c 42 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k319 : c 7 = 2 → c 42 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k320 : c 3 = 0 → c 49 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k321 : c 3 = 1 → c 49 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k322 : c 3 = 2 → c 49 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k323 : c 19 = 0 → c 25 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k324 : c 19 = 1 → c 25 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k325 : c 19 = 2 → c 25 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k326 : c 2 = 2 → c 18 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k327 : c 26 = 0 → c 44 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k328 : c 26 = 1 → c 44 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k329 : c 26 = 2 → c 44 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k330 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k331 : c 21 = 1 → c 29 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k332 : c 21 = 2 → c 29 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k333 : c 22 = 0 → c 35 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k334 : c 22 = 1 → c 35 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k335 : c 22 = 2 → c 35 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k336 : c 1 = 1 → c 32 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k337 : c 1 = 2 → c 32 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k338 : c 12 = 1 → c 32 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k339 : c 12 = 2 → c 32 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k340 : c 0 = 0 → c 19 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k341 : c 0 = 1 → c 19 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k342 : c 0 = 2 → c 19 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k343 : c 0 = 0 → c 13 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k344 : c 0 = 1 → c 13 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k345 : c 0 = 2 → c 13 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k346 : c 12 = 0 → c 51 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k347 : c 12 = 1 → c 51 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k348 : c 12 = 2 → c 51 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k349 : c 11 = 0 → c 28 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k350 : c 11 = 1 → c 28 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k351 : c 11 = 2 → c 28 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k352 : c 24 = 0 → c 47 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k353 : c 24 = 1 → c 47 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k354 : c 24 = 2 → c 47 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k355 : c 21 = 0 → c 38 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k356 : c 21 = 1 → c 38 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k357 : c 21 = 2 → c 38 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k358 : c 23 = 0 → c 52 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k359 : c 23 = 1 → c 52 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k360 : c 23 = 2 → c 52 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k361 : c 36 = 0 → c 42 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k362 : c 36 = 1 → c 42 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k363 : c 36 = 2 → c 42 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k364 : c 0 = 0 → c 16 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k365 : c 0 = 1 → c 16 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k366 : c 0 = 2 → c 16 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k367 : c 9 = 0 → c 38 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k368 : c 9 = 1 → c 38 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k369 : c 9 = 2 → c 38 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k370 : c 14 = 0 → c 21 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k371 : c 14 = 2 → c 21 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k372 : c 8 = 0 → c 23 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k373 : c 8 = 1 → c 23 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k374 : c 8 = 2 → c 23 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k375:c 39 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k105 p0 a0
  have k376:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k145 a0 p0
  have k377:c 32 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k146 p0 a0
  have k378:c 18 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k206 p0 a0
  have k379:c 2 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k239 a0 p0
  have k380:c 14 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k249 p0 a0
  have k381:c 40 = 0 → c 15 ≠ 0 → c 37 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k260 hu a0
   let p1:=nn (fun hu=>k7 p0 hu a3)
   let p2:=fun hu=>k127 p1 hu
   let p3:=fun hu=>k218 hu a0
   let p4:=nn (fun hu=>k64 p3 a2 hu)
   let p5:=fun hu=>k144 hu p4
   k22 a1 p2 p5
  have k382:c 21 = 0 → c 38 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k355 a0 hu
   let p2:=nn (fun hu=>k66 p1 hu a1)
   let p3:=fun hu=>k138 p2 hu
   let p4:=fun hu=>k370 hu a0
   let p5:=fun hu=>k380 hu
   let p6:=nn (fun hu=>k21 p4 p5 hu)
   let p7:=fun hu=>k296 p6 hu
   k68 p0 p3 p7
  have k383:c 42 = 2 → c 33 ≠ 1 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k277 hu a0
   let p1:=nn (fun hu=>k58 hu a1 p0)
   let p2:=fun hu=>k308 hu a0
   let p3:=nn (fun hu=>k59 hu a2 p2)
   k120 p1 p3
  have k384:c 34 = 0 → c 42 ≠ 2 → c 29 ≠ 1 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 a0 hu
   let p1:=nn (fun hu=>k74 p0 hu a1)
   let p2:=fun hu=>k183 hu p1
   let p3:=fun hu=>k120 hu a0
   let p4:=nn (fun hu=>k58 p3 a3 hu)
   let p5:=fun hu=>k292 hu p4
   let p6:=nn (fun hu=>k53 hu p2 p5)
   let p7:=fun hu=>k297 hu p6
   let p8:=fun hu=>k318 hu p1
   let p9:=nn (fun hu=>k11 p7 p8 hu)
   let p10:=fun hu=>k242 hu p4
   let p11:=nn (fun hu=>k52 hu a2 p10)
   let p12:=fun hu=>k203 p11 hu
   let p13:=fun hu=>k362 hu p1
   let p14:=nn (fun hu=>k63 p12 p13 hu)
   k238 p9 p14
  have k385:c 43 = 2 → c 41 ≠ 1 → c 21 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k196 hu a0
   let p1:=nn (fun hu=>k32 a2 hu p0)
   let p2:=fun hu=>k313 p1 hu
   let p3:=fun hu=>k108 hu a0
   let p4:=nn (fun hu=>k72 hu a1 p3)
   let p5:=fun hu=>k230 hu p4
   let p6:=nn (fun hu=>k47 p5 hu a3)
   let p7:=fun hu=>k133 p6 hu
   let p8:=fun hu=>k383 hu p2 p7
   let p9:=fun hu=>k331 p1 hu
   let p10:=fun hu=>k384 hu p8 p9 p2
   let p11:=nn (fun hu=>k59 p10 p7 hu)
   let p12:=fun hu=>k122 hu p11
   let p13:=nn (fun hu=>k58 hu p2 p12)
   let p14:=fun hu=>k275 p13 hu
   let p15:=nn (fun hu=>k74 p14 hu p8)
   let p16:=fun hu=>k362 hu p15
   let p17:=fun hu=>k240 hu p13
   let p18:=nn (fun hu=>k52 p17 p9 hu)
   let p19:=fun hu=>k205 p18 hu
   let p20:=nn (fun hu=>k63 hu p16 p19)
   let p21:=fun hu=>k236 hu p20
   let p22:=fun hu=>k318 hu p15
   let p23:=fun hu=>k290 hu p13
   let p24:=fun hu=>k183 hu p15
   let p25:=nn (fun hu=>k53 p23 p24 hu)
   let p26:=fun hu=>k299 hu p25
   k11 p21 p22 p26
  have k386:c 43 = 1 → c 46 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k228 a0 hu
   let p1:=nn (fun hu=>k83 hu p0 a1)
   let p2:=fun hu=>k255 hu p1
   let p3:=fun hu=>k380 hu
   let p4:=fun hu=>k195 hu a0
   let p5:=nn (fun hu=>k32 a2 p4 hu)
   let p6:=fun hu=>k371 hu p5
   k21 p2 p3 p6
  have k387:c 44 = 1 → c 8 ≠ 0 → c 26 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k328 hu a0
   let p1:=nn (fun hu=>k45 hu p0 a2)
   let p2:=fun hu=>k281 hu p1
   let p3:=fun hu=>k189 hu a0
   let p4:=nn (fun hu=>k12 a1 p3 hu)
   let p5:=fun hu=>k259 p4 hu
   k20 p2 a3 p5
  have k388:c 40 = 0 → c 48 = 2 → c 49 = 2 → c 50 = 2 → c 51 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k264 hu a1
   let p2:=nn (fun hu=>k6 p0 hu p1)
   let p3:=fun hu=>k140 p2 hu
   let p4:=fun hu=>k322 hu a2
   let p5:=nn (fun hu=>k381 a0 hu p3 p4)
   let p6:=fun hu=>k109 p5 hu
   let p7:=fun hu=>k254 hu a2
   let p8:=nn (fun hu=>k54 p6 hu p7)
   let p9:=fun hu=>k244 p8 hu
   let p10:=fun hu=>k212 hu a3
   let p11:=nn (fun hu=>k60 hu p9 p10)
   let p12:=fun hu=>k333 hu p11
   let p13:=fun hu=>k175 hu a2
   let p14:=nn (fun hu=>k34 p12 hu p13)
   let p15:=fun hu=>k208 p14 hu
   let p16:=fun hu=>k181 hu a3
   let p17:=nn (fun hu=>k85 hu p15 p16)
   let p18:=fun hu=>k352 hu p17
   let p19:=fun hu=>k377 hu
   let p20:=fun hu=>k218 hu a0
   let p21:=nn (fun hu=>k64 p20 p3 hu)
   let p22:=fun hu=>k251 hu p21
   let p23:=nn (fun hu=>k57 p19 hu p22)
   let p24:=fun hu=>k338 hu p23
   let p25:=fun hu=>k348 hu a4
   let p26:=nn (fun hu=>k18 hu p24 p25)
   let p27:=fun hu=>k167 p26 hu
   let p28:=fun hu=>k156 hu p5
   let p29:=fun hu=>k336 hu p23
   let p30:=nn (fun hu=>k4 p28 p29 hu)
   let p31:=fun hu=>k248 p30 hu
   let p32:=nn (fun hu=>k50 p27 hu p31)
   let p33:=fun hu=>k350 hu p32
   let p34:=fun hu=>k217 hu a4
   let p35:=nn (fun hu=>k17 hu p33 p34)
   let p36:=fun hu=>k303 hu p35
   let p37:=fun hu=>k269 hu a3
   let p38:=nn (fun hu=>k2 p36 hu p37)
   let p39:=fun hu=>k165 p38 hu
   let p40:=nn (fun hu=>k9 hu p39 a5)
   let p41:=fun hu=>k278 p40 hu
   let p42:=fun hu=>k159 hu p17
   let p43:=fun hu=>k124 p38 hu
   let p44:=nn (fun hu=>k27 p42 p43 hu)
   let p45:=fun hu=>k155 p44 hu
   let p46:=fun hu=>k344 p38 hu
   let p47:=fun hu=>k387 hu p41 p45 p46
   let p48:=fun hu=>k274 hu a1
   let p49:=nn (fun hu=>k77 hu p47 p48)
   let p50:=fun hu=>k327 hu p49
   let p51:=nn (fun hu=>k45 p50 hu p45)
   let p52:=fun hu=>k198 hu p51
   let p53:=fun hu=>k162 hu p49
   let p54:=fun hu=>k378 hu
   let p55:=nn (fun hu=>k28 p53 p54 hu)
   let p56:=fun hu=>k214 p55 hu
   k40 p18 p52 p56
  have k389:c 40 = 1 → c 49 = 2 → c 21 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k261 hu a0
   let p1:=fun hu=>k322 hu a1
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k131 hu a1
   let p4:=fun hu=>k386 hu p3 a2
   let p5:=fun hu=>k310 a0 hu
   let p6:=fun hu=>k385 hu p5 a2 a3
   let p7:=nn (fun hu=>k75 hu p4 p6)
   k293 p2 p7
  have k390:c 25 = 0 → c 28 ≠ 0 → c 19 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 hu a0
   let p1:=nn (fun hu=>k4 p0 hu a3)
   let p2:=fun hu=>k247 p1 hu
   let p3:=fun hu=>k323 hu a0
   let p4:=nn (fun hu=>k29 p3 a2 hu)
   let p5:=fun hu=>k104 p4 hu
   k50 a1 p2 p5
  have k391:c 22 = 0 → c 24 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=nn (fun hu=>k85 p0 hu a2)
   let p2:=fun hu=>k353 hu p1
   let p3:=fun hu=>k270 hu a0
   let p4:=fun hu=>k376 hu
   let p5:=nn (fun hu=>k10 p3 p4 hu)
   let p6:=fun hu=>k266 p5 hu
   k40 a1 p2 p6
  have k392:c 40 = 0 → c 49 = 2 → c 50 = 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k99 a0 hu
   let p1:=fun hu=>k187 hu a4
   let p2:=fun hu=>k388 a0 hu a1 a2 a3 p1
   let p3:=nn (fun hu=>k87 p0 hu p2)
   let p4:=fun hu=>k285 hu p3
   let p5:=fun hu=>k360 hu a4
   let p6:=nn (fun hu=>k36 hu p4 p5)
   let p7:=fun hu=>k372 hu p6
   let p8:=fun hu=>k378 hu
   let p9:=fun hu=>k379 hu
   let p10:=fun hu=>k263 hu p3
   let p11:=nn (fun hu=>k6 p9 p10 hu)
   let p12:=fun hu=>k326 p11 hu
   let p13:=nn (fun hu=>k28 hu p8 p12)
   let p14:=fun hu=>k162 p13 hu
   let p15:=fun hu=>k273 hu p3
   let p16:=nn (fun hu=>k77 p14 p15 hu)
   let p17:=fun hu=>k190 hu p16
   let p18:=nn (fun hu=>k12 p7 hu p17)
   let p19:=fun hu=>k279 hu p18
   let p20:=nn (fun hu=>k9 hu p19 p1)
   let p21:=fun hu=>k164 hu p20
   let p22:=fun hu=>k269 hu a2
   let p23:=nn (fun hu=>k2 p21 hu p22)
   let p24:=fun hu=>k304 p23 hu
   let p25:=fun hu=>k217 hu a3
   let p26:=nn (fun hu=>k17 hu p24 p25)
   let p27:=fun hu=>k349 p26 hu
   let p28:=fun hu=>k341 p23 hu
   let p29:=fun hu=>k377 hu
   let p30:=fun hu=>k218 hu a0
   let p31:=fun hu=>k141 p11 hu
   let p32:=nn (fun hu=>k64 p30 hu p31)
   let p33:=fun hu=>k250 hu p32
   let p34:=nn (fun hu=>k57 p29 p33 hu)
   let p35:=fun hu=>k337 hu p34
   let p36:=fun hu=>k390 hu p27 p28 p35
   let p37:=fun hu=>k213 p13 hu
   let p38:=fun hu=>k181 hu a2
   let p39:=fun hu=>k391 hu p37 p38
   let p40:=fun hu=>k175 hu a1
   let p41:=nn (fun hu=>k34 p39 hu p40)
   let p42:=fun hu=>k334 p41 hu
   let p43:=fun hu=>k212 hu a2
   let p44:=nn (fun hu=>k60 hu p42 p43)
   let p45:=fun hu=>k243 hu p44
   let p46:=fun hu=>k254 hu a1
   let p47:=nn (fun hu=>k54 p45 hu p46)
   let p48:=fun hu=>k177 hu p47
   let p49:=fun hu=>k114 p44 hu
   let p50:=fun hu=>k192 p23 hu
   let p51:=nn (fun hu=>k80 p49 p50 hu)
   let p52:=fun hu=>k223 hu p51
   k41 p36 p48 p52
  have k393:c 1 = 2 → c 15 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k158 a0 hu
   let p1:=nn (fun hu=>k22 hu a1 p0)
   let p2:=fun hu=>k142 p1 hu
   let p3:=fun hu=>k377 hu
   let p4:=fun hu=>k337 a0 hu
   let p5:=nn (fun hu=>k57 p3 hu p4)
   let p6:=fun hu=>k250 p5 hu
   k64 p2 p6 a2
  have k394:c 41 ≠ 1 → c 41 ≠ 2 → c 43 ≠ 1 → c 21 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k72 hu a0 a1)
   let p1:=fun hu=>k106 p0 hu
   let p2:=fun hu=>k385 hu a0 a3 a4
   k75 p1 a2 p2
  have k395:c 0 = 1 → c 1 ≠ 2 → c 25 ≠ 1 → c 45 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k304 a0 hu
   let p1:=nn (fun hu=>k17 hu p0 a4)
   let p2:=fun hu=>k349 p1 hu
   let p3:=fun hu=>k341 a0 hu
   let p4:=fun hu=>k390 hu p2 p3 a1
   let p5:=fun hu=>k192 a0 hu
   let p6:=nn (fun hu=>k80 a3 p5 hu)
   let p7:=fun hu=>k223 hu p6
   k41 p4 a2 p7
  have k396:c 49 = 2 → c 50 = 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k392 hu a0 a1 a2 a3
   let p1:=fun hu=>k226 hu a2
   let p2:=fun hu=>k382 hu p1
   let p3:=fun hu=>k149 hu a3
   let p4:=fun hu=>k389 hu a0 p2 p3
   let p5:=nn (fun hu=>k69 p0 p4 hu)
   let p6:=fun hu=>k311 p5 hu
   let p7:=fun hu=>k131 hu a0
   let p8:=fun hu=>k386 hu p7 p2
   let p9:=nn (fun hu=>k394 hu p6 p8 p2 p3)
   let p10:=fun hu=>k118 hu p9
   let p11:=fun hu=>k360 hu a3
   let p12:=nn (fun hu=>k36 hu p10 p11)
   let p13:=fun hu=>k372 hu p12
   let p14:=fun hu=>k378 hu
   let p15:=fun hu=>k379 hu
   let p16:=fun hu=>k284 p12 hu
   let p17:=fun hu=>k101 p5 hu
   let p18:=nn (fun hu=>k87 p16 hu p17)
   let p19:=fun hu=>k263 hu p18
   let p20:=nn (fun hu=>k6 p15 p19 hu)
   let p21:=fun hu=>k326 p20 hu
   let p22:=nn (fun hu=>k28 hu p14 p21)
   let p23:=fun hu=>k162 p22 hu
   let p24:=fun hu=>k273 hu p18
   let p25:=nn (fun hu=>k77 p23 p24 hu)
   let p26:=fun hu=>k190 hu p25
   let p27:=nn (fun hu=>k12 p13 hu p26)
   let p28:=fun hu=>k279 hu p27
   let p29:=fun hu=>k187 hu a3
   let p30:=nn (fun hu=>k9 hu p28 p29)
   let p31:=fun hu=>k164 hu p30
   let p32:=fun hu=>k213 p22 hu
   let p33:=fun hu=>k181 hu a1
   let p34:=fun hu=>k391 hu p32 p33
   let p35:=fun hu=>k175 hu a0
   let p36:=nn (fun hu=>k34 p34 hu p35)
   let p37:=fun hu=>k334 p36 hu
   let p38:=fun hu=>k212 hu a1
   let p39:=nn (fun hu=>k60 hu p37 p38)
   let p40:=fun hu=>k243 hu p39
   let p41:=fun hu=>k254 hu a0
   let p42:=nn (fun hu=>k54 p40 hu p41)
   let p43:=fun hu=>k110 hu p42
   let p44:=fun hu=>k220 hu p5
   let p45:=fun hu=>k393 hu p43 p44
   let p46:=fun hu=>k177 hu p42
   let p47:=fun hu=>k114 p39 hu
   let p48:=fun hu=>k217 hu a2
   let p49:=fun hu=>k395 hu p45 p46 p47 p48
   let p50:=fun hu=>k269 hu a1
   k2 p31 p49 p50
  have k397:c 40 = 2 → c 8 ≠ 1 → c 3 ≠ 0 → c 21 ≠ 0 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k311 a0 hu
   let p1:=fun hu=>k262 hu a0
   let p2:=nn (fun hu=>k7 a2 hu p1)
   let p3:=fun hu=>k294 p2 hu
   let p4:=fun hu=>k149 hu a4
   let p5:=nn (fun hu=>k394 hu p0 p3 a3 p4)
   let p6:=fun hu=>k118 hu p5
   let p7:=fun hu=>k360 hu a4
   let p8:=nn (fun hu=>k36 hu p6 p7)
   let p9:=fun hu=>k284 p8 hu
   let p10:=fun hu=>k101 a0 hu
   let p11:=nn (fun hu=>k87 p9 hu p10)
   let p12:=fun hu=>k273 hu p11
   let p13:=fun hu=>k372 hu p8
   let p14:=nn (fun hu=>k12 p13 a1 hu)
   let p15:=fun hu=>k190 p14 hu
   let p16:=nn (fun hu=>k77 hu p12 p15)
   let p17:=fun hu=>k162 hu p16
   let p18:=fun hu=>k378 hu
   let p19:=fun hu=>k379 hu
   let p20:=fun hu=>k263 hu p11
   let p21:=nn (fun hu=>k6 p19 p20 hu)
   let p22:=fun hu=>k326 p21 hu
   k28 p17 p18 p22
  have k398:c 2 = 2 → c 44 ≠ 2 → c 48 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k326 a0 hu
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k162 p2 hu
   let p4:=fun hu=>k264 a0 hu
   let p5:=nn (fun hu=>k87 a2 hu p4)
   let p6:=fun hu=>k273 hu p5
   k77 p3 p6 a1
  have k399:c 37 = 0 → c 40 ≠ 2 → c 3 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k218 a0 hu
   let p1:=nn (fun hu=>k69 p0 hu a1)
   let p2:=fun hu=>k261 hu p1
   let p3:=fun hu=>k142 hu a0
   let p4:=nn (fun hu=>k22 p3 a3 hu)
   let p5:=fun hu=>k128 hu p4
   k7 a2 p2 p5
  have k400:c 31 = 1 → c 37 ≠ 2 → c 1 ≠ 2 → c 50 = 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k177 hu a0
   let p1:=fun hu=>k244 a0 hu
   let p2:=fun hu=>k212 hu a3
   let p3:=nn (fun hu=>k60 hu p1 p2)
   let p4:=fun hu=>k114 p3 hu
   let p5:=fun hu=>k217 hu a4
   let p6:=fun hu=>k395 hu a2 p0 p4 p5
   let p7:=fun hu=>k269 hu a3
   let p8:=nn (fun hu=>k2 hu p6 p7)
   let p9:=fun hu=>k164 p8 hu
   let p10:=fun hu=>k187 hu a5
   let p11:=nn (fun hu=>k9 p9 hu p10)
   let p12:=fun hu=>k279 p11 hu
   let p13:=fun hu=>k379 hu
   let p14:=fun hu=>k253 a0 hu
   let p15:=fun hu=>k396 hu a3 a4 a5
   let p16:=nn (fun hu=>k91 hu p14 p15)
   let p17:=fun hu=>k320 hu p16
   let p18:=fun hu=>k226 hu a4
   let p19:=fun hu=>k382 hu p18
   let p20:=fun hu=>k397 hu p12 p17 p19 a5
   let p21:=fun hu=>k110 hu a0
   let p22:=fun hu=>k399 hu p20 p17 p21
   let p23:=nn (fun hu=>k64 p22 hu a1)
   let p24:=fun hu=>k140 hu p23
   let p25:=nn (fun hu=>k6 p13 p24 hu)
   let p26:=fun hu=>k219 p23 hu
   let p27:=nn (fun hu=>k69 hu p26 p20)
   let p28:=fun hu=>k99 p27 hu
   let p29:=nn (fun hu=>k398 p25 hu p28)
   let p30:=fun hu=>k190 hu p29
   let p31:=nn (fun hu=>k12 hu p12 p30)
   let p32:=fun hu=>k264 p25 hu
   let p33:=nn (fun hu=>k87 p28 hu p32)
   let p34:=fun hu=>k285 hu p33
   let p35:=fun hu=>k360 hu a5
   let p36:=nn (fun hu=>k36 hu p34 p35)
   k372 p31 p36
  have k401:c 37 = 1 → c 8 ≠ 1 → c 40 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k140 hu a0
   let p2:=nn (fun hu=>k6 p0 p1 hu)
   let p3:=fun hu=>k219 a0 hu
   let p4:=nn (fun hu=>k69 hu p3 a2)
   let p5:=fun hu=>k99 p4 hu
   let p6:=nn (fun hu=>k398 p2 hu p5)
   let p7:=fun hu=>k190 hu p6
   let p8:=nn (fun hu=>k12 hu a1 p7)
   let p9:=fun hu=>k264 p2 hu
   let p10:=nn (fun hu=>k87 p5 hu p9)
   let p11:=fun hu=>k285 hu p10
   let p12:=nn (fun hu=>k36 hu p11 a3)
   k372 p8 p12
  have k402:c 0 = 0 → c 19 ≠ 1 → c 28 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=nn (fun hu=>k17 p0 hu a3)
   let p2:=fun hu=>k350 p1 hu
   let p3:=fun hu=>k340 a0 hu
   let p4:=nn (fun hu=>k29 p3 a1 hu)
   let p5:=fun hu=>k104 p4 hu
   k50 a2 p2 p5
  have k403:c 26 = 2 → c 17 ≠ 1 → c 22 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k27 hu a1 p0)
   let p2:=fun hu=>k159 p1 hu
   let p3:=nn (fun hu=>k85 p2 hu a3)
   let p4:=fun hu=>k353 hu p3
   let p5:=fun hu=>k199 hu a0
   let p6:=nn (fun hu=>k40 hu p4 p5)
   let p7:=fun hu=>k265 hu p6
   let p8:=fun hu=>k376 hu
   let p9:=fun hu=>k208 hu p3
   let p10:=nn (fun hu=>k34 a2 p9 hu)
   let p11:=fun hu=>k271 hu p10
   k10 p7 p8 p11
  have k404:c 49 = 0 → c 1 = 0 → c 8 ≠ 1 → c 31 ≠ 1 → c 50 = 2 → c 11 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k173 hu a0
   let p1:=fun hu=>k300 a1 hu
   let p2:=fun hu=>k252 hu a0
   let p3:=nn (fun hu=>k54 p2 a3 hu)
   let p4:=fun hu=>k178 hu p3
   let p5:=nn (fun hu=>k41 p1 hu p4)
   let p6:=fun hu=>k324 hu p5
   let p7:=fun hu=>k246 a1 hu
   let p8:=fun hu=>k402 hu p6 p7 a5
   let p9:=fun hu=>k269 hu a4
   let p10:=nn (fun hu=>k2 p8 hu p9)
   let p11:=fun hu=>k344 p10 hu
   let p12:=fun hu=>k165 p10 hu
   let p13:=nn (fun hu=>k9 hu p12 a6)
   let p14:=fun hu=>k278 p13 hu
   let p15:=nn (fun hu=>k12 p14 a2 hu)
   let p16:=fun hu=>k259 p15 hu
   let p17:=nn (fun hu=>k20 hu p11 p16)
   let p18:=fun hu=>k281 p17 hu
   let p19:=fun hu=>k124 p10 hu
   let p20:=fun hu=>k181 hu a4
   let p21:=fun hu=>k403 hu p19 p0 p20
   let p22:=nn (fun hu=>k45 p18 hu p21)
   let p23:=fun hu=>k198 hu p22
   let p24:=fun hu=>k387 hu p14 p21 p11
   let p25:=fun hu=>k190 p15 hu
   let p26:=nn (fun hu=>k77 hu p24 p25)
   let p27:=fun hu=>k162 hu p26
   let p28:=fun hu=>k378 hu
   let p29:=nn (fun hu=>k28 p27 p28 hu)
   let p30:=fun hu=>k214 p29 hu
   let p31:=nn (fun hu=>k40 hu p23 p30)
   let p32:=fun hu=>k352 p31 hu
   let p33:=nn (fun hu=>k85 p32 hu p20)
   let p34:=fun hu=>k208 hu p33
   let p35:=fun hu=>k265 hu p31
   let p36:=fun hu=>k376 hu
   let p37:=nn (fun hu=>k10 p35 p36 hu)
   let p38:=fun hu=>k271 p37 hu
   k34 p0 p34 p38
  have k405:c 46 ≠ 2 → c 46 ≠ 1 → c 43 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k83 hu a1 a0)
   let p1:=fun hu=>k227 hu p0
   let p2:=fun hu=>k386 hu a0 a3
   k75 p1 p2 a2
  have k406:c 0 = 1 → c 6 = 0 → c 8 ≠ 1 → c 47 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k265 a1 hu
   let p1:=fun hu=>k344 a0 hu
   let p2:=fun hu=>k165 a0 hu
   let p3:=nn (fun hu=>k9 hu p2 a4)
   let p4:=fun hu=>k278 p3 hu
   let p5:=nn (fun hu=>k12 p4 a2 hu)
   let p6:=fun hu=>k259 p5 hu
   let p7:=nn (fun hu=>k20 hu p1 p6)
   let p8:=fun hu=>k281 p7 hu
   let p9:=fun hu=>k124 a0 hu
   let p10:=fun hu=>k270 a1 hu
   let p11:=fun hu=>k403 hu p9 p10 a3
   let p12:=nn (fun hu=>k45 p8 hu p11)
   let p13:=fun hu=>k198 hu p12
   let p14:=fun hu=>k387 hu p4 p11 p1
   let p15:=fun hu=>k190 p5 hu
   let p16:=nn (fun hu=>k77 hu p14 p15)
   let p17:=fun hu=>k162 hu p16
   let p18:=fun hu=>k378 hu
   let p19:=nn (fun hu=>k28 p17 p18 hu)
   let p20:=fun hu=>k214 p19 hu
   k40 p0 p13 p20
  have k407:c 1 = 0 → c 43 ≠ 2 → c 8 ≠ 1 → c 31 ≠ 1 → c 49 ≠ 2 → c 50 = 2 → c 51 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=fun hu=>k376 hu
   let p2:=fun hu=>k217 hu a6
   let p3:=fun hu=>k404 hu a0 a2 a3 a5 p2 a7
   let p4:=nn (fun hu=>k91 p3 hu a4)
   let p5:=fun hu=>k130 hu p4
   let p6:=fun hu=>k226 hu a6
   let p7:=fun hu=>k382 hu p6
   let p8:=nn (fun hu=>k405 hu p5 a1 p7)
   let p9:=fun hu=>k113 hu p8
   let p10:=nn (fun hu=>k10 hu p1 p9)
   let p11:=fun hu=>k181 hu a5
   let p12:=fun hu=>k406 hu p10 a2 p11 a7
   let p13:=fun hu=>k269 hu a5
   let p14:=nn (fun hu=>k2 hu p12 p13)
   let p15:=fun hu=>k246 a0 hu
   let p16:=nn (fun hu=>k402 p14 hu p15 p2)
   let p17:=fun hu=>k324 p16 hu
   let p18:=nn (fun hu=>k41 p0 p17 hu)
   let p19:=fun hu=>k178 p18 hu
   let p20:=nn (fun hu=>k54 hu a3 p19)
   let p21:=fun hu=>k243 p20 hu
   let p22:=fun hu=>k191 p14 hu
   let p23:=fun hu=>k223 p18 hu
   let p24:=nn (fun hu=>k80 p22 hu p23)
   let p25:=fun hu=>k115 hu p24
   let p26:=fun hu=>k212 hu a5
   k60 p21 p25 p26
  have k408:c 8 ≠ 1 → c 40 ≠ 2 → c 37 ≠ 2 → c 1 ≠ 2 → c 50 = 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k400 hu a2 a3 a4 a5 a6
   let p1:=fun hu=>k360 hu a6
   let p2:=fun hu=>k401 hu a0 a1 p1
   let p3:=nn (fun hu=>k64 hu p2 a2)
   let p4:=fun hu=>k142 hu p3
   let p5:=fun hu=>k218 p3 hu
   let p6:=nn (fun hu=>k69 p5 hu a1)
   let p7:=fun hu=>k310 p6 hu
   let p8:=fun hu=>k226 hu a5
   let p9:=fun hu=>k382 hu p8
   let p10:=fun hu=>k149 hu a6
   let p11:=fun hu=>k385 hu p7 p9 p10
   let p12:=fun hu=>k396 hu a4 a5 a6
   let p13:=fun hu=>k187 hu a6
   let p14:=fun hu=>k407 hu p11 a0 p0 p12 a4 a5 p13
   let p15:=nn (fun hu=>k4 p14 hu a3)
   let p16:=fun hu=>k157 p15 hu
   let p17:=nn (fun hu=>k22 p4 p16 hu)
   let p18:=fun hu=>k111 p17 hu
   let p19:=nn (fun hu=>k54 hu p0 p18)
   let p20:=fun hu=>k243 p19 hu
   let p21:=fun hu=>k212 hu a4
   let p22:=nn (fun hu=>k60 p20 hu p21)
   let p23:=fun hu=>k115 p22 hu
   let p24:=fun hu=>k176 hu p19
   let p25:=fun hu=>k301 p15 hu
   let p26:=nn (fun hu=>k41 p24 p25 hu)
   let p27:=fun hu=>k223 p26 hu
   let p28:=nn (fun hu=>k80 hu p23 p27)
   let p29:=fun hu=>k191 hu p28
   let p30:=fun hu=>k376 hu
   let p31:=nn (fun hu=>k399 p3 a1 hu p16)
   let p32:=fun hu=>k293 p31 hu
   let p33:=nn (fun hu=>k75 p32 hu p11)
   let p34:=nn (fun hu=>k386 p33 hu p9)
   let p35:=fun hu=>k113 hu p34
   let p36:=nn (fun hu=>k10 hu p30 p35)
   let p37:=fun hu=>k181 hu a4
   let p38:=fun hu=>k406 hu p36 a0 p37 p13
   let p39:=fun hu=>k269 hu a4
   k2 p29 p38 p39
  have k409:c 44 = 0 → c 26 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k327 hu a0
   let p1:=nn (fun hu=>k45 p0 hu a1)
   let p2:=fun hu=>k198 hu p1
   let p3:=fun hu=>k162 hu a0
   let p4:=fun hu=>k378 hu
   let p5:=nn (fun hu=>k28 p3 p4 hu)
   let p6:=fun hu=>k214 p5 hu
   k40 a2 p2 p6
  have k410:c 31 = 0 → c 15 ≠ 1 → c 3 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k252 a0 hu
   let p1:=nn (fun hu=>k91 p0 hu a3)
   let p2:=fun hu=>k321 hu p1
   let p3:=fun hu=>k109 hu a0
   let p4:=nn (fun hu=>k22 p3 a1 hu)
   let p5:=fun hu=>k128 hu p4
   k7 a2 p2 p5
  have k411:c 40 = 0 → c 25 ≠ 0 → c 31 ≠ 1 → c 37 ≠ 2 → c 1 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k218 hu a0
   let p1:=nn (fun hu=>k64 p0 hu a3)
   let p2:=fun hu=>k143 hu p1
   let p3:=fun hu=>k260 hu a0
   let p4:=fun hu=>k410 hu p2 p3 a5
   let p5:=nn (fun hu=>k54 p4 a2 hu)
   let p6:=fun hu=>k111 hu p5
   let p7:=nn (fun hu=>k22 hu p2 p6)
   let p8:=fun hu=>k156 hu p7
   let p9:=fun hu=>k178 hu p5
   let p10:=nn (fun hu=>k41 a1 hu p9)
   let p11:=fun hu=>k301 hu p10
   k4 p8 p11 a4
  have k412:c 6 = 0 → c 44 = 0 → c 17 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k270 a0 hu
   let p1:=fun hu=>k403 hu a2 p0 a3
   let p2:=fun hu=>k265 a0 hu
   k409 a1 p1 p2
  have k413:c 40 ≠ 2 → c 37 ≠ 2 → c 1 ≠ 2 → c 50 = 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k408 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k189 p0 hu
   let p2:=fun hu=>k373 p0 hu
   let p3:=fun hu=>k360 hu a5
   let p4:=nn (fun hu=>k36 hu p2 p3)
   let p5:=fun hu=>k284 p4 hu
   let p6:=fun hu=>k279 hu p0
   let p7:=fun hu=>k187 hu a5
   let p8:=nn (fun hu=>k9 hu p6 p7)
   let p9:=fun hu=>k164 hu p8
   let p10:=fun hu=>k269 hu a3
   let p11:=nn (fun hu=>k2 p9 hu p10)
   let p12:=fun hu=>k304 p11 hu
   let p13:=fun hu=>k217 hu a4
   let p14:=nn (fun hu=>k17 hu p12 p13)
   let p15:=fun hu=>k349 p14 hu
   let p16:=fun hu=>k341 p11 hu
   let p17:=fun hu=>k390 hu p15 p16 a2
   let p18:=fun hu=>k400 hu a1 a2 a3 a4 a5
   let p19:=fun hu=>k396 hu a3 a4 a5
   let p20:=fun hu=>k411 hu p17 p18 a1 a2 p19
   let p21:=nn (fun hu=>k69 p20 hu a0)
   let p22:=fun hu=>k100 p21 hu
   let p23:=nn (fun hu=>k87 p5 p22 hu)
   let p24:=fun hu=>k274 hu p23
   let p25:=nn (fun hu=>k77 hu p1 p24)
   let p26:=fun hu=>k124 p11 hu
   let p27:=fun hu=>k181 hu a3
   let p28:=fun hu=>k412 hu p25 p26 p27
   let p29:=fun hu=>k376 hu
   let p30:=nn (fun hu=>k10 p28 p29 hu)
   let p31:=fun hu=>k113 p30 hu
   let p32:=fun hu=>k310 p21 hu
   let p33:=fun hu=>k226 hu a4
   let p34:=fun hu=>k382 hu p33
   let p35:=fun hu=>k149 hu a5
   let p36:=fun hu=>k385 hu p32 p34 p35
   let p37:=nn (fun hu=>k405 p31 hu p36 p34)
   let p38:=fun hu=>k130 p37 hu
   let p39:=nn (fun hu=>k91 hu p38 p19)
   let p40:=fun hu=>k173 hu p39
   let p41:=fun hu=>k403 hu p26 p40 p27
   let p42:=nn (fun hu=>k409 p25 p41 hu)
   let p43:=fun hu=>k352 p42 hu
   let p44:=fun hu=>k271 p30 hu
   let p45:=nn (fun hu=>k34 p40 hu p44)
   let p46:=fun hu=>k208 p45 hu
   k85 p43 p46 p27
  have k414:c 6 = 2 → c 37 ≠ 2 → c 1 ≠ 2 → c 50 = 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k379 hu
   let p2:=nn (fun hu=>k413 hu a1 a2 a3 a4 a5)
   let p3:=fun hu=>k311 p2 hu
   let p4:=fun hu=>k113 a0 hu
   let p5:=fun hu=>k226 hu a4
   let p6:=fun hu=>k382 hu p5
   let p7:=fun hu=>k386 hu p4 p6
   let p8:=fun hu=>k149 hu a5
   let p9:=nn (fun hu=>k394 hu p3 p7 p6 p8)
   let p10:=fun hu=>k118 hu p9
   let p11:=fun hu=>k360 hu a5
   let p12:=nn (fun hu=>k36 hu p10 p11)
   let p13:=fun hu=>k284 p12 hu
   let p14:=fun hu=>k101 p2 hu
   let p15:=nn (fun hu=>k87 p13 hu p14)
   let p16:=fun hu=>k263 hu p15
   let p17:=nn (fun hu=>k6 p1 p16 hu)
   let p18:=fun hu=>k326 p17 hu
   let p19:=nn (fun hu=>k28 hu p0 p18)
   let p20:=fun hu=>k213 p19 hu
   let p21:=fun hu=>k181 hu a3
   let p22:=fun hu=>k391 hu p20 p21
   let p23:=fun hu=>k271 a0 hu
   let p24:=nn (fun hu=>k34 p22 hu p23)
   let p25:=fun hu=>k174 p24 hu
   let p26:=fun hu=>k396 hu a3 a4 a5
   let p27:=nn (fun hu=>k91 hu p25 p26)
   let p28:=fun hu=>k320 hu p27
   let p29:=fun hu=>k262 hu p2
   let p30:=nn (fun hu=>k7 p28 hu p29)
   let p31:=fun hu=>k127 p30 hu
   let p32:=fun hu=>k334 p24 hu
   let p33:=fun hu=>k212 hu a3
   let p34:=nn (fun hu=>k60 hu p32 p33)
   let p35:=fun hu=>k243 hu p34
   let p36:=fun hu=>k400 hu a1 a2 a3 a4 a5
   let p37:=nn (fun hu=>k54 p35 p36 hu)
   let p38:=fun hu=>k111 hu p37
   let p39:=nn (fun hu=>k22 hu p31 p38)
   let p40:=fun hu=>k156 hu p39
   let p41:=fun hu=>k372 hu p12
   let p42:=nn (fun hu=>k398 p17 hu p13)
   let p43:=fun hu=>k190 hu p42
   let p44:=nn (fun hu=>k12 p41 hu p43)
   let p45:=fun hu=>k279 hu p44
   let p46:=fun hu=>k187 hu a5
   let p47:=nn (fun hu=>k9 hu p45 p46)
   let p48:=fun hu=>k164 hu p47
   let p49:=fun hu=>k269 hu a3
   let p50:=nn (fun hu=>k2 p48 hu p49)
   let p51:=fun hu=>k114 p34 hu
   let p52:=fun hu=>k217 hu a4
   let p53:=nn (fun hu=>k395 p50 a2 hu p51 p52)
   let p54:=fun hu=>k301 hu p53
   k4 p40 p54 a2
  have k415:c 49 = 0 → c 25 ≠ 0 → c 3 ≠ 2 → c 31 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k320 hu a0
   let p1:=nn (fun hu=>k7 p0 hu a2)
   let p2:=fun hu=>k127 p1 hu
   let p3:=fun hu=>k252 hu a0
   let p4:=nn (fun hu=>k54 p3 a3 hu)
   let p5:=fun hu=>k111 hu p4
   let p6:=nn (fun hu=>k22 hu p2 p5)
   let p7:=fun hu=>k156 hu p6
   let p8:=fun hu=>k178 hu p4
   let p9:=nn (fun hu=>k41 a1 hu p8)
   let p10:=fun hu=>k301 hu p9
   k4 p7 p10 a4
  have k416:c 0 = 1 → c 6 = 0 → c 41 ≠ 2 → c 3 ≠ 2 → c 31 ≠ 1 → c 1 ≠ 2 → c 49 ≠ 2 → c 47 ≠ 2 → c 11 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k304 a0 hu
   let p1:=nn (fun hu=>k17 hu p0 a8)
   let p2:=fun hu=>k349 p1 hu
   let p3:=fun hu=>k341 a0 hu
   let p4:=fun hu=>k390 hu p2 p3 a5
   let p5:=fun hu=>k415 hu p4 a3 a4 a5
   let p6:=nn (fun hu=>k91 p5 hu a6)
   let p7:=fun hu=>k321 hu p6
   let p8:=nn (fun hu=>k7 hu p7 a3)
   let p9:=fun hu=>k293 p8 hu
   let p10:=fun hu=>k187 hu a9
   let p11:=nn (fun hu=>k406 a0 a1 hu a7 p10)
   let p12:=fun hu=>k373 p11 hu
   let p13:=fun hu=>k360 hu a9
   let p14:=nn (fun hu=>k36 hu p12 p13)
   let p15:=fun hu=>k117 p14 hu
   let p16:=nn (fun hu=>k72 p15 hu a2)
   let p17:=fun hu=>k107 p16 hu
   let p18:=fun hu=>k112 a1 hu
   let p19:=fun hu=>k130 hu p6
   let p20:=nn (fun hu=>k83 p18 p19 hu)
   let p21:=fun hu=>k229 hu p20
   k75 p9 p17 p21
  have k417:c 1 = 1 → c 15 ≠ 0 → c 45 ≠ 0 → c 31 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=nn (fun hu=>k22 a1 p0 hu)
   let p2:=fun hu=>k111 p1 hu
   let p3:=nn (fun hu=>k54 hu a3 p2)
   let p4:=fun hu=>k243 p3 hu
   let p5:=nn (fun hu=>k60 p4 hu a4)
   let p6:=fun hu=>k115 p5 hu
   let p7:=fun hu=>k176 hu p3
   let p8:=fun hu=>k301 a0 hu
   let p9:=nn (fun hu=>k41 p7 p8 hu)
   let p10:=fun hu=>k223 p9 hu
   k80 a2 p6 p10
  have k418:c 37 ≠ 2 → c 1 ≠ 2 → c 50 = 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k413 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k376 hu
   let p2:=fun hu=>k414 hu a0 a1 a2 a3 a4
   let p3:=nn (fun hu=>k10 hu p1 p2)
   let p4:=fun hu=>k311 p0 hu
   let p5:=fun hu=>k262 hu p0
   let p6:=fun hu=>k400 hu a0 a1 a2 a3 a4
   let p7:=fun hu=>k396 hu a2 a3 a4
   let p8:=fun hu=>k181 hu a2
   let p9:=fun hu=>k217 hu a3
   let p10:=fun hu=>k416 hu p3 p4 p5 p6 a1 p7 p8 p9 a4
   let p11:=fun hu=>k269 hu a2
   let p12:=nn (fun hu=>k2 hu p10 p11)
   let p13:=fun hu=>k164 p12 hu
   let p14:=fun hu=>k187 hu a4
   let p15:=nn (fun hu=>k9 p13 hu p14)
   let p16:=fun hu=>k279 p15 hu
   let p17:=fun hu=>k226 hu a3
   let p18:=fun hu=>k382 hu p17
   let p19:=nn (fun hu=>k397 p0 p16 hu p18 a4)
   let p20:=fun hu=>k126 p19 hu
   let p21:=fun hu=>k191 p12 hu
   let p22:=fun hu=>k212 hu a2
   let p23:=fun hu=>k417 hu p20 p21 p6 p22
   let p24:=nn (fun hu=>k4 hu p23 a1)
   let p25:=nn (fun hu=>k407 p24 hu p16 p6 p7 a2 a3 p14)
   let p26:=fun hu=>k112 p3 hu
   let p27:=fun hu=>k320 p19 hu
   let p28:=nn (fun hu=>k91 p27 hu p7)
   let p29:=fun hu=>k130 hu p28
   let p30:=nn (fun hu=>k83 p26 p29 hu)
   k229 p25 p30
  have k419:c 3 = 0 → c 1 ≠ 2 → c 50 = 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k126 a0 hu
   let p1:=nn (fun hu=>k418 hu a1 a2 a3 a4)
   let p2:=fun hu=>k144 hu p1
   let p3:=nn (fun hu=>k22 p0 hu p2)
   let p4:=fun hu=>k157 hu p3
   let p5:=nn (fun hu=>k4 hu p4 a1)
   let p6:=fun hu=>k260 a0 hu
   let p7:=fun hu=>k220 p1 hu
   let p8:=nn (fun hu=>k69 p6 hu p7)
   let p9:=fun hu=>k310 p8 hu
   let p10:=fun hu=>k226 hu a3
   let p11:=fun hu=>k382 hu p10
   let p12:=fun hu=>k149 hu a4
   let p13:=fun hu=>k385 hu p9 p11 p12
   let p14:=fun hu=>k320 a0 hu
   let p15:=fun hu=>k396 hu a2 a3 a4
   let p16:=nn (fun hu=>k91 p14 hu p15)
   let p17:=fun hu=>k253 hu p16
   let p18:=fun hu=>k187 hu a4
   let p19:=nn (fun hu=>k407 p5 p13 hu p17 p15 a2 a3 p18)
   let p20:=fun hu=>k279 hu p19
   let p21:=nn (fun hu=>k9 hu p20 p18)
   let p22:=fun hu=>k164 hu p21
   let p23:=fun hu=>k269 hu a2
   let p24:=nn (fun hu=>k2 p22 hu p23)
   let p25:=fun hu=>k124 p24 hu
   let p26:=fun hu=>k376 hu
   let p27:=fun hu=>k130 hu p16
   let p28:=nn (fun hu=>k405 hu p27 p13 p11)
   let p29:=fun hu=>k113 hu p28
   let p30:=nn (fun hu=>k10 hu p26 p29)
   let p31:=fun hu=>k270 p30 hu
   let p32:=fun hu=>k181 hu a2
   let p33:=fun hu=>k403 hu p25 p31 p32
   let p34:=fun hu=>k265 p30 hu
   let p35:=fun hu=>k409 hu p33 p34
   let p36:=fun hu=>k189 p19 hu
   let p37:=fun hu=>k373 p19 hu
   let p38:=fun hu=>k360 hu a4
   let p39:=nn (fun hu=>k36 hu p37 p38)
   let p40:=fun hu=>k284 p39 hu
   let p41:=fun hu=>k100 p8 hu
   let p42:=nn (fun hu=>k87 p40 p41 hu)
   let p43:=fun hu=>k274 hu p42
   k77 p35 p36 p43
  have k420:c 1 ≠ 2 → c 50 = 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k377 hu
   let p1:=nn (fun hu=>k418 hu a0 a1 a2 a3)
   let p2:=fun hu=>k251 hu p1
   let p3:=nn (fun hu=>k57 p0 hu p2)
   let p4:=fun hu=>k336 hu p3
   let p5:=nn (fun hu=>k4 hu p4 a0)
   let p6:=fun hu=>k419 hu a0 a1 a2 a3
   let p7:=fun hu=>k156 p5 hu
   let p8:=fun hu=>k144 hu p1
   let p9:=nn (fun hu=>k22 p7 hu p8)
   let p10:=fun hu=>k127 hu p9
   let p11:=nn (fun hu=>k7 p6 p10 hu)
   let p12:=fun hu=>k295 p11 hu
   let p13:=fun hu=>k110 p9 hu
   let p14:=fun hu=>k396 hu a1 a2 a3
   let p15:=fun hu=>k187 hu a3
   let p16:=nn (fun hu=>k407 p5 p12 hu p13 p14 a1 a2 p15)
   let p17:=fun hu=>k189 p16 hu
   let p18:=fun hu=>k373 p16 hu
   let p19:=fun hu=>k360 hu a3
   let p20:=nn (fun hu=>k36 hu p18 p19)
   let p21:=fun hu=>k284 p20 hu
   let p22:=fun hu=>k379 hu
   let p23:=fun hu=>k141 hu p1
   let p24:=nn (fun hu=>k6 p22 hu p23)
   let p25:=fun hu=>k263 p24 hu
   let p26:=nn (fun hu=>k87 p21 p25 hu)
   let p27:=fun hu=>k274 hu p26
   let p28:=nn (fun hu=>k77 hu p17 p27)
   let p29:=fun hu=>k279 hu p16
   let p30:=nn (fun hu=>k9 hu p29 p15)
   let p31:=fun hu=>k164 hu p30
   let p32:=fun hu=>k269 hu a1
   let p33:=nn (fun hu=>k2 p31 hu p32)
   let p34:=fun hu=>k124 p33 hu
   let p35:=fun hu=>k181 hu a1
   let p36:=fun hu=>k412 hu p28 p34 p35
   let p37:=fun hu=>k376 hu
   let p38:=nn (fun hu=>k10 p36 p37 hu)
   let p39:=fun hu=>k113 p38 hu
   let p40:=fun hu=>k226 hu a2
   let p41:=fun hu=>k382 hu p40
   let p42:=nn (fun hu=>k405 p39 hu p12 p41)
   let p43:=fun hu=>k130 p42 hu
   let p44:=nn (fun hu=>k91 hu p43 p14)
   let p45:=fun hu=>k173 hu p44
   let p46:=fun hu=>k403 hu p34 p45 p35
   let p47:=nn (fun hu=>k409 p28 p46 hu)
   let p48:=fun hu=>k352 p47 hu
   let p49:=fun hu=>k271 p38 hu
   let p50:=nn (fun hu=>k34 p45 hu p49)
   let p51:=fun hu=>k208 p50 hu
   k85 p48 p51 p35
  have k421:c 48 = 1 → c 3 ≠ 0 → c 1 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k263 hu a0
   let p2:=nn (fun hu=>k6 p0 p1 hu)
   let p3:=fun hu=>k141 p2 hu
   let p4:=nn (fun hu=>k393 a2 hu p3)
   let p5:=fun hu=>k127 hu p4
   let p6:=nn (fun hu=>k7 a1 p5 hu)
   let p7:=fun hu=>k377 hu
   let p8:=fun hu=>k337 a2 hu
   let p9:=nn (fun hu=>k57 p7 hu p8)
   let p10:=fun hu=>k250 p9 hu
   let p11:=nn (fun hu=>k64 hu p10 p3)
   let p12:=fun hu=>k218 p11 hu
   let p13:=fun hu=>k100 hu a0
   let p14:=nn (fun hu=>k69 p12 p13 hu)
   k262 p6 p14
  have k422:c 48 = 0 → c 44 ≠ 1 → c 8 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k284 hu a0
   let p1:=nn (fun hu=>k36 p0 hu a3)
   let p2:=fun hu=>k373 hu p1
   let p3:=fun hu=>k272 hu a0
   let p4:=nn (fun hu=>k77 p3 a1 hu)
   let p5:=fun hu=>k190 hu p4
   k12 a2 p2 p5
  have k423:c 22 ≠ 0 → c 48 ≠ 1 → c 8 ≠ 0 → c 13 ≠ 1 → c 17 ≠ 1 → c 47 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k403 hu a4 a0 a5
   let p1:=fun hu=>k387 hu a2 p0 a3
   let p2:=fun hu=>k422 hu p1 a2 a6
   let p3:=nn (fun hu=>k87 p2 a1 hu)
   let p4:=fun hu=>k274 hu p3
   let p5:=nn (fun hu=>k77 hu p1 p4)
   let p6:=fun hu=>k412 hu p5 a4 a5
   let p7:=fun hu=>k376 hu
   let p8:=nn (fun hu=>k10 p6 p7 hu)
   let p9:=fun hu=>k271 p8 hu
   let p10:=nn (fun hu=>k34 a0 hu p9)
   let p11:=nn (fun hu=>k409 p5 p0 hu)
   let p12:=fun hu=>k352 p11 hu
   let p13:=nn (fun hu=>k85 p12 hu a5)
   k208 p10 p13
  have k424:c 3 ≠ 0 → c 8 ≠ 0 → c 13 ≠ 1 → c 17 ≠ 1 → c 1 = 2 → c 49 ≠ 2 → c 47 ≠ 2 → c 21 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k421 hu a0 a4
   let p1:=nn (fun hu=>k423 hu p0 a1 a2 a3 a6 a8)
   let p2:=fun hu=>k173 p1 hu
   let p3:=nn (fun hu=>k91 p2 hu a5)
   let p4:=fun hu=>k321 hu p3
   let p5:=nn (fun hu=>k7 a0 p4 hu)
   let p6:=fun hu=>k270 hu p1
   let p7:=fun hu=>k376 hu
   let p8:=nn (fun hu=>k10 p6 p7 hu)
   let p9:=fun hu=>k113 p8 hu
   let p10:=fun hu=>k130 hu p3
   let p11:=nn (fun hu=>k405 p9 p10 hu a7)
   k295 p5 p11
  have k425:c 48 ≠ 1 → c 46 ≠ 1 → c 40 ≠ 0 → c 8 ≠ 0 → c 13 ≠ 1 → c 17 ≠ 1 → c 47 ≠ 2 → c 21 ≠ 0 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k360 hu a8
   let p1:=nn (fun hu=>k423 hu a0 a3 a4 a5 a6 p0)
   let p2:=fun hu=>k270 hu p1
   let p3:=fun hu=>k376 hu
   let p4:=nn (fun hu=>k10 p2 p3 hu)
   let p5:=fun hu=>k113 p4 hu
   let p6:=nn (fun hu=>k405 p5 a1 hu a7)
   let p7:=fun hu=>k149 hu a8
   let p8:=nn (fun hu=>k385 p6 hu a7 p7)
   let p9:=fun hu=>k118 hu p8
   let p10:=nn (fun hu=>k36 hu p9 p0)
   let p11:=fun hu=>k284 p10 hu
   let p12:=fun hu=>k310 hu p8
   let p13:=nn (fun hu=>k69 a2 p12 hu)
   let p14:=fun hu=>k101 p13 hu
   k87 p11 a0 p14
  have k426:c 50 = 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k378 hu
   let p2:=fun hu=>k379 hu
   let p3:=fun hu=>k377 hu
   let p4:=nn (fun hu=>k420 hu a0 a1 a2)
   let p5:=fun hu=>k337 p4 hu
   let p6:=nn (fun hu=>k57 p3 hu p5)
   let p7:=fun hu=>k338 hu p6
   let p8:=fun hu=>k348 hu a1
   let p9:=nn (fun hu=>k18 hu p7 p8)
   let p10:=fun hu=>k167 p9 hu
   let p11:=fun hu=>k248 p4 hu
   let p12:=nn (fun hu=>k50 p10 hu p11)
   let p13:=fun hu=>k103 hu p12
   let p14:=fun hu=>k217 hu a1
   let p15:=fun hu=>k402 hu p13 p10 p14
   let p16:=fun hu=>k269 hu a0
   let p17:=nn (fun hu=>k2 p15 hu p16)
   let p18:=fun hu=>k165 p17 hu
   let p19:=fun hu=>k187 hu a2
   let p20:=nn (fun hu=>k9 hu p18 p19)
   let p21:=fun hu=>k278 p20 hu
   let p22:=fun hu=>k344 p17 hu
   let p23:=fun hu=>k124 p17 hu
   let p24:=fun hu=>k396 hu a0 a1 a2
   let p25:=fun hu=>k181 hu a0
   let p26:=fun hu=>k226 hu a1
   let p27:=fun hu=>k382 hu p26
   let p28:=fun hu=>k360 hu a2
   let p29:=nn (fun hu=>k424 hu p21 p22 p23 p4 p24 p25 p27 p28)
   let p30:=fun hu=>k320 p29 hu
   let p31:=nn (fun hu=>k91 p30 hu p24)
   let p32:=fun hu=>k130 hu p31
   let p33:=fun hu=>k260 p29 hu
   let p34:=nn (fun hu=>k425 hu p32 p33 p21 p22 p23 p25 p27 a2)
   let p35:=fun hu=>k263 hu p34
   let p36:=nn (fun hu=>k6 p2 p35 hu)
   let p37:=fun hu=>k326 p36 hu
   let p38:=nn (fun hu=>k28 hu p1 p37)
   let p39:=fun hu=>k213 p38 hu
   let p40:=fun hu=>k391 hu p39 p25
   let p41:=fun hu=>k174 hu p31
   let p42:=nn (fun hu=>k34 p40 p41 hu)
   let p43:=fun hu=>k271 hu p42
   let p44:=nn (fun hu=>k10 hu p0 p43)
   let p45:=fun hu=>k293 p29 hu
   let p46:=fun hu=>k285 hu p34
   let p47:=nn (fun hu=>k36 hu p46 p28)
   let p48:=fun hu=>k117 p47 hu
   let p49:=fun hu=>k100 hu p34
   let p50:=nn (fun hu=>k69 p33 p49 hu)
   let p51:=fun hu=>k311 p50 hu
   let p52:=nn (fun hu=>k72 p48 hu p51)
   let p53:=fun hu=>k107 p52 hu
   let p54:=nn (fun hu=>k75 p45 p53 hu)
   let p55:=fun hu=>k229 p54 hu
   let p56:=nn (fun hu=>k83 hu p32 p55)
   k112 p44 p56
  have k427:c 24 = 1 → c 47 ≠ 2 → c 0 ≠ 0 → c 13 ≠ 1 → c 26 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k353 a0 hu
   let p1:=nn (fun hu=>k85 hu p0 a1)
   let p2:=fun hu=>k179 p1 hu
   let p3:=nn (fun hu=>k95 p2 hu a5)
   let p4:=fun hu=>k268 hu p3
   let p5:=fun hu=>k198 a0 hu
   let p6:=nn (fun hu=>k45 hu p5 a4)
   let p7:=fun hu=>k281 hu p6
   let p8:=nn (fun hu=>k20 p7 a3 hu)
   let p9:=fun hu=>k345 hu p8
   k2 a2 p4 p9
  have k428:c 47 = 0 → c 0 ≠ 0 → c 13 ≠ 1 → c 26 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k179 a0 hu
   let p1:=nn (fun hu=>k95 p0 hu a4)
   let p2:=fun hu=>k268 hu p1
   let p3:=nn (fun hu=>k2 a1 p2 hu)
   let p4:=fun hu=>k345 p3 hu
   let p5:=nn (fun hu=>k20 hu a2 p4)
   let p6:=fun hu=>k281 p5 hu
   let p7:=fun hu=>k159 hu a0
   let p8:=fun hu=>k125 p3 hu
   let p9:=nn (fun hu=>k27 p7 hu p8)
   let p10:=fun hu=>k154 p9 hu
   k45 p6 p10 a3
  have k429:c 47 ≠ 2 → c 46 ≠ 2 → c 49 ≠ 0 → c 0 ≠ 0 → c 13 ≠ 1 → c 24 ≠ 0 → c 26 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k427 hu a0 a3 a4 a6 a7
   let p2:=nn (fun hu=>k40 a5 p1 hu)
   let p3:=fun hu=>k266 hu p2
   let p4:=nn (fun hu=>k10 hu p0 p3)
   let p5:=fun hu=>k112 p4 hu
   let p6:=nn (fun hu=>k83 p5 hu a1)
   let p7:=fun hu=>k391 hu a5 a0
   let p8:=fun hu=>k428 hu a3 a4 a6 a7
   let p9:=nn (fun hu=>k85 p8 hu a0)
   let p10:=fun hu=>k208 hu p9
   let p11:=nn (fun hu=>k34 p7 p10 hu)
   let p12:=fun hu=>k175 p11 hu
   let p13:=nn (fun hu=>k91 a2 hu p12)
   k130 p6 p13
  have k430:c 47 = 2 → c 0 ≠ 0 → c 13 ≠ 1 → c 24 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k354 hu a0
   let p1:=nn (fun hu=>k40 a3 hu p0)
   let p2:=fun hu=>k198 p1 hu
   let p3:=nn (fun hu=>k45 hu p2 a4)
   let p4:=fun hu=>k153 hu p3
   let p5:=fun hu=>k161 hu a0
   let p6:=nn (fun hu=>k27 p4 hu p5)
   let p7:=fun hu=>k124 hu p6
   let p8:=fun hu=>k281 hu p3
   let p9:=nn (fun hu=>k20 p8 a2 hu)
   let p10:=fun hu=>k345 hu p9
   k2 a1 p7 p10
  have k431:c 25 ≠ 0 → c 1 ≠ 2 → c 49 = 0 → c 31 ≠ 1 → c 49 ≠ 2 → c 37 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k415 a2 a0 hu a3 a1)
   let p1:=fun hu=>k411 hu a0 a3 a5 a1 a4
   let p2:=nn (fun hu=>k69 p1 a6 hu)
   k262 p0 p2
  have k432:c 49 = 0 → c 31 ≠ 1 → c 45 ≠ 1 → c 49 ≠ 2 → c 0 ≠ 0 → c 48 = 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k320 hu a0
   let p1:=fun hu=>k421 a5 p0 hu
   let p2:=fun hu=>k379 hu
   let p3:=fun hu=>k263 hu a5
   let p4:=nn (fun hu=>k6 p2 p3 hu)
   let p5:=fun hu=>k141 p4 hu
   let p6:=fun hu=>k100 hu a5
   let p7:=nn (fun hu=>k431 hu p1 a0 a1 a3 p5 p6)
   let p8:=fun hu=>k42 p7 hu
   let p9:=fun hu=>k221 p7 hu
   let p10:=fun hu=>k395 hu p1 p8 p9 a6
   let p11:=nn (fun hu=>k2 a4 p10 hu)
   let p12:=nn (fun hu=>k80 p9 a2 hu)
   k193 p11 p12
  have k433:c 3 ≠ 0 → c 31 ≠ 1 → c 45 ≠ 1 → c 49 ≠ 2 → c 0 ≠ 0 → c 48 = 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k421 a5 a0 hu
   let p1:=fun hu=>k100 hu a5
   let p2:=fun hu=>k432 hu a1 a2 a3 a4 a5 a6
   let p3:=nn (fun hu=>k91 p2 hu a3)
   let p4:=fun hu=>k321 hu p3
   let p5:=nn (fun hu=>k7 a0 p4 hu)
   let p6:=fun hu=>k262 p5 hu
   let p7:=nn (fun hu=>k69 hu p1 p6)
   let p8:=fun hu=>k379 hu
   let p9:=fun hu=>k263 hu a5
   let p10:=nn (fun hu=>k6 p8 p9 hu)
   let p11:=fun hu=>k141 p10 hu
   let p12:=nn (fun hu=>k411 p7 hu a1 p11 p0 a3)
   let p13:=fun hu=>k42 p12 hu
   let p14:=fun hu=>k221 p12 hu
   let p15:=fun hu=>k395 hu p0 p13 p14 a6
   let p16:=nn (fun hu=>k2 a4 p15 hu)
   let p17:=nn (fun hu=>k80 p14 a2 hu)
   k193 p16 p17
  have k434:c 48 = 1 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k285 hu a0
   let p1:=fun hu=>k360 hu a2
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k117 p2 hu
   let p4:=fun hu=>k372 hu p2
   let p5:=fun hu=>k379 hu
   let p6:=fun hu=>k263 hu a0
   let p7:=nn (fun hu=>k6 p5 p6 hu)
   let p8:=fun hu=>k88 hu a0
   let p9:=nn (fun hu=>k398 p7 hu p8)
   let p10:=fun hu=>k190 hu p9
   let p11:=nn (fun hu=>k12 p4 hu p10)
   let p12:=fun hu=>k279 hu p11
   let p13:=fun hu=>k187 hu a2
   let p14:=nn (fun hu=>k9 hu p12 p13)
   let p15:=fun hu=>k164 hu p14
   let p16:=fun hu=>k258 p11 hu
   let p17:=fun hu=>k329 hu p9
   let p18:=fun hu=>k426 hu a1 a2
   let p19:=fun hu=>k428 hu p15 p16 p17 p18
   let p20:=fun hu=>k378 hu
   let p21:=fun hu=>k326 p7 hu
   let p22:=nn (fun hu=>k28 hu p20 p21)
   let p23:=fun hu=>k213 p22 hu
   let p24:=fun hu=>k430 hu p15 p16 p23 p17
   let p25:=nn (fun hu=>k85 p19 hu p24)
   let p26:=fun hu=>k180 p25 hu
   let p27:=nn (fun hu=>k95 hu p26 p18)
   let p28:=fun hu=>k210 hu p27
   let p29:=fun hu=>k391 hu p23 p24
   let p30:=fun hu=>k208 hu p25
   let p31:=nn (fun hu=>k34 p29 p30 hu)
   let p32:=fun hu=>k335 p31 hu
   let p33:=nn (fun hu=>k60 p28 hu p32)
   let p34:=fun hu=>k244 hu p33
   let p35:=fun hu=>k115 p33 hu
   let p36:=fun hu=>k175 p31 hu
   let p37:=fun hu=>k217 hu a1
   let p38:=nn (fun hu=>k433 hu p34 p35 p36 p15 a0 p37)
   let p39:=fun hu=>k260 p38 hu
   let p40:=fun hu=>k100 hu a0
   let p41:=nn (fun hu=>k69 p39 p40 hu)
   let p42:=fun hu=>k311 p41 hu
   let p43:=nn (fun hu=>k72 p3 hu p42)
   let p44:=fun hu=>k293 p38 hu
   let p45:=fun hu=>k432 hu p34 p35 p36 p15 a0 p37
   let p46:=nn (fun hu=>k429 p24 hu p45 p15 p16 p23 p17 p18)
   let p47:=fun hu=>k229 hu p46
   let p48:=nn (fun hu=>k75 p44 hu p47)
   k107 p43 p48
  have k435:c 17 ≠ 1 → c 0 = 2 → c 22 = 2 → c 46 ≠ 1 → c 40 ≠ 0 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k35 hu a2
   let p1:=fun hu=>k434 hu a5 a6
   let p2:=fun hu=>k125 a1 hu
   let p3:=nn (fun hu=>k27 hu a0 p2)
   let p4:=fun hu=>k153 p3 hu
   let p5:=fun hu=>k209 a2 hu
   let p6:=fun hu=>k403 hu a0 p0 p5
   let p7:=nn (fun hu=>k45 p4 hu p6)
   let p8:=fun hu=>k282 hu p7
   let p9:=fun hu=>k360 hu a6
   let p10:=nn (fun hu=>k423 p0 p1 hu p8 a0 p5 p9)
   let p11:=fun hu=>k345 a1 hu
   let p12:=nn (fun hu=>k20 hu p8 p11)
   k257 p10 p12
  have k436:c 0 = 2 → c 22 = 2 → c 49 = 1 → c 3 = 0 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k130 hu a2
   let p1:=fun hu=>k260 a3 hu
   let p2:=nn (fun hu=>k435 hu a0 a1 p0 p1 a4 a5)
   let p3:=fun hu=>k160 p2 hu
   let p4:=fun hu=>k209 a1 hu
   let p5:=nn (fun hu=>k85 hu p3 p4)
   let p6:=fun hu=>k179 p5 hu
   let p7:=fun hu=>k269 a0 hu
   let p8:=nn (fun hu=>k95 p6 hu p7)
   let p9:=fun hu=>k211 hu p8
   let p10:=fun hu=>k335 a1 hu
   let p11:=nn (fun hu=>k60 hu p9 p10)
   let p12:=fun hu=>k114 p11 hu
   let p13:=fun hu=>k193 a0 hu
   let p14:=nn (fun hu=>k80 p12 hu p13)
   let p15:=fun hu=>k222 hu p14
   let p16:=fun hu=>k243 hu p11
   let p17:=fun hu=>k253 hu a2
   let p18:=nn (fun hu=>k54 p16 p17 hu)
   let p19:=fun hu=>k178 hu p18
   let p20:=nn (fun hu=>k41 hu p15 p19)
   let p21:=fun hu=>k323 hu p20
   let p22:=fun hu=>k342 a0 hu
   let p23:=nn (fun hu=>k29 p21 hu p22)
   let p24:=fun hu=>k103 p23 hu
   let p25:=fun hu=>k300 hu p20
   let p26:=fun hu=>k126 a3 hu
   let p27:=fun hu=>k417 hu p26 p12 p17 p10
   let p28:=nn (fun hu=>k4 p25 p27 hu)
   let p29:=fun hu=>k248 p28 hu
   let p30:=nn (fun hu=>k50 hu p24 p29)
   let p31:=fun hu=>k167 hu p30
   let p32:=fun hu=>k377 hu
   let p33:=fun hu=>k337 p28 hu
   let p34:=nn (fun hu=>k57 p32 hu p33)
   let p35:=fun hu=>k338 hu p34
   let p36:=fun hu=>k348 hu a4
   k18 p31 p35 p36
  have k437:c 22 = 2 → c 49 = 1 → c 3 = 0 → c 0 ≠ 0 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k35 hu a0
   let p1:=fun hu=>k434 hu a4 a5
   let p2:=fun hu=>k436 hu a0 a1 a2 a4 a5
   let p3:=nn (fun hu=>k2 a3 hu p2)
   let p4:=fun hu=>k344 p3 hu
   let p5:=fun hu=>k124 p3 hu
   let p6:=fun hu=>k209 a0 hu
   let p7:=fun hu=>k360 hu a5
   let p8:=nn (fun hu=>k423 p0 p1 hu p4 p5 p6 p7)
   let p9:=fun hu=>k376 hu
   let p10:=fun hu=>k271 hu a0
   let p11:=nn (fun hu=>k10 hu p9 p10)
   let p12:=fun hu=>k187 hu a5
   let p13:=nn (fun hu=>k406 p3 p11 hu p6 p12)
   k13 p8 p13
  have k438:c 41 = 1 → c 40 ≠ 0 → c 48 ≠ 1 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 hu a0
   let p1:=nn (fun hu=>k36 hu p0 a3)
   let p2:=fun hu=>k284 p1 hu
   let p3:=fun hu=>k310 hu a0
   let p4:=nn (fun hu=>k69 a1 p3 hu)
   let p5:=fun hu=>k101 p4 hu
   k87 p2 a2 p5
  have k439:c 3 = 0 → c 0 ≠ 0 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k293 a0 hu
   let p2:=fun hu=>k260 a0 hu
   let p3:=fun hu=>k434 hu a2 a3
   let p4:=fun hu=>k360 hu a3
   let p5:=fun hu=>k438 hu p2 p3 p4
   let p6:=fun hu=>k226 hu a2
   let p7:=fun hu=>k382 hu p6
   let p8:=fun hu=>k149 hu a3
   let p9:=fun hu=>k385 hu p5 p7 p8
   let p10:=nn (fun hu=>k75 p1 hu p9)
   let p11:=nn (fun hu=>k386 p10 hu p7)
   let p12:=fun hu=>k113 hu p11
   let p13:=nn (fun hu=>k10 hu p0 p12)
   let p14:=fun hu=>k270 p13 hu
   let p15:=fun hu=>k320 a0 hu
   let p16:=fun hu=>k131 p11 hu
   let p17:=nn (fun hu=>k91 p15 hu p16)
   let p18:=fun hu=>k174 hu p17
   let p19:=fun hu=>k437 hu p17 a0 a1 a2 a3
   k34 p14 p18 p19
  have k440:c 49 = 1 → c 22 ≠ 2 → c 43 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k34 hu p0 a1)
   let p2:=fun hu=>k270 hu p1
   let p3:=fun hu=>k376 hu
   let p4:=fun hu=>k130 hu a0
   let p5:=nn (fun hu=>k405 hu p4 a2 a3)
   let p6:=fun hu=>k113 hu p5
   k10 p2 p3 p6
  have k441:c 1 = 2 → c 28 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k50 hu a1 p0)
   let p2:=fun hu=>k167 hu p1
   let p3:=fun hu=>k377 hu
   let p4:=fun hu=>k337 a0 hu
   let p5:=nn (fun hu=>k57 p3 hu p4)
   let p6:=fun hu=>k338 hu p5
   k18 p2 p6 a2
  have k442:c 1 = 1 → c 37 ≠ 1 → c 40 ≠ 2 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k336 a0 hu
   let p2:=nn (fun hu=>k57 p0 p1 hu)
   let p3:=fun hu=>k157 a0 hu
   let p4:=fun hu=>k399 hu a2 a3 p3
   let p5:=nn (fun hu=>k64 p4 a1 hu)
   k251 p2 p5
  have k443:c 1 = 0 → c 45 ≠ 2 → c 35 ≠ 1 → c 31 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=nn (fun hu=>k22 p0 hu a4)
   let p2:=fun hu=>k110 p1 hu
   let p3:=nn (fun hu=>k54 a3 p2 hu)
   let p4:=fun hu=>k245 p3 hu
   let p5:=nn (fun hu=>k60 hu a2 p4)
   let p6:=fun hu=>k114 p5 hu
   let p7:=fun hu=>k300 a0 hu
   let p8:=fun hu=>k178 hu p3
   let p9:=nn (fun hu=>k41 p7 hu p8)
   let p10:=fun hu=>k222 p9 hu
   k80 p6 p10 a1
  have k444:c 0 = 2 → c 1 ≠ 1 → c 35 ≠ 1 → c 31 ≠ 0 → c 15 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=fun hu=>k443 hu p0 a2 a3 a4
   let p2:=nn (fun hu=>k4 p1 a1 hu)
   let p3:=nn (fun hu=>k441 p2 hu a5)
   let p4:=fun hu=>k103 hu p3
   let p5:=fun hu=>k342 a0 hu
   let p6:=nn (fun hu=>k29 hu p4 p5)
   let p7:=fun hu=>k323 p6 hu
   let p8:=fun hu=>k302 p2 hu
   let p9:=nn (fun hu=>k41 p7 hu p8)
   let p10:=fun hu=>k222 p9 hu
   let p11:=nn (fun hu=>k80 hu p10 p0)
   let p12:=fun hu=>k114 hu p11
   let p13:=fun hu=>k177 p9 hu
   let p14:=nn (fun hu=>k54 a3 p13 hu)
   let p15:=fun hu=>k245 p14 hu
   k60 p12 a2 p15
  have k445:c 40 ≠ 2 → c 49 ≠ 1 → c 22 ≠ 2 → c 40 ≠ 0 → c 3 ≠ 0 → c 0 ≠ 0 → c 50 ≠ 2 → c 21 ≠ 0 → c 12 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k69 a3 hu a0)
   let p1:=fun hu=>k219 hu p0
   let p2:=fun hu=>k442 hu p1 a0 a4
   let p3:=fun hu=>k389 p0 hu a7 a9
   let p4:=nn (fun hu=>k91 hu a1 p3)
   let p5:=fun hu=>k173 hu p4
   let p6:=nn (fun hu=>k34 p5 hu a2)
   let p7:=fun hu=>k334 p6 hu
   let p8:=fun hu=>k252 hu p4
   let p9:=fun hu=>k261 hu p0
   let p10:=nn (fun hu=>k7 a4 p9 hu)
   let p11:=fun hu=>k128 p10 hu
   let p12:=fun hu=>k444 hu p2 p7 p8 p11 a8
   let p13:=nn (fun hu=>k2 a5 hu p12)
   let p14:=fun hu=>k192 p13 hu
   let p15:=fun hu=>k268 p13 hu
   let p16:=nn (fun hu=>k95 hu p15 a6)
   let p17:=fun hu=>k210 hu p16
   let p18:=nn (fun hu=>k60 p17 p7 hu)
   let p19:=fun hu=>k116 p18 hu
   let p20:=nn (fun hu=>k80 hu p14 p19)
   let p21:=fun hu=>k221 hu p20
   let p22:=fun hu=>k245 hu p18
   let p23:=nn (fun hu=>k54 p8 hu p22)
   let p24:=fun hu=>k177 hu p23
   let p25:=fun hu=>k443 hu p19 p7 p8 p11
   let p26:=nn (fun hu=>k4 p25 p2 hu)
   let p27:=fun hu=>k302 p26 hu
   k41 p21 p24 p27
  have k446:c 40 = 2 → c 41 ≠ 1 → c 3 ≠ 0 → c 21 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k262 hu a0
   let p1:=nn (fun hu=>k7 a2 hu p0)
   let p2:=fun hu=>k311 a0 hu
   let p3:=nn (fun hu=>k394 a1 p2 hu a3 a4)
   k294 p1 p3
  have k447:c 22 ≠ 2 → c 40 ≠ 2 → c 43 ≠ 2 → c 40 ≠ 0 → c 3 ≠ 0 → c 0 ≠ 0 → c 50 ≠ 2 → c 21 ≠ 0 → c 12 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k440 hu a0 a2 a7
   k445 a1 p0 a0 a3 a4 a5 a6 a7 a8 a9
  have k448:c 41 ≠ 2 → c 40 ≠ 0 → c 0 ≠ 0 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k434 hu a3 a4
   let p2:=fun hu=>k360 hu a4
   let p3:=fun hu=>k438 hu a1 p1 p2
   let p4:=fun hu=>k439 hu a2 a3 a4
   let p5:=fun hu=>k226 hu a3
   let p6:=fun hu=>k382 hu p5
   let p7:=fun hu=>k149 hu a4
   let p8:=fun hu=>k446 hu p3 p4 p6 p7
   let p9:=fun hu=>k385 hu p3 p6 p7
   let p10:=fun hu=>k426 hu a3 a4
   let p11:=fun hu=>k348 hu a3
   let p12:=nn (fun hu=>k447 hu p8 p9 a1 p4 a2 p10 p6 p11 p7)
   let p13:=fun hu=>k271 hu p12
   let p14:=nn (fun hu=>k10 hu p0 p13)
   let p15:=nn (fun hu=>k72 hu p3 a0)
   let p16:=fun hu=>k117 hu p15
   let p17:=nn (fun hu=>k36 p16 hu p2)
   let p18:=fun hu=>k373 hu p17
   let p19:=fun hu=>k209 p12 hu
   let p20:=fun hu=>k187 hu a4
   let p21:=fun hu=>k406 hu p14 p18 p19 p20
   let p22:=nn (fun hu=>k2 a2 p21 hu)
   let p23:=nn (fun hu=>k69 a1 hu p8)
   let p24:=fun hu=>k219 hu p23
   let p25:=fun hu=>k442 hu p24 p8 p4
   let p26:=nn (fun hu=>k394 p3 a0 hu p6 p7)
   let p27:=fun hu=>k228 p26 hu
   let p28:=nn (fun hu=>k435 hu p22 p12 p27 a1 a3 a4)
   let p29:=fun hu=>k160 p28 hu
   let p30:=nn (fun hu=>k85 hu p29 p19)
   let p31:=fun hu=>k179 p30 hu
   let p32:=nn (fun hu=>k95 p31 hu p10)
   let p33:=fun hu=>k211 hu p32
   let p34:=fun hu=>k261 hu p23
   let p35:=nn (fun hu=>k7 p4 p34 hu)
   let p36:=fun hu=>k128 p35 hu
   let p37:=nn (fun hu=>k444 p22 p25 p33 hu p36 p11)
   let p38:=fun hu=>k335 p12 hu
   let p39:=nn (fun hu=>k60 hu p33 p38)
   k243 p37 p39
  have k449:c 0 = 2 → c 46 ≠ 1 → c 22 = 2 → c 15 ≠ 2 → c 1 ≠ 1 → c 40 ≠ 0 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k435 hu a0 a2 a1 a5 a6 a7)
   let p1:=fun hu=>k160 p0 hu
   let p2:=fun hu=>k209 a2 hu
   let p3:=nn (fun hu=>k85 hu p1 p2)
   let p4:=fun hu=>k179 p3 hu
   let p5:=fun hu=>k269 a0 hu
   let p6:=nn (fun hu=>k95 p4 hu p5)
   let p7:=fun hu=>k211 hu p6
   let p8:=fun hu=>k348 hu a6
   let p9:=nn (fun hu=>k444 a0 a4 p7 hu a3 p8)
   let p10:=fun hu=>k335 a2 hu
   let p11:=nn (fun hu=>k60 hu p7 p10)
   k243 p9 p11
  have k450:c 46 ≠ 1 → c 40 ≠ 0 → c 0 ≠ 0 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k434 hu a3 a4
   let p1:=fun hu=>k360 hu a4
   let p2:=fun hu=>k438 hu a1 p0 p1
   let p3:=fun hu=>k439 hu a2 a3 a4
   let p4:=fun hu=>k226 hu a3
   let p5:=fun hu=>k382 hu p4
   let p6:=fun hu=>k149 hu a4
   let p7:=fun hu=>k446 hu p2 p3 p5 p6
   let p8:=nn (fun hu=>k448 hu a1 a2 a3 a4)
   let p9:=fun hu=>k108 p8 hu
   let p10:=fun hu=>k426 hu a3 a4
   let p11:=fun hu=>k348 hu a3
   let p12:=nn (fun hu=>k447 hu p7 p9 a1 p3 a2 p10 p5 p11 p6)
   let p13:=fun hu=>k35 hu p12
   let p14:=nn (fun hu=>k69 a1 hu p7)
   let p15:=fun hu=>k261 hu p14
   let p16:=nn (fun hu=>k7 p3 p15 hu)
   let p17:=fun hu=>k128 p16 hu
   let p18:=fun hu=>k219 hu p14
   let p19:=fun hu=>k442 hu p18 p7 p3
   let p20:=fun hu=>k449 hu a0 p12 p17 p19 a1 a3 a4
   let p21:=nn (fun hu=>k2 a2 hu p20)
   let p22:=fun hu=>k344 p21 hu
   let p23:=fun hu=>k124 p21 hu
   let p24:=fun hu=>k209 p12 hu
   let p25:=nn (fun hu=>k423 p13 p0 hu p22 p23 p24 p1)
   let p26:=fun hu=>k376 hu
   let p27:=nn (fun hu=>k405 hu a0 p9 p5)
   let p28:=fun hu=>k113 hu p27
   let p29:=nn (fun hu=>k10 hu p26 p28)
   let p30:=fun hu=>k187 hu a4
   let p31:=nn (fun hu=>k406 p21 p29 hu p24 p30)
   k13 p25 p31
  have k451:c 0 = 1 → c 22 = 2 → c 48 ≠ 1 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=fun hu=>k187 hu a3
   let p2:=nn (fun hu=>k9 hu p0 p1)
   let p3:=fun hu=>k35 hu a1
   let p4:=fun hu=>k344 a0 hu
   let p5:=fun hu=>k124 a0 hu
   let p6:=fun hu=>k209 a1 hu
   let p7:=fun hu=>k360 hu a3
   let p8:=nn (fun hu=>k423 p3 a2 hu p4 p5 p6 p7)
   k278 p2 p8
  have k452:c 40 ≠ 0 → c 0 ≠ 0 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k434 hu a2 a3
   let p1:=fun hu=>k360 hu a3
   let p2:=fun hu=>k438 hu a0 p0 p1
   let p3:=fun hu=>k439 hu a1 a2 a3
   let p4:=fun hu=>k226 hu a2
   let p5:=fun hu=>k382 hu p4
   let p6:=fun hu=>k149 hu a3
   let p7:=fun hu=>k446 hu p2 p3 p5 p6
   let p8:=nn (fun hu=>k450 hu a0 a1 a2 a3)
   let p9:=fun hu=>k130 p8 hu
   let p10:=fun hu=>k426 hu a2 a3
   let p11:=fun hu=>k348 hu a2
   let p12:=nn (fun hu=>k445 p7 p9 hu a0 p3 a1 p10 p5 p11 p6)
   let p13:=fun hu=>k35 hu p12
   let p14:=fun hu=>k451 hu p12 p0 a3
   let p15:=nn (fun hu=>k2 a1 p14 hu)
   let p16:=nn (fun hu=>k69 a0 hu p7)
   let p17:=fun hu=>k219 hu p16
   let p18:=fun hu=>k442 hu p17 p7 p3
   let p19:=fun hu=>k389 p16 hu p5 p6
   let p20:=nn (fun hu=>k91 hu p9 p19)
   let p21:=fun hu=>k252 hu p20
   let p22:=fun hu=>k261 hu p16
   let p23:=nn (fun hu=>k7 p3 p22 hu)
   let p24:=fun hu=>k128 p23 hu
   let p25:=nn (fun hu=>k444 p15 p18 hu p21 p24 p11)
   let p26:=fun hu=>k211 p25 hu
   let p27:=nn (fun hu=>k95 hu p26 p10)
   let p28:=fun hu=>k179 hu p27
   let p29:=fun hu=>k209 p12 hu
   let p30:=nn (fun hu=>k85 p28 hu p29)
   let p31:=fun hu=>k160 hu p30
   let p32:=fun hu=>k125 p15 hu
   let p33:=nn (fun hu=>k27 hu p31 p32)
   let p34:=fun hu=>k153 p33 hu
   let p35:=fun hu=>k403 hu p31 p13 p29
   let p36:=nn (fun hu=>k45 p34 hu p35)
   let p37:=fun hu=>k282 hu p36
   let p38:=nn (fun hu=>k423 p13 p0 hu p37 p31 p29 p1)
   let p39:=fun hu=>k345 p15 hu
   let p40:=nn (fun hu=>k20 hu p37 p39)
   k257 p38 p40
  have k453:c 17 ≠ 1 → c 17 ≠ 2 → c 6 = 0 → c 47 ≠ 2 → c 22 ≠ 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k27 hu a0 a1)
   let p1:=fun hu=>k153 p0 hu
   let p2:=fun hu=>k403 hu a0 a4 a3
   let p3:=nn (fun hu=>k45 p1 hu p2)
   let p4:=fun hu=>k265 a2 hu
   let p5:=fun hu=>k409 hu p2 p4
   let p6:=nn (fun hu=>k77 p5 hu a5)
   k328 p3 p6
  have k454:c 22 = 2 → c 0 ≠ 0 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k434 hu a2 a3
   let p1:=fun hu=>k451 hu a0 p0 a3
   let p2:=nn (fun hu=>k2 a1 p1 hu)
   let p3:=fun hu=>k379 hu
   let p4:=nn (fun hu=>k452 hu a1 a2 a3)
   let p5:=fun hu=>k99 p4 hu
   let p6:=nn (fun hu=>k87 p5 p0 hu)
   let p7:=fun hu=>k264 hu p6
   let p8:=nn (fun hu=>k6 p3 hu p7)
   let p9:=fun hu=>k140 p8 hu
   let p10:=fun hu=>k70 p4 hu
   let p11:=fun hu=>k439 hu a1 a2 a3
   let p12:=fun hu=>k442 hu p9 p10 p11
   let p13:=fun hu=>k125 p2 hu
   let p14:=fun hu=>k376 hu
   let p15:=fun hu=>k271 hu a0
   let p16:=nn (fun hu=>k10 hu p14 p15)
   let p17:=fun hu=>k209 a0 hu
   let p18:=fun hu=>k35 hu a0
   let p19:=fun hu=>k274 hu p6
   let p20:=nn (fun hu=>k453 hu p13 p16 p17 p18 p19)
   let p21:=fun hu=>k160 p20 hu
   let p22:=nn (fun hu=>k85 hu p21 p17)
   let p23:=fun hu=>k179 p22 hu
   let p24:=fun hu=>k426 hu a2 a3
   let p25:=nn (fun hu=>k95 p23 hu p24)
   let p26:=fun hu=>k211 hu p25
   let p27:=fun hu=>k218 hu p4
   let p28:=nn (fun hu=>k64 p27 p9 hu)
   let p29:=fun hu=>k144 hu p28
   let p30:=fun hu=>k348 hu a2
   let p31:=nn (fun hu=>k444 p2 p12 p26 hu p29 p30)
   let p32:=fun hu=>k335 a0 hu
   let p33:=nn (fun hu=>k60 hu p26 p32)
   k243 p31 p33
  have k455:c 3 = 2 → c 49 ≠ 0 → c 22 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k295 a0 hu
   let p1:=fun hu=>k440 hu a2 p0 a3
   let p2:=fun hu=>k322 a0 hu
   k91 a1 p1 p2
  have k456:c 49 ≠ 0 → c 0 = 2 → c 22 ≠ 2 → c 37 ≠ 1 → c 40 = 0 → c 3 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k226 hu a6
   let p1:=fun hu=>k382 hu p0
   let p2:=fun hu=>k455 hu a0 a2 p1
   let p3:=nn (fun hu=>k381 a4 hu a3 p2)
   let p4:=fun hu=>k109 p3 hu
   let p5:=nn (fun hu=>k7 a5 hu p2)
   let p6:=fun hu=>k321 p5 hu
   let p7:=nn (fun hu=>k91 a0 p6 hu)
   let p8:=fun hu=>k254 hu p7
   let p9:=nn (fun hu=>k54 p4 hu p8)
   let p10:=fun hu=>k70 a4 hu
   let p11:=fun hu=>k442 hu a3 p10 a5
   let p12:=fun hu=>k218 hu a4
   let p13:=nn (fun hu=>k64 p12 a3 hu)
   let p14:=fun hu=>k144 hu p13
   let p15:=fun hu=>k348 hu a6
   let p16:=nn (fun hu=>k444 a1 p11 hu p4 p14 p15)
   k244 p9 p16
  have k457:c 0 = 2 → c 22 ≠ 2 → c 37 ≠ 1 → c 40 = 0 → c 3 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k456 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k173 hu p0
   let p2:=nn (fun hu=>k34 p1 hu a1)
   let p3:=fun hu=>k70 a3 hu
   let p4:=fun hu=>k442 hu a2 p3 a4
   let p5:=fun hu=>k252 hu p0
   let p6:=fun hu=>k218 hu a3
   let p7:=nn (fun hu=>k64 p6 a2 hu)
   let p8:=fun hu=>k144 hu p7
   let p9:=fun hu=>k348 hu a5
   let p10:=nn (fun hu=>k444 a0 p4 hu p5 p8 p9)
   k334 p2 p10
  have k458:c 31 ≠ 0 → c 25 ≠ 0 → c 31 ≠ 2 → c 45 ≠ 2 → c 35 ≠ 1 → c 15 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k443 hu a3 a4 a0 a5
   let p1:=nn (fun hu=>k4 p0 a6 hu)
   let p2:=nn (fun hu=>k54 a0 hu a2)
   let p3:=fun hu=>k177 hu p2
   let p4:=nn (fun hu=>k41 a1 p3 hu)
   k302 p1 p4
  have k459:c 31 = 0 → c 22 ≠ 2 → c 37 ≠ 1 → c 40 = 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k109 hu a0
   let p1:=nn (fun hu=>k381 a3 p0 a2 hu)
   let p2:=fun hu=>k252 a0 hu
   k455 p1 p2 a1 a4
  have k460:c 49 ≠ 0 → c 35 ≠ 0 → c 45 ≠ 1 → c 22 ≠ 2 → c 37 ≠ 1 → c 40 = 0 → c 3 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k459 hu a3 a4 a5 a7
   let p1:=fun hu=>k455 hu a0 a3 a7
   let p2:=nn (fun hu=>k7 a6 hu p1)
   let p3:=fun hu=>k321 p2 hu
   let p4:=nn (fun hu=>k91 a0 p3 hu)
   let p5:=fun hu=>k254 hu p4
   let p6:=nn (fun hu=>k54 p0 hu p5)
   let p7:=fun hu=>k177 hu p6
   let p8:=nn (fun hu=>k381 a5 hu a4 p1)
   let p9:=fun hu=>k156 hu p8
   let p10:=fun hu=>k70 a5 hu
   let p11:=fun hu=>k442 hu a4 p10 a6
   let p12:=nn (fun hu=>k4 p9 p11 hu)
   let p13:=fun hu=>k302 p12 hu
   let p14:=nn (fun hu=>k41 hu p7 p13)
   let p15:=fun hu=>k221 p14 hu
   let p16:=fun hu=>k244 p6 hu
   let p17:=nn (fun hu=>k60 a1 p16 hu)
   let p18:=fun hu=>k116 p17 hu
   k80 p15 a2 p18
  have k461:c 0 ≠ 0 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k454 hu a0 a1 a2
   let p1:=fun hu=>k379 hu
   let p2:=nn (fun hu=>k452 hu a0 a1 a2)
   let p3:=fun hu=>k99 p2 hu
   let p4:=fun hu=>k434 hu a1 a2
   let p5:=nn (fun hu=>k87 p3 p4 hu)
   let p6:=fun hu=>k264 hu p5
   let p7:=nn (fun hu=>k6 p1 hu p6)
   let p8:=fun hu=>k140 p7 hu
   let p9:=fun hu=>k226 hu a1
   let p10:=fun hu=>k382 hu p9
   let p11:=fun hu=>k459 hu p0 p8 p2 p10
   let p12:=fun hu=>k439 hu a0 a1 a2
   let p13:=fun hu=>k457 hu p0 p8 p2 p12 a1
   let p14:=nn (fun hu=>k2 a0 hu p13)
   let p15:=fun hu=>k268 p14 hu
   let p16:=fun hu=>k426 hu a1 a2
   let p17:=nn (fun hu=>k95 hu p15 p16)
   let p18:=fun hu=>k210 hu p17
   let p19:=fun hu=>k192 p14 hu
   let p20:=nn (fun hu=>k460 hu p18 p19 p0 p8 p2 p12 p10)
   let p21:=fun hu=>k173 hu p20
   let p22:=nn (fun hu=>k34 p21 hu p0)
   let p23:=fun hu=>k334 p22 hu
   let p24:=nn (fun hu=>k60 p18 p23 hu)
   let p25:=fun hu=>k245 hu p24
   let p26:=fun hu=>k116 p24 hu
   let p27:=fun hu=>k218 hu p2
   let p28:=nn (fun hu=>k64 p27 p8 hu)
   let p29:=fun hu=>k144 hu p28
   let p30:=fun hu=>k70 p2 hu
   let p31:=fun hu=>k442 hu p8 p30 p12
   let p32:=nn (fun hu=>k458 p11 hu p25 p26 p23 p29 p31)
   let p33:=nn (fun hu=>k80 hu p19 p26)
   k221 p32 p33
  have k462:c 49 = 0 → c 37 ≠ 1 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k461 hu a2 a3)
   let p1:=fun hu=>k164 p0 hu
   let p2:=fun hu=>k187 hu a3
   let p3:=nn (fun hu=>k9 p1 hu p2)
   let p4:=fun hu=>k279 p3 hu
   let p5:=fun hu=>k320 hu a0
   let p6:=fun hu=>k226 hu a2
   let p7:=fun hu=>k382 hu p6
   let p8:=fun hu=>k397 hu p4 p5 p7 a3
   let p9:=fun hu=>k442 hu a1 p8 p5
   let p10:=fun hu=>k303 p0 hu
   let p11:=fun hu=>k217 hu a2
   let p12:=nn (fun hu=>k17 p10 hu p11)
   let p13:=fun hu=>k350 p12 hu
   let p14:=fun hu=>k348 hu a2
   let p15:=fun hu=>k441 hu p13 p14
   let p16:=nn (fun hu=>k4 hu p9 p15)
   let p17:=fun hu=>k300 p16 hu
   let p18:=fun hu=>k246 p16 hu
   let p19:=nn (fun hu=>k402 p0 hu p18 p11)
   let p20:=fun hu=>k324 p19 hu
   let p21:=nn (fun hu=>k41 p17 p20 hu)
   let p22:=fun hu=>k223 p21 hu
   let p23:=fun hu=>k267 p0 hu
   let p24:=fun hu=>k426 hu a2 a3
   let p25:=nn (fun hu=>k95 p23 hu p24)
   let p26:=fun hu=>k211 hu p25
   let p27:=fun hu=>k252 hu a0
   let p28:=nn (fun hu=>k443 p16 p22 p26 p27 hu)
   let p29:=fun hu=>k24 hu p28
   let p30:=fun hu=>k399 hu p8 p5 p29
   let p31:=fun hu=>k144 p28 hu
   k64 p30 a1 p31
  have k463:c 31 ≠ 0 → c 1 ≠ 1 → c 37 ≠ 1 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k461 hu a3 a4)
   let p1:=fun hu=>k303 p0 hu
   let p2:=fun hu=>k217 hu a3
   let p3:=nn (fun hu=>k17 p1 hu p2)
   let p4:=fun hu=>k350 p3 hu
   let p5:=fun hu=>k348 hu a3
   let p6:=fun hu=>k441 hu p4 p5
   let p7:=nn (fun hu=>k4 hu a1 p6)
   let p8:=fun hu=>k156 p7 hu
   let p9:=fun hu=>k300 p7 hu
   let p10:=fun hu=>k246 p7 hu
   let p11:=nn (fun hu=>k402 p0 hu p10 p2)
   let p12:=fun hu=>k324 p11 hu
   let p13:=nn (fun hu=>k41 p9 p12 hu)
   let p14:=fun hu=>k223 p13 hu
   let p15:=fun hu=>k267 p0 hu
   let p16:=fun hu=>k426 hu a3 a4
   let p17:=nn (fun hu=>k95 p15 hu p16)
   let p18:=fun hu=>k211 hu p17
   let p19:=nn (fun hu=>k443 p7 p14 p18 a0 hu)
   let p20:=fun hu=>k128 hu p19
   let p21:=fun hu=>k381 hu p8 a2 p20
   let p22:=fun hu=>k462 hu a2 a3 a4
   let p23:=fun hu=>k178 p13 hu
   let p24:=nn (fun hu=>k54 a0 hu p23)
   let p25:=fun hu=>k253 p24 hu
   let p26:=nn (fun hu=>k91 p22 p25 hu)
   let p27:=fun hu=>k226 hu a3
   let p28:=fun hu=>k382 hu p27
   let p29:=fun hu=>k149 hu a4
   let p30:=fun hu=>k389 hu p26 p28 p29
   let p31:=nn (fun hu=>k69 p21 p30 hu)
   let p32:=fun hu=>k434 hu a3 a4
   let p33:=fun hu=>k360 hu a4
   let p34:=fun hu=>k438 hu p21 p32 p33
   let p35:=fun hu=>k131 hu p26
   let p36:=fun hu=>k386 hu p35 p28
   let p37:=nn (fun hu=>k394 p34 hu p36 p28 p29)
   k311 p31 p37
  have k464:c 31 = 0 → c 37 ≠ 1 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k461 hu a2 a3)
   let p2:=fun hu=>k267 p1 hu
   let p3:=fun hu=>k426 hu a2 a3
   let p4:=nn (fun hu=>k95 p2 hu p3)
   let p5:=fun hu=>k211 hu p4
   let p6:=nn (fun hu=>k60 p0 p5 hu)
   let p7:=fun hu=>k335 hu p6
   let p8:=fun hu=>k226 hu a2
   let p9:=fun hu=>k382 hu p8
   let p10:=fun hu=>k459 a0 p7 a1 hu p9
   let p11:=fun hu=>k252 a0 hu
   let p12:=fun hu=>k434 hu a2 a3
   let p13:=fun hu=>k360 hu a3
   let p14:=fun hu=>k438 hu p10 p12 p13
   let p15:=fun hu=>k149 hu a3
   let p16:=fun hu=>k385 hu p14 p9 p15
   let p17:=fun hu=>k440 hu p7 p16 p9
   let p18:=nn (fun hu=>k91 p11 p17 hu)
   let p19:=fun hu=>k389 hu p18 p9 p15
   let p20:=nn (fun hu=>k69 p10 p19 hu)
   let p21:=fun hu=>k131 hu p18
   let p22:=fun hu=>k386 hu p21 p9
   let p23:=nn (fun hu=>k394 p14 hu p22 p9 p15)
   k311 p20 p23
  have k465:c 37 ≠ 1 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k464 hu a0 a1 a2
   let p2:=nn (fun hu=>k463 p1 hu a0 a1 a2)
   let p3:=fun hu=>k336 p2 hu
   let p4:=nn (fun hu=>k57 p0 p3 hu)
   let p5:=fun hu=>k251 p4 hu
   let p6:=nn (fun hu=>k64 hu a0 p5)
   let p7:=fun hu=>k218 p6 hu
   let p8:=fun hu=>k462 hu a0 a1 a2
   let p9:=fun hu=>k142 hu p6
   let p10:=fun hu=>k157 p2 hu
   let p11:=nn (fun hu=>k22 p9 p10 hu)
   let p12:=fun hu=>k111 p11 hu
   let p13:=nn (fun hu=>k54 p1 hu p12)
   let p14:=fun hu=>k253 p13 hu
   let p15:=nn (fun hu=>k91 p8 p14 hu)
   let p16:=fun hu=>k226 hu a1
   let p17:=fun hu=>k382 hu p16
   let p18:=fun hu=>k149 hu a2
   let p19:=fun hu=>k389 hu p15 p17 p18
   let p20:=nn (fun hu=>k69 p7 p19 hu)
   let p21:=fun hu=>k434 hu a1 a2
   let p22:=fun hu=>k360 hu a2
   let p23:=fun hu=>k438 hu p7 p21 p22
   let p24:=fun hu=>k131 hu p15
   let p25:=fun hu=>k386 hu p24 p17
   let p26:=nn (fun hu=>k394 p23 hu p25 p17 p18)
   k311 p20 p26
  have k466:c 51 = 2 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k465 hu a0 a1)
   let p1:=nn (fun hu=>k461 hu a0 a1)
   let p2:=fun hu=>k164 p1 hu
   let p3:=fun hu=>k187 hu a1
   let p4:=nn (fun hu=>k9 p2 hu p3)
   let p5:=fun hu=>k279 p4 hu
   let p6:=fun hu=>k360 hu a1
   let p7:=nn (fun hu=>k401 p0 p5 hu p6)
   let p8:=fun hu=>k226 hu a0
   let p9:=fun hu=>k382 hu p8
   let p10:=nn (fun hu=>k397 p7 p5 hu p9 a1)
   let p11:=fun hu=>k320 p10 hu
   let p12:=fun hu=>k70 hu p7
   let p13:=fun hu=>k434 hu a0 a1
   let p14:=fun hu=>k438 hu p12 p13 p6
   let p15:=fun hu=>k311 p7 hu
   let p16:=fun hu=>k149 hu a1
   let p17:=nn (fun hu=>k394 p14 p15 hu p9 p16)
   let p18:=nn (fun hu=>k386 p17 hu p9)
   let p19:=fun hu=>k131 p18 hu
   let p20:=nn (fun hu=>k91 p11 hu p19)
   let p21:=fun hu=>k253 hu p20
   let p22:=fun hu=>k126 p10 hu
   let p23:=fun hu=>k143 hu p0
   let p24:=nn (fun hu=>k22 p22 p23 hu)
   let p25:=fun hu=>k111 p24 hu
   let p26:=nn (fun hu=>k54 hu p21 p25)
   let p27:=fun hu=>k243 p26 hu
   let p28:=fun hu=>k267 p1 hu
   let p29:=fun hu=>k426 hu a0 a1
   let p30:=nn (fun hu=>k95 p28 hu p29)
   let p31:=fun hu=>k211 hu p30
   let p32:=fun hu=>k385 hu p14 p9 p16
   let p33:=nn (fun hu=>k440 p20 hu p32 p9)
   let p34:=fun hu=>k335 p33 hu
   k60 p27 p31 p34
  have k467:c 0 = 0 → c 35 ≠ 2 → c 38 ≠ 2 → c 9 ≠ 1 → c 31 = 0 → c 37 = 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k109 hu a4
   let p1:=fun hu=>k191 a0 hu
   let p2:=fun hu=>k55 a4 hu
   let p3:=fun hu=>k417 hu p0 p1 p2 a1
   let p4:=fun hu=>k143 hu a5
   let p5:=fun hu=>k65 a5 hu
   let p6:=fun hu=>k393 hu p4 p5
   let p7:=nn (fun hu=>k4 hu p3 p6)
   let p8:=fun hu=>k246 p7 hu
   let p9:=fun hu=>k340 a0 hu
   let p10:=fun hu=>k176 hu a4
   let p11:=fun hu=>k243 a4 hu
   let p12:=nn (fun hu=>k60 p11 hu a1)
   let p13:=fun hu=>k115 p12 hu
   let p14:=nn (fun hu=>k80 p1 p13 hu)
   let p15:=fun hu=>k223 hu p14
   let p16:=nn (fun hu=>k41 p10 hu p15)
   let p17:=fun hu=>k324 hu p16
   let p18:=nn (fun hu=>k29 p9 p17 hu)
   let p19:=fun hu=>k104 p18 hu
   let p20:=nn (fun hu=>k50 p8 hu p19)
   let p21:=fun hu=>k168 hu p20
   let p22:=fun hu=>k377 hu
   let p23:=fun hu=>k250 hu a5
   let p24:=nn (fun hu=>k57 p22 p23 hu)
   let p25:=fun hu=>k339 hu p24
   let p26:=nn (fun hu=>k18 hu p21 p25)
   let p27:=fun hu=>k346 p26 hu
   let p28:=nn (fun hu=>k96 p27 hu a6)
   let p29:=fun hu=>k225 hu p28
   let p30:=nn (fun hu=>k66 hu p29 a2)
   let p31:=fun hu=>k367 hu p30
   let p32:=fun hu=>k364 a0 hu
   let p33:=fun hu=>k201 hu p28
   let p34:=nn (fun hu=>k25 p32 p33 hu)
   let p35:=fun hu=>k235 hu p34
   k16 p31 a3 p35
  have k468:c 48 ≠ 1 → c 40 = 2 → c 21 ≠ 0 → c 31 = 0 → c 49 ≠ 0 → c 37 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k101 a1 hu
   let p1:=nn (fun hu=>k87 hu a0 p0)
   let p2:=fun hu=>k243 a3 hu
   let p3:=fun hu=>k70 hu a1
   let p4:=fun hu=>k360 hu a6
   let p5:=fun hu=>k438 hu p3 a0 p4
   let p6:=fun hu=>k311 a1 hu
   let p7:=fun hu=>k149 hu a6
   let p8:=nn (fun hu=>k394 p5 p6 hu a2 p7)
   let p9:=nn (fun hu=>k386 p8 hu a2)
   let p10:=fun hu=>k131 p9 hu
   let p11:=nn (fun hu=>k91 a4 hu p10)
   let p12:=fun hu=>k385 hu p5 a2 p7
   let p13:=nn (fun hu=>k440 p11 hu p12 a2)
   let p14:=fun hu=>k335 p13 hu
   let p15:=nn (fun hu=>k60 p2 hu p14)
   let p16:=fun hu=>k211 p15 hu
   let p17:=fun hu=>k195 hu p8
   let p18:=nn (fun hu=>k32 a2 p17 hu)
   let p19:=fun hu=>k357 p18 hu
   let p20:=nn (fun hu=>k72 hu p5 p6)
   let p21:=fun hu=>k230 hu p20
   let p22:=nn (fun hu=>k47 p21 hu p7)
   let p23:=fun hu=>k171 hu p22
   let p24:=fun hu=>k466 hu a6
   let p25:=fun hu=>k467 hu p14 p19 p23 a3 a5 p24
   let p26:=fun hu=>k451 hu p13 a0 a6
   let p27:=nn (fun hu=>k2 p25 p26 hu)
   let p28:=fun hu=>k269 p27 hu
   let p29:=nn (fun hu=>k95 hu p16 p28)
   let p30:=fun hu=>k179 hu p29
   let p31:=fun hu=>k209 p13 hu
   let p32:=nn (fun hu=>k85 p30 hu p31)
   let p33:=fun hu=>k160 hu p32
   let p34:=fun hu=>k125 p27 hu
   let p35:=fun hu=>k376 hu
   let p36:=fun hu=>k113 hu p9
   let p37:=nn (fun hu=>k10 hu p35 p36)
   let p38:=fun hu=>k270 p37 hu
   let p39:=nn (fun hu=>k453 p33 p34 p37 p31 p38 hu)
   let p40:=fun hu=>k79 hu p39
   let p41:=nn (fun hu=>k422 p1 p40 hu p4)
   let p42:=fun hu=>k257 p41 hu
   let p43:=nn (fun hu=>k27 hu p33 p34)
   let p44:=fun hu=>k153 p43 hu
   let p45:=fun hu=>k403 hu p33 p38 p31
   let p46:=nn (fun hu=>k45 p44 hu p45)
   let p47:=fun hu=>k282 hu p46
   let p48:=fun hu=>k345 p27 hu
   k20 p42 p47 p48
  have k469:c 22 = 2 → c 43 ≠ 1 → c 31 = 0 → c 49 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k175 a0 hu
   let p1:=nn (fun hu=>k410 a2 a4 hu p0)
   let p2:=fun hu=>k293 p1 hu
   let p3:=nn (fun hu=>k75 p2 a1 hu)
   let p4:=fun hu=>k376 hu
   let p5:=fun hu=>k271 hu a0
   let p6:=nn (fun hu=>k10 hu p4 p5)
   let p7:=fun hu=>k112 p6 hu
   let p8:=nn (fun hu=>k91 a3 hu p0)
   let p9:=fun hu=>k130 hu p8
   let p10:=nn (fun hu=>k83 p7 p9 hu)
   k229 p3 p10
  have k470:c 40 = 2 → c 21 ≠ 0 → c 31 = 0 → c 49 ≠ 0 → c 37 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k379 hu
   let p2:=fun hu=>k140 hu a4
   let p3:=nn (fun hu=>k6 p1 p2 hu)
   let p4:=fun hu=>k326 p3 hu
   let p5:=nn (fun hu=>k28 hu p0 p4)
   let p6:=fun hu=>k213 p5 hu
   let p7:=nn (fun hu=>k468 hu a0 a1 a2 a3 a4 a5)
   let p8:=fun hu=>k285 hu p7
   let p9:=fun hu=>k360 hu a5
   let p10:=nn (fun hu=>k36 hu p8 p9)
   let p11:=fun hu=>k372 hu p10
   let p12:=fun hu=>k88 hu p7
   let p13:=nn (fun hu=>k398 p3 hu p12)
   let p14:=fun hu=>k190 hu p13
   let p15:=nn (fun hu=>k12 p11 hu p14)
   let p16:=fun hu=>k279 hu p15
   let p17:=fun hu=>k187 hu a5
   let p18:=nn (fun hu=>k9 hu p16 p17)
   let p19:=fun hu=>k164 hu p18
   let p20:=fun hu=>k258 p15 hu
   let p21:=fun hu=>k329 hu p13
   let p22:=fun hu=>k430 hu p19 p20 p6 p21
   let p23:=fun hu=>k391 hu p6 p22
   let p24:=fun hu=>k117 p10 hu
   let p25:=fun hu=>k311 a0 hu
   let p26:=nn (fun hu=>k72 p24 hu p25)
   let p27:=fun hu=>k107 p26 hu
   let p28:=fun hu=>k143 hu a4
   let p29:=fun hu=>k469 hu p27 a2 a3 p28
   let p30:=nn (fun hu=>k34 p23 hu p29)
   let p31:=fun hu=>k208 p30 hu
   let p32:=nn (fun hu=>k85 hu p31 p22)
   let p33:=fun hu=>k243 a2 hu
   let p34:=fun hu=>k334 p30 hu
   let p35:=nn (fun hu=>k60 p33 p34 hu)
   let p36:=fun hu=>k212 p35 hu
   k428 p32 p19 p20 p21 p36
  have k471:c 40 ≠ 2 → c 31 = 0 → c 49 ≠ 0 → c 37 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k243 a1 hu
   let p1:=fun hu=>k378 hu
   let p2:=fun hu=>k379 hu
   let p3:=fun hu=>k140 hu a3
   let p4:=nn (fun hu=>k6 p2 p3 hu)
   let p5:=fun hu=>k326 p4 hu
   let p6:=nn (fun hu=>k28 hu p1 p5)
   let p7:=fun hu=>k213 p6 hu
   let p8:=fun hu=>k360 hu a4
   let p9:=nn (fun hu=>k401 a3 hu a0 p8)
   let p10:=fun hu=>k279 hu p9
   let p11:=fun hu=>k187 hu a4
   let p12:=nn (fun hu=>k9 hu p10 p11)
   let p13:=fun hu=>k164 hu p12
   let p14:=fun hu=>k258 p9 hu
   let p15:=fun hu=>k219 a3 hu
   let p16:=nn (fun hu=>k69 hu p15 a0)
   let p17:=fun hu=>k99 p16 hu
   let p18:=nn (fun hu=>k398 p4 hu p17)
   let p19:=fun hu=>k329 hu p18
   let p20:=fun hu=>k430 hu p13 p14 p7 p19
   let p21:=fun hu=>k391 hu p7 p20
   let p22:=fun hu=>k143 hu a3
   let p23:=fun hu=>k260 hu p16
   let p24:=nn (fun hu=>k410 a1 p22 p23 hu)
   let p25:=fun hu=>k175 hu p24
   let p26:=nn (fun hu=>k34 p21 hu p25)
   let p27:=fun hu=>k334 p26 hu
   let p28:=fun hu=>k131 hu p24
   let p29:=nn (fun hu=>k429 p20 p28 a2 p13 p14 p7 p19 hu)
   let p30:=fun hu=>k212 hu p29
   k60 p0 p27 p30
  have k472:c 44 = 2 → c 0 ≠ 0 → c 47 = 2 → c 16 ≠ 1 → c 9 ≠ 2 → c 41 ≠ 2 → c 24 ≠ 0 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k329 hu a0
   let p1:=nn (fun hu=>k430 a2 a1 hu a6 p0)
   let p2:=fun hu=>k258 hu p1
   let p3:=fun hu=>k190 hu a0
   let p4:=nn (fun hu=>k12 hu p2 p3)
   let p5:=fun hu=>k372 p4 hu
   let p6:=fun hu=>k360 hu a7
   let p7:=nn (fun hu=>k36 p5 hu p6)
   let p8:=fun hu=>k118 p7 hu
   let p9:=nn (fun hu=>k72 hu p8 a5)
   let p10:=fun hu=>k230 hu p9
   let p11:=fun hu=>k344 hu p1
   let p12:=nn (fun hu=>k2 a1 p11 hu)
   let p13:=fun hu=>k366 p12 hu
   let p14:=nn (fun hu=>k25 hu a3 p13)
   let p15:=fun hu=>k233 hu p14
   let p16:=nn (fun hu=>k16 p15 hu a4)
   let p17:=fun hu=>k171 p16 hu
   let p18:=fun hu=>k149 hu a7
   k47 p10 p17 p18
  have k473:c 35 = 1 → c 22 ≠ 2 → c 16 ≠ 1 → c 9 ≠ 2 → c 41 ≠ 2 → c 40 ≠ 0 → c 2 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=fun hu=>k334 hu a0
   let p2:=nn (fun hu=>k34 hu p1 a1)
   let p3:=fun hu=>k378 hu
   let p4:=fun hu=>k326 a6 hu
   let p5:=nn (fun hu=>k28 hu p3 p4)
   let p6:=fun hu=>k213 p5 hu
   let p7:=nn (fun hu=>k391 p2 p6 hu)
   let p8:=fun hu=>k181 p7 hu
   let p9:=nn (fun hu=>k95 hu p0 p8)
   let p10:=fun hu=>k267 hu p9
   let p11:=fun hu=>k162 p5 hu
   let p12:=fun hu=>k472 hu p10 p7 a2 a3 a4 p6 a7
   let p13:=nn (fun hu=>k77 p11 hu p12)
   let p14:=fun hu=>k273 p13 hu
   let p15:=fun hu=>k360 hu a7
   let p16:=fun hu=>k438 hu a5 p14 p15
   let p17:=nn (fun hu=>k72 hu p16 a4)
   let p18:=fun hu=>k230 hu p17
   let p19:=fun hu=>k149 hu a7
   let p20:=nn (fun hu=>k47 p18 hu p19)
   let p21:=fun hu=>k171 hu p20
   let p22:=nn (fun hu=>k16 hu p21 a3)
   let p23:=fun hu=>k150 p22 hu
   let p24:=fun hu=>k289 hu a7
   let p25:=nn (fun hu=>k31 p23 hu p24)
   let p26:=fun hu=>k136 hu p25
   let p27:=fun hu=>k233 p22 hu
   let p28:=nn (fun hu=>k25 p27 a2 hu)
   let p29:=fun hu=>k366 hu p28
   k2 p10 p26 p29
  have k474:c 9 = 0 → c 0 ≠ 0 → c 16 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k31 p0 hu a3)
   let p2:=fun hu=>k136 hu p1
   let p3:=fun hu=>k233 a0 hu
   let p4:=nn (fun hu=>k25 p3 a2 hu)
   let p5:=fun hu=>k366 hu p4
   k2 a1 p2 p5
  have k475:c 0 ≠ 0 → c 50 ≠ 2 → c 16 ≠ 1 → c 46 ≠ 2 → c 9 ≠ 2 → c 41 ≠ 2 → c 40 ≠ 0 → c 49 ≠ 0 → c 2 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k289 hu a9
   let p1:=fun hu=>k474 hu a0 a2 p0
   let p2:=nn (fun hu=>k16 p1 hu a4)
   let p3:=fun hu=>k171 p2 hu
   let p4:=fun hu=>k149 hu a9
   let p5:=nn (fun hu=>k47 hu p3 p4)
   let p6:=fun hu=>k230 p5 hu
   let p7:=nn (fun hu=>k72 p6 hu a5)
   let p8:=fun hu=>k118 hu p7
   let p9:=fun hu=>k360 hu a9
   let p10:=nn (fun hu=>k36 hu p8 p9)
   let p11:=fun hu=>k372 hu p10
   let p12:=nn (fun hu=>k438 p7 a6 hu p9)
   let p13:=fun hu=>k88 hu p12
   let p14:=nn (fun hu=>k398 a8 hu p13)
   let p15:=fun hu=>k190 hu p14
   let p16:=nn (fun hu=>k12 p11 hu p15)
   let p17:=fun hu=>k378 hu
   let p18:=fun hu=>k326 a8 hu
   let p19:=nn (fun hu=>k28 hu p17 p18)
   let p20:=fun hu=>k213 p19 hu
   let p21:=fun hu=>k472 p14 a0 hu a2 a4 a5 p20 a9
   let p22:=fun hu=>k329 hu p14
   let p23:=nn (fun hu=>k429 p21 a3 a7 a0 hu p20 p22 a1)
   k258 p16 p23
  have k476:c 35 = 2 → c 11 ≠ 1 → c 16 ≠ 1 → c 28 ≠ 0 → c 46 ≠ 2 → c 9 ≠ 2 → c 41 ≠ 2 → c 40 ≠ 0 → c 25 ≠ 0 → c 49 ≠ 0 → c 2 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k212 a0 hu
   let p1:=nn (fun hu=>k475 hu p0 a2 a4 a5 a6 a7 a9 a10 a11)
   let p2:=fun hu=>k340 p1 hu
   let p3:=fun hu=>k303 p1 hu
   let p4:=nn (fun hu=>k17 p3 a1 hu)
   let p5:=fun hu=>k351 p4 hu
   let p6:=nn (fun hu=>k50 a3 hu p5)
   let p7:=fun hu=>k103 hu p6
   let p8:=fun hu=>k191 p1 hu
   let p9:=fun hu=>k116 a0 hu
   let p10:=nn (fun hu=>k80 p8 hu p9)
   let p11:=fun hu=>k222 hu p10
   let p12:=nn (fun hu=>k41 a8 p11 hu)
   let p13:=fun hu=>k325 hu p12
   k29 p2 p7 p13
  have k477:c 31 = 0 → c 49 ≠ 0 → c 37 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k243 a0 hu
   let p2:=fun hu=>k375 hu
   let p3:=nn (fun hu=>k471 hu a0 a1 a2 a3)
   let p4:=nn (fun hu=>k470 p3 hu a0 a1 a2 a3)
   let p5:=nn (fun hu=>k382 p4 hu)
   let p6:=fun hu=>k139 p5 hu
   let p7:=nn (fun hu=>k68 p2 hu p6)
   let p8:=fun hu=>k315 hu p7
   let p9:=fun hu=>k377 hu
   let p10:=fun hu=>k250 hu a2
   let p11:=nn (fun hu=>k57 p9 p10 hu)
   let p12:=fun hu=>k339 hu p11
   let p13:=nn (fun hu=>k18 hu p8 p12)
   let p14:=fun hu=>k346 p13 hu
   let p15:=fun hu=>k466 hu a3
   let p16:=nn (fun hu=>k96 p14 hu p15)
   let p17:=fun hu=>k216 hu p16
   let p18:=fun hu=>k201 hu p16
   let p19:=fun hu=>k167 p13 hu
   let p20:=fun hu=>k370 hu p4
   let p21:=fun hu=>k380 hu
   let p22:=nn (fun hu=>k21 p20 p21 hu)
   let p23:=fun hu=>k256 p22 hu
   let p24:=fun hu=>k369 hu p5
   let p25:=fun hu=>k311 p3 hu
   let p26:=fun hu=>k70 hu p3
   let p27:=fun hu=>k176 hu a0
   let p28:=fun hu=>k379 hu
   let p29:=fun hu=>k140 hu a2
   let p30:=nn (fun hu=>k6 p28 p29 hu)
   let p31:=fun hu=>k476 hu p17 p18 p19 p23 p24 p25 p26 p27 a1 p30 a3
   let p32:=nn (fun hu=>k60 p1 hu p31)
   let p33:=nn (fun hu=>k473 p32 hu p18 p24 p25 p26 p30 a3)
   let p34:=fun hu=>k271 hu p33
   let p35:=nn (fun hu=>k10 hu p0 p34)
   let p36:=fun hu=>k112 p35 hu
   let p37:=fun hu=>k175 p33 hu
   let p38:=nn (fun hu=>k91 a1 hu p37)
   let p39:=fun hu=>k130 hu p38
   k83 p36 p39 p23
  have k478:c 22 = 2 → c 46 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k271 hu a0
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k112 p2 hu
   let p4:=fun hu=>k175 a0 hu
   let p5:=nn (fun hu=>k91 a2 hu p4)
   let p6:=fun hu=>k130 hu p5
   k83 p3 p6 a1
  have k479:c 0 = 0 → c 19 ≠ 2 → c 28 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k340 a0 hu
   let p1:=nn (fun hu=>k29 p0 hu a1)
   let p2:=fun hu=>k103 p1 hu
   let p3:=fun hu=>k303 a0 hu
   let p4:=nn (fun hu=>k17 p3 a3 hu)
   let p5:=fun hu=>k351 p4 hu
   k50 a2 p2 p5
  have k480:c 25 = 2 → c 45 ≠ 0 → c 46 ≠ 2 → c 40 = 2 → c 9 ≠ 2 → c 28 ≠ 0 → c 11 ≠ 1 → c 16 ≠ 1 → c 49 ≠ 0 → c 2 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k325 hu a0
   let p1:=fun hu=>k479 hu p0 a5 a6
   let p2:=fun hu=>k223 a0 hu
   let p3:=nn (fun hu=>k80 a1 hu p2)
   let p4:=fun hu=>k192 hu p3
   let p5:=nn (fun hu=>k2 p1 p4 hu)
   let p6:=fun hu=>k311 a3 hu
   let p7:=fun hu=>k70 hu a3
   let p8:=nn (fun hu=>k475 p1 hu a7 a2 a4 p6 p7 a8 a9 a10)
   k269 p5 p8
  have k481:c 46 ≠ 2 → c 35 ≠ 2 → c 40 = 2 → c 9 ≠ 2 → c 51 = 1 → c 49 ≠ 0 → c 37 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k477 hu a5 a6 a7
   let p1:=fun hu=>k478 hu a0 a5
   let p2:=fun hu=>k201 hu a4
   let p3:=fun hu=>k311 a2 hu
   let p4:=fun hu=>k70 hu a2
   let p5:=fun hu=>k379 hu
   let p6:=fun hu=>k140 hu a6
   let p7:=nn (fun hu=>k6 p5 p6 hu)
   let p8:=fun hu=>k473 hu p1 p2 a3 p3 p4 p7 a7
   let p9:=nn (fun hu=>k60 hu p8 a1)
   let p10:=fun hu=>k333 hu p9
   let p11:=nn (fun hu=>k34 p10 hu p1)
   let p12:=fun hu=>k174 p11 hu
   let p13:=nn (fun hu=>k91 a5 p12 hu)
   let p14:=fun hu=>k254 hu p13
   let p15:=nn (fun hu=>k54 p0 hu p14)
   let p16:=fun hu=>k177 hu p15
   let p17:=fun hu=>k114 p9 hu
   let p18:=fun hu=>k347 hu a4
   let p19:=fun hu=>k377 hu
   let p20:=fun hu=>k250 hu a6
   let p21:=nn (fun hu=>k57 p19 p20 hu)
   let p22:=fun hu=>k339 hu p21
   let p23:=nn (fun hu=>k18 hu p18 p22)
   let p24:=fun hu=>k167 p23 hu
   let p25:=fun hu=>k216 hu a4
   let p26:=fun hu=>k480 hu p17 a0 a2 a3 p24 p25 p2 a5 p7 a7
   let p27:=nn (fun hu=>k41 hu p16 p26)
   let p28:=fun hu=>k143 hu a6
   let p29:=fun hu=>k65 a6 hu
   let p30:=fun hu=>k393 hu p28 p29
   let p31:=nn (fun hu=>k390 p27 p24 hu p30)
   let p32:=fun hu=>k30 p31 hu
   let p33:=fun hu=>k479 hu p32 p24 p25
   let p34:=fun hu=>k341 hu p31
   let p35:=nn (fun hu=>k2 p33 p34 hu)
   let p36:=fun hu=>k269 p35 hu
   k475 p33 p36 p2 a0 a3 p3 p4 a5 p7 a7
  have k482:c 49 = 1 → c 3 ≠ 2 → c 31 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k321 hu a0
   let p1:=nn (fun hu=>k7 hu p0 a1)
   let p2:=fun hu=>k126 p1 hu
   let p3:=fun hu=>k253 hu a0
   let p4:=nn (fun hu=>k54 a2 p3 hu)
   let p5:=fun hu=>k111 hu p4
   k22 p2 a3 p5
  have k483:c 40 = 2 → c 9 ≠ 2 → c 51 = 1 → c 49 ≠ 0 → c 37 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k262 hu a0
   let p1:=fun hu=>k477 hu a3 a4 a5
   let p2:=fun hu=>k143 hu a4
   let p3:=fun hu=>k482 hu p0 p1 p2
   let p4:=nn (fun hu=>k91 a3 p3 hu)
   let p5:=fun hu=>k131 hu p4
   let p6:=nn (fun hu=>k481 p5 hu a0 a1 a2 a3 a4 a5)
   let p7:=fun hu=>k216 hu a2
   let p8:=fun hu=>k201 hu a2
   let p9:=fun hu=>k347 hu a2
   let p10:=fun hu=>k377 hu
   let p11:=fun hu=>k250 hu a4
   let p12:=nn (fun hu=>k57 p10 p11 hu)
   let p13:=fun hu=>k339 hu p12
   let p14:=nn (fun hu=>k18 hu p9 p13)
   let p15:=fun hu=>k167 p14 hu
   let p16:=fun hu=>k311 a0 hu
   let p17:=fun hu=>k70 hu a0
   let p18:=fun hu=>k379 hu
   let p19:=fun hu=>k140 hu a4
   let p20:=nn (fun hu=>k6 p18 p19 hu)
   let p21:=nn (fun hu=>k476 p6 p7 p8 p15 p5 a1 p16 p17 hu a3 p20 a5)
   let p22:=fun hu=>k212 p6 hu
   let p23:=nn (fun hu=>k475 hu p22 p8 p5 a1 p16 p17 a3 p20 a5)
   let p24:=nn (fun hu=>k479 p23 hu p15 p7)
   let p25:=fun hu=>k30 hu p24
   let p26:=fun hu=>k65 a4 hu
   let p27:=fun hu=>k393 hu p2 p26
   k390 p21 p15 p25 p27
  have k484:c 37 = 1 → c 31 = 1 → c 46 ≠ 2 → c 40 ≠ 2 → c 49 ≠ 0 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k360 hu a5
   let p1:=nn (fun hu=>k401 a0 hu a3 p0)
   let p2:=fun hu=>k279 hu p1
   let p3:=fun hu=>k187 hu a5
   let p4:=nn (fun hu=>k9 hu p2 p3)
   let p5:=fun hu=>k164 hu p4
   let p6:=fun hu=>k258 p1 hu
   let p7:=fun hu=>k378 hu
   let p8:=fun hu=>k379 hu
   let p9:=fun hu=>k140 hu a0
   let p10:=nn (fun hu=>k6 p8 p9 hu)
   let p11:=fun hu=>k326 p10 hu
   let p12:=nn (fun hu=>k28 hu p7 p11)
   let p13:=fun hu=>k213 p12 hu
   let p14:=fun hu=>k219 a0 hu
   let p15:=nn (fun hu=>k69 hu p14 a3)
   let p16:=fun hu=>k99 p15 hu
   let p17:=nn (fun hu=>k398 p10 hu p16)
   let p18:=fun hu=>k329 hu p17
   let p19:=fun hu=>k430 hu p5 p6 p13 p18
   let p20:=nn (fun hu=>k429 p19 a2 a4 p5 p6 p13 p18 hu)
   let p21:=fun hu=>k269 hu p20
   let p22:=nn (fun hu=>k2 p5 hu p21)
   let p23:=fun hu=>k365 p22 hu
   let p24:=fun hu=>k289 hu a5
   let p25:=fun hu=>k474 hu p5 p23 p24
   let p26:=fun hu=>k177 hu a1
   let p27:=fun hu=>k244 a1 hu
   let p28:=fun hu=>k212 hu p20
   let p29:=nn (fun hu=>k60 hu p27 p28)
   let p30:=fun hu=>k114 p29 hu
   let p31:=fun hu=>k192 p22 hu
   let p32:=nn (fun hu=>k80 p30 p31 hu)
   let p33:=fun hu=>k223 hu p32
   let p34:=nn (fun hu=>k41 hu p26 p33)
   let p35:=fun hu=>k341 p22 hu
   let p36:=fun hu=>k110 hu a1
   let p37:=fun hu=>k65 a0 hu
   let p38:=fun hu=>k393 hu p36 p37
   let p39:=nn (fun hu=>k390 p34 hu p35 p38)
   let p40:=fun hu=>k167 hu p39
   let p41:=fun hu=>k377 hu
   let p42:=fun hu=>k250 hu a0
   let p43:=nn (fun hu=>k57 p41 p42 hu)
   let p44:=fun hu=>k339 hu p43
   let p45:=nn (fun hu=>k18 p40 hu p44)
   let p46:=fun hu=>k347 p45 hu
   let p47:=fun hu=>k466 hu a5
   let p48:=nn (fun hu=>k96 hu p46 p47)
   let p49:=fun hu=>k224 hu p48
   let p50:=fun hu=>k375 hu
   let p51:=fun hu=>k315 p45 hu
   let p52:=nn (fun hu=>k68 p50 p51 hu)
   let p53:=fun hu=>k139 hu p52
   let p54:=nn (fun hu=>k66 p49 hu p53)
   let p55:=fun hu=>k368 hu p54
   let p56:=fun hu=>k200 hu p48
   let p57:=nn (fun hu=>k25 p56 p23 hu)
   let p58:=fun hu=>k235 hu p57
   k16 p25 p55 p58
  have k485:c 16 ≠ 1 → c 0 ≠ 0 → c 28 = 0 → c 51 = 0 → c 31 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k244 a4 hu
   let p1:=fun hu=>k177 hu a4
   let p2:=fun hu=>k102 hu a2
   let p3:=fun hu=>k200 hu a3
   let p4:=nn (fun hu=>k25 p3 a0 hu)
   let p5:=fun hu=>k366 hu p4
   let p6:=nn (fun hu=>k2 a1 hu p5)
   let p7:=fun hu=>k341 p6 hu
   let p8:=nn (fun hu=>k29 p2 p7 hu)
   let p9:=fun hu=>k325 p8 hu
   let p10:=nn (fun hu=>k41 hu p1 p9)
   let p11:=fun hu=>k221 p10 hu
   let p12:=fun hu=>k192 p6 hu
   let p13:=nn (fun hu=>k80 p11 p12 hu)
   let p14:=fun hu=>k116 hu p13
   let p15:=nn (fun hu=>k60 hu p0 p14)
   let p16:=fun hu=>k333 hu p15
   let p17:=fun hu=>k165 p6 hu
   let p18:=fun hu=>k187 hu a5
   let p19:=nn (fun hu=>k9 hu p17 p18)
   let p20:=fun hu=>k278 p19 hu
   let p21:=fun hu=>k344 p6 hu
   let p22:=fun hu=>k124 p6 hu
   let p23:=fun hu=>k210 p15 hu
   let p24:=fun hu=>k268 p6 hu
   let p25:=nn (fun hu=>k95 p23 p24 hu)
   let p26:=fun hu=>k181 hu p25
   let p27:=fun hu=>k360 hu a5
   let p28:=nn (fun hu=>k423 p16 hu p20 p21 p22 p26 p27)
   let p29:=fun hu=>k110 hu a4
   let p30:=fun hu=>k246 hu a2
   let p31:=fun hu=>k377 hu
   let p32:=fun hu=>k167 hu a2
   let p33:=fun hu=>k375 hu
   let p34:=fun hu=>k224 hu a3
   let p35:=fun hu=>k289 hu a5
   let p36:=fun hu=>k474 hu a1 a0 p35
   let p37:=fun hu=>k235 hu p4
   let p38:=nn (fun hu=>k16 p36 hu p37)
   let p39:=fun hu=>k368 p38 hu
   let p40:=nn (fun hu=>k66 p34 p39 hu)
   let p41:=fun hu=>k139 p40 hu
   let p42:=nn (fun hu=>k68 p33 hu p41)
   let p43:=fun hu=>k315 hu p42
   let p44:=nn (fun hu=>k18 p32 p43 hu)
   let p45:=fun hu=>k339 p44 hu
   let p46:=nn (fun hu=>k57 p31 hu p45)
   let p47:=fun hu=>k336 hu p46
   let p48:=nn (fun hu=>k4 p30 p47 hu)
   let p49:=fun hu=>k158 p48 hu
   let p50:=nn (fun hu=>k22 hu p29 p49)
   let p51:=fun hu=>k126 hu p50
   k421 p28 p51 p48
  have k486:c 21 = 1 → c 34 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k313 a0 hu
   let p1:=fun hu=>k383 hu p0 a1
   let p2:=fun hu=>k331 a0 hu
   let p3:=fun hu=>k384 hu p1 p2 p0
   let p4:=nn (fun hu=>k59 p3 a1 hu)
   let p5:=fun hu=>k122 hu p4
   let p6:=nn (fun hu=>k58 hu p0 p5)
   let p7:=fun hu=>k275 p6 hu
   let p8:=nn (fun hu=>k74 p7 hu p1)
   let p9:=fun hu=>k362 hu p8
   let p10:=fun hu=>k240 hu p6
   let p11:=nn (fun hu=>k52 p10 p2 hu)
   let p12:=fun hu=>k205 p11 hu
   let p13:=nn (fun hu=>k63 hu p9 p12)
   let p14:=fun hu=>k236 hu p13
   let p15:=fun hu=>k318 hu p8
   let p16:=fun hu=>k290 hu p6
   let p17:=fun hu=>k183 hu p8
   let p18:=nn (fun hu=>k53 p16 p17 hu)
   let p19:=fun hu=>k299 hu p18
   k11 p14 p15 p19
  have k487:c 49 = 2 → c 40 ≠ 0 → c 27 = 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k49 a2 hu
   let p1:=fun hu=>k389 hu a0 a3 p0
   let p2:=nn (fun hu=>k69 a1 p1 hu)
   let p3:=fun hu=>k231 a2 hu
   let p4:=fun hu=>k131 hu a0
   let p5:=fun hu=>k386 hu p4 a3
   let p6:=nn (fun hu=>k394 p3 hu p5 a3 p0)
   k311 p2 p6
  have k488:c 37 = 0 → c 15 ≠ 1 → c 31 ≠ 0 → c 27 = 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k142 hu a0
   let p1:=nn (fun hu=>k22 p0 a1 hu)
   let p2:=fun hu=>k128 hu p1
   let p3:=fun hu=>k482 hu p2 a2 a1
   let p4:=fun hu=>k218 a0 hu
   let p5:=fun hu=>k487 hu p4 a3 a4
   let p6:=nn (fun hu=>k91 hu p3 p5)
   let p7:=fun hu=>k320 hu p6
   let p8:=nn (fun hu=>k399 a0 hu p7 a1)
   let p9:=fun hu=>k231 a3 hu
   let p10:=fun hu=>k49 a3 hu
   k446 p8 p9 p7 a4 p10
  have k489:c 45 ≠ 1 → c 0 ≠ 0 → c 51 ≠ 2 → c 20 ≠ 2 → c 28 ≠ 1 → c 45 ≠ 0 → c 48 = 1 → c 12 ≠ 2 → c 3 ≠ 0 → c 31 ≠ 1 → c 49 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k80 a5 a0 hu)
   let p1:=fun hu=>k193 hu p0
   let p2:=nn (fun hu=>k2 a1 hu p1)
   let p3:=fun hu=>k365 p2 hu
   let p4:=fun hu=>k474 hu a1 p3 a3
   let p5:=nn (fun hu=>k16 p4 a11 hu)
   let p6:=fun hu=>k235 p5 hu
   let p7:=nn (fun hu=>k25 hu p3 p6)
   let p8:=fun hu=>k200 p7 hu
   let p9:=nn (fun hu=>k433 a8 a9 a0 a10 a1 a6 hu)
   let p10:=fun hu=>k351 p9 hu
   let p11:=nn (fun hu=>k50 hu a4 p10)
   let p12:=fun hu=>k167 hu p11
   let p13:=nn (fun hu=>k18 p12 hu a7)
   let p14:=fun hu=>k347 p13 hu
   k96 p8 p14 a2
  have k490:c 37 ≠ 2 → c 15 ≠ 2 → c 40 = 0 → c 35 ≠ 2 → c 47 ≠ 2 → c 31 ≠ 1 → c 49 ≠ 2 → c 40 ≠ 2 → c 27 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k218 hu a2
   let p1:=nn (fun hu=>k64 p0 hu a0)
   let p2:=fun hu=>k309 a2 hu
   let p3:=fun hu=>k231 a8 hu
   let p4:=nn (fun hu=>k72 p2 p3 hu)
   let p5:=fun hu=>k119 hu p4
   let p6:=nn (fun hu=>k401 p1 hu a7 p5)
   let p7:=fun hu=>k279 hu p6
   let p8:=fun hu=>k373 p6 hu
   let p9:=nn (fun hu=>k36 hu p8 p5)
   let p10:=fun hu=>k358 p9 hu
   let p11:=fun hu=>k148 a8 hu
   let p12:=nn (fun hu=>k97 p10 p11 hu)
   let p13:=fun hu=>k187 hu p12
   let p14:=nn (fun hu=>k9 hu p7 p13)
   let p15:=fun hu=>k164 hu p14
   let p16:=fun hu=>k258 p6 hu
   let p17:=fun hu=>k379 hu
   let p18:=fun hu=>k140 hu p1
   let p19:=nn (fun hu=>k6 p17 p18 hu)
   let p20:=fun hu=>k99 a2 hu
   let p21:=nn (fun hu=>k398 p19 hu p20)
   let p22:=fun hu=>k329 hu p21
   let p23:=fun hu=>k264 p19 hu
   let p24:=nn (fun hu=>k87 p20 hu p23)
   let p25:=fun hu=>k434 p24 hu p12
   let p26:=fun hu=>k289 hu p12
   let p27:=fun hu=>k143 hu p1
   let p28:=nn (fun hu=>k22 hu p27 a1)
   let p29:=fun hu=>k156 hu p28
   let p30:=fun hu=>k393 hu p27 a0
   let p31:=nn (fun hu=>k4 p29 hu p30)
   let p32:=fun hu=>k247 p31 hu
   let p33:=nn (fun hu=>k411 a2 hu a5 a0 p30 a6)
   let p34:=fun hu=>k221 p33 hu
   let p35:=fun hu=>k377 hu
   let p36:=fun hu=>k250 hu p1
   let p37:=nn (fun hu=>k57 p35 p36 hu)
   let p38:=fun hu=>k339 hu p37
   let p39:=fun hu=>k260 hu a2
   let p40:=fun hu=>k171 hu a8
   let p41:=nn (fun hu=>k489 hu p15 p25 p26 p32 p34 p24 p38 p39 a5 a6 p40)
   let p42:=fun hu=>k192 hu p41
   let p43:=nn (fun hu=>k2 p15 p42 hu)
   let p44:=fun hu=>k269 p43 hu
   let p45:=fun hu=>k428 hu p15 p16 p22 p44
   let p46:=nn (fun hu=>k85 p45 hu a4)
   let p47:=fun hu=>k115 hu p41
   let p48:=nn (fun hu=>k60 hu p47 a3)
   let p49:=fun hu=>k210 p48 hu
   let p50:=nn (fun hu=>k95 p49 hu p44)
   k180 p46 p50
  have k491:c 0 = 2 → c 51 ≠ 2 → c 44 ≠ 2 → c 1 ≠ 1 → c 15 ≠ 2 → c 6 = 0 → c 35 ≠ 2 → c 47 ≠ 2 → c 22 ≠ 0 → c 31 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k125 a0 hu
   let p1:=nn (fun hu=>k453 hu p0 a5 a7 a8 a2)
   let p2:=fun hu=>k160 p1 hu
   let p3:=nn (fun hu=>k85 hu p2 a7)
   let p4:=fun hu=>k179 p3 hu
   let p5:=fun hu=>k269 a0 hu
   let p6:=nn (fun hu=>k95 p4 hu p5)
   let p7:=fun hu=>k211 hu p6
   let p8:=nn (fun hu=>k60 hu p7 a6)
   let p9:=fun hu=>k114 p8 hu
   let p10:=fun hu=>k193 a0 hu
   let p11:=nn (fun hu=>k80 p9 hu p10)
   let p12:=fun hu=>k222 hu p11
   let p13:=fun hu=>k243 hu p8
   let p14:=nn (fun hu=>k54 p13 a9 hu)
   let p15:=fun hu=>k178 hu p14
   let p16:=nn (fun hu=>k41 hu p12 p15)
   let p17:=fun hu=>k323 hu p16
   let p18:=fun hu=>k342 a0 hu
   let p19:=nn (fun hu=>k29 p17 hu p18)
   let p20:=fun hu=>k103 p19 hu
   let p21:=nn (fun hu=>k444 a0 a3 p7 p13 a4 hu)
   let p22:=fun hu=>k169 p21 hu
   let p23:=nn (fun hu=>k50 hu p20 p22)
   let p24:=fun hu=>k349 hu p23
   let p25:=fun hu=>k375 hu
   let p26:=fun hu=>k316 p21 hu
   let p27:=nn (fun hu=>k68 p25 hu p26)
   let p28:=fun hu=>k138 hu p27
   let p29:=nn (fun hu=>k66 hu p28 a10)
   let p30:=fun hu=>k224 p29 hu
   let p31:=nn (fun hu=>k96 p30 hu a1)
   let p32:=fun hu=>k216 hu p31
   let p33:=fun hu=>k305 a0 hu
   k17 p24 p32 p33
  have k492:c 38 = 2 → c 21 ≠ 0 → c 9 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k369 hu a0
   let p1:=nn (fun hu=>k16 hu a2 p0)
   let p2:=fun hu=>k170 p1 hu
   let p3:=nn (fun hu=>k47 p2 hu a3)
   let p4:=fun hu=>k357 hu a0
   let p5:=nn (fun hu=>k32 a1 hu p4)
   let p6:=nn (fun hu=>k486 p5 hu)
   k133 p3 p6
  have k493:c 38 = 0 → c 9 ≠ 1 → c 16 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=nn (fun hu=>k96 p0 hu a3)
   let p2:=fun hu=>k201 hu p1
   let p3:=fun hu=>k367 hu a0
   let p4:=nn (fun hu=>k16 p3 a1 hu)
   let p5:=fun hu=>k235 p4 hu
   k25 a2 p2 p5
  have k494:c 31 = 0 → c 40 ≠ 2 → c 49 ≠ 1 → c 3 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k252 a0 hu
   let p1:=nn (fun hu=>k91 p0 a2 hu)
   let p2:=fun hu=>k322 hu p1
   let p3:=nn (fun hu=>k7 a3 hu p2)
   let p4:=fun hu=>k109 hu a0
   let p5:=fun hu=>k381 hu p4 a4 p2
   let p6:=nn (fun hu=>k69 p5 hu a1)
   k261 p3 p6
  have k495:c 40 ≠ 2 → c 49 ≠ 1 → c 31 ≠ 1 → c 3 ≠ 0 → c 37 ≠ 1 → c 41 ≠ 1 → c 46 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k494 hu a0 a1 a3 a4
   let p1:=nn (fun hu=>k54 p0 a2 hu)
   let p2:=fun hu=>k254 p1 hu
   let p3:=nn (fun hu=>k91 hu a1 p2)
   let p4:=fun hu=>k129 hu p3
   let p5:=nn (fun hu=>k83 p4 hu a6)
   let p6:=fun hu=>k228 hu p5
   let p7:=nn (fun hu=>k75 a7 p6 hu)
   let p8:=fun hu=>k108 hu p7
   let p9:=nn (fun hu=>k72 hu a5 p8)
   let p10:=fun hu=>k309 hu p9
   let p11:=fun hu=>k295 hu p7
   let p12:=nn (fun hu=>k7 a3 hu p11)
   let p13:=fun hu=>k261 p12 hu
   k69 p10 p13 a0
  have k496:c 34 = 2 → c 21 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k312 a1 hu
   let p1:=fun hu=>k122 hu a0
   let p2:=nn (fun hu=>k58 p0 hu p1)
   let p3:=fun hu=>k276 p2 hu
   let p4:=fun hu=>k308 a0 hu
   let p5:=nn (fun hu=>k74 hu p3 p4)
   let p6:=fun hu=>k317 hu p5
   let p7:=fun hu=>k361 hu p5
   let p8:=fun hu=>k330 a1 hu
   let p9:=fun hu=>k241 hu p2
   let p10:=nn (fun hu=>k52 p8 p9 hu)
   let p11:=fun hu=>k205 p10 hu
   let p12:=nn (fun hu=>k63 p7 hu p11)
   let p13:=fun hu=>k237 hu p12
   let p14:=fun hu=>k182 hu p5
   let p15:=fun hu=>k291 hu p2
   let p16:=nn (fun hu=>k53 p14 p15 hu)
   let p17:=fun hu=>k299 hu p16
   k11 p6 p13 p17
  have k497:c 34 = 1 → c 21 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k307 a0 hu
   let p1:=fun hu=>k312 a1 hu
   let p2:=fun hu=>k121 hu a0
   let p3:=nn (fun hu=>k58 p1 p2 hu)
   let p4:=fun hu=>k277 p3 hu
   let p5:=nn (fun hu=>k74 hu p0 p4)
   let p6:=fun hu=>k317 hu p5
   let p7:=fun hu=>k182 hu p5
   let p8:=fun hu=>k292 hu p3
   let p9:=nn (fun hu=>k53 p7 hu p8)
   let p10:=fun hu=>k298 hu p9
   let p11:=fun hu=>k361 hu p5
   let p12:=fun hu=>k330 a1 hu
   let p13:=fun hu=>k242 hu p3
   let p14:=nn (fun hu=>k52 p12 hu p13)
   let p15:=fun hu=>k204 p14 hu
   let p16:=nn (fun hu=>k63 p11 p15 hu)
   let p17:=fun hu=>k238 hu p16
   k11 p6 p10 p17
  have k498:c 47 ≠ 2 → c 0 = 0 → c 27 ≠ 0 → c 41 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k391 a4 hu a0)
   let p1:=fun hu=>k197 p0 hu
   let p2:=fun hu=>k123 a1 hu
   let p3:=fun hu=>k207 a4 hu
   let p4:=nn (fun hu=>k85 p3 hu a0)
   let p5:=fun hu=>k160 hu p4
   let p6:=nn (fun hu=>k27 p2 p5 hu)
   let p7:=fun hu=>k155 p6 hu
   let p8:=nn (fun hu=>k45 p1 hu p7)
   let p9:=fun hu=>k328 p8 hu
   let p10:=fun hu=>k213 hu p0
   let p11:=fun hu=>k378 hu
   let p12:=nn (fun hu=>k28 p10 p11 hu)
   let p13:=fun hu=>k163 p12 hu
   let p14:=nn (fun hu=>k77 hu p9 p13)
   let p15:=fun hu=>k188 hu p14
   let p16:=fun hu=>k343 a1 hu
   let p17:=fun hu=>k282 hu p8
   let p18:=nn (fun hu=>k20 p16 p17 hu)
   let p19:=fun hu=>k259 hu p18
   let p20:=nn (fun hu=>k12 p15 hu p19)
   let p21:=fun hu=>k373 p20 hu
   let p22:=fun hu=>k272 p14 hu
   let p23:=fun hu=>k379 hu
   let p24:=fun hu=>k326 hu p12
   let p25:=nn (fun hu=>k6 p23 hu p24)
   let p26:=fun hu=>k263 p25 hu
   let p27:=nn (fun hu=>k87 p22 p26 hu)
   let p28:=fun hu=>k286 hu p27
   let p29:=nn (fun hu=>k36 hu p21 p28)
   let p30:=fun hu=>k358 p29 hu
   let p31:=fun hu=>k164 a1 hu
   let p32:=fun hu=>k279 hu p20
   let p33:=nn (fun hu=>k9 p31 p32 hu)
   let p34:=fun hu=>k187 p33 hu
   let p35:=nn (fun hu=>k97 p30 hu p34)
   let p36:=fun hu=>k148 hu p35
   let p37:=fun hu=>k117 p29 hu
   let p38:=nn (fun hu=>k72 p37 a3 hu)
   let p39:=fun hu=>k232 hu p38
   k47 a2 p36 p39
  have k499:c 0 = 0 → c 27 ≠ 0 → c 12 ≠ 1 → c 41 ≠ 1 → c 51 ≠ 2 → c 22 = 0 → c 1 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k333 a5 hu
   let p1:=fun hu=>k267 a0 hu
   let p2:=nn (fun hu=>k498 hu a0 a1 a3 a5)
   let p3:=fun hu=>k181 p2 hu
   let p4:=nn (fun hu=>k95 p1 hu p3)
   let p5:=fun hu=>k211 hu p4
   let p6:=nn (fun hu=>k60 p0 p5 hu)
   let p7:=fun hu=>k245 hu p6
   let p8:=nn (fun hu=>k54 hu a7 p7)
   let p9:=fun hu=>k176 hu p8
   let p10:=fun hu=>k191 a0 hu
   let p11:=fun hu=>k116 p6 hu
   let p12:=nn (fun hu=>k80 p10 hu p11)
   let p13:=fun hu=>k222 hu p12
   let p14:=nn (fun hu=>k41 p9 p13 hu)
   let p15:=fun hu=>k302 hu p14
   let p16:=nn (fun hu=>k4 hu a6 p15)
   let p17:=fun hu=>k246 p16 hu
   let p18:=fun hu=>k340 a0 hu
   let p19:=fun hu=>k325 hu p14
   let p20:=nn (fun hu=>k29 p18 hu p19)
   let p21:=fun hu=>k103 p20 hu
   let p22:=nn (fun hu=>k50 p17 p21 hu)
   let p23:=fun hu=>k169 hu p22
   let p24:=nn (fun hu=>k18 hu a2 p23)
   let p25:=nn (fun hu=>k479 a0 p19 p17 hu)
   let p26:=fun hu=>k216 p25 hu
   let p27:=nn (fun hu=>k96 hu p26 a4)
   k346 p24 p27
  have k500:c 44 = 2 → c 13 ≠ 1 → c 47 = 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k163 hu a0
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k329 hu a0
   let p4:=nn (fun hu=>k430 a2 a3 a1 hu p3)
   k213 p2 p4
  have k501:c 8 = 2 → c 23 ≠ 0 → c 52 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k280 hu a0
   let p1:=nn (fun hu=>k9 hu a3 p0)
   let p2:=fun hu=>k185 p1 hu
   let p3:=fun hu=>k374 a0 hu
   let p4:=nn (fun hu=>k36 a1 hu p3)
   let p5:=fun hu=>k359 p4 hu
   k97 p2 p5 a2
  have k502:c 44 ≠ 2 → c 48 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k379 hu
   let p1:=nn (fun hu=>k77 hu a2 a0)
   let p2:=fun hu=>k272 p1 hu
   let p3:=fun hu=>k398 hu a0 p2
   let p4:=nn (fun hu=>k6 p0 hu p3)
   let p5:=nn (fun hu=>k87 p2 hu a1)
   k263 p4 p5
  have k503:c 31 = 1 → c 25 ≠ 2 → c 12 ≠ 1 → c 37 ≠ 2 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k177 hu a0
   let p1:=nn (fun hu=>k41 hu p0 a1)
   let p2:=fun hu=>k110 hu a0
   let p3:=fun hu=>k393 hu p2 a3
   let p4:=nn (fun hu=>k390 p1 hu a4 p3)
   let p5:=fun hu=>k167 hu p4
   let p6:=nn (fun hu=>k18 p5 a2 hu)
   let p7:=fun hu=>k377 hu
   let p8:=fun hu=>k300 hu p1
   let p9:=nn (fun hu=>k4 p8 hu p3)
   let p10:=fun hu=>k336 p9 hu
   let p11:=nn (fun hu=>k57 p7 p10 hu)
   k339 p6 p11
  have k504:c 22 = 1 → c 12 ≠ 1 → c 3 ≠ 2 → c 37 ≠ 2 → c 48 = 1 → c 44 = 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=fun hu=>k334 a0 hu
   let p2:=fun hu=>k208 a0 hu
   let p3:=fun hu=>k344 a6 hu
   let p4:=fun hu=>k3 hu a6
   let p5:=fun hu=>k500 a5 p3 hu p4
   let p6:=nn (fun hu=>k85 hu p2 p5)
   let p7:=fun hu=>k329 hu a5
   let p8:=nn (fun hu=>k428 p6 p4 p3 p7 hu)
   let p9:=fun hu=>k212 hu p8
   let p10:=nn (fun hu=>k60 hu p1 p9)
   let p11:=fun hu=>k243 hu p10
   let p12:=fun hu=>k114 p10 hu
   let p13:=fun hu=>k192 a6 hu
   let p14:=nn (fun hu=>k80 p12 p13 hu)
   let p15:=fun hu=>k223 hu p14
   let p16:=fun hu=>k341 a6 hu
   let p17:=fun hu=>k503 hu p15 a1 a3 p16
   let p18:=nn (fun hu=>k54 p11 p17 hu)
   let p19:=fun hu=>k254 p18 hu
   let p20:=nn (fun hu=>k91 hu p0 p19)
   let p21:=fun hu=>k320 hu p20
   let p22:=fun hu=>k421 a4 p21 hu
   let p23:=fun hu=>k100 hu a4
   let p24:=nn (fun hu=>k431 hu p22 p20 p17 p19 a3 p23)
   let p25:=nn (fun hu=>k390 p24 hu p16 p22)
   let p26:=fun hu=>k167 hu p25
   let p27:=nn (fun hu=>k18 p26 a1 hu)
   let p28:=fun hu=>k377 hu
   let p29:=fun hu=>k300 hu p24
   let p30:=nn (fun hu=>k4 p29 hu p22)
   let p31:=fun hu=>k336 p30 hu
   let p32:=nn (fun hu=>k57 p28 p31 hu)
   k339 p27 p32
  have k505:c 25 = 0 → c 1 ≠ 2 → c 12 ≠ 1 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k390 a0 hu a3 a1)
   let p1:=fun hu=>k167 hu p0
   let p2:=nn (fun hu=>k18 p1 a2 hu)
   let p3:=fun hu=>k377 hu
   let p4:=fun hu=>k300 hu a0
   let p5:=nn (fun hu=>k4 p4 hu a1)
   let p6:=fun hu=>k336 p5 hu
   let p7:=nn (fun hu=>k57 p3 p6 hu)
   k339 p2 p7
  have k506:c 21 = 2 → c 34 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k121 hu a1
   let p1:=fun hu=>k314 a0 hu
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k240 hu p2
   let p4:=fun hu=>k332 a0 hu
   let p5:=nn (fun hu=>k52 p3 hu p4)
   let p6:=fun hu=>k204 p5 hu
   let p7:=fun hu=>k275 p2 hu
   let p8:=fun hu=>k307 a1 hu
   let p9:=nn (fun hu=>k74 p7 p8 hu)
   let p10:=fun hu=>k363 hu p9
   let p11:=nn (fun hu=>k63 hu p6 p10)
   let p12:=fun hu=>k236 hu p11
   let p13:=fun hu=>k290 hu p2
   let p14:=fun hu=>k184 hu p9
   let p15:=nn (fun hu=>k53 p13 hu p14)
   let p16:=fun hu=>k298 hu p15
   let p17:=fun hu=>k319 hu p9
   k11 p12 p16 p17
  have k507:c 12 ≠ 1 → c 31 ≠ 1 → c 46 ≠ 2 → c 3 ≠ 2 → c 37 ≠ 2 → c 48 = 1 → c 44 = 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k163 hu a6
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k213 p2 hu
   let p4:=fun hu=>k344 a7 hu
   let p5:=fun hu=>k3 hu a7
   let p6:=fun hu=>k500 a6 p4 hu p5
   let p7:=fun hu=>k391 hu p3 p6
   let p8:=fun hu=>k504 hu a0 a3 a4 a5 a6 a7
   let p9:=nn (fun hu=>k34 p7 p8 hu)
   let p10:=nn (fun hu=>k478 p9 a2 hu)
   let p11:=fun hu=>k320 hu p10
   let p12:=fun hu=>k421 a5 p11 hu
   let p13:=fun hu=>k175 p9 hu
   let p14:=fun hu=>k100 hu a5
   let p15:=nn (fun hu=>k431 hu p12 p10 a1 p13 a4 p14)
   let p16:=fun hu=>k341 a7 hu
   k505 p15 p12 a0 p16
  have k508:c 31 ≠ 1 → c 51 ≠ 0 → c 46 ≠ 2 → c 3 ≠ 2 → c 37 ≠ 2 → c 48 = 1 → c 44 = 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k163 hu a6
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k213 p2 hu
   let p4:=fun hu=>k344 a7 hu
   let p5:=fun hu=>k3 hu a7
   let p6:=fun hu=>k500 a6 p4 hu p5
   let p7:=fun hu=>k391 hu p3 p6
   let p8:=fun hu=>k304 a7 hu
   let p9:=nn (fun hu=>k507 hu a0 a2 a3 a4 a5 a6 a7)
   let p10:=fun hu=>k347 p9 hu
   let p11:=nn (fun hu=>k96 a1 p10 hu)
   let p12:=fun hu=>k217 hu p11
   let p13:=nn (fun hu=>k17 hu p8 p12)
   let p14:=fun hu=>k349 p13 hu
   let p15:=fun hu=>k341 a7 hu
   let p16:=fun hu=>k168 p9 hu
   let p17:=fun hu=>k19 p9 hu
   let p18:=fun hu=>k441 hu p16 p17
   let p19:=fun hu=>k390 hu p14 p15 p18
   let p20:=fun hu=>k415 hu p19 a3 a0 p18
   let p21:=fun hu=>k478 hu a2 p20
   let p22:=nn (fun hu=>k34 p7 hu p21)
   let p23:=fun hu=>k334 p22 hu
   let p24:=fun hu=>k329 hu a6
   let p25:=nn (fun hu=>k429 p6 a2 p20 p5 p4 p3 p24 hu)
   let p26:=fun hu=>k212 hu p25
   let p27:=nn (fun hu=>k60 hu p23 p26)
   let p28:=fun hu=>k243 hu p27
   let p29:=fun hu=>k380 hu
   let p30:=fun hu=>k375 hu
   let p31:=fun hu=>k315 p9 hu
   let p32:=nn (fun hu=>k68 p30 p31 hu)
   let p33:=fun hu=>k296 hu p32
   let p34:=nn (fun hu=>k21 hu p29 p33)
   let p35:=fun hu=>k255 p34 hu
   let p36:=nn (fun hu=>k83 p35 hu a2)
   let p37:=fun hu=>k130 p36 hu
   let p38:=nn (fun hu=>k91 p20 p37 hu)
   let p39:=fun hu=>k254 hu p38
   k54 p28 a0 p39
  have k509:c 35 = 2 → c 44 = 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k163 hu a1
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k213 p2 hu
   let p4:=fun hu=>k344 a2 hu
   let p5:=fun hu=>k3 hu a2
   let p6:=fun hu=>k500 a1 p4 hu p5
   let p7:=fun hu=>k391 hu p3 p6
   let p8:=fun hu=>k329 hu a1
   let p9:=fun hu=>k212 a0 hu
   let p10:=fun hu=>k428 hu p5 p4 p8 p9
   let p11:=nn (fun hu=>k85 p10 hu p6)
   let p12:=fun hu=>k208 hu p11
   let p13:=fun hu=>k335 hu a0
   k34 p7 p12 p13
  have k510:c 51 ≠ 0 → c 46 ≠ 2 → c 3 ≠ 2 → c 37 ≠ 2 → c 48 = 1 → c 44 = 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k508 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k244 p0 hu
   let p2:=fun hu=>k509 hu a5 a6
   let p3:=nn (fun hu=>k60 hu p1 p2)
   let p4:=fun hu=>k114 p3 hu
   let p5:=fun hu=>k192 a6 hu
   let p6:=nn (fun hu=>k80 p4 p5 hu)
   let p7:=fun hu=>k223 hu p6
   let p8:=fun hu=>k341 a6 hu
   let p9:=nn (fun hu=>k503 p0 p7 hu a3 p8)
   let p10:=fun hu=>k110 hu p0
   let p11:=fun hu=>k393 hu p10 a3
   let p12:=fun hu=>k177 hu p0
   let p13:=nn (fun hu=>k395 a6 p11 p12 p4 hu)
   let p14:=fun hu=>k217 p13 hu
   let p15:=nn (fun hu=>k96 a0 hu p14)
   k347 p9 p15
  have k511:c 31 = 1 → c 37 ≠ 2 → c 3 ≠ 2 → c 45 ≠ 0 → c 43 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k192 a5 hu
   let p2:=nn (fun hu=>k80 a3 p1 hu)
   let p3:=fun hu=>k223 hu p2
   let p4:=fun hu=>k341 a5 hu
   let p5:=nn (fun hu=>k503 a0 p3 hu a1 p4)
   let p6:=fun hu=>k315 p5 hu
   let p7:=nn (fun hu=>k68 p0 p6 hu)
   let p8:=fun hu=>k139 hu p7
   let p9:=fun hu=>k382 hu p8
   let p10:=fun hu=>k347 p5 hu
   let p11:=fun hu=>k110 hu a0
   let p12:=fun hu=>k393 hu p11 a1
   let p13:=fun hu=>k177 hu a0
   let p14:=nn (fun hu=>k395 a5 p12 p13 a3 hu)
   let p15:=fun hu=>k217 p14 hu
   let p16:=nn (fun hu=>k96 hu p10 p15)
   let p17:=fun hu=>k224 hu p16
   let p18:=nn (fun hu=>k66 p17 hu p8)
   let p19:=fun hu=>k356 hu p18
   let p20:=nn (fun hu=>k32 p9 p19 hu)
   let p21:=fun hu=>k196 p20 hu
   let p22:=nn (fun hu=>k75 a4 hu p21)
   let p23:=fun hu=>k294 hu p22
   let p24:=nn (fun hu=>k7 hu p23 a2)
   let p25:=fun hu=>k320 p24 hu
   let p26:=fun hu=>k253 a0 hu
   let p27:=nn (fun hu=>k386 p22 hu p9)
   let p28:=fun hu=>k131 p27 hu
   k91 p25 p26 p28
  have k512:c 21 = 2 → c 34 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k506 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a1)
   let p2:=fun hu=>k120 hu p1
   let p3:=fun hu=>k314 a0 hu
   let p4:=nn (fun hu=>k58 p2 hu p3)
   let p5:=fun hu=>k291 hu p4
   let p6:=fun hu=>k306 p1 hu
   let p7:=fun hu=>k276 p4 hu
   let p8:=nn (fun hu=>k74 p6 p7 hu)
   let p9:=fun hu=>k184 hu p8
   let p10:=nn (fun hu=>k53 hu p5 p9)
   let p11:=fun hu=>k297 hu p10
   let p12:=fun hu=>k241 hu p4
   let p13:=fun hu=>k332 a0 hu
   let p14:=nn (fun hu=>k52 hu p12 p13)
   let p15:=fun hu=>k203 p14 hu
   let p16:=fun hu=>k363 hu p8
   let p17:=nn (fun hu=>k63 p15 hu p16)
   let p18:=fun hu=>k237 hu p17
   let p19:=fun hu=>k319 hu p8
   k11 p11 p18 p19
  have k513:c 12 = 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 3 ≠ 2 → c 45 ≠ 0 → c 21 ≠ 2 → c 43 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k375 hu
   let p2:=fun hu=>k315 a0 hu
   let p3:=nn (fun hu=>k68 p1 p2 hu)
   let p4:=fun hu=>k296 hu p3
   let p5:=nn (fun hu=>k21 hu p0 p4)
   let p6:=fun hu=>k255 p5 hu
   let p7:=fun hu=>k139 hu p3
   let p8:=fun hu=>k382 hu p7
   let p9:=nn (fun hu=>k32 p8 hu a5)
   let p10:=fun hu=>k195 p9 hu
   let p11:=nn (fun hu=>k75 a6 p10 hu)
   let p12:=fun hu=>k229 p11 hu
   let p13:=nn (fun hu=>k83 p6 hu p12)
   let p14:=fun hu=>k130 p13 hu
   let p15:=nn (fun hu=>k91 hu p14 a1)
   let p16:=fun hu=>k168 a0 hu
   let p17:=fun hu=>k19 a0 hu
   let p18:=fun hu=>k441 hu p16 p17
   let p19:=fun hu=>k356 p9 hu
   let p20:=nn (fun hu=>k66 hu p19 p7)
   let p21:=fun hu=>k224 p20 hu
   let p22:=fun hu=>k347 a0 hu
   let p23:=nn (fun hu=>k96 p21 p22 hu)
   let p24:=fun hu=>k217 hu p23
   let p25:=nn (fun hu=>k395 a7 p18 hu a4 p24)
   let p26:=fun hu=>k42 hu p25
   k415 p15 p26 a3 a2 p18
  have k514:c 49 = 0 → c 12 ≠ 1 → c 31 ≠ 1 → c 37 ≠ 2 → c 3 ≠ 2 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k320 hu a0
   let p1:=nn (fun hu=>k7 p0 hu a4)
   let p2:=fun hu=>k127 p1 hu
   let p3:=fun hu=>k393 hu p2 a3
   let p4:=nn (fun hu=>k415 a0 hu a4 a2 p3)
   k505 p4 p3 a1 a5
  have k515:c 46 = 2 → c 21 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k256 hu a0
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k370 p2 hu
   let p4:=fun hu=>k229 hu a0
   let p5:=nn (fun hu=>k75 a2 hu p4)
   let p6:=fun hu=>k195 hu p5
   k32 p3 p6 a1
  have k516:c 31 = 1 → c 3 ≠ 2 → c 45 ≠ 0 → c 41 = 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k110 hu a0
   let p1:=fun hu=>k106 a3 hu
   let p2:=nn (fun hu=>k511 a0 hu a1 a2 p1 a4)
   let p3:=fun hu=>k144 hu p2
   let p4:=nn (fun hu=>k22 hu p0 p3)
   let p5:=fun hu=>k126 hu p4
   let p6:=fun hu=>k309 hu a3
   let p7:=fun hu=>k220 p2 hu
   let p8:=nn (fun hu=>k69 p6 hu p7)
   let p9:=fun hu=>k261 hu p8
   k7 p5 p9 a1
  have k517:c 49 ≠ 0 → c 49 ≠ 2 → c 22 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k91 a0 hu a1)
   let p1:=fun hu=>k174 hu p0
   let p2:=fun hu=>k478 hu a3 a0
   k34 a2 p1 p2
  have k518:c 3 ≠ 2 → c 35 = 0 → c 22 ≠ 0 → c 21 ≠ 2 → c 41 = 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k243 hu a1
   let p1:=fun hu=>k114 a1 hu
   let p2:=fun hu=>k516 hu a0 p1 a4 a5
   let p3:=nn (fun hu=>k54 p0 p2 hu)
   let p4:=fun hu=>k254 p3 hu
   let p5:=fun hu=>k106 a4 hu
   let p6:=fun hu=>k515 hu a3 p5
   let p7:=nn (fun hu=>k517 hu p4 a2 p6)
   let p8:=fun hu=>k513 hu p4 p2 a0 p1 a3 p5 a5
   let p9:=fun hu=>k341 a5 hu
   let p10:=nn (fun hu=>k514 p7 p8 p2 hu a0 p9)
   let p11:=fun hu=>k220 p10 hu
   let p12:=fun hu=>k92 p7 hu
   let p13:=fun hu=>k320 hu p7
   let p14:=fun hu=>k65 hu p10
   let p15:=fun hu=>k73 a4 hu
   k495 p11 p12 p2 p13 p14 p15 p6 p5
  have k519:c 3 = 2 → c 22 ≠ 0 → c 46 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k322 a0 hu
   let p1:=nn (fun hu=>k517 hu p0 a1 a2)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k295 a0 hu
   let p4:=nn (fun hu=>k75 a3 hu p3)
   let p5:=fun hu=>k228 p4 hu
   k83 p2 p5 a2
  have k520:c 44 = 2 → c 21 ≠ 2 → c 41 = 0 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k163 hu a0
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k213 p2 hu
   let p4:=fun hu=>k344 a3 hu
   let p5:=fun hu=>k3 hu a3
   let p6:=fun hu=>k500 a0 p4 hu p5
   let p7:=fun hu=>k391 hu p3 p6
   let p8:=fun hu=>k106 a2 hu
   let p9:=fun hu=>k515 hu a1 p8
   let p10:=fun hu=>k519 hu p7 p9 p8
   let p11:=fun hu=>k518 p10 hu p7 a1 a2 a3
   let p12:=fun hu=>k509 hu a0 a3
   let p13:=nn (fun hu=>k60 p11 hu p12)
   let p14:=fun hu=>k334 hu p13
   let p15:=nn (fun hu=>k34 p7 p14 hu)
   let p16:=nn (fun hu=>k478 p15 p9 hu)
   let p17:=fun hu=>k244 hu p13
   let p18:=fun hu=>k320 hu p16
   let p19:=nn (fun hu=>k7 p18 hu p10)
   let p20:=fun hu=>k127 p19 hu
   let p21:=fun hu=>k309 hu a2
   let p22:=fun hu=>k261 p19 hu
   let p23:=nn (fun hu=>k69 p21 p22 hu)
   let p24:=fun hu=>k220 hu p23
   let p25:=fun hu=>k393 hu p20 p24
   let p26:=nn (fun hu=>k415 p16 hu p10 p17 p25)
   let p27:=fun hu=>k341 a3 hu
   let p28:=nn (fun hu=>k505 p26 p25 hu p27)
   let p29:=fun hu=>k175 p15 hu
   let p30:=nn (fun hu=>k513 p28 p29 p17 p10 hu a1 p8 a3)
   k221 p26 p30
  have k521:c 31 ≠ 1 → c 37 ≠ 2 → c 49 = 0 → c 21 ≠ 2 → c 43 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k173 hu a2
   let p1:=fun hu=>k515 hu a3 a4
   let p2:=fun hu=>k519 hu p0 p1 a4
   let p3:=fun hu=>k320 hu a2
   let p4:=nn (fun hu=>k7 p3 hu p2)
   let p5:=fun hu=>k127 p4 hu
   let p6:=fun hu=>k393 hu p5 a1
   let p7:=nn (fun hu=>k415 a2 hu p2 a0 p6)
   let p8:=fun hu=>k341 a5 hu
   let p9:=nn (fun hu=>k505 p7 p6 hu p8)
   let p10:=fun hu=>k93 a2 hu
   let p11:=nn (fun hu=>k513 p9 p10 a0 p2 hu a3 a4 a5)
   k221 p7 p11
  have k522:c 49 = 0 → c 21 ≠ 2 → c 8 ≠ 2 → c 41 = 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k268 a4 hu
   let p1:=fun hu=>k173 hu a0
   let p2:=fun hu=>k106 a3 hu
   let p3:=fun hu=>k515 hu a1 p2
   let p4:=fun hu=>k519 hu p1 p3 p2
   let p5:=fun hu=>k518 p4 hu p1 a1 a3 a4
   let p6:=fun hu=>k309 hu a3
   let p7:=fun hu=>k320 hu a0
   let p8:=nn (fun hu=>k7 p7 hu p4)
   let p9:=fun hu=>k261 p8 hu
   let p10:=nn (fun hu=>k69 p6 p9 hu)
   let p11:=fun hu=>k220 hu p10
   let p12:=nn (fun hu=>k521 hu p11 a0 a1 p2 a4)
   let p13:=fun hu=>k244 p12 hu
   let p14:=nn (fun hu=>k60 p5 p13 hu)
   let p15:=fun hu=>k212 p14 hu
   let p16:=nn (fun hu=>k95 hu p0 p15)
   let p17:=fun hu=>k179 hu p16
   let p18:=fun hu=>k335 hu p14
   let p19:=nn (fun hu=>k34 p1 hu p18)
   let p20:=fun hu=>k208 p19 hu
   let p21:=nn (fun hu=>k85 p17 p20 hu)
   let p22:=fun hu=>k3 hu a4
   let p23:=fun hu=>k344 a4 hu
   let p24:=fun hu=>k520 hu a1 a3 a4
   let p25:=fun hu=>k101 p10 hu
   let p26:=nn (fun hu=>k502 p24 p25 hu)
   let p27:=fun hu=>k328 hu p26
   let p28:=fun hu=>k189 hu p26
   let p29:=nn (fun hu=>k12 hu p28 a2)
   let p30:=fun hu=>k257 p29 hu
   let p31:=nn (fun hu=>k20 p30 p23 hu)
   let p32:=fun hu=>k283 p31 hu
   let p33:=nn (fun hu=>k45 hu p27 p32)
   let p34:=fun hu=>k197 hu p33
   k430 p21 p22 p23 p34 p32
  have k523:c 44 = 1 → c 50 ≠ 2 → c 49 ≠ 0 → c 46 ≠ 2 → c 8 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k3 hu a5
   let p1:=fun hu=>k344 a5 hu
   let p2:=fun hu=>k328 hu a0
   let p3:=fun hu=>k189 hu a0
   let p4:=nn (fun hu=>k12 hu p3 a4)
   let p5:=fun hu=>k257 p4 hu
   let p6:=nn (fun hu=>k20 p5 p1 hu)
   let p7:=fun hu=>k283 p6 hu
   let p8:=nn (fun hu=>k45 hu p2 p7)
   let p9:=fun hu=>k197 hu p8
   let p10:=nn (fun hu=>k429 hu a3 a2 p0 p1 p9 p7 a1)
   k430 p10 p0 p1 p9 p7
  have k524:c 44 ≠ 1 → c 44 ≠ 2 → c 8 ≠ 2 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k77 hu a0 a1)
   let p1:=fun hu=>k188 hu p0
   let p2:=nn (fun hu=>k12 p1 hu a2)
   let p3:=fun hu=>k373 p2 hu
   let p4:=nn (fun hu=>k502 a1 hu a0)
   let p5:=fun hu=>k286 hu p4
   k36 a3 p3 p5
  have k525:c 21 ≠ 2 → c 8 ≠ 2 → c 41 = 0 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k520 hu a0 a2 a3
   let p1:=fun hu=>k117 hu a2
   let p2:=nn (fun hu=>k524 hu p0 a1 p1)
   let p3:=fun hu=>k328 hu p2
   let p4:=fun hu=>k189 hu p2
   let p5:=nn (fun hu=>k12 hu p4 a1)
   let p6:=fun hu=>k257 p5 hu
   let p7:=fun hu=>k344 a3 hu
   let p8:=nn (fun hu=>k20 p6 p7 hu)
   let p9:=fun hu=>k283 p8 hu
   let p10:=nn (fun hu=>k45 hu p3 p9)
   let p11:=fun hu=>k197 hu p10
   let p12:=fun hu=>k522 hu a0 a1 a2 a3
   let p13:=fun hu=>k106 a2 hu
   let p14:=fun hu=>k515 hu a0 p13
   let p15:=nn (fun hu=>k523 p2 hu p12 p14 a1 a3)
   let p16:=fun hu=>k181 hu p15
   let p17:=fun hu=>k391 hu p11 p16
   let p18:=fun hu=>k519 hu p17 p14 p13
   let p19:=fun hu=>k518 p18 hu p17 a0 a2 a3
   let p20:=fun hu=>k478 hu p14 p12
   let p21:=nn (fun hu=>k34 p17 hu p20)
   let p22:=fun hu=>k334 p21 hu
   let p23:=fun hu=>k212 hu p15
   k60 p19 p22 p23
  have k526:c 41 = 0 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k309 hu a0
   let p1:=fun hu=>k230 hu a0
   let p2:=fun hu=>k117 hu a0
   let p3:=fun hu=>k165 a2 hu
   let p4:=fun hu=>k501 hu p2 a1 p3
   let p5:=nn (fun hu=>k525 hu p4 a0 a2)
   let p6:=nn (fun hu=>k512 p5 hu)
   let p7:=fun hu=>k134 hu p6
   let p8:=nn (fun hu=>k47 p1 hu p7)
   let p9:=fun hu=>k171 hu p8
   let p10:=fun hu=>k148 p8 hu
   let p11:=nn (fun hu=>k97 hu p10 a1)
   let p12:=fun hu=>k287 hu p11
   let p13:=fun hu=>k136 a2 hu
   let p14:=nn (fun hu=>k31 p12 p13 hu)
   let p15:=fun hu=>k152 hu p14
   let p16:=nn (fun hu=>k16 hu p9 p15)
   let p17:=fun hu=>k367 p16 hu
   let p18:=fun hu=>k357 p5 hu
   let p19:=nn (fun hu=>k66 p17 hu p18)
   let p20:=fun hu=>k225 p19 hu
   let p21:=fun hu=>k233 p16 hu
   let p22:=fun hu=>k365 a2 hu
   let p23:=nn (fun hu=>k25 p21 p22 hu)
   let p24:=fun hu=>k202 p23 hu
   let p25:=nn (fun hu=>k96 hu p20 p24)
   let p26:=fun hu=>k346 hu p25
   let p27:=fun hu=>k375 hu
   let p28:=fun hu=>k138 p19 hu
   let p29:=nn (fun hu=>k68 p27 p28 hu)
   let p30:=fun hu=>k316 hu p29
   let p31:=nn (fun hu=>k18 p26 hu p30)
   let p32:=fun hu=>k168 p31 hu
   let p33:=fun hu=>k215 hu p25
   let p34:=fun hu=>k304 a2 hu
   let p35:=nn (fun hu=>k17 p33 p34 hu)
   let p36:=fun hu=>k351 p35 hu
   let p37:=nn (fun hu=>k50 hu p32 p36)
   let p38:=fun hu=>k246 hu p37
   let p39:=fun hu=>k441 hu p32 p30
   let p40:=nn (fun hu=>k4 p38 hu p39)
   let p41:=fun hu=>k157 p40 hu
   let p42:=fun hu=>k301 p40 hu
   let p43:=fun hu=>k102 hu p37
   let p44:=fun hu=>k341 a2 hu
   let p45:=nn (fun hu=>k29 p43 p44 hu)
   let p46:=fun hu=>k325 p45 hu
   let p47:=nn (fun hu=>k41 hu p42 p46)
   let p48:=fun hu=>k176 p47 hu
   let p49:=fun hu=>k33 hu p5
   let p50:=fun hu=>k488 hu p41 p48 p8 p49
   let p51:=fun hu=>k377 hu
   let p52:=fun hu=>k338 p31 hu
   let p53:=nn (fun hu=>k57 p51 p52 hu)
   let p54:=fun hu=>k251 p53 hu
   let p55:=nn (fun hu=>k64 p50 hu p54)
   let p56:=fun hu=>k219 p55 hu
   let p57:=nn (fun hu=>k69 p0 p56 hu)
   let p58:=fun hu=>k73 a0 hu
   let p59:=nn (fun hu=>k446 p57 p58 hu p49 p7)
   let p60:=fun hu=>k262 hu p57
   let p61:=fun hu=>k482 hu p60 p48 p41
   let p62:=fun hu=>k106 a0 hu
   let p63:=fun hu=>k196 p5 hu
   let p64:=nn (fun hu=>k75 p62 hu p63)
   let p65:=nn (fun hu=>k386 p64 hu p49)
   let p66:=fun hu=>k131 p65 hu
   let p67:=nn (fun hu=>k91 hu p61 p66)
   k320 p59 p67
  have k527:c 41 = 2 → c 23 ≠ 0 → c 21 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k119 hu a0
   let p1:=nn (fun hu=>k36 a1 hu p0)
   let p2:=fun hu=>k359 p1 hu
   let p3:=nn (fun hu=>k97 hu p2 a3)
   let p4:=fun hu=>k147 hu p3
   let p5:=fun hu=>k232 hu a0
   let p6:=nn (fun hu=>k47 p4 hu p5)
   let p7:=fun hu=>k171 hu p6
   let p8:=fun hu=>k287 hu p3
   let p9:=fun hu=>k136 a4 hu
   let p10:=nn (fun hu=>k31 p8 p9 hu)
   let p11:=fun hu=>k152 hu p10
   let p12:=nn (fun hu=>k16 hu p7 p11)
   let p13:=fun hu=>k367 p12 hu
   let p14:=fun hu=>k357 a2 hu
   let p15:=nn (fun hu=>k66 p13 hu p14)
   let p16:=fun hu=>k225 p15 hu
   let p17:=fun hu=>k233 p12 hu
   let p18:=fun hu=>k365 a4 hu
   let p19:=nn (fun hu=>k25 p17 p18 hu)
   let p20:=fun hu=>k202 p19 hu
   let p21:=nn (fun hu=>k96 hu p16 p20)
   let p22:=fun hu=>k346 hu p21
   let p23:=fun hu=>k375 hu
   let p24:=fun hu=>k138 p15 hu
   let p25:=nn (fun hu=>k68 p23 p24 hu)
   let p26:=fun hu=>k316 hu p25
   let p27:=nn (fun hu=>k18 p22 hu p26)
   let p28:=fun hu=>k168 p27 hu
   let p29:=fun hu=>k215 hu p21
   let p30:=fun hu=>k304 a4 hu
   let p31:=nn (fun hu=>k17 p29 p30 hu)
   let p32:=fun hu=>k351 p31 hu
   let p33:=nn (fun hu=>k50 hu p28 p32)
   let p34:=fun hu=>k246 hu p33
   let p35:=fun hu=>k441 hu p28 p26
   let p36:=nn (fun hu=>k4 p34 hu p35)
   let p37:=fun hu=>k301 p36 hu
   let p38:=fun hu=>k102 hu p33
   let p39:=fun hu=>k341 a4 hu
   let p40:=nn (fun hu=>k29 p38 p39 hu)
   let p41:=fun hu=>k325 p40 hu
   let p42:=nn (fun hu=>k41 hu p37 p41)
   let p43:=fun hu=>k373 hu p1
   let p44:=fun hu=>k311 hu a0
   let p45:=fun hu=>k401 hu p43 p44 p0
   let p46:=fun hu=>k377 hu
   let p47:=fun hu=>k338 p27 hu
   let p48:=nn (fun hu=>k57 p46 p47 hu)
   let p49:=fun hu=>k251 p48 hu
   let p50:=nn (fun hu=>k64 hu p45 p49)
   let p51:=fun hu=>k157 p36 hu
   let p52:=fun hu=>k33 hu a2
   let p53:=nn (fun hu=>k488 p50 p51 hu p6 p52)
   k176 p42 p53
  have k528:c 23 ≠ 0 → c 3 ≠ 1 → c 31 ≠ 1 → c 49 ≠ 2 → c 21 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k526 hu a5 a6
   let p1:=fun hu=>k527 hu a0 a4 a5 a6
   let p2:=nn (fun hu=>k72 p0 hu p1)
   let p3:=fun hu=>k231 hu p2
   let p4:=nn (fun hu=>k512 a4 hu)
   let p5:=fun hu=>k134 hu p4
   let p6:=nn (fun hu=>k47 hu p3 p5)
   let p7:=fun hu=>k170 hu p6
   let p8:=fun hu=>k310 hu p2
   let p9:=fun hu=>k107 p2 hu
   let p10:=fun hu=>k196 a4 hu
   let p11:=nn (fun hu=>k75 hu p9 p10)
   let p12:=fun hu=>k293 hu p11
   let p13:=nn (fun hu=>k7 p12 a1 hu)
   let p14:=fun hu=>k262 p13 hu
   let p15:=nn (fun hu=>k69 hu p8 p14)
   let p16:=fun hu=>k379 hu
   let p17:=fun hu=>k99 p15 hu
   let p18:=fun hu=>k118 hu p2
   let p19:=nn (fun hu=>k36 a0 p18 hu)
   let p20:=fun hu=>k286 p19 hu
   let p21:=nn (fun hu=>k87 p17 hu p20)
   let p22:=fun hu=>k263 hu p21
   let p23:=nn (fun hu=>k6 p16 p22 hu)
   let p24:=fun hu=>k141 p23 hu
   let p25:=fun hu=>k421 p21 p12 hu
   let p26:=nn (fun hu=>k411 p15 hu a2 p24 p25 a3)
   let p27:=fun hu=>k341 a6 hu
   let p28:=nn (fun hu=>k505 p26 p25 hu p27)
   let p29:=fun hu=>k347 p28 hu
   let p30:=fun hu=>k192 a6 hu
   let p31:=fun hu=>k3 hu a6
   let p32:=nn (fun hu=>k433 p12 a2 p30 a3 p31 p21 hu)
   let p33:=fun hu=>k217 p32 hu
   let p34:=nn (fun hu=>k96 hu p29 p33)
   let p35:=fun hu=>k224 hu p34
   let p36:=fun hu=>k357 a4 hu
   let p37:=nn (fun hu=>k66 p35 hu p36)
   let p38:=fun hu=>k368 hu p37
   let p39:=fun hu=>k200 hu p34
   let p40:=fun hu=>k365 a6 hu
   let p41:=nn (fun hu=>k25 p39 p40 hu)
   let p42:=fun hu=>k235 hu p41
   k16 p7 p38 p42
  have k529:c 51 = 0 → c 9 ≠ 0 → c 38 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 hu a0
   let p1:=nn (fun hu=>k66 p0 hu a2)
   let p2:=fun hu=>k368 hu p1
   let p3:=fun hu=>k200 hu a0
   let p4:=nn (fun hu=>k25 p3 a3 hu)
   let p5:=fun hu=>k235 hu p4
   k16 a1 p2 p5
  have k530:c 3 = 0 → c 40 ≠ 1 → c 43 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=nn (fun hu=>k75 p0 hu a2)
   let p2:=fun hu=>k107 hu p1
   let p3:=fun hu=>k260 a0 hu
   let p4:=nn (fun hu=>k69 p3 a1 hu)
   let p5:=fun hu=>k311 p4 hu
   k72 a3 p2 p5
  have k531:c 46 = 2 → c 49 ≠ 0 → c 21 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k113 hu a0
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k270 p2 hu
   let p4:=fun hu=>k131 a0 hu
   let p5:=nn (fun hu=>k91 a1 hu p4)
   let p6:=fun hu=>k321 hu p5
   let p7:=fun hu=>k253 hu p5
   let p8:=nn (fun hu=>k528 hu p6 p7 p4 a2 a3 a4)
   let p9:=fun hu=>k372 hu p8
   let p10:=fun hu=>k344 a4 hu
   let p11:=fun hu=>k124 a4 hu
   let p12:=fun hu=>k196 a2 hu
   let p13:=fun hu=>k33 hu a2
   let p14:=nn (fun hu=>k440 p5 hu p12 p13)
   let p15:=fun hu=>k209 p14 hu
   let p16:=fun hu=>k38 p8 hu
   let p17:=nn (fun hu=>k423 p3 hu p9 p10 p11 p15 p16)
   let p18:=fun hu=>k100 hu p17
   let p19:=fun hu=>k526 hu a3 a4
   let p20:=fun hu=>k530 hu p18 p12 p19
   let p21:=nn (fun hu=>k7 p20 p6 hu)
   let p22:=fun hu=>k262 p21 hu
   let p23:=nn (fun hu=>k69 hu p18 p22)
   let p24:=fun hu=>k379 hu
   let p25:=fun hu=>k263 hu p17
   let p26:=nn (fun hu=>k6 p24 p25 hu)
   let p27:=fun hu=>k141 p26 hu
   let p28:=fun hu=>k421 p17 p20 hu
   let p29:=nn (fun hu=>k411 p23 hu p7 p27 p28 p4)
   let p30:=fun hu=>k341 a4 hu
   let p31:=nn (fun hu=>k505 p29 p28 hu p30)
   let p32:=fun hu=>k358 p8 hu
   let p33:=nn (fun hu=>k97 p32 hu a3)
   let p34:=fun hu=>k148 hu p33
   let p35:=nn (fun hu=>k512 a2 hu)
   let p36:=fun hu=>k134 hu p35
   let p37:=nn (fun hu=>k47 hu p34 p36)
   let p38:=fun hu=>k170 hu p37
   let p39:=fun hu=>k357 a2 hu
   let p40:=fun hu=>k365 a4 hu
   let p41:=fun hu=>k529 hu p38 p39 p40
   let p42:=fun hu=>k192 a4 hu
   let p43:=fun hu=>k3 hu a4
   let p44:=nn (fun hu=>k433 p20 p7 p42 p4 p43 p17 hu)
   let p45:=fun hu=>k217 p44 hu
   let p46:=nn (fun hu=>k96 p41 hu p45)
   k347 p31 p46
  have k532:c 31 = 0 → c 48 ≠ 0 → c 40 ≠ 2 → c 3 ≠ 0 → c 49 ≠ 1 → c 22 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k379 hu
   let p2:=nn (fun hu=>k494 a0 a2 a4 a3 hu)
   let p3:=fun hu=>k140 hu p2
   let p4:=nn (fun hu=>k6 p1 p3 hu)
   let p5:=fun hu=>k326 p4 hu
   let p6:=nn (fun hu=>k28 hu p0 p5)
   let p7:=fun hu=>k213 p6 hu
   let p8:=nn (fun hu=>k398 p4 hu a1)
   let p9:=fun hu=>k344 a6 hu
   let p10:=fun hu=>k3 hu a6
   let p11:=fun hu=>k500 p8 p9 hu p10
   let p12:=fun hu=>k391 hu p7 p11
   let p13:=fun hu=>k243 a0 hu
   let p14:=fun hu=>k509 hu p8 a6
   let p15:=nn (fun hu=>k60 p13 hu p14)
   let p16:=fun hu=>k334 hu p15
   k34 p12 p16 a5
  have k533:c 27 = 1 → c 21 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k526 hu a2 a3
   let p1:=fun hu=>k231 a0 hu
   let p2:=nn (fun hu=>k72 p0 p1 hu)
   let p3:=fun hu=>k148 a0 hu
   let p4:=nn (fun hu=>k97 hu p3 a2)
   let p5:=fun hu=>k358 hu p4
   k527 p2 p5 a1 a2 a3
  have k534:c 48 ≠ 2 → c 48 ≠ 0 → c 3 ≠ 2 → c 46 ≠ 2 → c 51 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k379 hu
   let p1:=nn (fun hu=>k87 a1 hu a0)
   let p2:=fun hu=>k263 hu p1
   let p3:=nn (fun hu=>k6 p0 p2 hu)
   let p4:=fun hu=>k273 hu p1
   let p5:=nn (fun hu=>k502 hu a0 p4)
   let p6:=nn (fun hu=>k510 a4 a3 a2 hu p1 p5 a5)
   k141 p3 p6
  have k535:c 40 = 0 → c 3 ≠ 0 → c 46 ≠ 2 → c 49 ≠ 0 → c 23 ≠ 1 → c 51 ≠ 0 → c 21 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k192 a7 hu
   let p1:=fun hu=>k478 hu a2 a3
   let p2:=fun hu=>k379 hu
   let p3:=fun hu=>k99 a0 hu
   let p4:=fun hu=>k455 hu a3 p1 a6
   let p5:=nn (fun hu=>k534 hu p3 p4 a2 a5 a7)
   let p6:=fun hu=>k264 hu p5
   let p7:=nn (fun hu=>k6 p2 hu p6)
   let p8:=fun hu=>k140 p7 hu
   let p9:=nn (fun hu=>k460 a3 hu p0 p1 p8 a0 a1 a6)
   let p10:=fun hu=>k333 hu p9
   let p11:=fun hu=>k90 hu p5
   let p12:=fun hu=>k286 hu p5
   let p13:=nn (fun hu=>k36 hu a4 p12)
   let p14:=fun hu=>k372 hu p13
   let p15:=fun hu=>k344 a7 hu
   let p16:=fun hu=>k124 a7 hu
   let p17:=nn (fun hu=>k423 p10 p11 p14 p15 p16 hu p12)
   let p18:=fun hu=>k210 p9 hu
   let p19:=fun hu=>k268 a7 hu
   let p20:=nn (fun hu=>k95 p18 p19 hu)
   k181 p17 p20
  have k536:c 47 = 2 → c 8 ≠ 2 → c 48 ≠ 2 → c 46 ≠ 2 → c 49 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k344 a5 hu
   let p1:=fun hu=>k3 hu a5
   let p2:=fun hu=>k500 hu p0 a0 p1
   let p3:=nn (fun hu=>k502 p2 a2 hu)
   let p4:=fun hu=>k181 a0 hu
   k523 p3 p4 a4 a3 a1 a5
  have k537:c 50 ≠ 2 → c 8 ≠ 2 → c 48 ≠ 2 → c 46 ≠ 2 → c 49 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k523 hu a0 a4 a3 a1 a5
   let p2:=nn (fun hu=>k502 hu a2 p1)
   let p3:=fun hu=>k163 hu p2
   let p4:=nn (fun hu=>k28 hu p0 p3)
   let p5:=fun hu=>k536 hu a1 a2 a3 a4 a5
   let p6:=fun hu=>k3 hu a5
   let p7:=fun hu=>k344 a5 hu
   let p8:=fun hu=>k329 hu p2
   let p9:=nn (fun hu=>k429 p5 a3 a4 p6 p7 hu p8 a0)
   k213 p4 p9
  have k538:c 35 = 0 → c 1 ≠ 2 → c 37 ≠ 2 → c 31 ≠ 2 → c 51 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k243 hu a0
   let p1:=nn (fun hu=>k54 p0 hu a3)
   let p2:=fun hu=>k114 a0 hu
   let p3:=fun hu=>k192 a5 hu
   let p4:=nn (fun hu=>k80 p2 p3 hu)
   let p5:=fun hu=>k223 hu p4
   let p6:=fun hu=>k341 a5 hu
   let p7:=nn (fun hu=>k503 p1 p5 hu a2 p6)
   let p8:=fun hu=>k347 p7 hu
   let p9:=fun hu=>k177 hu p1
   let p10:=nn (fun hu=>k395 a5 a1 p9 p2 hu)
   let p11:=fun hu=>k217 p10 hu
   k96 a4 p8 p11
  have k539:c 49 ≠ 0 → c 21 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k531 hu a0 a1 a2 a3
   let p1:=fun hu=>k33 hu a1
   let p2:=fun hu=>k386 hu p0 p1
   let p3:=fun hu=>k196 a1 hu
   let p4:=nn (fun hu=>k75 hu p2 p3)
   let p5:=fun hu=>k293 hu p4
   let p6:=fun hu=>k478 hu p0 a0
   let p7:=fun hu=>k455 hu a0 p6 p1
   let p8:=nn (fun hu=>k7 p5 hu p7)
   let p9:=fun hu=>k127 p8 hu
   let p10:=fun hu=>k533 hu a1 a2 a3
   let p11:=nn (fun hu=>k512 a1 hu)
   let p12:=fun hu=>k134 hu p11
   let p13:=nn (fun hu=>k47 hu p10 p12)
   let p14:=fun hu=>k147 p13 hu
   let p15:=nn (fun hu=>k97 p14 hu a2)
   let p16:=fun hu=>k359 hu p15
   let p17:=fun hu=>k170 hu p13
   let p18:=fun hu=>k357 a1 hu
   let p19:=fun hu=>k365 a3 hu
   let p20:=fun hu=>k529 hu p17 p18 p19
   let p21:=fun hu=>k535 hu p5 p0 a0 p16 p20 p1 a3
   let p22:=fun hu=>k261 p8 hu
   let p23:=nn (fun hu=>k69 p21 p22 hu)
   let p24:=fun hu=>k220 hu p23
   let p25:=fun hu=>k393 hu p9 p24
   let p26:=nn (fun hu=>k405 p0 hu p3 p1)
   let p27:=fun hu=>k130 p26 hu
   let p28:=nn (fun hu=>k91 a0 p27 hu)
   let p29:=fun hu=>k254 hu p28
   let p30:=fun hu=>k538 hu p25 p24 p29 p20 a3
   let p31:=fun hu=>k101 p23 hu
   let p32:=nn (fun hu=>k534 p31 hu p7 p0 p20 a3)
   let p33:=fun hu=>k284 hu p32
   let p34:=fun hu=>k165 a3 hu
   let p35:=fun hu=>k501 hu p33 a2 p34
   let p36:=nn (fun hu=>k537 hu p35 p31 p0 a0 a3)
   let p37:=fun hu=>k212 hu p36
   let p38:=nn (fun hu=>k60 p30 hu p37)
   let p39:=fun hu=>k334 hu p38
   let p40:=nn (fun hu=>k34 hu p39 p6)
   let p41:=fun hu=>k536 hu p35 p31 p0 a0 a3
   let p42:=nn (fun hu=>k391 p40 hu p41)
   let p43:=fun hu=>k213 hu p42
   let p44:=fun hu=>k378 hu
   let p45:=nn (fun hu=>k28 p43 p44 hu)
   let p46:=fun hu=>k163 p45 hu
   let p47:=nn (fun hu=>k502 p46 p31 hu)
   let p48:=fun hu=>k189 hu p47
   let p49:=nn (fun hu=>k12 hu p48 p35)
   let p50:=fun hu=>k257 p49 hu
   let p51:=fun hu=>k344 a3 hu
   let p52:=fun hu=>k197 p42 hu
   let p53:=fun hu=>k328 hu p47
   let p54:=nn (fun hu=>k45 p52 p53 hu)
   let p55:=fun hu=>k283 hu p54
   k20 p50 p51 p55
  have k540:c 31 ≠ 1 → c 40 = 2 → c 49 = 0 → c 51 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k320 hu a2
   let p1:=fun hu=>k262 hu a1
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k127 p2 hu
   let p4:=fun hu=>k220 hu a1
   let p5:=fun hu=>k393 hu p3 p4
   let p6:=nn (fun hu=>k415 a2 hu p1 a0 p5)
   let p7:=fun hu=>k42 p6 hu
   let p8:=fun hu=>k221 p6 hu
   let p9:=fun hu=>k341 a4 hu
   let p10:=nn (fun hu=>k514 a2 hu a0 p4 p1 p9)
   let p11:=fun hu=>k347 p10 hu
   let p12:=nn (fun hu=>k96 a3 p11 hu)
   let p13:=fun hu=>k217 hu p12
   k395 a4 p5 p7 p8 p13
  have k541:c 35 = 2 → c 41 = 1 → c 48 ≠ 2 → c 40 ≠ 0 → c 22 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k509 a0 hu a5
   let p1:=nn (fun hu=>k502 p0 a2 hu)
   let p2:=fun hu=>k189 hu p1
   let p3:=fun hu=>k273 p1 hu
   let p4:=nn (fun hu=>k438 a1 a3 p3 hu)
   let p5:=fun hu=>k374 hu p4
   let p6:=nn (fun hu=>k12 hu p2 p5)
   let p7:=fun hu=>k257 p6 hu
   let p8:=fun hu=>k344 a5 hu
   let p9:=fun hu=>k124 a5 hu
   let p10:=fun hu=>k268 a5 hu
   let p11:=fun hu=>k212 a0 hu
   let p12:=nn (fun hu=>k95 hu p10 p11)
   let p13:=fun hu=>k179 hu p12
   let p14:=fun hu=>k335 hu a0
   let p15:=nn (fun hu=>k34 a4 hu p14)
   let p16:=fun hu=>k208 p15 hu
   let p17:=nn (fun hu=>k85 p13 p16 hu)
   let p18:=fun hu=>k161 hu p17
   let p19:=nn (fun hu=>k27 hu p9 p18)
   let p20:=fun hu=>k153 p19 hu
   let p21:=fun hu=>k328 hu p1
   let p22:=nn (fun hu=>k45 p20 p21 hu)
   let p23:=fun hu=>k283 hu p22
   k20 p7 p8 p23
  have k542:c 40 = 2 → c 49 = 0 → c 51 ≠ 0 → c 27 ≠ 2 → c 21 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k540 hu a0 a1 a2 a5)
   let p1:=fun hu=>k110 hu p0
   let p2:=fun hu=>k220 hu a0
   let p3:=fun hu=>k393 hu p1 p2
   let p4:=fun hu=>k56 p0 hu
   let p5:=fun hu=>k538 hu p3 p2 p4 a2 a5
   let p6:=fun hu=>k244 p0 hu
   let p7:=fun hu=>k320 hu a1
   let p8:=nn (fun hu=>k446 a0 hu p7 a4 a3)
   let p9:=fun hu=>k101 a0 hu
   let p10:=fun hu=>k70 hu a0
   let p11:=fun hu=>k173 hu a1
   let p12:=fun hu=>k541 hu p8 p9 p10 p11 a5
   k60 p5 p6 p12
  have k543:c 48 ≠ 2 → c 35 = 2 → c 21 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k526 hu a3 a4
   let p1:=fun hu=>k509 a1 hu a4
   let p2:=nn (fun hu=>k502 p1 a0 hu)
   let p3:=fun hu=>k273 p2 hu
   let p4:=nn (fun hu=>k87 hu p3 a0)
   let p5:=fun hu=>k99 hu p4
   let p6:=nn (fun hu=>k539 hu a2 a3 a4)
   let p7:=fun hu=>k173 hu p6
   let p8:=fun hu=>k541 a1 hu a0 p5 p7 a4
   let p9:=fun hu=>k284 hu p4
   let p10:=fun hu=>k527 hu p9 a2 a3 a4
   k72 p0 p8 p10
  have k544:c 35 = 2 → c 35 ≠ 1 → c 21 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k539 hu a2 a3 a4)
   let p1:=fun hu=>k252 hu p0
   let p2:=fun hu=>k192 a4 hu
   let p3:=fun hu=>k116 a0 hu
   let p4:=nn (fun hu=>k80 hu p2 p3)
   let p5:=fun hu=>k221 hu p4
   let p6:=fun hu=>k245 hu a0
   let p7:=fun hu=>k379 hu
   let p8:=nn (fun hu=>k543 hu a0 a2 a3 a4)
   let p9:=fun hu=>k264 hu p8
   let p10:=nn (fun hu=>k6 p7 hu p9)
   let p11:=fun hu=>k140 p10 hu
   let p12:=fun hu=>k101 hu p8
   let p13:=fun hu=>k320 hu p0
   let p14:=fun hu=>k442 hu p11 p12 p13
   let p15:=nn (fun hu=>k458 p1 p5 p6 p3 a1 hu p14)
   let p16:=nn (fun hu=>k54 p1 hu p6)
   let p17:=fun hu=>k110 hu p16
   let p18:=fun hu=>k399 hu p12 p13 p17
   let p19:=nn (fun hu=>k64 p18 p11 hu)
   k144 p15 p19
  have k545:c 48 = 2 → c 47 ≠ 2 → c 22 ≠ 0 → c 23 ≠ 1 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k90 hu a0
   let p1:=fun hu=>k344 a4 hu
   let p2:=fun hu=>k124 a4 hu
   let p3:=fun hu=>k286 hu a0
   let p4:=nn (fun hu=>k423 a2 p0 hu p1 p2 a1 p3)
   let p5:=nn (fun hu=>k36 hu a3 p3)
   k372 p4 p5
  have k546:c 48 = 0 → c 21 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k99 hu a0
   let p1:=fun hu=>k526 hu a2 a3
   let p2:=fun hu=>k284 hu a0
   let p3:=fun hu=>k527 hu p2 a1 a2 a3
   let p4:=nn (fun hu=>k72 p1 hu p3)
   let p5:=fun hu=>k310 hu p4
   let p6:=nn (fun hu=>k69 p0 p5 hu)
   let p7:=nn (fun hu=>k539 hu a1 a2 a3)
   let p8:=fun hu=>k533 hu a1 a2 a3
   let p9:=nn (fun hu=>k512 a1 hu)
   let p10:=fun hu=>k134 hu p9
   let p11:=nn (fun hu=>k47 hu p8 p10)
   let p12:=fun hu=>k170 hu p11
   let p13:=fun hu=>k357 a1 hu
   let p14:=fun hu=>k365 a3 hu
   let p15:=fun hu=>k529 hu p12 p13 p14
   let p16:=fun hu=>k33 hu a1
   k542 p6 p7 p15 p10 p16 a3
  have k547:c 35 = 0 → c 48 ≠ 0 → c 49 = 0 → c 23 ≠ 1 → c 51 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=fun hu=>k268 a5 hu
   let p2:=nn (fun hu=>k95 p0 p1 hu)
   let p3:=fun hu=>k181 hu p2
   let p4:=fun hu=>k173 hu a2
   let p5:=fun hu=>k545 hu p3 p4 a3 a5
   let p6:=nn (fun hu=>k87 a1 hu p5)
   let p7:=fun hu=>k320 hu a2
   let p8:=fun hu=>k421 p6 p7 hu
   let p9:=fun hu=>k379 hu
   let p10:=fun hu=>k263 hu p6
   let p11:=nn (fun hu=>k6 p9 p10 hu)
   let p12:=fun hu=>k141 p11 hu
   let p13:=nn (fun hu=>k538 a0 p8 p12 hu a4 a5)
   let p14:=fun hu=>k56 hu p13
   let p15:=fun hu=>k93 a2 hu
   let p16:=fun hu=>k100 hu p6
   let p17:=nn (fun hu=>k431 hu p8 a2 p14 p15 p12 p16)
   let p18:=fun hu=>k341 a5 hu
   let p19:=nn (fun hu=>k505 p17 p8 hu p18)
   let p20:=fun hu=>k347 p19 hu
   let p21:=fun hu=>k192 a5 hu
   let p22:=fun hu=>k3 hu a5
   let p23:=nn (fun hu=>k432 a2 p14 p21 p15 p22 p6 hu)
   let p24:=fun hu=>k217 p23 hu
   k96 a4 p20 p24
  have k548:c 48 ≠ 2 → c 21 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k533 hu a1 a2 a3
   let p1:=nn (fun hu=>k512 a1 hu)
   let p2:=fun hu=>k134 hu p1
   let p3:=nn (fun hu=>k47 hu p0 p2)
   let p4:=fun hu=>k170 hu p3
   let p5:=fun hu=>k357 a1 hu
   let p6:=fun hu=>k365 a3 hu
   let p7:=fun hu=>k529 hu p4 p5 p6
   let p8:=fun hu=>k546 hu a1 a2 a3
   let p9:=nn (fun hu=>k87 p8 hu a0)
   let p10:=fun hu=>k100 hu p9
   let p11:=nn (fun hu=>k539 hu a1 a2 a3)
   let p12:=fun hu=>k33 hu a1
   let p13:=fun hu=>k542 hu p11 p7 p2 p12 a3
   let p14:=nn (fun hu=>k69 hu p10 p13)
   let p15:=fun hu=>k285 hu p9
   let p16:=fun hu=>k547 hu p8 p11 p15 p7 a3
   let p17:=fun hu=>k543 a0 hu a1 a2 a3
   let p18:=nn (fun hu=>k60 p16 hu p17)
   let p19:=fun hu=>k244 hu p18
   let p20:=fun hu=>k379 hu
   let p21:=fun hu=>k263 hu p9
   let p22:=nn (fun hu=>k6 p20 p21 hu)
   let p23:=fun hu=>k141 p22 hu
   let p24:=fun hu=>k320 hu p11
   let p25:=fun hu=>k421 p9 p24 hu
   let p26:=fun hu=>k93 p11 hu
   let p27:=nn (fun hu=>k411 p14 hu p19 p23 p25 p26)
   let p28:=fun hu=>k341 a3 hu
   let p29:=nn (fun hu=>k505 p27 p25 hu p28)
   let p30:=fun hu=>k347 p29 hu
   let p31:=fun hu=>k192 a3 hu
   let p32:=fun hu=>k3 hu a3
   let p33:=nn (fun hu=>k432 p11 p19 p31 p26 p32 p9 hu)
   let p34:=fun hu=>k217 p33 hu
   k96 p7 p30 p34
  have k549:c 21 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k546 hu a0 a1 a2
   let p1:=nn (fun hu=>k539 hu a0 a1 a2)
   let p2:=fun hu=>k533 hu a0 a1 a2
   let p3:=nn (fun hu=>k512 a0 hu)
   let p4:=fun hu=>k134 hu p3
   let p5:=nn (fun hu=>k47 hu p2 p4)
   let p6:=fun hu=>k147 p5 hu
   let p7:=nn (fun hu=>k97 p6 hu a1)
   let p8:=fun hu=>k359 hu p7
   let p9:=fun hu=>k170 hu p5
   let p10:=fun hu=>k357 a0 hu
   let p11:=fun hu=>k365 a2 hu
   let p12:=fun hu=>k529 hu p9 p10 p11
   let p13:=fun hu=>k547 hu p0 p1 p8 p12 a2
   let p14:=fun hu=>k173 hu p1
   let p15:=nn (fun hu=>k548 hu a0 a1 a2)
   let p16:=nn (fun hu=>k545 p15 hu p14 p8 a2)
   let p17:=fun hu=>k209 hu p16
   let p18:=nn (fun hu=>k34 p14 hu p17)
   let p19:=fun hu=>k334 p18 hu
   let p20:=fun hu=>k544 hu p19 a0 a1 a2
   k60 p13 p19 p20
  have k550:c 35 = 2 → c 35 ≠ 1 → c 49 = 0 → c 48 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k252 hu a2
   let p1:=fun hu=>k116 a0 hu
   let p2:=nn (fun hu=>k80 hu a4 p1)
   let p3:=fun hu=>k221 hu p2
   let p4:=fun hu=>k245 hu a0
   let p5:=fun hu=>k379 hu
   let p6:=fun hu=>k264 hu a3
   let p7:=nn (fun hu=>k6 p5 hu p6)
   let p8:=fun hu=>k140 p7 hu
   let p9:=fun hu=>k101 hu a3
   let p10:=fun hu=>k320 hu a2
   let p11:=fun hu=>k442 hu p8 p9 p10
   let p12:=nn (fun hu=>k458 p0 p3 p4 p1 a1 hu p11)
   let p13:=nn (fun hu=>k54 p0 hu p4)
   let p14:=fun hu=>k110 hu p13
   let p15:=fun hu=>k399 hu p9 p10 p14
   let p16:=nn (fun hu=>k64 p15 p8 hu)
   k144 p12 p16
  have k551:c 23 = 1 → c 46 ≠ 0 → c 21 ≠ 2 → c 41 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k359 a0 hu
   let p1:=nn (fun hu=>k97 hu p0 a4)
   let p2:=fun hu=>k147 hu p1
   let p3:=fun hu=>k118 a0 hu
   let p4:=nn (fun hu=>k72 a3 p3 hu)
   let p5:=fun hu=>k232 hu p4
   let p6:=nn (fun hu=>k47 p2 hu p5)
   let p7:=fun hu=>k133 p6 hu
   let p8:=fun hu=>k486 hu p7
   let p9:=nn (fun hu=>k32 hu p8 a2)
   let p10:=fun hu=>k194 p9 hu
   let p11:=fun hu=>k108 p4 hu
   let p12:=nn (fun hu=>k75 p10 hu p11)
   let p13:=fun hu=>k515 hu a2 p10
   let p14:=nn (fun hu=>k83 a1 hu p13)
   k228 p12 p14
  have k552:c 49 = 0 → c 48 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k268 a3 hu
   let p1:=fun hu=>k173 hu a0
   let p2:=fun hu=>k90 hu a1
   let p3:=fun hu=>k129 hu a0
   let p4:=fun hu=>k549 hu a2 a3
   let p5:=fun hu=>k526 hu a2 a3
   let p6:=fun hu=>k551 hu p3 p4 p5 a2
   let p7:=fun hu=>k286 hu a1
   let p8:=nn (fun hu=>k36 hu p6 p7)
   let p9:=fun hu=>k372 hu p8
   let p10:=fun hu=>k344 a3 hu
   let p11:=fun hu=>k124 a3 hu
   let p12:=nn (fun hu=>k423 p1 p2 p9 p10 p11 hu p7)
   let p13:=fun hu=>k181 p12 hu
   let p14:=nn (fun hu=>k95 hu p0 p13)
   let p15:=fun hu=>k210 hu p14
   let p16:=fun hu=>k209 hu p12
   let p17:=nn (fun hu=>k34 p1 hu p16)
   let p18:=fun hu=>k334 p17 hu
   let p19:=fun hu=>k192 a3 hu
   let p20:=fun hu=>k550 hu p18 a0 a1 p19
   k60 p15 p18 p20
  have k553:c 40 = 0 → c 3 ≠ 2 → c 31 ≠ 2 → c 45 ≠ 2 → c 35 ≠ 1 → c 49 ≠ 1 → c 22 ≠ 2 → c 48 = 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k264 hu a7
   let p2:=nn (fun hu=>k6 p0 hu p1)
   let p3:=fun hu=>k140 p2 hu
   let p4:=nn (fun hu=>k381 a0 hu p3 a1)
   let p5:=fun hu=>k89 hu a7
   let p6:=fun hu=>k70 a0 hu
   let p7:=fun hu=>k260 hu a0
   let p8:=fun hu=>k532 hu p5 p6 p7 a5 a6 a8
   let p9:=fun hu=>k192 a8 hu
   let p10:=nn (fun hu=>k80 hu p9 a3)
   let p11:=fun hu=>k221 hu p10
   let p12:=fun hu=>k442 hu p3 p6 p7
   let p13:=nn (fun hu=>k458 p8 p11 a2 a3 a4 hu p12)
   k23 p4 p13
  have k554:c 47 = 2 → c 22 ≠ 0 → c 48 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k181 a0 hu
   let p1:=fun hu=>k552 hu a2 a3 a4
   let p2:=fun hu=>k209 hu a0
   let p3:=nn (fun hu=>k34 a1 hu p2)
   let p4:=fun hu=>k174 p3 hu
   let p5:=nn (fun hu=>k91 p1 p4 hu)
   let p6:=fun hu=>k131 hu p5
   let p7:=fun hu=>k322 hu p5
   let p8:=fun hu=>k268 a4 hu
   let p9:=nn (fun hu=>k95 hu p8 p0)
   let p10:=fun hu=>k210 hu p9
   let p11:=fun hu=>k334 p3 hu
   let p12:=nn (fun hu=>k60 p10 p11 hu)
   let p13:=fun hu=>k245 hu p12
   let p14:=fun hu=>k116 p12 hu
   let p15:=fun hu=>k553 hu p7 p13 p14 p11 p4 p2 a2 a4
   let p16:=fun hu=>k101 hu a2
   let p17:=nn (fun hu=>k69 p15 hu p16)
   let p18:=fun hu=>k526 hu a3 a4
   let p19:=fun hu=>k310 p17 hu
   let p20:=nn (fun hu=>k72 p18 p19 hu)
   let p21:=fun hu=>k232 hu p20
   let p22:=nn (fun hu=>k389 p17 p5 hu p21)
   let p23:=fun hu=>k497 hu p22
   let p24:=fun hu=>k496 hu p22
   let p25:=nn (fun hu=>k59 hu p23 p24)
   let p26:=fun hu=>k132 hu p25
   let p27:=nn (fun hu=>k47 p26 hu p21)
   let p28:=fun hu=>k148 p27 hu
   let p29:=nn (fun hu=>k97 hu p28 a3)
   let p30:=fun hu=>k358 hu p29
   let p31:=fun hu=>k165 a4 hu
   let p32:=fun hu=>k501 hu p30 a3 p31
   let p33:=fun hu=>k523 hu p0 p1 p6 p32 a4
   let p34:=fun hu=>k274 hu a2
   k524 p33 p34 p32 p30
  have k555:c 22 ≠ 0 → c 48 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k554 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k545 a1 p0 a0 hu a3)
   let p2:=fun hu=>k549 hu a2 a3
   let p3:=fun hu=>k526 hu a2 a3
   let p4:=nn (fun hu=>k551 p1 hu p2 p3 a2)
   let p5:=fun hu=>k227 hu p4
   let p6:=fun hu=>k118 p1 hu
   let p7:=nn (fun hu=>k72 p3 p6 hu)
   let p8:=fun hu=>k108 p7 hu
   let p9:=nn (fun hu=>k75 p5 hu p8)
   let p10:=fun hu=>k294 hu p9
   let p11:=fun hu=>k84 p4 hu
   let p12:=fun hu=>k519 hu a0 p11 p5
   let p13:=nn (fun hu=>k7 hu p10 p12)
   let p14:=fun hu=>k126 p13 hu
   let p15:=fun hu=>k552 hu a1 a2 a3
   let p16:=fun hu=>k478 hu p11 p15
   let p17:=nn (fun hu=>k34 a0 hu p16)
   let p18:=fun hu=>k334 p17 hu
   let p19:=fun hu=>k274 hu a1
   let p20:=fun hu=>k90 hu a1
   let p21:=fun hu=>k344 a3 hu
   let p22:=fun hu=>k124 a3 hu
   let p23:=fun hu=>k286 hu a1
   let p24:=nn (fun hu=>k423 a0 p20 hu p21 p22 p0 p23)
   let p25:=fun hu=>k14 p24 hu
   let p26:=fun hu=>k37 hu p1
   let p27:=nn (fun hu=>k524 hu p19 p25 p26)
   let p28:=nn (fun hu=>k523 p27 hu p15 p11 p25 a3)
   let p29:=fun hu=>k212 hu p28
   let p30:=nn (fun hu=>k60 hu p18 p29)
   let p31:=fun hu=>k243 hu p30
   let p32:=nn (fun hu=>k517 p15 hu a0 p11)
   let p33:=fun hu=>k254 hu p32
   let p34:=nn (fun hu=>k54 p31 hu p33)
   let p35:=fun hu=>k110 hu p34
   let p36:=nn (fun hu=>k22 p14 p35 hu)
   let p37:=fun hu=>k114 p30 hu
   let p38:=fun hu=>k192 a3 hu
   let p39:=nn (fun hu=>k80 p37 p38 hu)
   let p40:=fun hu=>k223 hu p39
   let p41:=fun hu=>k375 hu
   let p42:=fun hu=>k255 hu p4
   let p43:=fun hu=>k380 hu
   let p44:=nn (fun hu=>k21 p42 p43 hu)
   let p45:=fun hu=>k296 p44 hu
   let p46:=nn (fun hu=>k68 p41 hu p45)
   let p47:=fun hu=>k315 hu p46
   let p48:=fun hu=>k341 a3 hu
   let p49:=nn (fun hu=>k503 p34 p40 p47 hu p48)
   k144 p36 p49
  have k556:c 35 ≠ 1 → c 49 = 2 → c 48 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k555 hu a2 a3 a4)
   let p1:=fun hu=>k333 p0 hu
   let p2:=nn (fun hu=>k60 p1 a0 hu)
   let p3:=fun hu=>k212 p2 hu
   let p4:=fun hu=>k93 hu a1
   let p5:=fun hu=>k131 hu a1
   let p6:=fun hu=>k322 hu a1
   let p7:=fun hu=>k254 hu a1
   let p8:=fun hu=>k116 p2 hu
   let p9:=fun hu=>k94 hu a1
   let p10:=fun hu=>k175 hu a1
   let p11:=fun hu=>k553 hu p6 p7 p8 a0 p9 p10 a2 a4
   let p12:=fun hu=>k101 hu a2
   let p13:=nn (fun hu=>k69 p11 hu p12)
   let p14:=fun hu=>k526 hu a3 a4
   let p15:=fun hu=>k310 p13 hu
   let p16:=nn (fun hu=>k72 p14 p15 hu)
   let p17:=fun hu=>k232 hu p16
   let p18:=nn (fun hu=>k389 p13 a1 hu p17)
   let p19:=fun hu=>k497 hu p18
   let p20:=fun hu=>k496 hu p18
   let p21:=nn (fun hu=>k59 hu p19 p20)
   let p22:=fun hu=>k132 hu p21
   let p23:=nn (fun hu=>k47 p22 hu p17)
   let p24:=fun hu=>k148 p23 hu
   let p25:=nn (fun hu=>k97 hu p24 a3)
   let p26:=fun hu=>k358 hu p25
   let p27:=fun hu=>k165 a4 hu
   let p28:=fun hu=>k501 hu p26 a3 p27
   let p29:=fun hu=>k523 hu p3 p4 p5 p28 a4
   let p30:=fun hu=>k274 hu a2
   k524 p29 p30 p28 p26
  have k557:c 23 ≠ 0 → c 26 ≠ 0 → c 48 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k274 hu a2
   let p1:=fun hu=>k165 a4 hu
   let p2:=fun hu=>k501 hu a0 a3 p1
   let p3:=nn (fun hu=>k524 hu p0 p2 a0)
   let p4:=fun hu=>k189 hu p3
   let p5:=nn (fun hu=>k12 hu p4 p2)
   let p6:=fun hu=>k257 p5 hu
   let p7:=fun hu=>k344 a4 hu
   let p8:=fun hu=>k328 hu p3
   let p9:=nn (fun hu=>k45 a1 p8 hu)
   let p10:=fun hu=>k283 hu p9
   k20 p6 p7 p10
  have k558:c 49 = 2 → c 27 ≠ 1 → c 48 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k526 hu a3 a4
   let p1:=nn (fun hu=>k556 hu a0 a2 a3 a4)
   let p2:=fun hu=>k244 hu p1
   let p3:=fun hu=>k254 hu a0
   let p4:=nn (fun hu=>k54 hu p2 p3)
   let p5:=fun hu=>k109 hu p4
   let p6:=fun hu=>k379 hu
   let p7:=fun hu=>k264 hu a2
   let p8:=nn (fun hu=>k6 p6 hu p7)
   let p9:=fun hu=>k140 p8 hu
   let p10:=fun hu=>k322 hu a0
   let p11:=fun hu=>k381 hu p5 p9 p10
   let p12:=fun hu=>k90 hu a2
   let p13:=fun hu=>k286 hu a2
   let p14:=fun hu=>k438 hu p11 p12 p13
   let p15:=nn (fun hu=>k72 p0 p14 hu)
   let p16:=fun hu=>k232 hu p15
   let p17:=nn (fun hu=>k47 hu a1 p16)
   let p18:=fun hu=>k101 hu a2
   let p19:=nn (fun hu=>k69 p11 hu p18)
   let p20:=nn (fun hu=>k389 p19 a0 hu p16)
   let p21:=fun hu=>k497 hu p20
   let p22:=fun hu=>k496 hu p20
   let p23:=nn (fun hu=>k59 hu p21 p22)
   k132 p17 p23
  have k559:c 41 = 2 → c 49 = 1 → c 27 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k232 hu a0
   let p1:=nn (fun hu=>k47 hu a2 p0)
   let p2:=fun hu=>k108 a0 hu
   let p3:=nn (fun hu=>k440 a1 a3 p2 hu)
   let p4:=fun hu=>k497 hu p3
   let p5:=fun hu=>k496 hu p3
   let p6:=nn (fun hu=>k59 hu p4 p5)
   k132 p1 p6
  have k560:c 27 ≠ 1 → c 48 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k526 hu a2 a3
   let p1:=fun hu=>k552 hu a1 a2 a3
   let p2:=fun hu=>k558 hu a0 a1 a2 a3
   let p3:=nn (fun hu=>k91 p1 hu p2)
   let p4:=nn (fun hu=>k555 hu a1 a2 a3)
   let p5:=fun hu=>k35 p4 hu
   let p6:=fun hu=>k559 hu p3 a0 p5
   let p7:=nn (fun hu=>k72 p0 hu p6)
   let p8:=fun hu=>k90 hu a1
   let p9:=fun hu=>k286 hu a1
   let p10:=nn (fun hu=>k438 p7 hu p8 p9)
   let p11:=fun hu=>k260 hu p10
   let p12:=fun hu=>k321 hu p3
   let p13:=nn (fun hu=>k7 p11 p12 hu)
   let p14:=fun hu=>k130 hu p3
   let p15:=fun hu=>k270 hu p4
   let p16:=fun hu=>k376 hu
   let p17:=nn (fun hu=>k10 p15 p16 hu)
   let p18:=fun hu=>k113 p17 hu
   let p19:=nn (fun hu=>k83 hu p14 p18)
   let p20:=fun hu=>k227 hu p19
   let p21:=fun hu=>k107 p7 hu
   let p22:=nn (fun hu=>k75 p20 p21 hu)
   k295 p13 p22
  have k561:c 48 = 2 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k555 hu a0 a1 a2)
   let p1:=nn (fun hu=>k560 hu a0 a1 a2)
   let p2:=fun hu=>k148 p1 hu
   let p3:=nn (fun hu=>k97 hu p2 a1)
   let p4:=fun hu=>k358 hu p3
   let p5:=nn (fun hu=>k557 p4 hu a0 a1 a2)
   let p6:=fun hu=>k197 hu p5
   let p7:=nn (fun hu=>k391 p0 p6 hu)
   let p8:=fun hu=>k3 hu a2
   let p9:=fun hu=>k344 a2 hu
   let p10:=fun hu=>k46 p5 hu
   k430 p7 p8 p9 p6 p10
  have k562:c 24 = 0 → c 26 ≠ 2 → c 48 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k213 hu a0
   let p1:=fun hu=>k378 hu
   let p2:=nn (fun hu=>k28 p0 p1 hu)
   let p3:=fun hu=>k163 p2 hu
   let p4:=fun hu=>k197 a0 hu
   let p5:=nn (fun hu=>k45 p4 hu a1)
   let p6:=fun hu=>k328 p5 hu
   k502 p3 a2 p6
  have k563:c 27 = 1 → c 23 ≠ 0 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=fun hu=>k486 hu p0
   let p2:=fun hu=>k549 hu a2 a3
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k194 p3 hu
   let p5:=fun hu=>k526 hu a2 a3
   let p6:=fun hu=>k231 a0 hu
   let p7:=nn (fun hu=>k72 p5 p6 hu)
   let p8:=fun hu=>k108 p7 hu
   let p9:=nn (fun hu=>k75 p4 hu p8)
   let p10:=fun hu=>k294 hu p9
   let p11:=fun hu=>k119 hu p7
   let p12:=nn (fun hu=>k36 a1 hu p11)
   let p13:=fun hu=>k373 hu p12
   let p14:=fun hu=>k165 a3 hu
   let p15:=fun hu=>k501 hu a1 a2 p14
   let p16:=nn (fun hu=>k12 hu p13 p15)
   let p17:=fun hu=>k257 p16 hu
   let p18:=fun hu=>k344 a3 hu
   let p19:=nn (fun hu=>k20 p17 p18 hu)
   let p20:=fun hu=>k283 p19 hu
   let p21:=fun hu=>k561 hu a2 a3
   let p22:=fun hu=>k562 hu p20 p21
   let p23:=fun hu=>k515 hu p2 p4
   let p24:=nn (fun hu=>k551 p12 hu p2 p5 a2)
   let p25:=fun hu=>k129 p24 hu
   let p26:=fun hu=>k536 hu p15 p21 p23 p25 a3
   let p27:=fun hu=>k391 hu p22 p26
   let p28:=fun hu=>k519 hu p27 p23 p4
   let p29:=nn (fun hu=>k7 hu p10 p28)
   let p30:=fun hu=>k126 p29 hu
   let p31:=fun hu=>k478 hu p23 p25
   let p32:=nn (fun hu=>k34 p27 hu p31)
   let p33:=fun hu=>k334 p32 hu
   let p34:=nn (fun hu=>k537 hu p15 p21 p23 p25 a3)
   let p35:=fun hu=>k212 hu p34
   let p36:=nn (fun hu=>k60 hu p33 p35)
   let p37:=fun hu=>k243 hu p36
   let p38:=nn (fun hu=>k517 p25 hu p27 p23)
   let p39:=fun hu=>k254 hu p38
   let p40:=nn (fun hu=>k54 p37 hu p39)
   let p41:=fun hu=>k110 hu p40
   let p42:=nn (fun hu=>k22 p30 p41 hu)
   let p43:=fun hu=>k114 p36 hu
   let p44:=fun hu=>k192 a3 hu
   let p45:=nn (fun hu=>k80 p43 p44 hu)
   let p46:=fun hu=>k223 hu p45
   let p47:=fun hu=>k375 hu
   let p48:=nn (fun hu=>k382 p3 hu)
   let p49:=fun hu=>k139 p48 hu
   let p50:=nn (fun hu=>k68 p47 hu p49)
   let p51:=fun hu=>k315 hu p50
   let p52:=fun hu=>k341 a3 hu
   let p53:=nn (fun hu=>k503 p40 p46 p51 hu p52)
   k144 p42 p53
  have k564:c 37 ≠ 2 → c 38 ≠ 1 → c 35 = 0 → c 31 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k243 hu a2
   let p1:=nn (fun hu=>k54 p0 hu a3)
   let p2:=fun hu=>k110 hu p1
   let p3:=fun hu=>k393 hu p2 a0
   let p4:=nn (fun hu=>k538 a2 p3 a0 a3 hu a4)
   let p5:=fun hu=>k224 hu p4
   let p6:=nn (fun hu=>k66 p5 a1 hu)
   let p7:=fun hu=>k375 hu
   let p8:=fun hu=>k114 a2 hu
   let p9:=fun hu=>k192 a4 hu
   let p10:=nn (fun hu=>k80 p8 p9 hu)
   let p11:=fun hu=>k223 hu p10
   let p12:=fun hu=>k341 a4 hu
   let p13:=nn (fun hu=>k503 p1 p11 hu a0 p12)
   let p14:=fun hu=>k315 p13 hu
   let p15:=nn (fun hu=>k68 p7 p14 hu)
   k139 p6 p15
  have k565:c 37 = 2 → c 40 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k220 a0 hu
   let p1:=nn (fun hu=>k69 hu a1 p0)
   let p2:=fun hu=>k99 p1 hu
   let p3:=fun hu=>k379 hu
   let p4:=fun hu=>k141 hu a0
   let p5:=nn (fun hu=>k6 p3 hu p4)
   let p6:=fun hu=>k263 p5 hu
   k87 p2 p6 a2
  have k566:c 46 ≠ 2 → c 49 ≠ 0 → c 47 ≠ 2 → c 24 ≠ 0 → c 22 ≠ 0 → c 37 ≠ 2 → c 21 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k478 hu a0 a1
   let p1:=nn (fun hu=>k34 a4 hu p0)
   let p2:=fun hu=>k334 p1 hu
   let p3:=fun hu=>k3 hu a7
   let p4:=fun hu=>k344 a7 hu
   let p5:=fun hu=>k124 a7 hu
   let p6:=fun hu=>k403 hu p5 a4 a2
   let p7:=nn (fun hu=>k429 a2 a0 a1 p3 p4 a3 p6 hu)
   let p8:=fun hu=>k212 hu p7
   let p9:=nn (fun hu=>k60 hu p2 p8)
   let p10:=nn (fun hu=>k517 a1 hu a4 a0)
   let p11:=fun hu=>k254 hu p10
   let p12:=nn (fun hu=>k564 a5 hu p9 p11 a7)
   let p13:=fun hu=>k67 p12 hu
   let p14:=fun hu=>k382 hu p13
   let p15:=fun hu=>k356 hu p12
   k32 p14 p15 a6
  have k567:c 49 ≠ 0 → c 47 ≠ 2 → c 24 ≠ 0 → c 22 ≠ 0 → c 40 ≠ 1 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k561 hu a5 a6
   let p1:=fun hu=>k565 hu a4 p0
   let p2:=fun hu=>k549 hu a5 a6
   let p3:=nn (fun hu=>k566 hu a0 a1 a2 a3 p1 p2 a6)
   let p4:=fun hu=>k229 hu p3
   let p5:=fun hu=>k526 hu a5 a6
   let p6:=fun hu=>k530 hu a4 p4 p5
   let p7:=fun hu=>k131 p3 hu
   let p8:=nn (fun hu=>k91 a0 hu p7)
   let p9:=fun hu=>k321 hu p8
   let p10:=nn (fun hu=>k7 p6 p9 hu)
   let p11:=fun hu=>k262 p10 hu
   let p12:=nn (fun hu=>k69 hu a4 p11)
   let p13:=fun hu=>k253 hu p8
   let p14:=fun hu=>k218 hu p12
   let p15:=nn (fun hu=>k64 p14 hu p1)
   let p16:=fun hu=>k143 hu p15
   let p17:=fun hu=>k393 hu p16 p1
   let p18:=nn (fun hu=>k411 p12 hu p13 p1 p17 p7)
   let p19:=fun hu=>k341 a6 hu
   let p20:=nn (fun hu=>k505 p18 p17 hu p19)
   let p21:=fun hu=>k347 p20 hu
   let p22:=fun hu=>k192 a6 hu
   let p23:=fun hu=>k3 hu a6
   let p24:=fun hu=>k99 p12 hu
   let p25:=nn (fun hu=>k87 p24 hu p0)
   let p26:=nn (fun hu=>k433 p6 p13 p22 p7 p23 p25 hu)
   let p27:=fun hu=>k217 p26 hu
   let p28:=nn (fun hu=>k96 hu p21 p27)
   let p29:=fun hu=>k224 hu p28
   let p30:=nn (fun hu=>k515 p3 p2 hu)
   let p31:=fun hu=>k194 hu p30
   let p32:=nn (fun hu=>k32 p31 hu p2)
   let p33:=fun hu=>k356 p32 hu
   let p34:=fun hu=>k375 hu
   let p35:=fun hu=>k315 p20 hu
   let p36:=nn (fun hu=>k68 p34 p35 hu)
   let p37:=fun hu=>k139 hu p36
   k66 p29 p33 p37
  have k568:c 40 = 0 → c 31 ≠ 1 → c 38 ≠ 1 → c 49 = 0 → c 37 ≠ 2 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k218 hu a0
   let p1:=nn (fun hu=>k64 p0 hu a4)
   let p2:=fun hu=>k143 hu p1
   let p3:=fun hu=>k393 hu p2 a4
   let p4:=fun hu=>k93 a3 hu
   let p5:=nn (fun hu=>k411 a0 hu a1 a4 p3 p4)
   let p6:=fun hu=>k341 a6 hu
   let p7:=nn (fun hu=>k505 p5 p3 hu p6)
   let p8:=fun hu=>k347 p7 hu
   let p9:=fun hu=>k192 a6 hu
   let p10:=fun hu=>k3 hu a6
   let p11:=fun hu=>k99 a0 hu
   let p12:=nn (fun hu=>k87 p11 hu a5)
   let p13:=nn (fun hu=>k432 a3 a1 p9 p4 p10 p12 hu)
   let p14:=fun hu=>k217 p13 hu
   let p15:=nn (fun hu=>k96 hu p8 p14)
   let p16:=fun hu=>k224 hu p15
   let p17:=fun hu=>k375 hu
   let p18:=fun hu=>k315 p7 hu
   let p19:=nn (fun hu=>k68 p17 p18 hu)
   let p20:=fun hu=>k139 hu p19
   k66 p16 a2 p20
  have k569:c 31 ≠ 1 → c 38 ≠ 1 → c 49 = 0 → c 40 ≠ 1 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k565 hu a3 a4
   let p1:=fun hu=>k568 hu a0 a1 a2 p0 a4 a5
   let p2:=nn (fun hu=>k69 p1 a3 hu)
   let p3:=nn (fun hu=>k540 a0 p2 a2 hu a5)
   let p4:=fun hu=>k224 hu p3
   let p5:=nn (fun hu=>k66 p4 a1 hu)
   let p6:=fun hu=>k375 hu
   let p7:=fun hu=>k262 hu p2
   let p8:=fun hu=>k341 a5 hu
   let p9:=nn (fun hu=>k514 a2 hu a0 p0 p7 p8)
   let p10:=fun hu=>k315 p9 hu
   let p11:=nn (fun hu=>k68 p6 p10 hu)
   k139 p5 p11
  have k570:c 35 = 2 → c 47 ≠ 2 → c 22 ≠ 0 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu a0
   let p1:=nn (fun hu=>k34 a2 hu p0)
   let p2:=fun hu=>k3 hu a3
   let p3:=fun hu=>k344 a3 hu
   let p4:=fun hu=>k124 a3 hu
   let p5:=fun hu=>k403 hu p4 a2 a1
   let p6:=fun hu=>k212 a0 hu
   let p7:=fun hu=>k428 hu p2 p3 p5 p6
   let p8:=nn (fun hu=>k85 p7 hu a1)
   k208 p1 p8
  have k571:c 31 ≠ 1 → c 49 = 0 → c 40 ≠ 1 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k561 hu a3 a4
   let p1:=nn (fun hu=>k569 a0 hu a1 a2 p0 a4)
   let p2:=fun hu=>k67 p1 hu
   let p3:=fun hu=>k382 hu p2
   let p4:=fun hu=>k356 hu p1
   let p5:=fun hu=>k549 hu a3 a4
   k32 p3 p4 p5
  have k572:c 38 = 1 → c 21 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k67 a0 hu
   let p1:=fun hu=>k382 hu p0
   let p2:=fun hu=>k356 hu a0
   k32 p1 p2 a1
  have k573:c 35 = 2 → c 22 ≠ 0 → c 41 = 1 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k509 a0 hu a4
   let p2:=nn (fun hu=>k541 a0 a2 a3 hu a1 a4)
   let p3:=fun hu=>k99 p2 hu
   let p4:=fun hu=>k398 hu p1 p3
   let p5:=nn (fun hu=>k6 p0 hu p4)
   let p6:=fun hu=>k218 hu p2
   let p7:=fun hu=>k310 hu a2
   let p8:=fun hu=>k565 hu p7 a3
   let p9:=nn (fun hu=>k64 p6 hu p8)
   k140 p5 p9
  have k574:c 35 = 1 → c 24 ≠ 0 → c 22 ≠ 0 → c 40 ≠ 1 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k244 hu a0
   let p1:=fun hu=>k571 p0 hu a3 a4 a5
   let p2:=fun hu=>k334 hu a0
   let p3:=nn (fun hu=>k34 a2 p2 hu)
   let p4:=fun hu=>k209 p3 hu
   k567 p1 p4 a1 a2 a3 a4 a5
  have k575:c 24 ≠ 0 → c 35 ≠ 2 → c 22 ≠ 0 → c 40 ≠ 1 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k561 hu a4 a5
   let p1:=fun hu=>k565 hu a3 p0
   let p2:=fun hu=>k549 hu a4 a5
   let p3:=fun hu=>k572 hu p2
   let p4:=fun hu=>k574 hu a0 a2 a3 a4 a5
   let p5:=nn (fun hu=>k60 hu p4 a1)
   let p6:=nn (fun hu=>k564 p1 p3 p5 hu a5)
   let p7:=fun hu=>k56 hu p6
   let p8:=fun hu=>k210 p5 hu
   let p9:=fun hu=>k268 a5 hu
   let p10:=nn (fun hu=>k95 p8 p9 hu)
   let p11:=fun hu=>k181 hu p10
   let p12:=nn (fun hu=>k567 hu p11 a0 a2 a3 a4 a5)
   k569 p7 p3 p12 a3 p0 a5
  have k576:c 26 = 2 → c 8 ≠ 2 → c 48 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k283 hu a0
   let p1:=nn (fun hu=>k20 hu a3 p0)
   let p2:=fun hu=>k257 hu p1
   let p3:=fun hu=>k329 a0 hu
   let p4:=nn (fun hu=>k502 p3 a2 hu)
   let p5:=fun hu=>k189 hu p4
   k12 p2 p5 a1
  have k577:c 52 = 0 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k358 hu a0
   let p1:=fun hu=>k165 a2 hu
   let p2:=fun hu=>k501 hu p0 a1 p1
   let p3:=fun hu=>k561 hu a1 a2
   let p4:=fun hu=>k344 a2 hu
   let p5:=fun hu=>k576 hu p2 p3 p4
   let p6:=fun hu=>k562 hu p5 p3
   let p7:=fun hu=>k3 hu a2
   let p8:=fun hu=>k430 hu p7 p4 p6 p5
   let p9:=fun hu=>k391 hu p6 p8
   let p10:=fun hu=>k570 hu p8 p9 a2
   let p11:=fun hu=>k526 hu a1 a2
   let p12:=fun hu=>k147 hu a0
   let p13:=fun hu=>k563 hu p0 a1 a2
   let p14:=nn (fun hu=>k47 p12 p13 hu)
   let p15:=fun hu=>k232 p14 hu
   let p16:=nn (fun hu=>k72 p11 hu p15)
   let p17:=fun hu=>k310 hu p16
   k575 p6 p10 p9 p17 a1 a2
  have k578:c 40 = 1 → c 23 ≠ 1 → c 48 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k100 a0 hu
   let p1:=nn (fun hu=>k87 hu p0 a2)
   let p2:=fun hu=>k284 hu p1
   let p3:=fun hu=>k310 a0 hu
   let p4:=nn (fun hu=>k72 a3 p3 hu)
   let p5:=fun hu=>k119 hu p4
   k36 p2 a1 p5
  have k579:c 23 ≠ 0 → c 24 ≠ 0 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k3 hu a3
   let p1:=fun hu=>k344 a3 hu
   let p2:=fun hu=>k165 a3 hu
   let p3:=fun hu=>k501 hu a0 a2 p2
   let p4:=fun hu=>k561 hu a2 a3
   let p5:=fun hu=>k576 hu p3 p4 p1
   let p6:=fun hu=>k430 hu p0 p1 a1 p5
   let p7:=fun hu=>k391 hu a1 p6
   let p8:=fun hu=>k570 hu p6 p7 a3
   let p9:=fun hu=>k577 hu a2 a3
   let p10:=nn (fun hu=>k97 p9 hu a2)
   let p11:=fun hu=>k359 hu p10
   let p12:=fun hu=>k526 hu a2 a3
   let p13:=fun hu=>k578 hu p11 p4 p12
   k575 a1 p8 p7 p13 a2 a3
  have k580:c 24 ≠ 0 → c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k561 hu a1 a2
   let p1:=nn (fun hu=>k579 hu a0 a1 a2)
   let p2:=fun hu=>k284 p1 hu
   let p3:=nn (fun hu=>k87 p2 hu p0)
   let p4:=fun hu=>k273 hu p3
   let p5:=nn (fun hu=>k502 hu p0 p4)
   let p6:=fun hu=>k509 hu p5 a2
   let p7:=fun hu=>k37 p1 hu
   let p8:=fun hu=>k526 hu a1 a2
   let p9:=fun hu=>k578 hu p7 p0 p8
   let p10:=nn (fun hu=>k575 a0 p6 hu p9 a1 a2)
   let p11:=nn (fun hu=>k391 p10 a0 hu)
   let p12:=fun hu=>k3 hu a2
   let p13:=fun hu=>k344 a2 hu
   let p14:=fun hu=>k329 hu p5
   k430 p11 p12 p13 a0 p14
  have k581:c 52 ≠ 2 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k580 hu a0 a1)
   let p1:=fun hu=>k561 hu a0 a1
   let p2:=nn (fun hu=>k562 p0 hu p1)
   let p3:=fun hu=>k344 a1 hu
   let p4:=nn (fun hu=>k576 p2 hu p1 p3)
   let p5:=fun hu=>k165 a1 hu
   let p6:=nn (fun hu=>k501 p4 hu a0 p5)
   let p7:=fun hu=>k284 p6 hu
   let p8:=fun hu=>k379 hu
   let p9:=fun hu=>k213 hu p0
   let p10:=fun hu=>k378 hu
   let p11:=nn (fun hu=>k28 p9 p10 hu)
   let p12:=fun hu=>k326 hu p11
   let p13:=nn (fun hu=>k6 p8 hu p12)
   let p14:=fun hu=>k263 p13 hu
   k87 p7 p14 p1
  have k582:c 41 ≠ 2 → c 41 ≠ 1 → c 46 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k3 hu a3
   let p1:=fun hu=>k365 a3 hu
   let p2:=nn (fun hu=>k72 hu a1 a0)
   let p3:=nn (fun hu=>k526 p2 hu a3)
   let p4:=fun hu=>k289 hu p3
   let p5:=fun hu=>k474 hu p0 p1 p4
   let p6:=fun hu=>k230 hu p2
   let p7:=fun hu=>k149 hu p3
   let p8:=nn (fun hu=>k47 p6 hu p7)
   let p9:=fun hu=>k171 hu p8
   let p10:=nn (fun hu=>k16 p5 p9 hu)
   let p11:=fun hu=>k369 p10 hu
   let p12:=fun hu=>k382 hu p11
   let p13:=fun hu=>k386 hu a2 p12
   k394 a1 a0 p13 p12 p7
  have k583:c 21 = 0 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k3 hu a1
   let p1:=fun hu=>k365 a1 hu
   let p2:=nn (fun hu=>k581 hu a1)
   let p3:=fun hu=>k289 hu p2
   let p4:=fun hu=>k474 hu p0 p1 p3
   let p5:=nn (fun hu=>k382 a0 hu)
   let p6:=fun hu=>k369 hu p5
   let p7:=nn (fun hu=>k16 p4 hu p6)
   let p8:=fun hu=>k497 hu a0
   let p9:=fun hu=>k496 hu a0
   let p10:=nn (fun hu=>k59 hu p8 p9)
   let p11:=fun hu=>k132 hu p10
   let p12:=fun hu=>k149 hu p2
   let p13:=nn (fun hu=>k47 p11 hu p12)
   k171 p7 p13
  have k584:c 24 = 0 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k213 hu a0
   let p2:=fun hu=>k378 hu
   let p3:=nn (fun hu=>k28 p1 p2 hu)
   let p4:=fun hu=>k326 hu p3
   let p5:=nn (fun hu=>k6 p0 hu p4)
   let p6:=fun hu=>k263 p5 hu
   let p7:=nn (fun hu=>k87 hu p6 a1)
   let p8:=fun hu=>k99 hu p7
   let p9:=nn (fun hu=>k581 hu a2)
   let p10:=fun hu=>k360 hu p9
   let p11:=fun hu=>k438 hu p8 p6 p10
   let p12:=fun hu=>k265 hu a0
   let p13:=fun hu=>k376 hu
   let p14:=nn (fun hu=>k10 p12 p13 hu)
   let p15:=fun hu=>k113 p14 hu
   let p16:=nn (fun hu=>k582 hu p11 p15 a2)
   let p17:=fun hu=>k311 hu p16
   let p18:=fun hu=>k271 p14 hu
   let p19:=fun hu=>k108 p16 hu
   let p20:=fun hu=>k583 hu a2
   let p21:=fun hu=>k440 hu p18 p19 p20
   let p22:=fun hu=>k386 hu p15 p20
   let p23:=nn (fun hu=>k75 hu p22 p19)
   let p24:=fun hu=>k293 hu p23
   let p25:=fun hu=>k140 p5 hu
   let p26:=fun hu=>k494 hu p17 p21 p24 p25
   let p27:=fun hu=>k268 a2 hu
   let p28:=nn (fun hu=>k562 a0 hu a1)
   let p29:=fun hu=>k124 a2 hu
   let p30:=nn (fun hu=>k69 p8 hu p17)
   let p31:=fun hu=>k149 hu p9
   let p32:=fun hu=>k389 p30 hu p20 p31
   let p33:=nn (fun hu=>k91 hu p21 p32)
   let p34:=fun hu=>k173 hu p33
   let p35:=nn (fun hu=>k403 p28 p29 p34 hu)
   let p36:=fun hu=>k181 p35 hu
   let p37:=nn (fun hu=>k95 hu p27 p36)
   let p38:=fun hu=>k210 hu p37
   let p39:=nn (fun hu=>k34 p34 hu p18)
   let p40:=fun hu=>k334 p39 hu
   let p41:=nn (fun hu=>k60 p38 p40 hu)
   let p42:=fun hu=>k245 hu p41
   let p43:=fun hu=>k116 p41 hu
   let p44:=fun hu=>k261 hu p30
   let p45:=nn (fun hu=>k7 p24 p44 hu)
   let p46:=fun hu=>k128 p45 hu
   let p47:=fun hu=>k442 hu p25 p17 p24
   let p48:=nn (fun hu=>k458 p26 hu p42 p43 p40 p46 p47)
   let p49:=fun hu=>k192 a2 hu
   let p50:=nn (fun hu=>k80 hu p49 p43)
   k221 p48 p50
  have k585:c 40 = 1 → c 40 ≠ 2 → c 43 ≠ 1 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k100 a0 hu
   let p1:=nn (fun hu=>k581 hu a4)
   let p2:=fun hu=>k451 a4 hu p0 p1
   let p3:=fun hu=>k310 a0 hu
   let p4:=fun hu=>k583 hu a4
   let p5:=fun hu=>k149 hu p1
   let p6:=fun hu=>k385 hu p3 p4 p5
   let p7:=fun hu=>k440 hu p2 p6 p4
   let p8:=nn (fun hu=>k75 hu a2 p6)
   let p9:=fun hu=>k293 hu p8
   let p10:=fun hu=>k219 hu a0
   let p11:=fun hu=>k494 hu a1 p7 p9 p10
   let p12:=fun hu=>k268 a4 hu
   let p13:=nn (fun hu=>k87 hu p0 a3)
   let p14:=fun hu=>k165 a4 hu
   let p15:=fun hu=>k187 hu p1
   let p16:=nn (fun hu=>k9 hu p14 p15)
   let p17:=fun hu=>k278 p16 hu
   let p18:=fun hu=>k360 hu p1
   let p19:=nn (fun hu=>k422 p13 hu p17 p18)
   let p20:=fun hu=>k344 a4 hu
   let p21:=nn (fun hu=>k387 p19 p17 hu p20)
   let p22:=fun hu=>k124 a4 hu
   let p23:=fun hu=>k389 a0 hu p4 p5
   let p24:=nn (fun hu=>k91 hu p7 p23)
   let p25:=fun hu=>k173 hu p24
   let p26:=nn (fun hu=>k403 p21 p22 p25 hu)
   let p27:=fun hu=>k181 p26 hu
   let p28:=nn (fun hu=>k95 hu p12 p27)
   let p29:=fun hu=>k210 hu p28
   let p30:=nn (fun hu=>k34 p25 hu p2)
   let p31:=fun hu=>k334 p30 hu
   let p32:=nn (fun hu=>k60 p29 p31 hu)
   let p33:=fun hu=>k245 hu p32
   let p34:=fun hu=>k116 p32 hu
   let p35:=fun hu=>k261 hu a0
   let p36:=nn (fun hu=>k7 p9 p35 hu)
   let p37:=fun hu=>k128 p36 hu
   let p38:=fun hu=>k442 hu p10 a1 p9
   let p39:=nn (fun hu=>k458 p11 hu p33 p34 p31 p37 p38)
   let p40:=fun hu=>k192 a4 hu
   let p41:=nn (fun hu=>k80 hu p40 p34)
   k221 p39 p41
  have k586:c 31 ≠ 2 → c 35 = 0 → c 1 ≠ 2 → c 37 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k538 a1 a2 a3 a0 hu a4)
   let p1:=fun hu=>k3 hu a4
   let p2:=fun hu=>k365 a4 hu
   let p3:=nn (fun hu=>k581 hu a4)
   let p4:=fun hu=>k289 hu p3
   let p5:=fun hu=>k474 hu p1 p2 p4
   let p6:=nn (fun hu=>k564 a3 hu a1 a0 a4)
   let p7:=fun hu=>k67 p6 hu
   k529 p0 p5 p7 p2
  have k587:c 35 = 0 → c 40 ≠ 2 → c 46 ≠ 2 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k192 a4 hu
   let p1:=fun hu=>k3 hu a4
   let p2:=fun hu=>k210 a0 hu
   let p3:=fun hu=>k268 a4 hu
   let p4:=nn (fun hu=>k95 p2 p3 hu)
   let p5:=nn (fun hu=>k581 hu a4)
   let p6:=fun hu=>k426 p4 hu p5
   let p7:=fun hu=>k289 hu p5
   let p8:=fun hu=>k583 hu a4
   let p9:=fun hu=>k386 hu a2 p8
   let p10:=fun hu=>k585 hu a1 p9 a3 a4
   let p11:=nn (fun hu=>k69 hu p10 a1)
   let p12:=fun hu=>k218 hu p11
   let p13:=fun hu=>k565 hu p10 a3
   let p14:=nn (fun hu=>k64 p12 hu p13)
   let p15:=fun hu=>k143 hu p14
   let p16:=fun hu=>k393 hu p15 p13
   let p17:=nn (fun hu=>k586 hu a0 p16 p13 a4)
   let p18:=fun hu=>k56 hu p17
   let p19:=fun hu=>k254 p17 hu
   let p20:=nn (fun hu=>k411 p11 hu p18 p13 p16 p19)
   let p21:=fun hu=>k341 a4 hu
   let p22:=nn (fun hu=>k505 p20 p16 hu p21)
   let p23:=fun hu=>k168 p22 hu
   let p24:=fun hu=>k114 a0 hu
   let p25:=fun hu=>k333 hu a0
   let p26:=fun hu=>k165 a4 hu
   let p27:=fun hu=>k187 hu p5
   let p28:=nn (fun hu=>k9 hu p26 p27)
   let p29:=fun hu=>k278 p28 hu
   let p30:=fun hu=>k344 a4 hu
   let p31:=fun hu=>k124 a4 hu
   let p32:=fun hu=>k181 hu p4
   let p33:=fun hu=>k360 hu p5
   let p34:=nn (fun hu=>k423 p25 hu p29 p30 p31 p32 p33)
   let p35:=fun hu=>k377 hu
   let p36:=fun hu=>k250 hu p14
   let p37:=nn (fun hu=>k57 p35 p36 hu)
   let p38:=fun hu=>k339 hu p37
   let p39:=fun hu=>k260 hu p11
   let p40:=nn (fun hu=>k517 hu p19 p25 a2)
   let p41:=nn (fun hu=>k568 p11 p18 hu p40 p13 a3 a4)
   let p42:=fun hu=>k368 hu p41
   k489 p0 p1 p6 p7 p23 p24 p34 p38 p39 p18 p19 p42
  have k588:c 38 = 1 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k3 hu a1
   let p1:=fun hu=>k365 a1 hu
   let p2:=nn (fun hu=>k581 hu a1)
   let p3:=fun hu=>k289 hu p2
   let p4:=fun hu=>k474 hu p0 p1 p3
   let p5:=fun hu=>k67 a0 hu
   let p6:=fun hu=>k529 hu p4 p5 p1
   let p7:=fun hu=>k225 a0 hu
   let p8:=fun hu=>k466 hu p2
   k96 p6 p7 p8
  have k589:c 49 = 0 → c 51 ≠ 0 → c 40 ≠ 1 → c 46 ≠ 2 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k581 hu a5)
   let p1:=fun hu=>k149 hu p0
   let p2:=fun hu=>k583 hu a5
   let p3:=fun hu=>k542 hu a0 a1 p1 p2 a5
   let p4:=fun hu=>k587 hu p3 a3 a4 a5
   let p5:=fun hu=>k588 hu a5
   let p6:=nn (fun hu=>k569 hu p5 a0 a2 a4 a5)
   let p7:=fun hu=>k244 p6 hu
   let p8:=nn (fun hu=>k60 p4 p7 hu)
   let p9:=nn (fun hu=>k69 hu a2 p3)
   let p10:=fun hu=>k99 p9 hu
   let p11:=nn (fun hu=>k87 p10 hu a4)
   let p12:=fun hu=>k273 hu p11
   let p13:=nn (fun hu=>k502 hu a4 p12)
   k509 p8 p13 a5
  have k590:c 48 = 0 → c 40 ≠ 1 → c 46 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k99 hu a0
   let p1:=nn (fun hu=>k69 p0 a1 hu)
   let p2:=fun hu=>k311 p1 hu
   let p3:=fun hu=>k583 hu a3
   let p4:=fun hu=>k386 hu a2 p3
   let p5:=nn (fun hu=>k581 hu a3)
   let p6:=fun hu=>k149 hu p5
   let p7:=nn (fun hu=>k394 hu p2 p4 p3 p6)
   let p8:=fun hu=>k88 a0 hu
   let p9:=fun hu=>k360 hu p5
   k438 p7 p0 p8 p9
  have k591:c 51 ≠ 0 → c 40 ≠ 1 → c 46 ≠ 2 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k565 hu a1 a3
   let p1:=fun hu=>k590 hu a1 a2 a4
   let p2:=nn (fun hu=>k87 p1 hu a3)
   let p3:=fun hu=>k273 hu p2
   let p4:=nn (fun hu=>k502 hu a3 p3)
   let p5:=nn (fun hu=>k510 a0 a2 hu p0 p2 p4 a4)
   let p6:=fun hu=>k589 hu a0 a1 a2 a3 a4
   let p7:=fun hu=>k478 hu a2 p6
   let p8:=fun hu=>k583 hu a4
   k455 p5 p6 p7 p8
  have k592:c 40 ≠ 1 → c 46 ≠ 2 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k565 hu a0 a2
   let p1:=fun hu=>k588 hu a3
   let p2:=fun hu=>k3 hu a3
   let p3:=fun hu=>k344 a3 hu
   let p4:=fun hu=>k584 hu a2 a3
   let p5:=fun hu=>k590 hu a0 a1 a3
   let p6:=nn (fun hu=>k87 p5 hu a2)
   let p7:=fun hu=>k273 hu p6
   let p8:=nn (fun hu=>k502 hu a2 p7)
   let p9:=fun hu=>k329 hu p8
   let p10:=fun hu=>k430 hu p2 p3 p4 p9
   let p11:=fun hu=>k391 hu p4 p10
   let p12:=nn (fun hu=>k591 hu a0 a1 a2 a3)
   let p13:=fun hu=>k365 a3 hu
   let p14:=nn (fun hu=>k581 hu a3)
   let p15:=fun hu=>k289 hu p14
   let p16:=fun hu=>k474 hu p2 p13 p15
   let p17:=nn (fun hu=>k529 p12 p16 hu p13)
   let p18:=fun hu=>k357 hu p17
   let p19:=nn (fun hu=>k566 a1 hu p10 p4 p11 p0 p18 a3)
   let p20:=nn (fun hu=>k569 hu p1 p19 a0 a2 a3)
   let p21:=fun hu=>k56 p20 hu
   let p22:=fun hu=>k564 p0 p1 hu p21 a3
   let p23:=fun hu=>k244 p20 hu
   let p24:=fun hu=>k509 hu p8 a3
   k60 p22 p23 p24
  have k593:c 46 ≠ 2 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k592 hu a0 a1 a2)
   let p1:=fun hu=>k71 p0 hu
   let p2:=fun hu=>k583 hu a2
   let p3:=fun hu=>k386 hu a0 p2
   k585 p0 p1 p3 a1 a2
  have k594:c 40 = 1 → c 46 = 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k113 hu a1
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k270 p2 hu
   let p4:=fun hu=>k100 a0 hu
   let p5:=nn (fun hu=>k581 hu a2)
   let p6:=fun hu=>k451 a2 hu p4 p5
   let p7:=nn (fun hu=>k34 p3 hu p6)
   let p8:=fun hu=>k174 p7 hu
   let p9:=fun hu=>k131 a1 hu
   let p10:=nn (fun hu=>k91 hu p8 p9)
   let p11:=fun hu=>k252 hu p10
   let p12:=fun hu=>k268 a2 hu
   let p13:=fun hu=>k165 a2 hu
   let p14:=fun hu=>k187 hu p5
   let p15:=nn (fun hu=>k9 hu p13 p14)
   let p16:=fun hu=>k278 p15 hu
   let p17:=fun hu=>k344 a2 hu
   let p18:=fun hu=>k124 a2 hu
   let p19:=fun hu=>k360 hu p5
   let p20:=nn (fun hu=>k423 p3 p4 p16 p17 p18 hu p19)
   let p21:=fun hu=>k181 p20 hu
   let p22:=nn (fun hu=>k95 hu p12 p21)
   let p23:=fun hu=>k210 hu p22
   let p24:=fun hu=>k334 p7 hu
   let p25:=nn (fun hu=>k60 p23 p24 hu)
   let p26:=fun hu=>k245 hu p25
   let p27:=fun hu=>k116 p25 hu
   let p28:=fun hu=>k320 hu p10
   let p29:=fun hu=>k261 hu a0
   let p30:=nn (fun hu=>k7 p28 p29 hu)
   let p31:=fun hu=>k128 p30 hu
   let p32:=fun hu=>k219 hu a0
   let p33:=fun hu=>k71 a0 hu
   let p34:=fun hu=>k442 hu p32 p33 p28
   let p35:=nn (fun hu=>k458 p11 hu p26 p27 p24 p31 p34)
   let p36:=fun hu=>k192 a2 hu
   let p37:=nn (fun hu=>k80 hu p36 p27)
   k221 p35 p37
  have k595:c 31 = 1 → c 35 ≠ 2 → c 37 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k56 a0 hu
   let p1:=fun hu=>k110 hu a0
   let p2:=fun hu=>k393 hu p1 a2
   let p3:=fun hu=>k586 p0 hu p2 a2 a3
   let p4:=fun hu=>k244 a0 hu
   k60 p3 p4 a1
  have k596:c 12 = 1 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k3 hu a1
   let p1:=fun hu=>k365 a1 hu
   let p2:=nn (fun hu=>k581 hu a1)
   let p3:=fun hu=>k289 hu p2
   let p4:=fun hu=>k474 hu p0 p1 p3
   let p5:=fun hu=>k375 hu
   let p6:=fun hu=>k315 a0 hu
   let p7:=nn (fun hu=>k68 p5 p6 hu)
   let p8:=fun hu=>k139 hu p7
   let p9:=fun hu=>k529 hu p4 p8 p1
   let p10:=fun hu=>k347 a0 hu
   let p11:=fun hu=>k466 hu p2
   k96 p9 p10 p11
  have k597:c 25 = 0 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k221 a0 hu
   let p1:=fun hu=>k192 a2 hu
   let p2:=nn (fun hu=>k80 p0 p1 hu)
   let p3:=fun hu=>k116 hu p2
   let p4:=nn (fun hu=>k593 hu a1 a2)
   let p5:=fun hu=>k594 hu p4 a2
   let p6:=fun hu=>k565 hu p5 a1
   let p7:=fun hu=>k595 hu p3 p6 a2
   let p8:=fun hu=>k588 hu a2
   let p9:=fun hu=>k569 p7 p8 hu p5 a1 a2
   let p10:=fun hu=>k131 p4 hu
   let p11:=nn (fun hu=>k91 p9 hu p10)
   let p12:=fun hu=>k229 hu p4
   let p13:=fun hu=>k583 hu a2
   let p14:=nn (fun hu=>k440 p11 hu p12 p13)
   let p15:=nn (fun hu=>k581 hu a2)
   let p16:=nn (fun hu=>k451 a2 p14 hu p15)
   let p17:=fun hu=>k285 hu p16
   let p18:=fun hu=>k360 hu p15
   let p19:=nn (fun hu=>k36 hu p17 p18)
   let p20:=fun hu=>k596 hu a2
   let p21:=fun hu=>k341 a2 hu
   let p22:=nn (fun hu=>k505 a0 hu p20 p21)
   let p23:=nn (fun hu=>k421 p16 hu p22)
   let p24:=nn (fun hu=>k530 p23 p5 p12 hu)
   k117 p19 p24
  have k598:c 1 = 2 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k597 hu a1 a2
   let p1:=fun hu=>k302 a0 hu
   let p2:=nn (fun hu=>k41 p0 hu p1)
   let p3:=fun hu=>k177 p2 hu
   let p4:=fun hu=>k588 hu a2
   let p5:=nn (fun hu=>k593 hu a1 a2)
   let p6:=fun hu=>k594 hu p5 a2
   let p7:=fun hu=>k569 p3 p4 hu p6 a1 a2
   let p8:=fun hu=>k131 p5 hu
   let p9:=nn (fun hu=>k91 p7 hu p8)
   let p10:=fun hu=>k229 hu p5
   let p11:=fun hu=>k583 hu a2
   let p12:=nn (fun hu=>k440 p9 hu p10 p11)
   let p13:=nn (fun hu=>k581 hu a2)
   let p14:=nn (fun hu=>k451 a2 p12 hu p13)
   let p15:=fun hu=>k285 hu p14
   let p16:=fun hu=>k360 hu p13
   let p17:=nn (fun hu=>k36 hu p15 p16)
   let p18:=nn (fun hu=>k421 p14 hu a0)
   let p19:=nn (fun hu=>k530 p18 p6 p10 hu)
   k117 p17 p19
  have k599:c 49 = 1 → c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k593 hu a1 a2)
   let p1:=fun hu=>k594 hu p0 a2
   let p2:=fun hu=>k229 hu p0
   let p3:=fun hu=>k583 hu a2
   let p4:=nn (fun hu=>k440 a0 hu p2 p3)
   let p5:=nn (fun hu=>k581 hu a2)
   let p6:=nn (fun hu=>k451 a2 p4 hu p5)
   let p7:=fun hu=>k285 hu p6
   let p8:=fun hu=>k360 hu p5
   let p9:=nn (fun hu=>k36 hu p7 p8)
   let p10:=fun hu=>k117 p9 hu
   let p11:=fun hu=>k530 hu p1 p2 p10
   let p12:=fun hu=>k321 hu a0
   let p13:=fun hu=>k597 hu a1 a2
   let p14:=fun hu=>k253 hu a0
   let p15:=fun hu=>k565 hu p1 a1
   let p16:=fun hu=>k598 hu a1 a2
   let p17:=fun hu=>k94 a0 hu
   let p18:=fun hu=>k411 hu p13 p14 p15 p16 p17
   let p19:=nn (fun hu=>k69 p18 p1 hu)
   let p20:=fun hu=>k262 hu p19
   k7 p11 p12 p20
  have k600:c 48 ≠ 2 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k593 hu a0 a1)
   let p1:=fun hu=>k594 hu p0 a1
   let p2:=fun hu=>k597 hu a0 a1
   let p3:=fun hu=>k598 hu a0 a1
   let p4:=fun hu=>k599 hu a0 a1
   let p5:=fun hu=>k131 p0 hu
   let p6:=nn (fun hu=>k91 hu p4 p5)
   let p7:=fun hu=>k565 hu p1 a0
   let p8:=nn (fun hu=>k431 p2 p3 p6 hu p5 p7 p1)
   let p9:=nn (fun hu=>k595 p8 hu p7 a1)
   let p10:=fun hu=>k173 hu p6
   let p11:=fun hu=>k573 p9 p10 hu a0 a1
   let p12:=fun hu=>k320 hu p6
   let p13:=fun hu=>k583 hu a1
   let p14:=nn (fun hu=>k581 hu a1)
   let p15:=fun hu=>k149 hu p14
   let p16:=fun hu=>k446 hu p11 p12 p13 p15
   let p17:=nn (fun hu=>k69 hu p1 p16)
   let p18:=fun hu=>k218 hu p17
   let p19:=nn (fun hu=>k570 p9 hu p10 a1)
   let p20:=fun hu=>k3 hu a1
   let p21:=fun hu=>k344 a1 hu
   let p22:=fun hu=>k584 hu a0 a1
   let p23:=nn (fun hu=>k430 p19 p20 p21 p22 hu)
   let p24:=nn (fun hu=>k576 p23 hu a0 p21)
   let p25:=fun hu=>k15 hu p24
   let p26:=fun hu=>k360 hu p14
   let p27:=fun hu=>k401 hu p25 p16 p26
   k64 p18 p27 p7
  have k601:c 49 = 0 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k600 hu a1)
   let p2:=fun hu=>k90 hu p1
   let p3:=nn (fun hu=>k581 hu a1)
   let p4:=fun hu=>k451 a1 hu p2 p3
   let p5:=nn (fun hu=>k34 p0 hu p4)
   let p6:=fun hu=>k334 p5 hu
   let p7:=fun hu=>k192 a1 hu
   let p8:=fun hu=>k550 hu p6 a0 p1 p7
   let p9:=nn (fun hu=>k60 hu p6 p8)
   let p10:=fun hu=>k210 p9 hu
   let p11:=fun hu=>k268 a1 hu
   let p12:=fun hu=>k165 a1 hu
   let p13:=fun hu=>k187 hu p3
   let p14:=nn (fun hu=>k9 hu p12 p13)
   let p15:=fun hu=>k278 p14 hu
   let p16:=fun hu=>k344 a1 hu
   let p17:=fun hu=>k124 a1 hu
   let p18:=fun hu=>k286 hu p1
   let p19:=nn (fun hu=>k423 p0 p2 p15 p16 p17 hu p18)
   let p20:=fun hu=>k181 p19 hu
   k95 p10 p11 p20
  have k602:c 35 = 0 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k165 a1 hu
   let p1:=nn (fun hu=>k581 hu a1)
   let p2:=fun hu=>k187 hu p1
   let p3:=nn (fun hu=>k9 hu p0 p2)
   let p4:=fun hu=>k333 hu a0
   let p5:=nn (fun hu=>k600 hu a1)
   let p6:=fun hu=>k90 hu p5
   let p7:=fun hu=>k344 a1 hu
   let p8:=fun hu=>k124 a1 hu
   let p9:=fun hu=>k210 a0 hu
   let p10:=fun hu=>k268 a1 hu
   let p11:=nn (fun hu=>k95 p9 p10 hu)
   let p12:=fun hu=>k181 hu p11
   let p13:=fun hu=>k286 hu p5
   let p14:=nn (fun hu=>k423 p4 p6 hu p7 p8 p12 p13)
   k278 p3 p14
  have k603:c 40 = 0 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k379 hu
   let p1:=nn (fun hu=>k600 hu a1)
   let p2:=fun hu=>k264 hu p1
   let p3:=nn (fun hu=>k6 p0 hu p2)
   let p4:=fun hu=>k601 hu a1
   let p5:=fun hu=>k602 hu a1
   let p6:=fun hu=>k192 a1 hu
   let p7:=fun hu=>k90 hu p1
   let p8:=nn (fun hu=>k581 hu a1)
   let p9:=fun hu=>k451 a1 hu p7 p8
   let p10:=fun hu=>k260 hu a0
   let p11:=fun hu=>k583 hu a1
   let p12:=nn (fun hu=>k460 p4 p5 p6 p9 hu a0 p10 p11)
   k140 p3 p12
  have k604:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k601 hu a0
   let p1:=nn (fun hu=>k600 hu a0)
   let p2:=fun hu=>k90 hu p1
   let p3:=nn (fun hu=>k581 hu a0)
   let p4:=fun hu=>k451 a0 hu p2 p3
   let p5:=fun hu=>k603 hu a0
   let p6:=fun hu=>k286 hu p1
   let p7:=fun hu=>k438 hu p5 p2 p6
   let p8:=fun hu=>k583 hu a0
   let p9:=fun hu=>k149 hu p3
   let p10:=fun hu=>k385 hu p7 p8 p9
   let p11:=fun hu=>k440 hu p4 p10 p8
   let p12:=fun hu=>k101 hu p1
   let p13:=nn (fun hu=>k69 p5 hu p12)
   let p14:=fun hu=>k389 p13 hu p8 p9
   k91 p0 p11 p14
  have k605:c 45 = 0 → c 20 ≠ 0 → c 9 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k221 hu a0
   let p1:=fun hu=>k191 hu a0
   let p2:=fun hu=>k604 hu
   let p3:=nn (fun hu=>k2 p1 p2 hu)
   let p4:=fun hu=>k137 p3 hu
   let p5:=nn (fun hu=>k31 a1 hu p4)
   let p6:=fun hu=>k151 hu p5
   let p7:=nn (fun hu=>k16 hu p6 a2)
   let p8:=nn (fun hu=>k474 p7 p1 hu p4)
   let p9:=fun hu=>k201 p8 hu
   let p10:=fun hu=>k367 p7 hu
   let p11:=nn (fun hu=>k66 p10 a3 hu)
   let p12:=fun hu=>k226 p11 hu
   let p13:=nn (fun hu=>k96 hu p9 p12)
   let p14:=fun hu=>k215 hu p13
   let p15:=fun hu=>k305 p3 hu
   let p16:=nn (fun hu=>k17 p14 hu p15)
   let p17:=fun hu=>k350 p16 hu
   let p18:=fun hu=>k346 hu p13
   let p19:=fun hu=>k375 hu
   let p20:=fun hu=>k139 p11 hu
   let p21:=nn (fun hu=>k68 p19 hu p20)
   let p22:=fun hu=>k315 hu p21
   let p23:=nn (fun hu=>k18 p18 p22 hu)
   let p24:=fun hu=>k169 p23 hu
   let p25:=nn (fun hu=>k50 hu p17 p24)
   let p26:=fun hu=>k102 hu p25
   let p27:=fun hu=>k342 p3 hu
   let p28:=nn (fun hu=>k29 p26 hu p27)
   let p29:=fun hu=>k324 p28 hu
   let p30:=fun hu=>k246 hu p25
   let p31:=fun hu=>k377 hu
   let p32:=fun hu=>k339 p23 hu
   let p33:=nn (fun hu=>k57 p31 hu p32)
   let p34:=fun hu=>k336 hu p33
   let p35:=nn (fun hu=>k4 p30 p34 hu)
   let p36:=fun hu=>k302 p35 hu
   k41 p0 p29 p36
  have k606:c 48 = 2 → c 43 = 2 → c 22 = 0 → c 45 ≠ 1 → c 40 ≠ 0 → c 21 ≠ 0 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k108 hu a1
   let p1:=fun hu=>k90 hu a0
   let p2:=fun hu=>k286 hu a0
   let p3:=fun hu=>k438 hu a4 p1 p2
   let p4:=fun hu=>k229 a1 hu
   let p5:=fun hu=>k582 p0 p3 p4 hu
   let p6:=nn (fun hu=>k72 hu p3 p0)
   let p7:=fun hu=>k117 hu p6
   let p8:=nn (fun hu=>k36 p7 hu p2)
   let p9:=fun hu=>k359 p8 hu
   let p10:=nn (fun hu=>k385 a1 p3 a5 hu)
   let p11:=fun hu=>k149 p10 hu
   let p12:=nn (fun hu=>k97 hu p9 p11)
   let p13:=fun hu=>k287 hu p12
   let p14:=fun hu=>k172 hu p10
   let p15:=fun hu=>k196 hu a1
   let p16:=fun hu=>k572 hu p15
   let p17:=fun hu=>k605 hu p13 p14 p16
   let p18:=nn (fun hu=>k80 p17 a3 hu)
   let p19:=fun hu=>k193 hu p18
   let p20:=nn (fun hu=>k2 hu p5 p19)
   let p21:=fun hu=>k230 hu p6
   let p22:=nn (fun hu=>k498 hu p20 p21 p3 a2)
   let p23:=fun hu=>k267 p20 hu
   let p24:=fun hu=>k116 hu p18
   let p25:=nn (fun hu=>k60 a6 hu p24)
   let p26:=fun hu=>k211 p25 hu
   let p27:=nn (fun hu=>k95 p23 p26 hu)
   k181 p22 p27
  have k607:c 45 = 2 → c 48 ≠ 2 → c 22 = 0 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k600 a1 hu
   let p1:=fun hu=>k193 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k123 p2 hu
   let p4:=fun hu=>k207 a2 hu
   let p5:=fun hu=>k267 p2 hu
   let p6:=fun hu=>k116 hu a0
   let p7:=nn (fun hu=>k60 a3 hu p6)
   let p8:=fun hu=>k211 p7 hu
   let p9:=nn (fun hu=>k95 p5 p8 hu)
   let p10:=fun hu=>k181 hu p9
   let p11:=nn (fun hu=>k85 p4 hu p10)
   let p12:=fun hu=>k160 hu p11
   let p13:=nn (fun hu=>k391 a2 hu p10)
   let p14:=nn (fun hu=>k562 p13 hu a1)
   let p15:=fun hu=>k155 hu p14
   k27 p3 p12 p15
  have k608:c 44 = 1 → c 8 ≠ 0 → c 5 ≠ 1 → c 52 ≠ 2 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k189 hu a0
   let p1:=nn (fun hu=>k12 a1 p0 hu)
   let p2:=fun hu=>k273 a0 hu
   let p3:=nn (fun hu=>k87 hu p2 a4)
   let p4:=fun hu=>k284 hu p3
   k501 p1 p4 a3 a2
  have k609:c 27 = 2 → c 45 = 0 → c 48 ≠ 2 → c 38 ≠ 1 → c 46 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k191 hu a1
   let p1:=fun hu=>k172 hu a0
   let p2:=nn (fun hu=>k605 a1 hu p1 a3)
   let p3:=fun hu=>k287 p2 hu
   let p4:=fun hu=>k149 a0 hu
   let p5:=nn (fun hu=>k97 p3 hu p4)
   let p6:=fun hu=>k186 hu p5
   let p7:=fun hu=>k581 p4 hu
   let p8:=nn (fun hu=>k2 p0 p7 hu)
   let p9:=fun hu=>k166 p8 hu
   let p10:=nn (fun hu=>k9 hu p6 p9)
   let p11:=fun hu=>k278 p10 hu
   let p12:=fun hu=>k608 hu p11 p6 p4 a2
   let p13:=nn (fun hu=>k502 hu a2 p12)
   let p14:=fun hu=>k190 hu p13
   let p15:=nn (fun hu=>k12 p11 hu p14)
   let p16:=fun hu=>k258 p15 hu
   let p17:=fun hu=>k329 hu p13
   let p18:=fun hu=>k562 hu p17 a2
   let p19:=fun hu=>k269 p8 hu
   let p20:=nn (fun hu=>k429 hu a4 a5 p0 p16 p18 p17 p19)
   k430 p20 p0 p16 p18 p17
  have k610:c 52 ≠ 2 → c 52 ≠ 0 → c 0 ≠ 0 → c 48 ≠ 2 → c 46 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k97 a1 hu a0)
   let p1:=fun hu=>k186 hu p0
   let p2:=fun hu=>k581 a0 hu
   let p3:=nn (fun hu=>k2 a2 p2 hu)
   let p4:=fun hu=>k166 p3 hu
   let p5:=nn (fun hu=>k9 hu p1 p4)
   let p6:=fun hu=>k278 p5 hu
   let p7:=fun hu=>k608 hu p6 p1 a0 a3
   let p8:=nn (fun hu=>k502 hu a3 p7)
   let p9:=fun hu=>k190 hu p8
   let p10:=nn (fun hu=>k12 p6 hu p9)
   let p11:=fun hu=>k258 p10 hu
   let p12:=fun hu=>k329 hu p8
   let p13:=fun hu=>k562 hu p12 a3
   let p14:=fun hu=>k269 p3 hu
   let p15:=nn (fun hu=>k429 hu a4 a5 a2 p11 p13 p12 p14)
   k430 p15 a2 p11 p13 p12
  have k611:c 22 = 0 → c 43 ≠ 0 → c 45 ≠ 1 → c 40 ≠ 0 → c 21 ≠ 0 → c 35 ≠ 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k270 hu a0
   let p1:=fun hu=>k376 hu
   let p2:=nn (fun hu=>k10 p0 p1 hu)
   let p3:=fun hu=>k113 p2 hu
   let p4:=fun hu=>k386 hu p3 a4
   let p5:=nn (fun hu=>k75 a1 p4 hu)
   let p6:=fun hu=>k606 hu p5 a0 a2 a3 a4 a5
   let p7:=fun hu=>k607 hu p6 a0 a5
   let p8:=nn (fun hu=>k80 hu a2 p7)
   let p9:=fun hu=>k196 hu p5
   let p10:=fun hu=>k572 hu p9
   let p11:=fun hu=>k609 hu p8 p6 p10 p3 a6
   let p12:=nn (fun hu=>k385 p5 hu a4 p11)
   let p13:=nn (fun hu=>k32 a4 hu p9)
   let p14:=nn (fun hu=>k486 p13 hu)
   let p15:=fun hu=>k133 hu p14
   let p16:=nn (fun hu=>k47 hu p15 p11)
   let p17:=fun hu=>k147 p16 hu
   let p18:=fun hu=>k191 hu p8
   let p19:=nn (fun hu=>k610 hu p17 p18 p6 p3 a6)
   let p20:=fun hu=>k360 hu p19
   let p21:=nn (fun hu=>k438 p12 a3 hu p20)
   let p22:=fun hu=>k273 hu p21
   let p23:=nn (fun hu=>k502 hu p6 p22)
   let p24:=fun hu=>k329 hu p23
   let p25:=fun hu=>k562 hu p24 p6
   let p26:=nn (fun hu=>k391 a0 p25 hu)
   let p27:=fun hu=>k118 hu p12
   let p28:=nn (fun hu=>k36 hu p27 p20)
   let p29:=fun hu=>k372 hu p28
   let p30:=fun hu=>k190 hu p23
   let p31:=nn (fun hu=>k12 p29 hu p30)
   let p32:=fun hu=>k258 p31 hu
   k430 p26 p18 p32 p25 p24
  have k612:c 48 ≠ 2 → c 43 = 2 → c 45 = 0 → c 50 ≠ 2 → c 27 ≠ 1 → c 46 ≠ 2 → c 40 ≠ 0 → c 21 ≠ 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k191 hu a2
   let p1:=fun hu=>k196 hu a1
   let p2:=fun hu=>k572 hu p1
   let p3:=fun hu=>k609 hu a2 a0 p2 a5 a8
   let p4:=nn (fun hu=>k385 a1 hu a7 p3)
   let p5:=fun hu=>k118 hu p4
   let p6:=nn (fun hu=>k47 hu a4 p3)
   let p7:=fun hu=>k147 p6 hu
   let p8:=nn (fun hu=>k610 hu p7 p0 a0 a5 a8)
   let p9:=fun hu=>k360 hu p8
   let p10:=nn (fun hu=>k36 hu p5 p9)
   let p11:=fun hu=>k372 hu p10
   let p12:=nn (fun hu=>k438 p4 a6 hu p9)
   let p13:=fun hu=>k273 hu p12
   let p14:=nn (fun hu=>k502 hu a0 p13)
   let p15:=fun hu=>k190 hu p14
   let p16:=nn (fun hu=>k12 p11 hu p15)
   let p17:=fun hu=>k258 p16 hu
   let p18:=fun hu=>k329 hu p14
   let p19:=fun hu=>k562 hu p18 a0
   let p20:=nn (fun hu=>k429 hu a5 a8 p0 p17 p19 p18 a3)
   k430 p20 p0 p17 p19 p18
  have k613:c 43 ≠ 0 → c 45 ≠ 1 → c 40 ≠ 0 → c 21 ≠ 0 → c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k611 hu a0 a1 a2 a3 a4 a6
   let p1:=nn (fun hu=>k34 p0 hu a5)
   let p2:=fun hu=>k334 p1 hu
   let p3:=nn (fun hu=>k60 a4 p2 hu)
   let p4:=fun hu=>k116 p3 hu
   let p5:=nn (fun hu=>k80 hu a1 p4)
   let p6:=fun hu=>k174 p1 hu
   let p7:=nn (fun hu=>k91 a6 p6 hu)
   let p8:=fun hu=>k131 hu p7
   let p9:=fun hu=>k386 hu p8 a3
   let p10:=nn (fun hu=>k75 a0 p9 hu)
   let p11:=fun hu=>k212 p3 hu
   let p12:=fun hu=>k487 p7 a2 hu a3
   let p13:=nn (fun hu=>k612 hu p10 p5 p11 p12 p8 a2 a3 a6)
   let p14:=fun hu=>k90 hu p13
   let p15:=fun hu=>k286 hu p13
   let p16:=fun hu=>k438 hu a2 p14 p15
   let p17:=nn (fun hu=>k385 p10 p16 a3 hu)
   let p18:=fun hu=>k172 hu p17
   let p19:=fun hu=>k196 hu p10
   let p20:=fun hu=>k572 hu p19
   let p21:=nn (fun hu=>k605 p5 hu p18 p20)
   let p22:=fun hu=>k108 hu p10
   let p23:=nn (fun hu=>k72 hu p16 p22)
   let p24:=fun hu=>k117 hu p23
   let p25:=nn (fun hu=>k36 p24 hu p15)
   let p26:=fun hu=>k359 p25 hu
   let p27:=fun hu=>k149 p17 hu
   let p28:=nn (fun hu=>k97 hu p26 p27)
   k287 p21 p28
  have k614:c 45 = 0 → c 52 ≠ 2 → c 48 ≠ 2 → c 27 ≠ 1 → c 46 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k191 hu a0
   let p1:=nn (fun hu=>k610 a1 hu p0 a2 a4 a5)
   let p2:=fun hu=>k287 hu p1
   let p3:=fun hu=>k147 hu p1
   let p4:=nn (fun hu=>k47 p3 a3 hu)
   let p5:=fun hu=>k172 hu p4
   let p6:=fun hu=>k134 p4 hu
   let p7:=fun hu=>k512 hu p6
   let p8:=fun hu=>k572 hu p7
   k605 a0 p2 p5 p8
  have k615:c 45 = 2 → c 48 ≠ 2 → c 35 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k607 a0 a1 hu a2
   let p1:=nn (fun hu=>k34 p0 hu a3)
   let p2:=fun hu=>k116 hu a0
   let p3:=nn (fun hu=>k60 a2 hu p2)
   k334 p1 p3
  have k616:c 45 ≠ 1 → c 40 ≠ 0 → c 21 ≠ 0 → c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k613 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k293 hu p0
   let p2:=fun hu=>k455 hu a5 a4 a2
   let p3:=nn (fun hu=>k7 p1 hu p2)
   let p4:=fun hu=>k261 p3 hu
   let p5:=nn (fun hu=>k69 a1 p4 hu)
   let p6:=fun hu=>k101 p5 hu
   let p7:=fun hu=>k615 hu p6 a3 a4
   let p8:=nn (fun hu=>k80 hu a0 p7)
   let p9:=fun hu=>k76 p0 hu
   let p10:=fun hu=>k440 hu a4 p9 a2
   let p11:=nn (fun hu=>k91 a5 p10 hu)
   let p12:=fun hu=>k487 p11 a1 hu a2
   let p13:=fun hu=>k131 hu p11
   let p14:=nn (fun hu=>k614 p8 hu p6 p12 p13 a5)
   let p15:=nn (fun hu=>k397 p5 hu p1 a2 p14)
   let p16:=fun hu=>k189 p15 hu
   let p17:=nn (fun hu=>k502 hu p6 p16)
   let p18:=fun hu=>k258 p15 hu
   let p19:=fun hu=>k191 hu p8
   let p20:=fun hu=>k500 p17 p18 hu p19
   let p21:=fun hu=>k15 p15 hu
   let p22:=fun hu=>k576 hu p21 p6 p18
   let p23:=fun hu=>k562 hu p22 p6
   let p24:=fun hu=>k604 hu
   let p25:=nn (fun hu=>k2 p19 p24 hu)
   let p26:=fun hu=>k269 p25 hu
   k429 p20 p13 a5 p19 p18 p23 p22 p26
  have k617:c 46 ≠ 2 → c 52 = 2 → c 41 ≠ 2 → c 48 ≠ 2 → c 50 ≠ 2 → c 40 ≠ 0 → c 21 ≠ 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k386 hu a0 a6
   let p1:=fun hu=>k149 hu a1
   let p2:=nn (fun hu=>k394 hu a2 p0 a6 p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k360 hu a1
   let p5:=nn (fun hu=>k36 hu p3 p4)
   let p6:=fun hu=>k372 hu p5
   let p7:=nn (fun hu=>k438 p2 a5 hu p4)
   let p8:=fun hu=>k273 hu p7
   let p9:=nn (fun hu=>k502 hu a3 p8)
   let p10:=fun hu=>k190 hu p9
   let p11:=nn (fun hu=>k12 p6 hu p10)
   let p12:=fun hu=>k279 hu p11
   let p13:=fun hu=>k187 hu a1
   let p14:=nn (fun hu=>k9 hu p12 p13)
   let p15:=fun hu=>k164 hu p14
   let p16:=fun hu=>k258 p11 hu
   let p17:=fun hu=>k329 hu p9
   let p18:=fun hu=>k562 hu p17 a3
   let p19:=nn (fun hu=>k429 hu a0 a7 p15 p16 p18 p17 a4)
   k430 p19 p15 p16 p18 p17
  have k618:c 46 = 2 → c 21 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 hu a0
   let p1:=fun hu=>k440 hu a2 p0 a1
   let p2:=fun hu=>k131 a0 hu
   k91 a3 p1 p2
  have k619:c 52 = 2 → c 48 ≠ 2 → c 50 ≠ 2 → c 40 ≠ 0 → c 21 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k618 hu a4 a5 a6
   let p1:=nn (fun hu=>k617 p0 a0 hu a1 a2 a3 a4 a6)
   let p2:=fun hu=>k311 hu p1
   let p3:=nn (fun hu=>k69 a3 hu p2)
   let p4:=fun hu=>k108 p1 hu
   let p5:=fun hu=>k440 hu a5 p4 a4
   let p6:=nn (fun hu=>k91 a6 p5 hu)
   let p7:=fun hu=>k149 hu a0
   k389 p3 p6 a4 p7
  have k620:c 41 = 2 → c 40 ≠ 0 → c 21 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k311 hu a0
   let p1:=nn (fun hu=>k69 a1 hu p0)
   let p2:=fun hu=>k108 a0 hu
   let p3:=fun hu=>k440 hu a3 p2 a2
   let p4:=nn (fun hu=>k91 a4 p3 hu)
   let p5:=fun hu=>k232 hu a0
   k389 p1 p4 a2 p5
  have k621:c 28 = 0 → c 12 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k246 hu a0
   let p2:=nn (fun hu=>k4 p1 hu a2)
   let p3:=fun hu=>k336 p2 hu
   let p4:=fun hu=>k167 hu a0
   let p5:=nn (fun hu=>k18 p4 a1 hu)
   let p6:=fun hu=>k339 p5 hu
   k57 p0 p3 p6
  have k622:c 12 ≠ 1 → c 19 ≠ 2 → c 51 ≠ 2 → c 0 = 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k621 hu a0 a4
   let p1:=fun hu=>k340 a3 hu
   let p2:=nn (fun hu=>k29 p1 hu a1)
   let p3:=fun hu=>k103 p2 hu
   let p4:=nn (fun hu=>k50 p0 p3 hu)
   let p5:=fun hu=>k169 hu p4
   let p6:=nn (fun hu=>k18 hu a0 p5)
   let p7:=nn (fun hu=>k479 a3 a1 p0 hu)
   let p8:=fun hu=>k216 p7 hu
   let p9:=nn (fun hu=>k96 hu p8 a2)
   k346 p6 p9
  have k623:c 12 = 1 → c 51 ≠ 2 → c 16 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 a0 hu
   let p1:=nn (fun hu=>k96 hu p0 a1)
   let p2:=fun hu=>k375 hu
   let p3:=fun hu=>k315 a0 hu
   let p4:=nn (fun hu=>k68 p2 p3 hu)
   let p5:=fun hu=>k139 hu p4
   k529 p1 a3 p5 a2
  have k624:c 27 = 0 → c 1 ≠ 2 → c 52 ≠ 2 → c 48 ≠ 2 → c 25 ≠ 1 → c 46 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k610 a2 p0 hu a3 a5 a6)
   let p2:=fun hu=>k364 p1 hu
   let p3:=fun hu=>k170 hu a0
   let p4:=fun hu=>k135 p1 hu
   let p5:=nn (fun hu=>k97 p0 hu a2)
   let p6:=fun hu=>k288 hu p5
   let p7:=nn (fun hu=>k31 p4 p6 hu)
   let p8:=fun hu=>k152 hu p7
   let p9:=nn (fun hu=>k16 p3 hu p8)
   let p10:=fun hu=>k234 p9 hu
   let p11:=nn (fun hu=>k25 p2 p10 hu)
   let p12:=fun hu=>k202 p11 hu
   let p13:=fun hu=>k623 hu p12 p10 p3
   let p14:=fun hu=>k621 hu p13 a1
   let p15:=nn (fun hu=>k622 p13 hu p12 p1 a1)
   let p16:=fun hu=>k30 hu p15
   let p17:=fun hu=>k390 hu p14 p16 a1
   let p18:=fun hu=>k325 p15 hu
   k41 p17 a4 p18
  have k625:c 19 = 2 → c 12 ≠ 1 → c 1 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k30 hu a0
   let p1:=fun hu=>k505 hu a2 a1 p0
   let p2:=fun hu=>k325 a0 hu
   k41 p1 a3 p2
  have k626:c 51 = 2 → c 16 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k134 a2 hu
   let p1:=fun hu=>k512 hu p0
   let p2:=fun hu=>k572 hu p1
   let p3:=fun hu=>k226 hu a0
   let p4:=nn (fun hu=>k66 hu p2 p3)
   let p5:=fun hu=>k367 hu p4
   let p6:=fun hu=>k202 hu a0
   let p7:=nn (fun hu=>k25 a1 hu p6)
   let p8:=fun hu=>k234 hu p7
   let p9:=fun hu=>k172 hu a2
   k16 p5 p8 p9
  have k627:c 12 ≠ 1 → c 51 ≠ 2 → c 0 = 0 → c 1 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k622 a0 hu a1 a2 a3)
   k625 p0 a0 a3 a4
  have k628:c 0 = 0 → c 27 = 2 → c 1 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k364 a0 hu
   let p1:=fun hu=>k626 hu p0 a1
   let p2:=nn (fun hu=>k627 hu p1 a0 a2 a3)
   let p3:=fun hu=>k347 p2 hu
   let p4:=nn (fun hu=>k96 hu p3 p1)
   let p5:=fun hu=>k224 hu p4
   let p6:=fun hu=>k134 a1 hu
   let p7:=fun hu=>k512 hu p6
   let p8:=fun hu=>k572 hu p7
   let p9:=fun hu=>k375 hu
   let p10:=fun hu=>k315 p2 hu
   let p11:=nn (fun hu=>k68 p9 p10 hu)
   let p12:=fun hu=>k139 hu p11
   k66 p5 p8 p12
  have k629:c 1 ≠ 2 → c 27 ≠ 1 → c 52 ≠ 2 → c 48 ≠ 2 → c 25 ≠ 1 → c 46 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k624 hu a0 a2 a3 a4 a5 a6
   let p2:=nn (fun hu=>k47 p1 a1 hu)
   let p3:=fun hu=>k628 hu p2 a0 a4
   let p4:=nn (fun hu=>k610 a2 hu p3 a3 a5 a6)
   let p5:=fun hu=>k287 hu p4
   let p6:=fun hu=>k581 a2 hu
   let p7:=nn (fun hu=>k2 p3 p6 hu)
   let p8:=fun hu=>k137 p7 hu
   let p9:=nn (fun hu=>k31 p5 hu p8)
   let p10:=fun hu=>k151 hu p9
   let p11:=fun hu=>k172 hu p2
   let p12:=nn (fun hu=>k16 hu p10 p11)
   let p13:=fun hu=>k367 p12 hu
   let p14:=fun hu=>k134 p2 hu
   let p15:=fun hu=>k512 hu p14
   let p16:=fun hu=>k572 hu p15
   let p17:=nn (fun hu=>k66 p13 p16 hu)
   let p18:=fun hu=>k139 p17 hu
   let p19:=nn (fun hu=>k68 p0 hu p18)
   let p20:=fun hu=>k315 hu p19
   let p21:=fun hu=>k621 hu p20 a0
   let p22:=nn (fun hu=>k474 p12 p3 hu p8)
   let p23:=fun hu=>k201 p22 hu
   let p24:=fun hu=>k233 p12 hu
   let p25:=fun hu=>k626 hu p24 p2
   let p26:=nn (fun hu=>k96 hu p23 p25)
   let p27:=fun hu=>k215 hu p26
   let p28:=fun hu=>k305 p7 hu
   let p29:=nn (fun hu=>k17 p27 hu p28)
   let p30:=fun hu=>k350 p29 hu
   let p31:=fun hu=>k346 hu p26
   let p32:=nn (fun hu=>k18 p31 p20 hu)
   let p33:=fun hu=>k169 p32 hu
   k50 p21 p30 p33
  have k630:c 1 = 2 → c 48 ≠ 2 → c 31 ≠ 2 → c 25 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k302 a0 hu
   let p1:=nn (fun hu=>k41 hu a3 p0)
   let p2:=fun hu=>k176 p1 hu
   let p3:=nn (fun hu=>k54 p2 hu a2)
   let p4:=fun hu=>k110 hu p3
   let p5:=fun hu=>k158 a0 hu
   let p6:=nn (fun hu=>k22 hu p4 p5)
   let p7:=fun hu=>k126 hu p6
   let p8:=nn (fun hu=>k393 a0 p4 hu)
   let p9:=nn (fun hu=>k565 p8 hu a1)
   let p10:=fun hu=>k261 hu p9
   k7 p7 p10 a4
  have k631:c 27 = 1 → c 41 ≠ 2 → c 43 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=fun hu=>k49 a0 hu
   k394 p0 a1 a2 a3 p1
  have k632:c 48 ≠ 2 → c 1 ≠ 2 → c 50 ≠ 2 → c 25 ≠ 1 → c 40 ≠ 0 → c 21 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k619 hu a0 a2 a4 a5 a6 a7
   let p1:=fun hu=>k618 hu a5 a6 a7
   let p2:=nn (fun hu=>k629 a1 hu p0 a0 a3 p1 a7)
   let p3:=fun hu=>k620 hu a4 a5 a6 a7
   let p4:=nn (fun hu=>k631 p2 p3 hu a5)
   k386 p4 p1 a5
  have k633:c 1 ≠ 2 → c 50 ≠ 2 → c 25 ≠ 1 → c 40 ≠ 0 → c 21 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k375 hu
   let p1:=nn (fun hu=>k632 hu a0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k90 hu p1
   let p3:=fun hu=>k286 hu p1
   let p4:=fun hu=>k438 hu a3 p2 p3
   let p5:=fun hu=>k620 hu a3 a4 a5 a6
   let p6:=nn (fun hu=>k72 hu p4 p5)
   let p7:=fun hu=>k117 hu p6
   let p8:=nn (fun hu=>k36 p7 hu p3)
   let p9:=fun hu=>k359 p8 hu
   let p10:=fun hu=>k618 hu a4 a5 a6
   let p11:=fun hu=>k386 hu p10 a4
   let p12:=nn (fun hu=>k394 p4 p5 p11 a4 hu)
   let p13:=fun hu=>k149 p12 hu
   let p14:=nn (fun hu=>k97 hu p9 p13)
   let p15:=fun hu=>k287 hu p14
   let p16:=fun hu=>k628 hu p12 a0 a2
   let p17:=fun hu=>k604 hu
   let p18:=nn (fun hu=>k2 p16 p17 hu)
   let p19:=fun hu=>k137 p18 hu
   let p20:=nn (fun hu=>k31 p15 hu p19)
   let p21:=fun hu=>k151 hu p20
   let p22:=fun hu=>k172 hu p12
   let p23:=nn (fun hu=>k16 hu p21 p22)
   let p24:=fun hu=>k367 p23 hu
   let p25:=fun hu=>k106 p6 hu
   let p26:=nn (fun hu=>k75 p25 p11 hu)
   let p27:=fun hu=>k196 hu p26
   let p28:=fun hu=>k572 hu p27
   let p29:=nn (fun hu=>k66 p24 p28 hu)
   let p30:=fun hu=>k139 p29 hu
   let p31:=nn (fun hu=>k68 p0 hu p30)
   let p32:=fun hu=>k315 hu p31
   let p33:=fun hu=>k621 hu p32 a0
   let p34:=nn (fun hu=>k474 p23 p16 hu p19)
   let p35:=fun hu=>k201 p34 hu
   let p36:=fun hu=>k233 p23 hu
   let p37:=fun hu=>k626 hu p36 p12
   let p38:=nn (fun hu=>k96 hu p35 p37)
   let p39:=fun hu=>k215 hu p38
   let p40:=fun hu=>k305 p18 hu
   let p41:=nn (fun hu=>k17 p39 hu p40)
   let p42:=fun hu=>k350 p41 hu
   let p43:=fun hu=>k346 hu p38
   let p44:=nn (fun hu=>k18 p43 p32 hu)
   let p45:=fun hu=>k169 p44 hu
   k50 p33 p42 p45
  have k634:c 40 ≠ 0 → c 21 ≠ 0 → c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k616 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k115 hu p0
   let p2:=nn (fun hu=>k60 a2 p1 hu)
   let p3:=fun hu=>k212 p2 hu
   let p4:=fun hu=>k222 hu p0
   let p5:=nn (fun hu=>k633 hu p3 p4 a0 a1 a3 a4)
   let p6:=fun hu=>k245 hu p2
   let p7:=fun hu=>k455 hu a4 a3 a1
   let p8:=nn (fun hu=>k630 p5 hu p6 p4 p7)
   let p9:=fun hu=>k101 hu p8
   let p10:=nn (fun hu=>k69 a0 hu p9)
   let p11:=fun hu=>k261 hu p10
   let p12:=nn (fun hu=>k7 hu p11 p7)
   let p13:=fun hu=>k302 p5 hu
   let p14:=nn (fun hu=>k41 hu p4 p13)
   let p15:=fun hu=>k176 p14 hu
   let p16:=nn (fun hu=>k54 p15 hu p6)
   let p17:=fun hu=>k110 hu p16
   let p18:=fun hu=>k158 p5 hu
   let p19:=nn (fun hu=>k22 hu p17 p18)
   k126 p12 p19
  have k635:c 0 = 2 → c 20 ≠ 1 → c 9 ≠ 2 → c 19 ≠ 0 → c 37 ≠ 1 → c 28 ≠ 2 → c 40 = 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=nn (fun hu=>k31 hu a1 p0)
   let p2:=fun hu=>k150 hu p1
   let p3:=nn (fun hu=>k16 p2 hu a2)
   let p4:=fun hu=>k234 p3 hu
   let p5:=fun hu=>k366 a0 hu
   let p6:=nn (fun hu=>k25 hu p4 p5)
   let p7:=fun hu=>k200 p6 hu
   let p8:=fun hu=>k342 a0 hu
   let p9:=nn (fun hu=>k29 a3 hu p8)
   let p10:=fun hu=>k103 p9 hu
   let p11:=nn (fun hu=>k50 hu p10 a5)
   let p12:=fun hu=>k349 hu p11
   let p13:=fun hu=>k305 a0 hu
   let p14:=nn (fun hu=>k17 p12 hu p13)
   let p15:=fun hu=>k216 p14 hu
   let p16:=fun hu=>k260 hu a6
   let p17:=fun hu=>k457 a0 a7 a4 a6 p16 hu
   k96 p7 p15 p17
  have k636:c 27 = 2 → c 52 ≠ 2 → c 50 ≠ 2 → c 19 ≠ 0 → c 23 ≠ 2 → c 44 ≠ 2 → c 37 ≠ 1 → c 28 ≠ 2 → c 40 = 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k581 a1 hu
   let p1:=fun hu=>k309 a8 hu
   let p2:=fun hu=>k232 a0 hu
   let p3:=nn (fun hu=>k72 p1 hu p2)
   let p4:=fun hu=>k118 hu p3
   let p5:=nn (fun hu=>k36 hu p4 a4)
   let p6:=fun hu=>k358 p5 hu
   let p7:=nn (fun hu=>k97 p6 hu a1)
   let p8:=fun hu=>k288 hu p7
   let p9:=fun hu=>k172 hu a0
   let p10:=fun hu=>k635 hu p8 p9 a3 a6 a7 a8 a9
   let p11:=nn (fun hu=>k2 hu p0 p10)
   let p12:=fun hu=>k123 p11 hu
   let p13:=fun hu=>k372 hu p5
   let p14:=fun hu=>k164 p11 hu
   let p15:=fun hu=>k186 hu p7
   let p16:=nn (fun hu=>k9 p14 p15 hu)
   let p17:=fun hu=>k280 p16 hu
   let p18:=nn (fun hu=>k12 p13 hu p17)
   let p19:=fun hu=>k189 p18 hu
   let p20:=nn (fun hu=>k77 hu p19 a5)
   let p21:=fun hu=>k327 hu p20
   let p22:=fun hu=>k343 p11 hu
   let p23:=fun hu=>k258 p18 hu
   let p24:=nn (fun hu=>k20 p22 p23 hu)
   let p25:=fun hu=>k283 p24 hu
   let p26:=nn (fun hu=>k45 p21 hu p25)
   let p27:=fun hu=>k154 hu p26
   let p28:=nn (fun hu=>k27 p12 p27 hu)
   let p29:=nn (fun hu=>k409 p20 p25 hu)
   let p30:=fun hu=>k352 p29 hu
   let p31:=fun hu=>k267 p11 hu
   let p32:=nn (fun hu=>k95 p31 hu a2)
   let p33:=fun hu=>k180 hu p32
   let p34:=nn (fun hu=>k85 p30 p33 hu)
   k161 p28 p34
  have k637:c 8 = 1 → c 47 ≠ 1 → c 13 ≠ 0 → c 17 ≠ 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=nn (fun hu=>k77 hu p0 a4)
   let p2:=fun hu=>k327 hu p1
   let p3:=fun hu=>k258 a0 hu
   let p4:=nn (fun hu=>k20 a2 p3 hu)
   let p5:=fun hu=>k283 p4 hu
   let p6:=nn (fun hu=>k45 p2 hu p5)
   let p7:=fun hu=>k154 hu p6
   let p8:=nn (fun hu=>k27 a3 p7 hu)
   let p9:=nn (fun hu=>k409 p1 p5 hu)
   let p10:=fun hu=>k352 p9 hu
   let p11:=nn (fun hu=>k85 p10 a1 hu)
   k161 p8 p11
  have k638:c 38 = 1 → c 0 = 0 → c 1 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k138 a0 hu
   let p2:=nn (fun hu=>k68 p0 p1 hu)
   let p3:=fun hu=>k316 hu p2
   let p4:=nn (fun hu=>k441 a2 hu p3)
   let p5:=fun hu=>k103 hu p4
   let p6:=fun hu=>k51 hu p4
   let p7:=nn (fun hu=>k402 a1 p5 p6 hu)
   let p8:=fun hu=>k377 hu
   let p9:=fun hu=>k337 a2 hu
   let p10:=nn (fun hu=>k57 p8 hu p9)
   let p11:=fun hu=>k338 hu p10
   let p12:=nn (fun hu=>k18 hu p11 p3)
   let p13:=fun hu=>k346 p12 hu
   let p14:=fun hu=>k225 a0 hu
   let p15:=nn (fun hu=>k96 p13 p14 hu)
   k217 p7 p15
  have k639:c 51 = 2 → c 11 ≠ 0 → c 1 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k17 a1 hu p0)
   let p2:=fun hu=>k348 hu a0
   let p3:=nn (fun hu=>k441 a2 hu p2)
   k350 p1 p3
  have k640:c 52 = 1 → c 8 ≠ 1 → c 5 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 hu a0
   let p1:=nn (fun hu=>k36 hu p0 a3)
   let p2:=fun hu=>k372 hu p1
   let p3:=fun hu=>k186 hu a0
   let p4:=nn (fun hu=>k9 a2 p3 hu)
   let p5:=fun hu=>k280 p4 hu
   k12 p2 a1 p5
  have k641:c 0 = 0 → c 27 ≠ 2 → c 52 ≠ 2 → c 50 ≠ 2 → c 23 ≠ 2 → c 44 ≠ 2 → c 1 = 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=nn (fun hu=>k95 p0 hu a3)
   let p2:=fun hu=>k180 hu p1
   let p3:=fun hu=>k343 a0 hu
   let p4:=fun hu=>k123 a0 hu
   let p5:=fun hu=>k637 hu p2 p3 p4 a5
   let p6:=fun hu=>k164 a0 hu
   let p7:=fun hu=>k640 hu p5 p6 a4
   let p8:=nn (fun hu=>k97 hu p7 a2)
   let p9:=fun hu=>k147 hu p8
   let p10:=nn (fun hu=>k47 p9 hu a1)
   let p11:=fun hu=>k171 hu p10
   let p12:=fun hu=>k364 a0 hu
   let p13:=fun hu=>k303 a0 hu
   let p14:=fun hu=>k639 hu p13 a6
   let p15:=fun hu=>k493 hu p11 p12 p14
   let p16:=fun hu=>k638 hu a0 a6
   let p17:=fun hu=>k492 hu a7 p11 a1
   k66 p15 p16 p17
  have k642:c 52 ≠ 2 → c 50 ≠ 2 → c 19 ≠ 0 → c 35 ≠ 1 → c 31 ≠ 0 → c 37 ≠ 1 → c 1 = 2 → c 40 = 0 → c 21 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k99 a7 hu
   let p1:=fun hu=>k260 hu a7
   let p2:=fun hu=>k421 hu p1 a6
   let p3:=nn (fun hu=>k87 p0 p2 hu)
   let p4:=fun hu=>k286 hu p3
   let p5:=fun hu=>k274 hu p3
   let p6:=fun hu=>k248 a6 hu
   let p7:=fun hu=>k636 hu a0 a1 a2 p4 p5 a5 p6 a7 a9
   let p8:=fun hu=>k641 hu p7 a0 a1 p4 p5 a6 a8
   let p9:=fun hu=>k581 a0 hu
   let p10:=nn (fun hu=>k2 p8 p9 hu)
   let p11:=fun hu=>k342 p10 hu
   let p12:=nn (fun hu=>k29 a2 hu p11)
   let p13:=fun hu=>k103 p12 hu
   let p14:=nn (fun hu=>k50 hu p13 p6)
   let p15:=fun hu=>k349 hu p14
   let p16:=fun hu=>k305 p10 hu
   let p17:=nn (fun hu=>k17 p15 hu p16)
   let p18:=fun hu=>k216 p17 hu
   let p19:=fun hu=>k457 p10 a9 a5 a7 p1 hu
   let p20:=nn (fun hu=>k96 hu p18 p19)
   let p21:=fun hu=>k224 hu p20
   let p22:=fun hu=>k375 hu
   let p23:=fun hu=>k5 hu a6
   let p24:=fun hu=>k158 a6 hu
   let p25:=nn (fun hu=>k444 p10 p23 a3 a4 p24 hu)
   let p26:=fun hu=>k316 p25 hu
   let p27:=nn (fun hu=>k68 p22 hu p26)
   let p28:=fun hu=>k138 hu p27
   let p29:=nn (fun hu=>k66 p21 p28 hu)
   let p30:=fun hu=>k200 hu p20
   let p31:=fun hu=>k366 p10 hu
   let p32:=nn (fun hu=>k25 p30 hu p31)
   let p33:=fun hu=>k234 hu p32
   k492 p29 a8 p33 p7
  have k643:c 0 ≠ 0 → c 52 = 2 → c 19 ≠ 0 → c 35 ≠ 1 → c 31 = 1 → c 31 ≠ 0 → c 28 ≠ 2 → c 15 ≠ 2 → c 1 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k604 hu
   let p1:=nn (fun hu=>k2 a0 p0 hu)
   let p2:=fun hu=>k342 p1 hu
   let p3:=nn (fun hu=>k29 a2 hu p2)
   let p4:=fun hu=>k103 p3 hu
   let p5:=nn (fun hu=>k50 hu p4 a6)
   let p6:=fun hu=>k349 hu p5
   let p7:=fun hu=>k305 p1 hu
   let p8:=nn (fun hu=>k17 p6 hu p7)
   let p9:=fun hu=>k216 p8 hu
   let p10:=fun hu=>k466 hu a1
   let p11:=nn (fun hu=>k96 hu p9 p10)
   let p12:=fun hu=>k224 hu p11
   let p13:=fun hu=>k375 hu
   let p14:=nn (fun hu=>k444 p1 a8 a3 a5 a7 hu)
   let p15:=fun hu=>k316 p14 hu
   let p16:=nn (fun hu=>k68 p13 hu p15)
   let p17:=fun hu=>k138 hu p16
   let p18:=nn (fun hu=>k66 p12 p17 hu)
   let p19:=nn (fun hu=>k485 hu a0 p5 p11 a4 a1)
   let p20:=fun hu=>k234 hu p19
   let p21:=fun hu=>k149 hu a1
   k492 p18 a9 p20 p21
  have k644:c 1 = 2 → c 21 ≠ 0 → c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k337 a0 hu
   let p2:=nn (fun hu=>k57 p0 hu p1)
   let p3:=fun hu=>k250 p2 hu
   let p4:=nn (fun hu=>k634 hu a1 a2 a3 a4)
   let p5:=fun hu=>k260 hu p4
   let p6:=nn (fun hu=>k460 a4 a2 hu a3 p3 p4 p5 a1)
   let p7:=fun hu=>k115 hu p6
   let p8:=nn (fun hu=>k60 a2 p7 hu)
   let p9:=fun hu=>k212 p8 hu
   let p10:=fun hu=>k222 hu p6
   let p11:=fun hu=>k302 a0 hu
   let p12:=nn (fun hu=>k41 hu p10 p11)
   let p13:=fun hu=>k323 hu p12
   let p14:=fun hu=>k459 hu a3 p3 p4 a1
   let p15:=nn (fun hu=>k642 hu p9 p13 p7 p14 p3 a0 p4 a1 a3)
   let p16:=fun hu=>k245 hu p8
   let p17:=nn (fun hu=>k54 p14 hu p16)
   let p18:=fun hu=>k248 a0 hu
   let p19:=fun hu=>k158 a0 hu
   let p20:=fun hu=>k5 hu a0
   let p21:=nn (fun hu=>k643 hu p15 p13 p7 p17 p14 p18 p19 p20 a1)
   let p22:=fun hu=>k135 p21 hu
   let p23:=fun hu=>k289 hu p15
   let p24:=nn (fun hu=>k31 p22 hu p23)
   let p25:=fun hu=>k151 hu p24
   let p26:=fun hu=>k364 p21 hu
   let p27:=fun hu=>k466 hu p15
   let p28:=fun hu=>k493 hu p25 p26 p27
   let p29:=fun hu=>k638 hu p21 a0
   let p30:=fun hu=>k149 hu p15
   let p31:=fun hu=>k492 hu a1 p25 p30
   k66 p28 p29 p31
  have k645:c 37 ≠ 1 → c 1 ≠ 2 → c 40 = 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k70 a2 hu
   let p1:=fun hu=>k260 hu a2
   let p2:=fun hu=>k442 hu a0 p0 p1
   let p3:=nn (fun hu=>k4 hu p2 a1)
   let p4:=nn (fun hu=>k381 a2 hu a0 a3)
   k156 p3 p4
  have k646:c 52 ≠ 2 → c 25 ≠ 1 → c 23 ≠ 1 → c 48 ≠ 2 → c 1 ≠ 2 → c 46 ≠ 2 → c 21 ≠ 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k629 a4 hu a0 a3 a1 a5 a7)
   let p1:=fun hu=>k386 hu a5 a6
   let p2:=nn (fun hu=>k631 p0 hu p1 a6)
   let p3:=fun hu=>k119 hu p2
   let p4:=nn (fun hu=>k36 hu a2 p3)
   let p5:=fun hu=>k148 p0 hu
   let p6:=nn (fun hu=>k97 hu p5 a0)
   k358 p4 p6
  have k647:c 52 = 2 → c 37 = 1 → c 31 ≠ 2 → c 40 ≠ 2 → c 46 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k477 hu a5 a1 a0
   let p1:=fun hu=>k484 a1 hu a4 a3 a5 a0
   k54 p0 p1 a2
  have k648:c 21 ≠ 0 → c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k644 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k634 hu a0 a1 a2 a3)
   let p2:=fun hu=>k455 hu a3 a2 a0
   let p3:=nn (fun hu=>k645 hu p0 p1 p2)
   let p4:=fun hu=>k260 hu p1
   let p5:=nn (fun hu=>k7 p4 hu p2)
   let p6:=fun hu=>k321 p5 hu
   let p7:=nn (fun hu=>k91 a3 p6 hu)
   let p8:=fun hu=>k254 hu p7
   let p9:=fun hu=>k70 p1 hu
   let p10:=fun hu=>k618 hu a0 a2 a3
   let p11:=fun hu=>k647 hu p3 p8 p9 p10 a3
   let p12:=fun hu=>k99 p1 hu
   let p13:=fun hu=>k379 hu
   let p14:=fun hu=>k140 hu p3
   let p15:=nn (fun hu=>k6 p13 p14 hu)
   let p16:=fun hu=>k264 p15 hu
   let p17:=nn (fun hu=>k87 p12 hu p16)
   let p18:=fun hu=>k285 hu p17
   let p19:=nn (fun hu=>k646 p11 hu p18 p16 p0 p10 a0 a3)
   let p20:=fun hu=>k222 p19 hu
   let p21:=fun hu=>k615 hu p16 a1 a2
   let p22:=nn (fun hu=>k80 hu p20 p21)
   let p23:=fun hu=>k191 hu p22
   let p24:=nn (fun hu=>k610 p11 hu p23 p16 p10 a3)
   let p25:=fun hu=>k358 hu p24
   let p26:=nn (fun hu=>k614 p22 p11 p16 hu p10 a3)
   let p27:=fun hu=>k386 hu p10 a0
   let p28:=nn (fun hu=>k631 p26 hu p27 a0)
   let p29:=fun hu=>k119 hu p28
   k36 p25 p18 p29
  have k649:c 45 = 0 → c 52 ≠ 2 → c 48 ≠ 2 → c 21 = 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k191 hu a0
   let p1:=fun hu=>k33 a3 hu
   let p2:=fun hu=>k194 a3 hu
   let p3:=fun hu=>k515 hu p1 p2
   let p4:=nn (fun hu=>k610 a1 hu p0 a2 p3 a4)
   let p5:=fun hu=>k287 hu p4
   let p6:=nn (fun hu=>k382 a3 hu)
   let p7:=fun hu=>k369 hu p6
   let p8:=fun hu=>k572 hu p1
   k605 a0 p5 p7 p8
  have k650:c 52 ≠ 2 → c 16 ≠ 1 → c 45 ≠ 2 → c 48 ≠ 2 → c 1 ≠ 2 → c 21 = 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k649 hu a0 a3 a5 a6
   let p1:=nn (fun hu=>k80 p0 hu a2)
   let p2:=fun hu=>k222 hu p1
   let p3:=fun hu=>k33 a5 hu
   let p4:=fun hu=>k194 a5 hu
   let p5:=fun hu=>k515 hu p3 p4
   let p6:=nn (fun hu=>k629 a4 hu a0 a3 p2 p5 a6)
   let p7:=fun hu=>k171 hu p6
   let p8:=nn (fun hu=>k382 a5 hu)
   let p9:=fun hu=>k369 hu p8
   let p10:=nn (fun hu=>k16 hu p7 p9)
   let p11:=fun hu=>k375 hu
   let p12:=fun hu=>k139 p8 hu
   let p13:=nn (fun hu=>k68 p11 hu p12)
   let p14:=fun hu=>k315 hu p13
   let p15:=fun hu=>k226 p8 hu
   let p16:=fun hu=>k627 p14 p15 hu a4 p2
   let p17:=fun hu=>k581 a0 hu
   let p18:=nn (fun hu=>k2 p16 p17 hu)
   let p19:=fun hu=>k137 p18 hu
   k474 p10 p16 a1 p19
  have k651:c 40 ≠ 2 → c 27 = 1 → c 52 = 2 → c 37 = 1 → c 46 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k379 hu
   let p1:=fun hu=>k140 hu a3
   let p2:=nn (fun hu=>k6 p0 p1 hu)
   let p3:=fun hu=>k219 a3 hu
   let p4:=nn (fun hu=>k69 hu p3 a0)
   let p5:=fun hu=>k99 p4 hu
   let p6:=nn (fun hu=>k398 p2 hu p5)
   let p7:=fun hu=>k360 hu a2
   let p8:=nn (fun hu=>k401 a3 hu a0 p7)
   let p9:=fun hu=>k258 p8 hu
   let p10:=fun hu=>k65 a3 hu
   let p11:=nn (fun hu=>k647 a2 a3 hu a0 a4 a5)
   let p12:=fun hu=>k111 hu p11
   let p13:=fun hu=>k245 p11 hu
   let p14:=fun hu=>k484 a3 hu a4 a0 a5 a2
   let p15:=fun hu=>k254 p11 hu
   let p16:=nn (fun hu=>k490 p10 p12 p4 p13 hu p14 p15 a0 a1)
   let p17:=nn (fun hu=>k500 p6 p9 p16 hu)
   let p18:=fun hu=>k279 hu p8
   let p19:=fun hu=>k187 hu a2
   let p20:=nn (fun hu=>k9 hu p18 p19)
   k164 p17 p20
  have k652:c 37 = 1 → c 1 ≠ 2 → c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k648 hu a2 a3 a4)
   let p1:=fun hu=>k497 hu p0
   let p2:=fun hu=>k496 hu p0
   let p3:=nn (fun hu=>k59 hu p1 p2)
   let p4:=fun hu=>k132 hu p3
   let p5:=nn (fun hu=>k382 p0 hu)
   let p6:=fun hu=>k369 hu p5
   let p7:=fun hu=>k375 hu
   let p8:=fun hu=>k139 p5 hu
   let p9:=nn (fun hu=>k68 p7 hu p8)
   let p10:=fun hu=>k315 hu p9
   let p11:=fun hu=>k377 hu
   let p12:=fun hu=>k250 hu a0
   let p13:=nn (fun hu=>k57 p11 p12 hu)
   let p14:=fun hu=>k339 hu p13
   let p15:=nn (fun hu=>k18 hu p10 p14)
   let p16:=fun hu=>k346 p15 hu
   let p17:=fun hu=>k226 p5 hu
   let p18:=nn (fun hu=>k96 p16 hu p17)
   let p19:=fun hu=>k201 hu p18
   let p20:=fun hu=>k379 hu
   let p21:=fun hu=>k140 hu a0
   let p22:=nn (fun hu=>k6 p20 p21 hu)
   let p23:=fun hu=>k264 p22 hu
   let p24:=fun hu=>k615 hu p23 a2 a3
   let p25:=nn (fun hu=>k650 hu p19 p24 p23 a1 p0 a4)
   let p26:=fun hu=>k483 hu p6 p18 a4 a0 p25
   let p27:=fun hu=>k33 p0 hu
   let p28:=fun hu=>k194 p0 hu
   let p29:=fun hu=>k515 hu p27 p28
   let p30:=fun hu=>k651 p26 hu p25 a0 p29 a4
   let p31:=fun hu=>k149 hu p25
   k47 p4 p30 p31
  have k653:c 0 ≠ 0 → c 9 = 0 → c 20 ≠ 2 → c 28 ≠ 0 → c 38 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k474 a1 a0 hu a2)
   let p1:=fun hu=>k201 p0 hu
   let p2:=fun hu=>k226 a4 hu
   let p3:=nn (fun hu=>k96 hu p1 p2)
   let p4:=fun hu=>k215 hu p3
   let p5:=fun hu=>k604 hu
   let p6:=nn (fun hu=>k2 a0 p5 hu)
   let p7:=fun hu=>k305 p6 hu
   let p8:=nn (fun hu=>k17 p4 hu p7)
   let p9:=fun hu=>k350 p8 hu
   let p10:=fun hu=>k346 hu p3
   let p11:=fun hu=>k375 hu
   let p12:=fun hu=>k139 a4 hu
   let p13:=nn (fun hu=>k68 p11 hu p12)
   let p14:=fun hu=>k315 hu p13
   let p15:=nn (fun hu=>k18 p10 p14 hu)
   let p16:=fun hu=>k169 p15 hu
   k50 a3 p9 p16
  have k654:c 52 = 2 → c 1 ≠ 2 → c 27 ≠ 0 → c 38 ≠ 1 → c 38 = 2 → c 35 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k149 hu a0
   let p1:=nn (fun hu=>k47 a2 hu p0)
   let p2:=fun hu=>k171 hu p1
   let p3:=fun hu=>k369 hu a4
   let p4:=nn (fun hu=>k16 hu p2 p3)
   let p5:=fun hu=>k289 hu a0
   let p6:=fun hu=>k375 hu
   let p7:=fun hu=>k139 a4 hu
   let p8:=nn (fun hu=>k68 p6 hu p7)
   let p9:=fun hu=>k315 hu p8
   let p10:=fun hu=>k621 hu p9 a1
   let p11:=nn (fun hu=>k653 hu p4 p5 p10 a4)
   let p12:=fun hu=>k231 p1 hu
   let p13:=fun hu=>k226 a4 hu
   let p14:=nn (fun hu=>k622 p9 hu p13 p11 a1)
   let p15:=nn (fun hu=>k625 p14 p9 a1 hu)
   let p16:=fun hu=>k301 hu p15
   let p17:=fun hu=>k177 p15 hu
   let p18:=fun hu=>k499 p11 a2 p9 p12 p13 hu p16 p17
   let p19:=nn (fun hu=>k34 p18 hu a6)
   let p20:=fun hu=>k334 p19 hu
   let p21:=fun hu=>k150 p4 hu
   let p22:=fun hu=>k605 hu p21 p3 a3
   let p23:=fun hu=>k222 p15 hu
   let p24:=nn (fun hu=>k80 p22 p23 hu)
   let p25:=fun hu=>k116 hu p24
   k60 a5 p20 p25
  have k655:c 0 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k2 a1 hu a0)
   k604 p0
  have k656:c 2 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k6 hu a0 a1)
   k379 p0
  have k657:c 6 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k10 a0 hu a1)
   k376 p0
  have k658:c 14 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k21 a0 hu a1)
   k380 p0
  have k659:c 32 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k57 hu a0 a1)
   k377 p0
  have k660:c 39 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k68 hu a0 a1)
   k375 p0
  have k661:c 0 = 0 → c 37 ≠ 1 → c 1 ≠ 2 → c 12 ≠ 1 → c 27 ≠ 0 → c 51 ≠ 2 → c 43 ≠ 0 → c 35 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=fun hu=>k191 a0 hu
   let p2:=nn (fun hu=>k622 a3 hu a5 a0 a2)
   let p3:=nn (fun hu=>k625 p2 a3 a2 hu)
   let p4:=fun hu=>k222 p3 hu
   let p5:=nn (fun hu=>k80 p1 p4 hu)
   let p6:=fun hu=>k116 hu p5
   let p7:=nn (fun hu=>k60 a7 hu p6)
   let p8:=fun hu=>k211 p7 hu
   let p9:=nn (fun hu=>k95 p0 p8 hu)
   let p10:=fun hu=>k181 hu p9
   let p11:=fun hu=>k334 hu p7
   let p12:=nn (fun hu=>k34 hu p11 a8)
   let p13:=nn (fun hu=>k498 p10 a0 a4 hu p12)
   let p14:=nn (fun hu=>k615 p5 hu a7 a8)
   let p15:=fun hu=>k90 hu p14
   let p16:=fun hu=>k286 hu p14
   let p17:=nn (fun hu=>k438 p13 hu p15 p16)
   let p18:=nn (fun hu=>k645 a1 a2 p17 hu)
   let p19:=fun hu=>k107 p13 hu
   let p20:=nn (fun hu=>k75 a6 p19 hu)
   k295 p18 p20
  have k662:c 1 ≠ 2 → c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k652 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k648 hu a1 a2 a3)
   let p2:=nn (fun hu=>k382 p1 hu)
   let p3:=fun hu=>k139 p2 hu
   let p4:=nn (fun hu=>k660 hu p3)
   let p5:=fun hu=>k315 hu p4
   let p6:=fun hu=>k497 hu p1
   let p7:=fun hu=>k496 hu p1
   let p8:=nn (fun hu=>k59 hu p6 p7)
   let p9:=fun hu=>k132 hu p8
   let p10:=fun hu=>k226 p2 hu
   let p11:=fun hu=>k194 p1 hu
   let p12:=fun hu=>k661 hu p0 a0 p5 p9 p10 p11 a1 a2
   let p13:=nn (fun hu=>k655 hu p12)
   let p14:=fun hu=>k137 p13 hu
   let p15:=fun hu=>k621 hu p5 a0
   let p16:=fun hu=>k653 p12 hu p14 p15 p2
   let p17:=fun hu=>k369 hu p2
   let p18:=nn (fun hu=>k16 p16 hu p17)
   let p19:=fun hu=>k151 p18 hu
   let p20:=nn (fun hu=>k31 hu p19 p14)
   let p21:=fun hu=>k287 p20 hu
   let p22:=fun hu=>k33 p1 hu
   let p23:=fun hu=>k572 hu p22
   let p24:=fun hu=>k654 hu a0 p9 p23 p2 a1 a2
   let p25:=nn (fun hu=>k97 p21 hu p24)
   let p26:=fun hu=>k359 hu p25
   let p27:=fun hu=>k234 p18 hu
   let p28:=fun hu=>k193 p13 hu
   let p29:=nn (fun hu=>k650 p24 p27 p28 hu a0 p1 a3)
   let p30:=fun hu=>k286 hu p29
   let p31:=nn (fun hu=>k36 hu p26 p30)
   let p32:=fun hu=>k117 p31 hu
   let p33:=fun hu=>k171 p18 hu
   let p34:=nn (fun hu=>k47 p9 p33 hu)
   let p35:=fun hu=>k232 p34 hu
   let p36:=nn (fun hu=>k72 p32 hu p35)
   let p37:=fun hu=>k90 hu p29
   let p38:=nn (fun hu=>k438 p36 hu p37 p30)
   let p39:=nn (fun hu=>k645 p0 a0 p38 hu)
   let p40:=fun hu=>k107 p36 hu
   let p41:=nn (fun hu=>k75 p11 p40 hu)
   k295 p39 p41
  have k663:c 48 = 2 → c 3 ≠ 2 → c 27 = 2 → c 40 ≠ 1 → c 50 ≠ 2 → c 1 = 2 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k101 hu a0
   let p1:=nn (fun hu=>k69 hu a3 p0)
   let p2:=fun hu=>k264 hu a0
   let p3:=nn (fun hu=>k656 hu p2)
   let p4:=fun hu=>k140 p3 hu
   let p5:=nn (fun hu=>k381 p1 hu p4 a1)
   let p6:=fun hu=>k109 p5 hu
   let p7:=fun hu=>k149 a2 hu
   let p8:=fun hu=>k286 hu a0
   let p9:=fun hu=>k274 hu a0
   let p10:=fun hu=>k248 a5 hu
   let p11:=nn (fun hu=>k636 a2 p7 a4 hu p8 p9 p4 p10 p1 a6)
   let p12:=fun hu=>k323 p11 hu
   let p13:=fun hu=>k302 a5 hu
   let p14:=nn (fun hu=>k41 p12 hu p13)
   let p15:=fun hu=>k177 p14 hu
   let p16:=fun hu=>k260 hu p1
   let p17:=nn (fun hu=>k7 p16 hu a1)
   let p18:=fun hu=>k321 p17 hu
   let p19:=nn (fun hu=>k91 a7 p18 hu)
   let p20:=fun hu=>k254 hu p19
   k54 p6 p15 p20
  have k664:c 41 = 1 → c 0 = 2 → c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k662 hu a2 a3 a4)
   let p1:=nn (fun hu=>k648 hu a2 a3 a4)
   let p2:=fun hu=>k194 p1 hu
   let p3:=fun hu=>k107 a0 hu
   let p4:=nn (fun hu=>k75 p2 p3 hu)
   let p5:=fun hu=>k295 hu p4
   let p6:=fun hu=>k497 hu p1
   let p7:=fun hu=>k496 hu p1
   let p8:=nn (fun hu=>k59 hu p6 p7)
   let p9:=fun hu=>k132 hu p8
   let p10:=fun hu=>k231 hu a0
   let p11:=nn (fun hu=>k47 p9 p10 hu)
   let p12:=fun hu=>k310 hu a0
   let p13:=fun hu=>k269 a1 hu
   let p14:=fun hu=>k663 hu p5 p11 p12 p13 p0 a3 a4
   let p15:=fun hu=>k33 p1 hu
   let p16:=fun hu=>k572 hu p15
   let p17:=fun hu=>k515 hu p15 p2
   let p18:=fun hu=>k609 p11 hu p14 p16 p17 a4
   let p19:=fun hu=>k193 a1 hu
   let p20:=nn (fun hu=>k80 p18 hu p19)
   let p21:=fun hu=>k222 hu p20
   let p22:=nn (fun hu=>k630 p0 p14 hu p21 p5)
   let p23:=fun hu=>k115 hu p20
   let p24:=nn (fun hu=>k60 a2 p23 hu)
   k245 p22 p24
  have k665:c 45 = 1 → c 3 ≠ 2 → c 48 ≠ 2 → c 1 = 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k630 a3 a2 hu p0 a1)
   let p2:=fun hu=>k115 hu a0
   let p3:=nn (fun hu=>k60 a4 p2 hu)
   k245 p1 p3
  have k666:c 45 = 0 → c 48 ≠ 2 → c 21 = 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k382 a2 hu)
   let p1:=fun hu=>k369 hu p0
   let p2:=fun hu=>k33 a2 hu
   let p3:=fun hu=>k572 hu p2
   let p4:=nn (fun hu=>k605 a0 hu p1 p3)
   let p5:=fun hu=>k150 hu p4
   let p6:=fun hu=>k497 hu a2
   let p7:=fun hu=>k496 hu a2
   let p8:=nn (fun hu=>k59 hu p6 p7)
   let p9:=fun hu=>k132 hu p8
   let p10:=fun hu=>k194 a2 hu
   let p11:=fun hu=>k515 hu p2 p10
   let p12:=fun hu=>k609 hu a0 a1 p3 p11 a3
   let p13:=nn (fun hu=>k47 p9 hu p12)
   let p14:=fun hu=>k171 hu p13
   k16 p5 p14 p1
  have k667:c 48 ≠ 2 → c 45 ≠ 2 → c 1 = 2 → c 21 = 0 → c 35 ≠ 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k666 hu a0 a3 a5
   let p1:=nn (fun hu=>k80 p0 hu a1)
   let p2:=fun hu=>k222 hu p1
   let p3:=fun hu=>k302 a2 hu
   let p4:=nn (fun hu=>k41 hu p2 p3)
   let p5:=fun hu=>k176 p4 hu
   let p6:=fun hu=>k115 hu p1
   let p7:=nn (fun hu=>k60 a4 p6 hu)
   let p8:=fun hu=>k245 hu p7
   let p9:=nn (fun hu=>k54 p5 hu p8)
   let p10:=nn (fun hu=>k665 p1 hu a0 a2 a4)
   let p11:=fun hu=>k322 p10 hu
   let p12:=nn (fun hu=>k91 a5 hu p11)
   k253 p9 p12
  have k668:c 3 = 1 → c 40 ≠ 2 → c 41 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k261 a0 hu
   let p1:=nn (fun hu=>k69 hu p0 a1)
   let p2:=fun hu=>k309 p1 hu
   let p3:=fun hu=>k294 a0 hu
   let p4:=nn (fun hu=>k75 a3 p3 hu)
   let p5:=fun hu=>k108 hu p4
   k72 p2 a2 p5
  have k669:c 45 = 1 → c 31 ≠ 1 → c 25 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k41 hu p0 a2)
   let p2:=fun hu=>k176 p1 hu
   let p3:=fun hu=>k115 hu a0
   let p4:=nn (fun hu=>k60 a3 p3 hu)
   let p5:=fun hu=>k245 hu p4
   k54 p2 a1 p5
  have k670:c 20 = 0 → c 23 ≠ 2 → c 41 ≠ 1 → c 21 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k497 hu a3
   let p1:=fun hu=>k496 hu a3
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k132 hu p2
   let p4:=fun hu=>k150 hu a0
   let p5:=nn (fun hu=>k382 a3 hu)
   let p6:=fun hu=>k369 hu p5
   let p7:=nn (fun hu=>k16 p4 hu p6)
   let p8:=fun hu=>k171 p7 hu
   let p9:=nn (fun hu=>k47 p3 p8 hu)
   let p10:=fun hu=>k232 p9 hu
   let p11:=nn (fun hu=>k72 hu a2 p10)
   let p12:=fun hu=>k117 hu p11
   let p13:=fun hu=>k287 a0 hu
   let p14:=fun hu=>k149 p9 hu
   let p15:=nn (fun hu=>k97 p13 hu p14)
   let p16:=fun hu=>k359 hu p15
   k36 p12 p16 a1
  have k671:c 0 = 2 → c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=nn (fun hu=>k662 hu a1 a2 a3)
   let p2:=nn (fun hu=>k648 hu a1 a2 a3)
   let p3:=nn (fun hu=>k667 hu p0 p1 p2 a1 a3)
   let p4:=fun hu=>k286 hu p3
   let p5:=fun hu=>k664 hu a0 a1 a2 a3
   let p6:=fun hu=>k670 hu p4 p5 p2
   let p7:=nn (fun hu=>k382 p2 hu)
   let p8:=fun hu=>k369 hu p7
   let p9:=fun hu=>k33 p2 hu
   let p10:=fun hu=>k572 hu p9
   let p11:=fun hu=>k605 hu p6 p8 p10
   let p12:=nn (fun hu=>k80 p11 hu p0)
   let p13:=fun hu=>k302 p1 hu
   let p14:=nn (fun hu=>k669 p12 hu p13 a1)
   let p15:=fun hu=>k110 hu p14
   let p16:=fun hu=>k158 p1 hu
   let p17:=nn (fun hu=>k22 hu p15 p16)
   let p18:=fun hu=>k126 hu p17
   let p19:=fun hu=>k101 hu p3
   let p20:=fun hu=>k194 p2 hu
   let p21:=fun hu=>k668 hu p19 p5 p20
   let p22:=fun hu=>k253 p14 hu
   let p23:=nn (fun hu=>k91 a3 p22 hu)
   let p24:=fun hu=>k322 hu p23
   k7 p18 p21 p24
  have k672:c 31 = 1 → c 3 ≠ 1 → c 15 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 hu a0
   let p1:=nn (fun hu=>k22 hu p0 a2)
   let p2:=fun hu=>k126 hu p1
   let p3:=fun hu=>k253 a0 hu
   let p4:=nn (fun hu=>k91 a3 p3 hu)
   let p5:=fun hu=>k322 hu p4
   k7 p2 a1 p5
  have k673:c 41 ≠ 1 → c 40 ≠ 2 → c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k671 hu a2 a3 a4
   let p1:=nn (fun hu=>k655 p0 hu)
   let p2:=nn (fun hu=>k648 hu a2 a3 a4)
   let p3:=fun hu=>k497 hu p2
   let p4:=fun hu=>k496 hu p2
   let p5:=nn (fun hu=>k59 hu p3 p4)
   let p6:=fun hu=>k132 hu p5
   let p7:=nn (fun hu=>k662 hu a2 a3 a4)
   let p8:=fun hu=>k337 p7 hu
   let p9:=nn (fun hu=>k659 hu p8)
   let p10:=fun hu=>k338 hu p9
   let p11:=nn (fun hu=>k382 p2 hu)
   let p12:=fun hu=>k226 p11 hu
   let p13:=fun hu=>k5 hu p7
   let p14:=fun hu=>k194 p2 hu
   let p15:=fun hu=>k668 hu a1 a0 p14
   let p16:=fun hu=>k158 p7 hu
   let p17:=fun hu=>k672 hu p15 p16 a4
   let p18:=fun hu=>k499 p1 p6 p10 a0 p12 hu p13 p17
   let p19:=nn (fun hu=>k34 p18 hu a3)
   let p20:=fun hu=>k334 p19 hu
   let p21:=fun hu=>k191 p1 hu
   let p22:=fun hu=>k302 p7 hu
   let p23:=fun hu=>k669 hu p17 p22 a2
   let p24:=nn (fun hu=>k80 p21 p23 hu)
   let p25:=fun hu=>k116 hu p24
   k60 a2 p20 p25
  have k674:c 48 = 2 → c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k101 hu a0
   let p1:=nn (fun hu=>k673 hu p0 a1 a2 a3)
   let p2:=fun hu=>k90 hu a0
   let p3:=fun hu=>k286 hu a0
   let p4:=nn (fun hu=>k438 p1 hu p2 p3)
   let p5:=fun hu=>k264 hu a0
   let p6:=nn (fun hu=>k656 hu p5)
   let p7:=fun hu=>k140 p6 hu
   let p8:=nn (fun hu=>k648 hu a1 a2 a3)
   let p9:=fun hu=>k194 p8 hu
   let p10:=fun hu=>k107 p1 hu
   let p11:=nn (fun hu=>k75 p9 p10 hu)
   let p12:=fun hu=>k295 hu p11
   let p13:=nn (fun hu=>k381 p4 hu p7 p12)
   let p14:=fun hu=>k109 p13 hu
   let p15:=fun hu=>k260 hu p4
   let p16:=nn (fun hu=>k7 p15 hu p12)
   let p17:=fun hu=>k321 p16 hu
   let p18:=nn (fun hu=>k91 a3 p17 hu)
   let p19:=fun hu=>k254 hu p18
   let p20:=nn (fun hu=>k54 p14 hu p19)
   let p21:=fun hu=>k497 hu p8
   let p22:=fun hu=>k496 hu p8
   let p23:=nn (fun hu=>k59 hu p21 p22)
   let p24:=fun hu=>k132 hu p23
   let p25:=fun hu=>k231 hu p1
   let p26:=nn (fun hu=>k47 p24 p25 hu)
   let p27:=fun hu=>k149 p26 hu
   let p28:=fun hu=>k671 hu a1 a2 a3
   let p29:=nn (fun hu=>k655 p28 hu)
   let p30:=fun hu=>k340 p29 hu
   let p31:=fun hu=>k274 hu a0
   let p32:=nn (fun hu=>k662 hu a1 a2 a3)
   let p33:=fun hu=>k248 p32 hu
   let p34:=nn (fun hu=>k636 p26 p27 hu p30 p3 p31 p7 p33 p4 a2)
   let p35:=fun hu=>k212 hu p34
   let p36:=nn (fun hu=>k60 a1 hu p35)
   k244 p20 p36
  have k675:c 35 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k674 hu a0 a1 a2
   let p1:=fun hu=>k615 hu p0 a0 a1
   let p2:=nn (fun hu=>k662 hu a0 a1 a2)
   let p3:=nn (fun hu=>k648 hu a0 a1 a2)
   k667 p0 p1 p2 p3 a0 a2
  have k676:c 21 = 0 → c 48 ≠ 2 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k497 hu a0
   let p1:=fun hu=>k496 hu a0
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k132 hu p2
   let p4:=nn (fun hu=>k382 a0 hu)
   let p5:=fun hu=>k139 p4 hu
   let p6:=nn (fun hu=>k660 hu p5)
   let p7:=fun hu=>k315 hu p6
   let p8:=fun hu=>k226 p4 hu
   let p9:=nn (fun hu=>k675 hu a2 a3)
   let p10:=fun hu=>k333 hu p9
   let p11:=fun hu=>k33 a0 hu
   let p12:=fun hu=>k194 a0 hu
   let p13:=fun hu=>k515 hu p11 p12
   let p14:=nn (fun hu=>k517 a3 hu p10 p13)
   let p15:=fun hu=>k254 hu p14
   let p16:=fun hu=>k243 hu p9
   let p17:=nn (fun hu=>k54 p16 hu p15)
   let p18:=fun hu=>k177 hu p17
   let p19:=fun hu=>k519 hu p10 p13 p12
   let p20:=fun hu=>k630 hu a1 p15 p18 p19
   let p21:=fun hu=>k627 p7 p8 hu p20 p18
   let p22:=nn (fun hu=>k655 hu p21)
   let p23:=fun hu=>k137 p22 hu
   let p24:=fun hu=>k621 hu p7 p20
   let p25:=fun hu=>k653 p21 hu p23 p24 p4
   let p26:=fun hu=>k369 hu p4
   let p27:=nn (fun hu=>k16 p25 hu p26)
   let p28:=fun hu=>k171 p27 hu
   let p29:=nn (fun hu=>k47 p3 p28 hu)
   let p30:=nn (fun hu=>k629 p20 p28 hu a1 p18 p13 a3)
   k149 p29 p30
  have k677:c 27 ≠ 1 → c 27 ≠ 0 → c 48 ≠ 2 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k47 a1 a0 hu)
   let p1:=fun hu=>k149 p0 hu
   let p2:=nn (fun hu=>k675 hu a3 a4)
   let p3:=fun hu=>k243 hu p2
   let p4:=fun hu=>k333 hu p2
   let p5:=fun hu=>k676 hu a2 a3 a4
   let p6:=fun hu=>k618 hu p5 a3 a4
   let p7:=nn (fun hu=>k517 a4 hu p4 p6)
   let p8:=fun hu=>k254 hu p7
   let p9:=nn (fun hu=>k54 p3 hu p8)
   let p10:=fun hu=>k177 hu p9
   let p11:=nn (fun hu=>k629 hu a0 p1 a2 p10 p6 a4)
   let p12:=fun hu=>k455 hu a4 a3 p5
   k630 p11 a2 p8 p10 p12
  have k678:c 27 = 1 → c 48 ≠ 2 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k675 hu a2 a3)
   let p1:=fun hu=>k243 hu p0
   let p2:=fun hu=>k676 hu a1 a2 a3
   let p3:=fun hu=>k133 a0 hu
   let p4:=fun hu=>k486 hu p3
   let p5:=nn (fun hu=>k32 p2 p4 hu)
   let p6:=fun hu=>k196 p5 hu
   let p7:=fun hu=>k440 hu a2 p6 p2
   let p8:=nn (fun hu=>k91 a3 p7 hu)
   let p9:=fun hu=>k254 hu p8
   let p10:=nn (fun hu=>k54 p1 hu p9)
   let p11:=fun hu=>k110 hu p10
   let p12:=fun hu=>k49 a0 hu
   let p13:=fun hu=>k389 hu p8 p2 p12
   let p14:=fun hu=>k565 hu p13 a1
   let p15:=fun hu=>k393 hu p11 p14
   let p16:=nn (fun hu=>k487 p8 hu a0 p2)
   let p17:=fun hu=>k455 hu a3 a2 p2
   let p18:=nn (fun hu=>k645 hu p15 p16 p17)
   let p19:=fun hu=>k70 p16 hu
   let p20:=fun hu=>k618 hu p2 a2 a3
   let p21:=fun hu=>k647 hu p18 p9 p19 p20 a3
   let p22:=fun hu=>k177 hu p10
   let p23:=fun hu=>k99 p16 hu
   let p24:=nn (fun hu=>k87 p23 hu a1)
   let p25:=fun hu=>k285 hu p24
   k646 p21 p22 p25 a1 p15 p20 p2 a3
  have k679:c 40 ≠ 2 → c 48 ≠ 2 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k678 hu a1 a2 a3
   let p1:=nn (fun hu=>k677 p0 hu a1 a2 a3)
   let p2:=nn (fun hu=>k675 hu a2 a3)
   let p3:=fun hu=>k243 hu p2
   let p4:=fun hu=>k333 hu p2
   let p5:=fun hu=>k676 hu a1 a2 a3
   let p6:=fun hu=>k618 hu p5 a2 a3
   let p7:=nn (fun hu=>k517 a3 hu p4 p6)
   let p8:=fun hu=>k254 hu p7
   let p9:=nn (fun hu=>k54 p3 hu p8)
   let p10:=fun hu=>k110 hu p9
   let p11:=fun hu=>k48 p1 hu
   let p12:=fun hu=>k389 hu p7 p5 p11
   let p13:=fun hu=>k565 hu p12 a1
   let p14:=fun hu=>k393 hu p10 p13
   let p15:=fun hu=>k177 hu p9
   let p16:=nn (fun hu=>k624 p1 p14 hu a1 p15 p6 a3)
   let p17:=nn (fun hu=>k69 hu p12 a0)
   let p18:=fun hu=>k455 hu a3 a2 p5
   let p19:=nn (fun hu=>k645 hu p14 p17 p18)
   k647 p16 p19 p8 a0 p6 a3
  have k680:c 48 ≠ 2 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k679 hu a0 a1 a2)
   let p1:=fun hu=>k311 p0 hu
   let p2:=fun hu=>k676 hu a0 a1 a2
   let p3:=fun hu=>k618 hu p2 a1 a2
   let p4:=fun hu=>k386 hu p3 p2
   let p5:=fun hu=>k678 hu a0 a1 a2
   let p6:=nn (fun hu=>k677 p5 hu a0 a1 a2)
   let p7:=fun hu=>k48 p6 hu
   let p8:=nn (fun hu=>k394 hu p1 p4 p2 p7)
   let p9:=fun hu=>k118 hu p8
   let p10:=nn (fun hu=>k675 hu a1 a2)
   let p11:=fun hu=>k243 hu p10
   let p12:=fun hu=>k333 hu p10
   let p13:=nn (fun hu=>k517 a2 hu p12 p3)
   let p14:=fun hu=>k254 hu p13
   let p15:=nn (fun hu=>k54 p11 hu p14)
   let p16:=fun hu=>k110 hu p15
   let p17:=fun hu=>k220 hu p0
   let p18:=fun hu=>k393 hu p16 p17
   let p19:=fun hu=>k177 hu p15
   let p20:=nn (fun hu=>k624 p6 p18 hu a0 p19 p3 a2)
   let p21:=fun hu=>k360 hu p20
   let p22:=nn (fun hu=>k36 hu p9 p21)
   let p23:=fun hu=>k372 hu p22
   let p24:=fun hu=>k70 hu p0
   let p25:=nn (fun hu=>k633 p18 hu p19 p24 p2 a1 a2)
   let p26:=fun hu=>k269 hu p25
   let p27:=nn (fun hu=>k655 p26 hu)
   let p28:=fun hu=>k164 p27 hu
   let p29:=fun hu=>k187 hu p20
   let p30:=nn (fun hu=>k9 p28 hu p29)
   let p31:=fun hu=>k279 p30 hu
   let p32:=nn (fun hu=>k438 p8 p24 hu p21)
   let p33:=fun hu=>k273 hu p32
   let p34:=nn (fun hu=>k502 hu a0 p33)
   let p35:=fun hu=>k190 hu p34
   k12 p23 p31 p35
  have k681:c 21 = 0 → c 41 ≠ 1 → c 1 ≠ 2 → c 23 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k382 a0 hu)
   let p1:=fun hu=>k139 p0 hu
   let p2:=nn (fun hu=>k660 hu p1)
   let p3:=fun hu=>k315 hu p2
   let p4:=fun hu=>k226 p0 hu
   let p5:=fun hu=>k627 p3 p4 hu a2 a4
   let p6:=nn (fun hu=>k655 hu p5)
   let p7:=fun hu=>k137 p6 hu
   let p8:=fun hu=>k621 hu p3 a2
   let p9:=fun hu=>k653 p5 hu p7 p8 p0
   let p10:=fun hu=>k369 hu p0
   let p11:=nn (fun hu=>k16 p9 hu p10)
   let p12:=fun hu=>k670 hu a3 a1 a0
   let p13:=nn (fun hu=>k31 p12 hu p7)
   k151 p11 p13
  have k682:c 1 ≠ 2 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k680 hu a1 a2)
   let p1:=fun hu=>k264 hu p0
   let p2:=nn (fun hu=>k656 hu p1)
   let p3:=fun hu=>k140 p2 hu
   let p4:=nn (fun hu=>k662 a0 hu a1 a2)
   let p5:=fun hu=>k333 hu p4
   let p6:=nn (fun hu=>k34 p5 hu a1)
   let p7:=fun hu=>k174 p6 hu
   let p8:=nn (fun hu=>k91 a2 p7 hu)
   let p9:=fun hu=>k322 hu p8
   let p10:=fun hu=>k645 p3 a0 hu p9
   let p11:=fun hu=>k101 hu p0
   let p12:=nn (fun hu=>k69 p10 hu p11)
   let p13:=fun hu=>k310 p12 hu
   let p14:=fun hu=>k286 hu p0
   let p15:=fun hu=>k243 hu p4
   let p16:=fun hu=>k254 hu p8
   let p17:=nn (fun hu=>k54 p15 hu p16)
   let p18:=fun hu=>k177 hu p17
   let p19:=fun hu=>k681 hu p13 a0 p14 p18
   let p20:=nn (fun hu=>k389 p12 p8 p19 hu)
   let p21:=fun hu=>k628 hu p20 a0 p18
   let p22:=nn (fun hu=>k655 hu p21)
   let p23:=nn (fun hu=>k633 a0 hu p18 p10 p19 a1 a2)
   k269 p22 p23
  have k683:c 0 ≠ 0 → c 21 ≠ 0 → c 40 = 0 → c 1 = 2 → c 37 ≠ 1 → c 31 = 1 → c 31 ≠ 0 → c 35 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k655 hu a0)
   let p1:=fun hu=>k269 p0 hu
   let p2:=fun hu=>k177 hu a5
   let p3:=fun hu=>k302 a3 hu
   let p4:=nn (fun hu=>k41 hu p2 p3)
   let p5:=fun hu=>k323 hu p4
   let p6:=nn (fun hu=>k642 hu p1 p5 a7 a6 a4 a3 a2 a1 a8)
   let p7:=fun hu=>k248 a3 hu
   let p8:=fun hu=>k158 a3 hu
   let p9:=fun hu=>k5 hu a3
   k643 a0 p6 p5 a7 a5 a6 p7 p8 p9 a1
  have k684:c 50 ≠ 2 → c 21 ≠ 0 → c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k675 hu a2 a3)
   let p1:=fun hu=>k243 hu p0
   let p2:=fun hu=>k333 hu p0
   let p3:=fun hu=>k618 hu a1 a2 a3
   let p4:=nn (fun hu=>k517 a3 hu p2 p3)
   let p5:=fun hu=>k254 hu p4
   let p6:=nn (fun hu=>k54 p1 hu p5)
   let p7:=fun hu=>k177 hu p6
   let p8:=nn (fun hu=>k682 hu a2 a3)
   let p9:=fun hu=>k302 p8 hu
   let p10:=nn (fun hu=>k41 hu p7 p9)
   let p11:=fun hu=>k323 hu p10
   let p12:=fun hu=>k61 p0 hu
   let p13:=nn (fun hu=>k680 hu a2 a3)
   let p14:=fun hu=>k264 hu p13
   let p15:=nn (fun hu=>k656 hu p14)
   let p16:=fun hu=>k140 p15 hu
   let p17:=fun hu=>k158 p8 hu
   let p18:=nn (fun hu=>k672 p6 hu p17 a3)
   let p19:=fun hu=>k261 p18 hu
   let p20:=fun hu=>k101 hu p13
   let p21:=nn (fun hu=>k69 hu p19 p20)
   let p22:=nn (fun hu=>k642 hu a0 p11 p12 p1 p16 p8 p21 a1 a2)
   let p23:=fun hu=>k248 p8 hu
   let p24:=fun hu=>k5 hu p8
   let p25:=nn (fun hu=>k643 hu p22 p11 p12 p6 p1 p23 p17 p24 a1)
   let p26:=fun hu=>k135 p25 hu
   let p27:=fun hu=>k289 hu p22
   let p28:=nn (fun hu=>k31 p26 hu p27)
   let p29:=fun hu=>k151 hu p28
   let p30:=fun hu=>k364 p25 hu
   let p31:=fun hu=>k466 hu p22
   let p32:=fun hu=>k493 hu p29 p30 p31
   let p33:=fun hu=>k638 hu p25 p8
   let p34:=fun hu=>k455 hu a3 a2 a1
   let p35:=fun hu=>k663 p13 p34 hu p19 a0 p8 a2 a3
   let p36:=fun hu=>k492 hu a1 p29 p35
   k66 p32 p33 p36
  have k685:c 52 = 2 → c 51 ≠ 2 → c 38 ≠ 1 → c 16 ≠ 0 → c 20 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k289 hu a0
   let p1:=nn (fun hu=>k31 a4 hu p0)
   let p2:=fun hu=>k151 hu p1
   let p3:=fun hu=>k493 hu p2 a3 a1
   let p4:=fun hu=>k149 hu a0
   let p5:=fun hu=>k492 hu a5 p2 p4
   k66 p3 a2 p5
  have k686:c 21 ≠ 0 → c 3 = 1 → c 1 = 2 → c 37 ≠ 1 → c 23 ≠ 2 → c 44 ≠ 2 → c 40 ≠ 2 → c 31 = 1 → c 47 ≠ 1 → c 31 ≠ 0 → c 35 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k261 a1 hu
   let p1:=nn (fun hu=>k69 hu p0 a6)
   let p2:=nn (fun hu=>k683 hu a0 p1 a2 a3 a7 a9 a10 a11)
   let p3:=fun hu=>k343 p2 hu
   let p4:=fun hu=>k123 p2 hu
   let p5:=fun hu=>k637 hu a8 p3 p4 a5
   let p6:=fun hu=>k164 p2 hu
   let p7:=fun hu=>k640 hu p5 p6 a4
   let p8:=fun hu=>k303 p2 hu
   let p9:=fun hu=>k639 hu p8 a2
   let p10:=fun hu=>k638 hu p2 a2
   let p11:=fun hu=>k364 p2 hu
   let p12:=fun hu=>k135 p2 hu
   let p13:=fun hu=>k685 hu p9 p10 p11 p12 a0
   let p14:=nn (fun hu=>k97 hu p7 p13)
   let p15:=fun hu=>k147 hu p14
   let p16:=fun hu=>k309 p1 hu
   let p17:=fun hu=>k358 hu p14
   let p18:=nn (fun hu=>k36 p17 hu a4)
   let p19:=fun hu=>k118 p18 hu
   let p20:=nn (fun hu=>k72 p16 p19 hu)
   let p21:=fun hu=>k232 hu p20
   let p22:=nn (fun hu=>k47 p15 hu p21)
   let p23:=fun hu=>k171 hu p22
   let p24:=fun hu=>k493 hu p23 p11 p9
   let p25:=nn (fun hu=>k668 a1 a6 p19 hu)
   let p26:=fun hu=>k227 p25 hu
   let p27:=nn (fun hu=>k551 p18 p26 hu p16 p13)
   let p28:=fun hu=>k357 p27 hu
   k66 p24 p10 p28
  have k687:c 22 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k675 hu a0 a1)
   let p1:=fun hu=>k243 hu p0
   let p2:=fun hu=>k333 hu p0
   let p3:=nn (fun hu=>k34 p2 hu a0)
   let p4:=fun hu=>k174 p3 hu
   let p5:=nn (fun hu=>k91 a1 p4 hu)
   let p6:=fun hu=>k254 hu p5
   let p7:=nn (fun hu=>k54 p1 hu p6)
   let p8:=nn (fun hu=>k682 hu a0 a1)
   let p9:=fun hu=>k158 p8 hu
   let p10:=nn (fun hu=>k672 p7 hu p9 a1)
   let p11:=nn (fun hu=>k680 hu a0 a1)
   let p12:=fun hu=>k101 hu p11
   let p13:=fun hu=>k264 hu p11
   let p14:=nn (fun hu=>k656 hu p13)
   let p15:=fun hu=>k140 p14 hu
   let p16:=fun hu=>k286 hu p11
   let p17:=fun hu=>k274 hu p11
   let p18:=fun hu=>k208 p3 hu
   let p19:=fun hu=>k61 p0 hu
   let p20:=nn (fun hu=>k686 hu p10 p8 p15 p16 p17 p12 p7 p18 p1 p19 a0)
   let p21:=fun hu=>k194 p20 hu
   let p22:=nn (fun hu=>k668 p10 p12 hu p21)
   let p23:=fun hu=>k118 hu p22
   let p24:=nn (fun hu=>k36 hu p23 p16)
   let p25:=fun hu=>k358 p24 hu
   let p26:=fun hu=>k497 hu p20
   let p27:=fun hu=>k496 hu p20
   let p28:=nn (fun hu=>k59 hu p26 p27)
   let p29:=fun hu=>k132 hu p28
   let p30:=fun hu=>k231 hu p22
   let p31:=nn (fun hu=>k47 p29 p30 hu)
   let p32:=fun hu=>k149 p31 hu
   let p33:=nn (fun hu=>k97 p25 hu p32)
   let p34:=fun hu=>k177 hu p7
   let p35:=fun hu=>k302 p8 hu
   let p36:=nn (fun hu=>k41 hu p34 p35)
   let p37:=fun hu=>k323 hu p36
   let p38:=fun hu=>k248 p8 hu
   let p39:=fun hu=>k261 p10 hu
   let p40:=nn (fun hu=>k69 hu p39 p12)
   let p41:=nn (fun hu=>k636 p31 p32 hu p37 p16 p17 p15 p38 p40 a0)
   let p42:=fun hu=>k269 hu p41
   let p43:=nn (fun hu=>k655 p42 hu)
   let p44:=fun hu=>k343 p43 hu
   let p45:=fun hu=>k123 p43 hu
   let p46:=fun hu=>k637 hu p18 p44 p45 p17
   let p47:=fun hu=>k164 p43 hu
   k640 p33 p46 p47 p16
  have k688:c 0 = 0 → c 52 = 1 → c 8 ≠ 0 → c 23 ≠ 2 → c 44 ≠ 2 → c 48 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k35 hu a6
   let p1:=fun hu=>k164 a0 hu
   let p2:=nn (fun hu=>k640 a1 hu p1 a3)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k209 a6 hu
   let p5:=nn (fun hu=>k423 p0 a5 a2 p3 hu p4 a3)
   let p6:=fun hu=>k343 a0 hu
   let p7:=fun hu=>k123 a0 hu
   let p8:=nn (fun hu=>k637 p2 hu p6 p7 a4)
   k160 p5 p8
  have k689:c 27 = 2 → c 52 ≠ 2 → c 1 = 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k687 hu a3)
   let p1:=nn (fun hu=>k478 p0 hu a3)
   let p2:=fun hu=>k84 hu p1
   let p3:=fun hu=>k134 a0 hu
   let p4:=fun hu=>k512 hu p3
   let p5:=nn (fun hu=>k515 p1 p4 hu)
   let p6:=fun hu=>k106 hu p5
   let p7:=fun hu=>k551 hu p2 p4 p6 a1
   let p8:=fun hu=>k232 a0 hu
   let p9:=nn (fun hu=>k72 p6 hu p8)
   let p10:=fun hu=>k310 hu p9
   let p11:=fun hu=>k293 hu p5
   let p12:=fun hu=>k175 p0 hu
   let p13:=nn (fun hu=>k91 a3 hu p12)
   let p14:=fun hu=>k321 hu p13
   let p15:=nn (fun hu=>k7 p11 p14 hu)
   let p16:=fun hu=>k262 p15 hu
   let p17:=nn (fun hu=>k69 hu p10 p16)
   let p18:=fun hu=>k99 p17 hu
   let p19:=fun hu=>k421 hu p11 a2
   let p20:=nn (fun hu=>k87 p18 p19 hu)
   let p21:=fun hu=>k286 hu p20
   let p22:=nn (fun hu=>k36 hu p7 p21)
   let p23:=fun hu=>k358 p22 hu
   let p24:=nn (fun hu=>k97 p23 hu a1)
   let p25:=fun hu=>k288 hu p24
   let p26:=fun hu=>k372 hu p22
   let p27:=fun hu=>k274 hu p20
   let p28:=fun hu=>k688 hu p24 p26 p21 p27 p19 p0
   let p29:=nn (fun hu=>k655 hu p28)
   let p30:=fun hu=>k137 p29 hu
   let p31:=nn (fun hu=>k31 hu p25 p30)
   let p32:=fun hu=>k150 hu p31
   let p33:=fun hu=>k172 hu a0
   let p34:=nn (fun hu=>k16 p32 hu p33)
   let p35:=fun hu=>k234 p34 hu
   let p36:=fun hu=>k366 p29 hu
   let p37:=nn (fun hu=>k25 hu p35 p36)
   let p38:=fun hu=>k200 p37 hu
   let p39:=fun hu=>k5 hu a2
   let p40:=fun hu=>k125 p29 hu
   let p41:=fun hu=>k271 hu p0
   let p42:=nn (fun hu=>k657 hu p41)
   let p43:=fun hu=>k209 p0 hu
   let p44:=fun hu=>k35 hu p0
   let p45:=nn (fun hu=>k453 hu p40 p42 p43 p44 p27)
   let p46:=fun hu=>k160 p45 hu
   let p47:=nn (fun hu=>k85 hu p46 p43)
   let p48:=fun hu=>k179 p47 hu
   let p49:=fun hu=>k269 p29 hu
   let p50:=nn (fun hu=>k95 p48 hu p49)
   let p51:=fun hu=>k211 hu p50
   let p52:=fun hu=>k335 p0 hu
   let p53:=nn (fun hu=>k60 hu p51 p52)
   let p54:=fun hu=>k243 hu p53
   let p55:=fun hu=>k158 a2 hu
   let p56:=nn (fun hu=>k444 p29 p39 p51 p54 p55 hu)
   let p57:=fun hu=>k348 p56 hu
   let p58:=nn (fun hu=>k96 p38 hu p57)
   let p59:=fun hu=>k216 hu p58
   let p60:=fun hu=>k305 p29 hu
   let p61:=nn (fun hu=>k17 hu p59 p60)
   let p62:=fun hu=>k349 p61 hu
   let p63:=fun hu=>k114 p53 hu
   let p64:=fun hu=>k193 p29 hu
   let p65:=nn (fun hu=>k80 p63 hu p64)
   let p66:=fun hu=>k222 hu p65
   let p67:=fun hu=>k302 a2 hu
   let p68:=nn (fun hu=>k41 hu p66 p67)
   let p69:=fun hu=>k323 hu p68
   let p70:=fun hu=>k342 p29 hu
   let p71:=nn (fun hu=>k29 p69 hu p70)
   let p72:=fun hu=>k103 p71 hu
   let p73:=fun hu=>k248 a2 hu
   k50 p62 p72 p73
  have k690:c 44 ≠ 2 → c 0 = 2 → c 27 ≠ 2 → c 1 = 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k125 a1 hu
   let p1:=nn (fun hu=>k687 hu a4)
   let p2:=fun hu=>k271 hu p1
   let p3:=nn (fun hu=>k657 hu p2)
   let p4:=fun hu=>k209 p1 hu
   let p5:=fun hu=>k35 hu p1
   let p6:=nn (fun hu=>k453 hu p0 p3 p4 p5 a0)
   let p7:=fun hu=>k160 p6 hu
   let p8:=nn (fun hu=>k85 hu p7 p4)
   let p9:=fun hu=>k179 p8 hu
   let p10:=fun hu=>k269 a1 hu
   let p11:=nn (fun hu=>k95 p9 hu p10)
   let p12:=fun hu=>k211 hu p11
   let p13:=fun hu=>k335 p1 hu
   let p14:=nn (fun hu=>k60 hu p12 p13)
   let p15:=fun hu=>k114 p14 hu
   let p16:=fun hu=>k193 a1 hu
   let p17:=nn (fun hu=>k80 p15 hu p16)
   let p18:=fun hu=>k222 hu p17
   let p19:=fun hu=>k302 a3 hu
   let p20:=nn (fun hu=>k41 hu p18 p19)
   let p21:=fun hu=>k323 hu p20
   let p22:=fun hu=>k342 a1 hu
   let p23:=nn (fun hu=>k29 p21 hu p22)
   let p24:=fun hu=>k103 p23 hu
   let p25:=fun hu=>k248 a3 hu
   let p26:=nn (fun hu=>k50 hu p24 p25)
   let p27:=fun hu=>k349 hu p26
   let p28:=fun hu=>k5 hu a3
   let p29:=fun hu=>k243 hu p14
   let p30:=fun hu=>k158 a3 hu
   let p31:=nn (fun hu=>k444 a1 p28 p12 p29 p30 hu)
   let p32:=fun hu=>k348 p31 hu
   let p33:=fun hu=>k175 p1 hu
   let p34:=nn (fun hu=>k91 a4 hu p33)
   let p35:=fun hu=>k253 hu p34
   let p36:=nn (fun hu=>k491 a1 p32 a0 p28 p30 p3 p13 p4 p5 p35 hu)
   let p37:=nn (fun hu=>k478 p1 hu a4)
   let p38:=fun hu=>k256 hu p37
   let p39:=nn (fun hu=>k658 hu p38)
   let p40:=fun hu=>k370 p39 hu
   let p41:=nn (fun hu=>k492 p36 p40 hu a2)
   let p42:=fun hu=>k234 p41 hu
   let p43:=fun hu=>k366 a1 hu
   let p44:=nn (fun hu=>k25 hu p42 p43)
   let p45:=fun hu=>k200 p44 hu
   let p46:=nn (fun hu=>k96 p45 hu p32)
   let p47:=fun hu=>k216 hu p46
   let p48:=fun hu=>k305 a1 hu
   k17 p27 p47 p48
  have k691:c 47 = 0 → c 0 ≠ 0 → c 52 ≠ 2 → c 1 = 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k179 a0 hu
   let p1:=nn (fun hu=>k655 hu a1)
   let p2:=fun hu=>k269 p1 hu
   let p3:=nn (fun hu=>k95 p0 hu p2)
   let p4:=fun hu=>k211 hu p3
   let p5:=nn (fun hu=>k687 hu a4)
   let p6:=fun hu=>k335 p5 hu
   let p7:=nn (fun hu=>k60 hu p4 p6)
   let p8:=fun hu=>k114 p7 hu
   let p9:=fun hu=>k193 p1 hu
   let p10:=nn (fun hu=>k80 p8 hu p9)
   let p11:=fun hu=>k222 hu p10
   let p12:=fun hu=>k302 a3 hu
   let p13:=nn (fun hu=>k41 hu p11 p12)
   let p14:=fun hu=>k323 hu p13
   let p15:=fun hu=>k342 p1 hu
   let p16:=nn (fun hu=>k29 p14 hu p15)
   let p17:=fun hu=>k103 p16 hu
   let p18:=fun hu=>k248 a3 hu
   let p19:=nn (fun hu=>k50 hu p17 p18)
   let p20:=fun hu=>k349 hu p19
   let p21:=fun hu=>k305 p1 hu
   let p22:=nn (fun hu=>k17 p20 hu p21)
   let p23:=fun hu=>k5 hu a3
   let p24:=fun hu=>k243 hu p7
   let p25:=fun hu=>k158 a3 hu
   let p26:=nn (fun hu=>k444 p1 p23 p4 p24 p25 hu)
   let p27:=fun hu=>k316 p26 hu
   let p28:=nn (fun hu=>k660 hu p27)
   let p29:=fun hu=>k138 hu p28
   let p30:=nn (fun hu=>k478 p5 hu a4)
   let p31:=fun hu=>k256 hu p30
   let p32:=nn (fun hu=>k658 hu p31)
   let p33:=fun hu=>k370 p32 hu
   let p34:=fun hu=>k689 hu a2 a3 a4
   let p35:=nn (fun hu=>k690 hu p1 p34 a3 a4)
   let p36:=fun hu=>k329 hu p35
   let p37:=nn (fun hu=>k428 a0 a1 hu p36 p2)
   let p38:=fun hu=>k258 hu p37
   let p39:=fun hu=>k190 hu p35
   let p40:=nn (fun hu=>k12 hu p38 p39)
   let p41:=fun hu=>k278 hu p40
   let p42:=fun hu=>k166 p1 hu
   let p43:=nn (fun hu=>k9 p41 hu p42)
   let p44:=fun hu=>k186 p43 hu
   let p45:=nn (fun hu=>k97 hu p44 a2)
   let p46:=fun hu=>k287 hu p45
   let p47:=fun hu=>k137 p1 hu
   let p48:=nn (fun hu=>k31 p46 hu p47)
   let p49:=fun hu=>k151 hu p48
   let p50:=fun hu=>k492 hu p33 p49 p34
   let p51:=nn (fun hu=>k66 hu p29 p50)
   let p52:=fun hu=>k224 p51 hu
   let p53:=fun hu=>k348 p26 hu
   let p54:=nn (fun hu=>k96 p52 hu p53)
   k216 p22 p54
  have k692:c 0 ≠ 0 → c 52 ≠ 2 → c 1 = 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k337 a2 hu
   let p1:=nn (fun hu=>k659 hu p0)
   let p2:=fun hu=>k250 p1 hu
   let p3:=fun hu=>k691 hu a0 a1 a2 a3
   let p4:=nn (fun hu=>k687 hu a3)
   let p5:=fun hu=>k209 p4 hu
   let p6:=nn (fun hu=>k85 p3 hu p5)
   let p7:=fun hu=>k160 hu p6
   let p8:=nn (fun hu=>k655 hu a0)
   let p9:=fun hu=>k125 p8 hu
   let p10:=nn (fun hu=>k27 hu p7 p9)
   let p11:=fun hu=>k153 p10 hu
   let p12:=fun hu=>k689 hu a1 a2 a3
   let p13:=nn (fun hu=>k690 hu p8 p12 a2 a3)
   let p14:=fun hu=>k329 hu p13
   let p15:=nn (fun hu=>k45 p11 hu p14)
   let p16:=fun hu=>k282 hu p15
   let p17:=fun hu=>k345 p8 hu
   let p18:=nn (fun hu=>k20 hu p16 p17)
   let p19:=fun hu=>k257 hu p18
   let p20:=fun hu=>k190 hu p13
   let p21:=nn (fun hu=>k12 p19 hu p20)
   let p22:=fun hu=>k373 p21 hu
   let p23:=fun hu=>k274 p13 hu
   let p24:=fun hu=>k279 hu p21
   let p25:=fun hu=>k166 p8 hu
   let p26:=nn (fun hu=>k9 hu p24 p25)
   let p27:=fun hu=>k185 p26 hu
   let p28:=nn (fun hu=>k97 p27 hu a1)
   let p29:=fun hu=>k148 hu p28
   let p30:=nn (fun hu=>k47 hu p29 p12)
   let p31:=fun hu=>k230 p30 hu
   let p32:=fun hu=>k578 hu p22 p23 p31
   let p33:=fun hu=>k565 hu p32 p23
   let p34:=nn (fun hu=>k64 hu p2 p33)
   let p35:=fun hu=>k218 p34 hu
   let p36:=nn (fun hu=>k478 p4 hu a3)
   let p37:=fun hu=>k229 hu p36
   let p38:=fun hu=>k530 hu p32 p37 p31
   let p39:=fun hu=>k175 p4 hu
   let p40:=nn (fun hu=>k91 a3 hu p39)
   let p41:=fun hu=>k321 hu p40
   let p42:=nn (fun hu=>k7 p38 p41 hu)
   let p43:=fun hu=>k262 p42 hu
   k69 p35 p32 p43
  have k693:c 48 ≠ 2 → c 41 ≠ 0 → c 23 ≠ 1 → c 37 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k578 hu a2 a0 a1
   let p1:=nn (fun hu=>k680 a0 hu a4)
   let p2:=nn (fun hu=>k478 p1 hu a4)
   let p3:=fun hu=>k229 hu p2
   let p4:=fun hu=>k530 hu p0 p3 a1
   let p5:=fun hu=>k175 p1 hu
   let p6:=nn (fun hu=>k91 a4 hu p5)
   let p7:=fun hu=>k321 hu p6
   let p8:=nn (fun hu=>k7 p4 p7 hu)
   let p9:=fun hu=>k565 hu p0 a0
   let p10:=nn (fun hu=>k64 hu a3 p9)
   let p11:=fun hu=>k218 p10 hu
   let p12:=nn (fun hu=>k69 p11 p0 hu)
   k262 p8 p12
  have k694:c 52 = 1 → c 44 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 2 → c 37 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k186 hu a0
   let p1:=nn (fun hu=>k9 a2 p0 hu)
   let p2:=fun hu=>k166 hu p1
   let p3:=nn (fun hu=>k655 p2 hu)
   let p4:=fun hu=>k148 hu a0
   let p5:=nn (fun hu=>k47 hu p4 a3)
   let p6:=fun hu=>k230 p5 hu
   let p7:=fun hu=>k359 hu a0
   let p8:=nn (fun hu=>k693 hu p6 p7 a4 a5)
   let p9:=fun hu=>k286 hu p8
   let p10:=fun hu=>k274 hu p8
   let p11:=fun hu=>k90 hu p8
   let p12:=nn (fun hu=>k687 hu a5)
   let p13:=nn (fun hu=>k688 p3 a0 hu p9 p10 p11 p12)
   let p14:=nn (fun hu=>k640 a0 hu a2 p9)
   k13 p13 p14
  have k695:c 9 ≠ 1 → c 51 ≠ 2 → c 38 ≠ 1 → c 16 ≠ 0 → c 27 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k493 hu a0 a3 a1
   let p1:=fun hu=>k492 hu a5 a0 a4
   k66 p0 a2 p1
  have k696:c 52 ≠ 2 → c 1 = 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k692 hu a0 a1 a2)
   let p1:=fun hu=>k303 p0 hu
   let p2:=fun hu=>k639 hu p1 a1
   let p3:=fun hu=>k638 hu p0 a1
   let p4:=fun hu=>k364 p0 hu
   let p5:=fun hu=>k689 hu a0 a1 a2
   let p6:=nn (fun hu=>k687 hu a2)
   let p7:=nn (fun hu=>k478 p6 hu a2)
   let p8:=fun hu=>k256 hu p7
   let p9:=nn (fun hu=>k658 hu p8)
   let p10:=fun hu=>k370 p9 hu
   let p11:=nn (fun hu=>k695 hu p2 p3 p4 p5 p10)
   let p12:=fun hu=>k171 p11 hu
   let p13:=nn (fun hu=>k47 hu p12 p5)
   let p14:=fun hu=>k147 p13 hu
   let p15:=nn (fun hu=>k97 p14 hu a0)
   let p16:=fun hu=>k164 p0 hu
   let p17:=fun hu=>k337 a1 hu
   let p18:=nn (fun hu=>k659 hu p17)
   let p19:=fun hu=>k250 p18 hu
   let p20:=nn (fun hu=>k694 p15 hu p16 p5 p19 a2)
   let p21:=fun hu=>k188 hu p20
   let p22:=fun hu=>k230 p13 hu
   let p23:=fun hu=>k359 hu p15
   let p24:=nn (fun hu=>k693 hu p22 p23 p19 a2)
   let p25:=fun hu=>k286 hu p24
   let p26:=fun hu=>k78 p20 hu
   let p27:=fun hu=>k90 hu p24
   k688 p0 p15 p21 p25 p26 p27 p6
  have k697:c 0 = 0 → c 52 = 2 → c 1 = 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k466 hu a1
   let p1:=fun hu=>k638 hu a0 a2
   let p2:=fun hu=>k364 a0 hu
   let p3:=fun hu=>k135 a0 hu
   k685 a1 p0 p1 p2 p3 a3
  have k698:c 16 ≠ 0 → c 38 ≠ 1 → c 16 ≠ 2 → c 51 ≠ 2 → c 27 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k25 a0 hu a2)
   let p1:=fun hu=>k234 hu p0
   k695 p1 a3 a1 a0 a4 a5
  have k699:c 23 ≠ 1 → c 1 = 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k696 hu a1 a2)
   let p1:=fun hu=>k360 hu p0
   let p2:=nn (fun hu=>k36 hu a0 p1)
   let p3:=fun hu=>k117 p2 hu
   let p4:=fun hu=>k337 a1 hu
   let p5:=nn (fun hu=>k659 hu p4)
   let p6:=fun hu=>k250 p5 hu
   let p7:=nn (fun hu=>k693 hu p3 a0 p6 a2)
   let p8:=fun hu=>k274 hu p7
   let p9:=fun hu=>k149 hu p0
   let p10:=fun hu=>k690 p8 hu p9 a1 a2
   let p11:=nn (fun hu=>k687 hu a2)
   let p12:=nn (fun hu=>k478 p11 hu a2)
   let p13:=fun hu=>k256 hu p12
   let p14:=nn (fun hu=>k658 hu p13)
   let p15:=fun hu=>k370 p14 hu
   let p16:=fun hu=>k697 hu p0 a1 p15
   k655 p10 p16
  have k700:c 1 = 2 → c 49 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k699 hu a0 a1)
   let p1:=fun hu=>k373 hu p0
   let p2:=nn (fun hu=>k696 hu a0 a1)
   let p3:=nn (fun hu=>k687 hu a1)
   let p4:=nn (fun hu=>k478 p3 hu a1)
   let p5:=fun hu=>k256 hu p4
   let p6:=nn (fun hu=>k658 hu p5)
   let p7:=fun hu=>k370 p6 hu
   let p8:=fun hu=>k697 hu p2 a0 p7
   let p9:=nn (fun hu=>k655 hu p8)
   let p10:=fun hu=>k149 hu p2
   let p11:=nn (fun hu=>k690 hu p9 p10 a0 a1)
   let p12:=fun hu=>k190 hu p11
   let p13:=nn (fun hu=>k12 hu p1 p12)
   let p14:=fun hu=>k257 p13 hu
   let p15:=fun hu=>k345 p9 hu
   let p16:=nn (fun hu=>k20 p14 hu p15)
   let p17:=fun hu=>k282 p16 hu
   let p18:=fun hu=>k329 hu p11
   let p19:=nn (fun hu=>k45 hu p17 p18)
   let p20:=fun hu=>k153 hu p19
   let p21:=fun hu=>k125 p9 hu
   let p22:=nn (fun hu=>k27 p20 hu p21)
   let p23:=fun hu=>k160 p22 hu
   let p24:=fun hu=>k209 p3 hu
   let p25:=nn (fun hu=>k85 hu p23 p24)
   let p26:=fun hu=>k179 p25 hu
   let p27:=fun hu=>k269 p9 hu
   let p28:=nn (fun hu=>k95 p26 hu p27)
   let p29:=fun hu=>k211 hu p28
   let p30:=fun hu=>k335 p3 hu
   let p31:=nn (fun hu=>k60 hu p29 p30)
   let p32:=fun hu=>k114 p31 hu
   let p33:=fun hu=>k193 p9 hu
   let p34:=nn (fun hu=>k80 p32 hu p33)
   let p35:=fun hu=>k222 hu p34
   let p36:=fun hu=>k302 a0 hu
   let p37:=nn (fun hu=>k41 hu p35 p36)
   let p38:=fun hu=>k323 hu p37
   let p39:=fun hu=>k342 p9 hu
   let p40:=nn (fun hu=>k29 p38 hu p39)
   let p41:=fun hu=>k103 p40 hu
   let p42:=fun hu=>k248 a0 hu
   let p43:=nn (fun hu=>k50 hu p41 p42)
   let p44:=fun hu=>k349 hu p43
   let p45:=fun hu=>k5 hu a0
   let p46:=fun hu=>k243 hu p31
   let p47:=fun hu=>k158 a0 hu
   let p48:=nn (fun hu=>k444 p9 p45 p29 p46 p47 hu)
   let p49:=fun hu=>k316 p48 hu
   let p50:=nn (fun hu=>k660 hu p49)
   let p51:=fun hu=>k138 hu p50
   let p52:=fun hu=>k366 p9 hu
   let p53:=fun hu=>k466 hu p2
   let p54:=nn (fun hu=>k698 hu p51 p52 p53 p10 p7)
   let p55:=fun hu=>k200 p54 hu
   let p56:=nn (fun hu=>k96 p55 hu p53)
   let p57:=fun hu=>k216 hu p56
   let p58:=fun hu=>k305 p9 hu
   k17 p44 p57 p58
  have k701:c 35 ≠ 1 → c 45 ≠ 2 → c 23 = 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k687 hu a3)
   let p1:=fun hu=>k335 p0 hu
   let p2:=nn (fun hu=>k60 hu a0 p1)
   let p3:=fun hu=>k243 hu p2
   let p4:=fun hu=>k175 p0 hu
   let p5:=nn (fun hu=>k91 a3 hu p4)
   let p6:=fun hu=>k253 hu p5
   let p7:=nn (fun hu=>k54 p3 p6 hu)
   let p8:=fun hu=>k111 hu p7
   let p9:=fun hu=>k443 hu a1 a0 p3 p8
   let p10:=fun hu=>k700 hu a3
   let p11:=nn (fun hu=>k4 p9 hu p10)
   let p12:=fun hu=>k373 hu a2
   let p13:=fun hu=>k157 p11 hu
   let p14:=nn (fun hu=>k482 p5 hu p3 p13)
   let p15:=fun hu=>k262 p14 hu
   let p16:=fun hu=>k39 a2 hu
   let p17:=fun hu=>k401 hu p12 p15 p16
   let p18:=fun hu=>k8 hu p14
   k442 p11 p17 p15 p18
  have k702:c 0 = 2 → c 23 = 1 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k373 hu a1
   let p1:=fun hu=>k193 a0 hu
   let p2:=nn (fun hu=>k701 hu p1 a1 a2)
   let p3:=fun hu=>k211 p2 hu
   let p4:=fun hu=>k269 a0 hu
   let p5:=nn (fun hu=>k95 hu p3 p4)
   let p6:=fun hu=>k179 hu p5
   let p7:=nn (fun hu=>k687 hu a2)
   let p8:=fun hu=>k209 p7 hu
   let p9:=nn (fun hu=>k85 p6 hu p8)
   let p10:=fun hu=>k160 hu p9
   let p11:=fun hu=>k125 a0 hu
   let p12:=fun hu=>k271 hu p7
   let p13:=nn (fun hu=>k657 hu p12)
   let p14:=fun hu=>k35 hu p7
   let p15:=nn (fun hu=>k453 p10 p11 p13 p8 p14 hu)
   let p16:=fun hu=>k190 hu p15
   let p17:=nn (fun hu=>k12 hu p0 p16)
   let p18:=fun hu=>k257 p17 hu
   let p19:=nn (fun hu=>k27 hu p10 p11)
   let p20:=fun hu=>k153 p19 hu
   let p21:=fun hu=>k403 hu p10 p14 p8
   let p22:=nn (fun hu=>k45 p20 hu p21)
   let p23:=fun hu=>k282 hu p22
   let p24:=fun hu=>k345 a0 hu
   k20 p18 p23 p24
  have k703:c 1 = 1 → c 31 ≠ 0 → c 23 = 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k373 hu a2
   let p1:=fun hu=>k5 a0 hu
   let p2:=nn (fun hu=>k682 p1 hu a3)
   let p3:=fun hu=>k175 p2 hu
   let p4:=nn (fun hu=>k91 a3 hu p3)
   let p5:=fun hu=>k157 a0 hu
   let p6:=nn (fun hu=>k482 p4 hu a1 p5)
   let p7:=fun hu=>k262 p6 hu
   let p8:=fun hu=>k39 a2 hu
   let p9:=fun hu=>k401 hu p0 p7 p8
   let p10:=fun hu=>k8 hu p6
   k442 a0 p9 p7 p10
  have k704:c 1 = 0 → c 25 ≠ 2 → c 28 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=nn (fun hu=>k41 p0 hu a1)
   let p2:=fun hu=>k324 hu p1
   let p3:=fun hu=>k246 a0 hu
   let p4:=nn (fun hu=>k50 p3 a2 hu)
   let p5:=fun hu=>k104 hu p4
   k29 a3 p2 p5
  have k705:c 1 = 1 → c 23 = 1 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k702 hu a1 a2
   let p1:=nn (fun hu=>k655 p0 hu)
   let p2:=nn (fun hu=>k703 a0 hu a1 a2)
   let p3:=fun hu=>k109 hu p2
   let p4:=fun hu=>k55 p2 hu
   let p5:=fun hu=>k5 a0 hu
   let p6:=nn (fun hu=>k682 p5 hu a2)
   let p7:=fun hu=>k335 p6 hu
   let p8:=nn (fun hu=>k417 a0 p3 hu p4 p7)
   k191 p1 p8
  have k706:c 45 ≠ 2 → c 23 = 1 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k702 hu a1 a2
   let p1:=nn (fun hu=>k655 p0 hu)
   let p2:=nn (fun hu=>k701 hu a0 a1 a2)
   let p3:=fun hu=>k115 p2 hu
   let p4:=nn (fun hu=>k80 hu p3 a0)
   k191 p1 p4
  have k707:c 38 = 1 → c 51 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k225 a0 hu
   let p1:=nn (fun hu=>k96 hu p0 a1)
   let p2:=fun hu=>k346 hu p1
   let p3:=fun hu=>k138 a0 hu
   let p4:=nn (fun hu=>k660 p3 hu)
   let p5:=fun hu=>k316 hu p4
   k18 p2 a2 p5
  have k708:c 21 ≠ 2 → c 52 ≠ 2 → c 23 = 1 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k84 hu a3
   let p1:=nn (fun hu=>k551 a2 p0 a0 hu a1)
   let p2:=nn (fun hu=>k515 a3 a0 hu)
   k106 p1 p2
  have k709:c 23 = 1 → c 49 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k702 hu a0 a1
   let p1:=nn (fun hu=>k655 p0 hu)
   let p2:=fun hu=>k705 hu a0 a1
   let p3:=fun hu=>k700 hu a1
   let p4:=nn (fun hu=>k4 hu p2 p3)
   let p5:=fun hu=>k300 p4 hu
   let p6:=nn (fun hu=>k706 hu a0 a1)
   let p7:=fun hu=>k223 hu p6
   let p8:=nn (fun hu=>k41 p5 hu p7)
   let p9:=fun hu=>k324 hu p8
   let p10:=fun hu=>k246 p4 hu
   let p11:=nn (fun hu=>k402 p1 p9 p10 hu)
   let p12:=fun hu=>k217 p11 hu
   let p13:=fun hu=>k340 p1 hu
   let p14:=nn (fun hu=>k704 p4 p7 hu p13)
   let p15:=fun hu=>k168 hu p14
   let p16:=fun hu=>k707 hu p12 p15
   let p17:=fun hu=>k364 p1 hu
   let p18:=fun hu=>k135 p1 hu
   let p19:=nn (fun hu=>k687 hu a1)
   let p20:=nn (fun hu=>k478 p19 hu a1)
   let p21:=fun hu=>k256 hu p20
   let p22:=nn (fun hu=>k658 hu p21)
   let p23:=fun hu=>k370 p22 hu
   let p24:=fun hu=>k685 hu p12 p16 p17 p18 p23
   let p25:=nn (fun hu=>k708 hu p24 a0 p20)
   let p26:=fun hu=>k357 p25 hu
   let p27:=nn (fun hu=>k66 hu p16 p26)
   let p28:=nn (fun hu=>k493 p27 hu p17 p12)
   let p29:=fun hu=>k359 a0 hu
   let p30:=nn (fun hu=>k97 hu p29 p24)
   let p31:=fun hu=>k147 hu p30
   let p32:=nn (fun hu=>k512 p25 hu)
   let p33:=fun hu=>k134 hu p32
   let p34:=nn (fun hu=>k47 p31 hu p33)
   k171 p28 p34
  have k710:c 37 ≠ 1 → c 52 = 1 → c 41 ≠ 0 → c 27 ≠ 2 → c 0 = 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k164 a4 hu
   let p1:=nn (fun hu=>k694 a1 hu p0 a3 a0 a5)
   let p2:=fun hu=>k188 hu p1
   let p3:=fun hu=>k359 hu a1
   let p4:=nn (fun hu=>k693 hu a2 p3 a0 a5)
   let p5:=fun hu=>k286 hu p4
   let p6:=fun hu=>k78 p1 hu
   let p7:=fun hu=>k90 hu p4
   let p8:=nn (fun hu=>k687 hu a5)
   k688 a4 a1 p2 p5 p6 p7 p8
  have k711:c 27 ≠ 2 → c 15 ≠ 0 → c 0 = 0 → c 27 ≠ 1 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k47 hu a3 a0)
   let p1:=fun hu=>k147 p0 hu
   let p2:=nn (fun hu=>k97 p1 hu a4)
   let p3:=fun hu=>k230 p0 hu
   let p4:=nn (fun hu=>k710 hu p2 p3 a0 a2 a5)
   let p5:=fun hu=>k219 p4 hu
   let p6:=nn (fun hu=>k687 hu a5)
   let p7:=nn (fun hu=>k478 p6 hu a5)
   let p8:=fun hu=>k229 hu p7
   let p9:=fun hu=>k530 hu p5 p8 p3
   let p10:=fun hu=>k175 p6 hu
   let p11:=nn (fun hu=>k91 a5 hu p10)
   let p12:=fun hu=>k321 hu p11
   let p13:=nn (fun hu=>k7 p9 p12 hu)
   let p14:=fun hu=>k143 hu p4
   let p15:=nn (fun hu=>k22 a1 p14 hu)
   k128 p13 p15
  have k712:c 38 = 0 → c 20 ≠ 0 → c 16 ≠ 0 → c 51 ≠ 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k709 hu a5
   let p1:=nn (fun hu=>k687 hu a5)
   let p2:=nn (fun hu=>k478 p1 hu a5)
   let p3:=nn (fun hu=>k493 a0 hu a2 a3)
   let p4:=fun hu=>k151 p3 hu
   let p5:=nn (fun hu=>k31 a1 p4 hu)
   let p6:=fun hu=>k137 hu p5
   let p7:=nn (fun hu=>k655 p6 hu)
   let p8:=fun hu=>k224 a0 hu
   let p9:=nn (fun hu=>k96 p8 hu a3)
   let p10:=fun hu=>k347 hu p9
   let p11:=fun hu=>k700 hu a5
   let p12:=fun hu=>k621 hu p10 p11
   let p13:=fun hu=>k216 hu p9
   let p14:=nn (fun hu=>k479 p7 hu p12 p13)
   let p15:=nn (fun hu=>k625 p14 p10 p11 hu)
   let p16:=fun hu=>k301 hu p15
   let p17:=nn (fun hu=>k4 hu p16 p11)
   let p18:=fun hu=>k156 p17 hu
   let p19:=fun hu=>k171 p3 hu
   let p20:=nn (fun hu=>k711 hu p18 p7 p19 a4 a5)
   let p21:=fun hu=>k134 p20 hu
   let p22:=fun hu=>k512 hu p21
   let p23:=nn (fun hu=>k515 p2 p22 hu)
   let p24:=fun hu=>k106 hu p23
   let p25:=fun hu=>k232 p20 hu
   let p26:=nn (fun hu=>k72 p24 hu p25)
   let p27:=fun hu=>k310 hu p26
   let p28:=fun hu=>k293 hu p23
   let p29:=fun hu=>k175 p1 hu
   let p30:=nn (fun hu=>k91 a5 hu p29)
   let p31:=fun hu=>k321 hu p30
   let p32:=nn (fun hu=>k7 p28 p31 hu)
   let p33:=fun hu=>k262 p32 hu
   let p34:=nn (fun hu=>k69 hu p27 p33)
   let p35:=fun hu=>k42 hu p15
   let p36:=fun hu=>k253 hu p30
   let p37:=nn (fun hu=>k411 p34 p35 p36 hu p11 p29)
   let p38:=nn (fun hu=>k565 p37 p27 hu)
   let p39:=fun hu=>k286 hu p38
   let p40:=nn (fun hu=>k36 hu p0 p39)
   let p41:=fun hu=>k358 p40 hu
   let p42:=fun hu=>k372 hu p40
   let p43:=fun hu=>k274 hu p38
   let p44:=fun hu=>k90 hu p38
   let p45:=fun hu=>k688 p7 hu p42 p39 p43 p44 p1
   k97 p41 p45 a4
  have k713:c 0 = 0 → c 38 = 2 → c 51 ≠ 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k709 hu a4
   let p1:=nn (fun hu=>k687 hu a4)
   let p2:=nn (fun hu=>k478 p1 hu a4)
   let p3:=fun hu=>k357 hu a1
   let p4:=nn (fun hu=>k515 p2 p3 hu)
   let p5:=fun hu=>k106 hu p4
   let p6:=fun hu=>k139 a1 hu
   let p7:=nn (fun hu=>k660 hu p6)
   let p8:=fun hu=>k315 hu p7
   let p9:=fun hu=>k700 hu a4
   let p10:=nn (fun hu=>k622 p8 hu a2 a0 p9)
   let p11:=nn (fun hu=>k625 p10 p8 p9 hu)
   let p12:=fun hu=>k301 hu p11
   let p13:=nn (fun hu=>k4 hu p12 p9)
   let p14:=fun hu=>k156 p13 hu
   let p15:=fun hu=>k293 hu p4
   let p16:=fun hu=>k175 p1 hu
   let p17:=nn (fun hu=>k91 a4 hu p16)
   let p18:=fun hu=>k321 hu p17
   let p19:=nn (fun hu=>k7 p15 p18 hu)
   let p20:=fun hu=>k128 p19 hu
   let p21:=nn (fun hu=>k22 p14 hu p20)
   let p22:=fun hu=>k143 p21 hu
   let p23:=nn (fun hu=>k693 hu p5 p0 p22 a4)
   let p24:=fun hu=>k286 hu p23
   let p25:=nn (fun hu=>k36 hu p0 p24)
   let p26:=fun hu=>k358 p25 hu
   let p27:=fun hu=>k372 hu p25
   let p28:=fun hu=>k274 hu p23
   let p29:=fun hu=>k90 hu p23
   let p30:=fun hu=>k688 a0 hu p27 p24 p28 p29 p1
   k97 p26 p30 a3
  have k714:c 20 ≠ 0 → c 16 ≠ 0 → c 38 ≠ 1 → c 51 ≠ 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k712 hu a0 a1 a3 a4 a5
   let p1:=nn (fun hu=>k66 p0 a2 hu)
   let p2:=fun hu=>k713 hu p1 a3 a4 a5
   let p3:=nn (fun hu=>k655 hu p2)
   let p4:=fun hu=>k137 p3 hu
   let p5:=fun hu=>k139 p1 hu
   let p6:=nn (fun hu=>k660 hu p5)
   let p7:=fun hu=>k315 hu p6
   let p8:=fun hu=>k700 hu a5
   let p9:=fun hu=>k621 hu p7 p8
   let p10:=fun hu=>k653 p2 hu p4 p9 p1
   let p11:=fun hu=>k369 hu p1
   let p12:=nn (fun hu=>k16 p10 hu p11)
   let p13:=nn (fun hu=>k31 a0 hu p4)
   k151 p12 p13
  have k715:c 16 ≠ 0 → c 38 ≠ 1 → c 51 ≠ 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k714 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k150 hu p0
   let p2:=fun hu=>k135 hu p0
   let p3:=nn (fun hu=>k655 hu p2)
   let p4:=fun hu=>k366 p3 hu
   let p5:=nn (fun hu=>k25 a0 hu p4)
   let p6:=fun hu=>k234 hu p5
   let p7:=nn (fun hu=>k16 p1 p6 hu)
   let p8:=nn (fun hu=>k687 hu a4)
   let p9:=nn (fun hu=>k478 p8 hu a4)
   let p10:=fun hu=>k256 hu p9
   let p11:=nn (fun hu=>k658 hu p10)
   let p12:=fun hu=>k370 p11 hu
   let p13:=nn (fun hu=>k695 p6 a2 a1 a0 hu p12)
   k172 p7 p13
  have k716:c 37 ≠ 1 → c 41 ≠ 0 → c 38 ≠ 2 → c 0 = 2 → c 51 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k709 hu a5
   let p1:=nn (fun hu=>k693 hu a1 p0 a0 a5)
   let p2:=fun hu=>k274 hu p1
   let p3:=fun hu=>k125 a3 hu
   let p4:=fun hu=>k269 a3 hu
   let p5:=fun hu=>k382 hu a2
   let p6:=nn (fun hu=>k684 p4 p5 hu a5)
   let p7:=fun hu=>k271 hu p6
   let p8:=nn (fun hu=>k657 hu p7)
   let p9:=fun hu=>k209 p6 hu
   let p10:=fun hu=>k35 hu p6
   let p11:=nn (fun hu=>k453 hu p3 p8 p9 p10 p2)
   let p12:=fun hu=>k160 p11 hu
   let p13:=nn (fun hu=>k85 hu p12 p9)
   let p14:=fun hu=>k179 p13 hu
   let p15:=nn (fun hu=>k95 p14 hu p4)
   let p16:=fun hu=>k211 hu p15
   let p17:=fun hu=>k335 p6 hu
   let p18:=nn (fun hu=>k60 hu p16 p17)
   let p19:=fun hu=>k243 hu p18
   let p20:=fun hu=>k175 p6 hu
   let p21:=nn (fun hu=>k91 a5 hu p20)
   let p22:=fun hu=>k253 hu p21
   let p23:=nn (fun hu=>k54 p19 p22 hu)
   let p24:=fun hu=>k111 hu p23
   let p25:=nn (fun hu=>k491 a3 a4 p2 hu p24 p8 p17 p9 p10 p22 a2)
   let p26:=fun hu=>k101 hu p1
   let p27:=nn (fun hu=>k442 p25 a0 p26 hu)
   let p28:=fun hu=>k157 p25 hu
   let p29:=nn (fun hu=>k482 p21 hu p19 p28)
   k8 p27 p29
  have k717:c 52 = 1 → c 9 = 2 → c 0 ≠ 0 → c 51 ≠ 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k186 hu a0
   let p1:=nn (fun hu=>k655 hu a2)
   let p2:=fun hu=>k166 p1 hu
   let p3:=nn (fun hu=>k9 hu p0 p2)
   let p4:=fun hu=>k278 p3 hu
   let p5:=fun hu=>k148 hu a0
   let p6:=fun hu=>k172 a1 hu
   let p7:=nn (fun hu=>k47 hu p5 p6)
   let p8:=fun hu=>k230 p7 hu
   let p9:=fun hu=>k369 a1 hu
   let p10:=nn (fun hu=>k716 hu p8 p9 p1 a3 a5)
   let p11:=fun hu=>k140 hu p10
   let p12:=nn (fun hu=>k656 p11 hu)
   let p13:=fun hu=>k219 p10 hu
   let p14:=nn (fun hu=>k687 hu a5)
   let p15:=nn (fun hu=>k478 p14 hu a5)
   let p16:=fun hu=>k229 hu p15
   let p17:=fun hu=>k530 hu p13 p16 p8
   let p18:=fun hu=>k175 p14 hu
   let p19:=nn (fun hu=>k91 a5 hu p18)
   let p20:=fun hu=>k321 hu p19
   let p21:=nn (fun hu=>k7 p17 p20 hu)
   let p22:=fun hu=>k262 p21 hu
   let p23:=nn (fun hu=>k69 hu p13 p22)
   let p24:=fun hu=>k99 p23 hu
   let p25:=nn (fun hu=>k398 p12 hu p24)
   let p26:=fun hu=>k190 hu p25
   let p27:=nn (fun hu=>k12 p4 hu p26)
   let p28:=fun hu=>k258 p27 hu
   let p29:=fun hu=>k329 hu p25
   let p30:=fun hu=>k269 p1 hu
   let p31:=fun hu=>k428 hu a2 p28 p29 p30
   let p32:=fun hu=>k209 p14 hu
   let p33:=nn (fun hu=>k85 p31 hu p32)
   let p34:=fun hu=>k253 hu p19
   let p35:=fun hu=>k264 p12 hu
   let p36:=nn (fun hu=>k87 p24 hu p35)
   let p37:=fun hu=>k305 p1 hu
   let p38:=nn (fun hu=>k433 p17 p34 hu p18 a2 p36 p37)
   let p39:=fun hu=>k143 hu p10
   let p40:=fun hu=>k410 hu p39 p17 p18
   let p41:=nn (fun hu=>k54 p40 p34 hu)
   let p42:=fun hu=>k178 hu p41
   let p43:=nn (fun hu=>k669 p38 p34 p42 hu)
   let p44:=fun hu=>k210 p43 hu
   let p45:=nn (fun hu=>k95 p44 hu p30)
   k180 p33 p45
  have k718:c 17 ≠ 1 → c 26 ≠ 1 → c 17 ≠ 2 → c 22 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k27 hu a0 a2)
   let p1:=fun hu=>k153 p0 hu
   let p2:=fun hu=>k35 hu a3
   let p3:=fun hu=>k209 a3 hu
   let p4:=fun hu=>k403 hu a0 p2 p3
   k45 p1 a1 p4
  have k719:c 9 = 2 → c 0 ≠ 0 → c 51 ≠ 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k655 hu a1)
   let p1:=fun hu=>k193 p0 hu
   let p2:=fun hu=>k717 hu a0 a1 a2 a3 a4
   let p3:=nn (fun hu=>k97 hu p2 a3)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k166 p0 hu
   let p6:=nn (fun hu=>k9 p4 hu p5)
   let p7:=fun hu=>k279 p6 hu
   let p8:=fun hu=>k358 hu p3
   let p9:=fun hu=>k709 hu a4
   let p10:=nn (fun hu=>k36 p8 p9 hu)
   let p11:=fun hu=>k374 hu p10
   let p12:=nn (fun hu=>k12 hu p7 p11)
   let p13:=fun hu=>k257 p12 hu
   let p14:=fun hu=>k345 p0 hu
   let p15:=nn (fun hu=>k20 p13 hu p14)
   let p16:=fun hu=>k282 p15 hu
   let p17:=fun hu=>k125 p0 hu
   let p18:=nn (fun hu=>k687 hu a4)
   let p19:=nn (fun hu=>k718 hu p16 p17 p18)
   let p20:=fun hu=>k160 p19 hu
   let p21:=fun hu=>k209 p18 hu
   let p22:=nn (fun hu=>k85 hu p20 p21)
   let p23:=fun hu=>k179 p22 hu
   let p24:=fun hu=>k269 p0 hu
   let p25:=nn (fun hu=>k95 p23 hu p24)
   let p26:=fun hu=>k211 hu p25
   let p27:=fun hu=>k335 p18 hu
   let p28:=nn (fun hu=>k60 hu p26 p27)
   let p29:=fun hu=>k243 hu p28
   let p30:=fun hu=>k175 p18 hu
   let p31:=nn (fun hu=>k91 a4 hu p30)
   let p32:=fun hu=>k253 hu p31
   let p33:=nn (fun hu=>k54 p29 p32 hu)
   let p34:=fun hu=>k111 hu p33
   let p35:=fun hu=>k443 hu p1 p26 p29 p34
   let p36:=fun hu=>k700 hu a4
   let p37:=nn (fun hu=>k4 p35 hu p36)
   let p38:=fun hu=>k157 p37 hu
   let p39:=nn (fun hu=>k482 p31 hu p29 p38)
   let p40:=fun hu=>k262 p39 hu
   let p41:=fun hu=>k8 hu p39
   let p42:=nn (fun hu=>k442 p37 hu p40 p41)
   let p43:=fun hu=>k147 hu p3
   let p44:=fun hu=>k172 a0 hu
   let p45:=nn (fun hu=>k47 p43 hu p44)
   let p46:=fun hu=>k231 p45 hu
   let p47:=fun hu=>k119 p10 hu
   let p48:=nn (fun hu=>k72 hu p46 p47)
   let p49:=fun hu=>k309 hu p48
   let p50:=nn (fun hu=>k69 p49 hu p40)
   k219 p42 p50
  have k720:c 47 = 0 → c 8 ≠ 0 → c 0 ≠ 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k655 hu a2)
   let p1:=fun hu=>k193 p0 hu
   let p2:=fun hu=>k179 a0 hu
   let p3:=fun hu=>k269 p0 hu
   let p4:=nn (fun hu=>k95 p2 hu p3)
   let p5:=fun hu=>k211 hu p4
   let p6:=nn (fun hu=>k687 hu a3)
   let p7:=fun hu=>k335 p6 hu
   let p8:=nn (fun hu=>k60 hu p5 p7)
   let p9:=fun hu=>k243 hu p8
   let p10:=fun hu=>k175 p6 hu
   let p11:=nn (fun hu=>k91 a3 hu p10)
   let p12:=fun hu=>k253 hu p11
   let p13:=nn (fun hu=>k54 p9 p12 hu)
   let p14:=fun hu=>k111 hu p13
   let p15:=fun hu=>k443 hu p1 p5 p9 p14
   let p16:=fun hu=>k700 hu a3
   let p17:=nn (fun hu=>k4 p15 hu p16)
   let p18:=fun hu=>k157 p17 hu
   let p19:=nn (fun hu=>k482 p11 hu p9 p18)
   let p20:=fun hu=>k262 p19 hu
   let p21:=fun hu=>k8 hu p19
   let p22:=nn (fun hu=>k442 p17 hu p20 p21)
   let p23:=fun hu=>k140 hu p22
   let p24:=nn (fun hu=>k656 p23 hu)
   let p25:=fun hu=>k219 p22 hu
   let p26:=nn (fun hu=>k69 hu p25 p20)
   let p27:=fun hu=>k99 p26 hu
   let p28:=nn (fun hu=>k398 p24 hu p27)
   let p29:=fun hu=>k190 hu p28
   let p30:=nn (fun hu=>k12 a1 hu p29)
   let p31:=fun hu=>k329 hu p28
   let p32:=nn (fun hu=>k428 a0 a2 hu p31 p3)
   k258 p30 p32
  have k721:c 37 = 1 → c 25 ≠ 0 → c 27 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 hu a0
   let p1:=fun hu=>k65 a0 hu
   let p2:=fun hu=>k393 hu p0 p1
   let p3:=nn (fun hu=>k682 p2 hu a3)
   let p4:=fun hu=>k175 p3 hu
   let p5:=nn (fun hu=>k91 a3 hu p4)
   let p6:=fun hu=>k321 hu p5
   let p7:=fun hu=>k253 hu p5
   let p8:=fun hu=>k411 hu a1 p7 p1 p2 p4
   let p9:=fun hu=>k219 a0 hu
   let p10:=nn (fun hu=>k69 p8 p9 hu)
   let p11:=fun hu=>k262 hu p10
   let p12:=nn (fun hu=>k7 hu p6 p11)
   let p13:=nn (fun hu=>k478 p3 hu a3)
   let p14:=fun hu=>k229 hu p13
   let p15:=nn (fun hu=>k530 p12 p9 p14 hu)
   let p16:=fun hu=>k230 hu p15
   let p17:=nn (fun hu=>k47 p16 a2 hu)
   let p18:=fun hu=>k293 p12 hu
   let p19:=nn (fun hu=>k515 p13 hu p18)
   let p20:=nn (fun hu=>k512 p19 hu)
   k134 p17 p20
  have k722:c 16 = 0 → c 51 ≠ 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k687 hu a3)
   let p1:=nn (fun hu=>k478 p0 hu a3)
   let p2:=fun hu=>k233 hu a0
   let p3:=fun hu=>k364 hu a0
   let p4:=fun hu=>k719 hu p3 a1 a2 a3
   let p5:=nn (fun hu=>k16 p2 hu p4)
   let p6:=fun hu=>k151 p5 hu
   let p7:=nn (fun hu=>k655 hu p3)
   let p8:=fun hu=>k137 p7 hu
   let p9:=nn (fun hu=>k31 hu p6 p8)
   let p10:=fun hu=>k287 p9 hu
   let p11:=nn (fun hu=>k97 p10 hu a2)
   let p12:=fun hu=>k186 hu p11
   let p13:=fun hu=>k166 p7 hu
   let p14:=nn (fun hu=>k9 hu p12 p13)
   let p15:=fun hu=>k278 p14 hu
   let p16:=fun hu=>k720 hu p15 p3 a3
   let p17:=fun hu=>k209 p0 hu
   let p18:=nn (fun hu=>k85 p16 hu p17)
   let p19:=fun hu=>k160 hu p18
   let p20:=fun hu=>k125 p7 hu
   let p21:=fun hu=>k271 hu p0
   let p22:=nn (fun hu=>k657 hu p21)
   let p23:=fun hu=>k35 hu p0
   let p24:=nn (fun hu=>k453 p19 p20 p22 p17 p23 hu)
   let p25:=fun hu=>k274 p24 hu
   let p26:=fun hu=>k709 hu a3
   let p27:=fun hu=>k180 p18 hu
   let p28:=fun hu=>k269 p7 hu
   let p29:=nn (fun hu=>k95 hu p27 p28)
   let p30:=fun hu=>k210 hu p29
   let p31:=fun hu=>k335 p0 hu
   let p32:=nn (fun hu=>k60 p30 hu p31)
   let p33:=fun hu=>k115 p32 hu
   let p34:=fun hu=>k193 p7 hu
   let p35:=nn (fun hu=>k80 hu p33 p34)
   let p36:=fun hu=>k221 hu p35
   let p37:=fun hu=>k171 p5 hu
   let p38:=fun hu=>k721 hu p36 p37 a3
   let p39:=nn (fun hu=>k693 p25 hu p26 p38 a3)
   let p40:=fun hu=>k106 p39 hu
   let p41:=nn (fun hu=>k515 p1 hu p40)
   let p42:=fun hu=>k230 hu p39
   let p43:=nn (fun hu=>k47 p42 p37 hu)
   let p44:=fun hu=>k134 p43 hu
   k512 p41 p44
  have k723:c 45 = 0 → c 37 ≠ 1 → c 51 ≠ 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k114 hu a0
   let p1:=fun hu=>k191 hu a0
   let p2:=nn (fun hu=>k655 hu p1)
   let p3:=nn (fun hu=>k671 p2 p0 hu a4)
   let p4:=fun hu=>k335 p3 hu
   let p5:=nn (fun hu=>k60 p0 hu p4)
   let p6:=fun hu=>k211 p5 hu
   let p7:=fun hu=>k269 p2 hu
   let p8:=nn (fun hu=>k95 hu p6 p7)
   let p9:=fun hu=>k179 hu p8
   let p10:=fun hu=>k209 p3 hu
   let p11:=nn (fun hu=>k85 p9 hu p10)
   let p12:=fun hu=>k160 hu p11
   let p13:=fun hu=>k125 p2 hu
   let p14:=nn (fun hu=>k718 p12 hu p13 p3)
   let p15:=fun hu=>k282 hu p14
   let p16:=fun hu=>k345 p2 hu
   let p17:=nn (fun hu=>k20 hu p15 p16)
   let p18:=fun hu=>k257 hu p17
   let p19:=fun hu=>k722 hu a2 a3 a4
   let p20:=fun hu=>k366 p2 hu
   let p21:=nn (fun hu=>k25 p19 hu p20)
   let p22:=fun hu=>k234 hu p21
   let p23:=fun hu=>k719 hu p1 a2 a3 a4
   let p24:=nn (fun hu=>k16 hu p22 p23)
   let p25:=fun hu=>k150 p24 hu
   let p26:=fun hu=>k137 p2 hu
   let p27:=nn (fun hu=>k31 p25 hu p26)
   let p28:=fun hu=>k288 p27 hu
   let p29:=nn (fun hu=>k97 hu p28 a3)
   let p30:=fun hu=>k185 hu p29
   let p31:=fun hu=>k166 p2 hu
   let p32:=nn (fun hu=>k9 p30 hu p31)
   let p33:=fun hu=>k279 p32 hu
   let p34:=nn (fun hu=>k715 p19 hu a2 a3 a4)
   let p35:=fun hu=>k67 p34 hu
   let p36:=nn (fun hu=>k716 a1 hu p35 p2 a2 a4)
   let p37:=fun hu=>k117 hu p36
   let p38:=fun hu=>k709 hu a4
   let p39:=nn (fun hu=>k36 p37 p38 hu)
   let p40:=fun hu=>k374 hu p39
   k12 p18 p33 p40
  have k724:c 0 = 2 → c 50 ≠ 1 → c 45 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k269 a0 hu
   let p1:=nn (fun hu=>k95 hu a1 p0)
   let p2:=fun hu=>k210 hu p1
   let p3:=fun hu=>k193 a0 hu
   let p4:=nn (fun hu=>k80 a2 hu p3)
   let p5:=fun hu=>k115 hu p4
   k60 p2 p5 a3
  have k725:c 25 = 2 → c 45 ≠ 0 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=nn (fun hu=>k80 a1 hu p0)
   let p2:=fun hu=>k115 hu p1
   let p3:=fun hu=>k302 hu a0
   let p4:=nn (fun hu=>k682 p3 hu a2)
   let p5:=fun hu=>k335 p4 hu
   let p6:=nn (fun hu=>k60 hu p2 p5)
   let p7:=fun hu=>k243 hu p6
   let p8:=fun hu=>k175 p4 hu
   let p9:=nn (fun hu=>k91 a2 hu p8)
   let p10:=fun hu=>k253 hu p9
   let p11:=fun hu=>k178 a0 hu
   k54 p7 p10 p11
  have k726:c 37 ≠ 1 → c 51 ≠ 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k722 hu a1 a2 a3
   let p1:=nn (fun hu=>k715 p0 hu a1 a2 a3)
   let p2:=nn (fun hu=>k707 p1 a1 hu)
   let p3:=fun hu=>k338 p2 hu
   let p4:=nn (fun hu=>k659 p3 hu)
   let p5:=fun hu=>k251 p4 hu
   let p6:=nn (fun hu=>k64 hu a0 p5)
   let p7:=fun hu=>k142 hu p6
   let p8:=fun hu=>k723 hu a0 a1 a2 a3
   let p9:=nn (fun hu=>k687 hu a3)
   let p10:=fun hu=>k175 p9 hu
   let p11:=nn (fun hu=>k91 a3 hu p10)
   let p12:=fun hu=>k253 hu p11
   let p13:=fun hu=>k335 p9 hu
   let p14:=fun hu=>k417 hu p7 p8 p12 p13
   let p15:=fun hu=>k700 hu a3
   let p16:=nn (fun hu=>k4 hu p14 p15)
   let p17:=fun hu=>k725 hu p8 a3
   let p18:=fun hu=>k168 p2 hu
   let p19:=nn (fun hu=>k704 p16 p17 p18 hu)
   let p20:=fun hu=>k340 hu p19
   let p21:=nn (fun hu=>k655 hu p20)
   let p22:=fun hu=>k300 p16 hu
   let p23:=nn (fun hu=>k41 p22 hu p17)
   let p24:=fun hu=>k222 p23 hu
   let p25:=nn (fun hu=>k80 p8 p24 hu)
   k193 p21 p25
  have k727:c 0 = 0 → c 51 ≠ 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k135 a0 hu
   let p1:=nn (fun hu=>k726 hu a1 a2 a3)
   let p2:=fun hu=>k65 p1 hu
   let p3:=nn (fun hu=>k687 hu a3)
   let p4:=fun hu=>k335 p3 hu
   let p5:=fun hu=>k713 a0 hu a1 a2 a3
   let p6:=fun hu=>k364 a0 hu
   let p7:=nn (fun hu=>k715 p6 hu a1 a2 a3)
   let p8:=fun hu=>k368 hu p7
   let p9:=fun hu=>k467 a0 p4 p5 p8 hu p1 a1
   let p10:=fun hu=>k175 p3 hu
   let p11:=nn (fun hu=>k91 a3 hu p10)
   let p12:=fun hu=>k253 hu p11
   let p13:=nn (fun hu=>k54 p9 p12 hu)
   let p14:=fun hu=>k111 hu p13
   let p15:=fun hu=>k219 p1 hu
   let p16:=fun hu=>k143 hu p1
   let p17:=nn (fun hu=>k482 p11 hu p9 p16)
   let p18:=fun hu=>k262 p17 hu
   let p19:=nn (fun hu=>k69 hu p15 p18)
   let p20:=fun hu=>k209 p3 hu
   let p21:=fun hu=>k490 p2 p14 p19 p4 p20 p12 p10 p18 hu
   let p22:=nn (fun hu=>k572 p7 hu)
   let p23:=nn (fun hu=>k512 p22 hu)
   let p24:=fun hu=>k134 hu p23
   let p25:=nn (fun hu=>k47 hu p21 p24)
   let p26:=fun hu=>k147 p25 hu
   let p27:=nn (fun hu=>k97 p26 hu a2)
   let p28:=fun hu=>k288 hu p27
   let p29:=fun hu=>k170 hu p25
   let p30:=nn (fun hu=>k16 p29 p8 hu)
   let p31:=fun hu=>k152 p30 hu
   k31 p0 p28 p31
  have k728:c 31 ≠ 0 → c 27 = 1 → c 40 ≠ 1 → c 15 ≠ 1 → c 37 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k393 hu a3 a4
   let p1:=nn (fun hu=>k682 p0 hu a5)
   let p2:=fun hu=>k175 p1 hu
   let p3:=nn (fun hu=>k91 a5 hu p2)
   let p4:=fun hu=>k253 hu p3
   let p5:=nn (fun hu=>k54 a0 p4 hu)
   let p6:=fun hu=>k111 hu p5
   let p7:=fun hu=>k335 p1 hu
   let p8:=fun hu=>k209 p1 hu
   let p9:=nn (fun hu=>k482 p3 hu a0 a3)
   let p10:=fun hu=>k262 p9 hu
   let p11:=fun hu=>k490 a4 p6 hu p7 p8 p4 p2 p10 a1
   k69 p11 a2 p10
  have k729:c 51 ≠ 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k722 hu a0 a1 a2
   let p1:=nn (fun hu=>k715 p0 hu a0 a1 a2)
   let p2:=fun hu=>k368 hu p1
   let p3:=fun hu=>k727 hu a0 a1 a2
   let p4:=fun hu=>k719 hu p3 a0 a1 a2
   let p5:=nn (fun hu=>k16 hu p2 p4)
   let p6:=fun hu=>k150 p5 hu
   let p7:=nn (fun hu=>k655 hu p3)
   let p8:=fun hu=>k137 p7 hu
   let p9:=nn (fun hu=>k31 p6 hu p8)
   let p10:=fun hu=>k288 p9 hu
   let p11:=nn (fun hu=>k97 hu p10 a1)
   let p12:=fun hu=>k185 hu p11
   let p13:=fun hu=>k166 p7 hu
   let p14:=nn (fun hu=>k9 p12 hu p13)
   let p15:=fun hu=>k279 p14 hu
   let p16:=fun hu=>k358 hu p11
   let p17:=fun hu=>k709 hu a2
   let p18:=nn (fun hu=>k36 p16 p17 hu)
   let p19:=fun hu=>k374 hu p18
   let p20:=nn (fun hu=>k12 hu p15 p19)
   let p21:=fun hu=>k257 p20 hu
   let p22:=fun hu=>k345 p7 hu
   let p23:=nn (fun hu=>k20 p21 hu p22)
   let p24:=fun hu=>k282 p23 hu
   let p25:=fun hu=>k125 p7 hu
   let p26:=nn (fun hu=>k687 hu a2)
   let p27:=nn (fun hu=>k718 hu p24 p25 p26)
   let p28:=fun hu=>k170 p5 hu
   let p29:=nn (fun hu=>k572 p1 hu)
   let p30:=nn (fun hu=>k512 p29 hu)
   let p31:=fun hu=>k134 hu p30
   let p32:=nn (fun hu=>k47 p28 hu p31)
   let p33:=nn (fun hu=>k726 hu a0 a1 a2)
   let p34:=fun hu=>k219 p33 hu
   let p35:=fun hu=>k143 hu p33
   let p36:=fun hu=>k65 p33 hu
   let p37:=nn (fun hu=>k728 hu p32 p34 p35 p36 a2)
   let p38:=fun hu=>k243 p37 hu
   let p39:=fun hu=>k335 p26 hu
   let p40:=nn (fun hu=>k60 p38 hu p39)
   let p41:=fun hu=>k211 p40 hu
   let p42:=fun hu=>k269 p7 hu
   let p43:=nn (fun hu=>k95 hu p41 p42)
   let p44:=fun hu=>k179 hu p43
   let p45:=fun hu=>k209 p26 hu
   let p46:=nn (fun hu=>k85 p44 hu p45)
   k160 p27 p46
  have k730:c 0 = 2 → c 8 ≠ 2 → c 5 ≠ 0 → c 50 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=nn (fun hu=>k9 a2 hu p0)
   let p2:=fun hu=>k279 p1 hu
   let p3:=nn (fun hu=>k12 hu p2 a1)
   let p4:=fun hu=>k257 p3 hu
   let p5:=fun hu=>k345 a0 hu
   let p6:=nn (fun hu=>k20 p4 hu p5)
   let p7:=fun hu=>k269 a0 hu
   let p8:=nn (fun hu=>k95 hu a3 p7)
   let p9:=fun hu=>k179 hu p8
   let p10:=fun hu=>k209 a4 hu
   let p11:=nn (fun hu=>k85 p9 hu p10)
   let p12:=fun hu=>k160 hu p11
   let p13:=fun hu=>k125 a0 hu
   let p14:=nn (fun hu=>k718 p12 hu p13 a4)
   k282 p6 p14
  have k731:c 31 = 0 → c 37 = 1 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 hu a1
   let p1:=fun hu=>k65 a1 hu
   let p2:=fun hu=>k393 hu p0 p1
   let p3:=nn (fun hu=>k682 p2 hu a3)
   let p4:=fun hu=>k175 p3 hu
   let p5:=nn (fun hu=>k410 a0 p0 hu p4)
   let p6:=fun hu=>k219 a1 hu
   let p7:=fun hu=>k176 hu a0
   let p8:=nn (fun hu=>k721 a1 p7 hu a3)
   let p9:=fun hu=>k231 p8 hu
   let p10:=nn (fun hu=>k729 hu a2 a3)
   let p11:=fun hu=>k226 hu p10
   let p12:=fun hu=>k382 hu p11
   let p13:=fun hu=>k49 p8 hu
   let p14:=fun hu=>k385 hu p9 p12 p13
   let p15:=nn (fun hu=>k530 p5 p6 p14 hu)
   let p16:=fun hu=>k117 hu p15
   let p17:=fun hu=>k709 hu a3
   let p18:=nn (fun hu=>k36 p16 p17 hu)
   let p19:=fun hu=>k374 hu p18
   let p20:=fun hu=>k148 p8 hu
   let p21:=nn (fun hu=>k97 hu p20 a2)
   let p22:=fun hu=>k185 hu p21
   let p23:=fun hu=>k243 a0 hu
   let p24:=fun hu=>k335 p3 hu
   let p25:=nn (fun hu=>k60 p23 hu p24)
   let p26:=fun hu=>k211 p25 hu
   let p27:=fun hu=>k730 hu p19 p22 p26 p3
   let p28:=nn (fun hu=>k655 p27 hu)
   let p29:=fun hu=>k191 p28 hu
   let p30:=fun hu=>k725 hu p29 a3
   let p31:=nn (fun hu=>k41 p7 hu p30)
   let p32:=fun hu=>k324 hu p31
   let p33:=fun hu=>k109 hu a0
   let p34:=fun hu=>k55 a0 hu
   let p35:=fun hu=>k417 hu p33 p29 p34 p24
   let p36:=nn (fun hu=>k4 hu p35 p2)
   let p37:=fun hu=>k246 p36 hu
   let p38:=fun hu=>k217 hu p10
   k402 p28 p32 p37 p38
  have k732:c 0 = 0 → c 25 ≠ 1 → c 27 ≠ 1 → c 16 ≠ 2 → c 52 ≠ 2 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k135 a0 hu
   let p1:=fun hu=>k628 a0 hu a5 a1
   let p2:=nn (fun hu=>k47 hu a2 p1)
   let p3:=fun hu=>k147 p2 hu
   let p4:=nn (fun hu=>k97 p3 hu a4)
   let p5:=fun hu=>k288 hu p4
   let p6:=fun hu=>k170 hu p2
   let p7:=fun hu=>k364 a0 hu
   let p8:=nn (fun hu=>k25 p7 hu a3)
   let p9:=fun hu=>k234 hu p8
   let p10:=nn (fun hu=>k16 p6 p9 hu)
   let p11:=fun hu=>k152 p10 hu
   k31 p0 p5 p11
  have k733:c 37 = 1 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k731 hu a0 a1 a2
   let p1:=fun hu=>k219 a0 hu
   let p2:=fun hu=>k143 hu a0
   let p3:=fun hu=>k65 a0 hu
   let p4:=fun hu=>k728 p0 hu p1 p2 p3 a2
   let p5:=nn (fun hu=>k721 a0 hu p4 a2)
   let p6:=fun hu=>k42 p5 hu
   let p7:=nn (fun hu=>k729 hu a1 a2)
   let p8:=fun hu=>k202 hu p7
   let p9:=fun hu=>k393 hu p2 p3
   let p10:=fun hu=>k732 hu p6 p4 p8 a1 p9
   let p11:=nn (fun hu=>k655 hu p10)
   let p12:=fun hu=>k221 p5 hu
   let p13:=nn (fun hu=>k682 p9 hu a2)
   let p14:=fun hu=>k335 p13 hu
   let p15:=nn (fun hu=>k724 p11 hu p12 p14)
   let p16:=fun hu=>k180 hu p15
   let p17:=fun hu=>k209 p13 hu
   let p18:=nn (fun hu=>k85 hu p16 p17)
   let p19:=nn (fun hu=>k720 p18 hu p10 a2)
   let p20:=fun hu=>k278 hu p19
   let p21:=fun hu=>k166 p11 hu
   let p22:=nn (fun hu=>k9 p20 hu p21)
   let p23:=fun hu=>k186 p22 hu
   let p24:=nn (fun hu=>k97 hu p23 a1)
   let p25:=fun hu=>k287 hu p24
   let p26:=fun hu=>k137 p11 hu
   let p27:=nn (fun hu=>k31 p25 hu p26)
   let p28:=fun hu=>k151 hu p27
   let p29:=fun hu=>k147 hu p24
   let p30:=nn (fun hu=>k47 p29 p4 hu)
   let p31:=fun hu=>k172 hu p30
   let p32:=nn (fun hu=>k16 hu p28 p31)
   let p33:=nn (fun hu=>k626 p7 hu p30)
   k233 p32 p33
  have k734:c 52 = 0 → c 0 = 2 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k358 hu a0
   let p1:=fun hu=>k709 hu a3
   let p2:=nn (fun hu=>k36 p0 p1 hu)
   let p3:=fun hu=>k374 hu p2
   let p4:=fun hu=>k185 hu a0
   let p5:=nn (fun hu=>k687 hu a3)
   let p6:=nn (fun hu=>k730 a1 p3 p4 hu p5)
   let p7:=fun hu=>k211 hu p6
   let p8:=fun hu=>k335 p5 hu
   let p9:=nn (fun hu=>k60 hu p7 p8)
   let p10:=fun hu=>k243 hu p9
   let p11:=fun hu=>k175 p5 hu
   let p12:=nn (fun hu=>k91 a3 hu p11)
   let p13:=fun hu=>k253 hu p12
   let p14:=nn (fun hu=>k54 p10 p13 hu)
   let p15:=fun hu=>k111 hu p14
   let p16:=nn (fun hu=>k729 hu a2 a3)
   let p17:=fun hu=>k348 hu p16
   let p18:=nn (fun hu=>k444 a1 hu p7 p10 p15 p17)
   let p19:=fun hu=>k336 p18 hu
   let p20:=nn (fun hu=>k659 p19 hu)
   let p21:=fun hu=>k157 p18 hu
   let p22:=fun hu=>k147 hu a0
   let p23:=nn (fun hu=>k478 p5 hu a3)
   let p24:=fun hu=>k286 p2 hu
   let p25:=fun hu=>k733 hu a2 a3
   let p26:=nn (fun hu=>k693 p24 hu p1 p25 a3)
   let p27:=fun hu=>k106 p26 hu
   let p28:=nn (fun hu=>k515 p23 hu p27)
   let p29:=nn (fun hu=>k512 p28 hu)
   let p30:=fun hu=>k134 hu p29
   let p31:=nn (fun hu=>k47 p22 hu p30)
   let p32:=fun hu=>k226 hu p16
   let p33:=fun hu=>k382 hu p32
   let p34:=fun hu=>k488 hu p21 p10 p31 p33
   let p35:=nn (fun hu=>k64 p34 p25 hu)
   k251 p20 p35
  have k735:c 0 ≠ 0 → c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k687 hu a2)
   let p1:=nn (fun hu=>k478 p0 hu a2)
   let p2:=nn (fun hu=>k655 hu a0)
   let p3:=fun hu=>k734 hu p2 a1 a2
   let p4:=nn (fun hu=>k97 p3 hu a1)
   let p5:=fun hu=>k186 hu p4
   let p6:=fun hu=>k166 p2 hu
   let p7:=nn (fun hu=>k9 hu p5 p6)
   let p8:=fun hu=>k278 p7 hu
   let p9:=fun hu=>k720 hu p8 a0 a2
   let p10:=fun hu=>k209 p0 hu
   let p11:=nn (fun hu=>k85 p9 hu p10)
   let p12:=fun hu=>k160 hu p11
   let p13:=fun hu=>k125 p2 hu
   let p14:=fun hu=>k271 hu p0
   let p15:=nn (fun hu=>k657 hu p14)
   let p16:=fun hu=>k35 hu p0
   let p17:=nn (fun hu=>k453 p12 p13 p15 p10 p16 hu)
   let p18:=fun hu=>k274 p17 hu
   let p19:=fun hu=>k709 hu a2
   let p20:=fun hu=>k733 hu a1 a2
   let p21:=nn (fun hu=>k693 p18 hu p19 p20 a2)
   let p22:=fun hu=>k106 p21 hu
   let p23:=nn (fun hu=>k515 p1 hu p22)
   let p24:=fun hu=>k230 hu p21
   let p25:=fun hu=>k148 hu p4
   let p26:=nn (fun hu=>k47 p24 p25 hu)
   let p27:=fun hu=>k134 p26 hu
   k512 p23 p27
  have k736:c 52 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k735 hu a0 a1)
   let p1:=fun hu=>k191 p0 hu
   let p2:=fun hu=>k725 hu p1 a1
   let p3:=fun hu=>k303 p0 hu
   let p4:=nn (fun hu=>k729 hu a0 a1)
   let p5:=fun hu=>k217 hu p4
   let p6:=nn (fun hu=>k17 p3 hu p5)
   let p7:=fun hu=>k350 p6 hu
   let p8:=fun hu=>k340 p0 hu
   let p9:=fun hu=>k704 hu p2 p7 p8
   let p10:=fun hu=>k700 hu a1
   let p11:=nn (fun hu=>k4 p9 hu p10)
   let p12:=fun hu=>k733 hu a0 a1
   let p13:=nn (fun hu=>k687 hu a1)
   let p14:=fun hu=>k175 p13 hu
   let p15:=nn (fun hu=>k91 a1 hu p14)
   let p16:=fun hu=>k253 hu p15
   let p17:=fun hu=>k335 p13 hu
   let p18:=nn (fun hu=>k417 p11 hu p1 p16 p17)
   let p19:=fun hu=>k126 hu p18
   let p20:=nn (fun hu=>k442 p11 p12 hu p19)
   let p21:=fun hu=>k301 p11 hu
   let p22:=fun hu=>k202 hu p4
   let p23:=nn (fun hu=>k732 p0 p21 hu p22 a0 p10)
   let p24:=fun hu=>k231 p23 hu
   let p25:=fun hu=>k226 hu p4
   let p26:=fun hu=>k382 hu p25
   let p27:=fun hu=>k364 p0 hu
   let p28:=fun hu=>k626 p4 p27 hu
   k446 p20 p24 p19 p26 p28
  have k737:c 0 = 0 → c 49 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=fun hu=>k725 hu p0 a1
   let p2:=nn (fun hu=>k736 hu a1)
   let p3:=fun hu=>k466 hu p2
   let p4:=fun hu=>k364 a0 hu
   let p5:=fun hu=>k135 a0 hu
   let p6:=nn (fun hu=>k687 hu a1)
   let p7:=nn (fun hu=>k478 p6 hu a1)
   let p8:=fun hu=>k256 hu p7
   let p9:=nn (fun hu=>k658 hu p8)
   let p10:=fun hu=>k370 p9 hu
   let p11:=nn (fun hu=>k685 p2 p3 hu p4 p5 p10)
   let p12:=nn (fun hu=>k707 p11 p3 hu)
   let p13:=fun hu=>k168 p12 hu
   let p14:=fun hu=>k340 a0 hu
   let p15:=fun hu=>k704 hu p1 p13 p14
   let p16:=fun hu=>k700 hu a1
   let p17:=nn (fun hu=>k4 p15 hu p16)
   let p18:=fun hu=>k709 hu a1
   let p19:=fun hu=>k360 hu p2
   let p20:=nn (fun hu=>k36 hu p18 p19)
   let p21:=fun hu=>k372 hu p20
   let p22:=fun hu=>k164 a0 hu
   let p23:=fun hu=>k187 hu p2
   let p24:=nn (fun hu=>k9 p22 hu p23)
   let p25:=fun hu=>k279 p24 hu
   let p26:=nn (fun hu=>k12 p21 p25 hu)
   let p27:=fun hu=>k190 p26 hu
   let p28:=fun hu=>k284 p20 hu
   let p29:=fun hu=>k398 hu p27 p28
   let p30:=nn (fun hu=>k656 hu p29)
   let p31:=fun hu=>k140 p30 hu
   let p32:=fun hu=>k117 p20 hu
   let p33:=nn (fun hu=>k693 hu p32 p18 p31 a1)
   let p34:=fun hu=>k101 hu p33
   let p35:=nn (fun hu=>k442 p17 p31 p34 hu)
   let p36:=fun hu=>k175 p6 hu
   let p37:=nn (fun hu=>k91 a1 hu p36)
   let p38:=fun hu=>k253 hu p37
   let p39:=fun hu=>k335 p6 hu
   let p40:=nn (fun hu=>k417 p17 hu p0 p38 p39)
   k126 p35 p40
  have k738:c 49 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k687 hu a0)
   let p1:=fun hu=>k175 p0 hu
   let p2:=nn (fun hu=>k91 a0 hu p1)
   let p3:=fun hu=>k253 hu p2
   let p4:=fun hu=>k737 hu a0
   let p5:=nn (fun hu=>k655 hu p4)
   let p6:=fun hu=>k709 hu a0
   let p7:=nn (fun hu=>k736 hu a0)
   let p8:=fun hu=>k360 hu p7
   let p9:=nn (fun hu=>k36 hu p6 p8)
   let p10:=fun hu=>k372 hu p9
   let p11:=fun hu=>k720 hu p10 p4 a0
   let p12:=fun hu=>k209 p0 hu
   let p13:=nn (fun hu=>k85 p11 hu p12)
   let p14:=fun hu=>k180 p13 hu
   let p15:=fun hu=>k335 p0 hu
   let p16:=nn (fun hu=>k724 p5 p14 hu p15)
   let p17:=fun hu=>k81 p16 hu
   let p18:=fun hu=>k35 hu p0
   let p19:=fun hu=>k160 hu p13
   let p20:=fun hu=>k125 p5 hu
   let p21:=nn (fun hu=>k718 p19 hu p20 p0)
   let p22:=fun hu=>k282 hu p21
   let p23:=nn (fun hu=>k423 p18 hu p10 p22 p19 p12 p8)
   let p24:=fun hu=>k305 p5 hu
   let p25:=nn (fun hu=>k433 hu p3 p17 p1 p4 p23 p24)
   let p26:=nn (fun hu=>k478 p0 hu a0)
   let p27:=fun hu=>k229 hu p26
   let p28:=fun hu=>k117 p9 hu
   let p29:=nn (fun hu=>k530 p25 hu p27 p28)
   let p30:=fun hu=>k271 hu p0
   let p31:=nn (fun hu=>k657 hu p30)
   let p32:=nn (fun hu=>k453 p19 p20 p31 p12 p18 hu)
   let p33:=fun hu=>k274 p32 hu
   k578 p29 p6 p33 p28
  have k739:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k175 hu a0
   let p1:=fun hu=>k93 hu a0
   k687 p0 p1
  have k740:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k84 a0 hu
   let p1:=fun hu=>k129 a0 hu
   let p2:=fun hu=>k478 hu p0 p1
   k687 p2 p1
  have k741:c 22 = 0 → False :=fun a0=>
   let p0:=fun hu=>k333 a0 hu
   let p1:=fun hu=>k35 a0 hu
   let p2:=fun hu=>k173 a0 hu
   let p3:=fun hu=>k674 hu p0 p1 p2
   k680 p3 p1 p2
  have k742:c 31 = 0 → False :=fun a0=>
   let p0:=fun hu=>k252 a0 hu
   k738 p0
  have k743:c 3 = 0 → False :=fun a0=>
   let p0:=fun hu=>k320 a0 hu
   k738 p0
  have k744:c 44 = 2 → c 8 ≠ 0 → c 47 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k190 hu a0
   let p1:=nn (fun hu=>k12 a1 hu p0)
   let p2:=fun hu=>k258 p1 hu
   let p3:=fun hu=>k329 hu a0
   let p4:=nn (fun hu=>k655 hu a3)
   let p5:=fun hu=>k269 p4 hu
   let p6:=fun hu=>k428 hu a3 p2 p3 p5
   let p7:=fun hu=>k274 a0 hu
   let p8:=fun hu=>k562 hu p3 p7
   let p9:=fun hu=>k430 hu a3 p2 p8 p3
   k85 p6 a2 p9
  have k745:c 44 ≠ 2 → c 21 ≠ 0 → c 37 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k140 hu a2
   let p1:=nn (fun hu=>k656 p0 hu)
   let p2:=fun hu=>k264 p1 hu
   let p3:=nn (fun hu=>k502 a0 p2 hu)
   let p4:=fun hu=>k189 hu p3
   let p5:=fun hu=>k743 hu
   let p6:=fun hu=>k397 hu p4 p5 a1 a3
   let p7:=fun hu=>k360 hu a3
   k401 a2 p4 p6 p7
  have k746:c 21 ≠ 0 → c 47 ≠ 1 → c 37 = 1 → c 52 = 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k745 hu a0 a2 a3)
   let p1:=nn (fun hu=>k744 p0 hu a1 a4)
   let p2:=fun hu=>k13 p1 hu
   let p3:=fun hu=>k743 hu
   let p4:=fun hu=>k397 hu p2 p3 a0 a3
   let p5:=fun hu=>k360 hu a3
   k401 a2 p2 p4 p5
  have k747:c 25 = 0 → c 35 ≠ 2 → c 37 = 1 → c 52 = 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k655 hu a4)
   let p1:=fun hu=>k221 a0 hu
   let p2:=nn (fun hu=>k724 p0 hu p1 a1)
   let p3:=fun hu=>k180 hu p2
   let p4:=nn (fun hu=>k746 hu p3 a2 a3 a4)
   let p5:=fun hu=>k497 hu p4
   let p6:=fun hu=>k496 hu p4
   let p7:=nn (fun hu=>k59 hu p5 p6)
   let p8:=fun hu=>k132 hu p7
   let p9:=fun hu=>k143 hu a2
   let p10:=fun hu=>k65 a2 hu
   let p11:=fun hu=>k393 hu p9 p10
   let p12:=fun hu=>k360 hu a3
   let p13:=fun hu=>k42 a0 hu
   let p14:=nn (fun hu=>k681 p4 hu p11 p12 p13)
   let p15:=fun hu=>k231 hu p14
   let p16:=fun hu=>k149 hu a3
   k47 p8 p15 p16
  have k748:c 35 ≠ 2 → c 37 = 1 → c 52 = 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k655 hu a3)
   let p1:=fun hu=>k747 hu a0 a1 a2 a3
   let p2:=fun hu=>k143 hu a1
   let p3:=fun hu=>k65 a1 hu
   let p4:=fun hu=>k393 hu p2 p3
   let p5:=nn (fun hu=>k738 hu)
   let p6:=fun hu=>k739 hu
   let p7:=fun hu=>k219 a1 hu
   let p8:=nn (fun hu=>k431 p1 p4 p5 hu p6 p3 p7)
   let p9:=fun hu=>k244 p8 hu
   let p10:=nn (fun hu=>k60 hu p9 a0)
   let p11:=fun hu=>k114 p10 hu
   let p12:=nn (fun hu=>k724 p0 hu p11 a0)
   let p13:=fun hu=>k180 hu p12
   let p14:=nn (fun hu=>k746 hu p13 a1 a2 a3)
   let p15:=fun hu=>k497 hu p14
   let p16:=fun hu=>k496 hu p14
   let p17:=nn (fun hu=>k59 hu p15 p16)
   let p18:=fun hu=>k132 hu p17
   let p19:=fun hu=>k360 hu a2
   let p20:=fun hu=>k177 hu p8
   let p21:=nn (fun hu=>k681 p14 hu p4 p19 p20)
   let p22:=fun hu=>k231 hu p21
   let p23:=fun hu=>k149 hu a2
   k47 p18 p22 p23
  have k749:c 37 = 1 → c 52 = 2 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k143 hu a0
   let p1:=fun hu=>k65 a0 hu
   let p2:=fun hu=>k393 hu p0 p1
   let p3:=fun hu=>k741 hu
   let p4:=nn (fun hu=>k748 hu a0 a1 a2)
   let p5:=fun hu=>k335 hu p4
   let p6:=nn (fun hu=>k34 p3 hu p5)
   let p7:=fun hu=>k208 p6 hu
   let p8:=nn (fun hu=>k746 hu p7 a0 a1 a2)
   let p9:=fun hu=>k33 p8 hu
   let p10:=fun hu=>k572 hu p9
   let p11:=nn (fun hu=>k382 p8 hu)
   let p12:=fun hu=>k62 hu p4
   let p13:=nn (fun hu=>k654 a1 p2 hu p10 p11 p12 p5)
   let p14:=fun hu=>k497 hu p8
   let p15:=fun hu=>k496 hu p8
   let p16:=nn (fun hu=>k59 hu p14 p15)
   k132 p13 p16
  have k750:c 21 = 0 → c 27 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k497 hu a0
   let p1:=fun hu=>k496 hu a0
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k132 hu p2
   let p4:=nn (fun hu=>k47 p3 hu a1)
   let p5:=fun hu=>k171 hu p4
   let p6:=nn (fun hu=>k382 a0 hu)
   let p7:=fun hu=>k369 hu p6
   let p8:=nn (fun hu=>k16 hu p5 p7)
   let p9:=nn (fun hu=>k655 hu a2)
   let p10:=fun hu=>k137 p9 hu
   let p11:=fun hu=>k139 p6 hu
   let p12:=nn (fun hu=>k660 hu p11)
   let p13:=fun hu=>k315 hu p12
   let p14:=fun hu=>k743 hu
   let p15:=fun hu=>k741 hu
   let p16:=fun hu=>k33 a0 hu
   let p17:=fun hu=>k194 a0 hu
   let p18:=fun hu=>k515 hu p16 p17
   let p19:=fun hu=>k519 hu p15 p18 p17
   let p20:=nn (fun hu=>k7 p14 hu p19)
   let p21:=fun hu=>k127 p20 hu
   let p22:=fun hu=>k231 p4 hu
   let p23:=nn (fun hu=>k668 p20 hu p22 p17)
   let p24:=fun hu=>k220 hu p23
   let p25:=fun hu=>k393 hu p21 p24
   let p26:=fun hu=>k621 hu p13 p25
   k653 a2 p8 p10 p26 p6
  have k751:c 35 = 1 → c 47 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=nn (fun hu=>k95 hu p0 a2)
   let p2:=fun hu=>k179 hu p1
   let p3:=fun hu=>k741 hu
   let p4:=fun hu=>k334 hu a0
   let p5:=nn (fun hu=>k34 p3 p4 hu)
   let p6:=fun hu=>k209 p5 hu
   k85 p2 a1 p6
  have k752:c 1 = 2 → c 25 ≠ 1 → c 35 ≠ 1 → c 21 ≠ 0 → c 51 ≠ 2 → c 27 ≠ 2 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k302 a0 hu
   let p1:=nn (fun hu=>k41 hu a1 p0)
   let p2:=fun hu=>k323 hu p1
   let p3:=fun hu=>k342 a6 hu
   let p4:=nn (fun hu=>k29 p2 hu p3)
   let p5:=fun hu=>k103 p4 hu
   let p6:=fun hu=>k248 a0 hu
   let p7:=nn (fun hu=>k50 hu p5 p6)
   let p8:=fun hu=>k349 hu p7
   let p9:=fun hu=>k305 a6 hu
   let p10:=nn (fun hu=>k17 p8 hu p9)
   let p11:=fun hu=>k337 a0 hu
   let p12:=nn (fun hu=>k659 hu p11)
   let p13:=fun hu=>k338 hu p12
   let p14:=fun hu=>k707 hu a4 p13
   let p15:=fun hu=>k366 a6 hu
   let p16:=nn (fun hu=>k698 hu p14 p15 a4 a5 a3)
   let p17:=fun hu=>k200 p16 hu
   let p18:=nn (fun hu=>k96 p17 hu a4)
   k216 p10 p18
  have k753:c 40 = 2 → c 47 ≠ 1 → c 52 = 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k101 a0 hu
   let p1:=fun hu=>k743 hu
   let p2:=fun hu=>k149 hu a2
   let p3:=fun hu=>k750 hu p2 a3
   let p4:=nn (fun hu=>k397 a0 hu p1 p3 a2)
   let p5:=fun hu=>k189 p4 hu
   let p6:=nn (fun hu=>k502 hu p0 p5)
   let p7:=fun hu=>k13 hu p4
   k744 p6 p7 a1 a3
  have k754:c 15 = 2 → c 40 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k743 hu
   let p1:=fun hu=>k128 hu a0
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k23 hu a0
   let p4:=fun hu=>k381 hu p3 a2 p1
   let p5:=nn (fun hu=>k69 p4 hu a1)
   k261 p2 p5
  have k755:c 47 ≠ 1 → c 52 = 2 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k655 hu a2)
   let p1:=fun hu=>k193 p0 hu
   let p2:=fun hu=>k269 p0 hu
   let p3:=fun hu=>k751 hu a0 p2
   let p4:=fun hu=>k742 hu
   let p5:=fun hu=>k753 hu a0 a1 a2
   let p6:=fun hu=>k749 hu a1 a2
   let p7:=fun hu=>k754 hu p5 p6
   let p8:=fun hu=>k443 hu p1 p3 p4 p7
   let p9:=fun hu=>k743 hu
   let p10:=fun hu=>k442 hu p6 p5 p9
   let p11:=nn (fun hu=>k4 p8 p10 hu)
   let p12:=fun hu=>k149 hu a1
   let p13:=fun hu=>k750 hu p12 a2
   let p14:=fun hu=>k466 hu a1
   let p15:=nn (fun hu=>k752 p11 hu p3 p13 p14 p12 p0)
   let p16:=fun hu=>k222 p15 hu
   let p17:=nn (fun hu=>k80 hu p16 p1)
   let p18:=fun hu=>k114 hu p17
   let p19:=fun hu=>k42 hu p15
   let p20:=nn (fun hu=>k458 p4 p19 hu p1 p3 p7 p10)
   let p21:=fun hu=>k245 p20 hu
   k60 p18 p3 p21
  have k756:c 52 = 2 → c 0 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k741 hu
   let p1:=nn (fun hu=>k738 hu)
   let p2:=nn (fun hu=>k755 hu a0 a1)
   let p3:=fun hu=>k180 p2 hu
   let p4:=nn (fun hu=>k655 hu a1)
   let p5:=fun hu=>k269 p4 hu
   let p6:=nn (fun hu=>k95 hu p3 p5)
   let p7:=fun hu=>k210 hu p6
   let p8:=fun hu=>k208 hu p2
   let p9:=nn (fun hu=>k34 p0 p8 hu)
   let p10:=fun hu=>k335 p9 hu
   let p11:=nn (fun hu=>k60 p7 hu p10)
   let p12:=fun hu=>k244 hu p11
   let p13:=nn (fun hu=>k724 p4 p3 hu p10)
   let p14:=fun hu=>k81 p13 hu
   let p15:=fun hu=>k739 hu
   let p16:=fun hu=>k305 p4 hu
   let p17:=fun hu=>k432 p1 p12 p14 p15 a1 hu p16
   let p18:=fun hu=>k160 hu p2
   let p19:=fun hu=>k125 p4 hu
   let p20:=nn (fun hu=>k718 p18 hu p19 p9)
   let p21:=fun hu=>k282 hu p20
   let p22:=fun hu=>k345 p4 hu
   let p23:=nn (fun hu=>k20 hu p21 p22)
   let p24:=fun hu=>k257 hu p23
   let p25:=fun hu=>k86 p2 hu
   let p26:=fun hu=>k360 hu a0
   k423 p0 p17 p24 p21 p18 p25 p26
  have k757:c 40 = 1 → c 27 ≠ 1 → c 23 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k743 hu
   let p1:=fun hu=>k261 hu a0
   let p2:=nn (fun hu=>k7 p0 p1 hu)
   let p3:=fun hu=>k741 hu
   let p4:=nn (fun hu=>k578 a0 a2 a3 hu)
   let p5:=fun hu=>k106 p4 hu
   let p6:=nn (fun hu=>k519 p2 p3 hu p5)
   let p7:=fun hu=>k230 hu p4
   let p8:=nn (fun hu=>k47 p7 a1 hu)
   let p9:=fun hu=>k134 p8 hu
   let p10:=fun hu=>k512 hu p9
   k515 p6 p10 p5
  have k758:c 47 = 1 → c 0 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k738 hu)
   let p1:=nn (fun hu=>k655 hu a1)
   let p2:=fun hu=>k180 a0 hu
   let p3:=fun hu=>k741 hu
   let p4:=fun hu=>k208 hu a0
   let p5:=nn (fun hu=>k34 p3 p4 hu)
   let p6:=fun hu=>k335 p5 hu
   let p7:=nn (fun hu=>k724 p1 p2 hu p6)
   let p8:=fun hu=>k221 hu p7
   let p9:=fun hu=>k114 hu p7
   let p10:=nn (fun hu=>k60 p9 hu p6)
   let p11:=fun hu=>k244 hu p10
   let p12:=fun hu=>k81 p7 hu
   let p13:=fun hu=>k739 hu
   let p14:=fun hu=>k305 p1 hu
   let p15:=fun hu=>k432 p0 p11 p12 p13 a1 hu p14
   let p16:=fun hu=>k160 hu a0
   let p17:=fun hu=>k125 p1 hu
   let p18:=fun hu=>k271 hu p5
   let p19:=nn (fun hu=>k657 hu p18)
   let p20:=fun hu=>k86 a0 hu
   let p21:=nn (fun hu=>k453 p16 p17 p19 p20 p3 hu)
   let p22:=fun hu=>k274 p21 hu
   let p23:=nn (fun hu=>k87 hu p15 p22)
   let p24:=fun hu=>k99 hu p23
   let p25:=fun hu=>k190 hu p21
   let p26:=nn (fun hu=>k730 p1 p25 hu p2 p5)
   let p27:=fun hu=>k185 p26 hu
   let p28:=fun hu=>k756 hu a1
   let p29:=nn (fun hu=>k97 p27 hu p28)
   let p30:=fun hu=>k148 hu p29
   let p31:=nn (fun hu=>k718 p16 hu p17 p5)
   let p32:=fun hu=>k282 hu p31
   let p33:=fun hu=>k345 p1 hu
   let p34:=nn (fun hu=>k20 hu p32 p33)
   let p35:=fun hu=>k257 hu p34
   let p36:=nn (fun hu=>k12 p35 hu p25)
   let p37:=fun hu=>k373 p36 hu
   let p38:=fun hu=>k757 hu p30 p37 p22
   let p39:=nn (fun hu=>k69 p24 p38 hu)
   let p40:=fun hu=>k262 hu p39
   let p41:=nn (fun hu=>k415 p0 p8 p40 p11 hu)
   let p42:=fun hu=>k743 hu
   let p43:=nn (fun hu=>k7 p42 hu p40)
   let p44:=fun hu=>k127 p43 hu
   let p45:=fun hu=>k220 hu p39
   k393 p41 p44 p45
  have k759:c 27 = 2 → c 9 ≠ 1 → c 1 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k172 hu a0
   let p1:=nn (fun hu=>k16 hu a1 p0)
   let p2:=nn (fun hu=>k655 hu a3)
   let p3:=fun hu=>k137 p2 hu
   let p4:=fun hu=>k367 p1 hu
   let p5:=fun hu=>k134 a0 hu
   let p6:=fun hu=>k512 hu p5
   let p7:=fun hu=>k572 hu p6
   let p8:=nn (fun hu=>k66 p4 p7 hu)
   let p9:=nn (fun hu=>k653 a3 p1 p3 hu p8)
   let p10:=fun hu=>k139 p8 hu
   let p11:=nn (fun hu=>k660 hu p10)
   let p12:=fun hu=>k315 hu p11
   k621 p9 p12 a2
  have k760:c 52 = 0 → c 40 = 2 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k147 hu a0
   let p1:=fun hu=>k287 hu a0
   let p2:=nn (fun hu=>k655 hu a2)
   let p3:=fun hu=>k137 p2 hu
   let p4:=nn (fun hu=>k31 p1 hu p3)
   let p5:=fun hu=>k151 hu p4
   let p6:=fun hu=>k743 hu
   let p7:=fun hu=>k262 hu a1
   let p8:=nn (fun hu=>k7 p6 hu p7)
   let p9:=fun hu=>k127 p8 hu
   let p10:=fun hu=>k220 hu a1
   let p11:=fun hu=>k393 hu p9 p10
   let p12:=fun hu=>k759 hu p5 p11 a2
   let p13:=nn (fun hu=>k47 p0 hu p12)
   let p14:=fun hu=>k231 p13 hu
   let p15:=fun hu=>k311 a1 hu
   let p16:=fun hu=>k294 p8 hu
   let p17:=nn (fun hu=>k394 p14 p15 p16 hu p12)
   k750 p17 p12 a2
  have k761:c 40 = 2 → c 0 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k760 hu a0 a1
   let p1:=fun hu=>k756 hu a1
   let p2:=nn (fun hu=>k97 p0 hu p1)
   let p3:=fun hu=>k186 hu p2
   let p4:=nn (fun hu=>k655 hu a1)
   let p5:=fun hu=>k166 p4 hu
   let p6:=nn (fun hu=>k9 hu p3 p5)
   let p7:=fun hu=>k278 p6 hu
   let p8:=fun hu=>k758 hu a1
   let p9:=fun hu=>k744 hu p7 p8 a1
   let p10:=fun hu=>k101 a0 hu
   let p11:=fun hu=>k608 hu p7 p3 p1 p10
   k502 p9 p10 p11
  have k762:c 48 ≠ 2 → c 44 ≠ 2 → c 8 ≠ 0 → c 5 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k502 a1 a0 hu)
   k608 p0 a2 a3 a4 a0
  have k763:c 45 ≠ 1 → c 48 = 2 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k655 hu a2)
   let p1:=fun hu=>k193 p0 hu
   let p2:=nn (fun hu=>k80 hu a0 p1)
   let p3:=fun hu=>k114 hu p2
   let p4:=fun hu=>k758 hu a2
   let p5:=fun hu=>k269 p0 hu
   let p6:=fun hu=>k751 hu p4 p5
   let p7:=nn (fun hu=>k738 hu)
   let p8:=fun hu=>k550 hu p6 p7 a1 a0
   k60 p3 p6 p8
  have k764:c 52 = 1 → c 0 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k288 hu a0
   let p1:=nn (fun hu=>k655 hu a1)
   let p2:=fun hu=>k137 p1 hu
   let p3:=nn (fun hu=>k31 hu p0 p2)
   let p4:=fun hu=>k150 hu p3
   let p5:=fun hu=>k186 hu a0
   let p6:=fun hu=>k166 p1 hu
   let p7:=nn (fun hu=>k9 hu p5 p6)
   let p8:=fun hu=>k278 p7 hu
   let p9:=fun hu=>k758 hu a1
   let p10:=fun hu=>k744 hu p8 p9 a1
   let p11:=fun hu=>k98 a0 hu
   let p12:=nn (fun hu=>k762 hu p10 p8 p5 p11)
   let p13:=nn (fun hu=>k763 hu p12 a1)
   let p14:=fun hu=>k222 hu p13
   let p15:=fun hu=>k193 p1 hu
   let p16:=fun hu=>k269 p1 hu
   let p17:=fun hu=>k751 hu p9 p16
   let p18:=fun hu=>k742 hu
   let p19:=fun hu=>k761 hu a1
   let p20:=fun hu=>k264 hu p12
   let p21:=nn (fun hu=>k656 hu p20)
   let p22:=fun hu=>k140 p21 hu
   let p23:=fun hu=>k754 hu p19 p22
   let p24:=fun hu=>k443 hu p15 p17 p18 p23
   let p25:=fun hu=>k743 hu
   let p26:=fun hu=>k442 hu p22 p19 p25
   let p27:=nn (fun hu=>k4 p24 p26 hu)
   let p28:=fun hu=>k302 p27 hu
   let p29:=nn (fun hu=>k41 hu p14 p28)
   let p30:=fun hu=>k323 hu p29
   let p31:=fun hu=>k342 p1 hu
   let p32:=nn (fun hu=>k29 p30 hu p31)
   let p33:=fun hu=>k103 p32 hu
   let p34:=nn (fun hu=>k444 p1 p26 p17 p18 p23 hu)
   let p35:=fun hu=>k169 p34 hu
   let p36:=nn (fun hu=>k50 hu p33 p35)
   let p37:=fun hu=>k349 hu p36
   let p38:=fun hu=>k305 p1 hu
   let p39:=nn (fun hu=>k17 p37 hu p38)
   let p40:=fun hu=>k216 p39 hu
   let p41:=fun hu=>k348 p34 hu
   let p42:=nn (fun hu=>k96 hu p40 p41)
   let p43:=fun hu=>k200 hu p42
   let p44:=fun hu=>k366 p1 hu
   let p45:=nn (fun hu=>k25 p43 hu p44)
   let p46:=fun hu=>k234 hu p45
   let p47:=fun hu=>k224 hu p42
   let p48:=fun hu=>k19 hu p34
   let p49:=fun hu=>k707 hu p41 p48
   let p50:=nn (fun hu=>k66 p47 p49 hu)
   let p51:=fun hu=>k369 hu p50
   k16 p4 p46 p51
  have k765:c 48 = 2 → c 0 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k743 hu
   let p1:=fun hu=>k101 hu a0
   let p2:=fun hu=>k764 hu a1
   let p3:=fun hu=>k756 hu a1
   let p4:=nn (fun hu=>k97 hu p2 p3)
   let p5:=fun hu=>k358 hu p4
   let p6:=fun hu=>k286 hu a0
   let p7:=nn (fun hu=>k36 p5 hu p6)
   let p8:=fun hu=>k118 p7 hu
   let p9:=fun hu=>k740 hu
   let p10:=nn (fun hu=>k763 hu a0 a1)
   let p11:=fun hu=>k222 hu p10
   let p12:=fun hu=>k82 p10 hu
   let p13:=fun hu=>k115 hu p10
   let p14:=fun hu=>k742 hu
   let p15:=fun hu=>k264 hu a0
   let p16:=nn (fun hu=>k656 hu p15)
   let p17:=fun hu=>k140 p16 hu
   let p18:=fun hu=>k754 hu p1 p17
   let p19:=fun hu=>k443 hu p12 p13 p14 p18
   let p20:=fun hu=>k442 hu p17 p1 p0
   let p21:=nn (fun hu=>k4 p19 p20 hu)
   let p22:=fun hu=>k302 p21 hu
   let p23:=nn (fun hu=>k41 hu p11 p22)
   let p24:=fun hu=>k323 hu p23
   let p25:=nn (fun hu=>k655 hu a1)
   let p26:=fun hu=>k342 p25 hu
   let p27:=nn (fun hu=>k29 p24 hu p26)
   let p28:=fun hu=>k103 p27 hu
   let p29:=nn (fun hu=>k444 p25 p20 p13 p14 p18 hu)
   let p30:=fun hu=>k169 p29 hu
   let p31:=nn (fun hu=>k50 hu p28 p30)
   let p32:=fun hu=>k349 hu p31
   let p33:=fun hu=>k305 p25 hu
   let p34:=nn (fun hu=>k17 p32 hu p33)
   let p35:=fun hu=>k216 p34 hu
   let p36:=fun hu=>k348 p29 hu
   let p37:=nn (fun hu=>k96 hu p35 p36)
   let p38:=fun hu=>k224 hu p37
   let p39:=fun hu=>k19 hu p29
   let p40:=fun hu=>k707 hu p36 p39
   let p41:=nn (fun hu=>k66 p38 p40 hu)
   let p42:=fun hu=>k357 hu p41
   let p43:=nn (fun hu=>k551 p7 p9 p42 hu p3)
   let p44:=fun hu=>k106 p43 hu
   let p45:=fun hu=>k668 hu p1 p8 p44
   let p46:=fun hu=>k741 hu
   let p47:=fun hu=>k708 p42 p3 p7 hu
   let p48:=fun hu=>k519 hu p46 p47 p44
   k7 p0 p45 p48
  have k766:c 23 = 1 → c 21 ≠ 2 → c 3 = 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k740 hu
   let p1:=nn (fun hu=>k551 a0 p0 a1 hu a3)
   let p2:=fun hu=>k741 hu
   let p3:=fun hu=>k708 a1 a3 a0 hu
   let p4:=nn (fun hu=>k519 a2 p2 p3 hu)
   k106 p1 p4
  have k767:c 21 ≠ 2 → c 40 = 1 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k743 hu
   let p1:=fun hu=>k261 hu a1
   let p2:=nn (fun hu=>k7 p0 p1 hu)
   let p3:=fun hu=>k741 hu
   let p4:=fun hu=>k756 hu a2
   let p5:=fun hu=>k766 hu a0 p2 p4
   let p6:=fun hu=>k765 hu a2
   let p7:=nn (fun hu=>k578 a1 p5 p6 hu)
   let p8:=fun hu=>k106 p7 hu
   let p9:=fun hu=>k515 hu a0 p8
   k519 p2 p3 p9 p8
  have k768:c 40 = 1 → c 0 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k655 hu a1)
   let p1:=fun hu=>k193 p0 hu
   let p2:=fun hu=>k758 hu a1
   let p3:=fun hu=>k269 p0 hu
   let p4:=fun hu=>k751 hu p2 p3
   let p5:=fun hu=>k742 hu
   let p6:=fun hu=>k71 a0 hu
   let p7:=fun hu=>k219 hu a0
   let p8:=fun hu=>k754 hu p6 p7
   let p9:=fun hu=>k443 hu p1 p4 p5 p8
   let p10:=fun hu=>k743 hu
   let p11:=fun hu=>k442 hu p7 p6 p10
   let p12:=nn (fun hu=>k4 p9 p11 hu)
   let p13:=nn (fun hu=>k767 hu a0 a1)
   let p14:=fun hu=>k33 hu p13
   let p15:=nn (fun hu=>k444 p0 p11 p4 p5 p8 hu)
   let p16:=fun hu=>k348 p15 hu
   let p17:=nn (fun hu=>k512 p13 hu)
   let p18:=fun hu=>k134 hu p17
   let p19:=nn (fun hu=>k752 p12 hu p4 p14 p16 p18 p0)
   let p20:=fun hu=>k222 p19 hu
   let p21:=nn (fun hu=>k80 hu p20 p1)
   let p22:=fun hu=>k114 hu p21
   let p23:=fun hu=>k42 hu p19
   let p24:=nn (fun hu=>k458 p5 p23 hu p1 p4 p8 p11)
   let p25:=fun hu=>k245 p24 hu
   k60 p22 p4 p25
  have k769:c 0 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k768 hu a0
   let p1:=fun hu=>k761 hu a0
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=fun hu=>k309 p2 hu
   let p4:=fun hu=>k764 hu a0
   let p5:=fun hu=>k756 hu a0
   let p6:=nn (fun hu=>k97 hu p4 p5)
   let p7:=fun hu=>k147 hu p6
   let p8:=fun hu=>k287 hu p6
   let p9:=nn (fun hu=>k655 hu a0)
   let p10:=fun hu=>k137 p9 hu
   let p11:=nn (fun hu=>k31 p8 hu p10)
   let p12:=fun hu=>k151 hu p11
   let p13:=fun hu=>k218 hu p2
   let p14:=fun hu=>k765 hu a0
   let p15:=fun hu=>k565 hu p0 p14
   let p16:=nn (fun hu=>k64 p13 hu p15)
   let p17:=fun hu=>k143 hu p16
   let p18:=fun hu=>k393 hu p17 p15
   let p19:=fun hu=>k759 hu p12 p18 a0
   let p20:=nn (fun hu=>k47 p7 hu p19)
   let p21:=fun hu=>k231 p20 hu
   let p22:=fun hu=>k185 hu p6
   let p23:=fun hu=>k166 p9 hu
   let p24:=nn (fun hu=>k9 p22 hu p23)
   let p25:=fun hu=>k279 p24 hu
   let p26:=nn (fun hu=>k401 p16 p25 p1 hu)
   let p27:=fun hu=>k119 p26 hu
   k72 p3 p21 p27
  have k770:c 17 = 0 → False :=fun a0=>
   let p0:=fun hu=>k123 hu a0
   k769 p0
  have k771:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k135 hu a0
   k769 p0
  have k772:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k164 hu a0
   k769 p0
  have k773:c 45 = 0 → False :=fun a0=>
   let p0:=fun hu=>k191 hu a0
   k769 p0
  have k774:c 11 = 0 → False :=fun a0=>
   let p0:=fun hu=>k303 hu a0
   k769 p0
  have k775:c 19 = 0 → False :=fun a0=>
   let p0:=fun hu=>k340 hu a0
   k769 p0
  have k776:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k343 hu a0
   k769 p0
  have k777:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k364 hu a0
   k769 p0
  have k778:c 1 ≠ 2 → c 25 = 1 → c 25 ≠ 2 → c 40 ≠ 1 → c 21 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k741 hu
   let p1:=nn (fun hu=>k769 hu)
   let p2:=fun hu=>k324 hu a1
   let p3:=fun hu=>k301 hu a1
   let p4:=nn (fun hu=>k4 hu p3 a0)
   let p5:=fun hu=>k246 p4 hu
   let p6:=nn (fun hu=>k402 p1 p2 p5 hu)
   let p7:=fun hu=>k217 p6 hu
   let p8:=fun hu=>k775 hu
   let p9:=nn (fun hu=>k704 p4 a2 hu p8)
   let p10:=fun hu=>k168 hu p9
   let p11:=fun hu=>k707 hu p7 p10
   let p12:=fun hu=>k357 a4 hu
   let p13:=nn (fun hu=>k66 hu p11 p12)
   let p14:=fun hu=>k777 hu
   let p15:=nn (fun hu=>k493 p13 hu p14 p7)
   let p16:=fun hu=>k171 p15 hu
   let p17:=nn (fun hu=>k512 a4 hu)
   let p18:=fun hu=>k134 hu p17
   let p19:=nn (fun hu=>k47 hu p16 p18)
   let p20:=fun hu=>k147 p19 hu
   let p21:=fun hu=>k771 hu
   let p22:=fun hu=>k33 hu a4
   let p23:=fun hu=>k685 hu p7 p11 p14 p21 p22
   let p24:=nn (fun hu=>k97 p20 hu p23)
   let p25:=fun hu=>k772 hu
   let p26:=fun hu=>k42 hu a1
   let p27:=nn (fun hu=>k738 hu)
   let p28:=fun hu=>k177 a1 hu
   let p29:=fun hu=>k739 hu
   let p30:=nn (fun hu=>k431 p26 a0 p27 p28 p29 hu a3)
   let p31:=nn (fun hu=>k565 p30 a3 hu)
   let p32:=fun hu=>k286 hu p31
   let p33:=nn (fun hu=>k640 p24 hu p25 p32)
   let p34:=fun hu=>k13 hu p33
   let p35:=fun hu=>k274 hu p31
   let p36:=fun hu=>k90 hu p31
   let p37:=fun hu=>k688 p1 p24 p34 p32 p35 p36 hu
   let p38:=nn (fun hu=>k34 p0 hu p37)
   let p39:=fun hu=>k776 hu
   let p40:=fun hu=>k770 hu
   let p41:=nn (fun hu=>k637 p33 hu p39 p40 p35)
   k208 p38 p41
  have k779:c 1 = 2 → c 48 ≠ 0 → c 21 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k741 hu
   let p1:=fun hu=>k743 hu
   let p2:=fun hu=>k421 hu p1 a0
   let p3:=fun hu=>k774 hu
   let p4:=fun hu=>k639 hu p3 a0
   let p5:=nn (fun hu=>k769 hu)
   let p6:=fun hu=>k638 hu p5 a0
   let p7:=fun hu=>k777 hu
   let p8:=nn (fun hu=>k512 a2 hu)
   let p9:=fun hu=>k134 hu p8
   let p10:=fun hu=>k33 hu a2
   let p11:=nn (fun hu=>k695 hu p4 p6 p7 p9 p10)
   let p12:=fun hu=>k171 p11 hu
   let p13:=nn (fun hu=>k47 hu p12 p9)
   let p14:=fun hu=>k147 p13 hu
   let p15:=fun hu=>k771 hu
   let p16:=fun hu=>k685 hu p4 p6 p7 p15 p10
   let p17:=nn (fun hu=>k97 p14 hu p16)
   let p18:=fun hu=>k772 hu
   let p19:=nn (fun hu=>k87 a1 p2 hu)
   let p20:=fun hu=>k286 hu p19
   let p21:=nn (fun hu=>k640 p17 hu p18 p20)
   let p22:=fun hu=>k13 hu p21
   let p23:=fun hu=>k258 p21 hu
   let p24:=fun hu=>k274 hu p19
   let p25:=nn (fun hu=>k641 p5 p9 p16 hu p20 p24 a0 p10)
   let p26:=fun hu=>k181 hu p25
   let p27:=nn (fun hu=>k423 p0 p2 p22 p23 hu p26 p20)
   let p28:=fun hu=>k776 hu
   let p29:=fun hu=>k770 hu
   let p30:=nn (fun hu=>k637 p21 hu p28 p29 p24)
   k160 p27 p30
  have k780:c 27 ≠ 1 → c 52 ≠ 2 → c 51 ≠ 2 → c 25 ≠ 1 → c 1 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k769 hu)
   let p1:=nn (fun hu=>k627 hu a2 p0 a4 a3)
   let p2:=nn (fun hu=>k732 p0 a3 a0 hu a1 a4)
   let p3:=fun hu=>k26 hu p2
   let p4:=nn (fun hu=>k47 hu a0 a5)
   let p5:=fun hu=>k170 hu p4
   k623 p1 a2 p3 p5
  have k781:c 52 ≠ 2 → c 51 ≠ 2 → c 23 ≠ 1 → c 25 ≠ 1 → c 1 ≠ 2 → c 41 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k780 hu a0 a1 a3 a4 a6)
   let p1:=fun hu=>k148 p0 hu
   let p2:=nn (fun hu=>k97 hu p1 a0)
   let p3:=fun hu=>k358 hu p2
   let p4:=fun hu=>k231 p0 hu
   let p5:=nn (fun hu=>k72 a5 p4 hu)
   let p6:=fun hu=>k119 hu p5
   k36 p3 a2 p6
  have k782:c 52 = 2 → c 37 = 1 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k772 hu
   let p1:=fun hu=>k187 hu a0
   let p2:=nn (fun hu=>k9 p0 hu p1)
   let p3:=fun hu=>k360 hu a0
   let p4:=nn (fun hu=>k401 a1 hu a2 p3)
   k279 p2 p4
  have k783:c 52 ≠ 2 → c 23 ≠ 1 → c 27 ≠ 2 → c 25 ≠ 1 → c 1 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k769 hu)
   let p1:=nn (fun hu=>k781 a0 hu a1 a3 a4 a5 a2)
   let p2:=fun hu=>k202 hu p1
   let p3:=nn (fun hu=>k732 p0 a3 hu p2 a0 a4)
   let p4:=fun hu=>k148 p3 hu
   let p5:=nn (fun hu=>k97 hu p4 a0)
   let p6:=fun hu=>k358 hu p5
   let p7:=fun hu=>k231 p3 hu
   let p8:=nn (fun hu=>k72 a5 p7 hu)
   let p9:=fun hu=>k119 hu p8
   k36 p6 a1 p9
  have k784:c 25 ≠ 2 → c 40 ≠ 1 → c 40 ≠ 2 → c 21 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k69 hu a1 a2)
   let p1:=fun hu=>k99 p0 hu
   let p2:=fun hu=>k779 hu p1 a3
   let p3:=fun hu=>k778 p2 hu a0 a1 a3
   let p4:=nn (fun hu=>k41 hu p3 a0)
   let p5:=fun hu=>k300 hu p4
   let p6:=nn (fun hu=>k4 p5 hu p2)
   let p7:=fun hu=>k260 hu p0
   let p8:=nn (fun hu=>k442 p6 hu a2 p7)
   let p9:=fun hu=>k782 hu p8 a2
   let p10:=nn (fun hu=>k512 a3 hu)
   let p11:=fun hu=>k134 hu p10
   let p12:=fun hu=>k309 p0 hu
   let p13:=nn (fun hu=>k783 p9 hu p11 p3 p2 p12)
   let p14:=fun hu=>k373 hu p13
   let p15:=fun hu=>k39 p13 hu
   k401 p8 p14 a2 p15
  have k785:c 37 ≠ 1 → c 35 ≠ 1 → c 25 = 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k742 hu
   let p1:=fun hu=>k43 hu a2
   let p2:=fun hu=>k178 a2 hu
   let p3:=fun hu=>k223 a2 hu
   let p4:=fun hu=>k754 hu a3 a0
   let p5:=fun hu=>k743 hu
   let p6:=fun hu=>k442 hu a0 a3 p5
   k458 p0 p1 p2 p3 a1 p4 p6
  have k786:c 37 = 1 → c 25 ≠ 1 → c 1 ≠ 2 → c 41 ≠ 0 → c 48 ≠ 0 → c 40 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k782 hu a0 a5
   let p1:=nn (fun hu=>k783 p0 hu a6 a1 a2 a3)
   let p2:=fun hu=>k373 hu p1
   let p3:=fun hu=>k39 p1 hu
   k401 a0 p2 a5 p3
  have k787:c 40 ≠ 1 → c 40 ≠ 2 → c 21 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k742 hu
   let p1:=nn (fun hu=>k784 hu a0 a1 a2)
   let p2:=fun hu=>k43 hu p1
   let p3:=fun hu=>k178 p1 hu
   let p4:=fun hu=>k223 p1 hu
   let p5:=fun hu=>k773 hu
   let p6:=nn (fun hu=>k80 p5 hu p4)
   let p7:=fun hu=>k115 hu p6
   let p8:=nn (fun hu=>k69 hu a0 a1)
   let p9:=fun hu=>k218 hu p8
   let p10:=fun hu=>k44 hu p1
   let p11:=fun hu=>k99 p8 hu
   let p12:=fun hu=>k779 hu p11 a2
   let p13:=fun hu=>k309 p8 hu
   let p14:=nn (fun hu=>k512 a2 hu)
   let p15:=fun hu=>k134 hu p14
   let p16:=fun hu=>k786 hu p10 p12 p13 p11 a1 p15
   let p17:=nn (fun hu=>k64 p9 p16 hu)
   let p18:=fun hu=>k144 hu p17
   let p19:=fun hu=>k260 hu p8
   let p20:=fun hu=>k442 hu p16 a1 p19
   k458 p0 p2 p3 p4 p7 p18 p20
  have k788:c 25 = 2 → c 37 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k785 a1 hu a0 a2)
   let p1:=fun hu=>k773 hu
   let p2:=fun hu=>k223 a0 hu
   let p3:=nn (fun hu=>k80 p1 hu p2)
   k115 p0 p3
  have k789:c 1 = 2 → c 40 = 1 → c 21 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k774 hu
   let p1:=fun hu=>k639 hu p0 a0
   let p2:=nn (fun hu=>k768 a1 hu)
   let p3:=fun hu=>k638 hu p2 a0
   let p4:=fun hu=>k777 hu
   let p5:=nn (fun hu=>k512 a2 hu)
   let p6:=fun hu=>k134 hu p5
   let p7:=fun hu=>k33 hu a2
   let p8:=nn (fun hu=>k695 hu p1 p3 p4 p6 p7)
   let p9:=fun hu=>k171 p8 hu
   let p10:=nn (fun hu=>k47 hu p9 p6)
   let p11:=fun hu=>k147 p10 hu
   let p12:=nn (fun hu=>k779 a0 hu a2)
   let p13:=fun hu=>k89 p12 hu
   let p14:=nn (fun hu=>k757 a1 p9 hu p13)
   let p15:=fun hu=>k359 p14 hu
   let p16:=fun hu=>k771 hu
   let p17:=fun hu=>k685 hu p1 p3 p4 p16 p7
   k97 p11 p15 p17
  have k790:c 40 ≠ 2 → c 21 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k741 hu
   let p1:=nn (fun hu=>k769 hu)
   let p2:=nn (fun hu=>k787 hu a0 a1)
   let p3:=fun hu=>k219 hu p2
   let p4:=fun hu=>k743 hu
   let p5:=fun hu=>k442 hu p3 a0 p4
   let p6:=fun hu=>k789 hu p2 a1
   let p7:=nn (fun hu=>k4 hu p5 p6)
   let p8:=fun hu=>k788 hu p3 a0
   let p9:=fun hu=>k775 hu
   let p10:=nn (fun hu=>k704 p7 p8 hu p9)
   let p11:=fun hu=>k103 hu p10
   let p12:=fun hu=>k246 p7 hu
   let p13:=nn (fun hu=>k402 p1 p11 p12 hu)
   let p14:=fun hu=>k217 p13 hu
   let p15:=fun hu=>k168 hu p10
   let p16:=fun hu=>k707 hu p14 p15
   let p17:=fun hu=>k357 a1 hu
   let p18:=nn (fun hu=>k66 hu p16 p17)
   let p19:=fun hu=>k777 hu
   let p20:=nn (fun hu=>k493 p18 hu p19 p14)
   let p21:=fun hu=>k171 p20 hu
   let p22:=nn (fun hu=>k512 a1 hu)
   let p23:=fun hu=>k134 hu p22
   let p24:=nn (fun hu=>k47 hu p21 p23)
   let p25:=fun hu=>k147 p24 hu
   let p26:=fun hu=>k771 hu
   let p27:=fun hu=>k33 hu a1
   let p28:=fun hu=>k685 hu p14 p16 p19 p26 p27
   let p29:=nn (fun hu=>k97 p25 hu p28)
   let p30:=fun hu=>k772 hu
   let p31:=fun hu=>k230 p24 hu
   let p32:=fun hu=>k310 p2 hu
   let p33:=nn (fun hu=>k72 p31 p32 hu)
   let p34:=fun hu=>k119 hu p33
   let p35:=nn (fun hu=>k640 p29 hu p30 p34)
   let p36:=fun hu=>k13 hu p35
   let p37:=fun hu=>k359 hu p29
   let p38:=nn (fun hu=>k578 p2 p37 hu p31)
   let p39:=fun hu=>k274 hu p38
   let p40:=fun hu=>k100 p2 hu
   let p41:=fun hu=>k688 p1 p29 p36 p34 p39 p40 hu
   let p42:=nn (fun hu=>k34 p0 hu p41)
   let p43:=fun hu=>k776 hu
   let p44:=fun hu=>k770 hu
   let p45:=nn (fun hu=>k637 p35 hu p43 p44 p39)
   k208 p42 p45
  have k791:c 25 = 1 → c 21 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k738 hu)
   let p1:=fun hu=>k42 hu a0
   let p2:=nn (fun hu=>k790 hu a1)
   let p3:=fun hu=>k262 hu p2
   let p4:=fun hu=>k177 a0 hu
   let p5:=nn (fun hu=>k415 p0 p1 p3 p4 hu)
   let p6:=fun hu=>k743 hu
   let p7:=nn (fun hu=>k7 p6 hu p3)
   let p8:=fun hu=>k127 p7 hu
   let p9:=fun hu=>k220 hu p2
   k393 p5 p8 p9
  have k792:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k772 hu
   let p1:=nn (fun hu=>k790 hu a0)
   let p2:=fun hu=>k743 hu
   let p3:=fun hu=>k33 hu a0
   let p4:=nn (fun hu=>k512 a0 hu)
   let p5:=fun hu=>k134 hu p4
   let p6:=nn (fun hu=>k446 p1 hu p2 p3 p5)
   let p7:=fun hu=>k118 hu p6
   let p8:=fun hu=>k791 hu a0
   let p9:=fun hu=>k262 hu p1
   let p10:=nn (fun hu=>k7 p2 hu p9)
   let p11:=fun hu=>k127 p10 hu
   let p12:=fun hu=>k220 hu p1
   let p13:=fun hu=>k393 hu p11 p12
   let p14:=fun hu=>k73 hu p6
   let p15:=nn (fun hu=>k783 hu p7 p5 p8 p13 p14)
   let p16:=fun hu=>k187 hu p15
   let p17:=nn (fun hu=>k9 p0 hu p16)
   let p18:=nn (fun hu=>k397 p1 hu p2 p3 p15)
   k279 p17 p18
  have k793:c 38 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k572 a0 hu)
   k792 p0
  have k794:c 52 = 2 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k738 hu)
   let p1:=fun hu=>k771 hu
   let p2:=fun hu=>k289 hu a0
   let p3:=nn (fun hu=>k31 p1 hu p2)
   let p4:=fun hu=>k151 hu p3
   let p5:=fun hu=>k777 hu
   let p6:=fun hu=>k466 hu a0
   let p7:=fun hu=>k493 hu p4 p5 p6
   let p8:=fun hu=>k793 hu
   let p9:=nn (fun hu=>k66 p7 p8 hu)
   let p10:=fun hu=>k139 p9 hu
   let p11:=nn (fun hu=>k660 hu p10)
   let p12:=fun hu=>k315 hu p11
   let p13:=nn (fun hu=>k756 a0 hu)
   let p14:=nn (fun hu=>k622 p12 hu p6 p13 a1)
   let p15:=nn (fun hu=>k625 p14 p12 a1 hu)
   let p16:=fun hu=>k42 hu p15
   let p17:=fun hu=>k741 hu
   let p18:=fun hu=>k792 hu
   let p19:=nn (fun hu=>k685 a0 p6 p8 p5 p1 hu)
   let p20:=fun hu=>k194 p19 hu
   let p21:=fun hu=>k515 hu p18 p20
   let p22:=fun hu=>k519 hu p17 p21 p20
   let p23:=fun hu=>k177 p15 hu
   k415 p0 p16 p22 p23 a1
  have k795:c 8 ≠ 0 → c 44 ≠ 2 → c 52 = 1 → c 23 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k772 hu
   let p1:=nn (fun hu=>k640 a2 hu p0 a3)
   let p2:=fun hu=>k741 hu
   let p3:=nn (fun hu=>k764 a2 hu)
   let p4:=fun hu=>k688 p3 a2 a0 a3 a1 a4 hu
   let p5:=nn (fun hu=>k34 p2 hu p4)
   let p6:=fun hu=>k208 p5 hu
   let p7:=fun hu=>k776 hu
   let p8:=fun hu=>k770 hu
   k637 p1 p6 p7 p8 a1
  have k796:c 25 = 1 → c 1 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k791 a0 hu
   let p1:=nn (fun hu=>k738 hu)
   let p2:=fun hu=>k42 hu a0
   let p3:=fun hu=>k177 a0 hu
   let p4:=nn (fun hu=>k415 p1 p2 hu p3 a1)
   let p5:=fun hu=>k794 hu a1
   let p6:=fun hu=>k766 hu p0 p4 p5
   let p7:=fun hu=>k739 hu
   let p8:=nn (fun hu=>k431 p2 a1 p1 p3 p7 hu a2)
   let p9:=nn (fun hu=>k565 p8 a2 hu)
   let p10:=fun hu=>k286 hu p9
   let p11:=nn (fun hu=>k36 hu p6 p10)
   let p12:=fun hu=>k358 p11 hu
   let p13:=fun hu=>k372 hu p11
   let p14:=fun hu=>k274 hu p9
   let p15:=fun hu=>k90 hu p9
   let p16:=fun hu=>k795 p13 p14 hu p10 p15
   k97 p12 p16 p5
  have k797:c 52 = 1 → c 27 ≠ 2 → c 25 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k148 hu a0
   let p1:=nn (fun hu=>k47 hu p0 a1)
   let p2:=fun hu=>k98 a0 hu
   let p3:=fun hu=>k359 hu a0
   let p4:=nn (fun hu=>k783 p2 p3 a1 a2 a3 hu)
   k230 p1 p4
  have k798:c 38 = 2 → c 25 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=nn (fun hu=>k660 hu p0)
   let p2:=fun hu=>k315 hu p1
   let p3:=fun hu=>k226 a0 hu
   let p4:=nn (fun hu=>k769 hu)
   let p5:=nn (fun hu=>k622 p2 hu p3 p4 a2)
   k625 p5 p2 a2 a1
  have k799:c 1 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k769 hu)
   let p1:=fun hu=>k796 hu a0 a1
   let p2:=fun hu=>k628 p0 hu a0 p1
   let p3:=fun hu=>k797 hu p2 p1 a0
   let p4:=fun hu=>k794 hu a0
   let p5:=nn (fun hu=>k97 hu p3 p4)
   let p6:=fun hu=>k147 hu p5
   let p7:=nn (fun hu=>k47 p6 hu p2)
   let p8:=fun hu=>k793 hu
   let p9:=fun hu=>k798 hu p1 a0
   let p10:=nn (fun hu=>k66 hu p8 p9)
   let p11:=fun hu=>k355 hu p10
   let p12:=fun hu=>k792 hu
   let p13:=nn (fun hu=>k32 p11 hu p12)
   let p14:=nn (fun hu=>k486 p13 hu)
   k133 p7 p14
  have k800:c 48 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k743 hu
   let p1:=nn (fun hu=>k799 hu a1)
   let p2:=fun hu=>k565 hu a1 a0
   let p3:=nn (fun hu=>k393 p1 hu p2)
   let p4:=fun hu=>k127 hu p3
   let p5:=nn (fun hu=>k7 p0 p4 hu)
   let p6:=fun hu=>k421 hu p0 p1
   let p7:=nn (fun hu=>k87 hu p6 a0)
   let p8:=fun hu=>k99 hu p7
   let p9:=nn (fun hu=>k69 p8 a1 hu)
   k262 p5 p9
  have k801:c 52 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k740 hu
   let p1:=fun hu=>k792 hu
   let p2:=nn (fun hu=>k800 hu a1)
   let p3:=fun hu=>k101 hu p2
   let p4:=nn (fun hu=>k69 hu a1 p3)
   let p5:=fun hu=>k309 p4 hu
   let p6:=fun hu=>k551 hu p0 p1 p5 a0
   let p7:=fun hu=>k286 hu p2
   let p8:=nn (fun hu=>k36 hu p6 p7)
   let p9:=fun hu=>k358 p8 hu
   let p10:=fun hu=>k372 hu p8
   let p11:=fun hu=>k274 hu p2
   let p12:=fun hu=>k90 hu p2
   let p13:=fun hu=>k795 p10 p11 hu p7 p12
   k97 p9 p13 a0
  have k802:c 40 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k801 hu a0)
   let p1:=fun hu=>k466 hu p0
   let p2:=fun hu=>k793 hu
   let p3:=fun hu=>k777 hu
   let p4:=fun hu=>k771 hu
   let p5:=nn (fun hu=>k685 p0 p1 p2 p3 p4 hu)
   let p6:=fun hu=>k497 hu p5
   let p7:=fun hu=>k496 hu p5
   let p8:=nn (fun hu=>k59 hu p6 p7)
   let p9:=fun hu=>k132 hu p8
   let p10:=fun hu=>k149 hu p0
   let p11:=nn (fun hu=>k47 p9 hu p10)
   let p12:=fun hu=>k743 hu
   let p13:=fun hu=>k741 hu
   let p14:=fun hu=>k792 hu
   let p15:=fun hu=>k194 p5 hu
   let p16:=fun hu=>k515 hu p14 p15
   let p17:=fun hu=>k519 hu p13 p16 p15
   let p18:=nn (fun hu=>k7 p12 hu p17)
   let p19:=nn (fun hu=>k800 hu a0)
   let p20:=fun hu=>k101 hu p19
   let p21:=nn (fun hu=>k668 p18 p20 hu p15)
   k231 p11 p21
  have k803:c 48 = 1 → False :=fun a0=>
   let p0:=fun hu=>k90 a0 hu
   let p1:=fun hu=>k100 hu a0
   k800 p0 p1
  have k804:c 3 = 1 → False :=fun a0=>
   let p0:=fun hu=>k261 a0 hu
   k802 p0
  have k805:c 41 = 1 → False :=fun a0=>
   let p0:=fun hu=>k310 hu a0
   k802 p0
  have k806:c 3 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k743 hu
   let p1:=fun hu=>k804 hu
   k7 p0 p1 a0
  have k807:c 43 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k806 hu)
   let p1:=fun hu=>k741 hu
   let p2:=fun hu=>k792 hu
   let p3:=fun hu=>k515 hu p2 a0
   k519 p0 p1 p3 a0
  have k808:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k106 a0 hu
   k807 p0
  have k809:c 21 = 0 → False :=fun a0=>
   let p0:=fun hu=>k194 a0 hu
   k807 p0
  have k810:c 41 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k808 hu
   let p1:=fun hu=>k805 hu
   k72 p0 p1 a0
  have k811:c 21 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k809 hu
   let p1:=fun hu=>k792 hu
   k32 p0 a0 p1
  have k812:c 27 = 2 → False :=fun a0=>
   let p0:=fun hu=>k232 a0 hu
   k810 p0
  have k813:c 27 = 1 → False :=fun a0=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=fun hu=>k486 hu p0
   k811 p1
  have k814:c 27 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k813 hu
   let p1:=fun hu=>k812 hu
   k47 a0 p0 p1
  have k815:c 52 = 0 → False :=fun a0=>
   let p0:=fun hu=>k147 hu a0
   k814 p0
  have k816:c 52 = 2 → False :=fun a0=>
   let p0:=fun hu=>k466 hu a0
   let p1:=fun hu=>k793 hu
   let p2:=fun hu=>k777 hu
   let p3:=fun hu=>k771 hu
   let p4:=fun hu=>k809 hu
   k685 a0 p0 p1 p2 p3 p4
  have k817:c 23 = 1 → False :=fun a0=>
   let p0:=fun hu=>k815 hu
   let p1:=fun hu=>k359 a0 hu
   let p2:=fun hu=>k816 hu
   k97 p0 p1 p2
  have k818:c 52 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k815 hu
   let p1:=fun hu=>k816 hu
   k97 p0 a0 p1
  have k819:c 48 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k800 a0 hu)
   let p1:=fun hu=>k817 hu
   let p2:=fun hu=>k808 hu
   k578 p0 p1 a0 p2
  have k820:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k274 a0 hu
   k819 p0
  have k821:c 23 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k817 hu
   let p1:=nn (fun hu=>k36 hu p0 a0)
   let p2:=fun hu=>k372 hu p1
   let p3:=fun hu=>k820 hu
   let p4:=nn (fun hu=>k818 hu)
   let p5:=fun hu=>k803 hu
   k795 p2 p3 p4 a0 p5
  have k822:False :=
   let p0:=nn (fun hu=>k821 hu)
   let p1:=nn (fun hu=>k810 hu)
   k119 p0 p1
  exact k822
