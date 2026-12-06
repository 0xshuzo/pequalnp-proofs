import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27804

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

end PEqualNP.Outside.L_lib_27804

open PEqualNP.Outside.L_lib_27804 in
theorem PEqualNP.Outside.L_lib_27804 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 32), (0, 48), (1, 17), (1, 27), (1, 31), (2, 3), (2, 17), (2, 27), (2, 30), (3, 26), (3, 48), (4, 18), (4, 39), (4, 48), (5, 11), (5, 25), (5, 35), (6, 15), (6, 19), (6, 48), (7, 23), (7, 28), (7, 52), (7, 54), (8, 11), (8, 28), (8, 37), (8, 52), (9, 16), (9, 35), (9, 54), (10, 32), (10, 42), (10, 48), (11, 46), (11, 51), (12, 18), (12, 30), (12, 39), (12, 43), (13, 15), (13, 17), (13, 30), (13, 39), (14, 32), (14, 42), (14, 50), (14, 53), (15, 22), (15, 51), (16, 24), (16, 34), (16, 37), (17, 22), (18, 36), (18, 49), (19, 22), (19, 33), (19, 53), (20, 25), (20, 35), (20, 47), (21, 29), (21, 45), (21, 48), (22, 31), (23, 24), (23, 25), (23, 47), (24, 39), (24, 54), (25, 39), (26, 30), (26, 41), (26, 43), (27, 48), (28, 40), (28, 47), (29, 33), (29, 50), (29, 53), (31, 32), (31, 53), (33, 48), (34, 35), (34, 40), (35, 38), (35, 44), (35, 46), (36, 42), (36, 43), (36, 50), (37, 39), (37, 40), (38, 40), (38, 47), (41, 45), (41, 48), (42, 49), (43, 45), (44, 52), (44, 54), (45, 50), (46, 52), (48, 49), (48, 51)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 4) (col0 48) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 32), (0, 48), (1, 17), (1, 27), (1, 31), (2, 3), (2, 17), (2, 27), (2, 30), (3, 26), (3, 48), (4, 18), (4, 39), (4, 48), (5, 11), (5, 25), (5, 35), (6, 15), (6, 19), (6, 48), (7, 23), (7, 28), (7, 52), (7, 54), (8, 11), (8, 28), (8, 37), (8, 52), (9, 16), (9, 35), (9, 54), (10, 32), (10, 42), (10, 48), (11, 46), (11, 51), (12, 18), (12, 30), (12, 39), (12, 43), (13, 15), (13, 17), (13, 30), (13, 39), (14, 32), (14, 42), (14, 50), (14, 53), (15, 22), (15, 51), (16, 24), (16, 34), (16, 37), (17, 22), (18, 36), (18, 49), (19, 22), (19, 33), (19, 53), (20, 25), (20, 35), (20, 47), (21, 29), (21, 45), (21, 48), (22, 31), (23, 24), (23, 25), (23, 47), (24, 39), (24, 54), (25, 39), (26, 30), (26, 41), (26, 43), (27, 48), (28, 40), (28, 47), (29, 33), (29, 50), (29, 53), (31, 32), (31, 53), (33, 48), (34, 35), (34, 40), (35, 38), (35, 44), (35, 46), (36, 42), (36, 43), (36, 50), (37, 39), (37, 40), (38, 40), (38, 47), (41, 45), (41, 48), (42, 49), (43, 45), (44, 52), (44, 54), (45, 50), (46, 52), (48, 49), (48, 51)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 48) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 4 = 0 := perm_left (col0 4) (col0 48)
  have cv0 : c 48 = 1 := perm_right (col0 4) (col0 48) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e106 := (peel h).1
  have k0 : c 4 ≠ 0 → False := fun h => h cu0
  have k1 : c 48 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k7 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k8 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k9 : c 7 = 1 → c 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k10 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k11 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k12 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k15 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k16 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k17 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k18 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k19 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k20 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k21 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k22 : c 16 = 0 → c 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k23 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k24 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k25 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k26 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k27 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k28 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k29 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k30 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k31 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k32 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k33 : c 24 = 1 → c 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k34 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k35 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k36 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k38 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k39 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k40 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k41 : c 29 = 0 → c 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k42 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k43 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k44 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k45 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k46 : c 32 = 1 → c 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k47 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k48 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k49 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k50 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k51 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k53 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k54 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k55 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k56 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k57 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k58 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k59 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k60 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k61 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k62 : c 45 = 0 → c 45 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k63 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k64 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k65 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k66 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k67 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k68 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k69 : c 52 = 0 → c 52 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k70 : c 52 = 1 → c 52 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k71 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k72 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k73 : c 14 = 0 → c 32 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k74 : c 14 = 1 → c 32 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k75 : c 14 = 2 → c 32 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k76 : c 9 = 0 → c 35 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k77 : c 9 = 1 → c 35 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k78 : c 9 = 2 → c 35 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k79 : c 20 = 0 → c 25 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k80 : c 20 = 1 → c 25 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k81 : c 16 = 0 → c 34 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k82 : c 16 = 1 → c 34 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k83 : c 16 = 2 → c 34 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k84 : c 7 = 0 → c 28 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k85 : c 7 = 1 → c 28 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k86 : c 7 = 2 → c 28 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k87 : c 18 = 1 → c 36 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k88 : c 18 = 2 → c 36 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k89 : c 13 = 1 → c 39 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k90 : c 13 = 2 → c 39 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k91 : c 19 = 0 → c 22 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k92 : c 19 = 1 → c 22 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k93 : c 19 = 2 → c 22 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k94 : c 13 = 0 → c 15 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k95 : c 13 = 1 → c 15 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k96 : c 13 = 2 → c 15 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k97 : c 21 = 0 → c 45 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k98 : c 21 = 2 → c 45 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k99 : c 1 = 0 → c 17 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k100 : c 1 = 1 → c 17 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k101 : c 1 = 2 → c 17 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k102 : c 42 = 0 → c 49 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k103 : c 41 = 1 → c 48 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k104 : c 4 = 0 → c 39 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k105 : c 20 = 0 → c 47 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k106 : c 20 = 1 → c 47 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k107 : c 20 = 2 → c 47 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k108 : c 35 = 0 → c 38 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k109 : c 35 = 1 → c 38 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k110 : c 35 = 2 → c 38 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k111 : c 1 = 0 → c 31 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k112 : c 1 = 1 → c 31 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k113 : c 1 = 2 → c 31 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k114 : c 7 = 0 → c 23 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k115 : c 7 = 1 → c 23 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k116 : c 7 = 2 → c 23 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k117 : c 7 = 0 → c 54 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k118 : c 7 = 1 → c 54 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k119 : c 7 = 2 → c 54 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k120 : c 29 = 0 → c 53 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k121 : c 29 = 1 → c 53 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k122 : c 29 = 2 → c 53 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k123 : c 1 = 0 → c 27 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k124 : c 1 = 2 → c 27 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k125 : c 44 = 0 → c 52 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k126 : c 44 = 1 → c 52 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k127 : c 44 = 2 → c 52 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k128 : c 8 = 0 → c 11 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k129 : c 8 = 1 → c 11 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k130 : c 11 = 2 → c 51 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k131 : c 12 = 1 → c 39 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k132 : c 12 = 2 → c 39 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k133 : c 8 = 0 → c 28 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k134 : c 8 = 1 → c 28 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k135 : c 8 = 2 → c 28 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k136 : c 0 = 1 → c 48 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k137 : c 38 = 0 → c 47 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k138 : c 38 = 1 → c 47 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k139 : c 38 = 2 → c 47 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k140 : c 33 = 1 → c 48 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k141 : c 14 = 0 → c 50 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k142 : c 14 = 1 → c 50 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k143 : c 14 = 2 → c 50 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k144 : c 11 = 0 → c 46 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k145 : c 11 = 1 → c 46 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k146 : c 5 = 0 → c 11 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k147 : c 5 = 1 → c 11 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k148 : c 16 = 0 → c 37 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k149 : c 16 = 1 → c 37 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k150 : c 16 = 2 → c 37 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k151 : c 13 = 0 → c 17 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k152 : c 13 = 1 → c 17 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k153 : c 13 = 2 → c 17 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k154 : c 2 = 0 → c 17 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k155 : c 2 = 1 → c 17 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k156 : c 2 = 2 → c 17 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k157 : c 46 = 0 → c 52 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k158 : c 46 = 1 → c 52 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k159 : c 46 = 2 → c 52 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k160 : c 37 = 1 → c 39 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k161 : c 37 = 2 → c 39 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k162 : c 27 = 1 → c 48 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k163 : c 36 = 0 → c 50 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k164 : c 36 = 1 → c 50 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k165 : c 36 = 2 → c 50 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k166 : c 36 = 0 → c 42 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k167 : c 36 = 1 → c 42 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k168 : c 36 = 2 → c 42 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k169 : c 22 = 0 → c 31 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k170 : c 22 = 1 → c 31 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k171 : c 22 = 2 → c 31 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k172 : c 20 = 0 → c 35 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k173 : c 20 = 1 → c 35 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k174 : c 20 = 2 → c 35 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k175 : c 7 = 0 → c 52 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k176 : c 7 = 1 → c 52 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k177 : c 7 = 2 → c 52 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k178 : c 2 = 0 → c 30 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k179 : c 2 = 1 → c 30 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k180 : c 2 = 2 → c 30 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k181 : c 4 = 0 → c 18 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k182 : c 12 = 0 → c 30 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k183 : c 12 = 1 → c 30 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k184 : c 12 = 2 → c 30 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k185 : c 34 = 0 → c 40 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k186 : c 34 = 1 → c 40 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k187 : c 34 = 2 → c 40 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k188 : c 26 = 0 → c 30 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k189 : c 26 = 1 → c 30 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k190 : c 26 = 2 → c 30 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k191 : c 28 = 0 → c 40 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k192 : c 28 = 1 → c 40 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k193 : c 28 = 2 → c 40 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k194 : c 45 = 0 → c 50 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k195 : c 45 = 1 → c 50 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k196 : c 45 = 2 → c 50 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k197 : c 29 = 0 → c 33 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k198 : c 29 = 2 → c 33 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k199 : c 26 = 0 → c 43 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k200 : c 26 = 1 → c 43 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k201 : c 26 = 2 → c 43 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k202 : c 29 = 0 → c 50 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k203 : c 29 = 1 → c 50 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k204 : c 29 = 2 → c 50 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k205 : c 48 = 1 → c 49 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k206 : c 23 = 0 → c 47 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k207 : c 23 = 1 → c 47 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k208 : c 23 = 2 → c 47 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k209 : c 5 = 0 → c 25 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k210 : c 5 = 1 → c 25 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k211 : c 41 = 0 → c 45 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k212 : c 41 = 2 → c 45 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k213 : c 18 = 2 → c 49 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k214 : c 34 = 0 → c 35 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k215 : c 34 = 1 → c 35 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k216 : c 34 = 2 → c 35 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k217 : c 0 = 0 → c 1 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k218 : c 0 = 2 → c 1 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k219 : c 9 = 0 → c 16 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k220 : c 9 = 1 → c 16 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k221 : c 9 = 2 → c 16 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k222 : c 3 = 0 → c 26 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k223 : c 3 = 2 → c 26 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k224 : c 44 = 0 → c 54 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k225 : c 44 = 1 → c 54 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k226 : c 44 = 2 → c 54 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k227 : c 12 = 1 → c 18 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k228 : c 12 = 2 → c 18 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k229 : c 24 = 1 → c 39 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k230 : c 24 = 2 → c 39 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k231 : c 13 = 0 → c 30 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k232 : c 13 = 1 → c 30 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k233 : c 13 = 2 → c 30 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k234 : c 10 = 1 → c 48 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k235 : c 28 = 0 → c 47 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k236 : c 28 = 1 → c 47 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k237 : c 28 = 2 → c 47 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k238 : c 0 = 0 → c 32 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k239 : c 0 = 2 → c 32 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k240 : c 10 = 0 → c 32 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k241 : c 10 = 2 → c 32 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k242 : c 23 = 0 → c 24 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k243 : c 23 = 1 → c 24 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k244 : c 19 = 0 → c 53 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k245 : c 19 = 1 → c 53 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k246 : c 19 = 2 → c 53 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k247 : c 14 = 0 → c 53 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k248 : c 14 = 1 → c 53 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k249 : c 14 = 2 → c 53 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k250 : c 15 = 1 → c 22 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k251 : c 15 = 2 → c 22 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k252 : c 2 = 0 → c 27 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k253 : c 2 = 2 → c 27 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k254 : c 35 = 0 → c 44 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k255 : c 35 = 1 → c 44 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k256 : c 35 = 2 → c 44 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k257 : c 6 = 1 → c 48 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k258 : c 6 = 0 → c 19 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k259 : c 6 = 2 → c 19 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k260 : c 2 = 0 → c 3 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k261 : c 2 = 2 → c 3 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k262 : c 3 = 1 → c 48 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k263 : c 43 = 0 → c 45 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k264 : c 43 = 1 → c 45 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k265 : c 43 = 2 → c 45 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k266 : c 21 = 1 → c 48 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k267 : c 37 = 0 → c 40 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k268 : c 37 = 1 → c 40 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k269 : c 37 = 2 → c 40 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k270 : c 8 = 0 → c 52 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k271 : c 8 = 1 → c 52 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k272 : c 8 = 2 → c 52 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k273 : c 14 = 0 → c 42 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k274 : c 14 = 1 → c 42 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k275 : c 14 = 2 → c 42 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k276 : c 16 = 0 → c 24 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k277 : c 16 = 1 → c 24 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k278 : c 35 = 0 → c 46 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k279 : c 35 = 1 → c 46 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k280 : c 35 = 2 → c 46 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k281 : c 17 = 0 → c 22 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k282 : c 17 = 1 → c 22 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k283 : c 17 = 2 → c 22 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k284 : c 26 = 0 → c 41 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k285 : c 26 = 2 → c 41 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k286 : c 38 = 0 → c 40 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k287 : c 38 = 1 → c 40 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k288 : c 38 = 2 → c 40 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k289 : c 23 = 0 → c 25 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k290 : c 23 = 1 → c 25 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k291 : c 23 = 2 → c 25 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k292 : c 24 = 0 → c 54 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k293 : c 24 = 1 → c 54 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k294 : c 24 = 2 → c 54 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k295 : c 9 = 0 → c 54 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k296 : c 9 = 1 → c 54 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k297 : c 9 = 2 → c 54 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k298 : c 5 = 1 → c 35 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k299 : c 5 = 2 → c 35 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k300 : c 10 = 0 → c 42 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k301 : c 10 = 2 → c 42 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k302 : c 6 = 0 → c 15 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k303 : c 6 = 2 → c 15 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k304 : c 19 = 0 → c 33 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k305 : c 19 = 2 → c 33 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k306 : c 31 = 0 → c 32 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k307 : c 31 = 1 → c 32 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k308 : c 31 = 2 → c 32 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k309 : c 15 = 0 → c 51 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k310 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k311 : c 21 = 2 → c 29 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k312 : c 31 = 0 → c 53 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k313 : c 31 = 1 → c 53 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k314 : c 31 = 2 → c 53 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k315 : c 48 = 1 → c 51 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k316 : c 12 = 0 → c 43 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k317 : c 12 = 1 → c 43 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k318 : c 12 = 2 → c 43 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k319 : c 36 = 0 → c 43 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k320 : c 36 = 1 → c 43 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k321 : c 36 = 2 → c 43 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k322 : c 25 = 2 → c 39 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k323 : c 8 = 0 → c 37 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k324 : c 8 = 1 → c 37 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k325:c 41 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k103 a0 p0
  have k326:c 39 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k104 p0 a0
  have k327:c 0 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k136 a0 p0
  have k328:c 33 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k140 a0 p0
  have k329:c 27 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k162 a0 p0
  have k330:c 18 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k181 p0 a0
  have k331:c 49 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k205 p0 a0
  have k332:c 10 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k234 a0 p0
  have k333:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k257 a0 p0
  have k334:c 3 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k262 a0 p0
  have k335:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k266 a0 p0
  have k336:c 51 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k315 p0 a0
  have k337:c 46 = 1 → c 47 = 2 → c 11 ≠ 2 → c 8 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k145 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a2)
   let p2:=fun hu=>k128 hu p1
   let p3:=nn (fun hu=>k10 p2 hu a3)
   let p4:=fun hu=>k134 p3 hu
   let p5:=fun hu=>k237 hu a1
   let p6:=nn (fun hu=>k38 hu p4 p5)
   let p7:=fun hu=>k84 hu p6
   let p8:=fun hu=>k119 hu a4
   let p9:=nn (fun hu=>k8 p7 hu p8)
   let p10:=fun hu=>k115 p9 hu
   let p11:=fun hu=>k208 hu a1
   let p12:=nn (fun hu=>k30 hu p10 p11)
   let p13:=fun hu=>k289 p12 hu
   let p14:=fun hu=>k326 hu
   let p15:=fun hu=>k242 p12 hu
   let p16:=fun hu=>k294 hu a4
   let p17:=nn (fun hu=>k32 p15 hu p16)
   let p18:=fun hu=>k229 p17 hu
   let p19:=nn (fun hu=>k55 p14 p18 hu)
   let p20:=fun hu=>k322 hu p19
   let p21:=nn (fun hu=>k34 p13 hu p20)
   let p22:=fun hu=>k80 hu p21
   let p23:=fun hu=>k107 hu a1
   let p24:=nn (fun hu=>k26 hu p22 p23)
   let p25:=fun hu=>k172 p24 hu
   let p26:=fun hu=>k279 hu a0
   let p27:=fun hu=>k146 hu p1
   let p28:=fun hu=>k210 hu p21
   let p29:=nn (fun hu=>k6 p27 p28 hu)
   let p30:=fun hu=>k299 p29 hu
   k50 p25 p26 p30
  have k338:c 25 = 0 → c 5 ≠ 1 → c 35 ≠ 0 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k79 hu a0
   let p1:=nn (fun hu=>k26 p0 hu a3)
   let p2:=fun hu=>k173 p1 hu
   let p3:=fun hu=>k209 hu a0
   let p4:=nn (fun hu=>k6 p3 a1 hu)
   let p5:=fun hu=>k299 p4 hu
   k50 a2 p2 p5
  have k339:c 47 = 2 → c 11 ≠ 2 → c 52 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k272 hu a2
   let p1:=fun hu=>k337 hu a0 a1 p0 a3
   let p2:=fun hu=>k159 hu a2
   let p3:=nn (fun hu=>k63 hu p1 p2)
   let p4:=fun hu=>k278 hu p3
   let p5:=fun hu=>k144 hu p3
   let p6:=nn (fun hu=>k14 p5 hu a1)
   let p7:=fun hu=>k129 hu p6
   let p8:=nn (fun hu=>k10 hu p7 p0)
   let p9:=fun hu=>k133 p8 hu
   let p10:=fun hu=>k237 hu a0
   let p11:=nn (fun hu=>k38 p9 hu p10)
   let p12:=fun hu=>k192 p11 hu
   let p13:=fun hu=>k323 p8 hu
   let p14:=fun hu=>k326 hu
   let p15:=fun hu=>k147 hu p6
   let p16:=fun hu=>k107 hu a0
   let p17:=fun hu=>k338 hu p15 p4 p16
   let p18:=fun hu=>k85 hu p11
   let p19:=fun hu=>k119 hu a3
   let p20:=nn (fun hu=>k8 hu p18 p19)
   let p21:=fun hu=>k114 p20 hu
   let p22:=fun hu=>k208 hu a0
   let p23:=nn (fun hu=>k30 p21 hu p22)
   let p24:=fun hu=>k290 p23 hu
   let p25:=nn (fun hu=>k34 p17 p24 hu)
   let p26:=fun hu=>k322 p25 hu
   let p27:=nn (fun hu=>k55 p14 hu p26)
   let p28:=fun hu=>k160 hu p27
   let p29:=nn (fun hu=>k53 p13 p28 hu)
   let p30:=fun hu=>k269 p29 hu
   let p31:=nn (fun hu=>k56 hu p12 p30)
   let p32:=fun hu=>k286 hu p31
   let p33:=fun hu=>k139 hu a0
   let p34:=nn (fun hu=>k54 p32 hu p33)
   let p35:=fun hu=>k109 hu p34
   let p36:=fun hu=>k185 hu p31
   let p37:=fun hu=>k243 p23 hu
   let p38:=fun hu=>k294 hu a3
   let p39:=nn (fun hu=>k32 hu p37 p38)
   let p40:=fun hu=>k276 hu p39
   let p41:=fun hu=>k150 hu p29
   let p42:=nn (fun hu=>k21 p40 hu p41)
   let p43:=fun hu=>k82 p42 hu
   let p44:=nn (fun hu=>k48 p36 p43 hu)
   let p45:=fun hu=>k216 p44 hu
   k50 p4 p35 p45
  have k340:c 16 = 2 → c 40 ≠ 2 → c 37 ≠ 1 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k53 hu a2 p0)
   let p2:=fun hu=>k267 p1 hu
   let p3:=fun hu=>k83 a0 hu
   let p4:=nn (fun hu=>k48 a3 hu p3)
   let p5:=fun hu=>k186 p4 hu
   k56 p2 p5 a1
  have k341:c 16 = 0 → c 37 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k326 hu
   let p1:=fun hu=>k276 a0 hu
   let p2:=nn (fun hu=>k32 p1 hu a2)
   let p3:=fun hu=>k229 p2 hu
   let p4:=fun hu=>k148 a0 hu
   let p5:=nn (fun hu=>k53 p4 a1 hu)
   let p6:=fun hu=>k161 p5 hu
   k55 p0 p3 p6
  have k342:c 35 = 0 → c 11 ≠ 2 → c 52 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k278 a0 hu
   let p1:=fun hu=>k159 hu a2
   let p2:=nn (fun hu=>k63 p0 hu p1)
   let p3:=fun hu=>k145 hu p2
   let p4:=nn (fun hu=>k14 hu p3 a1)
   let p5:=fun hu=>k128 hu p4
   let p6:=fun hu=>k272 hu a2
   let p7:=nn (fun hu=>k10 p5 hu p6)
   let p8:=fun hu=>k134 p7 hu
   let p9:=fun hu=>k324 p7 hu
   let p10:=fun hu=>k294 hu a3
   let p11:=fun hu=>k341 hu p9 p10
   let p12:=fun hu=>k76 hu a0
   let p13:=fun hu=>k297 hu a3
   let p14:=nn (fun hu=>k11 p12 hu p13)
   let p15:=fun hu=>k220 p14 hu
   let p16:=nn (fun hu=>k21 p11 p15 hu)
   let p17:=fun hu=>k214 hu a0
   let p18:=nn (fun hu=>k340 p16 hu p9 p17)
   let p19:=fun hu=>k193 hu p18
   let p20:=nn (fun hu=>k38 hu p8 p19)
   let p21:=fun hu=>k235 p20 hu
   let p22:=fun hu=>k108 a0 hu
   let p23:=fun hu=>k288 hu p18
   let p24:=nn (fun hu=>k54 p22 hu p23)
   let p25:=fun hu=>k138 p24 hu
   let p26:=fun hu=>k339 hu a1 a2 a3
   k64 p21 p25 p26
  have k343:c 30 = 2 → c 1 = 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k124 a1 hu
   let p2:=nn (fun hu=>k37 hu p0 p1)
   let p3:=fun hu=>k252 hu p2
   let p4:=fun hu=>k180 hu a0
   let p5:=nn (fun hu=>k4 p3 hu p4)
   let p6:=fun hu=>k233 hu a0
   let p7:=nn (fun hu=>k17 hu a2 p6)
   let p8:=fun hu=>k151 p7 hu
   let p9:=fun hu=>k101 a1 hu
   let p10:=nn (fun hu=>k23 p8 hu p9)
   k155 p5 p10
  have k344:c 1 = 2 → c 30 ≠ 0 → c 26 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k343 hu a0 a3
   let p1:=nn (fun hu=>k42 a1 hu p0)
   let p2:=fun hu=>k189 hu p1
   let p3:=nn (fun hu=>k35 hu p2 a2)
   let p4:=fun hu=>k222 hu p3
   let p5:=fun hu=>k334 hu
   let p6:=fun hu=>k329 hu
   let p7:=fun hu=>k124 a0 hu
   let p8:=nn (fun hu=>k37 hu p6 p7)
   let p9:=fun hu=>k252 hu p8
   let p10:=fun hu=>k179 hu p1
   let p11:=nn (fun hu=>k4 p9 p10 hu)
   let p12:=fun hu=>k261 p11 hu
   k5 p4 p5 p12
  have k345:c 17 = 2 → c 22 ≠ 0 → c 13 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 hu a0
   let p1:=nn (fun hu=>k17 hu a2 p0)
   let p2:=fun hu=>k94 p1 hu
   let p3:=fun hu=>k283 a0 hu
   let p4:=nn (fun hu=>k28 a1 hu p3)
   let p5:=fun hu=>k250 hu p4
   k19 p2 p5 a3
  have k346:c 17 = 0 → c 30 ≠ 0 → c 26 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k151 hu a0
   let p1:=nn (fun hu=>k17 p0 a3 hu)
   let p2:=fun hu=>k233 p1 hu
   let p3:=nn (fun hu=>k42 a1 hu p2)
   let p4:=fun hu=>k189 hu p3
   let p5:=nn (fun hu=>k35 hu p4 a2)
   let p6:=fun hu=>k222 hu p5
   let p7:=fun hu=>k334 hu
   let p8:=fun hu=>k154 hu a0
   let p9:=fun hu=>k179 hu p3
   let p10:=nn (fun hu=>k4 p8 p9 hu)
   let p11:=fun hu=>k261 p10 hu
   k5 p6 p7 p11
  have k347:c 1 = 0 → c 32 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=nn (fun hu=>k43 p0 hu a2)
   let p2:=fun hu=>k307 p1 hu
   let p3:=fun hu=>k217 hu a0
   let p4:=fun hu=>k327 hu
   let p5:=nn (fun hu=>k2 p3 p4 hu)
   let p6:=fun hu=>k239 p5 hu
   k44 a1 p2 p6
  have k348:c 43 = 2 → c 13 ≠ 1 → c 1 ≠ 0 → c 12 ≠ 1 → c 15 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k318 hu a0
   let p1:=nn (fun hu=>k15 hu a3 p0)
   let p2:=fun hu=>k182 p1 hu
   let p3:=fun hu=>k201 hu a0
   let p4:=fun hu=>k346 hu p2 p3 a1
   let p5:=fun hu=>k344 hu p2 p3 a1
   let p6:=nn (fun hu=>k3 a2 hu p5)
   let p7:=fun hu=>k100 p6 hu
   let p8:=nn (fun hu=>k23 p4 p7 hu)
   let p9:=fun hu=>k112 p6 hu
   let p10:=nn (fun hu=>k43 hu p9 a5)
   let p11:=fun hu=>k169 hu p10
   k345 p8 p11 a1 a4
  have k349:c 13 ≠ 1 → c 1 ≠ 0 → c 43 ≠ 0 → c 12 ≠ 1 → c 45 ≠ 2 → c 15 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k348 hu a0 a1 a3 a5 a6
   let p1:=nn (fun hu=>k59 a2 hu p0)
   let p2:=fun hu=>k200 hu p1
   let p3:=fun hu=>k264 p1 hu
   let p4:=nn (fun hu=>k61 hu p3 a4)
   let p5:=fun hu=>k211 hu p4
   let p6:=fun hu=>k325 hu
   let p7:=nn (fun hu=>k57 p5 p6 hu)
   let p8:=fun hu=>k285 hu p7
   let p9:=nn (fun hu=>k35 hu p2 p8)
   let p10:=fun hu=>k188 p9 hu
   let p11:=fun hu=>k346 hu p10 p8 a0
   let p12:=fun hu=>k344 hu p10 p8 a0
   let p13:=nn (fun hu=>k3 a1 hu p12)
   let p14:=fun hu=>k100 p13 hu
   let p15:=nn (fun hu=>k23 p11 p14 hu)
   let p16:=fun hu=>k112 p13 hu
   let p17:=nn (fun hu=>k43 hu p16 a6)
   let p18:=fun hu=>k169 hu p17
   k345 p15 p18 a0 a5
  have k350:c 35 = 1 → c 37 ≠ 2 → c 47 ≠ 2 → c 11 ≠ 2 → c 52 = 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=fun hu=>k215 hu a0
   let p2:=fun hu=>k77 hu a0
   let p3:=nn (fun hu=>k11 hu p2 a5)
   let p4:=fun hu=>k219 p3 hu
   let p5:=fun hu=>k279 a0 hu
   let p6:=fun hu=>k159 hu a4
   let p7:=nn (fun hu=>k63 hu p5 p6)
   let p8:=fun hu=>k144 hu p7
   let p9:=nn (fun hu=>k14 p8 hu a3)
   let p10:=fun hu=>k129 hu p9
   let p11:=fun hu=>k272 hu a4
   let p12:=nn (fun hu=>k10 hu p10 p11)
   let p13:=fun hu=>k323 p12 hu
   let p14:=nn (fun hu=>k53 p13 hu a1)
   let p15:=fun hu=>k149 hu p14
   let p16:=nn (fun hu=>k21 p4 p15 hu)
   let p17:=fun hu=>k83 p16 hu
   let p18:=nn (fun hu=>k48 hu p1 p17)
   let p19:=fun hu=>k185 p18 hu
   let p20:=fun hu=>k268 p14 hu
   let p21:=nn (fun hu=>k56 p19 p20 hu)
   let p22:=fun hu=>k288 hu p21
   let p23:=nn (fun hu=>k54 hu p0 p22)
   let p24:=fun hu=>k137 p23 hu
   let p25:=fun hu=>k133 p12 hu
   let p26:=fun hu=>k193 hu p21
   let p27:=nn (fun hu=>k38 p25 hu p26)
   let p28:=fun hu=>k236 p27 hu
   k64 p24 p28 a2
  have k351:c 8 = 0 → c 20 ≠ 2 → c 38 ≠ 2 → c 25 ≠ 2 → c 37 ≠ 2 → c 35 ≠ 0 → c 47 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k128 a0 hu
   let p1:=nn (fun hu=>k14 p0 hu a7)
   let p2:=fun hu=>k147 hu p1
   let p3:=fun hu=>k338 hu p2 a5 a1
   let p4:=nn (fun hu=>k34 p3 hu a3)
   let p5:=fun hu=>k80 hu p4
   let p6:=nn (fun hu=>k26 hu p5 a1)
   let p7:=fun hu=>k105 p6 hu
   let p8:=nn (fun hu=>k64 p7 hu a6)
   let p9:=fun hu=>k138 hu p8
   let p10:=nn (fun hu=>k54 hu p9 a2)
   let p11:=fun hu=>k286 p10 hu
   let p12:=fun hu=>k323 a0 hu
   let p13:=nn (fun hu=>k53 p12 hu a4)
   let p14:=fun hu=>k268 p13 hu
   let p15:=fun hu=>k133 a0 hu
   let p16:=fun hu=>k236 hu p8
   let p17:=nn (fun hu=>k38 p15 p16 hu)
   let p18:=fun hu=>k193 p17 hu
   k56 p11 p14 p18
  have k352:c 39 = 2 → c 35 ≠ 0 → c 47 ≠ 2 → c 11 ≠ 2 → c 52 = 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k161 hu a0
   let p1:=fun hu=>k350 hu p0 a2 a3 a4 a5
   let p2:=nn (fun hu=>k50 a1 p1 hu)
   let p3:=fun hu=>k174 hu p2
   let p4:=fun hu=>k110 p2 hu
   let p5:=fun hu=>k322 hu a0
   let p6:=fun hu=>k351 hu p3 p4 p5 p0 a1 a2 a3
   let p7:=fun hu=>k272 hu a4
   let p8:=nn (fun hu=>k10 p6 hu p7)
   let p9:=fun hu=>k324 p8 hu
   let p10:=nn (fun hu=>k53 hu p9 p0)
   let p11:=fun hu=>k267 p10 hu
   let p12:=fun hu=>k129 p8 hu
   let p13:=nn (fun hu=>k14 hu p12 a3)
   let p14:=fun hu=>k146 hu p13
   let p15:=fun hu=>k299 hu p2
   let p16:=nn (fun hu=>k6 p14 hu p15)
   let p17:=fun hu=>k210 p16 hu
   let p18:=nn (fun hu=>k34 hu p17 p5)
   let p19:=fun hu=>k79 hu p18
   let p20:=nn (fun hu=>k26 p19 hu p3)
   let p21:=fun hu=>k106 p20 hu
   let p22:=nn (fun hu=>k64 hu p21 a2)
   let p23:=fun hu=>k137 hu p22
   let p24:=nn (fun hu=>k54 p23 hu p4)
   let p25:=fun hu=>k287 p24 hu
   let p26:=fun hu=>k235 hu p22
   let p27:=fun hu=>k134 p8 hu
   let p28:=nn (fun hu=>k38 p26 p27 hu)
   let p29:=fun hu=>k193 p28 hu
   k56 p11 p25 p29
  have k353:c 34 ≠ 0 → c 40 ≠ 2 → c 34 ≠ 2 → c 16 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k48 a0 hu a2)
   let p1:=fun hu=>k82 hu p0
   let p2:=fun hu=>k340 hu a1 a4 a0
   k21 a3 p1 p2
  have k354:c 47 = 1 → c 20 ≠ 2 → c 23 ≠ 0 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k106 hu a0
   let p1:=nn (fun hu=>k26 hu p0 a1)
   let p2:=fun hu=>k79 p1 hu
   let p3:=fun hu=>k207 hu a0
   let p4:=nn (fun hu=>k30 a2 p3 hu)
   let p5:=fun hu=>k291 p4 hu
   k34 p2 a3 p5
  have k355:c 8 = 1 → c 23 ≠ 0 → c 16 ≠ 0 → c 25 ≠ 1 → c 37 ≠ 1 → c 35 ≠ 0 → c 47 ≠ 2 → c 11 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k14 hu p0 a7)
   let p2:=fun hu=>k144 p1 hu
   let p3:=nn (fun hu=>k63 p2 hu a8)
   let p4:=fun hu=>k279 hu p3
   let p5:=nn (fun hu=>k50 a5 p4 hu)
   let p6:=fun hu=>k174 hu p5
   let p7:=fun hu=>k354 hu p6 a1 a3
   let p8:=nn (fun hu=>k64 hu p7 a6)
   let p9:=fun hu=>k235 hu p8
   let p10:=fun hu=>k134 a0 hu
   let p11:=nn (fun hu=>k38 p9 p10 hu)
   let p12:=fun hu=>k193 p11 hu
   let p13:=fun hu=>k216 hu p5
   let p14:=nn (fun hu=>k353 hu p12 p13 a2 a4)
   let p15:=fun hu=>k137 hu p8
   let p16:=fun hu=>k110 p5 hu
   let p17:=nn (fun hu=>k54 p15 hu p16)
   let p18:=fun hu=>k287 p17 hu
   let p19:=nn (fun hu=>k56 hu p18 p12)
   k185 p14 p19
  have k356:c 43 = 0 → c 36 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k319 hu a0
   let p2:=nn (fun hu=>k52 p1 hu a1)
   let p3:=fun hu=>k87 hu p2
   let p4:=fun hu=>k316 hu a0
   let p5:=nn (fun hu=>k15 p4 a2 hu)
   let p6:=fun hu=>k228 p5 hu
   k24 p0 p3 p6
  have k357:c 50 = 2 → c 12 ≠ 1 → c 13 ≠ 1 → c 15 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k165 hu a0
   let p2:=fun hu=>k356 hu p1 a1
   let p3:=fun hu=>k196 hu a0
   let p4:=fun hu=>k314 hu a4
   let p5:=nn (fun hu=>k349 a2 hu p2 a1 p3 a3 p4)
   let p6:=nn (fun hu=>k347 p5 hu p4)
   let p7:=fun hu=>k73 hu p6
   let p8:=fun hu=>k143 hu a0
   let p9:=nn (fun hu=>k18 p7 hu p8)
   let p10:=fun hu=>k274 p9 hu
   let p11:=fun hu=>k240 hu p6
   let p12:=fun hu=>k332 hu
   let p13:=nn (fun hu=>k13 p11 p12 hu)
   let p14:=fun hu=>k301 p13 hu
   let p15:=nn (fun hu=>k58 hu p10 p14)
   let p16:=fun hu=>k166 hu p15
   let p17:=nn (fun hu=>k52 p16 hu p1)
   let p18:=fun hu=>k87 hu p17
   let p19:=fun hu=>k102 p15 hu
   let p20:=fun hu=>k331 hu
   let p21:=nn (fun hu=>k65 p19 p20 hu)
   let p22:=fun hu=>k213 hu p21
   k24 p0 p18 p22
  have k358:c 26 = 2 → c 1 = 0 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k223 hu a0
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k260 hu p2
   let p4:=fun hu=>k123 a1 hu
   let p5:=fun hu=>k329 hu
   let p6:=nn (fun hu=>k37 p4 p5 hu)
   let p7:=fun hu=>k253 hu p6
   let p8:=nn (fun hu=>k4 p3 hu p7)
   let p9:=fun hu=>k179 p8 hu
   let p10:=fun hu=>k190 a0 hu
   let p11:=nn (fun hu=>k42 hu p9 p10)
   let p12:=fun hu=>k231 hu p11
   let p13:=fun hu=>k99 a1 hu
   let p14:=fun hu=>k155 p8 hu
   let p15:=nn (fun hu=>k23 p13 p14 hu)
   let p16:=fun hu=>k153 hu p15
   k17 p12 a2 p16
  have k359:c 26 = 0 → c 43 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=nn (fun hu=>k59 p0 hu a1)
   let p2:=fun hu=>k264 p1 hu
   let p3:=fun hu=>k284 a0 hu
   let p4:=fun hu=>k325 hu
   let p5:=nn (fun hu=>k57 p3 p4 hu)
   let p6:=fun hu=>k212 p5 hu
   k61 a2 p2 p6
  have k360:c 1 = 0 → c 50 ≠ 2 → c 12 ≠ 1 → c 13 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k99 a0 hu
   let p1:=fun hu=>k314 hu a4
   let p2:=nn (fun hu=>k347 a0 hu p1)
   let p3:=fun hu=>k73 hu p2
   let p4:=fun hu=>k249 hu a4
   let p5:=nn (fun hu=>k18 p3 hu p4)
   let p6:=fun hu=>k142 p5 hu
   let p7:=nn (fun hu=>k66 hu p6 a1)
   let p8:=fun hu=>k163 hu p7
   let p9:=fun hu=>k330 hu
   let p10:=fun hu=>k274 p5 hu
   let p11:=fun hu=>k240 hu p2
   let p12:=fun hu=>k332 hu
   let p13:=nn (fun hu=>k13 p11 p12 hu)
   let p14:=fun hu=>k301 p13 hu
   let p15:=nn (fun hu=>k58 hu p10 p14)
   let p16:=fun hu=>k102 p15 hu
   let p17:=fun hu=>k331 hu
   let p18:=nn (fun hu=>k65 p16 p17 hu)
   let p19:=fun hu=>k213 hu p18
   let p20:=nn (fun hu=>k24 p9 hu p19)
   let p21:=fun hu=>k87 p20 hu
   let p22:=nn (fun hu=>k52 p8 p21 hu)
   let p23:=fun hu=>k321 p22 hu
   let p24:=fun hu=>k194 hu p7
   let p25:=fun hu=>k359 hu p23 p24
   let p26:=fun hu=>k358 hu a0 a3
   let p27:=nn (fun hu=>k35 p25 hu p26)
   let p28:=fun hu=>k189 p27 hu
   let p29:=fun hu=>k200 p27 hu
   let p30:=nn (fun hu=>k59 hu p29 p23)
   let p31:=fun hu=>k316 hu p30
   let p32:=nn (fun hu=>k15 p31 a2 hu)
   let p33:=fun hu=>k184 p32 hu
   let p34:=nn (fun hu=>k42 hu p28 p33)
   let p35:=fun hu=>k178 hu p34
   let p36:=fun hu=>k123 a0 hu
   let p37:=fun hu=>k329 hu
   let p38:=nn (fun hu=>k37 p36 p37 hu)
   let p39:=fun hu=>k253 hu p38
   let p40:=nn (fun hu=>k4 p35 hu p39)
   let p41:=fun hu=>k155 p40 hu
   let p42:=fun hu=>k231 hu p34
   let p43:=nn (fun hu=>k17 p42 a3 hu)
   let p44:=fun hu=>k153 p43 hu
   k23 p0 p41 p44
  have k361:c 32 = 0 → c 1 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 hu a0
   let p1:=nn (fun hu=>k43 p0 hu a2)
   let p2:=fun hu=>k112 hu p1
   let p3:=fun hu=>k238 hu a0
   let p4:=fun hu=>k327 hu
   let p5:=nn (fun hu=>k2 p3 p4 hu)
   let p6:=fun hu=>k218 p5 hu
   k3 a1 p2 p6
  have k362:c 50 = 1 → c 45 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k203 hu a0
   let p1:=nn (fun hu=>k40 hu p0 a2)
   let p2:=fun hu=>k310 hu p1
   let p3:=fun hu=>k335 hu
   let p4:=fun hu=>k195 hu a0
   let p5:=nn (fun hu=>k61 a1 p4 hu)
   let p6:=fun hu=>k98 hu p5
   k27 p2 p3 p6
  have k363:c 43 = 0 → c 32 ≠ 0 → c 50 ≠ 2 → c 12 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k263 a0 hu
   let p1:=fun hu=>k122 hu a4
   let p2:=fun hu=>k362 hu p0 p1
   let p3:=nn (fun hu=>k66 hu p2 a2)
   let p4:=fun hu=>k141 hu p3
   let p5:=fun hu=>k249 hu a4
   let p6:=nn (fun hu=>k18 p4 hu p5)
   let p7:=fun hu=>k274 p6 hu
   let p8:=nn (fun hu=>k356 a0 hu a3)
   let p9:=fun hu=>k168 p8 hu
   let p10:=nn (fun hu=>k58 hu p7 p9)
   let p11:=fun hu=>k300 hu p10
   let p12:=fun hu=>k332 hu
   let p13:=fun hu=>k74 p6 hu
   let p14:=nn (fun hu=>k44 a1 p13 hu)
   let p15:=fun hu=>k241 hu p14
   k13 p11 p12 p15
  have k364:c 12 ≠ 1 → c 13 ≠ 1 → c 12 ≠ 2 → c 43 = 2 → c 1 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k314 hu a5
   let p2:=nn (fun hu=>k348 a3 a1 a4 a0 hu p1)
   let p3:=fun hu=>k303 hu p2
   let p4:=nn (fun hu=>k7 hu p0 p3)
   let p5:=fun hu=>k258 p4 hu
   let p6:=fun hu=>k246 hu a5
   let p7:=nn (fun hu=>k25 p5 hu p6)
   let p8:=nn (fun hu=>k15 hu a0 a2)
   let p9:=fun hu=>k182 p8 hu
   let p10:=fun hu=>k201 hu a3
   let p11:=fun hu=>k344 hu p9 p10 a1
   let p12:=nn (fun hu=>k3 a4 hu p11)
   let p13:=fun hu=>k112 p12 hu
   let p14:=nn (fun hu=>k43 hu p13 p1)
   let p15:=fun hu=>k169 hu p14
   let p16:=fun hu=>k251 p2 hu
   let p17:=nn (fun hu=>k28 p15 hu p16)
   k92 p7 p17
  have k365:c 13 ≠ 1 → c 12 ≠ 2 → c 43 = 2 → c 1 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k326 hu
   let p2:=nn (fun hu=>k364 hu a0 a1 a2 a3 a4)
   let p3:=fun hu=>k131 p2 hu
   let p4:=nn (fun hu=>k55 p1 p3 hu)
   let p5:=fun hu=>k90 hu p4
   let p6:=nn (fun hu=>k17 hu a0 p5)
   let p7:=fun hu=>k151 p6 hu
   let p8:=fun hu=>k231 p6 hu
   let p9:=fun hu=>k201 hu a2
   let p10:=fun hu=>k344 hu p8 p9 a0
   let p11:=nn (fun hu=>k3 a3 hu p10)
   let p12:=fun hu=>k100 p11 hu
   let p13:=nn (fun hu=>k23 p7 p12 hu)
   let p14:=fun hu=>k112 p11 hu
   let p15:=fun hu=>k314 hu a4
   let p16:=nn (fun hu=>k43 hu p14 p15)
   let p17:=fun hu=>k169 hu p16
   let p18:=nn (fun hu=>k345 p13 p17 a0 hu)
   let p19:=fun hu=>k303 hu p18
   let p20:=nn (fun hu=>k7 hu p0 p19)
   let p21:=fun hu=>k283 p13 hu
   let p22:=nn (fun hu=>k28 p17 hu p21)
   let p23:=fun hu=>k92 hu p22
   let p24:=fun hu=>k246 hu a4
   let p25:=nn (fun hu=>k25 hu p23 p24)
   k258 p20 p25
  have k366:c 1 ≠ 0 → c 50 = 0 → c 43 ≠ 0 → c 15 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k330 hu
   let p2:=fun hu=>k163 hu a1
   let p3:=fun hu=>k332 hu
   let p4:=fun hu=>k314 hu a4
   let p5:=fun hu=>k361 hu a0 p4
   let p6:=fun hu=>k141 hu a1
   let p7:=fun hu=>k249 hu a4
   let p8:=nn (fun hu=>k18 p6 hu p7)
   let p9:=fun hu=>k74 p8 hu
   let p10:=nn (fun hu=>k44 p5 p9 hu)
   let p11:=fun hu=>k241 hu p10
   let p12:=nn (fun hu=>k13 hu p3 p11)
   let p13:=fun hu=>k300 p12 hu
   let p14:=fun hu=>k274 p8 hu
   let p15:=nn (fun hu=>k58 p13 p14 hu)
   let p16:=fun hu=>k168 hu p15
   let p17:=nn (fun hu=>k52 p2 hu p16)
   let p18:=fun hu=>k87 hu p17
   let p19:=nn (fun hu=>k24 p1 p18 hu)
   let p20:=fun hu=>k228 hu p19
   let p21:=fun hu=>k320 p17 hu
   let p22:=nn (fun hu=>k59 a2 p21 hu)
   let p23:=nn (fun hu=>k365 hu p20 p22 a0 a4)
   let p24:=fun hu=>k95 p23 hu
   let p25:=nn (fun hu=>k19 a3 p24 hu)
   let p26:=fun hu=>k303 hu p25
   let p27:=nn (fun hu=>k7 hu p0 p26)
   let p28:=fun hu=>k258 p27 hu
   let p29:=fun hu=>k246 hu a4
   let p30:=nn (fun hu=>k25 p28 hu p29)
   let p31:=fun hu=>k92 p30 hu
   let p32:=fun hu=>k251 p25 hu
   let p33:=nn (fun hu=>k28 hu p31 p32)
   let p34:=fun hu=>k169 p33 hu
   let p35:=nn (fun hu=>k43 p34 hu p4)
   let p36:=fun hu=>k112 hu p35
   let p37:=fun hu=>k281 hu p33
   let p38:=fun hu=>k152 p23 hu
   let p39:=nn (fun hu=>k23 p37 p38 hu)
   let p40:=fun hu=>k101 hu p39
   k3 a0 p36 p40
  have k367:c 45 ≠ 0 → c 43 ≠ 0 → c 50 ≠ 2 → c 15 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k122 hu a4
   let p2:=fun hu=>k362 hu a0 p1
   let p3:=nn (fun hu=>k66 hu p2 a2)
   let p4:=fun hu=>k141 hu p3
   let p5:=fun hu=>k249 hu a4
   let p6:=nn (fun hu=>k18 p4 hu p5)
   let p7:=fun hu=>k274 p6 hu
   let p8:=nn (fun hu=>k366 hu p3 a1 a3 a4)
   let p9:=fun hu=>k314 hu a4
   let p10:=nn (fun hu=>k347 p8 hu p9)
   let p11:=fun hu=>k240 hu p10
   let p12:=fun hu=>k332 hu
   let p13:=nn (fun hu=>k13 p11 p12 hu)
   let p14:=fun hu=>k301 p13 hu
   let p15:=nn (fun hu=>k58 hu p7 p14)
   let p16:=fun hu=>k102 p15 hu
   let p17:=fun hu=>k331 hu
   let p18:=nn (fun hu=>k65 p16 p17 hu)
   let p19:=fun hu=>k213 hu p18
   let p20:=nn (fun hu=>k24 p0 hu p19)
   let p21:=fun hu=>k227 hu p20
   let p22:=fun hu=>k326 hu
   let p23:=nn (fun hu=>k360 p8 a2 p21 hu a4)
   let p24:=fun hu=>k89 p23 hu
   let p25:=nn (fun hu=>k55 p22 p24 hu)
   let p26:=fun hu=>k132 hu p25
   let p27:=nn (fun hu=>k15 hu p21 p26)
   let p28:=fun hu=>k182 p27 hu
   let p29:=fun hu=>k232 p23 hu
   let p30:=fun hu=>k163 hu p3
   let p31:=fun hu=>k87 p20 hu
   let p32:=nn (fun hu=>k52 p30 p31 hu)
   let p33:=fun hu=>k321 p32 hu
   let p34:=fun hu=>k359 hu p33 a0
   let p35:=nn (fun hu=>k59 a1 hu p33)
   let p36:=fun hu=>k200 hu p35
   let p37:=nn (fun hu=>k35 p34 p36 hu)
   let p38:=fun hu=>k190 p37 hu
   k42 p28 p29 p38
  have k368:c 13 = 1 → c 1 ≠ 0 → c 15 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k95 a0 hu
   let p2:=nn (fun hu=>k19 a2 p1 hu)
   let p3:=fun hu=>k303 hu p2
   let p4:=nn (fun hu=>k7 hu p0 p3)
   let p5:=fun hu=>k258 p4 hu
   let p6:=fun hu=>k246 hu a3
   let p7:=nn (fun hu=>k25 p5 hu p6)
   let p8:=fun hu=>k92 p7 hu
   let p9:=fun hu=>k251 p2 hu
   let p10:=nn (fun hu=>k28 hu p8 p9)
   let p11:=fun hu=>k169 p10 hu
   let p12:=fun hu=>k314 hu a3
   let p13:=nn (fun hu=>k43 p11 hu p12)
   let p14:=fun hu=>k112 hu p13
   let p15:=fun hu=>k281 hu p10
   let p16:=fun hu=>k152 a0 hu
   let p17:=nn (fun hu=>k23 p15 p16 hu)
   let p18:=fun hu=>k101 hu p17
   k3 a1 p14 p18
  have k369:c 15 = 2 → c 13 ≠ 1 → c 1 ≠ 0 → c 26 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k303 hu a0
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k246 hu a4
   let p5:=nn (fun hu=>k25 p3 hu p4)
   let p6:=fun hu=>k92 p5 hu
   let p7:=fun hu=>k251 a0 hu
   let p8:=nn (fun hu=>k28 hu p6 p7)
   let p9:=fun hu=>k96 hu a0
   let p10:=nn (fun hu=>k17 hu a1 p9)
   let p11:=fun hu=>k231 p10 hu
   let p12:=fun hu=>k344 hu p11 a3 a1
   let p13:=nn (fun hu=>k3 a2 hu p12)
   let p14:=fun hu=>k112 p13 hu
   let p15:=fun hu=>k314 hu a4
   let p16:=nn (fun hu=>k43 hu p14 p15)
   k169 p8 p16
  have k370:c 43 ≠ 0 → c 50 ≠ 2 → c 15 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k367 hu a0 a1 a2 a3)
   let p1:=fun hu=>k194 p0 hu
   let p2:=nn (fun hu=>k66 p1 hu a1)
   let p3:=fun hu=>k142 hu p2
   let p4:=fun hu=>k249 hu a3
   let p5:=nn (fun hu=>k18 hu p3 p4)
   let p6:=fun hu=>k73 p5 hu
   let p7:=fun hu=>k314 hu a3
   let p8:=fun hu=>k347 hu p6 p7
   let p9:=fun hu=>k368 hu p8 a2 a3
   let p10:=fun hu=>k62 p0 hu
   let p11:=fun hu=>k211 hu p0
   let p12:=fun hu=>k325 hu
   let p13:=nn (fun hu=>k57 p11 p12 hu)
   let p14:=fun hu=>k285 hu p13
   let p15:=fun hu=>k369 hu p9 p8 p14 a3
   let p16:=nn (fun hu=>k349 p9 p8 a0 hu p10 p15 p7)
   let p17:=fun hu=>k317 p16 hu
   let p18:=fun hu=>k16 p16 hu
   let p19:=fun hu=>k365 p9 p18 hu p8 a3
   k59 a0 p17 p19
  have k371:c 1 ≠ 0 → c 50 ≠ 2 → c 15 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k368 hu a0 a2 a3
   let p1:=fun hu=>k326 hu
   let p2:=nn (fun hu=>k370 hu a1 a2 a3)
   let p3:=fun hu=>k314 hu a3
   let p4:=fun hu=>k361 hu a0 p3
   let p5:=nn (fun hu=>k363 p2 p4 a1 hu a3)
   let p6:=fun hu=>k131 p5 hu
   let p7:=nn (fun hu=>k55 p1 p6 hu)
   let p8:=fun hu=>k90 hu p7
   let p9:=nn (fun hu=>k17 hu p0 p8)
   let p10:=fun hu=>k151 p9 hu
   let p11:=fun hu=>k231 p9 hu
   let p12:=fun hu=>k183 p5 hu
   let p13:=nn (fun hu=>k42 p11 p12 hu)
   let p14:=fun hu=>k343 p13 hu p0
   let p15:=nn (fun hu=>k3 a0 hu p14)
   let p16:=fun hu=>k100 p15 hu
   let p17:=nn (fun hu=>k23 p10 p16 hu)
   let p18:=fun hu=>k112 p15 hu
   let p19:=nn (fun hu=>k43 hu p18 p3)
   let p20:=fun hu=>k169 hu p19
   let p21:=fun hu=>k190 hu p13
   let p22:=fun hu=>k369 hu p0 a0 p21 a3
   k345 p17 p20 p0 p22
  have k372:c 50 ≠ 2 → c 15 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k326 hu
   let p1:=nn (fun hu=>k371 hu a0 a1 a2)
   let p2:=fun hu=>k330 hu
   let p3:=fun hu=>k314 hu a2
   let p4:=nn (fun hu=>k347 p1 hu p3)
   let p5:=fun hu=>k73 hu p4
   let p6:=fun hu=>k249 hu a2
   let p7:=nn (fun hu=>k18 p5 hu p6)
   let p8:=fun hu=>k274 p7 hu
   let p9:=fun hu=>k240 hu p4
   let p10:=fun hu=>k332 hu
   let p11:=nn (fun hu=>k13 p9 p10 hu)
   let p12:=fun hu=>k301 p11 hu
   let p13:=nn (fun hu=>k58 hu p8 p12)
   let p14:=fun hu=>k102 p13 hu
   let p15:=fun hu=>k331 hu
   let p16:=nn (fun hu=>k65 p14 p15 hu)
   let p17:=fun hu=>k213 hu p16
   let p18:=nn (fun hu=>k24 p2 hu p17)
   let p19:=fun hu=>k227 hu p18
   let p20:=nn (fun hu=>k360 p1 a0 p19 hu a2)
   let p21:=fun hu=>k89 p20 hu
   let p22:=nn (fun hu=>k370 hu a0 a1 a2)
   let p23:=fun hu=>k316 hu p22
   let p24:=nn (fun hu=>k15 p23 p19 hu)
   let p25:=fun hu=>k132 p24 hu
   k55 p0 p21 p25
  have k373:c 42 = 0 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k166 hu a0
   let p2:=nn (fun hu=>k52 p1 hu a1)
   let p3:=fun hu=>k87 hu p2
   let p4:=fun hu=>k102 a0 hu
   let p5:=fun hu=>k331 hu
   let p6:=nn (fun hu=>k65 p4 p5 hu)
   let p7:=fun hu=>k213 hu p6
   k24 p0 p3 p7
  have k374:c 26 = 2 → c 43 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k285 a0 hu
   let p2:=nn (fun hu=>k57 hu p0 p1)
   let p3:=fun hu=>k211 p2 hu
   let p4:=fun hu=>k201 a0 hu
   let p5:=nn (fun hu=>k59 a1 hu p4)
   let p6:=fun hu=>k264 p5 hu
   k61 p3 p6 a2
  have k375:c 1 ≠ 0 → c 12 ≠ 1 → c 15 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k372 hu a2 a3)
   let p1:=fun hu=>k368 hu a0 a2 a3
   let p2:=nn (fun hu=>k357 p0 a1 p1 hu a3)
   let p3:=nn (fun hu=>k369 p2 p1 a0 hu a3)
   let p4:=fun hu=>k165 hu p0
   let p5:=fun hu=>k356 hu p4 a1
   let p6:=fun hu=>k196 hu p0
   k374 p3 p5 p6
  have k376:c 32 = 0 → c 42 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k73 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a2)
   let p2:=fun hu=>k274 p1 hu
   let p3:=fun hu=>k240 hu a0
   let p4:=fun hu=>k332 hu
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k301 p5 hu
   k58 a1 p2 p6
  have k377:c 15 ≠ 0 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k372 hu a0 a1)
   let p1:=fun hu=>k165 hu p0
   let p2:=fun hu=>k373 hu p1
   let p3:=fun hu=>k249 hu a1
   let p4:=fun hu=>k376 hu p2 p3
   let p5:=fun hu=>k314 hu a1
   let p6:=fun hu=>k347 hu p4 p5
   let p7:=fun hu=>k368 hu p6 a0 a1
   let p8:=fun hu=>k326 hu
   let p9:=nn (fun hu=>k375 p6 hu a0 a1)
   let p10:=fun hu=>k131 p9 hu
   let p11:=nn (fun hu=>k55 p8 p10 hu)
   let p12:=fun hu=>k90 hu p11
   let p13:=nn (fun hu=>k17 hu p7 p12)
   let p14:=fun hu=>k151 p13 hu
   let p15:=fun hu=>k231 p13 hu
   let p16:=fun hu=>k183 p9 hu
   let p17:=nn (fun hu=>k42 p15 p16 hu)
   let p18:=fun hu=>k343 p17 hu p7
   let p19:=nn (fun hu=>k3 p6 hu p18)
   let p20:=fun hu=>k100 p19 hu
   let p21:=nn (fun hu=>k23 p14 p20 hu)
   let p22:=fun hu=>k112 p19 hu
   let p23:=nn (fun hu=>k43 hu p22 p5)
   let p24:=fun hu=>k169 hu p23
   let p25:=fun hu=>k190 hu p17
   let p26:=fun hu=>k369 hu p7 p6 p25 a1
   k345 p21 p24 p7 p26
  have k378:c 13 ≠ 1 → c 50 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k326 hu
   let p1:=nn (fun hu=>k377 hu a2)
   let p2:=fun hu=>k20 p1 hu
   let p3:=nn (fun hu=>k357 a1 hu a0 p2 a2)
   let p4:=fun hu=>k131 p3 hu
   let p5:=fun hu=>k94 hu p1
   let p6:=nn (fun hu=>k17 p5 a0 hu)
   let p7:=fun hu=>k90 p6 hu
   k55 p0 p4 p7
  have k379:c 37 = 0 → c 40 ≠ 2 → c 28 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=nn (fun hu=>k56 p0 hu a1)
   let p2:=fun hu=>k192 hu p1
   let p3:=fun hu=>k323 hu a0
   let p4:=nn (fun hu=>k10 p3 a3 hu)
   let p5:=fun hu=>k135 p4 hu
   k38 a2 p2 p5
  have k380:c 40 ≠ 2 → c 28 ≠ 0 → c 8 ≠ 1 → c 16 ≠ 0 → c 34 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k379 hu a0 a1 a2
   let p1:=nn (fun hu=>k53 p0 hu a5)
   let p2:=fun hu=>k268 p1 hu
   let p3:=nn (fun hu=>k56 hu p2 a0)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k149 hu p1
   let p6:=nn (fun hu=>k21 a3 p5 hu)
   let p7:=fun hu=>k83 p6 hu
   k48 p4 a4 p7
  have k381:c 35 = 1 → c 47 ≠ 2 → c 37 ≠ 2 → c 52 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=fun hu=>k255 a0 hu
   let p2:=fun hu=>k226 hu a4
   let p3:=nn (fun hu=>k60 hu p1 p2)
   let p4:=fun hu=>k125 p3 hu
   let p5:=nn (fun hu=>k68 p4 hu a3)
   let p6:=fun hu=>k176 hu p5
   let p7:=fun hu=>k119 hu a4
   let p8:=nn (fun hu=>k8 hu p6 p7)
   let p9:=fun hu=>k84 p8 hu
   let p10:=fun hu=>k271 hu p5
   let p11:=fun hu=>k77 hu a0
   let p12:=fun hu=>k297 hu a4
   let p13:=nn (fun hu=>k11 hu p11 p12)
   let p14:=fun hu=>k219 p13 hu
   let p15:=fun hu=>k215 hu a0
   let p16:=nn (fun hu=>k380 hu p9 p10 p14 p15 a2)
   let p17:=fun hu=>k288 hu p16
   let p18:=nn (fun hu=>k54 hu p0 p17)
   let p19:=fun hu=>k137 p18 hu
   let p20:=fun hu=>k193 hu p16
   let p21:=nn (fun hu=>k38 p9 hu p20)
   let p22:=fun hu=>k236 p21 hu
   k64 p19 p22 a1
  have k382:c 28 = 1 → c 46 ≠ 2 → c 20 ≠ 2 → c 35 ≠ 0 → c 47 ≠ 2 → c 25 ≠ 2 → c 52 ≠ 2 → c 11 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=nn (fun hu=>k64 hu p0 a4)
   let p2:=fun hu=>k105 hu p1
   let p3:=nn (fun hu=>k26 p2 hu a2)
   let p4:=fun hu=>k80 p3 hu
   let p5:=nn (fun hu=>k34 hu p4 a5)
   let p6:=nn (fun hu=>k338 p5 hu a3 a2)
   let p7:=fun hu=>k85 hu a0
   let p8:=nn (fun hu=>k8 hu p7 a8)
   let p9:=fun hu=>k175 p8 hu
   let p10:=nn (fun hu=>k68 p9 hu a6)
   let p11:=fun hu=>k158 hu p10
   let p12:=nn (fun hu=>k63 hu p11 a1)
   let p13:=fun hu=>k144 hu p12
   let p14:=nn (fun hu=>k14 p13 hu a7)
   k147 p6 p14
  have k383:c 28 = 0 → c 35 = 2 → c 47 ≠ 2 → c 25 ≠ 2 → c 52 ≠ 2 → c 11 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k235 a0 hu
   let p1:=nn (fun hu=>k64 p0 hu a2)
   let p2:=fun hu=>k106 hu p1
   let p3:=fun hu=>k174 hu a1
   let p4:=nn (fun hu=>k26 hu p2 p3)
   let p5:=fun hu=>k79 p4 hu
   let p6:=nn (fun hu=>k34 p5 hu a3)
   let p7:=fun hu=>k210 hu p6
   let p8:=fun hu=>k299 hu a1
   let p9:=nn (fun hu=>k6 hu p7 p8)
   let p10:=fun hu=>k84 hu a0
   let p11:=nn (fun hu=>k8 p10 hu a6)
   let p12:=fun hu=>k176 p11 hu
   let p13:=nn (fun hu=>k68 hu p12 a4)
   let p14:=fun hu=>k157 hu p13
   let p15:=fun hu=>k280 a1 hu
   let p16:=nn (fun hu=>k63 p14 hu p15)
   let p17:=fun hu=>k145 hu p16
   let p18:=nn (fun hu=>k14 hu p17 a5)
   k146 p9 p18
  have k384:c 35 ≠ 0 → c 47 ≠ 2 → c 39 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k161 hu a2
   let p1:=nn (fun hu=>k377 hu a3)
   let p2:=fun hu=>k309 p1 hu
   let p3:=fun hu=>k336 hu
   let p4:=nn (fun hu=>k67 p2 p3 hu)
   let p5:=fun hu=>k130 hu p4
   let p6:=fun hu=>k297 hu a4
   let p7:=fun hu=>k352 a2 a0 a1 p5 hu p6
   let p8:=fun hu=>k381 hu a1 p0 p7 a4
   let p9:=nn (fun hu=>k50 a0 p8 hu)
   let p10:=fun hu=>k174 hu p9
   let p11:=fun hu=>k110 p9 hu
   let p12:=fun hu=>k322 hu a2
   let p13:=fun hu=>k351 hu p10 p11 p12 p0 a0 a1 p5
   let p14:=fun hu=>k119 hu a4
   let p15:=fun hu=>k383 hu p9 a1 p12 p7 p5 p14
   let p16:=fun hu=>k280 p9 hu
   let p17:=fun hu=>k382 hu p16 p10 a0 a1 p12 p7 p5 p14
   let p18:=nn (fun hu=>k38 p15 p17 hu)
   let p19:=fun hu=>k135 hu p18
   let p20:=nn (fun hu=>k10 p13 hu p19)
   let p21:=fun hu=>k324 p20 hu
   let p22:=fun hu=>k230 hu a2
   let p23:=fun hu=>k341 hu p21 p22
   let p24:=fun hu=>k129 p20 hu
   let p25:=nn (fun hu=>k14 hu p24 p5)
   let p26:=fun hu=>k146 hu p25
   let p27:=fun hu=>k299 hu p9
   let p28:=nn (fun hu=>k6 p26 hu p27)
   let p29:=fun hu=>k210 p28 hu
   let p30:=nn (fun hu=>k355 p20 hu p23 p29 p21 a0 a1 p5 p16)
   let p31:=nn (fun hu=>k34 hu p29 p12)
   k289 p30 p31
  have k385:c 28 = 2 → c 8 ≠ 0 → c 16 ≠ 1 → c 34 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k135 hu a0
   let p1:=nn (fun hu=>k10 a1 hu p0)
   let p2:=fun hu=>k324 p1 hu
   let p3:=fun hu=>k341 hu p2 a4
   let p4:=fun hu=>k193 a0 hu
   let p5:=fun hu=>k340 hu p4 p2 a3
   k21 p3 a2 p5
  have k386:c 47 ≠ 2 → c 39 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k384 hu a0 a1 a2 a3)
   let p1:=fun hu=>k254 p0 hu
   let p2:=fun hu=>k226 hu a3
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k126 p3 hu
   let p5:=nn (fun hu=>k377 hu a2)
   let p6:=fun hu=>k309 p5 hu
   let p7:=fun hu=>k336 hu
   let p8:=nn (fun hu=>k67 p6 p7 hu)
   let p9:=fun hu=>k130 hu p8
   let p10:=fun hu=>k342 p0 p9 hu a3
   let p11:=nn (fun hu=>k68 hu p4 p10)
   let p12:=fun hu=>k175 hu p11
   let p13:=fun hu=>k119 hu a3
   let p14:=nn (fun hu=>k8 p12 hu p13)
   let p15:=fun hu=>k85 p14 hu
   let p16:=fun hu=>k270 hu p11
   let p17:=fun hu=>k76 hu p0
   let p18:=fun hu=>k297 hu a3
   let p19:=nn (fun hu=>k11 p17 hu p18)
   let p20:=fun hu=>k220 p19 hu
   let p21:=fun hu=>k214 hu p0
   let p22:=fun hu=>k230 hu a1
   let p23:=fun hu=>k385 hu p16 p20 p21 p22
   let p24:=nn (fun hu=>k38 hu p15 p23)
   let p25:=fun hu=>k191 p24 hu
   let p26:=fun hu=>k108 p0 hu
   let p27:=fun hu=>k235 p24 hu
   let p28:=nn (fun hu=>k64 p27 hu a0)
   let p29:=fun hu=>k138 hu p28
   let p30:=nn (fun hu=>k54 p26 p29 hu)
   let p31:=fun hu=>k288 p30 hu
   let p32:=nn (fun hu=>k56 p25 hu p31)
   let p33:=fun hu=>k268 hu p32
   let p34:=fun hu=>k341 hu p33 p22
   let p35:=fun hu=>k340 hu p31 p33 p21
   k21 p34 p20 p35
  have k387:c 7 = 1 → c 23 ≠ 2 → c 20 ≠ 2 → c 25 ≠ 2 → c 52 ≠ 2 → c 11 ≠ 2 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k115 a0 hu
   let p1:=nn (fun hu=>k30 hu p0 a1)
   let p2:=fun hu=>k289 p1 hu
   let p3:=nn (fun hu=>k34 p2 hu a3)
   let p4:=fun hu=>k210 hu p3
   let p5:=fun hu=>k80 hu p3
   let p6:=nn (fun hu=>k26 hu p5 a2)
   let p7:=fun hu=>k172 p6 hu
   let p8:=fun hu=>k176 a0 hu
   let p9:=nn (fun hu=>k68 hu p8 a4)
   let p10:=fun hu=>k125 hu p9
   let p11:=nn (fun hu=>k60 p10 hu a6)
   let p12:=fun hu=>k255 hu p11
   let p13:=nn (fun hu=>k50 p7 p12 hu)
   let p14:=fun hu=>k299 hu p13
   let p15:=nn (fun hu=>k6 hu p4 p14)
   let p16:=fun hu=>k146 p15 hu
   let p17:=fun hu=>k157 hu p9
   let p18:=fun hu=>k280 p13 hu
   let p19:=nn (fun hu=>k63 p17 hu p18)
   let p20:=fun hu=>k145 hu p19
   k14 p16 p20 a5
  have k388:c 39 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k386 hu a0 a1 a2)
   let p1:=fun hu=>k208 hu p0
   let p2:=fun hu=>k107 hu p0
   let p3:=fun hu=>k322 hu a0
   let p4:=nn (fun hu=>k377 hu a1)
   let p5:=fun hu=>k309 p4 hu
   let p6:=fun hu=>k336 hu
   let p7:=nn (fun hu=>k67 p5 p6 hu)
   let p8:=fun hu=>k130 hu p7
   let p9:=fun hu=>k339 p0 p8 hu a2
   let p10:=fun hu=>k226 hu a2
   let p11:=fun hu=>k387 hu p1 p2 p3 p9 p8 p10
   let p12:=fun hu=>k119 hu a2
   let p13:=nn (fun hu=>k8 hu p11 p12)
   let p14:=fun hu=>k114 p13 hu
   let p15:=nn (fun hu=>k30 p14 hu p1)
   let p16:=fun hu=>k290 p15 hu
   let p17:=nn (fun hu=>k34 hu p16 p3)
   let p18:=fun hu=>k175 p13 hu
   let p19:=nn (fun hu=>k68 p18 hu p9)
   let p20:=fun hu=>k126 hu p19
   let p21:=nn (fun hu=>k60 hu p20 p10)
   let p22:=fun hu=>k254 hu p21
   let p23:=nn (fun hu=>k338 p17 hu p22 p2)
   let p24:=fun hu=>k147 p23 hu
   let p25:=nn (fun hu=>k14 hu p24 p8)
   let p26:=fun hu=>k144 p25 hu
   let p27:=fun hu=>k158 hu p19
   let p28:=fun hu=>k79 hu p17
   let p29:=nn (fun hu=>k26 p28 hu p2)
   let p30:=fun hu=>k173 p29 hu
   let p31:=nn (fun hu=>k50 p22 p30 hu)
   let p32:=fun hu=>k280 p31 hu
   k63 p26 p27 p32
  have k389:c 36 ≠ 2 → c 1 ≠ 0 → c 50 ≠ 2 → c 12 ≠ 1 → c 13 ≠ 1 → c 15 ≠ 2 → c 31 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k356 hu a0 a3
   let p1:=fun hu=>k348 hu a4 a1 a3 a5 a6
   let p2:=nn (fun hu=>k59 p0 hu p1)
   let p3:=fun hu=>k320 hu p2
   let p4:=nn (fun hu=>k52 hu p3 a0)
   let p5:=fun hu=>k163 p4 hu
   let p6:=nn (fun hu=>k349 a4 a1 p0 a3 hu a5 a6)
   let p7:=fun hu=>k62 hu p6
   let p8:=fun hu=>k362 hu p7 a7
   k66 p5 p8 a2
  have k390:c 1 ≠ 0 → c 12 ≠ 1 → c 13 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k314 hu a3
   let p1:=fun hu=>k361 hu a0 p0
   let p2:=fun hu=>k378 a2 hu a3
   let p3:=fun hu=>k363 hu p1 p2 a1 a3
   let p4:=nn (fun hu=>k377 hu a3)
   let p5:=fun hu=>k20 p4 hu
   let p6:=nn (fun hu=>k349 a2 a0 p3 a1 hu p5 p0)
   let p7:=fun hu=>k62 hu p6
   let p8:=fun hu=>k122 hu a3
   let p9:=fun hu=>k362 hu p7 p8
   let p10:=nn (fun hu=>k66 hu p9 p2)
   let p11:=fun hu=>k141 hu p10
   let p12:=fun hu=>k249 hu a3
   let p13:=nn (fun hu=>k18 p11 hu p12)
   let p14:=fun hu=>k274 p13 hu
   let p15:=nn (fun hu=>k389 hu a0 p2 a1 a2 p5 p0 p8)
   let p16:=fun hu=>k168 p15 hu
   let p17:=nn (fun hu=>k58 hu p14 p16)
   let p18:=fun hu=>k300 hu p17
   let p19:=fun hu=>k332 hu
   let p20:=fun hu=>k74 p13 hu
   let p21:=nn (fun hu=>k44 p1 p20 hu)
   let p22:=fun hu=>k241 hu p21
   k13 p18 p19 p22
  have k391:c 53 = 2 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k326 hu
   let p1:=fun hu=>k388 hu a0 a1
   let p2:=nn (fun hu=>k55 p0 hu p1)
   let p3:=fun hu=>k131 hu p2
   let p4:=fun hu=>k89 hu p2
   let p5:=nn (fun hu=>k377 hu a0)
   let p6:=fun hu=>k20 p5 hu
   let p7:=fun hu=>k357 hu p3 p4 p6 a0
   let p8:=fun hu=>k360 hu p7 p3 p4 a0
   k390 p8 p3 p4 a0
  have k392:c 45 = 0 → c 29 ≠ 0 → c 50 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k194 a0 hu
   let p1:=nn (fun hu=>k66 p0 hu a2)
   let p2:=fun hu=>k203 hu p1
   let p3:=fun hu=>k97 hu a0
   let p4:=fun hu=>k335 hu
   let p5:=nn (fun hu=>k27 p3 p4 hu)
   let p6:=fun hu=>k311 p5 hu
   k40 a1 p2 p6
  have k393:c 30 = 0 → c 1 = 0 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k178 hu a0
   let p1:=fun hu=>k123 a1 hu
   let p2:=fun hu=>k329 hu
   let p3:=nn (fun hu=>k37 p1 p2 hu)
   let p4:=fun hu=>k253 hu p3
   let p5:=nn (fun hu=>k4 p0 hu p4)
   let p6:=fun hu=>k99 a1 hu
   let p7:=fun hu=>k231 hu a0
   let p8:=nn (fun hu=>k17 p7 a2 hu)
   let p9:=fun hu=>k153 p8 hu
   let p10:=nn (fun hu=>k23 p6 hu p9)
   k155 p5 p10
  have k394:c 13 = 2 → c 43 ≠ 2 → c 30 ≠ 0 → c 26 ≠ 2 → c 31 ≠ 0 → c 17 ≠ 0 → c 50 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k233 a0 hu
   let p1:=nn (fun hu=>k42 a2 hu p0)
   let p2:=fun hu=>k189 hu p1
   let p3:=nn (fun hu=>k35 hu p2 a3)
   let p4:=nn (fun hu=>k359 p3 a1 hu)
   let p5:=nn (fun hu=>k392 p4 hu a6)
   let p6:=fun hu=>k120 p5 hu
   let p7:=nn (fun hu=>k71 p6 hu a7)
   let p8:=fun hu=>k245 hu p7
   let p9:=fun hu=>k197 p5 hu
   let p10:=fun hu=>k328 hu
   let p11:=nn (fun hu=>k47 p9 p10 hu)
   let p12:=fun hu=>k305 hu p11
   let p13:=nn (fun hu=>k25 hu p8 p12)
   let p14:=fun hu=>k91 p13 hu
   let p15:=fun hu=>k153 a0 hu
   let p16:=nn (fun hu=>k23 a5 hu p15)
   let p17:=fun hu=>k282 p16 hu
   let p18:=fun hu=>k313 hu p7
   let p19:=nn (fun hu=>k43 a4 p18 hu)
   let p20:=fun hu=>k171 hu p19
   k28 p14 p17 p20
  have k395:c 29 = 0 → c 22 ≠ 1 → c 31 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=nn (fun hu=>k71 p0 hu a3)
   let p2:=fun hu=>k245 hu p1
   let p3:=fun hu=>k197 a0 hu
   let p4:=fun hu=>k328 hu
   let p5:=nn (fun hu=>k47 p3 p4 hu)
   let p6:=fun hu=>k305 hu p5
   let p7:=nn (fun hu=>k25 hu p2 p6)
   let p8:=fun hu=>k91 p7 hu
   let p9:=fun hu=>k313 hu p1
   let p10:=nn (fun hu=>k43 a2 p9 hu)
   let p11:=fun hu=>k171 hu p10
   k28 p8 a1 p11
  have k396:c 43 ≠ 2 → c 15 ≠ 2 → c 1 = 0 → c 50 ≠ 2 → c 39 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k89 hu a4
   let p1:=fun hu=>k393 hu a2 p0
   let p2:=fun hu=>k358 hu a2 p0
   let p3:=fun hu=>k111 a2 hu
   let p4:=fun hu=>k99 a2 hu
   let p5:=fun hu=>k394 hu a0 p1 p2 p3 p4 a3 a5
   let p6:=nn (fun hu=>k17 hu p0 p5)
   let p7:=fun hu=>k94 p6 hu
   let p8:=nn (fun hu=>k19 p7 hu a1)
   let p9:=fun hu=>k250 p8 hu
   let p10:=fun hu=>k395 hu p9 p3 a5
   let p11:=fun hu=>k392 hu p10 a3
   let p12:=fun hu=>k359 hu a0 p11
   let p13:=nn (fun hu=>k35 p12 hu p2)
   let p14:=fun hu=>k200 p13 hu
   let p15:=nn (fun hu=>k59 hu p14 a0)
   let p16:=fun hu=>k316 hu p15
   let p17:=fun hu=>k131 hu a4
   let p18:=fun hu=>k189 p13 hu
   let p19:=nn (fun hu=>k42 p1 p18 hu)
   let p20:=fun hu=>k184 hu p19
   k15 p16 p17 p20
  have k397:c 50 = 0 → c 36 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k141 hu a0
   let p1:=fun hu=>k373 hu a1
   let p2:=fun hu=>k163 hu a0
   let p3:=nn (fun hu=>k52 p2 hu a1)
   let p4:=fun hu=>k167 p3 hu
   let p5:=nn (fun hu=>k58 p1 p4 hu)
   let p6:=fun hu=>k275 hu p5
   let p7:=nn (fun hu=>k18 p0 hu p6)
   let p8:=fun hu=>k376 hu p1 p6
   let p9:=nn (fun hu=>k44 p8 hu a2)
   k74 p7 p9
  have k398:c 15 ≠ 2 → c 1 = 0 → c 50 ≠ 2 → c 39 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k99 a1 hu
   let p1:=nn (fun hu=>k396 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k321 hu p1
   let p3:=fun hu=>k217 hu a1
   let p4:=fun hu=>k327 hu
   let p5:=nn (fun hu=>k2 p3 p4 hu)
   let p6:=fun hu=>k239 p5 hu
   let p7:=fun hu=>k397 hu p2 p6
   let p8:=nn (fun hu=>k66 p7 hu a2)
   let p9:=fun hu=>k195 hu p8
   let p10:=fun hu=>k265 p1 hu
   let p11:=nn (fun hu=>k61 hu p9 p10)
   let p12:=nn (fun hu=>k392 p11 hu a2)
   let p13:=fun hu=>k111 a1 hu
   let p14:=nn (fun hu=>k395 p12 hu p13 a4)
   let p15:=fun hu=>k282 hu p14
   let p16:=fun hu=>k29 hu p14
   let p17:=fun hu=>k89 hu a3
   let p18:=fun hu=>k345 hu p16 p17 a0
   k23 p0 p15 p18
  have k399:c 29 = 0 → c 19 ≠ 0 → c 31 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k395 a0 hu a2 a3)
   let p1:=fun hu=>k92 hu p0
   let p2:=fun hu=>k197 a0 hu
   let p3:=fun hu=>k328 hu
   let p4:=nn (fun hu=>k47 p2 p3 hu)
   let p5:=fun hu=>k305 hu p4
   k25 a1 p1 p5
  have k400:c 43 = 2 → c 45 ≠ 0 → c 32 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=nn (fun hu=>k61 a1 hu p0)
   let p2:=fun hu=>k321 hu a0
   let p3:=fun hu=>k397 hu p2 a2
   let p4:=nn (fun hu=>k66 p3 hu a3)
   k195 p1 p4
  have k401:c 1 = 0 → c 50 ≠ 2 → c 39 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k333 hu
   let p1:=nn (fun hu=>k398 hu a0 a1 a2 a3)
   let p2:=fun hu=>k303 hu p1
   let p3:=nn (fun hu=>k7 hu p0 p2)
   let p4:=fun hu=>k258 p3 hu
   let p5:=fun hu=>k111 a0 hu
   let p6:=fun hu=>k399 hu p4 p5 a3
   let p7:=fun hu=>k392 hu p6 a1
   let p8:=fun hu=>k217 hu a0
   let p9:=fun hu=>k327 hu
   let p10:=nn (fun hu=>k2 p8 p9 hu)
   let p11:=fun hu=>k239 p10 hu
   let p12:=fun hu=>k400 hu p7 p11 a1
   let p13:=fun hu=>k359 hu p12 p7
   let p14:=fun hu=>k89 hu a2
   let p15:=fun hu=>k358 hu a0 p14
   let p16:=nn (fun hu=>k35 p13 hu p15)
   let p17:=fun hu=>k200 p16 hu
   let p18:=nn (fun hu=>k59 hu p17 p12)
   let p19:=fun hu=>k316 hu p18
   let p20:=fun hu=>k131 hu a2
   let p21:=fun hu=>k393 hu a0 p14
   let p22:=fun hu=>k189 p16 hu
   let p23:=nn (fun hu=>k42 p21 p22 hu)
   let p24:=fun hu=>k184 hu p23
   k15 p19 p20 p24
  have k402:c 30 = 2 → c 26 ≠ 0 → c 43 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k184 hu a0
   let p1:=nn (fun hu=>k15 hu a3 p0)
   let p2:=fun hu=>k316 p1 hu
   let p3:=fun hu=>k190 hu a0
   let p4:=nn (fun hu=>k35 a1 hu p3)
   let p5:=fun hu=>k200 p4 hu
   k59 p2 p5 a2
  have k403:c 13 = 0 → c 17 ≠ 1 → c 30 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k42 p0 hu a2)
   let p2:=fun hu=>k179 hu p1
   let p3:=fun hu=>k151 a0 hu
   let p4:=nn (fun hu=>k23 p3 a1 hu)
   let p5:=fun hu=>k156 hu p4
   let p6:=nn (fun hu=>k4 hu p2 p5)
   let p7:=fun hu=>k260 p6 hu
   let p8:=fun hu=>k334 hu
   let p9:=fun hu=>k189 hu p1
   let p10:=nn (fun hu=>k35 a3 p9 hu)
   let p11:=fun hu=>k223 hu p10
   k5 p7 p8 p11
  have k404:c 19 = 0 → c 29 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k244 a0 hu
   let p1:=nn (fun hu=>k71 p0 hu a2)
   let p2:=fun hu=>k121 hu p1
   let p3:=fun hu=>k304 a0 hu
   let p4:=fun hu=>k328 hu
   let p5:=nn (fun hu=>k47 p3 p4 hu)
   let p6:=fun hu=>k198 hu p5
   k40 a1 p2 p6
  have k405:c 19 = 1 → c 22 ≠ 0 → c 31 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k245 a0 hu
   let p1:=nn (fun hu=>k71 hu p0 a3)
   let p2:=fun hu=>k312 hu p1
   let p3:=fun hu=>k92 a0 hu
   let p4:=nn (fun hu=>k28 a1 p3 hu)
   let p5:=fun hu=>k171 p4 hu
   k43 p2 a2 p5
  have k406:c 1 = 1 → c 30 ≠ 2 → c 26 ≠ 0 → c 19 ≠ 0 → c 13 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k100 a0 hu
   let p2:=fun hu=>k403 hu p1 a1 a2
   let p3:=nn (fun hu=>k17 p2 a4 hu)
   let p4:=fun hu=>k153 p3 hu
   let p5:=nn (fun hu=>k23 hu p1 p4)
   let p6:=fun hu=>k281 p5 hu
   let p7:=fun hu=>k112 a0 hu
   let p8:=fun hu=>k405 hu p6 p7 a5
   let p9:=nn (fun hu=>k25 a3 p8 hu)
   let p10:=fun hu=>k259 hu p9
   let p11:=nn (fun hu=>k7 hu p0 p10)
   let p12:=fun hu=>k302 p11 hu
   let p13:=fun hu=>k93 p9 hu
   let p14:=nn (fun hu=>k28 p6 hu p13)
   let p15:=fun hu=>k250 hu p14
   let p16:=fun hu=>k96 p3 hu
   k19 p12 p15 p16
  have k407:c 31 ≠ 1 → c 31 ≠ 2 → c 30 ≠ 2 → c 26 ≠ 0 → c 19 ≠ 0 → c 13 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k43 hu a0 a1)
   let p1:=fun hu=>k169 hu p0
   let p2:=fun hu=>k405 hu p1 a0 a6
   let p3:=nn (fun hu=>k25 a4 p2 hu)
   let p4:=fun hu=>k93 p3 hu
   let p5:=nn (fun hu=>k28 p1 hu p4)
   let p6:=fun hu=>k282 hu p5
   let p7:=fun hu=>k403 hu p6 a2 a3
   let p8:=nn (fun hu=>k17 p7 a5 hu)
   let p9:=fun hu=>k333 hu
   let p10:=fun hu=>k259 hu p3
   let p11:=nn (fun hu=>k7 hu p9 p10)
   let p12:=fun hu=>k302 p11 hu
   let p13:=fun hu=>k250 hu p5
   let p14:=nn (fun hu=>k19 p12 p13 hu)
   k96 p8 p14
  have k408:c 43 ≠ 2 → c 19 ≠ 0 → c 45 ≠ 0 → c 50 ≠ 2 → c 39 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k401 hu a3 a4 a5
   let p1:=fun hu=>k359 hu a0 a2
   let p2:=fun hu=>k131 hu a4
   let p3:=fun hu=>k402 hu p1 a0 p2
   let p4:=fun hu=>k89 hu a4
   let p5:=fun hu=>k406 hu p3 p1 a1 p4 a5
   let p6:=nn (fun hu=>k3 p0 p5 hu)
   let p7:=fun hu=>k113 p6 hu
   let p8:=nn (fun hu=>k407 hu p7 p3 p1 a1 p4 a5)
   let p9:=fun hu=>k313 p8 hu
   let p10:=nn (fun hu=>k71 hu p9 a5)
   let p11:=fun hu=>k247 hu p10
   let p12:=fun hu=>k361 hu p0 p7
   let p13:=fun hu=>k307 p8 hu
   let p14:=nn (fun hu=>k44 p12 p13 hu)
   let p15:=fun hu=>k75 hu p14
   let p16:=nn (fun hu=>k18 p11 hu p15)
   let p17:=fun hu=>k142 p16 hu
   let p18:=nn (fun hu=>k66 hu p17 a3)
   let p19:=fun hu=>k163 hu p18
   let p20:=fun hu=>k332 hu
   let p21:=fun hu=>k241 hu p14
   let p22:=nn (fun hu=>k13 hu p20 p21)
   let p23:=fun hu=>k300 p22 hu
   let p24:=fun hu=>k274 p16 hu
   let p25:=nn (fun hu=>k58 p23 p24 hu)
   let p26:=fun hu=>k168 hu p25
   let p27:=nn (fun hu=>k52 p19 hu p26)
   let p28:=fun hu=>k356 hu p26 p2
   let p29:=nn (fun hu=>k59 p28 hu a0)
   k320 p27 p29
  have k409:c 43 = 2 → c 45 ≠ 0 → c 50 ≠ 2 → c 39 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k401 hu a2 a3 a4
   let p1:=fun hu=>k131 hu a3
   let p2:=fun hu=>k318 hu a0
   let p3:=nn (fun hu=>k15 hu p1 p2)
   let p4:=fun hu=>k182 p3 hu
   let p5:=fun hu=>k201 hu a0
   let p6:=fun hu=>k89 hu a3
   let p7:=fun hu=>k344 hu p4 p5 p6
   let p8:=nn (fun hu=>k3 p0 hu p7)
   let p9:=fun hu=>k112 p8 hu
   let p10:=nn (fun hu=>k400 a0 a1 hu a2)
   let p11:=fun hu=>k308 hu p10
   let p12:=nn (fun hu=>k43 hu p9 p11)
   let p13:=fun hu=>k312 p12 hu
   let p14:=fun hu=>k265 a0 hu
   let p15:=nn (fun hu=>k61 a1 hu p14)
   let p16:=fun hu=>k195 p15 hu
   let p17:=nn (fun hu=>k66 hu p16 a2)
   let p18:=fun hu=>k141 hu p17
   let p19:=fun hu=>k75 hu p10
   let p20:=nn (fun hu=>k18 p18 hu p19)
   let p21:=fun hu=>k248 p20 hu
   k71 p13 p21 a4
  have k410:c 43 ≠ 2 → c 45 ≠ 0 → c 53 ≠ 2 → c 50 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k408 a0 hu a1 a3 a4 a2)
   let p1:=nn (fun hu=>k404 p0 hu a2)
   let p2:=fun hu=>k202 p1 hu
   let p3:=fun hu=>k41 p1 hu
   let p4:=fun hu=>k362 hu a1 p3
   k66 p2 p4 a3
  have k411:c 45 ≠ 0 → c 50 ≠ 2 → c 53 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k409 hu a0 a1 a3 a2
   k410 p0 a0 a2 a1 a3
  have k412:c 50 ≠ 2 → c 39 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k411 hu a0 a2 a1)
   let p1:=fun hu=>k263 hu p0
   let p2:=fun hu=>k401 hu a0 a1 a2
   let p3:=fun hu=>k89 hu a1
   let p4:=fun hu=>k131 hu a1
   let p5:=fun hu=>k62 p0 hu
   let p6:=nn (fun hu=>k392 p0 hu a0)
   let p7:=fun hu=>k120 p6 hu
   let p8:=nn (fun hu=>k71 p7 hu a2)
   let p9:=fun hu=>k245 hu p8
   let p10:=fun hu=>k197 p6 hu
   let p11:=fun hu=>k328 hu
   let p12:=nn (fun hu=>k47 p10 p11 hu)
   let p13:=fun hu=>k305 hu p12
   let p14:=nn (fun hu=>k25 hu p9 p13)
   let p15:=fun hu=>k258 hu p14
   let p16:=fun hu=>k333 hu
   let p17:=nn (fun hu=>k7 p15 p16 hu)
   let p18:=fun hu=>k303 p17 hu
   let p19:=nn (fun hu=>k349 p3 p2 p1 p4 p5 p18 hu)
   let p20:=fun hu=>k113 hu p19
   let p21:=nn (fun hu=>k3 p2 hu p20)
   let p22:=fun hu=>k100 p21 hu
   let p23:=fun hu=>k91 p14 hu
   let p24:=fun hu=>k345 hu p23 p3 p18
   let p25:=nn (fun hu=>k23 hu p22 p24)
   let p26:=fun hu=>k374 hu p1 p5
   let p27:=nn (fun hu=>k346 p25 hu p26 p3)
   let p28:=fun hu=>k188 hu p27
   let p29:=nn (fun hu=>k35 p28 hu p26)
   let p30:=fun hu=>k200 p29 hu
   let p31:=fun hu=>k182 hu p27
   let p32:=nn (fun hu=>k15 p31 p4 hu)
   let p33:=fun hu=>k318 p32 hu
   k59 p1 p30 p33
  have k413:c 19 = 0 → c 1 ≠ 2 → c 17 ≠ 0 → c 13 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k91 a0 hu
   let p1:=fun hu=>k258 hu a0
   let p2:=fun hu=>k333 hu
   let p3:=nn (fun hu=>k7 p1 p2 hu)
   let p4:=fun hu=>k303 p3 hu
   let p5:=fun hu=>k345 hu p0 a3 p4
   let p6:=nn (fun hu=>k23 a2 hu p5)
   let p7:=fun hu=>k100 hu p6
   let p8:=nn (fun hu=>k3 hu p7 a1)
   let p9:=nn (fun hu=>k404 a0 hu a4)
   let p10:=fun hu=>k282 p6 hu
   let p11:=nn (fun hu=>k395 p9 p10 hu a4)
   k111 p8 p11
  have k414:c 29 = 0 → c 19 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=nn (fun hu=>k71 p0 hu a2)
   let p2:=fun hu=>k245 hu p1
   let p3:=fun hu=>k197 a0 hu
   let p4:=fun hu=>k328 hu
   let p5:=nn (fun hu=>k47 p3 p4 hu)
   let p6:=fun hu=>k305 hu p5
   k25 a1 p2 p6
  have k415:c 30 ≠ 0 → c 39 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k412 hu a1 a2)
   let p1:=fun hu=>k165 hu p0
   let p2:=fun hu=>k373 hu p1
   let p3:=fun hu=>k143 hu p0
   let p4:=fun hu=>k376 hu p2 p3
   let p5:=fun hu=>k131 hu a1
   let p6:=fun hu=>k356 hu p1 p5
   let p7:=fun hu=>k196 hu p0
   let p8:=fun hu=>k374 hu p6 p7
   let p9:=fun hu=>k89 hu a1
   let p10:=fun hu=>k344 hu a0 p8 p9
   let p11:=fun hu=>k346 hu a0 p8 p9
   let p12:=fun hu=>k413 hu p10 p11 p9 a2
   let p13:=fun hu=>k414 hu p12 a2
   let p14:=fun hu=>k204 hu p0
   let p15:=nn (fun hu=>k40 p13 hu p14)
   let p16:=fun hu=>k121 p15 hu
   let p17:=nn (fun hu=>k71 hu p16 a2)
   let p18:=fun hu=>k247 hu p17
   let p19:=nn (fun hu=>k18 p18 hu p3)
   let p20:=fun hu=>k74 p19 hu
   let p21:=nn (fun hu=>k44 p4 p20 hu)
   let p22:=fun hu=>k308 hu p21
   let p23:=fun hu=>k347 hu p4 p22
   let p24:=nn (fun hu=>k3 p23 hu p10)
   let p25:=fun hu=>k312 hu p17
   let p26:=nn (fun hu=>k43 p25 hu p22)
   k112 p24 p26
  have k416:c 39 = 1 → c 53 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k412 hu a0 a1)
   let p1:=fun hu=>k165 hu p0
   let p2:=fun hu=>k131 hu a0
   let p3:=fun hu=>k356 hu p1 p2
   let p4:=nn (fun hu=>k415 hu a0 a1)
   let p5:=fun hu=>k188 hu p4
   let p6:=fun hu=>k196 hu p0
   let p7:=fun hu=>k374 hu p3 p6
   let p8:=nn (fun hu=>k35 p5 hu p7)
   let p9:=fun hu=>k200 p8 hu
   let p10:=fun hu=>k182 hu p4
   let p11:=nn (fun hu=>k15 p10 p2 hu)
   let p12:=fun hu=>k318 p11 hu
   k59 p3 p9 p12
  have k417:c 47 = 2 → c 52 ≠ 0 → c 35 ≠ 0 → c 11 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k339 a0 a3 hu a4
   let p1:=nn (fun hu=>k68 a1 hu p0)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k119 hu a4
   let p4:=nn (fun hu=>k8 hu p2 p3)
   let p5:=fun hu=>k114 p4 hu
   let p6:=fun hu=>k208 hu a0
   let p7:=nn (fun hu=>k30 p5 hu p6)
   let p8:=fun hu=>k290 p7 hu
   let p9:=fun hu=>k326 hu
   let p10:=fun hu=>k391 hu a4
   let p11:=fun hu=>k416 hu p10
   let p12:=nn (fun hu=>k55 p9 p11 hu)
   let p13:=fun hu=>k322 hu p12
   let p14:=nn (fun hu=>k34 hu p8 p13)
   let p15:=fun hu=>k107 hu a0
   let p16:=nn (fun hu=>k338 p14 hu a2 p15)
   let p17:=fun hu=>k147 p16 hu
   let p18:=nn (fun hu=>k14 hu p17 a3)
   let p19:=fun hu=>k144 p18 hu
   let p20:=fun hu=>k158 hu p1
   let p21:=fun hu=>k79 hu p14
   let p22:=nn (fun hu=>k26 p21 hu p15)
   let p23:=fun hu=>k173 p22 hu
   let p24:=nn (fun hu=>k50 a2 p23 hu)
   let p25:=fun hu=>k280 p24 hu
   k63 p19 p20 p25
  have k418:c 52 ≠ 0 → c 35 ≠ 0 → c 11 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k417 hu a0 a1 a2 a3
   let p1:=fun hu=>k326 hu
   let p2:=fun hu=>k391 hu a3
   let p3:=fun hu=>k416 hu p2
   let p4:=nn (fun hu=>k55 p1 p3 hu)
   let p5:=fun hu=>k161 hu p4
   let p6:=fun hu=>k297 hu a3
   let p7:=fun hu=>k352 p4 a1 p0 a2 hu p6
   let p8:=fun hu=>k381 hu p0 p5 p7 a3
   let p9:=nn (fun hu=>k50 a1 p8 hu)
   let p10:=fun hu=>k174 hu p9
   let p11:=fun hu=>k110 p9 hu
   let p12:=fun hu=>k322 hu p4
   let p13:=fun hu=>k351 hu p10 p11 p12 p5 a1 p0 a2
   let p14:=nn (fun hu=>k68 a0 hu p7)
   let p15:=fun hu=>k271 hu p14
   let p16:=nn (fun hu=>k10 p13 p15 hu)
   let p17:=fun hu=>k119 hu a3
   let p18:=fun hu=>k383 hu p9 p0 p12 p7 a2 p17
   let p19:=fun hu=>k280 p9 hu
   let p20:=fun hu=>k382 hu p19 p10 a1 p0 p12 p7 a2 p17
   let p21:=nn (fun hu=>k38 p18 p20 hu)
   k135 p16 p21
  have k419:c 35 ≠ 0 → c 11 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k418 hu a0 a1 a2)
   let p1:=fun hu=>k270 hu p0
   let p2:=fun hu=>k125 hu p0
   let p3:=fun hu=>k226 hu a2
   let p4:=nn (fun hu=>k60 p2 hu p3)
   let p5:=fun hu=>k255 hu p4
   let p6:=nn (fun hu=>k50 a0 p5 hu)
   let p7:=fun hu=>k175 hu p0
   let p8:=fun hu=>k119 hu a2
   let p9:=nn (fun hu=>k8 p7 hu p8)
   let p10:=fun hu=>k174 hu p6
   let p11:=fun hu=>k326 hu
   let p12:=fun hu=>k391 hu a2
   let p13:=fun hu=>k416 hu p12
   let p14:=nn (fun hu=>k55 p11 p13 hu)
   let p15:=fun hu=>k322 hu p14
   let p16:=fun hu=>k69 p0 hu
   let p17:=nn (fun hu=>k387 p9 hu p10 p15 p16 a1 p3)
   let p18:=fun hu=>k208 p17 hu
   let p19:=fun hu=>k383 hu p6 p18 p15 p16 a1 p8
   let p20:=fun hu=>k85 p9 hu
   let p21:=nn (fun hu=>k38 p19 p20 hu)
   let p22:=fun hu=>k135 hu p21
   let p23:=nn (fun hu=>k10 p1 hu p22)
   let p24:=fun hu=>k31 hu p17
   let p25:=fun hu=>k324 p23 hu
   let p26:=fun hu=>k294 hu a2
   let p27:=fun hu=>k341 hu p25 p26
   let p28:=fun hu=>k157 hu p0
   let p29:=fun hu=>k280 p6 hu
   let p30:=nn (fun hu=>k63 p28 hu p29)
   let p31:=fun hu=>k145 hu p30
   let p32:=nn (fun hu=>k14 hu p31 a1)
   let p33:=fun hu=>k146 hu p32
   let p34:=fun hu=>k299 hu p6
   let p35:=nn (fun hu=>k6 p33 hu p34)
   let p36:=fun hu=>k210 p35 hu
   k355 p23 p24 p27 p36 p25 a0 p18 a1 p29
  have k420:c 40 ≠ 2 → c 40 ≠ 0 → c 16 ≠ 1 → c 34 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k56 a1 hu a0)
   let p1:=fun hu=>k268 hu p0
   let p2:=fun hu=>k341 hu p1 a4
   let p3:=fun hu=>k340 hu a0 p1 a3
   k21 p2 a2 p3
  have k421:c 11 ≠ 2 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k419 hu a0 a1)
   let p1:=fun hu=>k254 p0 hu
   let p2:=fun hu=>k226 hu a1
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k126 p3 hu
   let p5:=fun hu=>k342 p0 a0 hu a1
   let p6:=nn (fun hu=>k68 hu p4 p5)
   let p7:=fun hu=>k175 hu p6
   let p8:=fun hu=>k119 hu a1
   let p9:=nn (fun hu=>k8 p7 hu p8)
   let p10:=fun hu=>k85 p9 hu
   let p11:=fun hu=>k270 hu p6
   let p12:=fun hu=>k76 hu p0
   let p13:=fun hu=>k297 hu a1
   let p14:=nn (fun hu=>k11 p12 hu p13)
   let p15:=fun hu=>k220 p14 hu
   let p16:=fun hu=>k214 hu p0
   let p17:=fun hu=>k294 hu a1
   let p18:=fun hu=>k385 hu p11 p15 p16 p17
   let p19:=nn (fun hu=>k38 hu p10 p18)
   let p20:=fun hu=>k235 p19 hu
   let p21:=fun hu=>k108 p0 hu
   let p22:=fun hu=>k191 p19 hu
   let p23:=nn (fun hu=>k420 hu p22 p15 p16 p17)
   let p24:=fun hu=>k288 hu p23
   let p25:=nn (fun hu=>k54 p21 hu p24)
   let p26:=fun hu=>k138 p25 hu
   let p27:=nn (fun hu=>k64 p20 p26 hu)
   let p28:=fun hu=>k208 hu p27
   let p29:=fun hu=>k107 hu p27
   let p30:=fun hu=>k326 hu
   let p31:=fun hu=>k391 hu a1
   let p32:=fun hu=>k416 hu p31
   let p33:=nn (fun hu=>k55 p30 p32 hu)
   let p34:=fun hu=>k322 hu p33
   k387 p9 p28 p29 p34 p5 a0 p2
  have k422:c 53 = 0 → c 32 ≠ 0 → c 14 ≠ 2 → c 22 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k312 hu a0
   let p1:=fun hu=>k247 hu a0
   let p2:=nn (fun hu=>k18 p1 hu a2)
   let p3:=fun hu=>k74 p2 hu
   let p4:=nn (fun hu=>k44 a1 p3 hu)
   let p5:=fun hu=>k308 hu p4
   let p6:=nn (fun hu=>k43 p0 hu p5)
   let p7:=fun hu=>k170 hu p6
   let p8:=nn (fun hu=>k28 hu p7 a3)
   let p9:=fun hu=>k281 hu p8
   let p10:=fun hu=>k347 hu a1 p5
   let p11:=fun hu=>k112 hu p6
   let p12:=nn (fun hu=>k3 p10 p11 hu)
   let p13:=fun hu=>k101 p12 hu
   k23 p9 a4 p13
  have k423:c 36 = 1 → c 29 ≠ 0 → c 22 ≠ 2 → c 42 ≠ 0 → c 17 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k167 a0 hu
   let p1:=nn (fun hu=>k58 a3 p0 hu)
   let p2:=fun hu=>k275 hu p1
   let p3:=fun hu=>k376 hu a3 p2
   let p4:=fun hu=>k422 hu p3 p2 a2 a4
   let p5:=nn (fun hu=>k71 p4 hu a5)
   let p6:=fun hu=>k248 hu p5
   let p7:=nn (fun hu=>k18 hu p6 p2)
   let p8:=fun hu=>k141 p7 hu
   let p9:=fun hu=>k164 a0 hu
   let p10:=fun hu=>k121 hu p5
   let p11:=nn (fun hu=>k40 a1 p10 hu)
   let p12:=fun hu=>k204 p11 hu
   k66 p8 p9 p12
  have k424:c 50 ≠ 2 → c 45 ≠ 2 → c 50 ≠ 0 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k392 hu a3 a0
   let p1:=nn (fun hu=>k66 a2 hu a0)
   let p2:=fun hu=>k195 hu p1
   k61 p0 p2 a1
  have k425:c 30 = 0 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k336 hu
   let p2:=nn (fun hu=>k421 hu a1)
   let p3:=fun hu=>k130 p2 hu
   let p4:=nn (fun hu=>k67 hu p1 p3)
   let p5:=fun hu=>k309 hu p4
   let p6:=fun hu=>k231 hu a0
   let p7:=fun hu=>k326 hu
   let p8:=fun hu=>k391 hu a1
   let p9:=fun hu=>k416 hu p8
   let p10:=nn (fun hu=>k55 p7 p9 hu)
   let p11:=fun hu=>k90 hu p10
   let p12:=nn (fun hu=>k17 p6 hu p11)
   let p13:=fun hu=>k95 p12 hu
   let p14:=nn (fun hu=>k19 p5 p13 hu)
   let p15:=fun hu=>k303 hu p14
   let p16:=nn (fun hu=>k7 hu p0 p15)
   let p17:=fun hu=>k258 p16 hu
   let p18:=fun hu=>k414 hu p17 p8
   let p19:=fun hu=>k251 p14 hu
   let p20:=fun hu=>k330 hu
   let p21:=fun hu=>k182 hu a0
   let p22:=fun hu=>k132 hu p10
   let p23:=nn (fun hu=>k15 p21 hu p22)
   let p24:=fun hu=>k227 p23 hu
   let p25:=nn (fun hu=>k24 p20 p24 hu)
   let p26:=fun hu=>k88 p25 hu
   let p27:=fun hu=>k373 hu p26
   let p28:=fun hu=>k152 p12 hu
   let p29:=fun hu=>k423 hu p18 p19 p27 p28 p8
   let p30:=nn (fun hu=>k52 hu p29 p26)
   let p31:=fun hu=>k319 p30 hu
   let p32:=fun hu=>k317 p23 hu
   let p33:=nn (fun hu=>k59 p31 p32 hu)
   let p34:=fun hu=>k265 p33 hu
   let p35:=fun hu=>k163 p30 hu
   let p36:=nn (fun hu=>k424 hu p34 p35 p18)
   let p37:=fun hu=>k204 hu p36
   let p38:=nn (fun hu=>k40 p18 hu p37)
   let p39:=fun hu=>k143 hu p36
   let p40:=fun hu=>k376 hu p27 p39
   let p41:=fun hu=>k422 hu p40 p39 p19 p28
   let p42:=nn (fun hu=>k71 p41 hu p8)
   k121 p38 p42
  have k426:c 53 = 0 → c 50 = 2 → c 26 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k336 hu
   let p1:=nn (fun hu=>k421 hu a3)
   let p2:=fun hu=>k130 p1 hu
   let p3:=nn (fun hu=>k67 hu p0 p2)
   let p4:=fun hu=>k309 hu p3
   let p5:=fun hu=>k165 hu a1
   let p6:=fun hu=>k373 hu p5
   let p7:=fun hu=>k143 hu a1
   let p8:=fun hu=>k376 hu p6 p7
   let p9:=fun hu=>k247 hu a0
   let p10:=nn (fun hu=>k18 p9 hu p7)
   let p11:=fun hu=>k74 p10 hu
   let p12:=nn (fun hu=>k44 p8 p11 hu)
   let p13:=fun hu=>k308 hu p12
   let p14:=fun hu=>k347 hu p8 p13
   let p15:=fun hu=>k312 hu a0
   let p16:=nn (fun hu=>k43 p15 hu p13)
   let p17:=fun hu=>k112 hu p16
   let p18:=nn (fun hu=>k3 p14 p17 hu)
   let p19:=fun hu=>k425 hu a3
   let p20:=nn (fun hu=>k344 p18 p19 a2 hu)
   let p21:=fun hu=>k95 p20 hu
   let p22:=nn (fun hu=>k19 p4 p21 hu)
   let p23:=fun hu=>k152 p20 hu
   let p24:=nn (fun hu=>k422 a0 p8 p7 hu p23)
   k251 p22 p24
  have k427:c 19 = 0 → c 26 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k425 hu a2
   let p1:=fun hu=>k336 hu
   let p2:=nn (fun hu=>k421 hu a2)
   let p3:=fun hu=>k130 p2 hu
   let p4:=nn (fun hu=>k67 hu p1 p3)
   let p5:=fun hu=>k309 hu p4
   let p6:=fun hu=>k258 hu a0
   let p7:=fun hu=>k333 hu
   let p8:=nn (fun hu=>k7 p6 p7 hu)
   let p9:=fun hu=>k303 p8 hu
   let p10:=nn (fun hu=>k19 p5 hu p9)
   let p11:=fun hu=>k95 hu p10
   let p12:=fun hu=>k344 hu p0 a1 p11
   let p13:=fun hu=>k346 hu p0 a1 p11
   let p14:=fun hu=>k391 hu a2
   k413 a0 p12 p13 p11 p14
  have k428:c 32 ≠ 0 → c 32 ≠ 1 → c 31 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k44 a0 a1 hu)
   let p1:=fun hu=>k308 hu p0
   let p2:=fun hu=>k347 hu a0 p1
   let p3:=nn (fun hu=>k3 p2 hu a3)
   let p4:=nn (fun hu=>k43 a2 hu p1)
   k112 p3 p4
  have k429:c 14 = 1 → c 45 ≠ 0 → c 50 ≠ 2 → c 31 ≠ 0 → c 1 ≠ 2 → c 26 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k74 a0 hu
   let p1:=nn (fun hu=>k428 hu p0 a3 a4)
   let p2:=fun hu=>k45 p1 hu
   let p3:=fun hu=>k400 hu a1 p2 a2
   let p4:=fun hu=>k359 hu p3 a1
   let p5:=nn (fun hu=>k35 p4 hu a5)
   let p6:=fun hu=>k189 p5 hu
   let p7:=fun hu=>k330 hu
   let p8:=fun hu=>k142 a0 hu
   let p9:=nn (fun hu=>k66 hu p8 a2)
   let p10:=nn (fun hu=>k397 p9 hu p2)
   let p11:=fun hu=>k88 hu p10
   let p12:=nn (fun hu=>k24 p7 hu p11)
   let p13:=fun hu=>k227 hu p12
   let p14:=fun hu=>k402 hu p4 p3 p13
   k42 a6 p6 p14
  have k430:c 53 = 0 → c 1 ≠ 2 → c 26 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 hu a0
   let p1:=fun hu=>k426 a0 hu a2 a3
   let p2:=fun hu=>k392 hu p0 p1
   let p3:=fun hu=>k247 hu a0
   let p4:=fun hu=>k312 hu a0
   let p5:=fun hu=>k425 hu a3
   let p6:=fun hu=>k429 hu p2 p1 p4 a1 a2 p5
   let p7:=nn (fun hu=>k18 p3 p6 hu)
   let p8:=fun hu=>k75 p7 hu
   let p9:=fun hu=>k400 hu p2 p8 p1
   let p10:=fun hu=>k359 hu p9 p2
   let p11:=nn (fun hu=>k35 p10 hu a2)
   let p12:=fun hu=>k200 p11 hu
   let p13:=nn (fun hu=>k59 hu p12 p9)
   let p14:=fun hu=>k319 hu p13
   let p15:=fun hu=>k330 hu
   let p16:=fun hu=>k189 p11 hu
   let p17:=nn (fun hu=>k42 p5 p16 hu)
   let p18:=nn (fun hu=>k402 p17 p10 p9 hu)
   let p19:=fun hu=>k227 p18 hu
   let p20:=nn (fun hu=>k24 p15 p19 hu)
   let p21:=fun hu=>k88 p20 hu
   let p22:=nn (fun hu=>k52 p14 hu p21)
   let p23:=fun hu=>k397 hu p21 p8
   let p24:=nn (fun hu=>k66 p23 hu p1)
   k164 p22 p24
  have k431:c 32 ≠ 2 → c 45 ≠ 0 → c 50 ≠ 2 → c 26 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k400 hu a1 a0 a2
   let p1:=fun hu=>k359 hu p0 a1
   let p2:=nn (fun hu=>k35 p1 hu a3)
   let p3:=fun hu=>k200 p2 hu
   let p4:=nn (fun hu=>k59 hu p3 p0)
   let p5:=fun hu=>k319 hu p4
   let p6:=fun hu=>k330 hu
   let p7:=fun hu=>k189 p2 hu
   let p8:=nn (fun hu=>k42 a4 p7 hu)
   let p9:=nn (fun hu=>k402 p8 p1 p0 hu)
   let p10:=fun hu=>k227 p9 hu
   let p11:=nn (fun hu=>k24 p6 p10 hu)
   let p12:=fun hu=>k88 p11 hu
   let p13:=nn (fun hu=>k52 p5 hu p12)
   let p14:=fun hu=>k397 hu p12 a0
   let p15:=nn (fun hu=>k66 p14 hu a2)
   k164 p13 p15
  have k432:c 13 ≠ 1 → c 26 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k326 hu
   let p2:=fun hu=>k391 hu a2
   let p3:=fun hu=>k416 hu p2
   let p4:=nn (fun hu=>k55 p1 p3 hu)
   let p5:=fun hu=>k90 hu p4
   let p6:=nn (fun hu=>k17 hu a0 p5)
   let p7:=fun hu=>k427 hu a1 a2
   let p8:=fun hu=>k414 hu p7 p2
   let p9:=fun hu=>k425 hu a2
   let p10:=fun hu=>k344 hu p9 a1 a0
   let p11:=fun hu=>k430 hu p10 a1 a2
   let p12:=nn (fun hu=>k71 p11 hu p2)
   let p13:=fun hu=>k121 hu p12
   let p14:=nn (fun hu=>k40 p8 p13 hu)
   let p15:=fun hu=>k204 p14 hu
   let p16:=fun hu=>k392 hu p8 p15
   let p17:=nn (fun hu=>k431 hu p16 p15 a1 p9)
   let p18:=fun hu=>k45 hu p17
   let p19:=fun hu=>k308 hu p17
   let p20:=fun hu=>k347 hu p18 p19
   let p21:=nn (fun hu=>k3 p20 hu p10)
   let p22:=fun hu=>k100 p21 hu
   let p23:=fun hu=>k248 hu p12
   let p24:=fun hu=>k75 hu p17
   let p25:=nn (fun hu=>k18 hu p23 p24)
   let p26:=fun hu=>k141 p25 hu
   let p27:=nn (fun hu=>k424 p15 hu p26 p8)
   let p28:=fun hu=>k265 hu p27
   let p29:=fun hu=>k359 hu p28 p16
   let p30:=nn (fun hu=>k403 p6 p22 hu p29)
   let p31:=nn (fun hu=>k402 p30 p29 p28 hu)
   let p32:=fun hu=>k227 p31 hu
   let p33:=nn (fun hu=>k24 p0 p32 hu)
   let p34:=nn (fun hu=>k35 p29 hu a1)
   let p35:=fun hu=>k200 p34 hu
   let p36:=nn (fun hu=>k59 hu p35 p28)
   let p37:=fun hu=>k319 hu p36
   let p38:=fun hu=>k245 hu p12
   let p39:=nn (fun hu=>k25 p7 p38 hu)
   let p40:=fun hu=>k93 p39 hu
   let p41:=fun hu=>k273 p25 hu
   let p42:=fun hu=>k423 hu p8 p40 p41 p22 p2
   let p43:=nn (fun hu=>k52 p37 p42 hu)
   k88 p33 p43
  have k433:c 32 = 2 → c 22 ≠ 2 → c 30 = 2 → c 17 ≠ 1 → c 29 ≠ 0 → c 26 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k45 hu a0
   let p1:=fun hu=>k75 hu a0
   let p2:=fun hu=>k422 hu p0 p1 a1 a3
   let p3:=nn (fun hu=>k71 p2 hu a6)
   let p4:=fun hu=>k121 hu p3
   let p5:=nn (fun hu=>k40 a4 p4 hu)
   let p6:=fun hu=>k204 p5 hu
   let p7:=fun hu=>k248 hu p3
   let p8:=nn (fun hu=>k18 hu p7 p1)
   let p9:=fun hu=>k141 p8 hu
   let p10:=nn (fun hu=>k424 p6 hu p9 a4)
   let p11:=fun hu=>k265 hu p10
   let p12:=fun hu=>k392 hu a4 p6
   let p13:=fun hu=>k359 hu p11 p12
   let p14:=nn (fun hu=>k35 p13 hu a5)
   let p15:=fun hu=>k200 p14 hu
   let p16:=nn (fun hu=>k59 hu p15 p11)
   let p17:=fun hu=>k319 hu p16
   let p18:=fun hu=>k332 hu
   let p19:=fun hu=>k241 hu a0
   let p20:=nn (fun hu=>k13 hu p18 p19)
   let p21:=fun hu=>k300 p20 hu
   let p22:=fun hu=>k423 hu a4 a1 p21 a3 a6
   let p23:=fun hu=>k330 hu
   let p24:=nn (fun hu=>k402 a2 p13 p11 hu)
   let p25:=fun hu=>k227 p24 hu
   let p26:=nn (fun hu=>k24 p23 p25 hu)
   let p27:=fun hu=>k88 p26 hu
   k52 p17 p22 p27
  have k434:c 50 ≠ 2 → c 32 ≠ 2 → c 29 ≠ 0 → c 26 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k392 hu a2 a0
   k431 a1 p0 a0 a3 a4
  have k435:c 26 ≠ 2 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k427 hu a0 a1
   let p1:=fun hu=>k391 hu a1
   let p2:=fun hu=>k414 hu p0 p1
   let p3:=fun hu=>k336 hu
   let p4:=nn (fun hu=>k421 hu a1)
   let p5:=fun hu=>k130 p4 hu
   let p6:=nn (fun hu=>k67 hu p3 p5)
   let p7:=fun hu=>k309 hu p6
   let p8:=nn (fun hu=>k432 hu a0 a1)
   let p9:=fun hu=>k95 p8 hu
   let p10:=nn (fun hu=>k19 p7 p9 hu)
   let p11:=fun hu=>k251 p10 hu
   let p12:=fun hu=>k425 hu a1
   let p13:=fun hu=>k232 p8 hu
   let p14:=nn (fun hu=>k42 p12 p13 hu)
   let p15:=fun hu=>k152 p8 hu
   let p16:=fun hu=>k433 hu p11 p14 p15 p2 a0 p1
   let p17:=nn (fun hu=>k434 hu p16 p2 a0 p12)
   let p18:=fun hu=>k204 hu p17
   let p19:=nn (fun hu=>k40 p2 hu p18)
   let p20:=fun hu=>k165 hu p17
   let p21:=fun hu=>k373 hu p20
   let p22:=fun hu=>k143 hu p17
   let p23:=fun hu=>k376 hu p21 p22
   let p24:=fun hu=>k422 hu p23 p22 p11 p15
   let p25:=nn (fun hu=>k71 p24 hu p1)
   k121 p19 p25
  have k436:c 54 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k435 hu a0)
   let p1:=fun hu=>k425 hu a0
   let p2:=fun hu=>k190 p0 hu
   let p3:=nn (fun hu=>k42 p1 hu p2)
   let p4:=fun hu=>k232 hu p3
   let p5:=fun hu=>k358 p0 hu p4
   let p6:=fun hu=>k326 hu
   let p7:=fun hu=>k391 hu a0
   let p8:=fun hu=>k416 hu p7
   let p9:=nn (fun hu=>k55 p6 p8 hu)
   let p10:=fun hu=>k90 hu p9
   let p11:=nn (fun hu=>k17 hu p4 p10)
   let p12:=fun hu=>k36 hu p0
   let p13:=nn (fun hu=>k403 p11 hu p2 p12)
   let p14:=fun hu=>k100 hu p13
   let p15:=nn (fun hu=>k3 p5 p14 hu)
   let p16:=fun hu=>k113 p15 hu
   let p17:=fun hu=>k335 hu
   let p18:=fun hu=>k183 hu p3
   let p19:=fun hu=>k132 hu p9
   let p20:=nn (fun hu=>k15 hu p18 p19)
   let p21:=fun hu=>k316 p20 hu
   let p22:=nn (fun hu=>k374 p0 p21 hu)
   let p23:=fun hu=>k98 hu p22
   let p24:=nn (fun hu=>k27 hu p17 p23)
   let p25:=fun hu=>k310 p24 hu
   let p26:=fun hu=>k404 hu p25 p7
   let p27:=nn (fun hu=>k407 hu p16 p2 p12 p26 p4 p7)
   let p28:=fun hu=>k313 p27 hu
   let p29:=nn (fun hu=>k71 hu p28 p7)
   let p30:=fun hu=>k247 hu p29
   let p31:=fun hu=>k361 hu p5 p16
   let p32:=fun hu=>k307 p27 hu
   let p33:=nn (fun hu=>k44 p31 p32 hu)
   let p34:=fun hu=>k75 hu p33
   let p35:=nn (fun hu=>k18 p30 hu p34)
   let p36:=fun hu=>k142 p35 hu
   let p37:=fun hu=>k196 p22 hu
   let p38:=nn (fun hu=>k66 hu p36 p37)
   let p39:=fun hu=>k163 hu p38
   let p40:=fun hu=>k201 p0 hu
   let p41:=nn (fun hu=>k59 p21 hu p40)
   let p42:=fun hu=>k320 hu p41
   let p43:=fun hu=>k332 hu
   let p44:=fun hu=>k241 hu p33
   let p45:=nn (fun hu=>k13 hu p43 p44)
   let p46:=fun hu=>k300 p45 hu
   let p47:=fun hu=>k274 p35 hu
   let p48:=nn (fun hu=>k58 p46 p47 hu)
   let p49:=fun hu=>k168 hu p48
   k52 p39 p42 p49
  have k437:c 26 = 2 → c 30 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=nn (fun hu=>k42 a1 hu p0)
   let p2:=fun hu=>k232 hu p1
   let p3:=fun hu=>k358 a0 hu p2
   let p4:=fun hu=>k326 hu
   let p5:=fun hu=>k183 hu p1
   let p6:=fun hu=>k390 p3 p5 p2 hu
   let p7:=fun hu=>k416 hu p6
   let p8:=nn (fun hu=>k55 p4 p7 hu)
   let p9:=fun hu=>k90 hu p8
   let p10:=nn (fun hu=>k17 hu p2 p9)
   let p11:=fun hu=>k36 hu a0
   let p12:=nn (fun hu=>k403 p10 hu p0 p11)
   let p13:=fun hu=>k100 hu p12
   let p14:=nn (fun hu=>k3 p3 p13 hu)
   let p15:=fun hu=>k113 p14 hu
   let p16:=fun hu=>k335 hu
   let p17:=fun hu=>k132 hu p8
   let p18:=nn (fun hu=>k15 hu p5 p17)
   let p19:=fun hu=>k316 p18 hu
   let p20:=nn (fun hu=>k374 a0 p19 hu)
   let p21:=fun hu=>k98 hu p20
   let p22:=nn (fun hu=>k27 hu p16 p21)
   let p23:=fun hu=>k310 p22 hu
   let p24:=fun hu=>k404 hu p23 p6
   let p25:=nn (fun hu=>k407 hu p15 p0 p11 p24 p2 p6)
   let p26:=fun hu=>k313 p25 hu
   let p27:=nn (fun hu=>k71 hu p26 p6)
   let p28:=fun hu=>k247 hu p27
   let p29:=fun hu=>k361 hu p3 p15
   let p30:=fun hu=>k307 p25 hu
   let p31:=nn (fun hu=>k44 p29 p30 hu)
   let p32:=fun hu=>k75 hu p31
   let p33:=nn (fun hu=>k18 p28 hu p32)
   let p34:=fun hu=>k142 p33 hu
   let p35:=fun hu=>k196 p20 hu
   let p36:=nn (fun hu=>k66 hu p34 p35)
   let p37:=fun hu=>k163 hu p36
   let p38:=fun hu=>k201 a0 hu
   let p39:=nn (fun hu=>k59 p19 hu p38)
   let p40:=fun hu=>k320 hu p39
   let p41:=fun hu=>k332 hu
   let p42:=fun hu=>k241 hu p31
   let p43:=nn (fun hu=>k13 hu p41 p42)
   let p44:=fun hu=>k300 p43 hu
   let p45:=fun hu=>k274 p33 hu
   let p46:=nn (fun hu=>k58 p44 p45 hu)
   let p47:=fun hu=>k168 hu p46
   k52 p37 p40 p47
  have k438:c 30 = 1 → c 50 ≠ 2 → c 29 ≠ 0 → c 32 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k189 hu a0
   let p1:=fun hu=>k437 hu a4
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k284 p2 hu
   let p4:=fun hu=>k325 hu
   let p5:=nn (fun hu=>k57 p3 p4 hu)
   let p6:=fun hu=>k212 p5 hu
   let p7:=nn (fun hu=>k424 a1 p6 hu a2)
   let p8:=fun hu=>k141 hu p7
   let p9:=fun hu=>k45 hu a3
   let p10:=fun hu=>k46 hu a3
   let p11:=fun hu=>k232 hu a0
   let p12:=fun hu=>k344 hu a4 p1 p11
   let p13:=nn (fun hu=>k428 p9 p10 hu p12)
   let p14:=fun hu=>k312 p13 hu
   let p15:=fun hu=>k308 hu a3
   let p16:=fun hu=>k347 hu p9 p15
   let p17:=fun hu=>k183 hu a0
   let p18:=fun hu=>k390 p16 p17 p11 hu
   let p19:=nn (fun hu=>k71 p14 hu p18)
   let p20:=fun hu=>k248 hu p19
   let p21:=fun hu=>k75 hu a3
   k18 p8 p20 p21
  have k439:c 38 = 1 → c 28 = 0 → c 35 = 0 → c 39 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k76 hu a2
   let p1:=fun hu=>k172 hu a2
   let p2:=fun hu=>k235 a1 hu
   let p3:=fun hu=>k138 a0 hu
   let p4:=nn (fun hu=>k64 p2 p3 hu)
   let p5:=fun hu=>k107 hu p4
   let p6:=nn (fun hu=>k26 p1 hu p5)
   let p7:=fun hu=>k80 p6 hu
   let p8:=fun hu=>k322 hu a3
   let p9:=nn (fun hu=>k34 hu p7 p8)
   let p10:=fun hu=>k289 hu p9
   let p11:=fun hu=>k208 hu p4
   let p12:=nn (fun hu=>k30 p10 hu p11)
   let p13:=fun hu=>k243 p12 hu
   let p14:=fun hu=>k230 hu a3
   let p15:=nn (fun hu=>k32 hu p13 p14)
   let p16:=fun hu=>k292 p15 hu
   let p17:=fun hu=>k436 hu
   let p18:=nn (fun hu=>k72 p16 hu p17)
   let p19:=fun hu=>k296 hu p18
   let p20:=fun hu=>k276 hu p15
   let p21:=fun hu=>k214 hu a2
   let p22:=fun hu=>k191 a1 hu
   let p23:=fun hu=>k287 a0 hu
   let p24:=nn (fun hu=>k56 p22 p23 hu)
   let p25:=fun hu=>k187 hu p24
   let p26:=nn (fun hu=>k48 p21 hu p25)
   let p27:=fun hu=>k82 hu p26
   let p28:=nn (fun hu=>k21 p20 p27 hu)
   let p29:=fun hu=>k221 hu p28
   k11 p0 p19 p29
  have k440:c 28 = 0 → c 35 = 0 → c 39 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k84 hu a0
   let p1:=fun hu=>k108 a1 hu
   let p2:=fun hu=>k439 hu a0 a1 a2
   let p3:=nn (fun hu=>k54 p1 p2 hu)
   let p4:=fun hu=>k288 p3 hu
   let p5:=fun hu=>k191 a0 hu
   let p6:=fun hu=>k214 hu a1
   let p7:=fun hu=>k230 hu a2
   let p8:=nn (fun hu=>k420 p4 p5 hu p6 p7)
   let p9:=fun hu=>k277 p8 hu
   let p10:=nn (fun hu=>k32 hu p9 p7)
   let p11:=fun hu=>k292 p10 hu
   let p12:=fun hu=>k436 hu
   let p13:=nn (fun hu=>k72 p11 hu p12)
   let p14:=fun hu=>k118 hu p13
   let p15:=fun hu=>k242 hu p10
   let p16:=fun hu=>k235 a0 hu
   let p17:=fun hu=>k139 p3 hu
   let p18:=nn (fun hu=>k64 p16 hu p17)
   let p19:=fun hu=>k207 hu p18
   let p20:=nn (fun hu=>k30 p15 p19 hu)
   let p21:=fun hu=>k116 hu p20
   k8 p0 p14 p21
  have k441:c 16 = 1 → c 40 ≠ 2 → c 35 = 0 → c 39 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k277 a0 hu
   let p1:=fun hu=>k230 hu a3
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k292 p2 hu
   let p4:=fun hu=>k436 hu
   let p5:=nn (fun hu=>k72 p3 hu p4)
   let p6:=fun hu=>k118 hu p5
   let p7:=fun hu=>k440 hu a2 a3
   let p8:=fun hu=>k149 a0 hu
   let p9:=fun hu=>k161 hu a3
   let p10:=nn (fun hu=>k53 hu p8 p9)
   let p11:=nn (fun hu=>k379 p10 a1 p7 hu)
   let p12:=fun hu=>k134 p11 hu
   let p13:=nn (fun hu=>k38 p7 p12 hu)
   let p14:=fun hu=>k86 hu p13
   let p15:=nn (fun hu=>k8 hu p6 p14)
   let p16:=fun hu=>k271 p11 hu
   let p17:=fun hu=>k254 a2 hu
   let p18:=fun hu=>k225 hu p5
   let p19:=nn (fun hu=>k60 p17 p18 hu)
   let p20:=fun hu=>k127 p19 hu
   let p21:=nn (fun hu=>k68 hu p16 p20)
   k175 p15 p21
  have k442:c 24 = 0 → c 16 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=fun hu=>k436 hu
   let p2:=nn (fun hu=>k72 p0 hu p1)
   let p3:=fun hu=>k296 hu p2
   let p4:=fun hu=>k276 hu a0
   let p5:=nn (fun hu=>k21 p4 a1 hu)
   let p6:=fun hu=>k221 hu p5
   k11 a2 p3 p6
  have k443:c 7 = 1 → c 16 ≠ 1 → c 28 ≠ 0 → c 46 ≠ 0 → c 34 ≠ 0 → c 11 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k85 a0 hu
   let p1:=nn (fun hu=>k38 a2 p0 hu)
   let p2:=nn (fun hu=>k385 p1 hu a1 a4 a6)
   let p3:=fun hu=>k128 p2 hu
   let p4:=nn (fun hu=>k14 p3 hu a5)
   let p5:=fun hu=>k145 p4 hu
   let p6:=fun hu=>k270 p2 hu
   let p7:=fun hu=>k176 a0 hu
   let p8:=nn (fun hu=>k68 p6 p7 hu)
   let p9:=fun hu=>k159 hu p8
   k63 a3 p5 p9
  have k444:c 38 = 2 → c 35 = 0 → c 11 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k288 a0 hu
   let p1:=fun hu=>k441 hu p0 a1 a3
   let p2:=fun hu=>k76 hu a1
   let p3:=fun hu=>k442 hu p1 p2
   let p4:=fun hu=>k230 hu a3
   let p5:=nn (fun hu=>k32 p3 hu p4)
   let p6:=fun hu=>k243 hu p5
   let p7:=fun hu=>k293 p5 hu
   let p8:=fun hu=>k421 a2 hu
   let p9:=nn (fun hu=>k72 hu p7 p8)
   let p10:=fun hu=>k117 hu p9
   let p11:=fun hu=>k440 hu a1 a3
   let p12:=fun hu=>k278 a1 hu
   let p13:=fun hu=>k214 hu a1
   let p14:=fun hu=>k443 hu p1 p11 p12 p13 a2 p4
   let p15:=nn (fun hu=>k8 p10 p14 hu)
   let p16:=fun hu=>k116 p15 hu
   let p17:=nn (fun hu=>k30 hu p6 p16)
   let p18:=fun hu=>k206 p17 hu
   let p19:=fun hu=>k86 p15 hu
   let p20:=nn (fun hu=>k38 p11 hu p19)
   let p21:=fun hu=>k236 p20 hu
   let p22:=fun hu=>k139 a0 hu
   k64 p18 p21 p22
  have k445:c 23 = 0 → c 47 ≠ 1 → c 20 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=nn (fun hu=>k34 p0 hu a3)
   let p2:=fun hu=>k80 hu p1
   let p3:=fun hu=>k206 a0 hu
   let p4:=nn (fun hu=>k64 p3 a1 hu)
   let p5:=fun hu=>k107 hu p4
   k26 a2 p2 p5
  have k446:c 16 = 1 → c 35 = 0 → c 39 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k214 hu a1
   let p1:=fun hu=>k82 a0 hu
   let p2:=nn (fun hu=>k48 p0 p1 hu)
   let p3:=nn (fun hu=>k441 a0 hu a1 a2)
   k187 p2 p3
  have k447:c 35 = 0 → c 11 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k446 hu a0 a2
   let p1:=fun hu=>k76 hu a0
   let p2:=fun hu=>k442 hu p0 p1
   let p3:=fun hu=>k230 hu a2
   let p4:=nn (fun hu=>k32 p2 hu p3)
   let p5:=fun hu=>k293 p4 hu
   let p6:=fun hu=>k421 a1 hu
   let p7:=nn (fun hu=>k72 hu p5 p6)
   let p8:=fun hu=>k117 hu p7
   let p9:=fun hu=>k440 hu a0 a2
   let p10:=fun hu=>k278 a0 hu
   let p11:=fun hu=>k214 hu a0
   let p12:=fun hu=>k443 hu p0 p9 p10 p11 a1 p3
   let p13:=fun hu=>k108 a0 hu
   let p14:=fun hu=>k444 hu a0 a1 a2
   let p15:=nn (fun hu=>k54 p13 hu p14)
   let p16:=fun hu=>k138 p15 hu
   let p17:=fun hu=>k172 hu a0
   let p18:=fun hu=>k322 hu a2
   let p19:=fun hu=>k445 hu p16 p17 p18
   let p20:=fun hu=>k243 hu p4
   let p21:=nn (fun hu=>k30 p19 p20 hu)
   let p22:=fun hu=>k116 hu p21
   k8 p8 p12 p22
  have k448:c 52 = 2 → c 47 ≠ 2 → c 44 ≠ 0 → c 11 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k447 hu a3 a4
   let p1:=nn (fun hu=>k352 a4 p0 a1 a3 a0 hu)
   let p2:=fun hu=>k127 hu a0
   let p3:=nn (fun hu=>k60 a2 hu p2)
   let p4:=fun hu=>k255 hu p3
   let p5:=nn (fun hu=>k50 p0 p4 hu)
   k78 p1 p5
  have k449:c 23 = 2 → c 54 = 0 → c 34 ≠ 0 → c 16 ≠ 1 → c 11 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k447 hu a4 a5
   let p1:=fun hu=>k117 hu a1
   let p2:=fun hu=>k116 hu a0
   let p3:=nn (fun hu=>k8 p1 hu p2)
   let p4:=fun hu=>k176 p3 hu
   let p5:=fun hu=>k208 a0 hu
   let p6:=fun hu=>k224 hu a1
   let p7:=fun hu=>k448 hu p5 p6 a4 a5
   let p8:=nn (fun hu=>k68 hu p4 p7)
   let p9:=fun hu=>k157 hu p8
   let p10:=fun hu=>k230 hu a5
   let p11:=nn (fun hu=>k443 p3 a3 hu p9 a2 a4 p10)
   let p12:=fun hu=>k291 a0 hu
   let p13:=fun hu=>k383 p11 hu p5 p12 p7 a4 p2
   let p14:=nn (fun hu=>k50 p0 hu p13)
   let p15:=fun hu=>k215 hu p14
   let p16:=fun hu=>k191 p11 hu
   let p17:=nn (fun hu=>k420 hu p16 a3 a2 p10)
   let p18:=fun hu=>k187 hu p17
   k48 a2 p15 p18
  have k450:c 52 = 0 → c 28 ≠ 1 → c 5 ≠ 1 → c 34 ≠ 0 → c 16 ≠ 1 → c 35 ≠ 0 → c 11 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k270 hu a0
   let p1:=fun hu=>k385 hu p0 a4 a3 a7
   let p2:=nn (fun hu=>k38 hu a1 p1)
   let p3:=fun hu=>k191 p2 hu
   let p4:=nn (fun hu=>k420 hu p3 a4 a3 a7)
   let p5:=fun hu=>k187 hu p4
   let p6:=nn (fun hu=>k48 a3 hu p5)
   let p7:=fun hu=>k215 p6 hu
   let p8:=nn (fun hu=>k50 a5 p7 hu)
   let p9:=fun hu=>k299 hu p8
   let p10:=nn (fun hu=>k6 hu a2 p9)
   let p11:=fun hu=>k146 p10 hu
   let p12:=fun hu=>k157 hu a0
   let p13:=fun hu=>k280 p8 hu
   let p14:=nn (fun hu=>k63 p12 hu p13)
   let p15:=fun hu=>k145 hu p14
   k14 p11 p15 a6
  have k451:c 47 ≠ 2 → c 24 = 1 → c 34 ≠ 0 → c 16 ≠ 1 → c 11 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k447 hu a4 a5
   let p1:=fun hu=>k293 a1 hu
   let p2:=fun hu=>k421 a4 hu
   let p3:=nn (fun hu=>k72 hu p1 p2)
   let p4:=fun hu=>k224 hu p3
   let p5:=fun hu=>k243 hu a1
   let p6:=fun hu=>k449 hu p3 a2 a3 a4 a5
   let p7:=nn (fun hu=>k30 hu p5 p6)
   let p8:=fun hu=>k206 p7 hu
   let p9:=nn (fun hu=>k64 p8 hu a0)
   let p10:=fun hu=>k236 hu p9
   let p11:=fun hu=>k289 p7 hu
   let p12:=fun hu=>k322 hu a5
   let p13:=nn (fun hu=>k34 p11 hu p12)
   let p14:=fun hu=>k210 hu p13
   let p15:=fun hu=>k33 a1 hu
   let p16:=fun hu=>k450 hu p10 p14 a2 a3 p0 a4 p15
   let p17:=fun hu=>k448 hu a0 p4 a4 a5
   let p18:=nn (fun hu=>k68 p16 hu p17)
   let p19:=fun hu=>k126 hu p18
   let p20:=nn (fun hu=>k60 p4 p19 hu)
   let p21:=fun hu=>k256 hu p20
   let p22:=nn (fun hu=>k50 p0 hu p21)
   let p23:=fun hu=>k215 hu p22
   let p24:=nn (fun hu=>k48 a2 p23 hu)
   let p25:=fun hu=>k117 hu p3
   let p26:=fun hu=>k176 hu p18
   let p27:=nn (fun hu=>k8 p25 p26 hu)
   let p28:=fun hu=>k86 p27 hu
   let p29:=nn (fun hu=>k38 hu p10 p28)
   let p30:=fun hu=>k191 p29 hu
   let p31:=nn (fun hu=>k420 hu p30 a3 a2 p15)
   k187 p24 p31
  have k452:c 35 = 1 → c 38 ≠ 2 → c 34 ≠ 0 → c 16 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k215 hu a0
   let p1:=nn (fun hu=>k48 a2 p0 hu)
   let p2:=fun hu=>k187 p1 hu
   let p3:=fun hu=>k109 a0 hu
   let p4:=nn (fun hu=>k54 hu p3 a1)
   let p5:=fun hu=>k286 p4 hu
   k420 p2 p5 a3 a2 a4
  have k453:c 52 = 2 → c 8 ≠ 1 → c 28 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k272 hu a0
   let p1:=nn (fun hu=>k10 hu a1 p0)
   let p2:=fun hu=>k133 p1 hu
   let p3:=fun hu=>k177 hu a0
   let p4:=nn (fun hu=>k8 a3 hu p3)
   let p5:=fun hu=>k85 p4 hu
   k38 p2 p5 a2
  have k454:c 24 = 1 → c 34 ≠ 0 → c 16 ≠ 1 → c 11 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k243 hu a0
   let p1:=nn (fun hu=>k451 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k208 hu p1
   let p3:=nn (fun hu=>k30 hu p0 p2)
   let p4:=fun hu=>k289 p3 hu
   let p5:=fun hu=>k322 hu a4
   let p6:=nn (fun hu=>k34 p4 hu p5)
   let p7:=fun hu=>k210 hu p6
   let p8:=fun hu=>k447 hu a3 a4
   let p9:=fun hu=>k139 hu p1
   let p10:=fun hu=>k33 a0 hu
   let p11:=fun hu=>k452 hu p9 a1 a2 p10
   let p12:=nn (fun hu=>k50 p8 p11 hu)
   let p13:=fun hu=>k299 hu p12
   let p14:=nn (fun hu=>k6 hu p7 p13)
   let p15:=fun hu=>k146 p14 hu
   let p16:=nn (fun hu=>k14 p15 hu a3)
   let p17:=fun hu=>k145 p16 hu
   let p18:=fun hu=>k280 p12 hu
   let p19:=nn (fun hu=>k63 hu p17 p18)
   let p20:=fun hu=>k293 a0 hu
   let p21:=fun hu=>k421 a3 hu
   let p22:=nn (fun hu=>k72 hu p20 p21)
   let p23:=fun hu=>k224 hu p22
   let p24:=fun hu=>k256 p12 hu
   let p25:=nn (fun hu=>k60 p23 hu p24)
   let p26:=fun hu=>k126 p25 hu
   let p27:=fun hu=>k129 hu p16
   let p28:=fun hu=>k237 hu p1
   let p29:=fun hu=>k117 hu p22
   let p30:=fun hu=>k453 hu p27 p28 p29
   let p31:=nn (fun hu=>k68 hu p26 p30)
   k157 p19 p31
  have k455:c 47 = 2 → c 52 ≠ 0 → c 46 ≠ 2 → c 20 ≠ 2 → c 7 ≠ 1 → c 23 ≠ 0 → c 35 ≠ 0 → c 11 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k208 hu a0
   let p1:=nn (fun hu=>k30 a5 hu p0)
   let p2:=fun hu=>k290 p1 hu
   let p3:=nn (fun hu=>k34 hu p2 a8)
   let p4:=nn (fun hu=>k338 p3 hu a6 a3)
   let p5:=fun hu=>k147 p4 hu
   let p6:=nn (fun hu=>k14 hu p5 a7)
   let p7:=fun hu=>k144 p6 hu
   let p8:=nn (fun hu=>k63 p7 hu a2)
   let p9:=fun hu=>k158 p8 hu
   let p10:=nn (fun hu=>k68 a1 p9 hu)
   let p11:=fun hu=>k177 hu p10
   let p12:=nn (fun hu=>k8 hu a4 p11)
   let p13:=fun hu=>k84 p12 hu
   let p14:=fun hu=>k128 hu p6
   let p15:=fun hu=>k272 hu p10
   let p16:=nn (fun hu=>k10 p14 hu p15)
   let p17:=fun hu=>k134 p16 hu
   let p18:=fun hu=>k237 hu a0
   k38 p13 p17 p18
  have k456:c 34 ≠ 0 → c 16 ≠ 1 → c 11 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k447 hu a2 a3
   let p1:=fun hu=>k454 hu a0 a1 a2 a3
   let p2:=fun hu=>k230 hu a3
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k276 hu p3
   let p5:=nn (fun hu=>k21 p4 a1 hu)
   let p6:=fun hu=>k83 p5 hu
   let p7:=nn (fun hu=>k48 a0 hu p6)
   let p8:=fun hu=>k215 p7 hu
   let p9:=nn (fun hu=>k50 p0 p8 hu)
   let p10:=fun hu=>k292 p3 hu
   let p11:=fun hu=>k421 a2 hu
   let p12:=nn (fun hu=>k72 p10 hu p11)
   let p13:=fun hu=>k225 hu p12
   let p14:=fun hu=>k256 p9 hu
   let p15:=nn (fun hu=>k60 hu p13 p14)
   let p16:=fun hu=>k125 p15 hu
   let p17:=fun hu=>k280 p9 hu
   let p18:=fun hu=>k174 hu p9
   let p19:=fun hu=>k118 hu p12
   let p20:=fun hu=>k242 hu p3
   let p21:=fun hu=>k322 hu a3
   let p22:=fun hu=>k455 hu p16 p17 p18 p19 p20 p0 a2 p21
   let p23:=nn (fun hu=>k442 p3 a1 hu)
   let p24:=fun hu=>k12 p23 hu
   let p25:=fun hu=>k352 a3 p0 p22 a2 hu p24
   let p26:=nn (fun hu=>k68 p16 hu p25)
   let p27:=fun hu=>k158 hu p26
   let p28:=nn (fun hu=>k63 hu p27 p17)
   let p29:=fun hu=>k144 hu p28
   let p30:=nn (fun hu=>k14 p29 hu a2)
   let p31:=fun hu=>k147 hu p30
   let p32:=fun hu=>k338 hu p31 p0 p18
   let p33:=nn (fun hu=>k34 p32 hu p21)
   let p34:=fun hu=>k290 hu p33
   let p35:=nn (fun hu=>k30 p20 p34 hu)
   let p36:=fun hu=>k116 hu p35
   let p37:=fun hu=>k383 hu p9 p22 p21 p25 a2 p36
   let p38:=fun hu=>k382 hu p17 p18 p0 p22 p21 p25 a2 p36
   let p39:=fun hu=>k110 p9 hu
   let p40:=fun hu=>k161 hu a3
   let p41:=fun hu=>k351 hu p18 p39 p21 p40 p0 p22 a2
   let p42:=fun hu=>k385 hu p41 a1 a0 p2
   k38 p37 p38 p42
  have k457:c 35 = 2 → c 5 ≠ 1 → c 28 ≠ 2 → c 44 ≠ 1 → c 52 ≠ 2 → c 47 ≠ 2 → c 11 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k51 hu a0
   let p1:=fun hu=>k174 hu a0
   let p2:=fun hu=>k338 hu a1 p0 p1
   let p3:=fun hu=>k322 hu a7
   let p4:=nn (fun hu=>k34 p2 hu p3)
   let p5:=fun hu=>k80 hu p4
   let p6:=nn (fun hu=>k26 hu p5 p1)
   let p7:=fun hu=>k105 p6 hu
   let p8:=nn (fun hu=>k64 p7 hu a5)
   let p9:=fun hu=>k236 hu p8
   let p10:=nn (fun hu=>k38 hu p9 a2)
   let p11:=fun hu=>k256 a0 hu
   let p12:=nn (fun hu=>k60 hu a3 p11)
   let p13:=fun hu=>k224 p12 hu
   let p14:=fun hu=>k421 a6 hu
   let p15:=nn (fun hu=>k72 p13 hu p14)
   let p16:=fun hu=>k293 hu p15
   let p17:=fun hu=>k230 hu a7
   let p18:=nn (fun hu=>k32 hu p16 p17)
   let p19:=fun hu=>k242 hu p18
   let p20:=fun hu=>k290 hu p4
   let p21:=nn (fun hu=>k30 p19 p20 hu)
   let p22:=fun hu=>k116 hu p21
   k383 p10 a0 a5 p3 a4 a6 p22
  have k458:c 28 ≠ 0 → c 38 ≠ 1 → c 28 ≠ 2 → c 8 ≠ 1 → c 47 ≠ 2 → c 34 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k38 a0 hu a2)
   let p1:=fun hu=>k236 p0 hu
   let p2:=nn (fun hu=>k64 hu p1 a4)
   let p3:=fun hu=>k137 hu p2
   let p4:=fun hu=>k81 hu a5
   let p5:=fun hu=>k49 a5 hu
   let p6:=nn (fun hu=>k380 hu a0 a3 p4 p5 a6)
   let p7:=fun hu=>k288 hu p6
   k54 p3 a1 p7
  have k459:c 35 = 1 → c 28 ≠ 2 → c 52 = 1 → c 47 ≠ 2 → c 9 ≠ 2 → c 34 = 0 → c 39 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=fun hu=>k271 hu a2
   let p2:=fun hu=>k161 hu a6
   let p3:=nn (fun hu=>k458 hu p0 a1 p1 a3 a5 p2)
   let p4:=fun hu=>k235 p3 hu
   let p5:=nn (fun hu=>k64 p4 hu a3)
   let p6:=fun hu=>k207 hu p5
   let p7:=fun hu=>k84 hu p3
   let p8:=fun hu=>k176 hu a2
   let p9:=nn (fun hu=>k8 p7 p8 hu)
   let p10:=fun hu=>k116 p9 hu
   let p11:=nn (fun hu=>k30 hu p6 p10)
   let p12:=fun hu=>k77 hu a0
   let p13:=nn (fun hu=>k11 hu p12 a4)
   let p14:=fun hu=>k295 p13 hu
   let p15:=fun hu=>k70 a2 hu
   let p16:=fun hu=>k381 a0 a3 p2 p15 hu
   let p17:=nn (fun hu=>k72 p14 hu p16)
   let p18:=fun hu=>k293 hu p17
   let p19:=fun hu=>k230 hu a6
   let p20:=nn (fun hu=>k32 hu p18 p19)
   k242 p11 p20
  have k460:c 28 ≠ 2 → c 52 = 1 → c 47 ≠ 2 → c 16 ≠ 1 → c 11 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k158 hu a1
   let p1:=fun hu=>k447 hu a4 a5
   let p2:=nn (fun hu=>k456 hu a3 a4 a5)
   let p3:=fun hu=>k81 hu p2
   let p4:=nn (fun hu=>k21 p3 a3 hu)
   let p5:=fun hu=>k221 hu p4
   let p6:=fun hu=>k459 hu a0 a1 a2 p5 p2 a5
   let p7:=nn (fun hu=>k50 p1 p6 hu)
   let p8:=fun hu=>k280 p7 hu
   let p9:=nn (fun hu=>k63 hu p0 p8)
   let p10:=fun hu=>k144 hu p9
   let p11:=fun hu=>k126 hu a1
   let p12:=fun hu=>k70 a1 hu
   let p13:=nn (fun hu=>k457 p7 hu a0 p11 p12 a2 a4 a5)
   let p14:=fun hu=>k147 p13 hu
   k14 p10 p14 a4
  have k461:c 52 = 1 → c 47 ≠ 2 → c 16 ≠ 1 → c 11 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k460 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k193 p0 hu
   let p2:=fun hu=>k39 hu p0
   let p3:=fun hu=>k271 hu a0
   let p4:=nn (fun hu=>k456 hu a2 a3 a4)
   let p5:=fun hu=>k81 hu p4
   let p6:=fun hu=>k49 p4 hu
   let p7:=fun hu=>k161 hu a4
   k380 p1 p2 p3 p5 p6 p7
  have k462:c 16 ≠ 1 → c 11 ≠ 2 → c 39 = 2 → c 52 ≠ 1 → c 28 = 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k193 a4 hu
   let p1:=fun hu=>k39 hu a4
   let p2:=nn (fun hu=>k456 hu a0 a1 a2)
   let p3:=fun hu=>k81 hu p2
   let p4:=fun hu=>k49 p2 hu
   let p5:=fun hu=>k161 hu a2
   let p6:=nn (fun hu=>k380 p0 p1 hu p3 p4 p5)
   let p7:=fun hu=>k447 hu a1 a2
   let p8:=nn (fun hu=>k21 p3 a0 hu)
   let p9:=fun hu=>k221 hu p8
   let p10:=fun hu=>k352 a2 p7 a5 a1 hu p9
   let p11:=nn (fun hu=>k68 hu a3 p10)
   let p12:=fun hu=>k175 hu p11
   let p13:=fun hu=>k86 hu a4
   let p14:=nn (fun hu=>k8 p12 hu p13)
   let p15:=fun hu=>k118 p14 hu
   let p16:=fun hu=>k421 a1 hu
   let p17:=nn (fun hu=>k72 hu p15 p16)
   let p18:=fun hu=>k295 hu p17
   let p19:=nn (fun hu=>k11 p18 hu p9)
   let p20:=fun hu=>k77 p19 hu
   let p21:=nn (fun hu=>k50 p7 p20 hu)
   let p22:=fun hu=>k174 hu p21
   let p23:=fun hu=>k322 hu a2
   let p24:=fun hu=>k256 p21 hu
   let p25:=nn (fun hu=>k387 p14 hu p22 p23 p10 a1 p24)
   let p26:=fun hu=>k31 hu p25
   let p27:=fun hu=>k129 p6 hu
   let p28:=nn (fun hu=>k14 hu p27 a1)
   let p29:=fun hu=>k146 hu p28
   let p30:=fun hu=>k299 hu p21
   let p31:=nn (fun hu=>k6 p29 hu p30)
   let p32:=fun hu=>k210 p31 hu
   let p33:=fun hu=>k185 p2 hu
   let p34:=nn (fun hu=>k56 p33 hu p0)
   let p35:=fun hu=>k268 hu p34
   let p36:=fun hu=>k280 p21 hu
   k355 p6 p26 p3 p32 p35 p7 a5 a1 p36
  have k463:c 11 ≠ 2 → c 39 = 2 → c 52 ≠ 1 → c 28 = 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k447 hu a0 a1
   let p1:=fun hu=>k193 a3 hu
   let p2:=fun hu=>k39 hu a3
   let p3:=nn (fun hu=>k462 hu a0 a1 a2 a3 a4)
   let p4:=fun hu=>k22 hu p3
   let p5:=fun hu=>k82 p3 hu
   let p6:=fun hu=>k161 hu a1
   let p7:=nn (fun hu=>k380 p1 p2 hu p4 p5 p6)
   let p8:=fun hu=>k129 p7 hu
   let p9:=nn (fun hu=>k14 hu p8 a0)
   let p10:=fun hu=>k144 p9 hu
   let p11:=fun hu=>k277 p3 hu
   let p12:=fun hu=>k230 hu a1
   let p13:=nn (fun hu=>k32 hu p11 p12)
   let p14:=fun hu=>k292 p13 hu
   let p15:=fun hu=>k421 a0 hu
   let p16:=nn (fun hu=>k72 p14 hu p15)
   let p17:=fun hu=>k118 hu p16
   let p18:=fun hu=>k86 hu a3
   let p19:=nn (fun hu=>k8 hu p17 p18)
   let p20:=fun hu=>k175 p19 hu
   let p21:=nn (fun hu=>k68 p20 a2 hu)
   let p22:=fun hu=>k159 hu p21
   let p23:=nn (fun hu=>k63 p10 hu p22)
   let p24:=fun hu=>k279 hu p23
   let p25:=nn (fun hu=>k352 a1 p0 a4 a0 p21 hu)
   let p26:=fun hu=>k78 p25 hu
   k50 p0 p24 p26
  have k464:c 17 ≠ 1 → c 30 = 2 → c 29 ≠ 0 → c 32 = 2 → c 30 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k190 hu a1
   let p1:=fun hu=>k377 a5 hu
   let p2:=nn (fun hu=>k433 a3 hu a1 a0 a2 p0 p1)
   let p3:=fun hu=>k283 hu p2
   let p4:=nn (fun hu=>k23 hu a0 p3)
   let p5:=fun hu=>k251 hu p2
   let p6:=nn (fun hu=>k19 a5 hu p5)
   let p7:=fun hu=>k95 hu p6
   k346 p4 a4 p0 p7
  have k465:c 17 = 1 → c 1 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k100 hu a0
   let p1:=nn (fun hu=>k3 a1 p0 hu)
   let p2:=fun hu=>k437 hu a2
   let p3:=fun hu=>k152 hu a0
   k344 p1 a2 p2 p3
  have k466:c 29 ≠ 0 → c 32 = 2 → c 30 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k45 hu a1
   let p1:=fun hu=>k308 hu a1
   let p2:=fun hu=>k347 hu p0 p1
   let p3:=fun hu=>k465 hu p2 a2
   let p4:=fun hu=>k464 p3 hu a0 a1 a2 a3
   let p5:=nn (fun hu=>k42 a2 hu p4)
   let p6:=nn (fun hu=>k438 p5 hu a0 a1 a2)
   let p7:=fun hu=>k204 hu p6
   let p8:=nn (fun hu=>k40 a0 hu p7)
   let p9:=fun hu=>k46 hu a1
   let p10:=fun hu=>k437 hu a2
   let p11:=fun hu=>k232 hu p5
   let p12:=fun hu=>k344 hu a2 p10 p11
   let p13:=nn (fun hu=>k428 p0 p9 hu p12)
   let p14:=fun hu=>k312 p13 hu
   let p15:=fun hu=>k377 a3 hu
   let p16:=nn (fun hu=>k71 p14 hu p15)
   k121 p8 p16
  have k467:c 32 = 2 → c 30 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k466 hu a0 a1 a2)
   let p1:=fun hu=>k377 a2 hu
   let p2:=nn (fun hu=>k414 p0 hu p1)
   let p3:=fun hu=>k437 hu a1
   let p4:=fun hu=>k258 hu p2
   let p5:=fun hu=>k333 hu
   let p6:=nn (fun hu=>k7 p4 p5 hu)
   let p7:=fun hu=>k303 p6 hu
   let p8:=nn (fun hu=>k19 a2 hu p7)
   let p9:=fun hu=>k95 hu p8
   let p10:=fun hu=>k344 hu a1 p3 p9
   let p11:=fun hu=>k346 hu a1 p3 p9
   k413 p2 p10 p11 p9 p1
  have k468:c 13 ≠ 1 → c 17 ≠ 1 → c 29 = 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k437 hu a3
   let p1:=fun hu=>k344 hu a3 p0 a0
   let p2:=fun hu=>k346 hu a3 p0 a0
   let p3:=nn (fun hu=>k23 p2 a1 hu)
   let p4:=fun hu=>k153 hu p3
   let p5:=nn (fun hu=>k17 hu a0 p4)
   let p6:=fun hu=>k94 p5 hu
   let p7:=fun hu=>k377 p6 hu
   let p8:=fun hu=>k413 hu p1 p2 a0 p7
   k414 a2 p8 p7
  have k469:c 15 ≠ 0 → c 15 ≠ 1 → c 29 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k333 hu
   let p1:=nn (fun hu=>k19 a0 a1 hu)
   let p2:=fun hu=>k303 hu p1
   let p3:=nn (fun hu=>k7 hu p0 p2)
   let p4:=fun hu=>k377 a0 hu
   let p5:=nn (fun hu=>k414 a2 hu p4)
   k258 p3 p5
  have k470:c 28 = 2 → c 47 ≠ 2 → c 11 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k463 a2 a3 hu a0 a1)
   let p1:=nn (fun hu=>k461 p0 a1 hu a2 a3)
   let p2:=fun hu=>k193 a0 hu
   let p3:=fun hu=>k39 hu a0
   let p4:=fun hu=>k271 hu p0
   let p5:=fun hu=>k379 hu p2 p3 p4
   let p6:=fun hu=>k161 hu a3
   let p7:=nn (fun hu=>k53 p5 hu p6)
   k149 p1 p7
  have k471:c 35 = 2 → c 11 ≠ 2 → c 39 = 2 → c 52 = 1 → c 28 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k158 hu a3
   let p1:=fun hu=>k280 a0 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k144 hu p2
   let p4:=fun hu=>k126 hu a3
   let p5:=fun hu=>k70 a3 hu
   let p6:=nn (fun hu=>k457 a0 hu a4 p4 p5 a5 a1 a2)
   let p7:=fun hu=>k147 p6 hu
   k14 p3 p7 a1
  have k472:c 28 ≠ 0 → c 38 ≠ 1 → c 34 ≠ 1 → c 16 ≠ 0 → c 37 ≠ 2 → c 8 ≠ 1 → c 28 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k458 a0 a1 a6 a5 a7 hu a4
   let p1:=nn (fun hu=>k48 p0 a2 hu)
   let p2:=nn (fun hu=>k380 hu a0 a5 a3 a2 a4)
   k187 p1 p2
  have k473:c 11 ≠ 2 → c 39 = 2 → c 52 = 1 → c 28 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k461 a2 a4 hu a0 a1)
   let p1:=fun hu=>k277 p0 hu
   let p2:=fun hu=>k230 hu a1
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k242 hu p3
   let p5:=fun hu=>k447 hu a0 a1
   let p6:=fun hu=>k471 hu a0 a1 a2 a3 a4
   let p7:=nn (fun hu=>k50 p5 hu p6)
   let p8:=fun hu=>k109 p7 hu
   let p9:=fun hu=>k82 p0 hu
   let p10:=fun hu=>k22 hu p0
   let p11:=fun hu=>k161 hu a1
   let p12:=fun hu=>k271 hu a2
   let p13:=nn (fun hu=>k472 hu p8 p9 p10 p11 p12 a3 a4)
   let p14:=fun hu=>k235 p13 hu
   let p15:=nn (fun hu=>k64 p14 hu a4)
   let p16:=fun hu=>k207 hu p15
   let p17:=fun hu=>k84 hu p13
   let p18:=fun hu=>k176 hu a2
   let p19:=nn (fun hu=>k8 p17 p18 hu)
   let p20:=fun hu=>k116 p19 hu
   k30 p4 p16 p20
  have k474:c 24 = 1 → c 23 ≠ 0 → c 7 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=fun hu=>k436 hu
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k117 hu p2
   let p4:=fun hu=>k243 hu a0
   let p5:=nn (fun hu=>k30 a1 p4 hu)
   let p6:=fun hu=>k116 hu p5
   k8 p3 a2 p6
  have k475:c 29 = 0 → c 15 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k469 a1 hu a0)
   let p1:=fun hu=>k95 hu p0
   let p2:=fun hu=>k250 p0 hu
   let p3:=fun hu=>k377 a1 hu
   let p4:=nn (fun hu=>k395 a0 p2 hu p3)
   let p5:=fun hu=>k111 hu p4
   let p6:=nn (fun hu=>k17 hu p1 a2)
   let p7:=fun hu=>k231 p6 hu
   let p8:=fun hu=>k465 hu p5 p7
   k468 p1 p8 a0 p7
  have k476:c 30 ≠ 0 → c 29 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k467 hu a0 a2
   let p1:=fun hu=>k437 hu a0
   let p2:=nn (fun hu=>k434 hu p0 a1 p1 a0)
   let p3:=fun hu=>k165 hu p2
   let p4:=fun hu=>k373 hu p3
   let p5:=fun hu=>k143 hu p2
   let p6:=fun hu=>k376 hu p4 p5
   let p7:=nn (fun hu=>k44 p6 hu p0)
   let p8:=fun hu=>k74 hu p7
   let p9:=nn (fun hu=>k18 hu p8 p5)
   let p10:=fun hu=>k204 hu p2
   let p11:=nn (fun hu=>k40 a1 hu p10)
   let p12:=fun hu=>k121 p11 hu
   let p13:=fun hu=>k377 a2 hu
   let p14:=nn (fun hu=>k71 hu p12 p13)
   k247 p9 p14
  have k477:c 39 = 2 → c 52 = 1 → c 28 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k336 hu
   let p1:=nn (fun hu=>k473 hu a0 a1 a2 a3)
   let p2:=fun hu=>k130 p1 hu
   let p3:=nn (fun hu=>k67 hu p0 p2)
   let p4:=fun hu=>k309 hu p3
   let p5:=fun hu=>k90 hu a0
   let p6:=fun hu=>k475 hu p4 p5
   let p7:=nn (fun hu=>k476 hu p6 p4)
   let p8:=fun hu=>k231 hu p7
   let p9:=nn (fun hu=>k17 p8 hu p5)
   let p10:=fun hu=>k95 p9 hu
   let p11:=nn (fun hu=>k19 p4 p10 hu)
   let p12:=fun hu=>k251 p11 hu
   let p13:=fun hu=>k330 hu
   let p14:=fun hu=>k182 hu p7
   let p15:=fun hu=>k132 hu a0
   let p16:=nn (fun hu=>k15 p14 hu p15)
   let p17:=fun hu=>k227 p16 hu
   let p18:=nn (fun hu=>k24 p13 p17 hu)
   let p19:=fun hu=>k88 p18 hu
   let p20:=fun hu=>k373 hu p19
   let p21:=fun hu=>k152 p9 hu
   let p22:=fun hu=>k377 p4 hu
   let p23:=fun hu=>k423 hu p6 p12 p20 p21 p22
   let p24:=nn (fun hu=>k52 hu p23 p19)
   let p25:=fun hu=>k319 p24 hu
   let p26:=fun hu=>k317 p16 hu
   let p27:=nn (fun hu=>k59 p25 p26 hu)
   let p28:=fun hu=>k265 p27 hu
   let p29:=fun hu=>k163 p24 hu
   let p30:=nn (fun hu=>k424 hu p28 p29 p6)
   let p31:=fun hu=>k204 hu p30
   let p32:=nn (fun hu=>k40 p6 hu p31)
   let p33:=fun hu=>k143 hu p30
   let p34:=fun hu=>k376 hu p20 p33
   let p35:=fun hu=>k422 hu p34 p33 p12 p21
   let p36:=nn (fun hu=>k71 p35 hu p22)
   k121 p32 p36
  have k478:c 53 = 2 → c 12 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k390 hu a1 a2 a0)
   let p1:=fun hu=>k378 a2 hu a0
   k360 p0 p1 a1 a2 a0
  have k479:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k416 a0 hu)
   let p1:=fun hu=>k131 hu a0
   let p2:=fun hu=>k89 hu a0
   k478 p0 p1 p2
  have k480:c 39 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k326 hu
   let p1:=fun hu=>k479 hu
   k55 p0 p1 a0
  have k481:c 13 = 2 → False :=fun a0=>
   let p0:=fun hu=>k90 a0 hu
   k480 p0
  have k482:c 12 = 2 → False :=fun a0=>
   let p0:=fun hu=>k132 a0 hu
   k480 p0
  have k483:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k161 a0 hu
   k480 p0
  have k484:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k230 a0 hu
   k480 p0
  have k485:c 25 = 2 → False :=fun a0=>
   let p0:=fun hu=>k322 a0 hu
   k480 p0
  have k486:c 24 = 0 → c 7 = 2 → c 35 ≠ 0 → c 28 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k242 hu a0
   let p1:=fun hu=>k116 a1 hu
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k207 p2 hu
   let p4:=nn (fun hu=>k64 hu p3 a4)
   let p5:=fun hu=>k235 hu p4
   let p6:=nn (fun hu=>k480 hu)
   let p7:=fun hu=>k477 p6 hu a3 a4
   let p8:=fun hu=>k177 a1 hu
   let p9:=nn (fun hu=>k68 hu p7 p8)
   let p10:=fun hu=>k125 hu p9
   let p11:=fun hu=>k292 a0 hu
   let p12:=fun hu=>k119 a1 hu
   let p13:=nn (fun hu=>k72 p11 hu p12)
   let p14:=fun hu=>k225 hu p13
   let p15:=nn (fun hu=>k60 p10 p14 hu)
   let p16:=fun hu=>k256 hu p15
   let p17:=nn (fun hu=>k50 a2 hu p16)
   let p18:=fun hu=>k109 p17 hu
   let p19:=fun hu=>k215 hu p17
   let p20:=fun hu=>k276 hu a0
   let p21:=fun hu=>k483 hu
   let p22:=nn (fun hu=>k38 p5 hu a3)
   let p23:=fun hu=>k134 hu p22
   k472 p5 p18 p19 p20 p21 p23 a3 a4
  have k487:c 7 = 2 → c 11 ≠ 2 → c 28 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k480 hu)
   let p1:=fun hu=>k447 hu a1 p0
   let p2:=fun hu=>k486 hu a0 p1 a2 a3
   let p3:=fun hu=>k484 hu
   let p4:=nn (fun hu=>k32 p2 hu p3)
   let p5:=fun hu=>k9 hu a0
   let p6:=nn (fun hu=>k474 p4 hu p5)
   let p7:=fun hu=>k289 p6 hu
   let p8:=fun hu=>k485 hu
   let p9:=nn (fun hu=>k34 p7 hu p8)
   let p10:=fun hu=>k210 hu p9
   let p11:=fun hu=>k293 p4 hu
   let p12:=fun hu=>k119 a0 hu
   let p13:=nn (fun hu=>k72 hu p11 p12)
   let p14:=fun hu=>k295 hu p13
   let p15:=fun hu=>k277 hu p4
   let p16:=nn (fun hu=>k456 hu p15 a1 p0)
   let p17:=fun hu=>k81 hu p16
   let p18:=nn (fun hu=>k21 p17 p15 hu)
   let p19:=fun hu=>k221 hu p18
   let p20:=nn (fun hu=>k11 p14 hu p19)
   let p21:=fun hu=>k77 p20 hu
   let p22:=nn (fun hu=>k50 p1 p21 hu)
   let p23:=fun hu=>k299 hu p22
   let p24:=nn (fun hu=>k6 hu p10 p23)
   let p25:=fun hu=>k146 p24 hu
   let p26:=fun hu=>k477 p0 hu a2 a3
   let p27:=fun hu=>k177 a0 hu
   let p28:=nn (fun hu=>k68 hu p26 p27)
   let p29:=fun hu=>k157 hu p28
   let p30:=fun hu=>k280 p22 hu
   let p31:=nn (fun hu=>k63 p29 hu p30)
   let p32:=fun hu=>k145 hu p31
   k14 p25 p32 a1
  have k488:c 7 = 1 → c 11 ≠ 2 → c 28 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=fun hu=>k421 a1 hu
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k295 hu p2
   let p4:=fun hu=>k85 a0 hu
   let p5:=nn (fun hu=>k38 hu p4 a2)
   let p6:=nn (fun hu=>k480 hu)
   let p7:=fun hu=>k440 p5 hu p6
   let p8:=fun hu=>k485 hu
   let p9:=fun hu=>k224 hu p2
   let p10:=fun hu=>k448 hu a3 p9 a1 p6
   let p11:=fun hu=>k9 a0 hu
   let p12:=fun hu=>k383 p5 hu a3 p8 p10 a1 p11
   let p13:=nn (fun hu=>k50 p7 hu p12)
   let p14:=fun hu=>k77 hu p13
   let p15:=nn (fun hu=>k11 p3 p14 hu)
   let p16:=fun hu=>k292 hu p2
   let p17:=fun hu=>k484 hu
   let p18:=nn (fun hu=>k32 p16 hu p17)
   let p19:=fun hu=>k277 hu p18
   let p20:=nn (fun hu=>k456 hu p19 a1 p6)
   let p21:=fun hu=>k81 hu p20
   let p22:=nn (fun hu=>k21 p21 p19 hu)
   k221 p15 p22
  have k489:c 11 ≠ 2 → c 28 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k488 hu a0 a1 a2
   let p1:=fun hu=>k487 hu a0 a1 a2
   let p2:=nn (fun hu=>k8 hu p0 p1)
   let p3:=fun hu=>k114 p2 hu
   let p4:=fun hu=>k474 hu p3 p0
   let p5:=fun hu=>k484 hu
   let p6:=nn (fun hu=>k32 hu p4 p5)
   let p7:=nn (fun hu=>k480 hu)
   let p8:=fun hu=>k447 hu a0 p7
   let p9:=fun hu=>k175 p2 hu
   let p10:=fun hu=>k477 p7 hu a1 a2
   let p11:=nn (fun hu=>k68 p9 p10 hu)
   let p12:=nn (fun hu=>k352 p7 p8 a2 a0 p11 hu)
   let p13:=fun hu=>k12 hu p12
   let p14:=nn (fun hu=>k442 p6 hu p13)
   let p15:=fun hu=>k84 p2 hu
   let p16:=nn (fun hu=>k38 p15 hu a1)
   let p17:=fun hu=>k134 hu p16
   let p18:=fun hu=>k272 hu p11
   let p19:=nn (fun hu=>k10 hu p17 p18)
   let p20:=fun hu=>k323 p19 hu
   let p21:=fun hu=>k483 hu
   let p22:=nn (fun hu=>k53 p20 hu p21)
   k149 p14 p22
  have k490:c 15 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k481 hu
   let p1:=fun hu=>k475 hu a0 p0
   let p2:=nn (fun hu=>k476 hu p1 a0)
   let p3:=fun hu=>k231 hu p2
   let p4:=nn (fun hu=>k17 p3 hu p0)
   let p5:=fun hu=>k95 p4 hu
   let p6:=nn (fun hu=>k19 a0 p5 hu)
   let p7:=fun hu=>k251 p6 hu
   let p8:=fun hu=>k330 hu
   let p9:=fun hu=>k182 hu p2
   let p10:=fun hu=>k482 hu
   let p11:=nn (fun hu=>k15 p9 hu p10)
   let p12:=fun hu=>k227 p11 hu
   let p13:=nn (fun hu=>k24 p8 p12 hu)
   let p14:=fun hu=>k88 p13 hu
   let p15:=fun hu=>k373 hu p14
   let p16:=fun hu=>k152 p4 hu
   let p17:=fun hu=>k377 a0 hu
   let p18:=fun hu=>k423 hu p1 p7 p15 p16 p17
   let p19:=nn (fun hu=>k52 hu p18 p14)
   let p20:=fun hu=>k319 p19 hu
   let p21:=fun hu=>k317 p11 hu
   let p22:=nn (fun hu=>k59 p20 p21 hu)
   let p23:=fun hu=>k265 p22 hu
   let p24:=fun hu=>k163 p19 hu
   let p25:=nn (fun hu=>k424 hu p23 p24 p1)
   let p26:=fun hu=>k204 hu p25
   let p27:=nn (fun hu=>k40 p1 hu p26)
   let p28:=fun hu=>k143 hu p25
   let p29:=fun hu=>k376 hu p15 p28
   let p30:=fun hu=>k422 hu p29 p28 p7 p16
   let p31:=nn (fun hu=>k71 p30 hu p17)
   k121 p27 p31
  have k491:c 51 = 0 → False :=fun a0=>
   let p0:=fun hu=>k309 hu a0
   k490 p0
  have k492:c 51 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k491 hu
   let p1:=fun hu=>k336 hu
   k67 p0 p1 a0
  have k493:c 11 = 2 → False :=fun a0=>
   let p0:=fun hu=>k130 a0 hu
   k492 p0
  have k494:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k493 hu
   let p1:=nn (fun hu=>k480 hu)
   k447 a0 p0 p1
  have k495:c 47 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k493 hu
   let p1:=nn (fun hu=>k480 hu)
   let p2:=fun hu=>k470 hu a0 p0 p1
   k489 p0 p2 a0
  have k496:c 20 = 2 → False :=fun a0=>
   let p0:=fun hu=>k107 a0 hu
   k495 p0
  have k497:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k208 a0 hu
   k495 p0
  have k498:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k237 a0 hu
   k495 p0
  have k499:c 23 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k494 hu
   let p1:=fun hu=>k497 hu
   let p2:=nn (fun hu=>k30 a0 hu p1)
   let p3:=fun hu=>k290 p2 hu
   let p4:=fun hu=>k485 hu
   let p5:=nn (fun hu=>k34 hu p3 p4)
   let p6:=fun hu=>k79 hu p5
   let p7:=fun hu=>k496 hu
   let p8:=nn (fun hu=>k26 p6 hu p7)
   let p9:=fun hu=>k173 p8 hu
   let p10:=nn (fun hu=>k495 hu)
   let p11:=fun hu=>k115 hu p2
   let p12:=nn (fun hu=>k8 hu p11 a1)
   let p13:=fun hu=>k175 p12 hu
   let p14:=fun hu=>k493 hu
   let p15:=nn (fun hu=>k455 p10 p13 hu p7 p11 a0 p0 p14 p4)
   let p16:=fun hu=>k280 hu p15
   k50 p0 p9 p16
  have k500:c 7 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k499 hu a0)
   let p1:=fun hu=>k289 p0 hu
   let p2:=fun hu=>k485 hu
   let p3:=nn (fun hu=>k34 p1 hu p2)
   let p4:=fun hu=>k210 hu p3
   let p5:=fun hu=>k494 hu
   let p6:=fun hu=>k114 hu p0
   let p7:=nn (fun hu=>k8 p6 hu a0)
   let p8:=fun hu=>k118 p7 hu
   let p9:=fun hu=>k436 hu
   let p10:=nn (fun hu=>k72 hu p8 p9)
   let p11:=fun hu=>k295 hu p10
   let p12:=fun hu=>k242 p0 hu
   let p13:=fun hu=>k484 hu
   let p14:=nn (fun hu=>k32 p12 hu p13)
   let p15:=fun hu=>k277 hu p14
   let p16:=fun hu=>k493 hu
   let p17:=nn (fun hu=>k480 hu)
   let p18:=nn (fun hu=>k456 hu p15 p16 p17)
   let p19:=fun hu=>k81 hu p18
   let p20:=nn (fun hu=>k21 p19 p15 hu)
   let p21:=fun hu=>k221 hu p20
   let p22:=nn (fun hu=>k11 p11 hu p21)
   let p23:=fun hu=>k77 p22 hu
   let p24:=nn (fun hu=>k50 p5 p23 hu)
   let p25:=fun hu=>k299 hu p24
   let p26:=nn (fun hu=>k6 hu p4 p25)
   let p27:=fun hu=>k146 p26 hu
   let p28:=fun hu=>k497 hu
   let p29:=fun hu=>k496 hu
   let p30:=fun hu=>k256 p24 hu
   let p31:=nn (fun hu=>k387 p7 p28 p29 p2 hu p16 p30)
   let p32:=fun hu=>k498 hu
   let p33:=nn (fun hu=>k453 p31 hu p32 p6)
   let p34:=fun hu=>k129 p33 hu
   k14 p27 p34 p16
  have k501:c 52 = 2 → False :=fun a0=>
   let p0:=fun hu=>k177 hu a0
   k500 p0
  have k502:c 24 = 1 → False :=fun a0=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=fun hu=>k436 hu
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k224 hu p2
   let p4:=fun hu=>k494 hu
   let p5:=fun hu=>k295 hu p2
   let p6:=fun hu=>k277 hu a0
   let p7:=fun hu=>k493 hu
   let p8:=nn (fun hu=>k480 hu)
   let p9:=nn (fun hu=>k456 hu p6 p7 p8)
   let p10:=fun hu=>k81 hu p9
   let p11:=nn (fun hu=>k21 p10 p6 hu)
   let p12:=fun hu=>k221 hu p11
   let p13:=nn (fun hu=>k11 p5 hu p12)
   let p14:=fun hu=>k77 p13 hu
   let p15:=nn (fun hu=>k50 p4 p14 hu)
   let p16:=fun hu=>k256 p15 hu
   let p17:=nn (fun hu=>k60 p3 hu p16)
   let p18:=fun hu=>k126 p17 hu
   let p19:=fun hu=>k501 hu
   let p20:=nn (fun hu=>k68 hu p18 p19)
   let p21:=fun hu=>k157 hu p20
   let p22:=fun hu=>k243 hu a0
   let p23:=fun hu=>k497 hu
   let p24:=nn (fun hu=>k30 hu p22 p23)
   let p25:=fun hu=>k289 p24 hu
   let p26:=fun hu=>k485 hu
   let p27:=nn (fun hu=>k34 p25 hu p26)
   let p28:=fun hu=>k210 hu p27
   let p29:=fun hu=>k299 hu p15
   let p30:=nn (fun hu=>k6 hu p28 p29)
   let p31:=fun hu=>k146 p30 hu
   let p32:=nn (fun hu=>k14 p31 hu p7)
   let p33:=fun hu=>k145 p32 hu
   let p34:=fun hu=>k280 p15 hu
   k63 p21 p33 p34
  have k503:c 24 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k502 hu
   let p1:=fun hu=>k484 hu
   k32 a0 p0 p1
  have k504:c 23 = 0 → False :=fun a0=>
   let p0:=fun hu=>k242 a0 hu
   k503 p0
  have k505:c 54 = 0 → False :=fun a0=>
   let p0:=fun hu=>k292 hu a0
   k503 p0
  have k506:c 23 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k504 hu
   let p1:=fun hu=>k497 hu
   k30 p0 a0 p1
  have k507:c 54 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k505 hu
   let p1:=fun hu=>k436 hu
   k72 p0 a0 p1
  have k508:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k290 hu a0
   k506 p0
  have k509:c 44 = 1 → False :=fun a0=>
   let p0:=fun hu=>k225 a0 hu
   k507 p0
  have k510:c 25 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k508 hu
   let p1:=fun hu=>k485 hu
   k34 a0 p0 p1
  have k511:c 5 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k510 hu)
   let p1:=fun hu=>k494 hu
   let p2:=fun hu=>k496 hu
   k338 p0 a0 p1 p2
  have k512:c 11 = 1 → False :=fun a0=>
   let p0:=fun hu=>k147 hu a0
   k511 p0
  have k513:c 35 = 1 → False :=fun a0=>
   let p0:=fun hu=>k298 hu a0
   k511 p0
  have k514:c 11 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k512 hu
   let p1:=fun hu=>k493 hu
   k14 a0 p0 p1
  have k515:c 35 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k494 hu
   let p1:=fun hu=>k513 hu
   k50 p0 p1 a0
  have k516:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k144 hu a0
   k514 p0
  have k517:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k256 hu a0
   k515 p0
  have k518:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k280 hu a0
   k515 p0
  have k519:c 46 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k516 hu
   let p1:=fun hu=>k518 hu
   k63 p0 a0 p1
  have k520:c 44 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k509 hu
   let p1:=fun hu=>k517 hu
   k60 a0 p0 p1
  have k521:c 52 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k519 hu)
   let p1:=fun hu=>k501 hu
   let p2:=nn (fun hu=>k68 a0 hu p1)
   k158 p0 p2
  have k522:False :=
   let p0:=nn (fun hu=>k520 hu)
   let p1:=nn (fun hu=>k521 hu)
   k125 p0 p1
  exact k522
