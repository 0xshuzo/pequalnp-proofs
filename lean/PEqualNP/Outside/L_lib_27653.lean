import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27653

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

end PEqualNP.Outside.L_lib_27653

open PEqualNP.Outside.L_lib_27653 in
theorem PEqualNP.Outside.L_lib_27653 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 7), (0, 12), (0, 27), (0, 47), (1, 9), (1, 12), (1, 22), (1, 27), (2, 15), (2, 19), (2, 31), (2, 36), (3, 11), (3, 34), (3, 35), (3, 53), (4, 16), (4, 18), (4, 42), (4, 52), (5, 28), (5, 39), (5, 43), (6, 21), (6, 26), (6, 32), (7, 14), (7, 43), (8, 10), (8, 14), (8, 17), (8, 20), (9, 33), (9, 43), (10, 40), (10, 47), (10, 49), (11, 13), (11, 38), (11, 44), (12, 35), (12, 42), (12, 51), (12, 53), (13, 32), (13, 35), (14, 47), (14, 50), (15, 32), (15, 54), (16, 32), (16, 48), (17, 25), (17, 37), (17, 50), (18, 19), (18, 36), (18, 48), (19, 23), (19, 42), (20, 33), (20, 37), (20, 40), (21, 42), (21, 52), (21, 53), (22, 33), (22, 37), (22, 51), (23, 31), (23, 45), (23, 46), (24, 40), (24, 43), (24, 49), (25, 39), (25, 43), (26, 30), (26, 34), (26, 53), (27, 43), (28, 41), (28, 45), (28, 51), (29, 33), (29, 40), (29, 43), (30, 32), (30, 54), (31, 32), (32, 38), (32, 46), (32, 52), (34, 44), (34, 54), (35, 46), (36, 44), (36, 54), (37, 39), (38, 48), (39, 51), (41, 43), (41, 49), (43, 50), (44, 48), (45, 47), (45, 49)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 5) (col0 43) (col0 n)
  have h : ∀ e ∈ [(0, 7), (0, 12), (0, 27), (0, 47), (1, 9), (1, 12), (1, 22), (1, 27), (2, 15), (2, 19), (2, 31), (2, 36), (3, 11), (3, 34), (3, 35), (3, 53), (4, 16), (4, 18), (4, 42), (4, 52), (5, 28), (5, 39), (5, 43), (6, 21), (6, 26), (6, 32), (7, 14), (7, 43), (8, 10), (8, 14), (8, 17), (8, 20), (9, 33), (9, 43), (10, 40), (10, 47), (10, 49), (11, 13), (11, 38), (11, 44), (12, 35), (12, 42), (12, 51), (12, 53), (13, 32), (13, 35), (14, 47), (14, 50), (15, 32), (15, 54), (16, 32), (16, 48), (17, 25), (17, 37), (17, 50), (18, 19), (18, 36), (18, 48), (19, 23), (19, 42), (20, 33), (20, 37), (20, 40), (21, 42), (21, 52), (21, 53), (22, 33), (22, 37), (22, 51), (23, 31), (23, 45), (23, 46), (24, 40), (24, 43), (24, 49), (25, 39), (25, 43), (26, 30), (26, 34), (26, 53), (27, 43), (28, 41), (28, 45), (28, 51), (29, 33), (29, 40), (29, 43), (30, 32), (30, 54), (31, 32), (32, 38), (32, 46), (32, 52), (34, 44), (34, 54), (35, 46), (36, 44), (36, 54), (37, 39), (38, 48), (39, 51), (41, 43), (41, 49), (43, 50), (44, 48), (45, 47), (45, 49)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 5) (col0 43) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 5 = 0 := perm_left (col0 5) (col0 43)
  have cv0 : c 43 = 1 := perm_right (col0 5) (col0 43) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have k0 : c 5 ≠ 0 → False := fun h => h cu0
  have k1 : c 43 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k9 : c 3 = 0 → c 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k10 : c 3 = 1 → c 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k11 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k12 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k15 : c 8 = 0 → c 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k16 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k17 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k18 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k19 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k20 : c 11 = 0 → c 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k21 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k22 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k23 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k24 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k26 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k27 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k28 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k29 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k30 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k31 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k32 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k33 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k34 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k35 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k36 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k37 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k38 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k39 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k40 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k41 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k42 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k43 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k44 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k45 : c 31 = 0 → c 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k47 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k48 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k49 : c 32 = 1 → c 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k51 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k52 : c 34 = 0 → c 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k54 : c 35 = 0 → c 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k55 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k56 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k58 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k59 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k60 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k61 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k62 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k63 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k64 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k65 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k66 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k67 : c 44 = 0 → c 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k68 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k69 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k70 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k71 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k72 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k73 : c 48 = 0 → c 48 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k74 : c 48 = 1 → c 48 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k75 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k76 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k77 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k78 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k79 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k80 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k81 : c 0 = 0 → c 7 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k82 : c 0 = 2 → c 7 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k83 : c 0 = 0 → c 12 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k84 : c 0 = 1 → c 12 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k85 : c 0 = 2 → c 12 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k86 : c 0 = 0 → c 27 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k87 : c 0 = 2 → c 27 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k88 : c 0 = 0 → c 47 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k89 : c 0 = 1 → c 47 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k90 : c 0 = 2 → c 47 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k91 : c 1 = 0 → c 9 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k92 : c 1 = 2 → c 9 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k93 : c 1 = 0 → c 12 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k94 : c 1 = 1 → c 12 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k95 : c 1 = 2 → c 12 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k96 : c 1 = 0 → c 22 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k97 : c 1 = 1 → c 22 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k98 : c 1 = 2 → c 22 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k99 : c 1 = 0 → c 27 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k100 : c 1 = 2 → c 27 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k101 : c 2 = 0 → c 15 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k102 : c 2 = 1 → c 15 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k103 : c 2 = 2 → c 15 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k104 : c 2 = 0 → c 19 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k105 : c 2 = 1 → c 19 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k106 : c 2 = 2 → c 19 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k107 : c 2 = 0 → c 31 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k108 : c 2 = 1 → c 31 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k109 : c 2 = 2 → c 31 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k110 : c 2 = 0 → c 36 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k111 : c 2 = 1 → c 36 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k112 : c 2 = 2 → c 36 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k113 : c 3 = 0 → c 11 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k114 : c 3 = 1 → c 11 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k115 : c 3 = 2 → c 11 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k116 : c 3 = 0 → c 34 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k117 : c 3 = 1 → c 34 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k118 : c 3 = 2 → c 34 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k119 : c 3 = 0 → c 35 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k120 : c 3 = 1 → c 35 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k121 : c 3 = 2 → c 35 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k122 : c 3 = 0 → c 53 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k123 : c 3 = 1 → c 53 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k124 : c 3 = 2 → c 53 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k125 : c 4 = 0 → c 16 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k126 : c 4 = 1 → c 16 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k127 : c 4 = 2 → c 16 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k128 : c 4 = 0 → c 18 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k129 : c 4 = 1 → c 18 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k130 : c 4 = 2 → c 18 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k131 : c 4 = 0 → c 42 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k132 : c 4 = 1 → c 42 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k133 : c 4 = 2 → c 42 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k134 : c 4 = 0 → c 52 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k135 : c 4 = 1 → c 52 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k136 : c 4 = 2 → c 52 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k137 : c 5 = 0 → c 28 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k138 : c 5 = 0 → c 39 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k139 : c 6 = 0 → c 21 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k140 : c 6 = 1 → c 21 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k141 : c 6 = 2 → c 21 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k142 : c 6 = 0 → c 26 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k143 : c 6 = 1 → c 26 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k144 : c 6 = 2 → c 26 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k145 : c 6 = 0 → c 32 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k146 : c 6 = 1 → c 32 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k147 : c 6 = 2 → c 32 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k148 : c 7 = 0 → c 14 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k149 : c 7 = 2 → c 14 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k150 : c 7 = 1 → c 43 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k151 : c 8 = 0 → c 10 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k152 : c 8 = 1 → c 10 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k153 : c 8 = 2 → c 10 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k154 : c 8 = 0 → c 14 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k155 : c 8 = 1 → c 14 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k156 : c 8 = 2 → c 14 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k157 : c 8 = 1 → c 17 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k158 : c 8 = 2 → c 17 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k159 : c 8 = 0 → c 20 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k160 : c 8 = 1 → c 20 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k161 : c 8 = 2 → c 20 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k162 : c 9 = 0 → c 33 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k163 : c 9 = 2 → c 33 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k164 : c 9 = 1 → c 43 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k165 : c 10 = 0 → c 40 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k166 : c 10 = 1 → c 40 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k167 : c 10 = 2 → c 40 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k168 : c 10 = 0 → c 47 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k169 : c 10 = 1 → c 47 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k170 : c 10 = 2 → c 47 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k171 : c 10 = 1 → c 49 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k172 : c 10 = 2 → c 49 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k173 : c 11 = 0 → c 13 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k174 : c 11 = 1 → c 13 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k175 : c 11 = 2 → c 13 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k176 : c 11 = 0 → c 38 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k177 : c 11 = 1 → c 38 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k178 : c 11 = 2 → c 38 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k179 : c 11 = 0 → c 44 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k180 : c 11 = 1 → c 44 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k181 : c 11 = 2 → c 44 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k182 : c 12 = 0 → c 35 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k183 : c 12 = 1 → c 35 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k184 : c 12 = 2 → c 35 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k185 : c 12 = 0 → c 42 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k186 : c 12 = 1 → c 42 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k187 : c 12 = 2 → c 42 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k188 : c 12 = 0 → c 51 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k189 : c 12 = 1 → c 51 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k190 : c 12 = 2 → c 51 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k191 : c 12 = 0 → c 53 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k192 : c 12 = 1 → c 53 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k193 : c 12 = 2 → c 53 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k194 : c 13 = 0 → c 32 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k195 : c 13 = 1 → c 32 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k196 : c 13 = 2 → c 32 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k197 : c 13 = 0 → c 35 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k198 : c 13 = 1 → c 35 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k199 : c 13 = 2 → c 35 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k200 : c 14 = 0 → c 47 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k201 : c 14 = 1 → c 47 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k202 : c 14 = 2 → c 47 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k203 : c 14 = 0 → c 50 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k204 : c 14 = 2 → c 50 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k205 : c 15 = 0 → c 32 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k206 : c 15 = 1 → c 32 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k207 : c 15 = 2 → c 32 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k208 : c 15 = 0 → c 54 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k209 : c 15 = 1 → c 54 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k210 : c 15 = 2 → c 54 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k211 : c 16 = 0 → c 32 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k212 : c 16 = 1 → c 32 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k213 : c 16 = 2 → c 32 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k214 : c 16 = 0 → c 48 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k215 : c 16 = 1 → c 48 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k216 : c 16 = 2 → c 48 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k217 : c 17 = 0 → c 25 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k218 : c 17 = 0 → c 37 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k219 : c 17 = 1 → c 37 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k220 : c 17 = 2 → c 37 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k221 : c 17 = 0 → c 50 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k222 : c 17 = 2 → c 50 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k223 : c 18 = 0 → c 19 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k224 : c 18 = 1 → c 19 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k225 : c 18 = 2 → c 19 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k226 : c 18 = 0 → c 36 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k227 : c 18 = 1 → c 36 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k228 : c 18 = 2 → c 36 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k229 : c 18 = 0 → c 48 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k230 : c 18 = 1 → c 48 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k231 : c 18 = 2 → c 48 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k232 : c 19 = 0 → c 23 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k233 : c 19 = 1 → c 23 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k234 : c 19 = 2 → c 23 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k235 : c 19 = 0 → c 42 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k236 : c 19 = 1 → c 42 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k237 : c 19 = 2 → c 42 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k238 : c 20 = 0 → c 33 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k239 : c 20 = 1 → c 33 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k240 : c 20 = 2 → c 33 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k241 : c 20 = 0 → c 37 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k242 : c 20 = 1 → c 37 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k243 : c 20 = 2 → c 37 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k244 : c 20 = 0 → c 40 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k245 : c 20 = 1 → c 40 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k246 : c 20 = 2 → c 40 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k247 : c 21 = 0 → c 42 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k248 : c 21 = 1 → c 42 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k249 : c 21 = 2 → c 42 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k250 : c 21 = 0 → c 52 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k251 : c 21 = 1 → c 52 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k252 : c 21 = 2 → c 52 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k253 : c 21 = 0 → c 53 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k254 : c 21 = 1 → c 53 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k255 : c 21 = 2 → c 53 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k256 : c 22 = 0 → c 33 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k257 : c 22 = 1 → c 33 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k258 : c 22 = 2 → c 33 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k259 : c 22 = 0 → c 37 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k260 : c 22 = 1 → c 37 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k261 : c 22 = 2 → c 37 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k262 : c 22 = 0 → c 51 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k263 : c 22 = 1 → c 51 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k264 : c 22 = 2 → c 51 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k265 : c 23 = 0 → c 31 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k266 : c 23 = 1 → c 31 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k267 : c 23 = 2 → c 31 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k268 : c 23 = 0 → c 45 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k269 : c 23 = 1 → c 45 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k270 : c 23 = 2 → c 45 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k271 : c 23 = 0 → c 46 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k272 : c 23 = 1 → c 46 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k273 : c 23 = 2 → c 46 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k274 : c 24 = 0 → c 40 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k275 : c 24 = 2 → c 40 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k276 : c 24 = 1 → c 43 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k277 : c 24 = 0 → c 49 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k278 : c 24 = 2 → c 49 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k279 : c 25 = 2 → c 39 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k280 : c 25 = 1 → c 43 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k281 : c 26 = 0 → c 30 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k282 : c 26 = 1 → c 30 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k283 : c 26 = 2 → c 30 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k284 : c 26 = 0 → c 34 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k285 : c 26 = 1 → c 34 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k286 : c 26 = 2 → c 34 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k287 : c 26 = 0 → c 53 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k288 : c 26 = 1 → c 53 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k289 : c 26 = 2 → c 53 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k290 : c 27 = 1 → c 43 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k291 : c 28 = 2 → c 41 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k292 : c 28 = 1 → c 45 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k293 : c 28 = 2 → c 45 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k294 : c 28 = 1 → c 51 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k295 : c 28 = 2 → c 51 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k296 : c 29 = 0 → c 33 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k297 : c 29 = 2 → c 33 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k298 : c 29 = 0 → c 40 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k299 : c 29 = 2 → c 40 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k300 : c 29 = 1 → c 43 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k301 : c 30 = 0 → c 32 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k302 : c 30 = 1 → c 32 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k303 : c 30 = 2 → c 32 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k304 : c 30 = 0 → c 54 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k305 : c 30 = 1 → c 54 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k306 : c 30 = 2 → c 54 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k307 : c 31 = 0 → c 32 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k308 : c 31 = 1 → c 32 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k309 : c 31 = 2 → c 32 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k310 : c 32 = 0 → c 38 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k311 : c 32 = 1 → c 38 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k312 : c 32 = 2 → c 38 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k313 : c 32 = 0 → c 46 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k314 : c 32 = 1 → c 46 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k315 : c 32 = 2 → c 46 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k316 : c 32 = 0 → c 52 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k317 : c 32 = 1 → c 52 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k318 : c 32 = 2 → c 52 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k319 : c 34 = 0 → c 44 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k320 : c 34 = 1 → c 44 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k321 : c 34 = 2 → c 44 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k322 : c 34 = 0 → c 54 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k323 : c 34 = 1 → c 54 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k324 : c 34 = 2 → c 54 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k325 : c 35 = 0 → c 46 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k326 : c 35 = 1 → c 46 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k327 : c 35 = 2 → c 46 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k328 : c 36 = 0 → c 44 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k329 : c 36 = 1 → c 44 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k330 : c 36 = 2 → c 44 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k331 : c 36 = 0 → c 54 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k332 : c 36 = 1 → c 54 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k333 : c 36 = 2 → c 54 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k334 : c 37 = 1 → c 39 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k335 : c 37 = 2 → c 39 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k336 : c 38 = 0 → c 48 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k337 : c 38 = 1 → c 48 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k338 : c 38 = 2 → c 48 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k339 : c 39 = 1 → c 51 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k340 : c 39 = 2 → c 51 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k341 : c 41 = 1 → c 43 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k342 : c 41 = 0 → c 49 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k343 : c 43 = 1 → c 50 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k344 : c 44 = 0 → c 48 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k345 : c 44 = 1 → c 48 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k346 : c 44 = 2 → c 48 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k347 : c 45 = 0 → c 47 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k348 : c 45 = 1 → c 47 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k349 : c 45 = 2 → c 47 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k350 : c 45 = 0 → c 49 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k351 : c 45 = 1 → c 49 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k352 : c 45 = 2 → c 49 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k353:c 28 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k137 p0 a0
  have k354:c 39 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k138 p0 a0
  have k355:c 7 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k150 a0 p0
  have k356:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k164 a0 p0
  have k357:c 24 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k276 a0 p0
  have k358:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k280 a0 p0
  have k359:c 27 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k290 a0 p0
  have k360:c 29 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k300 a0 p0
  have k361:c 41 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k341 a0 p0
  have k362:c 50 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k343 p0 a0
  have k363:c 44 = 1 → c 48 = 2 → c 52 = 2 → c 26 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k329 hu a0
   let p1:=fun hu=>k333 hu a4
   let p2:=nn (fun hu=>k55 hu p0 p1)
   let p3:=fun hu=>k226 hu p2
   let p4:=fun hu=>k231 hu a1
   let p5:=nn (fun hu=>k29 p3 hu p4)
   let p6:=fun hu=>k129 hu p5
   let p7:=fun hu=>k136 hu a2
   let p8:=nn (fun hu=>k11 hu p6 p7)
   let p9:=fun hu=>k125 p8 hu
   let p10:=fun hu=>k216 hu a1
   let p11:=nn (fun hu=>k26 p9 hu p10)
   let p12:=fun hu=>k320 hu a0
   let p13:=fun hu=>k324 hu a4
   let p14:=nn (fun hu=>k51 hu p12 p13)
   let p15:=fun hu=>k284 hu p14
   let p16:=nn (fun hu=>k39 p15 hu a3)
   let p17:=fun hu=>k282 p16 hu
   let p18:=fun hu=>k306 hu a4
   let p19:=nn (fun hu=>k43 hu p17 p18)
   let p20:=fun hu=>k301 p19 hu
   let p21:=fun hu=>k318 hu a2
   let p22:=nn (fun hu=>k47 p20 hu p21)
   k212 p11 p22
  have k364:c 46 = 2 → c 42 ≠ 1 → c 19 ≠ 0 → c 35 ≠ 0 → c 23 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k327 hu a0
   let p1:=nn (fun hu=>k53 a3 hu p0)
   let p2:=fun hu=>k183 hu p1
   let p3:=nn (fun hu=>k21 hu p2 a5)
   let p4:=fun hu=>k185 p3 hu
   let p5:=fun hu=>k273 hu a0
   let p6:=nn (fun hu=>k36 a4 hu p5)
   let p7:=fun hu=>k233 hu p6
   let p8:=nn (fun hu=>k31 a2 p7 hu)
   let p9:=fun hu=>k237 p8 hu
   k64 p4 a1 p9
  have k365:c 48 = 2 → c 52 = 2 → c 26 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k363 hu a0 a1 a2 a3
   let p1:=fun hu=>k346 hu a0
   let p2:=nn (fun hu=>k66 hu p0 p1)
   let p3:=fun hu=>k328 hu p2
   let p4:=fun hu=>k333 hu a3
   let p5:=nn (fun hu=>k55 p3 hu p4)
   let p6:=fun hu=>k227 hu p5
   let p7:=fun hu=>k231 hu a0
   let p8:=nn (fun hu=>k29 hu p6 p7)
   let p9:=fun hu=>k128 hu p8
   let p10:=fun hu=>k136 hu a1
   let p11:=nn (fun hu=>k11 p9 hu p10)
   let p12:=fun hu=>k126 p11 hu
   let p13:=fun hu=>k216 hu a0
   let p14:=nn (fun hu=>k26 hu p12 p13)
   let p15:=fun hu=>k319 hu p2
   let p16:=fun hu=>k324 hu a3
   let p17:=nn (fun hu=>k51 p15 hu p16)
   let p18:=fun hu=>k285 hu p17
   let p19:=nn (fun hu=>k39 hu p18 a2)
   let p20:=fun hu=>k281 p19 hu
   let p21:=fun hu=>k306 hu a3
   let p22:=nn (fun hu=>k43 p20 hu p21)
   let p23:=fun hu=>k302 p22 hu
   let p24:=fun hu=>k318 hu a1
   let p25:=nn (fun hu=>k47 hu p23 p24)
   k211 p14 p25
  have k366:c 34 = 1 → c 38 ≠ 1 → c 42 ≠ 1 → c 19 ≠ 0 → c 23 ≠ 0 → c 32 ≠ 2 → c 53 = 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k285 hu a0
   let p1:=fun hu=>k289 hu a6
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k281 p2 hu
   let p4:=nn (fun hu=>k43 p3 hu a7)
   let p5:=fun hu=>k302 p4 hu
   let p6:=nn (fun hu=>k47 hu p5 a5)
   let p7:=fun hu=>k194 hu p6
   let p8:=fun hu=>k117 hu a0
   let p9:=fun hu=>k124 hu a6
   let p10:=nn (fun hu=>k7 hu p8 p9)
   let p11:=fun hu=>k113 p10 hu
   let p12:=fun hu=>k310 p6 hu
   let p13:=nn (fun hu=>k59 p12 a1 hu)
   let p14:=fun hu=>k178 hu p13
   let p15:=nn (fun hu=>k19 p11 hu p14)
   let p16:=fun hu=>k174 p15 hu
   let p17:=fun hu=>k119 p10 hu
   let p18:=fun hu=>k313 p6 hu
   let p19:=fun hu=>k193 hu a6
   let p20:=fun hu=>k364 hu a2 a3 p17 a4 p19
   let p21:=nn (fun hu=>k70 p18 hu p20)
   let p22:=fun hu=>k326 hu p21
   let p23:=nn (fun hu=>k53 p17 p22 hu)
   let p24:=fun hu=>k199 hu p23
   k22 p7 p16 p24
  have k367:c 18 = 0 → c 23 ≠ 0 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=fun hu=>k229 a0 hu
   let p2:=fun hu=>k289 hu a3
   let p3:=fun hu=>k365 hu a2 p2 a4
   let p4:=nn (fun hu=>k72 p1 hu p3)
   let p5:=fun hu=>k337 hu p4
   let p6:=fun hu=>k128 hu a0
   let p7:=fun hu=>k136 hu a2
   let p8:=nn (fun hu=>k11 p6 hu p7)
   let p9:=fun hu=>k132 p8 hu
   let p10:=fun hu=>k318 hu a2
   let p11:=fun hu=>k306 hu a4
   let p12:=fun hu=>k366 hu p5 p9 p0 a1 p10 a3 p11
   let p13:=fun hu=>k324 hu a4
   let p14:=nn (fun hu=>k51 hu p12 p13)
   let p15:=fun hu=>k284 hu p14
   let p16:=nn (fun hu=>k39 p15 hu p2)
   let p17:=fun hu=>k282 p16 hu
   let p18:=nn (fun hu=>k43 hu p17 p11)
   let p19:=fun hu=>k301 p18 hu
   let p20:=nn (fun hu=>k47 p19 hu p10)
   let p21:=fun hu=>k206 hu p20
   let p22:=fun hu=>k210 hu a4
   let p23:=nn (fun hu=>k25 hu p21 p22)
   let p24:=fun hu=>k101 hu p23
   let p25:=fun hu=>k226 a0 hu
   let p26:=fun hu=>k333 hu a4
   let p27:=nn (fun hu=>k55 p25 hu p26)
   let p28:=fun hu=>k111 hu p27
   let p29:=nn (fun hu=>k5 p24 p28 hu)
   let p30:=fun hu=>k106 p29 hu
   let p31:=nn (fun hu=>k31 p0 hu p30)
   let p32:=fun hu=>k233 p31 hu
   let p33:=fun hu=>k116 hu p14
   let p34:=fun hu=>k124 hu a3
   let p35:=nn (fun hu=>k7 p33 hu p34)
   let p36:=fun hu=>k120 p35 hu
   let p37:=fun hu=>k114 p35 hu
   let p38:=fun hu=>k319 p14 hu
   let p39:=fun hu=>k329 p27 hu
   let p40:=nn (fun hu=>k66 p38 p39 hu)
   let p41:=fun hu=>k181 hu p40
   let p42:=nn (fun hu=>k19 hu p37 p41)
   let p43:=fun hu=>k173 p42 hu
   let p44:=fun hu=>k195 hu p20
   let p45:=nn (fun hu=>k22 p43 p44 hu)
   let p46:=fun hu=>k199 p45 hu
   let p47:=nn (fun hu=>k53 hu p36 p46)
   let p48:=fun hu=>k325 p47 hu
   let p49:=fun hu=>k314 p20 hu
   let p50:=nn (fun hu=>k70 p48 p49 hu)
   let p51:=fun hu=>k273 hu p50
   k36 a1 p32 p51
  have k368:c 33 = 0 → c 49 = 2 → c 17 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 hu a0
   let p1:=fun hu=>k357 hu
   let p2:=fun hu=>k278 hu a1
   let p3:=nn (fun hu=>k37 hu p1 p2)
   let p4:=fun hu=>k274 p3 hu
   let p5:=fun hu=>k296 hu a0
   let p6:=fun hu=>k360 hu
   let p7:=nn (fun hu=>k42 p5 p6 hu)
   let p8:=fun hu=>k299 p7 hu
   let p9:=nn (fun hu=>k62 p4 hu p8)
   let p10:=fun hu=>k245 hu p9
   let p11:=nn (fun hu=>k33 p0 p10 hu)
   let p12:=fun hu=>k243 p11 hu
   let p13:=nn (fun hu=>k57 hu a3 p12)
   let p14:=fun hu=>k218 hu p13
   let p15:=fun hu=>k166 hu p9
   let p16:=fun hu=>k172 hu a1
   let p17:=nn (fun hu=>k17 hu p15 p16)
   let p18:=fun hu=>k151 hu p17
   let p19:=fun hu=>k161 hu p11
   let p20:=nn (fun hu=>k14 p18 hu p19)
   let p21:=fun hu=>k157 p20 hu
   k27 p14 p21 a2
  have k369:c 37 = 0 → c 8 ≠ 0 → c 20 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k218 hu a0
   let p1:=nn (fun hu=>k27 p0 hu a3)
   let p2:=fun hu=>k157 hu p1
   let p3:=fun hu=>k241 hu a0
   let p4:=nn (fun hu=>k33 p3 a2 hu)
   let p5:=fun hu=>k161 hu p4
   k14 a1 p2 p5
  have k370:c 0 = 2 → c 47 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k82 a0 hu
   let p2:=nn (fun hu=>k13 hu p0 p1)
   let p3:=fun hu=>k148 p2 hu
   let p4:=fun hu=>k90 a0 hu
   let p5:=nn (fun hu=>k71 a1 hu p4)
   let p6:=fun hu=>k201 hu p5
   k23 p3 p6 a2
  have k371:c 1 = 0 → c 33 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k96 a0 hu
   let p1:=nn (fun hu=>k35 p0 hu a2)
   let p2:=fun hu=>k257 p1 hu
   let p3:=fun hu=>k91 a0 hu
   let p4:=fun hu=>k356 hu
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k163 p5 hu
   k50 a1 p2 p6
  have k372:c 11 = 2 → c 38 ≠ 1 → c 44 ≠ 0 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 a0 hu
   let p1:=nn (fun hu=>k59 hu a1 p0)
   let p2:=fun hu=>k336 p1 hu
   let p3:=fun hu=>k181 a0 hu
   let p4:=nn (fun hu=>k66 a2 hu p3)
   let p5:=fun hu=>k345 p4 hu
   k72 p2 p5 a3
  have k373:c 12 = 1 → c 1 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k84 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a2)
   let p2:=fun hu=>k86 p1 hu
   let p3:=fun hu=>k359 hu
   let p4:=fun hu=>k94 hu a0
   let p5:=nn (fun hu=>k4 a1 p4 hu)
   let p6:=fun hu=>k100 p5 hu
   k40 p2 p3 p6
  have k374:c 32 = 1 → c 35 ≠ 0 → c 48 ≠ 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k302 hu a0
   let p1:=fun hu=>k306 hu a4
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k281 hu p2
   let p4:=fun hu=>k289 hu a3
   let p5:=nn (fun hu=>k39 p3 hu p4)
   let p6:=fun hu=>k285 p5 hu
   let p7:=fun hu=>k324 hu a4
   let p8:=nn (fun hu=>k51 hu p6 p7)
   let p9:=fun hu=>k116 hu p8
   let p10:=fun hu=>k124 hu a3
   let p11:=nn (fun hu=>k7 p9 hu p10)
   let p12:=fun hu=>k114 p11 hu
   let p13:=fun hu=>k311 a0 hu
   let p14:=fun hu=>k319 p8 hu
   let p15:=fun hu=>k372 hu p13 p14 a2
   let p16:=nn (fun hu=>k19 hu p12 p15)
   let p17:=fun hu=>k173 p16 hu
   let p18:=fun hu=>k195 hu a0
   let p19:=fun hu=>k120 p11 hu
   let p20:=nn (fun hu=>k53 a1 p19 hu)
   let p21:=fun hu=>k199 hu p20
   k22 p17 p18 p21
  have k375:c 38 ≠ 1 → c 42 ≠ 1 → c 34 = 1 → c 2 ≠ 1 → c 46 ≠ 0 → c 38 ≠ 0 → c 31 ≠ 0 → c 13 ≠ 0 → c 35 ≠ 0 → c 23 ≠ 0 → c 32 ≠ 2 → c 53 = 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k117 hu a2
   let p1:=fun hu=>k124 hu a11
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k113 p2 hu
   let p4:=nn (fun hu=>k59 a5 a0 hu)
   let p5:=fun hu=>k178 hu p4
   let p6:=nn (fun hu=>k19 p3 hu p5)
   let p7:=fun hu=>k174 p6 hu
   let p8:=nn (fun hu=>k22 a7 p7 hu)
   let p9:=fun hu=>k199 p8 hu
   let p10:=nn (fun hu=>k53 a8 hu p9)
   let p11:=fun hu=>k326 p10 hu
   let p12:=nn (fun hu=>k366 a2 a0 a1 hu a9 a10 a11 a12)
   let p13:=fun hu=>k104 hu p12
   let p14:=nn (fun hu=>k5 p13 a3 hu)
   let p15:=fun hu=>k109 p14 hu
   let p16:=nn (fun hu=>k44 a6 hu p15)
   let p17:=fun hu=>k266 hu p16
   let p18:=nn (fun hu=>k36 a9 p17 hu)
   let p19:=fun hu=>k273 p18 hu
   k70 a4 p11 p19
  have k376:c 38 = 1 → c 11 ≠ 0 → c 44 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k337 a0 hu
   let p1:=nn (fun hu=>k72 hu p0 a3)
   let p2:=fun hu=>k344 hu p1
   let p3:=fun hu=>k177 hu a0
   let p4:=nn (fun hu=>k19 a1 p3 hu)
   let p5:=fun hu=>k181 p4 hu
   k66 p2 a2 p5
  have k377:c 49 = 2 → c 50 = 2 → c 51 = 2 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k353 hu
   let p1:=fun hu=>k295 hu a2
   let p2:=nn (fun hu=>k41 p0 hu p1)
   let p3:=fun hu=>k292 p2 hu
   let p4:=fun hu=>k352 hu a0
   let p5:=nn (fun hu=>k68 hu p3 p4)
   let p6:=fun hu=>k268 hu p5
   let p7:=fun hu=>k367 hu p6 a3 a4 a5
   let p8:=fun hu=>k222 hu a1
   let p9:=fun hu=>k354 hu
   let p10:=fun hu=>k340 hu a2
   let p11:=nn (fun hu=>k61 p9 hu p10)
   let p12:=fun hu=>k334 hu p11
   let p13:=fun hu=>k368 hu a0 p8 p12
   let p14:=fun hu=>k264 hu a2
   let p15:=fun hu=>k371 hu p13 p14
   let p16:=fun hu=>k347 p5 hu
   let p17:=fun hu=>k204 hu a1
   let p18:=fun hu=>k370 hu p16 p17
   let p19:=fun hu=>k373 hu p15 p18
   let p20:=fun hu=>k190 hu a2
   let p21:=nn (fun hu=>k21 hu p19 p20)
   let p22:=fun hu=>k182 p21 hu
   let p23:=fun hu=>k289 hu a4
   let p24:=fun hu=>k365 hu a3 p23 a5
   let p25:=fun hu=>k374 hu p22 p24 a4 a5
   let p26:=fun hu=>k318 hu a3
   let p27:=nn (fun hu=>k47 hu p25 p26)
   let p28:=fun hu=>k205 hu p27
   let p29:=fun hu=>k210 hu a5
   let p30:=nn (fun hu=>k25 p28 hu p29)
   let p31:=fun hu=>k102 hu p30
   let p32:=fun hu=>k307 hu p27
   let p33:=fun hu=>k313 p27 hu
   let p34:=fun hu=>k194 hu p27
   let p35:=fun hu=>k301 hu p27
   let p36:=fun hu=>k306 hu a5
   let p37:=nn (fun hu=>k43 p35 hu p36)
   let p38:=fun hu=>k282 hu p37
   let p39:=nn (fun hu=>k39 hu p38 p23)
   let p40:=fun hu=>k284 p39 hu
   let p41:=fun hu=>k324 hu a5
   let p42:=nn (fun hu=>k51 p40 hu p41)
   let p43:=fun hu=>k117 hu p42
   let p44:=fun hu=>k124 hu a4
   let p45:=nn (fun hu=>k7 hu p43 p44)
   let p46:=fun hu=>k113 p45 hu
   let p47:=fun hu=>k310 p27 hu
   let p48:=fun hu=>k320 p42 hu
   let p49:=fun hu=>k376 hu p46 p48 p24
   let p50:=nn (fun hu=>k59 p47 p49 hu)
   let p51:=fun hu=>k178 hu p50
   let p52:=nn (fun hu=>k19 p46 hu p51)
   let p53:=fun hu=>k174 p52 hu
   let p54:=nn (fun hu=>k22 p34 p53 hu)
   let p55:=fun hu=>k199 p54 hu
   let p56:=nn (fun hu=>k53 p22 hu p55)
   let p57:=fun hu=>k326 p56 hu
   let p58:=nn (fun hu=>k70 p33 p57 hu)
   let p59:=fun hu=>k273 hu p58
   let p60:=nn (fun hu=>k36 p6 hu p59)
   let p61:=fun hu=>k266 p60 hu
   let p62:=nn (fun hu=>k44 p32 p61 hu)
   let p63:=fun hu=>k109 hu p62
   let p64:=nn (fun hu=>k5 hu p31 p63)
   let p65:=fun hu=>k110 p64 hu
   let p66:=fun hu=>k333 hu a5
   let p67:=nn (fun hu=>k55 p65 hu p66)
   let p68:=fun hu=>k227 hu p67
   let p69:=fun hu=>k104 p64 hu
   let p70:=nn (fun hu=>k375 p49 hu p42 p31 p33 p47 p32 p34 p22 p6 p26 a4 p36)
   let p71:=fun hu=>k236 hu p70
   let p72:=nn (fun hu=>k31 p69 p71 hu)
   let p73:=fun hu=>k225 hu p72
   k29 p7 p68 p73
  have k378:c 2 = 0 → c 18 ≠ 0 → c 19 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=nn (fun hu=>k55 p0 hu a3)
   let p2:=fun hu=>k227 hu p1
   let p3:=fun hu=>k104 a0 hu
   let p4:=nn (fun hu=>k31 p3 a2 hu)
   let p5:=fun hu=>k225 hu p4
   k29 a1 p2 p5
  have k379:c 42 = 1 → c 23 ≠ 2 → c 2 ≠ 1 → c 31 ≠ 0 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k236 hu a0
   let p1:=fun hu=>k132 hu a0
   let p2:=nn (fun hu=>k11 hu p1 a4)
   let p3:=fun hu=>k128 p2 hu
   let p4:=fun hu=>k378 hu p3 p0 a5
   let p5:=nn (fun hu=>k5 p4 a2 hu)
   let p6:=fun hu=>k106 p5 hu
   let p7:=nn (fun hu=>k31 hu p0 p6)
   let p8:=fun hu=>k232 p7 hu
   let p9:=fun hu=>k109 p5 hu
   let p10:=nn (fun hu=>k44 a3 hu p9)
   let p11:=fun hu=>k266 hu p10
   k36 p8 p11 a1
  have k380:c 47 ≠ 0 → c 47 ≠ 2 → c 0 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k71 a0 hu a1)
   let p1:=fun hu=>k89 hu p0
   let p2:=fun hu=>k370 hu a0 a3
   k2 a2 p1 p2
  have k381:c 20 = 0 → c 8 ≠ 1 → c 10 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k159 hu a0
   let p1:=nn (fun hu=>k14 p0 a1 hu)
   let p2:=fun hu=>k153 p1 hu
   let p3:=nn (fun hu=>k17 a2 hu p2)
   let p4:=fun hu=>k171 p3 hu
   let p5:=nn (fun hu=>k75 hu p4 a3)
   let p6:=fun hu=>k277 hu p5
   let p7:=fun hu=>k357 hu
   let p8:=fun hu=>k244 a0 hu
   let p9:=fun hu=>k166 p3 hu
   let p10:=nn (fun hu=>k62 p8 p9 hu)
   let p11:=fun hu=>k275 hu p10
   k37 p6 p7 p11
  have k382:c 40 = 2 → c 10 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k275 hu a0
   let p2:=nn (fun hu=>k37 hu p0 p1)
   let p3:=fun hu=>k277 p2 hu
   let p4:=fun hu=>k167 hu a0
   let p5:=nn (fun hu=>k17 a1 hu p4)
   let p6:=fun hu=>k171 p5 hu
   k75 p3 p6 a2
  have k383:c 33 = 1 → c 20 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k257 hu a0
   let p1:=fun hu=>k264 hu a2
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k259 p2 hu
   let p4:=fun hu=>k354 hu
   let p5:=fun hu=>k340 hu a2
   let p6:=nn (fun hu=>k61 p4 hu p5)
   let p7:=fun hu=>k334 hu p6
   let p8:=fun hu=>k239 hu a0
   let p9:=nn (fun hu=>k33 a1 p8 hu)
   let p10:=fun hu=>k243 p9 hu
   k57 p3 p7 p10
  have k384:c 33 = 2 → c 40 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k297 hu a0
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k298 p2 hu
   let p4:=fun hu=>k240 hu a0
   let p5:=nn (fun hu=>k33 a2 hu p4)
   let p6:=fun hu=>k245 p5 hu
   k62 p3 p6 a1
  have k385:c 11 = 1 → c 38 ≠ 1 → c 50 = 2 → c 51 = 2 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k114 hu a0
   let p1:=fun hu=>k124 hu a5
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k119 p2 hu
   let p4:=fun hu=>k289 hu a5
   let p5:=fun hu=>k365 hu a4 p4 a6
   let p6:=fun hu=>k374 hu p3 p5 a5 a6
   let p7:=fun hu=>k318 hu a4
   let p8:=nn (fun hu=>k47 hu p6 p7)
   let p9:=fun hu=>k194 hu p8
   let p10:=fun hu=>k174 a0 hu
   let p11:=nn (fun hu=>k22 p9 p10 hu)
   let p12:=fun hu=>k199 p11 hu
   let p13:=nn (fun hu=>k53 p3 hu p12)
   let p14:=fun hu=>k183 hu p13
   let p15:=fun hu=>k190 hu a3
   let p16:=nn (fun hu=>k21 hu p14 p15)
   let p17:=fun hu=>k93 hu p16
   let p18:=fun hu=>k313 p8 hu
   let p19:=fun hu=>k326 p13 hu
   let p20:=nn (fun hu=>k70 p18 p19 hu)
   let p21:=fun hu=>k273 hu p20
   let p22:=fun hu=>k205 hu p8
   let p23:=fun hu=>k210 hu a6
   let p24:=nn (fun hu=>k25 p22 hu p23)
   let p25:=fun hu=>k102 hu p24
   let p26:=fun hu=>k307 hu p8
   let p27:=fun hu=>k136 hu a4
   let p28:=fun hu=>k333 hu a6
   let p29:=fun hu=>k379 hu p21 p25 p26 p27 p28
   let p30:=fun hu=>k116 p2 hu
   let p31:=fun hu=>k324 hu a6
   let p32:=nn (fun hu=>k51 p30 hu p31)
   let p33:=fun hu=>k310 p8 hu
   let p34:=fun hu=>k306 hu a6
   let p35:=nn (fun hu=>k375 a1 p29 p32 p25 p18 p33 p26 p9 p3 hu p7 a5 p34)
   let p36:=fun hu=>k268 p35 hu
   let p37:=fun hu=>k353 hu
   let p38:=fun hu=>k295 hu a3
   let p39:=nn (fun hu=>k41 p37 hu p38)
   let p40:=fun hu=>k292 p39 hu
   let p41:=nn (fun hu=>k68 p36 p40 hu)
   let p42:=fun hu=>k349 p41 hu
   let p43:=fun hu=>k83 hu p16
   let p44:=fun hu=>k204 hu a2
   let p45:=nn (fun hu=>k380 hu p42 p43 p44)
   let p46:=fun hu=>k200 hu p45
   let p47:=nn (fun hu=>k23 p46 hu p44)
   let p48:=fun hu=>k155 hu p47
   let p49:=fun hu=>k168 hu p45
   let p50:=fun hu=>k377 hu a2 a3 a4 a5 a6
   let p51:=fun hu=>k381 hu p48 p49 p50
   let p52:=fun hu=>k383 hu p51 a3
   let p53:=fun hu=>k382 hu p49 p50
   let p54:=fun hu=>k384 hu p53 p51
   let p55:=nn (fun hu=>k50 hu p52 p54)
   let p56:=fun hu=>k256 hu p55
   let p57:=fun hu=>k264 hu a3
   let p58:=nn (fun hu=>k35 p56 hu p57)
   let p59:=fun hu=>k97 hu p58
   let p60:=fun hu=>k162 hu p55
   let p61:=fun hu=>k356 hu
   let p62:=nn (fun hu=>k16 p60 p61 hu)
   let p63:=fun hu=>k92 hu p62
   k4 p17 p59 p63
  have k386:c 47 = 2 → c 10 ≠ 0 → c 49 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k349 hu a0
   let p1:=nn (fun hu=>k68 hu a3 p0)
   let p2:=fun hu=>k350 p1 hu
   let p3:=fun hu=>k170 hu a0
   let p4:=nn (fun hu=>k17 a1 hu p3)
   let p5:=fun hu=>k171 p4 hu
   k75 p2 p5 a2
  have k387:c 20 ≠ 0 → c 47 ≠ 2 → c 40 ≠ 2 → c 10 ≠ 0 → c 12 = 1 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k84 hu a4
   let p1:=fun hu=>k94 hu a4
   let p2:=fun hu=>k383 hu a0 a6
   let p3:=fun hu=>k384 hu a2 a0
   let p4:=nn (fun hu=>k50 hu p2 p3)
   let p5:=fun hu=>k162 hu p4
   let p6:=fun hu=>k356 hu
   let p7:=nn (fun hu=>k16 p5 p6 hu)
   let p8:=fun hu=>k92 hu p7
   let p9:=nn (fun hu=>k4 hu p1 p8)
   let p10:=fun hu=>k99 p9 hu
   let p11:=fun hu=>k359 hu
   let p12:=nn (fun hu=>k40 p10 p11 hu)
   let p13:=fun hu=>k87 hu p12
   let p14:=nn (fun hu=>k2 hu p0 p13)
   let p15:=fun hu=>k88 p14 hu
   let p16:=nn (fun hu=>k71 p15 hu a1)
   let p17:=fun hu=>k201 hu p16
   let p18:=fun hu=>k204 hu a5
   let p19:=nn (fun hu=>k23 hu p17 p18)
   let p20:=fun hu=>k154 hu p19
   let p21:=fun hu=>k169 hu p16
   let p22:=nn (fun hu=>k17 a3 p21 hu)
   let p23:=fun hu=>k153 hu p22
   let p24:=nn (fun hu=>k14 p20 hu p23)
   let p25:=fun hu=>k160 p24 hu
   let p26:=nn (fun hu=>k33 a0 p25 hu)
   let p27:=fun hu=>k222 hu a5
   let p28:=fun hu=>k369 hu p20 p25 p27
   let p29:=fun hu=>k354 hu
   let p30:=fun hu=>k340 hu a6
   let p31:=nn (fun hu=>k61 p29 hu p30)
   let p32:=fun hu=>k334 hu p31
   let p33:=nn (fun hu=>k57 p28 p32 hu)
   k243 p26 p33
  have k388:c 10 ≠ 0 → c 12 = 1 → c 49 ≠ 2 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k353 hu
   let p2:=fun hu=>k295 hu a4
   let p3:=nn (fun hu=>k41 p1 hu p2)
   let p4:=fun hu=>k292 p3 hu
   let p5:=fun hu=>k386 hu a0 a2 p4
   let p6:=fun hu=>k382 hu a0 a2
   let p7:=nn (fun hu=>k387 hu p5 p6 a0 a1 a3 a4)
   let p8:=fun hu=>k238 p7 hu
   let p9:=fun hu=>k264 hu a4
   let p10:=fun hu=>k371 hu p8 p9
   let p11:=nn (fun hu=>k373 a1 p10 hu)
   let p12:=fun hu=>k82 p11 hu
   let p13:=nn (fun hu=>k13 hu p0 p12)
   let p14:=nn (fun hu=>k381 p7 hu a0 a2)
   let p15:=fun hu=>k155 p14 hu
   let p16:=fun hu=>k204 hu a3
   let p17:=nn (fun hu=>k23 hu p15 p16)
   k148 p13 p17
  have k389:c 12 = 1 → c 49 ≠ 2 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k388 hu a0 a1 a2 a3)
   let p1:=fun hu=>k168 p0 hu
   let p2:=fun hu=>k204 hu a2
   let p3:=fun hu=>k370 hu p1 p2
   let p4:=nn (fun hu=>k373 a0 hu p3)
   let p5:=fun hu=>k264 hu a3
   let p6:=nn (fun hu=>k371 p4 hu p5)
   let p7:=fun hu=>k238 hu p6
   let p8:=fun hu=>k165 p0 hu
   let p9:=fun hu=>k296 hu p6
   let p10:=fun hu=>k360 hu
   let p11:=nn (fun hu=>k42 p9 p10 hu)
   let p12:=fun hu=>k299 p11 hu
   let p13:=nn (fun hu=>k62 p8 hu p12)
   let p14:=fun hu=>k245 hu p13
   let p15:=nn (fun hu=>k33 p7 p14 hu)
   let p16:=fun hu=>k151 hu p0
   let p17:=fun hu=>k222 hu a2
   let p18:=fun hu=>k369 hu p16 p14 p17
   let p19:=fun hu=>k354 hu
   let p20:=fun hu=>k340 hu a3
   let p21:=nn (fun hu=>k61 p19 hu p20)
   let p22:=fun hu=>k334 hu p21
   let p23:=nn (fun hu=>k57 p18 p22 hu)
   k243 p15 p23
  have k390:c 50 = 2 → c 51 = 2 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k377 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k389 hu p0 a0 a1
   let p2:=fun hu=>k190 hu a1
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=fun hu=>k182 p3 hu
   let p5:=fun hu=>k289 hu a3
   let p6:=fun hu=>k365 hu a2 p5 a4
   let p7:=fun hu=>k374 hu p4 p6 a3 a4
   let p8:=fun hu=>k318 hu a2
   let p9:=nn (fun hu=>k47 hu p7 p8)
   let p10:=fun hu=>k301 hu p9
   let p11:=fun hu=>k306 hu a4
   let p12:=nn (fun hu=>k43 p10 hu p11)
   let p13:=fun hu=>k282 hu p12
   let p14:=nn (fun hu=>k39 hu p13 p5)
   let p15:=fun hu=>k284 p14 hu
   let p16:=fun hu=>k324 hu a4
   let p17:=nn (fun hu=>k51 p15 hu p16)
   let p18:=fun hu=>k117 hu p17
   let p19:=fun hu=>k124 hu a3
   let p20:=nn (fun hu=>k7 hu p18 p19)
   let p21:=fun hu=>k113 p20 hu
   let p22:=fun hu=>k320 p17 hu
   let p23:=fun hu=>k376 hu p21 p22 p6
   let p24:=fun hu=>k385 hu p23 a0 a1 a2 a3 a4
   let p25:=nn (fun hu=>k19 p21 p24 hu)
   let p26:=fun hu=>k310 p9 hu
   let p27:=nn (fun hu=>k59 p26 p23 hu)
   k178 p25 p27
  have k391:c 8 = 1 → c 1 ≠ 0 → c 17 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k340 hu a3
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k334 hu p2
   let p4:=fun hu=>k157 a0 hu
   let p5:=nn (fun hu=>k27 a2 p4 hu)
   let p6:=fun hu=>k220 p5 hu
   let p7:=nn (fun hu=>k57 hu p3 p6)
   let p8:=fun hu=>k241 hu p7
   let p9:=fun hu=>k383 hu p8 a3
   let p10:=fun hu=>k160 a0 hu
   let p11:=nn (fun hu=>k33 p8 p10 hu)
   let p12:=fun hu=>k240 p11 hu
   let p13:=nn (fun hu=>k50 hu p9 p12)
   let p14:=fun hu=>k162 hu p13
   let p15:=fun hu=>k356 hu
   let p16:=fun hu=>k259 hu p7
   let p17:=fun hu=>k264 hu a3
   let p18:=nn (fun hu=>k35 p16 hu p17)
   let p19:=fun hu=>k97 hu p18
   let p20:=nn (fun hu=>k4 a1 p19 hu)
   let p21:=fun hu=>k92 p20 hu
   k16 p14 p15 p21
  have k392:c 33 = 0 → c 1 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k256 hu a0
   let p1:=nn (fun hu=>k35 p0 hu a2)
   let p2:=fun hu=>k97 hu p1
   let p3:=fun hu=>k162 hu a0
   let p4:=fun hu=>k356 hu
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k92 hu p5
   k4 a1 p2 p6
  have k393:c 10 = 0 → c 8 ≠ 1 → c 47 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k151 hu a0
   let p1:=nn (fun hu=>k14 p0 a1 hu)
   let p2:=fun hu=>k168 a0 hu
   let p3:=nn (fun hu=>k380 p2 a2 a3 hu)
   k156 p1 p3
  have k394:c 12 = 0 → c 49 ≠ 2 → c 51 = 2 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k93 hu a0
   let p1:=fun hu=>k264 hu a2
   let p2:=fun hu=>k392 hu p0 p1
   let p3:=fun hu=>k362 hu
   let p4:=fun hu=>k390 hu a2 a3 a4 a5
   let p5:=nn (fun hu=>k76 hu p3 p4)
   let p6:=fun hu=>k221 hu p5
   let p7:=fun hu=>k391 hu p0 p6 a2
   let p8:=fun hu=>k182 a0 hu
   let p9:=fun hu=>k289 hu a4
   let p10:=fun hu=>k365 hu a3 p9 a5
   let p11:=fun hu=>k374 hu p8 p10 a4 a5
   let p12:=fun hu=>k318 hu a3
   let p13:=nn (fun hu=>k47 hu p11 p12)
   let p14:=fun hu=>k301 hu p13
   let p15:=fun hu=>k306 hu a5
   let p16:=nn (fun hu=>k43 p14 hu p15)
   let p17:=fun hu=>k282 hu p16
   let p18:=nn (fun hu=>k39 hu p17 p9)
   let p19:=fun hu=>k284 p18 hu
   let p20:=fun hu=>k324 hu a5
   let p21:=nn (fun hu=>k51 p19 hu p20)
   let p22:=fun hu=>k117 hu p21
   let p23:=fun hu=>k124 hu a4
   let p24:=nn (fun hu=>k7 hu p22 p23)
   let p25:=fun hu=>k113 p24 hu
   let p26:=fun hu=>k320 p21 hu
   let p27:=fun hu=>k376 hu p25 p26 p10
   let p28:=fun hu=>k313 p13 hu
   let p29:=fun hu=>k194 hu p13
   let p30:=fun hu=>k310 p13 hu
   let p31:=nn (fun hu=>k59 p30 p27 hu)
   let p32:=fun hu=>k178 hu p31
   let p33:=nn (fun hu=>k19 p25 hu p32)
   let p34:=fun hu=>k174 p33 hu
   let p35:=nn (fun hu=>k22 p29 p34 hu)
   let p36:=fun hu=>k199 p35 hu
   let p37:=nn (fun hu=>k53 p8 hu p36)
   let p38:=fun hu=>k326 p37 hu
   let p39:=nn (fun hu=>k70 p28 p38 hu)
   let p40:=fun hu=>k273 hu p39
   let p41:=fun hu=>k205 hu p13
   let p42:=fun hu=>k210 hu a5
   let p43:=nn (fun hu=>k25 p41 hu p42)
   let p44:=fun hu=>k102 hu p43
   let p45:=fun hu=>k307 hu p13
   let p46:=fun hu=>k136 hu a3
   let p47:=fun hu=>k333 hu a5
   let p48:=fun hu=>k379 hu p40 p44 p45 p46 p47
   let p49:=nn (fun hu=>k375 p27 p48 p21 p44 p28 p30 p45 p29 p8 hu p12 a4 p15)
   let p50:=fun hu=>k268 p49 hu
   let p51:=fun hu=>k353 hu
   let p52:=fun hu=>k295 hu a2
   let p53:=nn (fun hu=>k41 p51 hu p52)
   let p54:=fun hu=>k292 p53 hu
   let p55:=nn (fun hu=>k68 p50 p54 hu)
   let p56:=fun hu=>k349 p55 hu
   let p57:=fun hu=>k83 hu a0
   let p58:=fun hu=>k393 hu p7 p56 p57
   let p59:=fun hu=>k381 hu p7 p58 a1
   let p60:=fun hu=>k383 hu p59 a2
   let p61:=fun hu=>k382 hu p58 a1
   let p62:=fun hu=>k384 hu p61 p59
   k50 p2 p60 p62
  have k395:c 1 ≠ 0 → c 12 = 1 → c 49 ≠ 2 → c 17 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k264 hu a4
   let p1:=fun hu=>k392 hu a0 p0
   let p2:=fun hu=>k391 hu a0 a3 a4
   let p3:=nn (fun hu=>k373 a1 a0 hu)
   let p4:=fun hu=>k90 p3 hu
   let p5:=fun hu=>k3 hu p3
   let p6:=fun hu=>k393 hu p2 p4 p5
   let p7:=fun hu=>k381 hu p2 p6 a2
   let p8:=fun hu=>k383 hu p7 a4
   let p9:=fun hu=>k382 hu p6 a2
   let p10:=fun hu=>k384 hu p9 p7
   k50 p1 p8 p10
  have k396:c 49 ≠ 2 → c 51 = 2 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k394 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k190 hu a1
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=fun hu=>k362 hu
   let p4:=fun hu=>k390 hu a1 a2 a3 a4
   let p5:=nn (fun hu=>k76 hu p3 p4)
   let p6:=fun hu=>k221 hu p5
   let p7:=nn (fun hu=>k395 hu p2 a0 p6 a1)
   let p8:=fun hu=>k264 hu a1
   let p9:=nn (fun hu=>k371 p7 hu p8)
   let p10:=fun hu=>k238 hu p9
   let p11:=fun hu=>k84 hu p2
   let p12:=fun hu=>k99 p7 hu
   let p13:=fun hu=>k359 hu
   let p14:=nn (fun hu=>k40 p12 p13 hu)
   let p15:=fun hu=>k87 hu p14
   let p16:=nn (fun hu=>k2 hu p11 p15)
   let p17:=fun hu=>k88 p16 hu
   let p18:=fun hu=>k203 hu p5
   let p19:=fun hu=>k81 p16 hu
   let p20:=fun hu=>k355 hu
   let p21:=nn (fun hu=>k13 p19 p20 hu)
   let p22:=fun hu=>k149 p21 hu
   let p23:=nn (fun hu=>k23 p18 hu p22)
   let p24:=fun hu=>k201 p23 hu
   let p25:=nn (fun hu=>k71 p17 p24 hu)
   let p26:=fun hu=>k353 hu
   let p27:=fun hu=>k295 hu a1
   let p28:=nn (fun hu=>k41 p26 hu p27)
   let p29:=fun hu=>k292 p28 hu
   let p30:=nn (fun hu=>k386 p25 hu a0 p29)
   let p31:=fun hu=>k165 p30 hu
   let p32:=fun hu=>k296 hu p9
   let p33:=fun hu=>k360 hu
   let p34:=nn (fun hu=>k42 p32 p33 hu)
   let p35:=fun hu=>k299 p34 hu
   let p36:=nn (fun hu=>k62 p31 hu p35)
   let p37:=fun hu=>k245 hu p36
   let p38:=fun hu=>k151 hu p30
   let p39:=fun hu=>k155 hu p23
   let p40:=nn (fun hu=>k14 p38 p39 hu)
   let p41:=fun hu=>k161 p40 hu
   k33 p10 p37 p41
  have k397:c 1 = 0 → c 0 ≠ 1 → c 49 = 2 → c 14 ≠ 0 → c 37 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k278 hu a2
   let p2:=nn (fun hu=>k37 hu p0 p1)
   let p3:=fun hu=>k274 p2 hu
   let p4:=nn (fun hu=>k371 a0 hu a5)
   let p5:=fun hu=>k296 hu p4
   let p6:=fun hu=>k360 hu
   let p7:=nn (fun hu=>k42 p5 p6 hu)
   let p8:=fun hu=>k299 p7 hu
   let p9:=nn (fun hu=>k62 p3 hu p8)
   let p10:=fun hu=>k166 hu p9
   let p11:=fun hu=>k172 hu a2
   let p12:=nn (fun hu=>k17 hu p10 p11)
   let p13:=fun hu=>k151 hu p12
   let p14:=fun hu=>k99 a0 hu
   let p15:=fun hu=>k359 hu
   let p16:=nn (fun hu=>k40 p14 p15 hu)
   let p17:=fun hu=>k87 hu p16
   let p18:=nn (fun hu=>k2 hu a1 p17)
   let p19:=fun hu=>k81 p18 hu
   let p20:=fun hu=>k355 hu
   let p21:=nn (fun hu=>k13 p19 p20 hu)
   let p22:=fun hu=>k149 p21 hu
   let p23:=nn (fun hu=>k23 a3 hu p22)
   let p24:=fun hu=>k155 hu p23
   let p25:=nn (fun hu=>k368 p4 a2 hu a4)
   let p26:=fun hu=>k158 hu p25
   k14 p13 p24 p26
  have k398:c 12 = 1 → c 49 = 2 → c 17 ≠ 0 → c 14 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k84 hu a0
   let p1:=fun hu=>k354 hu
   let p2:=fun hu=>k340 hu a4
   let p3:=nn (fun hu=>k61 p1 hu p2)
   let p4:=fun hu=>k334 hu p3
   let p5:=fun hu=>k264 hu a4
   let p6:=fun hu=>k397 hu p0 a1 a3 p4 p5
   let p7:=fun hu=>k391 hu p6 a2 a4
   let p8:=nn (fun hu=>k373 a0 p6 hu)
   let p9:=fun hu=>k90 p8 hu
   let p10:=fun hu=>k3 hu p8
   let p11:=fun hu=>k393 hu p7 p9 p10
   let p12:=fun hu=>k172 hu a1
   let p13:=nn (fun hu=>k17 p11 hu p12)
   let p14:=fun hu=>k353 hu
   let p15:=fun hu=>k295 hu a4
   let p16:=nn (fun hu=>k41 p14 hu p15)
   let p17:=fun hu=>k292 p16 hu
   let p18:=fun hu=>k352 hu a1
   let p19:=nn (fun hu=>k68 hu p17 p18)
   let p20:=fun hu=>k347 p19 hu
   let p21:=nn (fun hu=>k71 p20 hu p9)
   k169 p13 p21
  have k399:c 51 = 2 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k396 hu a0 a1 a2 a3)
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k390 hu a0 a1 a2 a3
   let p3:=nn (fun hu=>k76 hu p1 p2)
   let p4:=fun hu=>k221 hu p3
   let p5:=fun hu=>k203 hu p3
   let p6:=fun hu=>k398 hu p0 p4 p5 a0
   let p7:=fun hu=>k190 hu a0
   let p8:=nn (fun hu=>k21 hu p6 p7)
   let p9:=fun hu=>k182 p8 hu
   let p10:=fun hu=>k289 hu a2
   let p11:=fun hu=>k365 hu a1 p10 a3
   let p12:=fun hu=>k374 hu p9 p11 a2 a3
   let p13:=fun hu=>k318 hu a1
   let p14:=nn (fun hu=>k47 hu p12 p13)
   let p15:=fun hu=>k313 p14 hu
   let p16:=fun hu=>k301 hu p14
   let p17:=fun hu=>k306 hu a3
   let p18:=nn (fun hu=>k43 p16 hu p17)
   let p19:=fun hu=>k282 hu p18
   let p20:=nn (fun hu=>k39 hu p19 p10)
   let p21:=fun hu=>k284 p20 hu
   let p22:=fun hu=>k324 hu a3
   let p23:=nn (fun hu=>k51 p21 hu p22)
   let p24:=fun hu=>k117 hu p23
   let p25:=fun hu=>k124 hu a2
   let p26:=nn (fun hu=>k7 hu p24 p25)
   let p27:=fun hu=>k113 p26 hu
   let p28:=fun hu=>k320 p23 hu
   let p29:=fun hu=>k376 hu p27 p28 p11
   let p30:=fun hu=>k205 hu p14
   let p31:=fun hu=>k210 hu a3
   let p32:=nn (fun hu=>k25 p30 hu p31)
   let p33:=fun hu=>k102 hu p32
   let p34:=fun hu=>k310 p14 hu
   let p35:=fun hu=>k307 hu p14
   let p36:=fun hu=>k194 hu p14
   let p37:=fun hu=>k353 hu
   let p38:=fun hu=>k295 hu a0
   let p39:=nn (fun hu=>k41 p37 hu p38)
   let p40:=fun hu=>k292 p39 hu
   let p41:=fun hu=>k352 hu p0
   let p42:=nn (fun hu=>k68 hu p40 p41)
   let p43:=fun hu=>k268 hu p42
   let p44:=nn (fun hu=>k375 p29 hu p23 p33 p15 p34 p35 p36 p9 p43 p13 a2 p17)
   let p45:=fun hu=>k136 hu a1
   let p46:=fun hu=>k333 hu a3
   let p47:=nn (fun hu=>k379 p44 hu p33 p35 p45 p46)
   let p48:=fun hu=>k273 p47 hu
   let p49:=nn (fun hu=>k70 p15 hu p48)
   let p50:=fun hu=>k326 hu p49
   let p51:=nn (fun hu=>k59 p34 p29 hu)
   let p52:=fun hu=>k178 hu p51
   let p53:=nn (fun hu=>k19 p27 hu p52)
   let p54:=fun hu=>k174 p53 hu
   let p55:=nn (fun hu=>k22 p36 p54 hu)
   let p56:=fun hu=>k199 p55 hu
   k53 p9 p50 p56
  have k400:c 37 = 1 → c 20 ≠ 2 → c 8 ≠ 1 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k33 hu p0 a1)
   let p2:=fun hu=>k159 hu p1
   let p3:=fun hu=>k219 hu a0
   let p4:=nn (fun hu=>k27 a3 p3 hu)
   let p5:=fun hu=>k158 hu p4
   k14 p2 a2 p5
  have k401:c 40 = 2 → c 8 ≠ 1 → c 51 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k299 hu a0
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k296 p2 hu
   let p4:=fun hu=>k246 hu a0
   let p5:=fun hu=>k358 hu
   let p6:=fun hu=>k354 hu
   let p7:=fun hu=>k339 hu a2
   let p8:=nn (fun hu=>k61 p6 p7 hu)
   let p9:=fun hu=>k279 hu p8
   let p10:=nn (fun hu=>k38 hu p5 p9)
   let p11:=fun hu=>k217 hu p10
   let p12:=fun hu=>k400 hu p4 a1 p11
   let p13:=fun hu=>k335 hu p8
   let p14:=nn (fun hu=>k57 hu p12 p13)
   let p15:=fun hu=>k241 hu p14
   let p16:=nn (fun hu=>k33 p15 hu p4)
   let p17:=fun hu=>k239 p16 hu
   let p18:=fun hu=>k259 hu p14
   let p19:=fun hu=>k263 hu a2
   let p20:=nn (fun hu=>k35 p18 p19 hu)
   let p21:=fun hu=>k258 p20 hu
   k50 p3 p17 p21
  have k402:c 8 ≠ 1 → c 51 = 1 → c 49 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k278 hu a2
   let p2:=nn (fun hu=>k37 hu p0 p1)
   let p3:=fun hu=>k274 p2 hu
   let p4:=fun hu=>k401 hu a0 a1
   let p5:=nn (fun hu=>k62 p3 hu p4)
   let p6:=fun hu=>k166 hu p5
   let p7:=fun hu=>k172 hu a2
   let p8:=nn (fun hu=>k17 hu p6 p7)
   let p9:=fun hu=>k151 hu p8
   let p10:=fun hu=>k245 hu p5
   let p11:=nn (fun hu=>k14 p9 a0 hu)
   let p12:=fun hu=>k158 p11 hu
   let p13:=fun hu=>k369 hu p9 p10 p12
   let p14:=fun hu=>k161 p11 hu
   let p15:=fun hu=>k358 hu
   let p16:=fun hu=>k354 hu
   let p17:=fun hu=>k339 hu a1
   let p18:=nn (fun hu=>k61 p16 p17 hu)
   let p19:=fun hu=>k279 hu p18
   let p20:=nn (fun hu=>k38 hu p15 p19)
   let p21:=fun hu=>k217 hu p20
   let p22:=fun hu=>k400 hu p14 a0 p21
   let p23:=fun hu=>k335 hu p18
   k57 p13 p22 p23
  have k403:c 12 = 0 → c 49 = 2 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=fun hu=>k289 hu a3
   let p2:=fun hu=>k365 hu a2 p1 a4
   let p3:=fun hu=>k374 hu p0 p2 a3 a4
   let p4:=fun hu=>k318 hu a2
   let p5:=nn (fun hu=>k47 hu p3 p4)
   let p6:=fun hu=>k313 p5 hu
   let p7:=fun hu=>k194 hu p5
   let p8:=fun hu=>k301 hu p5
   let p9:=fun hu=>k306 hu a4
   let p10:=nn (fun hu=>k43 p8 hu p9)
   let p11:=fun hu=>k282 hu p10
   let p12:=nn (fun hu=>k39 hu p11 p1)
   let p13:=fun hu=>k284 p12 hu
   let p14:=fun hu=>k324 hu a4
   let p15:=nn (fun hu=>k51 p13 hu p14)
   let p16:=fun hu=>k117 hu p15
   let p17:=fun hu=>k124 hu a3
   let p18:=nn (fun hu=>k7 hu p16 p17)
   let p19:=fun hu=>k113 p18 hu
   let p20:=fun hu=>k310 p5 hu
   let p21:=fun hu=>k320 p15 hu
   let p22:=fun hu=>k376 hu p19 p21 p2
   let p23:=nn (fun hu=>k59 p20 p22 hu)
   let p24:=fun hu=>k178 hu p23
   let p25:=nn (fun hu=>k19 p19 hu p24)
   let p26:=fun hu=>k174 p25 hu
   let p27:=nn (fun hu=>k22 p7 p26 hu)
   let p28:=fun hu=>k199 p27 hu
   let p29:=nn (fun hu=>k53 p0 hu p28)
   let p30:=fun hu=>k326 p29 hu
   let p31:=fun hu=>k205 hu p5
   let p32:=fun hu=>k210 hu a4
   let p33:=nn (fun hu=>k25 p31 hu p32)
   let p34:=fun hu=>k102 hu p33
   let p35:=fun hu=>k307 hu p5
   let p36:=fun hu=>k188 a0 hu
   let p37:=fun hu=>k399 hu a2 a3 a4
   let p38:=nn (fun hu=>k77 p36 hu p37)
   let p39:=nn (fun hu=>k402 hu p38 a1)
   let p40:=fun hu=>k152 p39 hu
   let p41:=fun hu=>k172 hu a1
   let p42:=nn (fun hu=>k17 hu p40 p41)
   let p43:=fun hu=>k168 p42 hu
   let p44:=fun hu=>k362 hu
   let p45:=fun hu=>k358 hu
   let p46:=fun hu=>k354 hu
   let p47:=fun hu=>k339 hu p38
   let p48:=nn (fun hu=>k61 p46 p47 hu)
   let p49:=fun hu=>k279 hu p48
   let p50:=nn (fun hu=>k38 hu p45 p49)
   let p51:=fun hu=>k217 hu p50
   let p52:=fun hu=>k157 p39 hu
   let p53:=nn (fun hu=>k27 p51 p52 hu)
   let p54:=fun hu=>k222 p53 hu
   let p55:=nn (fun hu=>k76 hu p44 p54)
   let p56:=fun hu=>k203 hu p55
   let p57:=fun hu=>k155 p39 hu
   let p58:=nn (fun hu=>k23 p56 p57 hu)
   let p59:=fun hu=>k202 p58 hu
   let p60:=nn (fun hu=>k71 p43 hu p59)
   let p61:=fun hu=>k348 hu p60
   let p62:=fun hu=>k352 hu a1
   let p63:=nn (fun hu=>k68 hu p61 p62)
   let p64:=fun hu=>k268 hu p63
   let p65:=nn (fun hu=>k375 p22 hu p15 p34 p6 p20 p35 p7 p0 p64 p4 a3 p9)
   let p66:=fun hu=>k136 hu a2
   let p67:=fun hu=>k333 hu a4
   let p68:=nn (fun hu=>k379 p65 hu p34 p35 p66 p67)
   let p69:=fun hu=>k273 p68 hu
   k70 p6 p30 p69
  have k404:c 8 = 1 → c 17 ≠ 0 → c 22 ≠ 0 → c 1 ≠ 1 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k355 hu
   let p2:=fun hu=>k362 hu
   let p3:=fun hu=>k157 a0 hu
   let p4:=nn (fun hu=>k27 a1 p3 hu)
   let p5:=fun hu=>k222 p4 hu
   let p6:=nn (fun hu=>k76 hu p2 p5)
   let p7:=fun hu=>k203 hu p6
   let p8:=fun hu=>k155 a0 hu
   let p9:=nn (fun hu=>k23 p7 p8 hu)
   let p10:=fun hu=>k149 hu p9
   let p11:=nn (fun hu=>k13 hu p1 p10)
   let p12:=fun hu=>k81 hu p11
   let p13:=nn (fun hu=>k2 p12 a4 hu)
   let p14:=fun hu=>k87 p13 hu
   let p15:=nn (fun hu=>k40 hu p0 p14)
   let p16:=fun hu=>k99 hu p15
   let p17:=nn (fun hu=>k4 p16 a3 hu)
   let p18:=fun hu=>k98 p17 hu
   let p19:=nn (fun hu=>k35 a2 hu p18)
   let p20:=fun hu=>k260 p19 hu
   let p21:=fun hu=>k220 p4 hu
   let p22:=nn (fun hu=>k57 hu p20 p21)
   let p23:=fun hu=>k241 hu p22
   let p24:=fun hu=>k160 a0 hu
   let p25:=fun hu=>k392 hu p16 p18
   let p26:=fun hu=>k257 p19 hu
   let p27:=nn (fun hu=>k50 p25 p26 hu)
   let p28:=fun hu=>k240 hu p27
   k33 p23 p24 p28
  have k405:c 32 = 0 → c 35 ≠ 1 → c 48 ≠ 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k301 hu a0
   let p1:=fun hu=>k306 hu a4
   let p2:=nn (fun hu=>k43 p0 hu p1)
   let p3:=fun hu=>k282 hu p2
   let p4:=fun hu=>k289 hu a3
   let p5:=nn (fun hu=>k39 hu p3 p4)
   let p6:=fun hu=>k284 p5 hu
   let p7:=fun hu=>k324 hu a4
   let p8:=nn (fun hu=>k51 p6 hu p7)
   let p9:=fun hu=>k117 hu p8
   let p10:=fun hu=>k124 hu a3
   let p11:=nn (fun hu=>k7 hu p9 p10)
   let p12:=fun hu=>k113 p11 hu
   let p13:=fun hu=>k310 a0 hu
   let p14:=fun hu=>k320 p8 hu
   let p15:=fun hu=>k376 hu p12 p14 a2
   let p16:=nn (fun hu=>k59 p13 p15 hu)
   let p17:=fun hu=>k178 hu p16
   let p18:=nn (fun hu=>k19 p12 hu p17)
   let p19:=fun hu=>k194 hu a0
   let p20:=fun hu=>k119 p11 hu
   let p21:=nn (fun hu=>k53 p20 a1 hu)
   let p22:=fun hu=>k199 hu p21
   let p23:=nn (fun hu=>k22 p19 hu p22)
   k174 p18 p23
  have k406:c 23 = 0 → c 2 ≠ 0 → c 31 ≠ 1 → c 42 ≠ 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k232 hu a0
   let p1:=fun hu=>k265 a0 hu
   let p2:=nn (fun hu=>k44 p1 a2 hu)
   let p3:=fun hu=>k109 hu p2
   let p4:=nn (fun hu=>k5 a1 hu p3)
   let p5:=fun hu=>k105 p4 hu
   let p6:=nn (fun hu=>k31 p0 p5 hu)
   let p7:=fun hu=>k237 p6 hu
   let p8:=nn (fun hu=>k64 hu a3 p7)
   let p9:=fun hu=>k131 hu p8
   let p10:=fun hu=>k111 p4 hu
   let p11:=nn (fun hu=>k55 hu p10 a5)
   let p12:=fun hu=>k226 hu p11
   let p13:=fun hu=>k225 hu p6
   let p14:=nn (fun hu=>k29 p12 hu p13)
   let p15:=fun hu=>k129 hu p14
   k11 p9 p15 a4
  have k407:c 19 = 2 → c 18 ≠ 0 → c 42 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k237 a0 hu
   let p1:=nn (fun hu=>k64 hu a2 p0)
   let p2:=fun hu=>k131 hu p1
   let p3:=fun hu=>k225 hu a0
   let p4:=nn (fun hu=>k29 a1 hu p3)
   let p5:=fun hu=>k129 hu p4
   k11 p2 p5 a3
  have k408:c 8 = 0 → c 47 ≠ 0 → c 12 = 1 → c 40 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=nn (fun hu=>k17 p0 hu a4)
   let p2:=fun hu=>k169 p1 hu
   let p3:=nn (fun hu=>k71 a1 p2 hu)
   let p4:=fun hu=>k90 hu p3
   let p5:=nn (fun hu=>k373 a2 hu p4)
   let p6:=fun hu=>k91 p5 hu
   let p7:=fun hu=>k356 hu
   let p8:=nn (fun hu=>k16 p6 p7 hu)
   let p9:=fun hu=>k360 hu
   let p10:=fun hu=>k166 p1 hu
   let p11:=nn (fun hu=>k62 a3 p10 hu)
   let p12:=fun hu=>k299 hu p11
   let p13:=nn (fun hu=>k42 hu p9 p12)
   let p14:=fun hu=>k296 p13 hu
   let p15:=fun hu=>k159 a0 hu
   let p16:=fun hu=>k246 hu p11
   let p17:=nn (fun hu=>k33 p15 hu p16)
   let p18:=fun hu=>k239 p17 hu
   let p19:=nn (fun hu=>k50 p14 p18 hu)
   k163 p8 p19
  have k409:c 17 ≠ 0 → c 47 ≠ 0 → c 22 ≠ 0 → c 12 = 1 → c 49 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k278 hu a4
   let p2:=nn (fun hu=>k37 hu p0 p1)
   let p3:=fun hu=>k274 p2 hu
   let p4:=fun hu=>k172 hu a4
   let p5:=fun hu=>k408 hu a1 a3 p3 p4
   let p6:=fun hu=>k94 hu a3
   let p7:=fun hu=>k84 hu a3
   let p8:=fun hu=>k404 hu a0 a2 p6 p7
   let p9:=nn (fun hu=>k14 p5 p8 hu)
   let p10:=fun hu=>k161 p9 hu
   let p11:=fun hu=>k400 hu p10 p8 a0
   let p12:=fun hu=>k156 p9 hu
   let p13:=fun hu=>k370 hu a1 p12
   let p14:=nn (fun hu=>k373 a3 hu p13)
   let p15:=fun hu=>k158 p9 hu
   let p16:=fun hu=>k368 hu a4 p15 p11
   let p17:=nn (fun hu=>k371 p14 p16 hu)
   let p18:=fun hu=>k261 p17 hu
   let p19:=nn (fun hu=>k57 hu p11 p18)
   let p20:=fun hu=>k91 p14 hu
   let p21:=fun hu=>k356 hu
   let p22:=nn (fun hu=>k16 p20 p21 hu)
   let p23:=fun hu=>k163 p22 hu
   let p24:=nn (fun hu=>k50 p16 hu p23)
   let p25:=fun hu=>k239 hu p24
   k369 p19 p5 p25 p15
  have k410:c 47 ≠ 0 → c 49 = 2 → c 22 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k409 hu a0 a2 a3 a1)
   let p1:=fun hu=>k221 p0 hu
   let p2:=fun hu=>k362 hu
   let p3:=nn (fun hu=>k76 p1 p2 hu)
   let p4:=fun hu=>k204 hu p3
   let p5:=fun hu=>k370 hu a0 p4
   let p6:=nn (fun hu=>k373 a3 hu p5)
   let p7:=fun hu=>k28 p0 hu
   let p8:=fun hu=>k354 hu
   let p9:=fun hu=>k217 p0 hu
   let p10:=fun hu=>k358 hu
   let p11:=nn (fun hu=>k38 p9 p10 hu)
   let p12:=fun hu=>k279 p11 hu
   let p13:=nn (fun hu=>k61 p8 hu p12)
   let p14:=fun hu=>k334 hu p13
   let p15:=fun hu=>k368 hu a1 p7 p14
   let p16:=nn (fun hu=>k371 p6 p15 hu)
   let p17:=fun hu=>k218 p0 hu
   let p18:=nn (fun hu=>k57 p17 p14 hu)
   k261 p16 p18
  have k411:c 49 = 2 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k403 hu a0 a1 a2 a3
   let p1:=fun hu=>k193 hu a2
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=fun hu=>k183 p2 hu
   let p4:=fun hu=>k289 hu a2
   let p5:=fun hu=>k365 hu a1 p4 a3
   let p6:=fun hu=>k405 hu p3 p5 a2 a3
   let p7:=fun hu=>k318 hu a1
   let p8:=nn (fun hu=>k47 p6 hu p7)
   let p9:=fun hu=>k206 hu p8
   let p10:=fun hu=>k210 hu a3
   let p11:=nn (fun hu=>k25 hu p9 p10)
   let p12:=fun hu=>k101 hu p11
   let p13:=fun hu=>k308 hu p8
   let p14:=fun hu=>k186 p2 hu
   let p15:=fun hu=>k136 hu a1
   let p16:=fun hu=>k333 hu a3
   let p17:=fun hu=>k406 hu p12 p13 p14 p15 p16
   let p18:=fun hu=>k189 p2 hu
   let p19:=fun hu=>k399 hu a1 a2 a3
   let p20:=nn (fun hu=>k77 hu p18 p19)
   let p21:=fun hu=>k262 hu p20
   let p22:=nn (fun hu=>k410 hu a0 p21 p2)
   let p23:=fun hu=>k347 hu p22
   let p24:=fun hu=>k352 hu a0
   let p25:=nn (fun hu=>k68 p23 hu p24)
   let p26:=fun hu=>k269 hu p25
   let p27:=nn (fun hu=>k374 p8 hu p5 a2 a3)
   let p28:=fun hu=>k325 p27 hu
   let p29:=fun hu=>k314 p8 hu
   let p30:=nn (fun hu=>k70 p28 p29 hu)
   let p31:=fun hu=>k273 hu p30
   k36 p17 p26 p31
  have k412:c 17 = 0 → c 37 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k218 a0 hu
   let p2:=nn (fun hu=>k57 p1 hu a1)
   let p3:=fun hu=>k334 p2 hu
   let p4:=fun hu=>k217 a0 hu
   let p5:=fun hu=>k358 hu
   let p6:=nn (fun hu=>k38 p4 p5 hu)
   let p7:=fun hu=>k279 p6 hu
   k61 p0 p3 p7
  have k413:c 8 = 0 → c 14 ≠ 2 → c 47 ≠ 0 → c 45 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=nn (fun hu=>k23 p0 hu a1)
   let p2:=fun hu=>k151 a0 hu
   let p3:=fun hu=>k386 hu p2 a4 a3
   let p4:=nn (fun hu=>k71 a2 hu p3)
   k201 p1 p4
  have k414:c 22 = 2 → c 10 ≠ 1 → c 47 ≠ 0 → c 45 ≠ 1 → c 22 ≠ 0 → c 1 ≠ 1 → c 0 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k98 hu a0
   let p1:=nn (fun hu=>k4 hu a5 p0)
   let p2:=fun hu=>k99 p1 hu
   let p3:=fun hu=>k359 hu
   let p4:=nn (fun hu=>k40 p2 p3 hu)
   let p5:=fun hu=>k87 hu p4
   let p6:=nn (fun hu=>k2 hu a6 p5)
   let p7:=fun hu=>k81 p6 hu
   let p8:=fun hu=>k355 hu
   let p9:=nn (fun hu=>k13 p7 p8 hu)
   let p10:=fun hu=>k149 p9 hu
   let p11:=fun hu=>k413 hu p10 a2 a3 a7
   let p12:=fun hu=>k261 a0 hu
   let p13:=fun hu=>k412 hu p12
   let p14:=fun hu=>k404 hu p13 a4 a5 a6
   let p15:=nn (fun hu=>k14 p11 p14 hu)
   let p16:=fun hu=>k161 p15 hu
   let p17:=fun hu=>k400 hu p16 p14 p13
   let p18:=nn (fun hu=>k57 hu p17 p12)
   let p19:=fun hu=>k158 p15 hu
   let p20:=nn (fun hu=>k369 p18 p11 hu p19)
   let p21:=fun hu=>k239 p20 hu
   let p22:=fun hu=>k258 a0 hu
   let p23:=nn (fun hu=>k50 hu p21 p22)
   let p24:=fun hu=>k296 hu p23
   let p25:=fun hu=>k360 hu
   let p26:=fun hu=>k153 p15 hu
   let p27:=nn (fun hu=>k17 hu a1 p26)
   let p28:=fun hu=>k165 p27 hu
   let p29:=fun hu=>k245 p20 hu
   let p30:=nn (fun hu=>k62 p28 p29 hu)
   let p31:=fun hu=>k299 hu p30
   k42 p24 p25 p31
  have k415:c 8 = 2 → c 33 = 0 → c 10 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k17 hu a2 p0)
   let p2:=fun hu=>k165 p1 hu
   let p3:=fun hu=>k238 hu a1
   let p4:=fun hu=>k161 a0 hu
   let p5:=nn (fun hu=>k33 p3 hu p4)
   let p6:=fun hu=>k245 p5 hu
   let p7:=fun hu=>k296 hu a1
   let p8:=fun hu=>k360 hu
   let p9:=nn (fun hu=>k42 p7 p8 hu)
   let p10:=fun hu=>k299 p9 hu
   k62 p2 p6 p10
  have k416:c 14 ≠ 2 → c 10 ≠ 1 → c 47 ≠ 0 → c 45 ≠ 1 → c 22 ≠ 0 → c 12 = 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k370 hu a2 a0
   let p1:=nn (fun hu=>k373 a5 hu p0)
   let p2:=fun hu=>k94 hu a5
   let p3:=fun hu=>k84 hu a5
   let p4:=fun hu=>k414 hu a1 a2 a3 a4 p2 p3 a6
   let p5:=nn (fun hu=>k371 p1 hu p4)
   let p6:=fun hu=>k238 hu p5
   let p7:=fun hu=>k413 hu a0 a2 a3 a6
   let p8:=fun hu=>k415 hu p5 a1
   let p9:=nn (fun hu=>k14 p7 hu p8)
   let p10:=fun hu=>k160 p9 hu
   let p11:=nn (fun hu=>k33 p6 p10 hu)
   let p12:=nn (fun hu=>k404 p9 hu a4 p2 p3)
   let p13:=nn (fun hu=>k412 p12 hu)
   k243 p11 p13
  have k417:c 10 ≠ 1 → c 47 ≠ 0 → c 45 ≠ 1 → c 22 ≠ 0 → c 12 = 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k94 hu a4
   let p1:=fun hu=>k84 hu a4
   let p2:=fun hu=>k414 hu a0 a1 a2 a3 p0 p1 a5
   let p3:=nn (fun hu=>k35 a3 hu p2)
   let p4:=fun hu=>k257 p3 hu
   let p5:=fun hu=>k362 hu
   let p6:=nn (fun hu=>k416 hu a0 a1 a2 a3 a4 a5)
   let p7:=fun hu=>k204 p6 hu
   let p8:=nn (fun hu=>k76 hu p5 p7)
   let p9:=fun hu=>k221 hu p8
   let p10:=fun hu=>k404 hu p9 a3 p0 p1
   let p11:=fun hu=>k156 hu p6
   let p12:=nn (fun hu=>k14 hu p10 p11)
   let p13:=fun hu=>k151 p12 hu
   let p14:=fun hu=>k382 hu p13 a5
   let p15:=fun hu=>k159 p12 hu
   let p16:=fun hu=>k384 hu p14 p15
   let p17:=nn (fun hu=>k50 hu p4 p16)
   let p18:=fun hu=>k359 hu
   let p19:=fun hu=>k355 hu
   let p20:=fun hu=>k149 hu p6
   let p21:=nn (fun hu=>k13 hu p19 p20)
   let p22:=fun hu=>k81 hu p21
   let p23:=nn (fun hu=>k2 p22 p1 hu)
   let p24:=fun hu=>k87 p23 hu
   let p25:=nn (fun hu=>k40 hu p18 p24)
   let p26:=fun hu=>k99 hu p25
   k392 p17 p26 p2
  have k418:c 47 ≠ 0 → c 45 ≠ 1 → c 49 ≠ 2 → c 22 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k417 hu a0 a1 a3 a4 a2)
   let p1:=fun hu=>k169 p0 hu
   let p2:=fun hu=>k18 hu p0
   let p3:=fun hu=>k386 hu p2 a2 a1
   k71 a0 p1 p3
  have k419:c 12 = 1 → c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k183 a0 hu
   let p1:=fun hu=>k289 hu a2
   let p2:=fun hu=>k365 hu a1 p1 a3
   let p3:=fun hu=>k405 hu p0 p2 a2 a3
   let p4:=fun hu=>k318 hu a1
   let p5:=nn (fun hu=>k47 p3 hu p4)
   let p6:=fun hu=>k206 hu p5
   let p7:=fun hu=>k210 hu a3
   let p8:=nn (fun hu=>k25 hu p6 p7)
   let p9:=fun hu=>k101 hu p8
   let p10:=fun hu=>k308 hu p5
   let p11:=fun hu=>k186 a0 hu
   let p12:=fun hu=>k136 hu a1
   let p13:=fun hu=>k333 hu a3
   let p14:=fun hu=>k406 hu p9 p10 p11 p12 p13
   let p15:=nn (fun hu=>k374 p5 hu p2 a2 a3)
   let p16:=fun hu=>k325 p15 hu
   let p17:=fun hu=>k314 p5 hu
   let p18:=nn (fun hu=>k70 p16 p17 hu)
   let p19:=fun hu=>k273 hu p18
   let p20:=nn (fun hu=>k36 p14 hu p19)
   let p21:=fun hu=>k269 p20 hu
   let p22:=fun hu=>k411 hu a1 a2 a3
   let p23:=fun hu=>k189 a0 hu
   let p24:=fun hu=>k399 hu a1 a2 a3
   let p25:=nn (fun hu=>k77 hu p23 p24)
   let p26:=fun hu=>k262 hu p25
   let p27:=nn (fun hu=>k418 hu p21 p22 p26 a0)
   let p28:=fun hu=>k200 hu p27
   let p29:=fun hu=>k359 hu
   let p30:=fun hu=>k88 hu p27
   let p31:=fun hu=>k84 hu a0
   let p32:=nn (fun hu=>k2 p30 p31 hu)
   let p33:=fun hu=>k87 p32 hu
   let p34:=nn (fun hu=>k40 hu p29 p33)
   let p35:=fun hu=>k99 hu p34
   let p36:=fun hu=>k94 hu a0
   let p37:=nn (fun hu=>k4 p35 p36 hu)
   let p38:=fun hu=>k98 p37 hu
   let p39:=fun hu=>k392 hu p35 p38
   let p40:=nn (fun hu=>k35 p26 hu p38)
   let p41:=fun hu=>k257 p40 hu
   let p42:=nn (fun hu=>k50 p39 p41 hu)
   let p43:=fun hu=>k168 hu p27
   let p44:=fun hu=>k382 hu p43 p22
   let p45:=nn (fun hu=>k384 p42 p44 hu)
   let p46:=nn (fun hu=>k381 p45 hu p43 p22)
   let p47:=fun hu=>k155 p46 hu
   let p48:=nn (fun hu=>k23 p28 p47 hu)
   let p49:=nn (fun hu=>k404 p46 hu p26 p36 p31)
   let p50:=fun hu=>k221 p49 hu
   let p51:=fun hu=>k362 hu
   let p52:=nn (fun hu=>k76 p50 p51 hu)
   k204 p48 p52
  have k420:c 52 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k419 hu a0 a1 a2
   let p1:=fun hu=>k193 hu a1
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k182 p2 hu
   let p4:=fun hu=>k289 hu a1
   let p5:=fun hu=>k365 hu a0 p4 a2
   let p6:=fun hu=>k374 hu p3 p5 a1 a2
   let p7:=fun hu=>k318 hu a0
   let p8:=nn (fun hu=>k47 hu p6 p7)
   let p9:=nn (fun hu=>k405 p8 hu p5 a1 a2)
   let p10:=fun hu=>k120 hu p9
   let p11:=fun hu=>k124 hu a1
   let p12:=nn (fun hu=>k7 hu p10 p11)
   let p13:=fun hu=>k113 p12 hu
   let p14:=fun hu=>k194 hu p8
   let p15:=fun hu=>k198 hu p9
   let p16:=nn (fun hu=>k22 p14 p15 hu)
   let p17:=fun hu=>k175 hu p16
   let p18:=nn (fun hu=>k19 p13 hu p17)
   let p19:=fun hu=>k177 p18 hu
   let p20:=fun hu=>k313 p8 hu
   let p21:=fun hu=>k326 p9 hu
   let p22:=nn (fun hu=>k70 p20 p21 hu)
   let p23:=fun hu=>k273 hu p22
   let p24:=fun hu=>k205 hu p8
   let p25:=fun hu=>k210 hu a2
   let p26:=nn (fun hu=>k25 p24 hu p25)
   let p27:=fun hu=>k102 hu p26
   let p28:=fun hu=>k307 hu p8
   let p29:=fun hu=>k136 hu a0
   let p30:=fun hu=>k333 hu a2
   let p31:=fun hu=>k379 hu p23 p27 p28 p29 p30
   let p32:=fun hu=>k116 p12 hu
   let p33:=fun hu=>k324 hu a2
   let p34:=nn (fun hu=>k51 p32 hu p33)
   let p35:=fun hu=>k310 p8 hu
   let p36:=fun hu=>k306 hu a2
   let p37:=nn (fun hu=>k375 p19 p31 p34 p27 p20 p35 p28 p14 p3 hu p7 a1 p36)
   let p38:=fun hu=>k361 hu
   let p39:=fun hu=>k353 hu
   let p40:=fun hu=>k188 p2 hu
   let p41:=fun hu=>k399 hu a0 a1 a2
   let p42:=nn (fun hu=>k77 p40 hu p41)
   let p43:=fun hu=>k294 hu p42
   let p44:=nn (fun hu=>k41 p39 p43 hu)
   let p45:=fun hu=>k291 p44 hu
   let p46:=nn (fun hu=>k63 hu p38 p45)
   let p47:=fun hu=>k342 p46 hu
   let p48:=fun hu=>k411 hu a0 a1 a2
   let p49:=nn (fun hu=>k75 p47 hu p48)
   let p50:=fun hu=>k351 hu p49
   let p51:=fun hu=>k293 p44 hu
   let p52:=nn (fun hu=>k68 hu p50 p51)
   k268 p37 p52
  have k421:c 8 = 1 → c 14 ≠ 0 → c 51 = 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k391 a0 a3 hu a2)
   let p1:=fun hu=>k221 p0 hu
   let p2:=fun hu=>k362 hu
   let p3:=fun hu=>k155 a0 hu
   let p4:=nn (fun hu=>k23 a1 p3 hu)
   let p5:=fun hu=>k204 p4 hu
   k76 p1 p2 p5
  have k422:c 47 = 0 → c 51 = 2 → c 1 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k264 hu a1
   let p1:=fun hu=>k392 hu a2 p0
   let p2:=fun hu=>k200 hu a0
   let p3:=fun hu=>k421 hu p2 a1 a2
   let p4:=fun hu=>k168 hu a0
   let p5:=fun hu=>k381 hu p3 p4 a3
   let p6:=fun hu=>k383 hu p5 a1
   let p7:=fun hu=>k382 hu p4 a3
   let p8:=fun hu=>k384 hu p7 p5
   k50 p1 p6 p8
  have k423:c 45 = 2 → c 12 = 0 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k93 hu a1
   let p1:=fun hu=>k188 a1 hu
   let p2:=fun hu=>k353 hu
   let p3:=fun hu=>k293 hu a0
   let p4:=nn (fun hu=>k41 p2 hu p3)
   let p5:=fun hu=>k294 p4 hu
   let p6:=nn (fun hu=>k77 p1 p5 hu)
   let p7:=fun hu=>k264 hu p6
   let p8:=fun hu=>k392 hu p0 p7
   let p9:=fun hu=>k422 hu p6 p0 a2
   let p10:=fun hu=>k349 a0 hu
   let p11:=fun hu=>k83 hu a1
   let p12:=nn (fun hu=>k380 p9 p10 p11 hu)
   let p13:=fun hu=>k24 hu p12
   let p14:=fun hu=>k421 hu p13 p6 p0
   let p15:=fun hu=>k156 hu p12
   let p16:=nn (fun hu=>k14 hu p14 p15)
   let p17:=fun hu=>k159 p16 hu
   let p18:=fun hu=>k383 hu p17 p6
   let p19:=fun hu=>k151 p16 hu
   let p20:=fun hu=>k382 hu p19 a2
   let p21:=fun hu=>k384 hu p20 p17
   k50 p8 p18 p21
  have k424:c 3 = 0 → c 48 ≠ 2 → c 32 = 2 → c 4 ≠ 2 → c 52 ≠ 2 → c 26 ≠ 2 → c 21 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k116 a0 hu
   let p2:=nn (fun hu=>k51 p1 hu a7)
   let p3:=fun hu=>k320 p2 hu
   let p4:=fun hu=>k376 hu p0 p3 a1
   let p5:=fun hu=>k312 a2 hu
   let p6:=nn (fun hu=>k59 hu p4 p5)
   let p7:=fun hu=>k336 p6 hu
   let p8:=nn (fun hu=>k72 p7 hu a1)
   let p9:=fun hu=>k215 hu p8
   let p10:=fun hu=>k213 hu a2
   let p11:=nn (fun hu=>k26 hu p9 p10)
   let p12:=fun hu=>k125 hu p11
   let p13:=nn (fun hu=>k11 p12 hu a3)
   let p14:=fun hu=>k285 hu p2
   let p15:=nn (fun hu=>k39 hu p14 a5)
   let p16:=fun hu=>k142 hu p15
   let p17:=fun hu=>k147 hu a2
   let p18:=nn (fun hu=>k12 p16 hu p17)
   let p19:=fun hu=>k140 p18 hu
   let p20:=nn (fun hu=>k34 hu p19 a6)
   let p21:=fun hu=>k250 p20 hu
   let p22:=nn (fun hu=>k78 p21 hu a4)
   k135 p13 p22
  have k425:c 48 ≠ 2 → c 32 = 2 → c 4 ≠ 2 → c 52 ≠ 2 → c 26 ≠ 2 → c 21 ≠ 2 → c 3 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k424 hu a0 a1 a2 a3 a4 a5 a7
   let p1:=nn (fun hu=>k7 p0 hu a6)
   let p2:=fun hu=>k114 p1 hu
   let p3:=fun hu=>k117 p1 hu
   let p4:=nn (fun hu=>k51 hu p3 a7)
   let p5:=fun hu=>k284 hu p4
   let p6:=nn (fun hu=>k39 p5 hu a4)
   let p7:=fun hu=>k143 hu p6
   let p8:=fun hu=>k147 hu a1
   let p9:=nn (fun hu=>k12 hu p7 p8)
   let p10:=fun hu=>k139 p9 hu
   let p11:=nn (fun hu=>k34 p10 hu a5)
   let p12:=fun hu=>k251 p11 hu
   let p13:=nn (fun hu=>k78 hu p12 a3)
   let p14:=fun hu=>k134 hu p13
   let p15:=nn (fun hu=>k11 p14 hu a2)
   let p16:=fun hu=>k126 p15 hu
   let p17:=fun hu=>k213 hu a1
   let p18:=nn (fun hu=>k26 hu p16 p17)
   let p19:=fun hu=>k214 p18 hu
   let p20:=nn (fun hu=>k72 p19 hu a0)
   let p21:=fun hu=>k337 hu p20
   let p22:=fun hu=>k319 p4 hu
   let p23:=fun hu=>k372 hu p21 p22 a0
   let p24:=nn (fun hu=>k19 hu p2 p23)
   let p25:=fun hu=>k312 a1 hu
   let p26:=nn (fun hu=>k59 hu p21 p25)
   k176 p24 p26
  have k426:c 32 = 2 → c 18 ≠ 0 → c 4 ≠ 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k318 a0 hu
   let p1:=fun hu=>k289 hu a3
   let p2:=fun hu=>k255 hu a3
   let p3:=fun hu=>k124 hu a3
   let p4:=fun hu=>k324 hu a4
   let p5:=nn (fun hu=>k425 hu a0 a2 p0 p1 p2 p3 p4)
   let p6:=fun hu=>k231 hu p5
   let p7:=nn (fun hu=>k29 a1 hu p6)
   let p8:=fun hu=>k129 hu p7
   let p9:=nn (fun hu=>k11 hu p8 a2)
   let p10:=fun hu=>k134 p9 hu
   let p11:=nn (fun hu=>k78 p10 hu p0)
   let p12:=fun hu=>k251 hu p11
   let p13:=nn (fun hu=>k34 hu p12 p2)
   let p14:=fun hu=>k139 hu p13
   let p15:=fun hu=>k147 hu a0
   let p16:=nn (fun hu=>k12 p14 hu p15)
   let p17:=fun hu=>k227 p7 hu
   let p18:=fun hu=>k333 hu a4
   let p19:=nn (fun hu=>k55 hu p17 p18)
   let p20:=fun hu=>k328 p19 hu
   let p21:=fun hu=>k346 hu p5
   let p22:=nn (fun hu=>k66 p20 hu p21)
   let p23:=fun hu=>k320 hu p22
   let p24:=nn (fun hu=>k51 hu p23 p4)
   let p25:=fun hu=>k284 hu p24
   let p26:=nn (fun hu=>k39 p25 hu p1)
   k143 p16 p26
  have k427:c 23 = 1 → c 32 ≠ 1 → c 42 = 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k233 hu a0
   let p1:=fun hu=>k237 hu a2
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k104 hu p2
   let p4:=fun hu=>k223 hu p2
   let p5:=fun hu=>k133 hu a2
   let p6:=fun hu=>k426 hu p4 p5 a3 a4
   let p7:=nn (fun hu=>k47 hu a1 p6)
   let p8:=fun hu=>k205 hu p7
   let p9:=fun hu=>k210 hu a4
   let p10:=nn (fun hu=>k25 p8 hu p9)
   let p11:=fun hu=>k102 hu p10
   let p12:=fun hu=>k307 hu p7
   let p13:=fun hu=>k266 a0 hu
   let p14:=nn (fun hu=>k44 p12 p13 hu)
   let p15:=fun hu=>k109 hu p14
   k5 p3 p11 p15
  have k428:c 32 = 0 → c 46 ≠ 2 → c 4 ≠ 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k316 a0 hu
   let p1:=fun hu=>k420 hu a3 a4
   let p2:=nn (fun hu=>k78 p0 hu p1)
   let p3:=fun hu=>k135 hu p2
   let p4:=nn (fun hu=>k11 hu p3 a2)
   let p5:=fun hu=>k128 p4 hu
   let p6:=fun hu=>k313 a0 hu
   let p7:=nn (fun hu=>k70 p6 hu a1)
   let p8:=fun hu=>k326 hu p7
   let p9:=nn (fun hu=>k405 a0 p8 hu a3 a4)
   let p10:=fun hu=>k231 hu p9
   let p11:=nn (fun hu=>k29 p5 hu p10)
   let p12:=fun hu=>k227 p11 hu
   let p13:=fun hu=>k333 hu a4
   let p14:=nn (fun hu=>k55 hu p12 p13)
   let p15:=fun hu=>k301 hu a0
   let p16:=fun hu=>k306 hu a4
   let p17:=nn (fun hu=>k43 p15 hu p16)
   let p18:=fun hu=>k282 hu p17
   let p19:=fun hu=>k289 hu a3
   let p20:=nn (fun hu=>k39 hu p18 p19)
   let p21:=fun hu=>k284 p20 hu
   let p22:=fun hu=>k324 hu a4
   let p23:=nn (fun hu=>k51 p21 hu p22)
   let p24:=fun hu=>k320 p23 hu
   let p25:=fun hu=>k346 hu p9
   let p26:=nn (fun hu=>k66 hu p24 p25)
   k328 p14 p26
  have k429:c 32 = 2 → c 4 ≠ 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k426 a0 hu a1 a2 a3)
   let p1:=fun hu=>k128 hu p0
   let p2:=nn (fun hu=>k11 p1 hu a1)
   let p3:=fun hu=>k135 p2 hu
   let p4:=fun hu=>k318 a0 hu
   let p5:=nn (fun hu=>k78 hu p3 p4)
   let p6:=fun hu=>k250 hu p5
   let p7:=fun hu=>k255 hu a2
   let p8:=nn (fun hu=>k34 p6 hu p7)
   let p9:=fun hu=>k140 hu p8
   let p10:=fun hu=>k147 hu a0
   let p11:=nn (fun hu=>k12 hu p9 p10)
   let p12:=fun hu=>k226 p0 hu
   let p13:=fun hu=>k333 hu a3
   let p14:=nn (fun hu=>k55 p12 hu p13)
   let p15:=fun hu=>k329 p14 hu
   let p16:=fun hu=>k289 hu a2
   let p17:=fun hu=>k124 hu a2
   let p18:=fun hu=>k324 hu a3
   let p19:=nn (fun hu=>k425 hu a0 a1 p4 p16 p7 p17 p18)
   let p20:=fun hu=>k346 hu p19
   let p21:=nn (fun hu=>k66 hu p15 p20)
   let p22:=fun hu=>k319 hu p21
   let p23:=nn (fun hu=>k51 p22 hu p18)
   let p24:=fun hu=>k285 hu p23
   let p25:=nn (fun hu=>k39 hu p24 p16)
   k142 p11 p25
  have k430:c 32 = 1 → c 4 ≠ 2 → c 35 ≠ 0 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=fun hu=>k420 hu a3 a4
   let p2:=nn (fun hu=>k78 hu p0 p1)
   let p3:=fun hu=>k134 hu p2
   let p4:=nn (fun hu=>k11 p3 hu a1)
   let p5:=fun hu=>k129 p4 hu
   let p6:=nn (fun hu=>k374 a0 a2 hu a3 a4)
   let p7:=fun hu=>k231 hu p6
   let p8:=nn (fun hu=>k29 hu p5 p7)
   let p9:=fun hu=>k226 p8 hu
   let p10:=fun hu=>k333 hu a4
   let p11:=nn (fun hu=>k55 p9 hu p10)
   let p12:=fun hu=>k302 hu a0
   let p13:=fun hu=>k306 hu a4
   let p14:=nn (fun hu=>k43 hu p12 p13)
   let p15:=fun hu=>k281 hu p14
   let p16:=fun hu=>k289 hu a3
   let p17:=nn (fun hu=>k39 p15 hu p16)
   let p18:=fun hu=>k285 p17 hu
   let p19:=fun hu=>k324 hu a4
   let p20:=nn (fun hu=>k51 hu p18 p19)
   let p21:=fun hu=>k319 p20 hu
   let p22:=fun hu=>k346 hu p6
   let p23:=nn (fun hu=>k66 p21 hu p22)
   k329 p11 p23
  have k431:c 42 = 2 → c 23 ≠ 0 → c 35 ≠ 0 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k133 hu a0
   let p1:=fun hu=>k430 hu p0 a2 a3 a4
   let p2:=fun hu=>k427 hu p1 a0 a3 a4
   let p3:=nn (fun hu=>k36 a1 p2 hu)
   let p4:=fun hu=>k429 hu p0 a3 a4
   let p5:=nn (fun hu=>k47 hu p1 p4)
   let p6:=nn (fun hu=>k428 p5 hu p0 a3 a4)
   k273 p3 p6
  have k432:c 4 ≠ 2 → c 42 = 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k186 hu a1
   let p1:=fun hu=>k193 hu a2
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k182 p2 hu
   let p4:=fun hu=>k430 hu a0 p3 a2 a3
   let p5:=fun hu=>k429 hu a0 a2 a3
   let p6:=nn (fun hu=>k47 hu p4 p5)
   let p7:=nn (fun hu=>k428 p6 hu a0 a2 a3)
   let p8:=fun hu=>k273 hu p7
   let p9:=fun hu=>k205 hu p6
   let p10:=fun hu=>k210 hu a3
   let p11:=nn (fun hu=>k25 p9 hu p10)
   let p12:=fun hu=>k102 hu p11
   let p13:=fun hu=>k307 hu p6
   let p14:=fun hu=>k333 hu a3
   k379 a1 p8 p12 p13 a0 p14
  have k433:c 23 = 1 → c 11 ≠ 0 → c 48 ≠ 1 → c 2 ≠ 1 → c 46 ≠ 0 → c 38 ≠ 0 → c 31 ≠ 0 → c 13 ≠ 0 → c 19 ≠ 1 → c 35 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k272 a0 hu
   let p1:=nn (fun hu=>k70 a4 p0 hu)
   let p2:=fun hu=>k327 hu p1
   let p3:=nn (fun hu=>k53 a9 hu p2)
   let p4:=fun hu=>k198 hu p3
   let p5:=nn (fun hu=>k22 a7 p4 hu)
   let p6:=fun hu=>k175 hu p5
   let p7:=nn (fun hu=>k19 a1 hu p6)
   let p8:=fun hu=>k177 p7 hu
   let p9:=fun hu=>k266 a0 hu
   let p10:=nn (fun hu=>k44 a6 p9 hu)
   let p11:=fun hu=>k109 hu p10
   let p12:=nn (fun hu=>k5 hu a3 p11)
   let p13:=nn (fun hu=>k378 p12 hu a8 a10)
   let p14:=fun hu=>k229 p13 hu
   let p15:=nn (fun hu=>k72 p14 a2 hu)
   let p16:=fun hu=>k338 hu p15
   k59 a5 p8 p16
  have k434:c 32 = 0 → c 18 ≠ 2 → c 16 ≠ 2 → c 19 ≠ 1 → c 23 ≠ 0 → c 35 ≠ 0 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k301 hu a0
   let p1:=fun hu=>k306 hu a7
   let p2:=nn (fun hu=>k43 p0 hu p1)
   let p3:=fun hu=>k282 hu p2
   let p4:=fun hu=>k289 hu a6
   let p5:=nn (fun hu=>k39 hu p3 p4)
   let p6:=fun hu=>k284 p5 hu
   let p7:=fun hu=>k324 hu a7
   let p8:=nn (fun hu=>k51 p6 hu p7)
   let p9:=fun hu=>k117 hu p8
   let p10:=fun hu=>k124 hu a6
   let p11:=nn (fun hu=>k7 hu p9 p10)
   let p12:=fun hu=>k113 p11 hu
   let p13:=fun hu=>k211 hu a0
   let p14:=nn (fun hu=>k26 p13 hu a2)
   let p15:=fun hu=>k215 p14 hu
   let p16:=fun hu=>k205 hu a0
   let p17:=fun hu=>k210 hu a7
   let p18:=nn (fun hu=>k25 p16 hu p17)
   let p19:=fun hu=>k102 hu p18
   let p20:=fun hu=>k313 a0 hu
   let p21:=fun hu=>k310 a0 hu
   let p22:=fun hu=>k307 hu a0
   let p23:=fun hu=>k194 hu a0
   let p24:=fun hu=>k333 hu a7
   let p25:=fun hu=>k433 hu p12 p15 p19 p20 p21 p22 p23 a3 a5 p24
   let p26:=nn (fun hu=>k36 a4 p25 hu)
   let p27:=fun hu=>k234 hu p26
   let p28:=nn (fun hu=>k31 hu a3 p27)
   let p29:=fun hu=>k223 hu p28
   let p30:=nn (fun hu=>k29 p29 hu a1)
   let p31:=fun hu=>k227 p30 hu
   let p32:=nn (fun hu=>k55 hu p31 p24)
   let p33:=fun hu=>k320 p8 hu
   let p34:=fun hu=>k273 p26 hu
   let p35:=nn (fun hu=>k70 p20 hu p34)
   let p36:=fun hu=>k326 hu p35
   let p37:=nn (fun hu=>k405 a0 p36 hu a6 a7)
   let p38:=fun hu=>k346 hu p37
   let p39:=nn (fun hu=>k66 hu p33 p38)
   k328 p32 p39
  have k435:c 18 = 1 → c 11 ≠ 0 → c 44 ≠ 1 → c 38 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k227 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a4)
   let p2:=fun hu=>k328 p1 hu
   let p3:=nn (fun hu=>k66 p2 a2 hu)
   let p4:=fun hu=>k346 p3 hu
   let p5:=fun hu=>k376 hu a1 a2 p4
   let p6:=nn (fun hu=>k59 hu p5 a3)
   let p7:=fun hu=>k230 a0 hu
   let p8:=nn (fun hu=>k72 hu p7 p4)
   k336 p6 p8
  have k436:c 12 = 0 → c 45 ≠ 1 → c 49 ≠ 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=fun hu=>k423 hu a0 a2
   let p2:=nn (fun hu=>k68 hu a1 p1)
   let p3:=fun hu=>k268 hu p2
   let p4:=fun hu=>k182 a0 hu
   let p5:=fun hu=>k431 hu p3 p4 a3 a4
   let p6:=nn (fun hu=>k64 p0 hu p5)
   let p7:=fun hu=>k248 hu p6
   let p8:=fun hu=>k255 hu a3
   let p9:=nn (fun hu=>k34 hu p7 p8)
   let p10:=fun hu=>k139 hu p9
   let p11:=nn (fun hu=>k432 hu p6 a3 a4)
   let p12:=fun hu=>k130 p11 hu
   let p13:=fun hu=>k127 p11 hu
   let p14:=fun hu=>k236 hu p6
   let p15:=fun hu=>k434 hu p12 p13 p14 p3 p4 a3 a4
   let p16:=fun hu=>k250 p9 hu
   let p17:=fun hu=>k420 hu a3 a4
   let p18:=nn (fun hu=>k78 p16 hu p17)
   let p19:=fun hu=>k317 hu p18
   let p20:=nn (fun hu=>k47 p15 p19 hu)
   let p21:=fun hu=>k147 hu p20
   let p22:=nn (fun hu=>k12 p10 hu p21)
   let p23:=fun hu=>k143 p22 hu
   let p24:=fun hu=>k289 hu a3
   let p25:=nn (fun hu=>k39 hu p23 p24)
   let p26:=fun hu=>k284 p25 hu
   let p27:=fun hu=>k324 hu a4
   let p28:=nn (fun hu=>k51 p26 hu p27)
   let p29:=fun hu=>k117 hu p28
   let p30:=fun hu=>k124 hu a3
   let p31:=nn (fun hu=>k7 hu p29 p30)
   let p32:=fun hu=>k113 p31 hu
   let p33:=fun hu=>k320 p28 hu
   let p34:=fun hu=>k312 p20 hu
   let p35:=fun hu=>k333 hu a4
   let p36:=fun hu=>k435 hu p32 p33 p34 p35
   let p37:=nn (fun hu=>k29 hu p36 p12)
   let p38:=fun hu=>k226 p37 hu
   let p39:=nn (fun hu=>k55 p38 hu p35)
   let p40:=fun hu=>k111 hu p39
   let p41:=fun hu=>k223 p37 hu
   let p42:=nn (fun hu=>k31 p41 p14 hu)
   let p43:=fun hu=>k106 hu p42
   let p44:=nn (fun hu=>k5 hu p40 p43)
   let p45:=fun hu=>k107 p44 hu
   let p46:=fun hu=>k234 p42 hu
   let p47:=nn (fun hu=>k36 p3 hu p46)
   let p48:=fun hu=>k266 p47 hu
   let p49:=fun hu=>k309 hu p20
   k44 p45 p48 p49
  have k437:c 32 = 2 → c 6 ≠ 0 → c 42 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k147 hu a0
   let p1:=nn (fun hu=>k12 a1 hu p0)
   let p2:=fun hu=>k140 p1 hu
   let p3:=fun hu=>k255 hu a3
   let p4:=nn (fun hu=>k34 hu p2 p3)
   let p5:=nn (fun hu=>k429 a0 hu a3 a4)
   let p6:=fun hu=>k133 p5 hu
   let p7:=nn (fun hu=>k64 hu a2 p6)
   k247 p4 p7
  have k438:c 3 = 0 → c 12 = 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=fun hu=>k324 hu a3
   let p2:=nn (fun hu=>k51 p0 hu p1)
   let p3:=fun hu=>k285 hu p2
   let p4:=fun hu=>k289 hu a2
   let p5:=nn (fun hu=>k39 hu p3 p4)
   let p6:=fun hu=>k281 p5 hu
   let p7:=fun hu=>k306 hu a3
   let p8:=nn (fun hu=>k43 p6 hu p7)
   let p9:=fun hu=>k302 p8 hu
   let p10:=fun hu=>k142 hu p5
   let p11:=fun hu=>k186 a1 hu
   let p12:=fun hu=>k437 hu p10 p11 a2 a3
   let p13:=nn (fun hu=>k47 hu p9 p12)
   let p14:=fun hu=>k316 p13 hu
   let p15:=fun hu=>k420 hu a2 a3
   let p16:=nn (fun hu=>k78 p14 hu p15)
   let p17:=fun hu=>k251 hu p16
   let p18:=fun hu=>k255 hu a2
   let p19:=nn (fun hu=>k34 hu p17 p18)
   let p20:=fun hu=>k119 a0 hu
   let p21:=fun hu=>k183 a1 hu
   let p22:=nn (fun hu=>k53 p20 p21 hu)
   let p23:=fun hu=>k327 p22 hu
   let p24:=nn (fun hu=>k428 p13 p23 hu a2 a3)
   let p25:=fun hu=>k133 p24 hu
   let p26:=nn (fun hu=>k64 hu p11 p25)
   k247 p19 p26
  have k439:c 18 = 0 → c 12 = 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k183 a1 hu
   let p1:=fun hu=>k438 hu a1 a2 a3
   let p2:=fun hu=>k124 hu a2
   let p3:=nn (fun hu=>k7 p1 hu p2)
   let p4:=fun hu=>k117 p3 hu
   let p5:=fun hu=>k324 hu a3
   let p6:=nn (fun hu=>k51 hu p4 p5)
   let p7:=fun hu=>k319 p6 hu
   let p8:=fun hu=>k226 a0 hu
   let p9:=fun hu=>k333 hu a3
   let p10:=nn (fun hu=>k55 p8 hu p9)
   let p11:=fun hu=>k329 p10 hu
   let p12:=nn (fun hu=>k66 p7 p11 hu)
   let p13:=fun hu=>k346 p12 hu
   let p14:=fun hu=>k405 hu p0 p13 a2 a3
   let p15:=fun hu=>k114 p3 hu
   let p16:=fun hu=>k181 hu p12
   let p17:=nn (fun hu=>k19 hu p15 p16)
   let p18:=fun hu=>k176 p17 hu
   let p19:=fun hu=>k229 a0 hu
   let p20:=nn (fun hu=>k72 p19 hu p13)
   let p21:=fun hu=>k337 hu p20
   let p22:=nn (fun hu=>k59 p18 p21 hu)
   let p23:=fun hu=>k312 hu p22
   let p24:=nn (fun hu=>k47 p14 hu p23)
   let p25:=fun hu=>k308 hu p24
   let p26:=fun hu=>k206 hu p24
   let p27:=fun hu=>k210 hu a3
   let p28:=nn (fun hu=>k25 hu p26 p27)
   let p29:=fun hu=>k101 hu p28
   let p30:=fun hu=>k111 hu p10
   let p31:=nn (fun hu=>k5 p29 p30 hu)
   let p32:=fun hu=>k109 p31 hu
   let p33:=nn (fun hu=>k44 hu p25 p32)
   let p34:=fun hu=>k265 hu p33
   let p35:=fun hu=>k223 a0 hu
   let p36:=fun hu=>k106 p31 hu
   let p37:=nn (fun hu=>k31 p35 hu p36)
   let p38:=fun hu=>k233 p37 hu
   let p39:=nn (fun hu=>k374 p24 hu p13 a2 a3)
   let p40:=fun hu=>k325 p39 hu
   let p41:=fun hu=>k314 p24 hu
   let p42:=nn (fun hu=>k70 p40 p41 hu)
   let p43:=fun hu=>k273 hu p42
   k36 p34 p38 p43
  have k440:c 51 = 2 → c 1 ≠ 0 → c 49 ≠ 2 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k395 a1 a3 a2 hu a0)
   let p1:=fun hu=>k362 hu
   let p2:=fun hu=>k389 a3 a2 hu a0
   let p3:=nn (fun hu=>k76 hu p1 p2)
   k221 p0 p3
  have k441:c 22 = 0 → c 12 = 1 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k262 a0 hu
   let p1:=fun hu=>k189 a1 hu
   let p2:=fun hu=>k96 hu a0
   let p3:=fun hu=>k440 hu p2 a2 a1
   k77 p0 p1 p3
  have k442:c 45 ≠ 1 → c 49 ≠ 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k436 hu a0 a1 a2 a3
   let p1:=fun hu=>k193 hu a2
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=fun hu=>k441 hu p2 a1
   let p4:=nn (fun hu=>k418 hu a0 a1 p3 p2)
   let p5:=fun hu=>k200 hu p4
   let p6:=fun hu=>k359 hu
   let p7:=fun hu=>k88 hu p4
   let p8:=fun hu=>k84 hu p2
   let p9:=nn (fun hu=>k2 p7 p8 hu)
   let p10:=fun hu=>k87 p9 hu
   let p11:=nn (fun hu=>k40 hu p6 p10)
   let p12:=fun hu=>k99 hu p11
   let p13:=fun hu=>k94 hu p2
   let p14:=nn (fun hu=>k4 p12 p13 hu)
   let p15:=fun hu=>k98 p14 hu
   let p16:=fun hu=>k392 hu p12 p15
   let p17:=nn (fun hu=>k35 p3 hu p15)
   let p18:=fun hu=>k257 p17 hu
   let p19:=nn (fun hu=>k50 p16 p18 hu)
   let p20:=fun hu=>k168 hu p4
   let p21:=fun hu=>k382 hu p20 a1
   let p22:=nn (fun hu=>k384 p19 p21 hu)
   let p23:=nn (fun hu=>k381 p22 hu p20 a1)
   let p24:=fun hu=>k155 p23 hu
   let p25:=nn (fun hu=>k23 p5 p24 hu)
   let p26:=nn (fun hu=>k404 p23 hu p3 p13 p8)
   let p27:=fun hu=>k221 p26 hu
   let p28:=fun hu=>k362 hu
   let p29:=nn (fun hu=>k76 p27 p28 hu)
   k204 p25 p29
  have k443:c 49 ≠ 2 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k442 hu a0 a1 a2)
   let p1:=fun hu=>k351 p0 hu
   let p2:=nn (fun hu=>k75 hu p1 a0)
   let p3:=fun hu=>k342 hu p2
   let p4:=fun hu=>k361 hu
   let p5:=fun hu=>k353 hu
   let p6:=fun hu=>k292 hu p0
   let p7:=nn (fun hu=>k41 p5 p6 hu)
   let p8:=fun hu=>k291 p7 hu
   k63 p3 p4 p8
  have k444:c 35 = 0 → c 2 ≠ 0 → c 46 ≠ 1 → c 38 ≠ 1 → c 31 ≠ 1 → c 16 ≠ 1 → c 13 ≠ 1 → c 11 ≠ 1 → c 18 ≠ 0 → c 42 ≠ 1 → c 23 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k325 a0 hu
   let p1:=nn (fun hu=>k70 p0 a2 hu)
   let p2:=fun hu=>k273 hu p1
   let p3:=nn (fun hu=>k36 hu a10 p2)
   let p4:=nn (fun hu=>k406 p3 a1 a4 a9 hu a11)
   let p5:=fun hu=>k127 p4 hu
   let p6:=nn (fun hu=>k26 hu a5 p5)
   let p7:=fun hu=>k214 p6 hu
   let p8:=fun hu=>k130 p4 hu
   let p9:=nn (fun hu=>k29 a8 hu p8)
   let p10:=fun hu=>k230 p9 hu
   let p11:=fun hu=>k197 hu a0
   let p12:=nn (fun hu=>k22 p11 a6 hu)
   let p13:=fun hu=>k175 hu p12
   let p14:=nn (fun hu=>k19 hu a7 p13)
   let p15:=fun hu=>k176 p14 hu
   let p16:=nn (fun hu=>k59 p15 a3 hu)
   let p17:=fun hu=>k338 p16 hu
   k72 p7 p10 p17
  have k445:c 32 = 1 → c 12 = 1 → c 23 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k186 a1 hu
   let p1:=fun hu=>k206 hu a0
   let p2:=fun hu=>k210 hu a4
   let p3:=nn (fun hu=>k25 hu p1 p2)
   let p4:=fun hu=>k101 hu p3
   let p5:=fun hu=>k314 a0 hu
   let p6:=fun hu=>k311 a0 hu
   let p7:=fun hu=>k308 hu a0
   let p8:=fun hu=>k212 hu a0
   let p9:=fun hu=>k195 hu a0
   let p10:=fun hu=>k438 hu a1 a3 a4
   let p11:=fun hu=>k124 hu a3
   let p12:=nn (fun hu=>k7 p10 hu p11)
   let p13:=fun hu=>k114 p12 hu
   let p14:=fun hu=>k439 hu a1 a3 a4
   let p15:=fun hu=>k333 hu a4
   let p16:=fun hu=>k444 hu p4 p5 p6 p7 p8 p9 p13 p14 p0 a2 p15
   let p17:=nn (fun hu=>k430 a0 hu p16 a3 a4)
   let p18:=fun hu=>k133 p17 hu
   let p19:=nn (fun hu=>k64 hu p0 p18)
   let p20:=fun hu=>k235 hu p19
   let p21:=fun hu=>k130 p17 hu
   let p22:=nn (fun hu=>k29 p14 hu p21)
   let p23:=fun hu=>k224 p22 hu
   let p24:=fun hu=>k183 a1 hu
   let p25:=nn (fun hu=>k53 p16 p24 hu)
   let p26:=fun hu=>k327 p25 hu
   let p27:=nn (fun hu=>k70 hu p5 p26)
   let p28:=fun hu=>k271 hu p27
   let p29:=nn (fun hu=>k36 p28 a2 hu)
   let p30:=fun hu=>k234 hu p29
   k31 p20 p23 p30
  have k446:c 12 = 1 → c 23 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=fun hu=>k438 hu a0 a2 a3
   let p2:=fun hu=>k124 hu a2
   let p3:=nn (fun hu=>k7 p1 hu p2)
   let p4:=fun hu=>k117 p3 hu
   let p5:=fun hu=>k324 hu a3
   let p6:=nn (fun hu=>k51 hu p4 p5)
   let p7:=fun hu=>k284 hu p6
   let p8:=fun hu=>k289 hu a2
   let p9:=nn (fun hu=>k39 p7 hu p8)
   let p10:=fun hu=>k282 p9 hu
   let p11:=fun hu=>k306 hu a3
   let p12:=nn (fun hu=>k43 hu p10 p11)
   let p13:=fun hu=>k301 p12 hu
   let p14:=fun hu=>k445 hu a0 a1 a2 a3
   let p15:=nn (fun hu=>k47 p13 p14 hu)
   let p16:=nn (fun hu=>k429 p15 hu a2 a3)
   let p17:=fun hu=>k133 p16 hu
   let p18:=nn (fun hu=>k64 hu p0 p17)
   let p19:=fun hu=>k235 hu p18
   let p20:=fun hu=>k439 hu a0 a2 a3
   let p21:=fun hu=>k130 p16 hu
   let p22:=nn (fun hu=>k29 p20 hu p21)
   let p23:=fun hu=>k224 p22 hu
   let p24:=nn (fun hu=>k31 p19 p23 hu)
   let p25:=fun hu=>k234 p24 hu
   let p26:=nn (fun hu=>k36 hu a1 p25)
   let p27:=fun hu=>k265 p26 hu
   let p28:=fun hu=>k333 hu a3
   let p29:=fun hu=>k378 hu p20 p23 p28
   let p30:=fun hu=>k106 hu p24
   let p31:=nn (fun hu=>k5 p29 hu p30)
   let p32:=fun hu=>k108 p31 hu
   let p33:=fun hu=>k309 hu p15
   k44 p27 p32 p33
  have k447:c 45 = 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k354 hu
   let p2:=fun hu=>k269 hu a0
   let p3:=fun hu=>k446 hu p2 a1 a2
   let p4:=fun hu=>k193 hu a1
   let p5:=nn (fun hu=>k21 hu p3 p4)
   let p6:=fun hu=>k188 p5 hu
   let p7:=fun hu=>k353 hu
   let p8:=fun hu=>k292 hu a0
   let p9:=nn (fun hu=>k41 p7 p8 hu)
   let p10:=fun hu=>k295 p9 hu
   let p11:=nn (fun hu=>k77 p6 hu p10)
   let p12:=fun hu=>k339 hu p11
   let p13:=nn (fun hu=>k61 p1 p12 hu)
   let p14:=fun hu=>k335 hu p13
   let p15:=fun hu=>k412 hu p14
   let p16:=nn (fun hu=>k443 hu a1 a2)
   let p17:=nn (fun hu=>k402 hu p11 p16)
   let p18:=fun hu=>k157 p17 hu
   let p19:=nn (fun hu=>k27 p15 p18 hu)
   let p20:=fun hu=>k222 p19 hu
   let p21:=nn (fun hu=>k76 hu p0 p20)
   let p22:=fun hu=>k203 hu p21
   let p23:=fun hu=>k155 p17 hu
   let p24:=fun hu=>k152 p17 hu
   let p25:=fun hu=>k172 hu p16
   let p26:=nn (fun hu=>k17 hu p24 p25)
   let p27:=fun hu=>k168 p26 hu
   let p28:=fun hu=>k348 a0 hu
   let p29:=nn (fun hu=>k71 p27 p28 hu)
   let p30:=fun hu=>k202 hu p29
   k23 p22 p23 p30
  have k448:c 12 = 0 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=fun hu=>k447 hu a1 a2
   let p2:=nn (fun hu=>k443 hu a1 a2)
   let p3:=fun hu=>k352 hu p2
   let p4:=nn (fun hu=>k68 hu p1 p3)
   let p5:=fun hu=>k268 hu p4
   let p6:=fun hu=>k182 a0 hu
   let p7:=fun hu=>k431 hu p5 p6 a1 a2
   let p8:=nn (fun hu=>k64 p0 hu p7)
   let p9:=fun hu=>k248 hu p8
   let p10:=fun hu=>k255 hu a1
   let p11:=nn (fun hu=>k34 hu p9 p10)
   let p12:=fun hu=>k139 hu p11
   let p13:=nn (fun hu=>k432 hu p8 a1 a2)
   let p14:=fun hu=>k130 p13 hu
   let p15:=fun hu=>k127 p13 hu
   let p16:=fun hu=>k236 hu p8
   let p17:=fun hu=>k434 hu p14 p15 p16 p5 p6 a1 a2
   let p18:=fun hu=>k250 p11 hu
   let p19:=fun hu=>k420 hu a1 a2
   let p20:=nn (fun hu=>k78 p18 hu p19)
   let p21:=fun hu=>k317 hu p20
   let p22:=nn (fun hu=>k47 p17 p21 hu)
   let p23:=fun hu=>k147 hu p22
   let p24:=nn (fun hu=>k12 p12 hu p23)
   let p25:=fun hu=>k143 p24 hu
   let p26:=fun hu=>k289 hu a1
   let p27:=nn (fun hu=>k39 hu p25 p26)
   let p28:=fun hu=>k284 p27 hu
   let p29:=fun hu=>k324 hu a2
   let p30:=nn (fun hu=>k51 p28 hu p29)
   let p31:=fun hu=>k117 hu p30
   let p32:=fun hu=>k124 hu a1
   let p33:=nn (fun hu=>k7 hu p31 p32)
   let p34:=fun hu=>k113 p33 hu
   let p35:=fun hu=>k320 p30 hu
   let p36:=fun hu=>k312 p22 hu
   let p37:=fun hu=>k333 hu a2
   let p38:=fun hu=>k435 hu p34 p35 p36 p37
   let p39:=nn (fun hu=>k29 hu p38 p14)
   let p40:=fun hu=>k226 p39 hu
   let p41:=nn (fun hu=>k55 p40 hu p37)
   let p42:=fun hu=>k111 hu p41
   let p43:=fun hu=>k223 p39 hu
   let p44:=nn (fun hu=>k31 p43 p16 hu)
   let p45:=fun hu=>k106 hu p44
   let p46:=nn (fun hu=>k5 hu p42 p45)
   let p47:=fun hu=>k107 p46 hu
   let p48:=fun hu=>k234 p44 hu
   let p49:=nn (fun hu=>k36 p5 hu p48)
   let p50:=fun hu=>k266 p49 hu
   let p51:=fun hu=>k309 hu p22
   k44 p47 p50 p51
  have k449:c 53 = 2 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k447 hu a0 a1
   let p1:=nn (fun hu=>k443 hu a0 a1)
   let p2:=fun hu=>k352 hu p1
   let p3:=nn (fun hu=>k68 hu p0 p2)
   let p4:=fun hu=>k347 p3 hu
   let p5:=fun hu=>k448 hu a0 a1
   let p6:=fun hu=>k193 hu a0
   let p7:=nn (fun hu=>k21 p5 hu p6)
   let p8:=fun hu=>k357 hu
   let p9:=fun hu=>k278 hu p1
   let p10:=nn (fun hu=>k37 hu p8 p9)
   let p11:=fun hu=>k274 p10 hu
   let p12:=fun hu=>k172 hu p1
   let p13:=fun hu=>k408 hu p4 p7 p11 p12
   let p14:=nn (fun hu=>k410 p4 p1 hu p7)
   let p15:=fun hu=>k96 hu p14
   let p16:=nn (fun hu=>k373 p7 p15 hu)
   let p17:=nn (fun hu=>k370 p16 p4 hu)
   let p18:=fun hu=>k24 hu p17
   let p19:=fun hu=>k262 p14 hu
   let p20:=fun hu=>k189 p7 hu
   let p21:=nn (fun hu=>k77 p19 p20 hu)
   let p22:=fun hu=>k421 hu p18 p21 p15
   let p23:=fun hu=>k156 hu p17
   k14 p13 p22 p23
  have k450:c 49 = 2 → c 45 ≠ 1 → c 12 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k352 hu a0
   let p1:=nn (fun hu=>k68 hu a1 p0)
   let p2:=fun hu=>k347 p1 hu
   let p3:=fun hu=>k357 hu
   let p4:=fun hu=>k278 hu a0
   let p5:=nn (fun hu=>k37 hu p3 p4)
   let p6:=fun hu=>k274 p5 hu
   let p7:=fun hu=>k172 hu a0
   let p8:=fun hu=>k408 hu p2 a2 p6 p7
   let p9:=nn (fun hu=>k410 p2 a0 hu a2)
   let p10:=fun hu=>k96 hu p9
   let p11:=nn (fun hu=>k373 a2 p10 hu)
   let p12:=nn (fun hu=>k370 p11 p2 hu)
   let p13:=fun hu=>k24 hu p12
   let p14:=fun hu=>k262 p9 hu
   let p15:=fun hu=>k189 a2 hu
   let p16:=nn (fun hu=>k77 p14 p15 hu)
   let p17:=fun hu=>k421 hu p13 p16 p10
   let p18:=fun hu=>k156 hu p12
   k14 p8 p17 p18
  have k451:c 45 ≠ 1 → c 12 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k450 hu a0 a1
   let p1:=fun hu=>k441 hu a1 p0
   let p2:=nn (fun hu=>k418 hu a0 p0 p1 a1)
   let p3:=fun hu=>k200 hu p2
   let p4:=fun hu=>k359 hu
   let p5:=fun hu=>k88 hu p2
   let p6:=fun hu=>k84 hu a1
   let p7:=nn (fun hu=>k2 p5 p6 hu)
   let p8:=fun hu=>k87 p7 hu
   let p9:=nn (fun hu=>k40 hu p4 p8)
   let p10:=fun hu=>k99 hu p9
   let p11:=fun hu=>k94 hu a1
   let p12:=nn (fun hu=>k4 p10 p11 hu)
   let p13:=fun hu=>k98 p12 hu
   let p14:=fun hu=>k392 hu p10 p13
   let p15:=nn (fun hu=>k35 p1 hu p13)
   let p16:=fun hu=>k257 p15 hu
   let p17:=nn (fun hu=>k50 p14 p16 hu)
   let p18:=fun hu=>k168 hu p2
   let p19:=fun hu=>k382 hu p18 p0
   let p20:=nn (fun hu=>k384 p17 p19 hu)
   let p21:=nn (fun hu=>k381 p20 hu p18 p0)
   let p22:=fun hu=>k155 p21 hu
   let p23:=nn (fun hu=>k23 p3 p22 hu)
   let p24:=nn (fun hu=>k404 p21 hu p1 p11 p6)
   let p25:=fun hu=>k221 p24 hu
   let p26:=fun hu=>k362 hu
   let p27:=nn (fun hu=>k76 p25 p26 hu)
   k204 p23 p27
  have k452:c 31 = 2 → c 2 ≠ 0 → c 32 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k309 a0 hu
   let p1:=nn (fun hu=>k47 hu a2 p0)
   let p2:=fun hu=>k205 hu p1
   let p3:=fun hu=>k109 hu a0
   let p4:=nn (fun hu=>k5 a1 hu p3)
   let p5:=fun hu=>k102 p4 hu
   k25 p2 p5 a3
  have k453:c 32 = 0 → c 4 ≠ 2 → c 26 ≠ 0 → c 21 ≠ 0 → c 42 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k145 hu a0
   let p1:=fun hu=>k301 hu a0
   let p2:=nn (fun hu=>k43 p1 hu a5)
   let p3:=fun hu=>k282 hu p2
   let p4:=nn (fun hu=>k39 a2 p3 hu)
   let p5:=fun hu=>k144 hu p4
   let p6:=nn (fun hu=>k12 p0 hu p5)
   let p7:=fun hu=>k140 p6 hu
   let p8:=nn (fun hu=>k34 a3 p7 hu)
   let p9:=fun hu=>k249 p8 hu
   let p10:=nn (fun hu=>k64 hu a4 p9)
   let p11:=fun hu=>k131 hu p10
   let p12:=fun hu=>k316 a0 hu
   let p13:=fun hu=>k252 p8 hu
   let p14:=nn (fun hu=>k78 p12 hu p13)
   let p15:=fun hu=>k135 hu p14
   k11 p11 p15 a1
  have k454:c 3 = 1 → c 11 ≠ 0 → c 38 ≠ 1 → c 48 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k114 a0 hu
   let p1:=nn (fun hu=>k19 a1 p0 hu)
   let p2:=fun hu=>k117 a0 hu
   let p3:=nn (fun hu=>k51 hu p2 a4)
   let p4:=fun hu=>k319 p3 hu
   k372 p1 a2 p4 a3
  have k455:c 38 ≠ 1 → c 38 ≠ 2 → c 13 ≠ 2 → c 48 ≠ 2 → c 3 ≠ 0 → c 35 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k59 hu a0 a1)
   let p1:=fun hu=>k176 hu p0
   let p2:=fun hu=>k454 hu p1 a0 a3 a6
   let p3:=nn (fun hu=>k7 a4 p2 hu)
   let p4:=fun hu=>k121 p3 hu
   let p5:=nn (fun hu=>k53 hu a5 p4)
   let p6:=fun hu=>k197 hu p5
   let p7:=fun hu=>k115 p3 hu
   let p8:=nn (fun hu=>k19 p1 hu p7)
   let p9:=fun hu=>k174 p8 hu
   k22 p6 p9 a2
  have k456:c 18 = 2 → c 32 ≠ 1 → c 12 = 1 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k192 a2 hu
   let p1:=fun hu=>k449 hu a3
   let p2:=nn (fun hu=>k79 hu p0 p1)
   let p3:=fun hu=>k253 hu p2
   let p4:=fun hu=>k130 hu a0
   let p5:=fun hu=>k287 hu p2
   let p6:=fun hu=>k186 a2 hu
   let p7:=fun hu=>k306 hu a3
   let p8:=fun hu=>k453 hu p4 p5 p3 p6 p7
   let p9:=nn (fun hu=>k47 p8 a1 hu)
   let p10:=fun hu=>k312 p9 hu
   let p11:=fun hu=>k196 hu p9
   let p12:=fun hu=>k231 a0 hu
   let p13:=fun hu=>k122 hu p2
   let p14:=fun hu=>k183 a2 hu
   let p15:=fun hu=>k324 hu a3
   let p16:=nn (fun hu=>k455 hu p10 p11 p12 p13 p14 p15)
   let p17:=fun hu=>k337 p16 hu
   let p18:=nn (fun hu=>k72 hu p17 p12)
   let p19:=fun hu=>k214 hu p18
   let p20:=fun hu=>k213 hu p9
   let p21:=nn (fun hu=>k26 p19 hu p20)
   let p22:=fun hu=>k126 hu p21
   let p23:=nn (fun hu=>k11 hu p22 p4)
   let p24:=fun hu=>k134 p23 hu
   let p25:=fun hu=>k318 p9 hu
   let p26:=nn (fun hu=>k78 p24 hu p25)
   let p27:=fun hu=>k251 hu p26
   let p28:=fun hu=>k131 p23 hu
   let p29:=nn (fun hu=>k64 p28 p6 hu)
   let p30:=fun hu=>k249 hu p29
   k34 p3 p27 p30
  have k457:c 23 = 0 → c 31 ≠ 2 → c 2 ≠ 0 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=nn (fun hu=>k44 p0 hu a1)
   let p2:=fun hu=>k108 hu p1
   let p3:=fun hu=>k232 hu a0
   let p4:=nn (fun hu=>k31 p3 a3 hu)
   let p5:=fun hu=>k106 hu p4
   k5 a2 p2 p5
  have k458:c 18 ≠ 0 → c 32 ≠ 1 → c 12 = 1 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k456 hu a1 a2 a3
   let p1:=nn (fun hu=>k29 a0 hu p0)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k224 p1 hu
   let p4:=fun hu=>k333 hu a3
   let p5:=fun hu=>k378 hu a0 p3 p4
   let p6:=fun hu=>k210 hu a3
   let p7:=fun hu=>k452 hu p5 a1 p6
   let p8:=fun hu=>k457 hu p7 p5 p3
   let p9:=nn (fun hu=>k451 hu a2)
   let p10:=fun hu=>k269 hu p9
   let p11:=nn (fun hu=>k36 p8 p10 hu)
   let p12:=fun hu=>k234 hu p11
   let p13:=nn (fun hu=>k31 hu p3 p12)
   let p14:=fun hu=>k235 p13 hu
   let p15:=fun hu=>k186 a2 hu
   let p16:=nn (fun hu=>k64 p14 p15 hu)
   let p17:=fun hu=>k133 hu p16
   let p18:=nn (fun hu=>k11 hu p2 p17)
   let p19:=fun hu=>k134 p18 hu
   let p20:=fun hu=>k192 a2 hu
   let p21:=fun hu=>k449 hu a3
   let p22:=nn (fun hu=>k79 hu p20 p21)
   let p23:=fun hu=>k253 hu p22
   let p24:=fun hu=>k249 hu p16
   let p25:=nn (fun hu=>k34 p23 hu p24)
   let p26:=fun hu=>k251 p25 hu
   let p27:=fun hu=>k287 hu p22
   let p28:=fun hu=>k306 hu a3
   let p29:=fun hu=>k453 hu p17 p27 p23 p15 p28
   let p30:=nn (fun hu=>k47 p29 a1 hu)
   let p31:=fun hu=>k318 p30 hu
   k78 p19 p26 p31
  have k459:c 48 ≠ 2 → c 32 = 2 → c 48 ≠ 0 → c 3 ≠ 0 → c 35 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k72 a2 hu a0)
   let p1:=fun hu=>k337 hu p0
   let p2:=fun hu=>k312 a1 hu
   let p3:=fun hu=>k196 hu a1
   k455 p1 p2 p3 a0 a3 a4 a5
  have k460:c 32 = 2 → c 44 ≠ 1 → c 48 ≠ 0 → c 3 ≠ 0 → c 35 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k459 hu a0 a2 a3 a4 a5)
   let p1:=fun hu=>k346 hu p0
   let p2:=nn (fun hu=>k66 hu a1 p1)
   let p3:=fun hu=>k319 hu p2
   let p4:=nn (fun hu=>k51 p3 hu a5)
   let p5:=fun hu=>k117 hu p4
   let p6:=nn (fun hu=>k7 a3 p5 hu)
   let p7:=fun hu=>k121 p6 hu
   let p8:=nn (fun hu=>k53 hu a4 p7)
   let p9:=fun hu=>k197 hu p8
   let p10:=fun hu=>k179 hu p2
   let p11:=fun hu=>k115 p6 hu
   let p12:=nn (fun hu=>k19 p10 hu p11)
   let p13:=fun hu=>k174 p12 hu
   let p14:=fun hu=>k196 hu a0
   k22 p9 p13 p14
  have k461:c 32 ≠ 1 → c 12 = 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k192 a1 hu
   let p1:=fun hu=>k449 hu a2
   let p2:=nn (fun hu=>k79 hu p0 p1)
   let p3:=fun hu=>k122 hu p2
   let p4:=nn (fun hu=>k458 hu a0 a1 a2)
   let p5:=fun hu=>k226 p4 hu
   let p6:=fun hu=>k333 hu a2
   let p7:=nn (fun hu=>k55 p5 hu p6)
   let p8:=fun hu=>k329 p7 hu
   let p9:=fun hu=>k229 p4 hu
   let p10:=fun hu=>k183 a1 hu
   let p11:=fun hu=>k324 hu a2
   let p12:=fun hu=>k460 hu p8 p9 p3 p10 p11
   let p13:=nn (fun hu=>k47 hu a0 p12)
   let p14:=fun hu=>k211 hu p13
   let p15:=fun hu=>k287 hu p2
   let p16:=fun hu=>k253 hu p2
   let p17:=fun hu=>k186 a1 hu
   let p18:=fun hu=>k306 hu a2
   let p19:=nn (fun hu=>k453 p13 hu p15 p16 p17 p18)
   let p20:=fun hu=>k127 p19 hu
   let p21:=nn (fun hu=>k26 p14 hu p20)
   let p22:=fun hu=>k215 p21 hu
   let p23:=nn (fun hu=>k72 p9 p22 hu)
   let p24:=fun hu=>k346 hu p23
   let p25:=nn (fun hu=>k66 hu p8 p24)
   let p26:=fun hu=>k319 hu p25
   let p27:=nn (fun hu=>k51 p26 hu p11)
   let p28:=fun hu=>k117 hu p27
   let p29:=fun hu=>k179 hu p25
   let p30:=fun hu=>k310 p13 hu
   let p31:=fun hu=>k338 hu p23
   let p32:=nn (fun hu=>k59 p30 hu p31)
   let p33:=fun hu=>k177 hu p32
   let p34:=nn (fun hu=>k19 p29 p33 hu)
   let p35:=fun hu=>k115 hu p34
   k7 p3 p28 p35
  have k462:c 36 = 1 → c 2 ≠ 0 → c 46 ≠ 1 → c 31 ≠ 1 → c 13 ≠ 1 → c 23 ≠ 1 → c 3 ≠ 0 → c 35 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k111 hu a0
   let p1:=nn (fun hu=>k5 a1 p0 hu)
   let p2:=fun hu=>k109 p1 hu
   let p3:=nn (fun hu=>k44 hu a3 p2)
   let p4:=fun hu=>k265 hu p3
   let p5:=nn (fun hu=>k36 p4 a5 hu)
   let p6:=fun hu=>k273 p5 hu
   let p7:=nn (fun hu=>k70 hu a2 p6)
   let p8:=fun hu=>k325 hu p7
   let p9:=nn (fun hu=>k53 p8 a7 hu)
   let p10:=fun hu=>k121 hu p9
   let p11:=nn (fun hu=>k7 a6 hu p10)
   let p12:=fun hu=>k117 p11 hu
   let p13:=nn (fun hu=>k51 hu p12 a8)
   let p14:=fun hu=>k319 p13 hu
   let p15:=fun hu=>k329 a0 hu
   let p16:=fun hu=>k199 hu p9
   let p17:=nn (fun hu=>k22 hu a4 p16)
   let p18:=fun hu=>k173 hu p17
   let p19:=fun hu=>k114 p11 hu
   let p20:=nn (fun hu=>k19 p18 p19 hu)
   let p21:=fun hu=>k181 p20 hu
   k66 p14 p15 p21
  have k463:c 3 = 1 → c 12 = 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k461 hu a1 a2)
   let p1:=fun hu=>k206 hu p0
   let p2:=fun hu=>k210 hu a2
   let p3:=nn (fun hu=>k25 hu p1 p2)
   let p4:=fun hu=>k101 hu p3
   let p5:=fun hu=>k314 p0 hu
   let p6:=fun hu=>k308 hu p0
   let p7:=fun hu=>k195 hu p0
   let p8:=nn (fun hu=>k451 hu a1)
   let p9:=fun hu=>k269 hu p8
   let p10:=fun hu=>k8 hu a0
   let p11:=fun hu=>k120 a0 hu
   let p12:=fun hu=>k324 hu a2
   let p13:=fun hu=>k462 hu p4 p5 p6 p7 p9 p10 p11 p12
   let p14:=fun hu=>k333 hu a2
   let p15:=nn (fun hu=>k55 hu p13 p14)
   let p16:=fun hu=>k226 hu p15
   let p17:=fun hu=>k311 p0 hu
   let p18:=fun hu=>k212 hu p0
   let p19:=fun hu=>k114 a0 hu
   let p20:=fun hu=>k186 a1 hu
   let p21:=fun hu=>k444 hu p4 p5 p17 p6 p18 p7 p19 p16 p20 p9 p14
   let p22:=nn (fun hu=>k53 p21 p11 hu)
   let p23:=fun hu=>k199 hu p22
   let p24:=nn (fun hu=>k22 hu p7 p23)
   let p25:=fun hu=>k173 hu p24
   let p26:=nn (fun hu=>k454 a0 p25 p17 hu p12)
   let p27:=fun hu=>k231 hu p26
   let p28:=nn (fun hu=>k29 p16 hu p27)
   let p29:=fun hu=>k224 p28 hu
   let p30:=fun hu=>k327 p22 hu
   let p31:=nn (fun hu=>k70 hu p5 p30)
   let p32:=fun hu=>k271 hu p31
   let p33:=nn (fun hu=>k36 p32 p9 hu)
   let p34:=fun hu=>k234 hu p33
   let p35:=nn (fun hu=>k31 hu p29 p34)
   let p36:=fun hu=>k235 p35 hu
   let p37:=fun hu=>k216 hu p26
   let p38:=nn (fun hu=>k26 hu p18 p37)
   let p39:=fun hu=>k125 hu p38
   let p40:=fun hu=>k129 hu p28
   let p41:=nn (fun hu=>k11 p39 p40 hu)
   let p42:=fun hu=>k133 p41 hu
   k64 p36 p20 p42
  have k464:c 12 = 1 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k461 hu a0 a1)
   let p1:=fun hu=>k212 hu p0
   let p2:=nn (fun hu=>k451 hu a0)
   let p3:=fun hu=>k269 hu p2
   let p4:=fun hu=>k183 a0 hu
   let p5:=fun hu=>k192 a0 hu
   let p6:=fun hu=>k449 hu a1
   let p7:=nn (fun hu=>k79 hu p5 p6)
   let p8:=fun hu=>k122 hu p7
   let p9:=fun hu=>k463 hu a0 a1
   let p10:=nn (fun hu=>k7 p8 p9 hu)
   let p11:=fun hu=>k121 p10 hu
   let p12:=nn (fun hu=>k53 hu p4 p11)
   let p13:=fun hu=>k325 p12 hu
   let p14:=fun hu=>k314 p0 hu
   let p15:=nn (fun hu=>k70 p13 p14 hu)
   let p16:=fun hu=>k273 hu p15
   let p17:=nn (fun hu=>k36 hu p3 p16)
   let p18:=fun hu=>k206 hu p0
   let p19:=fun hu=>k210 hu a1
   let p20:=nn (fun hu=>k25 hu p18 p19)
   let p21:=fun hu=>k101 hu p20
   let p22:=fun hu=>k308 hu p0
   let p23:=fun hu=>k186 a0 hu
   let p24:=fun hu=>k333 hu a1
   let p25:=nn (fun hu=>k406 p17 p21 p22 p23 hu p24)
   let p26:=fun hu=>k127 p25 hu
   let p27:=nn (fun hu=>k26 hu p1 p26)
   let p28:=fun hu=>k214 p27 hu
   let p29:=fun hu=>k195 hu p0
   let p30:=fun hu=>k324 hu a1
   let p31:=fun hu=>k462 hu p21 p14 p22 p29 p3 p8 p4 p30
   let p32:=nn (fun hu=>k55 hu p31 p24)
   let p33:=fun hu=>k226 hu p32
   let p34:=fun hu=>k130 p25 hu
   let p35:=nn (fun hu=>k29 p33 hu p34)
   let p36:=fun hu=>k230 p35 hu
   let p37:=fun hu=>k328 p32 hu
   let p38:=fun hu=>k311 p0 hu
   let p39:=nn (fun hu=>k444 p12 p21 p14 p38 p22 p1 p29 hu p33 p23 p3 p24)
   let p40:=fun hu=>k180 p39 hu
   let p41:=nn (fun hu=>k66 p37 p40 hu)
   let p42:=fun hu=>k346 p41 hu
   k72 p28 p36 p42
  have k465:c 31 ≠ 1 → c 23 = 0 → c 2 ≠ 0 → c 44 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k265 a1 hu
   let p1:=nn (fun hu=>k44 p0 a0 hu)
   let p2:=fun hu=>k210 hu a4
   let p3:=nn (fun hu=>k452 p1 a2 hu p2)
   let p4:=fun hu=>k302 hu p3
   let p5:=fun hu=>k306 hu a4
   let p6:=nn (fun hu=>k43 hu p4 p5)
   let p7:=fun hu=>k281 hu p6
   let p8:=fun hu=>k109 hu p1
   let p9:=nn (fun hu=>k5 a2 hu p8)
   let p10:=fun hu=>k111 p9 hu
   let p11:=fun hu=>k333 hu a4
   let p12:=nn (fun hu=>k55 hu p10 p11)
   let p13:=fun hu=>k226 hu p12
   let p14:=fun hu=>k232 hu a1
   let p15:=fun hu=>k105 p9 hu
   let p16:=nn (fun hu=>k31 p14 p15 hu)
   let p17:=fun hu=>k225 hu p16
   let p18:=nn (fun hu=>k29 p13 hu p17)
   let p19:=fun hu=>k230 p18 hu
   let p20:=fun hu=>k328 p12 hu
   let p21:=nn (fun hu=>k66 p20 a3 hu)
   let p22:=fun hu=>k346 p21 hu
   let p23:=nn (fun hu=>k72 hu p19 p22)
   let p24:=fun hu=>k214 hu p23
   let p25:=fun hu=>k212 hu p3
   let p26:=nn (fun hu=>k26 p24 p25 hu)
   let p27:=fun hu=>k127 hu p26
   let p28:=nn (fun hu=>k406 a1 a2 a0 hu p27 p11)
   let p29:=fun hu=>k248 hu p28
   let p30:=fun hu=>k129 hu p18
   let p31:=nn (fun hu=>k11 hu p30 p27)
   let p32:=fun hu=>k134 p31 hu
   let p33:=fun hu=>k317 p3 hu
   let p34:=nn (fun hu=>k78 p32 p33 hu)
   let p35:=fun hu=>k252 hu p34
   let p36:=nn (fun hu=>k34 hu p29 p35)
   let p37:=fun hu=>k253 p36 hu
   let p38:=fun hu=>k449 hu a4
   let p39:=nn (fun hu=>k79 p37 hu p38)
   let p40:=fun hu=>k288 hu p39
   let p41:=fun hu=>k139 hu p36
   let p42:=fun hu=>k146 hu p3
   let p43:=nn (fun hu=>k12 p41 p42 hu)
   let p44:=fun hu=>k144 p43 hu
   k39 p7 p40 p44
  have k466:c 4 ≠ 2 → c 21 ≠ 0 → c 4 ≠ 0 → c 42 ≠ 1 → c 32 = 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k316 a4 hu
   let p1:=nn (fun hu=>k11 a2 hu a0)
   let p2:=fun hu=>k135 p1 hu
   let p3:=nn (fun hu=>k78 p0 p2 hu)
   let p4:=fun hu=>k252 hu p3
   let p5:=nn (fun hu=>k34 a1 hu p4)
   let p6:=fun hu=>k306 hu a5
   let p7:=nn (fun hu=>k453 a4 a0 hu a1 a3 p6)
   let p8:=fun hu=>k287 p7 hu
   let p9:=fun hu=>k449 hu a5
   let p10:=nn (fun hu=>k79 p8 hu p9)
   k254 p5 p10
  have k467:c 23 = 0 → c 2 ≠ 0 → c 35 = 0 → c 11 = 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k180 a3 hu
   let p1:=nn (fun hu=>k465 hu a0 a1 p0 a4)
   let p2:=fun hu=>k46 p1 hu
   let p3:=nn (fun hu=>k457 a0 p2 a1 hu)
   let p4:=fun hu=>k224 hu p3
   let p5:=fun hu=>k236 p3 hu
   let p6:=fun hu=>k182 hu a2
   let p7:=fun hu=>k464 hu a4
   let p8:=nn (fun hu=>k21 p6 p7 hu)
   let p9:=fun hu=>k187 p8 hu
   let p10:=nn (fun hu=>k64 hu p5 p9)
   let p11:=fun hu=>k247 hu p10
   let p12:=fun hu=>k131 hu p10
   let p13:=fun hu=>k308 p1 hu
   let p14:=fun hu=>k197 hu a2
   let p15:=fun hu=>k174 a3 hu
   let p16:=nn (fun hu=>k22 p14 p15 hu)
   let p17:=fun hu=>k196 p16 hu
   let p18:=nn (fun hu=>k47 hu p13 p17)
   let p19:=nn (fun hu=>k466 hu p11 p12 p5 p18 a4)
   let p20:=fun hu=>k130 p19 hu
   let p21:=nn (fun hu=>k29 hu p4 p20)
   let p22:=fun hu=>k229 p21 hu
   let p23:=fun hu=>k211 hu p18
   let p24:=fun hu=>k127 p19 hu
   let p25:=nn (fun hu=>k26 p23 hu p24)
   let p26:=fun hu=>k215 p25 hu
   let p27:=fun hu=>k310 p18 hu
   let p28:=fun hu=>k177 a3 hu
   let p29:=nn (fun hu=>k59 p27 p28 hu)
   let p30:=fun hu=>k338 p29 hu
   k72 p22 p26 p30
  have k468:c 42 ≠ 1 → c 48 ≠ 2 → c 32 = 0 → c 19 ≠ 2 → c 42 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k64 hu a0 a4)
   let p1:=fun hu=>k235 hu p0
   let p2:=nn (fun hu=>k31 p1 hu a3)
   let p3:=fun hu=>k224 hu p2
   let p4:=fun hu=>k247 hu p0
   let p5:=fun hu=>k131 hu p0
   let p6:=nn (fun hu=>k466 hu p4 p5 a0 a2 a5)
   let p7:=fun hu=>k130 p6 hu
   let p8:=nn (fun hu=>k29 hu p3 p7)
   let p9:=fun hu=>k229 p8 hu
   let p10:=fun hu=>k211 hu a2
   let p11:=fun hu=>k127 p6 hu
   let p12:=nn (fun hu=>k26 p10 hu p11)
   let p13:=fun hu=>k215 p12 hu
   k72 p9 p13 a1
  have k469:c 22 ≠ 2 → c 33 ≠ 0 → c 22 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k371 hu a1 a0
   let p1:=nn (fun hu=>k35 a2 hu a0)
   let p2:=fun hu=>k97 hu p1
   k4 p0 p2 a3
  have k470:c 10 = 1 → c 49 = 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 hu
   let p1:=fun hu=>k357 hu
   let p2:=fun hu=>k278 hu a1
   let p3:=nn (fun hu=>k37 hu p1 p2)
   let p4:=fun hu=>k274 p3 hu
   let p5:=fun hu=>k166 a0 hu
   let p6:=nn (fun hu=>k62 p4 p5 hu)
   let p7:=fun hu=>k299 hu p6
   let p8:=nn (fun hu=>k42 hu p0 p7)
   let p9:=fun hu=>k296 p8 hu
   let p10:=fun hu=>k152 hu a0
   let p11:=fun hu=>k402 p10 hu a1
   let p12:=fun hu=>k190 a2 hu
   let p13:=nn (fun hu=>k77 hu p11 p12)
   let p14:=fun hu=>k262 hu p13
   let p15:=fun hu=>k95 hu a2
   let p16:=nn (fun hu=>k469 hu p9 p14 p15)
   let p17:=fun hu=>k258 p16 hu
   let p18:=nn (fun hu=>k50 p9 hu p17)
   let p19:=fun hu=>k239 hu p18
   let p20:=fun hu=>k246 hu p6
   let p21:=nn (fun hu=>k33 hu p19 p20)
   let p22:=fun hu=>k261 p16 hu
   let p23:=fun hu=>k412 hu p22
   let p24:=fun hu=>k400 hu p20 p10 p23
   let p25:=nn (fun hu=>k57 hu p24 p22)
   k241 p21 p25
  have k471:c 8 ≠ 1 → c 20 ≠ 1 → c 37 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k412 hu a2
   let p1:=nn (fun hu=>k14 a3 a0 hu)
   let p2:=fun hu=>k158 p1 hu
   let p3:=nn (fun hu=>k27 p0 hu p2)
   let p4:=fun hu=>k369 hu a3 a1 p2
   let p5:=nn (fun hu=>k57 p4 hu a2)
   k219 p3 p5
  have k472:c 33 ≠ 0 → c 22 ≠ 0 → c 14 ≠ 2 → c 8 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k469 hu a0 a1 a4)
   let p1:=fun hu=>k258 p0 hu
   let p2:=nn (fun hu=>k50 a0 hu p1)
   let p3:=fun hu=>k239 hu p2
   let p4:=fun hu=>k261 p0 hu
   let p5:=nn (fun hu=>k471 hu p3 p4 a3)
   let p6:=fun hu=>k155 p5 hu
   let p7:=nn (fun hu=>k23 hu p6 a2)
   let p8:=fun hu=>k203 p7 hu
   let p9:=fun hu=>k362 hu
   let p10:=fun hu=>k412 hu p4
   let p11:=fun hu=>k157 p5 hu
   let p12:=nn (fun hu=>k27 p10 p11 hu)
   let p13:=fun hu=>k222 p12 hu
   k76 p8 p9 p13
  have k473:c 33 = 0 → c 14 ≠ 2 → c 8 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 hu a0
   let p1:=fun hu=>k415 hu a0 a3
   let p2:=nn (fun hu=>k14 a2 hu p1)
   let p3:=fun hu=>k160 p2 hu
   let p4:=nn (fun hu=>k33 p0 p3 hu)
   let p5:=fun hu=>k243 p4 hu
   let p6:=fun hu=>k412 hu p5
   let p7:=fun hu=>k157 p2 hu
   let p8:=nn (fun hu=>k27 p6 p7 hu)
   let p9:=fun hu=>k155 p2 hu
   let p10:=nn (fun hu=>k23 hu p9 a1)
   let p11:=fun hu=>k203 p10 hu
   let p12:=fun hu=>k362 hu
   let p13:=nn (fun hu=>k76 p11 p12 hu)
   k222 p8 p13
  have k474:c 45 = 1 → c 12 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k353 hu
   let p2:=fun hu=>k292 hu a0
   let p3:=nn (fun hu=>k41 p1 p2 hu)
   let p4:=fun hu=>k291 p3 hu
   let p5:=nn (fun hu=>k63 hu p0 p4)
   let p6:=fun hu=>k342 p5 hu
   let p7:=fun hu=>k351 a0 hu
   let p8:=nn (fun hu=>k75 p6 p7 hu)
   let p9:=fun hu=>k470 hu p8 a1
   let p10:=fun hu=>k172 hu p8
   let p11:=nn (fun hu=>k17 hu p9 p10)
   let p12:=fun hu=>k168 p11 hu
   let p13:=fun hu=>k348 a0 hu
   let p14:=nn (fun hu=>k71 p12 p13 hu)
   let p15:=fun hu=>k202 hu p14
   let p16:=fun hu=>k151 hu p11
   let p17:=fun hu=>k473 hu p15 p16 p9
   let p18:=fun hu=>k95 hu a1
   let p19:=nn (fun hu=>k472 p17 hu p15 p16 p18)
   let p20:=fun hu=>k262 p19 hu
   let p21:=fun hu=>k190 a1 hu
   let p22:=nn (fun hu=>k77 p20 hu p21)
   let p23:=nn (fun hu=>k402 hu p22 p8)
   let p24:=fun hu=>k155 p23 hu
   let p25:=nn (fun hu=>k23 hu p24 p15)
   let p26:=fun hu=>k203 p25 hu
   let p27:=fun hu=>k362 hu
   let p28:=fun hu=>k354 hu
   let p29:=fun hu=>k339 hu p22
   let p30:=nn (fun hu=>k61 p28 p29 hu)
   let p31:=fun hu=>k335 hu p30
   let p32:=fun hu=>k412 hu p31
   let p33:=fun hu=>k157 p23 hu
   let p34:=nn (fun hu=>k27 p32 p33 hu)
   let p35:=fun hu=>k222 p34 hu
   k76 p26 p27 p35
  have k475:c 14 = 2 → c 47 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k149 hu a0
   let p2:=nn (fun hu=>k13 hu p0 p1)
   let p3:=fun hu=>k81 hu p2
   let p4:=fun hu=>k202 a0 hu
   let p5:=nn (fun hu=>k71 a1 hu p4)
   let p6:=fun hu=>k89 hu p5
   k2 p3 p6 a2
  have k476:c 8 = 1 → c 14 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=fun hu=>k155 a0 hu
   let p2:=nn (fun hu=>k23 hu p1 a1)
   let p3:=fun hu=>k203 p2 hu
   let p4:=fun hu=>k362 hu
   let p5:=nn (fun hu=>k76 p3 p4 hu)
   let p6:=fun hu=>k222 hu p5
   let p7:=nn (fun hu=>k27 hu p0 p6)
   let p8:=fun hu=>k217 p7 hu
   let p9:=fun hu=>k358 hu
   let p10:=nn (fun hu=>k38 p8 p9 hu)
   let p11:=fun hu=>k354 hu
   let p12:=fun hu=>k15 hu a0
   let p13:=fun hu=>k152 a0 hu
   let p14:=fun hu=>k473 hu a1 p12 p13
   let p15:=fun hu=>k95 hu a2
   let p16:=nn (fun hu=>k472 p14 hu a1 p12 p15)
   let p17:=fun hu=>k262 p16 hu
   let p18:=fun hu=>k190 a2 hu
   let p19:=nn (fun hu=>k77 p17 hu p18)
   let p20:=fun hu=>k339 hu p19
   let p21:=nn (fun hu=>k61 p11 p20 hu)
   k279 p10 p21
  have k477:c 37 = 2 → c 8 ≠ 0 → c 45 = 0 → c 12 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 a2 hu
   let p1:=fun hu=>k261 hu a0
   let p2:=fun hu=>k354 hu
   let p3:=fun hu=>k335 a0 hu
   let p4:=nn (fun hu=>k61 p2 hu p3)
   let p5:=fun hu=>k339 p4 hu
   let p6:=fun hu=>k190 a3 hu
   let p7:=nn (fun hu=>k77 hu p5 p6)
   let p8:=fun hu=>k262 hu p7
   let p9:=fun hu=>k95 hu a3
   let p10:=nn (fun hu=>k469 p1 hu p8 p9)
   let p11:=fun hu=>k85 hu a3
   let p12:=fun hu=>k475 hu p0 p11
   let p13:=nn (fun hu=>k473 p10 p12 a1 hu)
   let p14:=fun hu=>k169 p13 hu
   let p15:=fun hu=>k18 hu p13
   let p16:=fun hu=>k220 hu a0
   let p17:=fun hu=>k58 hu a0
   let p18:=fun hu=>k368 p10 hu p16 p17
   let p19:=fun hu=>k69 a2 hu
   let p20:=fun hu=>k386 hu p15 p18 p19
   k71 p0 p14 p20
  have k478:c 8 ≠ 0 → c 45 = 0 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k347 a1 hu
   let p1:=fun hu=>k477 hu a0 a1 a2
   let p2:=fun hu=>k412 hu p1
   let p3:=fun hu=>k85 hu a2
   let p4:=fun hu=>k475 hu p0 p3
   let p5:=fun hu=>k476 hu p4 a2
   let p6:=nn (fun hu=>k14 a0 p5 hu)
   let p7:=fun hu=>k158 p6 hu
   let p8:=nn (fun hu=>k27 p2 hu p7)
   let p9:=fun hu=>k219 p8 hu
   let p10:=nn (fun hu=>k57 hu p9 p1)
   let p11:=fun hu=>k259 hu p10
   let p12:=fun hu=>k95 hu a2
   let p13:=nn (fun hu=>k472 hu p11 p4 a0 p12)
   let p14:=nn (fun hu=>k473 p13 p4 a0 hu)
   let p15:=fun hu=>k169 p14 hu
   let p16:=fun hu=>k18 hu p14
   let p17:=fun hu=>k368 p13 hu p7 p9
   let p18:=fun hu=>k69 a1 hu
   let p19:=fun hu=>k386 hu p16 p17 p18
   k71 p0 p15 p19
  have k479:c 45 = 0 → c 12 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k478 hu a0 a1)
   let p1:=fun hu=>k151 p0 hu
   let p2:=fun hu=>k347 a0 hu
   let p3:=fun hu=>k85 hu a1
   let p4:=fun hu=>k475 hu p2 p3
   let p5:=fun hu=>k69 a0 hu
   let p6:=nn (fun hu=>k413 p0 p4 p2 p5 hu)
   let p7:=fun hu=>k470 hu p6 a1
   let p8:=nn (fun hu=>k17 p1 p7 hu)
   k172 p8 p6
  have k480:c 32 ≠ 1 → c 31 ≠ 1 → c 2 ≠ 0 → c 32 ≠ 2 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k47 hu a0 a3)
   let p1:=fun hu=>k307 hu p0
   let p2:=fun hu=>k452 hu a2 a0 a4
   k44 p1 a1 p2
  have k481:c 18 = 1 → c 48 ≠ 0 → c 11 = 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k20 hu a2
   let p1:=fun hu=>k180 a2 hu
   let p2:=nn (fun hu=>k435 a0 p0 p1 hu a3)
   let p3:=fun hu=>k230 a0 hu
   let p4:=nn (fun hu=>k72 a1 p3 hu)
   k338 p2 p4
  have k482:c 18 = 0 → c 19 ≠ 1 → c 2 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k226 a0 hu
   let p1:=nn (fun hu=>k55 p0 hu a3)
   let p2:=fun hu=>k111 hu p1
   let p3:=fun hu=>k223 a0 hu
   let p4:=nn (fun hu=>k31 p3 a1 hu)
   let p5:=fun hu=>k106 hu p4
   k5 a2 p2 p5
  have k483:c 21 = 0 → c 26 ≠ 0 → c 6 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 a0 hu
   let p1:=nn (fun hu=>k79 p0 hu a3)
   let p2:=fun hu=>k288 hu p1
   let p3:=fun hu=>k139 hu a0
   let p4:=nn (fun hu=>k12 p3 a2 hu)
   let p5:=fun hu=>k144 p4 hu
   k39 a1 p2 p5
  have k484:c 4 = 2 → c 18 ≠ 0 → c 16 ≠ 1 → c 11 = 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k29 a1 hu p0)
   let p2:=fun hu=>k127 a0 hu
   let p3:=nn (fun hu=>k26 hu a2 p2)
   let p4:=fun hu=>k214 p3 hu
   k481 p1 p4 a3 a4
  have k485:c 4 = 0 → c 21 ≠ 0 → c 52 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k131 a0 hu
   let p1:=nn (fun hu=>k64 p0 hu a3)
   let p2:=fun hu=>k248 hu p1
   let p3:=fun hu=>k134 a0 hu
   let p4:=nn (fun hu=>k78 p3 a2 hu)
   let p5:=fun hu=>k252 hu p4
   k34 a1 p2 p5
  have k486:c 2 ≠ 0 → c 35 = 0 → c 11 = 1 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k467 hu a0 a1 a2 a3
   let p1:=fun hu=>k182 hu a1
   let p2:=fun hu=>k464 hu a3
   let p3:=nn (fun hu=>k21 p1 p2 hu)
   let p4:=fun hu=>k479 hu p3
   let p5:=fun hu=>k474 hu p3
   let p6:=nn (fun hu=>k68 p4 p5 hu)
   let p7:=fun hu=>k270 hu p6
   let p8:=nn (fun hu=>k36 p0 hu p7)
   let p9:=fun hu=>k233 hu p8
   let p10:=fun hu=>k333 hu a3
   let p11:=fun hu=>k482 hu p9 a0 p10
   let p12:=fun hu=>k266 p8 hu
   let p13:=fun hu=>k197 hu a1
   let p14:=fun hu=>k174 a2 hu
   let p15:=nn (fun hu=>k22 p13 p14 hu)
   let p16:=fun hu=>k196 p15 hu
   let p17:=fun hu=>k210 hu a3
   let p18:=nn (fun hu=>k480 hu p12 a0 p16 p17)
   let p19:=fun hu=>k302 hu p18
   let p20:=fun hu=>k306 hu a3
   let p21:=nn (fun hu=>k43 hu p19 p20)
   let p22:=fun hu=>k281 hu p21
   let p23:=fun hu=>k146 hu p18
   let p24:=fun hu=>k449 hu a3
   let p25:=fun hu=>k483 hu p22 p23 p24
   let p26:=fun hu=>k317 p18 hu
   let p27:=fun hu=>k187 p3 hu
   let p28:=fun hu=>k485 hu p25 p26 p27
   let p29:=fun hu=>k212 hu p18
   let p30:=fun hu=>k484 hu p11 p29 a2 p10
   let p31:=nn (fun hu=>k11 p28 hu p30)
   let p32:=fun hu=>k132 p31 hu
   let p33:=fun hu=>k407 hu p11 p32 p30
   let p34:=nn (fun hu=>k31 hu p9 p33)
   let p35:=nn (fun hu=>k64 hu p32 p27)
   k235 p34 p35
  have k487:c 4 ≠ 2 → c 32 = 0 → c 31 ≠ 0 → c 2 ≠ 1 → c 23 ≠ 2 → c 42 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k333 hu a6
   let p1:=fun hu=>k379 hu a4 a3 a2 a0 p0
   let p2:=nn (fun hu=>k64 hu p1 a5)
   let p3:=fun hu=>k247 hu p2
   let p4:=fun hu=>k131 hu p2
   k466 a0 p3 p4 p1 a1 a6
  have k488:c 35 = 0 → c 11 = 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k486 hu a0 a1 a2)
   let p1:=fun hu=>k110 p0 hu
   let p2:=fun hu=>k333 hu a2
   let p3:=nn (fun hu=>k55 p1 hu p2)
   let p4:=fun hu=>k227 hu p3
   let p5:=fun hu=>k101 p0 hu
   let p6:=fun hu=>k210 hu a2
   let p7:=nn (fun hu=>k25 p5 hu p6)
   let p8:=fun hu=>k206 p7 hu
   let p9:=fun hu=>k197 hu a0
   let p10:=fun hu=>k174 a1 hu
   let p11:=nn (fun hu=>k22 p9 p10 hu)
   let p12:=fun hu=>k196 p11 hu
   let p13:=nn (fun hu=>k47 hu p8 p12)
   let p14:=fun hu=>k107 p0 hu
   let p15:=fun hu=>k6 p0 hu
   let p16:=fun hu=>k182 hu a0
   let p17:=fun hu=>k464 hu a2
   let p18:=nn (fun hu=>k21 p16 p17 hu)
   let p19:=fun hu=>k479 hu p18
   let p20:=fun hu=>k474 hu p18
   let p21:=nn (fun hu=>k68 p19 p20 hu)
   let p22:=fun hu=>k270 hu p21
   let p23:=fun hu=>k187 p18 hu
   let p24:=nn (fun hu=>k487 hu p13 p14 p15 p22 p23 a2)
   let p25:=fun hu=>k130 p24 hu
   let p26:=nn (fun hu=>k29 hu p4 p25)
   let p27:=fun hu=>k229 p26 hu
   let p28:=fun hu=>k211 hu p13
   let p29:=fun hu=>k127 p24 hu
   let p30:=nn (fun hu=>k26 p28 hu p29)
   let p31:=fun hu=>k215 p30 hu
   let p32:=fun hu=>k310 p13 hu
   let p33:=fun hu=>k177 a1 hu
   let p34:=nn (fun hu=>k59 p32 p33 hu)
   let p35:=fun hu=>k338 p34 hu
   k72 p27 p31 p35
  have k489:c 45 = 2 → c 12 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k352 a0 hu
   k423 a0 a1 p0
  have k490:c 45 = 1 → c 51 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k354 hu
   let p2:=fun hu=>k353 hu
   let p3:=fun hu=>k292 hu a0
   let p4:=nn (fun hu=>k41 p2 p3 hu)
   let p5:=fun hu=>k295 p4 hu
   let p6:=nn (fun hu=>k77 a1 hu p5)
   let p7:=fun hu=>k339 hu p6
   let p8:=nn (fun hu=>k61 p1 p7 hu)
   let p9:=fun hu=>k335 hu p8
   let p10:=fun hu=>k412 hu p9
   let p11:=fun hu=>k361 hu
   let p12:=fun hu=>k291 p4 hu
   let p13:=nn (fun hu=>k63 hu p11 p12)
   let p14:=fun hu=>k342 p13 hu
   let p15:=fun hu=>k351 a0 hu
   let p16:=nn (fun hu=>k75 p14 p15 hu)
   let p17:=nn (fun hu=>k402 hu p6 p16)
   let p18:=fun hu=>k157 p17 hu
   let p19:=nn (fun hu=>k27 p10 p18 hu)
   let p20:=fun hu=>k222 p19 hu
   let p21:=nn (fun hu=>k76 hu p0 p20)
   let p22:=fun hu=>k203 hu p21
   let p23:=fun hu=>k155 p17 hu
   let p24:=fun hu=>k152 p17 hu
   let p25:=fun hu=>k172 hu p16
   let p26:=nn (fun hu=>k17 hu p24 p25)
   let p27:=fun hu=>k168 p26 hu
   let p28:=fun hu=>k348 a0 hu
   let p29:=nn (fun hu=>k71 p27 p28 hu)
   let p30:=fun hu=>k202 hu p29
   k23 p22 p23 p30
  have k491:c 4 = 2 → c 18 ≠ 1 → c 31 ≠ 2 → c 12 = 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k188 a3 hu
   let p1:=fun hu=>k490 hu p0
   let p2:=fun hu=>k489 hu a3
   let p3:=nn (fun hu=>k68 hu p1 p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=fun hu=>k130 a0 hu
   let p6:=nn (fun hu=>k29 hu a1 p5)
   let p7:=fun hu=>k223 p6 hu
   let p8:=fun hu=>k185 a3 hu
   let p9:=fun hu=>k133 a0 hu
   let p10:=nn (fun hu=>k64 p8 hu p9)
   let p11:=fun hu=>k236 hu p10
   let p12:=nn (fun hu=>k31 p7 p11 hu)
   let p13:=fun hu=>k234 p12 hu
   let p14:=nn (fun hu=>k36 p4 hu p13)
   let p15:=nn (fun hu=>k482 p6 p11 hu a4)
   let p16:=fun hu=>k107 p15 hu
   let p17:=nn (fun hu=>k44 p16 hu a2)
   k266 p14 p17
  have k492:c 4 = 0 → c 48 ≠ 0 → c 18 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k125 a0 hu
   let p1:=nn (fun hu=>k26 p0 hu a3)
   let p2:=fun hu=>k215 p1 hu
   let p3:=fun hu=>k128 a0 hu
   let p4:=nn (fun hu=>k29 p3 a2 hu)
   let p5:=fun hu=>k231 p4 hu
   k72 a1 p2 p5
  have k493:c 32 = 2 → c 21 ≠ 1 → c 12 = 0 → c 44 ≠ 1 → c 38 ≠ 1 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k312 a0 hu
   let p1:=nn (fun hu=>k59 hu a4 p0)
   let p2:=fun hu=>k336 p1 hu
   let p3:=fun hu=>k435 hu a5 a3 p0 a6
   let p4:=fun hu=>k213 hu a0
   let p5:=fun hu=>k492 hu p2 p3 p4
   let p6:=fun hu=>k309 hu a0
   let p7:=fun hu=>k491 hu p3 p6 a2 a6
   let p8:=nn (fun hu=>k11 p5 hu p7)
   let p9:=fun hu=>k135 p8 hu
   let p10:=fun hu=>k318 a0 hu
   let p11:=nn (fun hu=>k78 hu p9 p10)
   let p12:=fun hu=>k250 hu p11
   let p13:=fun hu=>k185 a2 hu
   let p14:=fun hu=>k132 p8 hu
   let p15:=nn (fun hu=>k64 p13 p14 hu)
   let p16:=fun hu=>k249 hu p15
   k34 p12 a1 p16
  have k494:c 11 = 1 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=fun hu=>k488 hu a0 a3
   let p2:=nn (fun hu=>k53 p1 a2 hu)
   let p3:=fun hu=>k199 hu p2
   let p4:=nn (fun hu=>k22 hu p0 p3)
   let p5:=fun hu=>k194 p4 hu
   let p6:=fun hu=>k121 hu p2
   let p7:=nn (fun hu=>k7 hu a1 p6)
   let p8:=fun hu=>k122 p7 hu
   let p9:=fun hu=>k449 hu a3
   let p10:=nn (fun hu=>k79 p8 hu p9)
   let p11:=fun hu=>k254 hu p10
   let p12:=fun hu=>k464 hu a3
   let p13:=fun hu=>k184 hu p2
   let p14:=nn (fun hu=>k21 hu p12 p13)
   let p15:=fun hu=>k180 a0 hu
   let p16:=fun hu=>k177 a0 hu
   let p17:=fun hu=>k20 hu a0
   let p18:=fun hu=>k333 hu a3
   let p19:=fun hu=>k493 hu p11 p14 p15 p16 p17 p18
   let p20:=nn (fun hu=>k47 p5 hu p19)
   let p21:=fun hu=>k302 hu p20
   let p22:=fun hu=>k306 hu a3
   let p23:=nn (fun hu=>k43 hu p21 p22)
   let p24:=fun hu=>k281 hu p23
   let p25:=fun hu=>k146 hu p20
   let p26:=fun hu=>k483 hu p24 p25 p9
   let p27:=fun hu=>k317 p20 hu
   let p28:=nn (fun hu=>k34 p26 p11 hu)
   let p29:=fun hu=>k249 p28 hu
   let p30:=fun hu=>k485 hu p26 p27 p29
   let p31:=fun hu=>k185 p14 hu
   let p32:=nn (fun hu=>k64 p31 hu p29)
   let p33:=fun hu=>k132 hu p32
   let p34:=fun hu=>k236 hu p32
   let p35:=fun hu=>k206 hu p20
   let p36:=fun hu=>k210 hu a3
   let p37:=nn (fun hu=>k25 hu p35 p36)
   let p38:=fun hu=>k101 hu p37
   let p39:=fun hu=>k482 hu p34 p38 p18
   let p40:=fun hu=>k212 hu p20
   let p41:=fun hu=>k484 hu p39 p40 a0 p18
   k11 p30 p33 p41
  have k495:c 11 ≠ 0 → c 44 ≠ 1 → c 32 ≠ 2 → c 4 = 2 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k464 hu a6
   let p1:=fun hu=>k494 hu a4 a5 a6
   let p2:=nn (fun hu=>k19 a0 p1 hu)
   let p3:=fun hu=>k115 hu p2
   let p4:=nn (fun hu=>k7 hu a4 p3)
   let p5:=fun hu=>k119 p4 hu
   let p6:=nn (fun hu=>k53 p5 a5 hu)
   let p7:=fun hu=>k184 hu p6
   let p8:=nn (fun hu=>k21 hu p0 p7)
   let p9:=fun hu=>k188 p8 hu
   let p10:=fun hu=>k490 hu p9
   let p11:=fun hu=>k489 hu p8
   let p12:=nn (fun hu=>k68 hu p10 p11)
   let p13:=fun hu=>k268 hu p12
   let p14:=fun hu=>k178 p2 hu
   let p15:=fun hu=>k333 hu a6
   let p16:=fun hu=>k435 hu a0 a1 p14 p15
   let p17:=nn (fun hu=>k491 a3 p16 hu p8 p15)
   let p18:=fun hu=>k267 hu p17
   let p19:=nn (fun hu=>k36 p13 hu p18)
   let p20:=fun hu=>k272 p19 hu
   let p21:=fun hu=>k327 p6 hu
   let p22:=nn (fun hu=>k70 hu p20 p21)
   let p23:=fun hu=>k313 hu p22
   let p24:=fun hu=>k130 a3 hu
   let p25:=nn (fun hu=>k29 hu p16 p24)
   let p26:=fun hu=>k185 p8 hu
   let p27:=fun hu=>k133 a3 hu
   let p28:=nn (fun hu=>k64 p26 hu p27)
   let p29:=fun hu=>k236 hu p28
   let p30:=nn (fun hu=>k482 p25 p29 hu p15)
   let p31:=fun hu=>k101 p30 hu
   let p32:=fun hu=>k210 hu a6
   let p33:=nn (fun hu=>k25 p31 hu p32)
   let p34:=fun hu=>k206 p33 hu
   k47 p23 p34 a2
  have k496:c 32 ≠ 1 → c 23 ≠ 2 → c 48 ≠ 2 → c 32 ≠ 2 → c 4 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k47 hu a0 a3)
   let p1:=fun hu=>k211 hu p0
   let p2:=fun hu=>k127 a4 hu
   let p3:=nn (fun hu=>k26 p1 hu p2)
   let p4:=fun hu=>k215 p3 hu
   let p5:=nn (fun hu=>k72 hu p4 a2)
   let p6:=fun hu=>k229 hu p5
   let p7:=fun hu=>k130 a4 hu
   let p8:=nn (fun hu=>k29 p6 hu p7)
   let p9:=fun hu=>k224 p8 hu
   let p10:=fun hu=>k333 hu a5
   let p11:=fun hu=>k378 hu p6 p9 p10
   let p12:=fun hu=>k210 hu a5
   let p13:=fun hu=>k452 hu p11 a0 p12
   let p14:=fun hu=>k457 hu p13 p11 p9
   let p15:=nn (fun hu=>k36 p14 hu a1)
   let p16:=nn (fun hu=>k480 a0 hu p11 a3 p12)
   k266 p15 p16
  have k497:c 44 ≠ 1 → c 32 ≠ 2 → c 4 = 2 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k495 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k113 hu p0
   let p2:=nn (fun hu=>k7 p1 a3 hu)
   let p3:=fun hu=>k121 p2 hu
   let p4:=nn (fun hu=>k53 hu a4 p3)
   let p5:=fun hu=>k182 hu p4
   let p6:=fun hu=>k464 hu a5
   let p7:=nn (fun hu=>k21 p5 p6 hu)
   let p8:=fun hu=>k479 hu p7
   let p9:=fun hu=>k474 hu p7
   let p10:=nn (fun hu=>k68 p8 p9 hu)
   let p11:=fun hu=>k270 hu p10
   let p12:=fun hu=>k179 p0 hu
   let p13:=nn (fun hu=>k66 p12 a0 hu)
   let p14:=fun hu=>k346 p13 hu
   let p15:=nn (fun hu=>k496 hu p11 p14 a1 a2 a5)
   let p16:=fun hu=>k308 hu p15
   let p17:=fun hu=>k206 hu p15
   let p18:=fun hu=>k210 hu a5
   let p19:=nn (fun hu=>k25 hu p17 p18)
   let p20:=fun hu=>k101 hu p19
   let p21:=fun hu=>k465 p16 hu p20 a0 a5
   let p22:=nn (fun hu=>k36 p21 hu p11)
   let p23:=fun hu=>k233 hu p22
   let p24:=fun hu=>k333 hu a5
   let p25:=fun hu=>k482 hu p23 p20 p24
   let p26:=fun hu=>k212 hu p15
   let p27:=fun hu=>k127 a2 hu
   let p28:=nn (fun hu=>k26 hu p26 p27)
   let p29:=fun hu=>k214 p28 hu
   let p30:=nn (fun hu=>k72 p29 hu p14)
   let p31:=fun hu=>k230 hu p30
   let p32:=fun hu=>k130 a2 hu
   k29 p25 p31 p32
  have k498:c 32 = 1 → c 38 ≠ 0 → c 48 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k212 hu a0
   let p1:=nn (fun hu=>k26 hu p0 a3)
   let p2:=fun hu=>k214 p1 hu
   let p3:=fun hu=>k311 a0 hu
   let p4:=nn (fun hu=>k59 a1 p3 hu)
   let p5:=fun hu=>k338 p4 hu
   k72 p2 a2 p5
  have k499:c 32 ≠ 2 → c 4 = 2 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k497 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k329 hu p0
   let p2:=fun hu=>k333 hu a4
   let p3:=nn (fun hu=>k55 hu p1 p2)
   let p4:=fun hu=>k110 hu p3
   let p5:=fun hu=>k494 hu a2 a3 a4
   let p6:=fun hu=>k320 hu p0
   let p7:=fun hu=>k324 hu a4
   let p8:=nn (fun hu=>k51 hu p6 p7)
   let p9:=fun hu=>k116 hu p8
   let p10:=nn (fun hu=>k7 p9 a2 hu)
   let p11:=fun hu=>k115 p10 hu
   let p12:=nn (fun hu=>k19 hu p5 p11)
   let p13:=fun hu=>k176 p12 hu
   let p14:=fun hu=>k345 p0 hu
   let p15:=fun hu=>k127 a1 hu
   let p16:=fun hu=>k498 hu p13 p14 p15
   let p17:=fun hu=>k210 hu a4
   let p18:=fun hu=>k452 hu p4 p16 p17
   let p19:=fun hu=>k226 hu p3
   let p20:=fun hu=>k130 a1 hu
   let p21:=nn (fun hu=>k29 p19 hu p20)
   let p22:=fun hu=>k224 p21 hu
   let p23:=fun hu=>k457 hu p18 p4 p22
   let p24:=nn (fun hu=>k480 p16 hu p4 a0 p17)
   let p25:=fun hu=>k266 hu p24
   let p26:=fun hu=>k121 p10 hu
   let p27:=nn (fun hu=>k53 hu a3 p26)
   let p28:=fun hu=>k182 hu p27
   let p29:=fun hu=>k464 hu a4
   let p30:=nn (fun hu=>k21 p28 p29 hu)
   let p31:=fun hu=>k479 hu p30
   let p32:=fun hu=>k474 hu p30
   let p33:=nn (fun hu=>k68 p31 p32 hu)
   let p34:=fun hu=>k270 hu p33
   k36 p23 p25 p34
  have k500:c 44 = 1 → c 4 = 2 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k499 hu a1 a2 a3 a4)
   let p1:=fun hu=>k309 hu p0
   let p2:=fun hu=>k329 hu a0
   let p3:=fun hu=>k333 hu a4
   let p4:=nn (fun hu=>k55 hu p2 p3)
   let p5:=fun hu=>k110 hu p4
   let p6:=fun hu=>k226 hu p4
   let p7:=fun hu=>k130 a1 hu
   let p8:=nn (fun hu=>k29 p6 hu p7)
   let p9:=fun hu=>k224 p8 hu
   let p10:=fun hu=>k457 hu p1 p5 p9
   let p11:=fun hu=>k320 hu a0
   let p12:=fun hu=>k324 hu a4
   let p13:=nn (fun hu=>k51 hu p11 p12)
   let p14:=fun hu=>k116 hu p13
   let p15:=nn (fun hu=>k7 p14 a2 hu)
   let p16:=fun hu=>k121 p15 hu
   let p17:=nn (fun hu=>k53 hu a3 p16)
   let p18:=fun hu=>k325 p17 hu
   let p19:=fun hu=>k315 p0 hu
   let p20:=nn (fun hu=>k70 p18 hu p19)
   let p21:=fun hu=>k272 hu p20
   let p22:=nn (fun hu=>k36 p10 p21 hu)
   let p23:=fun hu=>k182 hu p17
   let p24:=fun hu=>k464 hu a4
   let p25:=nn (fun hu=>k21 p23 p24 hu)
   let p26:=fun hu=>k479 hu p25
   let p27:=fun hu=>k474 hu p25
   let p28:=nn (fun hu=>k68 p26 p27 hu)
   k270 p22 p28
  have k501:c 18 = 1 → c 2 ≠ 0 → c 4 = 2 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k499 hu a2 a3 a4 a5)
   let p1:=fun hu=>k309 hu p0
   let p2:=fun hu=>k224 a0 hu
   let p3:=fun hu=>k457 hu p1 a1 p2
   let p4:=fun hu=>k500 hu a2 a3 a4 a5
   let p5:=fun hu=>k312 p0 hu
   let p6:=fun hu=>k333 hu a5
   let p7:=nn (fun hu=>k435 a0 hu p4 p5 p6)
   let p8:=fun hu=>k113 hu p7
   let p9:=nn (fun hu=>k7 p8 a3 hu)
   let p10:=fun hu=>k121 p9 hu
   let p11:=nn (fun hu=>k53 hu a4 p10)
   let p12:=fun hu=>k325 p11 hu
   let p13:=fun hu=>k315 p0 hu
   let p14:=nn (fun hu=>k70 p12 hu p13)
   let p15:=fun hu=>k272 hu p14
   let p16:=nn (fun hu=>k36 p3 p15 hu)
   let p17:=fun hu=>k182 hu p11
   let p18:=fun hu=>k464 hu a5
   let p19:=nn (fun hu=>k21 p17 p18 hu)
   let p20:=fun hu=>k479 hu p19
   let p21:=fun hu=>k474 hu p19
   let p22:=nn (fun hu=>k68 p20 p21 hu)
   k270 p16 p22
  have k502:c 18 ≠ 1 → c 44 ≠ 1 → c 32 = 2 → c 4 = 2 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k130 a3 hu
   let p1:=nn (fun hu=>k29 hu a0 p0)
   let p2:=fun hu=>k229 p1 hu
   let p3:=fun hu=>k324 hu a5
   let p4:=nn (fun hu=>k460 a2 a1 p2 hu a4 p3)
   let p5:=fun hu=>k309 hu a2
   let p6:=fun hu=>k333 hu a5
   let p7:=fun hu=>k491 a3 a0 p5 hu p6
   let p8:=fun hu=>k464 hu a5
   let p9:=nn (fun hu=>k21 p7 p8 hu)
   let p10:=fun hu=>k184 p9 hu
   let p11:=nn (fun hu=>k53 hu a4 p10)
   k119 p4 p11
  have k503:c 4 = 2 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k500 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k499 hu a0 a1 a2 a3)
   let p2:=nn (fun hu=>k502 hu p0 p1 a0 a2 a3)
   let p3:=fun hu=>k30 hu p2
   let p4:=fun hu=>k224 p2 hu
   let p5:=fun hu=>k333 hu a3
   let p6:=fun hu=>k378 hu p3 p4 p5
   k501 p2 p6 a0 a1 a2 a3
  have k504:c 12 = 2 → c 32 = 2 → c 42 ≠ 1 → c 44 ≠ 1 → c 4 ≠ 2 → c 35 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k184 a0 hu
   let p1:=nn (fun hu=>k53 hu a5 p0)
   let p2:=fun hu=>k119 hu p1
   let p3:=nn (fun hu=>k460 a1 a3 hu p2 a5 a6)
   let p4:=fun hu=>k214 hu p3
   let p5:=fun hu=>k187 a0 hu
   let p6:=nn (fun hu=>k64 hu a2 p5)
   let p7:=fun hu=>k131 hu p6
   let p8:=nn (fun hu=>k11 p7 hu a4)
   let p9:=fun hu=>k126 p8 hu
   let p10:=fun hu=>k213 hu a1
   k26 p4 p9 p10
  have k505:c 32 = 2 → c 42 ≠ 1 → c 48 ≠ 2 → c 44 ≠ 1 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k464 hu a6
   let p1:=fun hu=>k503 hu a4 a5 a6
   let p2:=fun hu=>k324 hu a6
   let p3:=fun hu=>k504 hu a0 a1 a3 p1 a5 p2
   let p4:=nn (fun hu=>k21 hu p0 p3)
   let p5:=fun hu=>k191 p4 hu
   let p6:=fun hu=>k449 hu a6
   let p7:=nn (fun hu=>k79 p5 hu p6)
   let p8:=fun hu=>k254 hu p7
   let p9:=fun hu=>k182 p4 hu
   let p10:=nn (fun hu=>k53 p9 a5 hu)
   let p11:=fun hu=>k121 hu p10
   let p12:=nn (fun hu=>k7 hu a4 p11)
   let p13:=fun hu=>k113 p12 hu
   let p14:=fun hu=>k376 hu p13 a3 a2
   let p15:=fun hu=>k333 hu a6
   k493 a0 p8 p4 a3 p14 p13 p15
  have k506:c 18 ≠ 0 → c 2 = 0 → c 44 ≠ 1 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k464 hu a5
   let p1:=fun hu=>k333 hu a5
   let p2:=nn (fun hu=>k378 a1 a0 hu p1)
   let p3:=fun hu=>k236 p2 hu
   let p4:=fun hu=>k224 hu p2
   let p5:=nn (fun hu=>k29 a0 p4 hu)
   let p6:=fun hu=>k231 p5 hu
   let p7:=fun hu=>k101 a1 hu
   let p8:=fun hu=>k210 hu a5
   let p9:=nn (fun hu=>k25 p7 hu p8)
   let p10:=fun hu=>k206 p9 hu
   let p11:=fun hu=>k505 hu p3 p6 a2 a3 a4 a5
   let p12:=nn (fun hu=>k47 hu p10 p11)
   let p13:=fun hu=>k32 p2 hu
   let p14:=nn (fun hu=>k468 p3 p6 p12 p13 hu a5)
   let p15:=fun hu=>k187 hu p14
   let p16:=nn (fun hu=>k21 hu p0 p15)
   let p17:=fun hu=>k182 p16 hu
   let p18:=nn (fun hu=>k53 p17 a4 hu)
   let p19:=fun hu=>k121 hu p18
   let p20:=nn (fun hu=>k7 hu a3 p19)
   let p21:=fun hu=>k113 p20 hu
   let p22:=fun hu=>k494 hu a3 a4 a5
   let p23:=nn (fun hu=>k19 p21 p22 hu)
   let p24:=fun hu=>k310 p12 hu
   let p25:=fun hu=>k376 hu p21 a2 p6
   let p26:=nn (fun hu=>k59 p24 p25 hu)
   k178 p23 p26
  have k507:c 32 = 0 → c 18 = 0 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k494 hu a2 a3 a4
   let p1:=fun hu=>k310 a0 hu
   let p2:=fun hu=>k229 a1 hu
   let p3:=fun hu=>k211 hu a0
   let p4:=fun hu=>k128 hu a1
   let p5:=fun hu=>k503 hu a2 a3 a4
   let p6:=nn (fun hu=>k11 p4 hu p5)
   let p7:=fun hu=>k126 p6 hu
   let p8:=nn (fun hu=>k26 p3 p7 hu)
   let p9:=fun hu=>k216 p8 hu
   let p10:=nn (fun hu=>k72 p2 hu p9)
   let p11:=fun hu=>k337 hu p10
   let p12:=nn (fun hu=>k59 p1 p11 hu)
   let p13:=fun hu=>k178 hu p12
   let p14:=nn (fun hu=>k19 hu p0 p13)
   let p15:=fun hu=>k113 hu p14
   let p16:=fun hu=>k464 hu a4
   let p17:=fun hu=>k132 p6 hu
   let p18:=nn (fun hu=>k466 p5 hu p4 p17 a0 a4)
   let p19:=fun hu=>k247 p18 hu
   let p20:=nn (fun hu=>k64 p19 p17 hu)
   let p21:=fun hu=>k187 hu p20
   let p22:=nn (fun hu=>k21 hu p16 p21)
   let p23:=fun hu=>k182 p22 hu
   let p24:=nn (fun hu=>k53 p23 a3 hu)
   let p25:=fun hu=>k121 hu p24
   k7 p15 a2 p25
  have k508:c 2 = 0 → c 44 ≠ 1 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k506 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k128 hu p0
   let p2:=fun hu=>k503 hu a2 a3 a4
   let p3:=nn (fun hu=>k11 p1 hu p2)
   let p4:=fun hu=>k135 p3 hu
   let p5:=fun hu=>k507 hu p0 a2 a3 a4
   let p6:=fun hu=>k101 a0 hu
   let p7:=fun hu=>k210 hu a4
   let p8:=nn (fun hu=>k25 p6 hu p7)
   let p9:=fun hu=>k206 p8 hu
   let p10:=nn (fun hu=>k47 p5 p9 hu)
   let p11:=fun hu=>k318 p10 hu
   let p12:=nn (fun hu=>k78 hu p4 p11)
   let p13:=fun hu=>k250 hu p12
   let p14:=fun hu=>k229 p0 hu
   let p15:=fun hu=>k324 hu a4
   let p16:=nn (fun hu=>k460 p10 a1 p14 hu a3 p15)
   let p17:=fun hu=>k122 p16 hu
   let p18:=fun hu=>k449 hu a4
   let p19:=nn (fun hu=>k79 p17 hu p18)
   let p20:=fun hu=>k254 hu p19
   let p21:=fun hu=>k464 hu a4
   let p22:=fun hu=>k132 p3 hu
   let p23:=fun hu=>k504 hu p10 p22 a1 p2 a3 p15
   let p24:=nn (fun hu=>k21 hu p21 p23)
   let p25:=fun hu=>k185 p24 hu
   let p26:=nn (fun hu=>k64 p25 p22 hu)
   let p27:=fun hu=>k249 hu p26
   k34 p13 p20 p27
  have k509:c 12 = 0 → c 32 = 2 → c 44 ≠ 1 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=fun hu=>k449 hu a5
   let p2:=nn (fun hu=>k79 p0 hu p1)
   let p3:=fun hu=>k254 hu p2
   let p4:=fun hu=>k182 a0 hu
   let p5:=nn (fun hu=>k53 p4 a4 hu)
   let p6:=fun hu=>k121 hu p5
   let p7:=nn (fun hu=>k7 hu a3 p6)
   let p8:=fun hu=>k113 p7 hu
   let p9:=fun hu=>k333 hu a5
   let p10:=nn (fun hu=>k493 a1 p3 a0 a2 hu p8 p9)
   let p11:=nn (fun hu=>k376 p10 p8 a2 hu)
   let p12:=fun hu=>k73 hu p11
   let p13:=fun hu=>k312 a1 hu
   let p14:=fun hu=>k435 hu p8 a2 p13 p9
   let p15:=fun hu=>k213 hu a1
   let p16:=fun hu=>k492 hu p12 p14 p15
   let p17:=fun hu=>k503 hu a3 a4 a5
   let p18:=nn (fun hu=>k11 p16 hu p17)
   let p19:=fun hu=>k135 p18 hu
   let p20:=fun hu=>k318 a1 hu
   let p21:=nn (fun hu=>k78 hu p19 p20)
   let p22:=fun hu=>k250 hu p21
   let p23:=fun hu=>k185 a0 hu
   let p24:=fun hu=>k132 p18 hu
   let p25:=nn (fun hu=>k64 p23 p24 hu)
   let p26:=fun hu=>k249 hu p25
   k34 p22 p3 p26
  have k510:c 32 = 2 → c 44 ≠ 1 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k309 hu a0
   let p1:=fun hu=>k508 hu a1 a2 a3 a4
   let p2:=fun hu=>k509 hu a0 a1 a2 a3 a4
   let p3:=fun hu=>k464 hu a4
   let p4:=nn (fun hu=>k21 p2 p3 hu)
   let p5:=fun hu=>k503 hu a2 a3 a4
   let p6:=fun hu=>k324 hu a4
   let p7:=nn (fun hu=>k504 p4 a0 hu a1 p5 a3 p6)
   let p8:=fun hu=>k236 hu p7
   let p9:=fun hu=>k457 hu p0 p1 p8
   let p10:=fun hu=>k479 hu p4
   let p11:=fun hu=>k474 hu p4
   let p12:=nn (fun hu=>k68 p10 p11 hu)
   let p13:=fun hu=>k270 hu p12
   let p14:=nn (fun hu=>k36 p9 hu p13)
   let p15:=fun hu=>k184 p4 hu
   let p16:=nn (fun hu=>k53 hu a3 p15)
   let p17:=fun hu=>k325 p16 hu
   let p18:=fun hu=>k315 a0 hu
   let p19:=nn (fun hu=>k70 p17 hu p18)
   k272 p14 p19
  have k511:c 32 = 1 → c 4 = 0 → c 42 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=nn (fun hu=>k485 a1 hu p0 a2)
   let p2:=fun hu=>k302 hu a0
   let p3:=fun hu=>k306 hu a3
   let p4:=nn (fun hu=>k43 hu p2 p3)
   let p5:=fun hu=>k281 hu p4
   let p6:=fun hu=>k146 hu a0
   let p7:=fun hu=>k449 hu a3
   k483 p1 p5 p6 p7
  have k512:c 32 ≠ 1 → c 12 = 2 → c 32 ≠ 2 → c 2 ≠ 0 → c 4 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k47 hu a0 a2)
   let p1:=fun hu=>k307 hu p0
   let p2:=fun hu=>k205 hu p0
   let p3:=fun hu=>k210 hu a5
   let p4:=nn (fun hu=>k25 p2 hu p3)
   let p5:=fun hu=>k102 hu p4
   let p6:=fun hu=>k479 hu a1
   let p7:=fun hu=>k474 hu a1
   let p8:=nn (fun hu=>k68 p6 p7 hu)
   let p9:=fun hu=>k270 hu p8
   let p10:=fun hu=>k187 a1 hu
   k487 a4 p0 p1 p5 p9 p10 a5
  have k513:c 12 = 2 → c 32 ≠ 2 → c 2 ≠ 0 → c 44 ≠ 1 → c 4 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k512 hu a0 a1 a2 a4 a5)
   let p1:=fun hu=>k187 a0 hu
   let p2:=fun hu=>k511 p0 hu p1 a5
   let p3:=nn (fun hu=>k11 p2 hu a4)
   let p4:=fun hu=>k132 p3 hu
   let p5:=nn (fun hu=>k64 hu p4 p1)
   let p6:=fun hu=>k235 hu p5
   let p7:=fun hu=>k308 hu p0
   let p8:=fun hu=>k465 p7 hu a2 a3 a5
   let p9:=fun hu=>k479 hu a0
   let p10:=fun hu=>k474 hu a0
   let p11:=nn (fun hu=>k68 p9 p10 hu)
   let p12:=fun hu=>k270 hu p11
   let p13:=nn (fun hu=>k36 p8 hu p12)
   let p14:=fun hu=>k233 hu p13
   let p15:=fun hu=>k333 hu a5
   let p16:=fun hu=>k482 hu p14 a2 p15
   let p17:=fun hu=>k129 p3 hu
   let p18:=nn (fun hu=>k29 p16 p17 hu)
   let p19:=fun hu=>k225 p18 hu
   k31 p6 p14 p19
  have k514:c 42 ≠ 2 → c 48 ≠ 0 → c 38 ≠ 2 → c 11 ≠ 0 → c 42 ≠ 0 → c 32 ≠ 2 → c 44 ≠ 1 → c 4 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k64 a4 hu a0)
   let p1:=fun hu=>k132 hu p0
   let p2:=nn (fun hu=>k11 hu p1 a7)
   let p3:=fun hu=>k511 hu p2 a0 a8
   let p4:=nn (fun hu=>k47 hu p3 a5)
   let p5:=fun hu=>k310 p4 hu
   let p6:=fun hu=>k333 hu a8
   let p7:=fun hu=>k435 hu a3 a6 a2 p6
   let p8:=nn (fun hu=>k492 p2 a1 p7 hu)
   let p9:=fun hu=>k216 p8 hu
   let p10:=fun hu=>k376 hu a3 a6 p9
   k59 p5 p10 a2
  have k515:c 32 = 1 → c 21 = 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k146 hu a0
   let p1:=fun hu=>k449 hu a2
   let p2:=nn (fun hu=>k483 a1 hu p0 p1)
   let p3:=fun hu=>k302 hu a0
   let p4:=fun hu=>k306 hu a2
   let p5:=nn (fun hu=>k43 hu p3 p4)
   k281 p2 p5
  have k516:c 44 ≠ 1 → c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k464 hu a3
   let p1:=fun hu=>k510 hu a0 a1 a2 a3
   let p2:=fun hu=>k508 hu a0 a1 a2 a3
   let p3:=fun hu=>k503 hu a1 a2 a3
   let p4:=fun hu=>k513 hu p1 p2 a0 p3 a3
   let p5:=nn (fun hu=>k21 hu p0 p4)
   let p6:=fun hu=>k191 p5 hu
   let p7:=fun hu=>k449 hu a3
   let p8:=nn (fun hu=>k79 p6 hu p7)
   let p9:=fun hu=>k254 hu p8
   let p10:=fun hu=>k182 p5 hu
   let p11:=nn (fun hu=>k53 p10 a2 hu)
   let p12:=fun hu=>k121 hu p11
   let p13:=nn (fun hu=>k7 hu a1 p12)
   let p14:=fun hu=>k113 p13 hu
   let p15:=fun hu=>k494 hu a1 a2 a3
   let p16:=nn (fun hu=>k19 p14 p15 hu)
   let p17:=fun hu=>k181 p16 hu
   let p18:=nn (fun hu=>k66 hu a0 p17)
   let p19:=fun hu=>k344 p18 hu
   let p20:=fun hu=>k178 p16 hu
   let p21:=fun hu=>k185 p5 hu
   let p22:=nn (fun hu=>k514 hu p19 p20 p14 p21 p1 a0 p3 a3)
   let p23:=fun hu=>k249 hu p22
   let p24:=nn (fun hu=>k34 hu p9 p23)
   let p25:=fun hu=>k515 hu p24 a3
   let p26:=nn (fun hu=>k47 hu p25 p1)
   let p27:=fun hu=>k310 p26 hu
   let p28:=nn (fun hu=>k59 p27 hu p20)
   let p29:=fun hu=>k507 p26 hu a1 a2 a3
   let p30:=fun hu=>k333 hu a3
   let p31:=fun hu=>k435 hu p14 a0 p20 p30
   let p32:=nn (fun hu=>k29 p29 p31 hu)
   let p33:=fun hu=>k231 p32 hu
   k376 p28 p14 a0 p33
  have k517:c 32 = 1 → c 35 = 0 → c 18 ≠ 0 → c 2 ≠ 0 → c 4 ≠ 2 → c 11 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k515 a0 hu a6
   let p1:=fun hu=>k317 a0 hu
   let p2:=fun hu=>k182 hu a1
   let p3:=fun hu=>k464 hu a6
   let p4:=nn (fun hu=>k21 p2 p3 hu)
   let p5:=fun hu=>k187 p4 hu
   let p6:=fun hu=>k485 hu p0 p1 p5
   let p7:=nn (fun hu=>k11 p6 hu a4)
   let p8:=fun hu=>k132 p7 hu
   let p9:=nn (fun hu=>k64 hu p8 p5)
   let p10:=fun hu=>k235 hu p9
   let p11:=fun hu=>k314 a0 hu
   let p12:=fun hu=>k311 a0 hu
   let p13:=fun hu=>k308 hu a0
   let p14:=fun hu=>k212 hu a0
   let p15:=fun hu=>k195 hu a0
   let p16:=fun hu=>k333 hu a6
   let p17:=nn (fun hu=>k444 a1 a3 p11 p12 p13 p14 p15 a5 a2 p8 hu p16)
   let p18:=fun hu=>k233 hu p17
   let p19:=fun hu=>k407 hu a2 p8 a4
   k31 p10 p18 p19
  have k518:c 3 ≠ 1 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k516 hu a0 a1 a2)
   let p1:=fun hu=>k329 hu p0
   let p2:=fun hu=>k333 hu a2
   let p3:=nn (fun hu=>k55 hu p1 p2)
   let p4:=fun hu=>k226 hu p3
   let p5:=fun hu=>k320 hu p0
   let p6:=fun hu=>k324 hu a2
   let p7:=nn (fun hu=>k51 hu p5 p6)
   let p8:=fun hu=>k116 hu p7
   let p9:=nn (fun hu=>k7 p8 a0 hu)
   let p10:=fun hu=>k121 p9 hu
   let p11:=nn (fun hu=>k53 hu a1 p10)
   let p12:=fun hu=>k325 p11 hu
   let p13:=fun hu=>k110 hu p3
   let p14:=fun hu=>k503 hu a0 a1 a2
   let p15:=fun hu=>k494 hu a0 a1 a2
   let p16:=fun hu=>k517 hu p11 p4 p13 p14 p15 a2
   let p17:=fun hu=>k182 hu p11
   let p18:=fun hu=>k464 hu a2
   let p19:=nn (fun hu=>k21 p17 p18 hu)
   let p20:=nn (fun hu=>k512 p16 p19 hu p13 p14 a2)
   let p21:=fun hu=>k315 p20 hu
   let p22:=nn (fun hu=>k70 p12 hu p21)
   let p23:=fun hu=>k272 hu p22
   let p24:=fun hu=>k479 hu p19
   let p25:=fun hu=>k474 hu p19
   let p26:=nn (fun hu=>k68 p24 p25 hu)
   let p27:=fun hu=>k270 hu p26
   let p28:=nn (fun hu=>k36 hu p23 p27)
   let p29:=fun hu=>k210 hu a2
   let p30:=fun hu=>k452 hu p13 p16 p29
   let p31:=nn (fun hu=>k457 p28 p30 p13 hu)
   let p32:=fun hu=>k224 hu p31
   let p33:=nn (fun hu=>k29 p4 p32 hu)
   let p34:=fun hu=>k231 p33 hu
   let p35:=nn (fun hu=>k459 p34 p20 hu p8 a1 p6)
   let p36:=fun hu=>k214 hu p35
   let p37:=fun hu=>k236 p31 hu
   let p38:=fun hu=>k187 p19 hu
   let p39:=nn (fun hu=>k64 hu p37 p38)
   let p40:=fun hu=>k131 hu p39
   let p41:=nn (fun hu=>k11 p40 hu p14)
   let p42:=fun hu=>k126 p41 hu
   let p43:=fun hu=>k213 hu p20
   k26 p36 p42 p43
  have k519:c 4 ≠ 2 → c 32 = 2 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k518 hu a2 a3)
   let p1:=fun hu=>k123 p0 hu
   let p2:=fun hu=>k449 hu a3
   let p3:=nn (fun hu=>k79 hu p1 p2)
   let p4:=fun hu=>k191 hu p3
   let p5:=fun hu=>k464 hu a3
   let p6:=nn (fun hu=>k21 p4 p5 hu)
   let p7:=fun hu=>k479 hu p6
   let p8:=fun hu=>k474 hu p6
   let p9:=nn (fun hu=>k68 p7 p8 hu)
   let p10:=fun hu=>k270 hu p9
   let p11:=fun hu=>k184 p6 hu
   let p12:=nn (fun hu=>k53 hu a2 p11)
   let p13:=fun hu=>k325 p12 hu
   let p14:=fun hu=>k315 a1 hu
   let p15:=nn (fun hu=>k70 p13 hu p14)
   let p16:=fun hu=>k272 hu p15
   let p17:=nn (fun hu=>k36 hu p16 p10)
   let p18:=fun hu=>k265 p17 hu
   let p19:=fun hu=>k309 hu a1
   let p20:=nn (fun hu=>k44 p18 hu p19)
   let p21:=fun hu=>k108 hu p20
   let p22:=fun hu=>k333 hu a3
   let p23:=fun hu=>k379 hu p10 p21 p18 a0 p22
   let p24:=fun hu=>k324 hu a3
   let p25:=nn (fun hu=>k504 p6 a1 p23 hu a0 a2 p24)
   let p26:=fun hu=>k329 hu p25
   let p27:=nn (fun hu=>k55 hu p26 p22)
   let p28:=fun hu=>k226 hu p27
   let p29:=fun hu=>k187 p6 hu
   let p30:=nn (fun hu=>k64 hu p23 p29)
   let p31:=fun hu=>k131 hu p30
   let p32:=nn (fun hu=>k11 p31 hu a0)
   let p33:=fun hu=>k129 p32 hu
   let p34:=nn (fun hu=>k29 p28 p33 hu)
   let p35:=fun hu=>k231 p34 hu
   let p36:=fun hu=>k126 p32 hu
   let p37:=fun hu=>k213 hu a1
   let p38:=nn (fun hu=>k26 hu p36 p37)
   let p39:=fun hu=>k214 p38 hu
   let p40:=fun hu=>k8 hu p0
   k459 p35 a1 p39 p40 a2 p24
  have k520:c 18 ≠ 0 → c 18 ≠ 2 → c 23 = 0 → c 31 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k29 a0 hu a1)
   let p1:=fun hu=>k224 p0 hu
   let p2:=fun hu=>k378 hu a0 p1 a4
   k457 a2 a3 p2 p1
  have k521:c 32 = 2 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k519 hu a0 a1 a2)
   let p1:=fun hu=>k130 p0 hu
   let p2:=nn (fun hu=>k518 hu a1 a2)
   let p3:=fun hu=>k123 p2 hu
   let p4:=fun hu=>k449 hu a2
   let p5:=nn (fun hu=>k79 hu p3 p4)
   let p6:=fun hu=>k191 hu p5
   let p7:=fun hu=>k464 hu a2
   let p8:=nn (fun hu=>k21 p6 p7 hu)
   let p9:=fun hu=>k184 p8 hu
   let p10:=nn (fun hu=>k53 hu a1 p9)
   let p11:=fun hu=>k325 p10 hu
   let p12:=fun hu=>k315 a0 hu
   let p13:=nn (fun hu=>k70 p11 hu p12)
   let p14:=fun hu=>k272 hu p13
   let p15:=fun hu=>k479 hu p8
   let p16:=fun hu=>k474 hu p8
   let p17:=nn (fun hu=>k68 p15 p16 hu)
   let p18:=fun hu=>k270 hu p17
   let p19:=nn (fun hu=>k36 hu p14 p18)
   let p20:=fun hu=>k309 hu a0
   let p21:=fun hu=>k333 hu a2
   let p22:=nn (fun hu=>k520 hu p1 p19 p20 p21)
   let p23:=fun hu=>k226 p22 hu
   let p24:=nn (fun hu=>k55 p23 hu p21)
   let p25:=fun hu=>k229 p22 hu
   let p26:=fun hu=>k8 hu p2
   let p27:=fun hu=>k324 hu a2
   let p28:=nn (fun hu=>k460 a0 hu p25 p26 a1 p27)
   k329 p24 p28
  have k522:c 18 = 0 → c 4 = 2 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k518 hu a2 a3)
   let p1:=fun hu=>k123 p0 hu
   let p2:=fun hu=>k449 hu a3
   let p3:=nn (fun hu=>k79 hu p1 p2)
   let p4:=fun hu=>k191 hu p3
   let p5:=fun hu=>k464 hu a3
   let p6:=nn (fun hu=>k21 p4 p5 hu)
   let p7:=fun hu=>k479 hu p6
   let p8:=fun hu=>k474 hu p6
   let p9:=nn (fun hu=>k68 p7 p8 hu)
   let p10:=fun hu=>k270 hu p9
   let p11:=fun hu=>k117 p0 hu
   let p12:=fun hu=>k324 hu a3
   let p13:=nn (fun hu=>k51 hu p11 p12)
   let p14:=fun hu=>k319 p13 hu
   let p15:=fun hu=>k226 a0 hu
   let p16:=fun hu=>k333 hu a3
   let p17:=nn (fun hu=>k55 p15 hu p16)
   let p18:=fun hu=>k329 p17 hu
   let p19:=nn (fun hu=>k66 p14 p18 hu)
   let p20:=fun hu=>k346 p19 hu
   let p21:=fun hu=>k521 hu a2 a3
   let p22:=nn (fun hu=>k496 hu p10 p20 p21 a1 a3)
   let p23:=fun hu=>k206 hu p22
   let p24:=fun hu=>k210 hu a3
   let p25:=nn (fun hu=>k25 hu p23 p24)
   let p26:=fun hu=>k101 hu p25
   let p27:=nn (fun hu=>k482 a0 hu p26 p16)
   let p28:=fun hu=>k314 p22 hu
   let p29:=fun hu=>k308 hu p22
   let p30:=fun hu=>k195 hu p22
   let p31:=fun hu=>k8 hu p0
   let p32:=nn (fun hu=>k462 p17 p26 p28 p29 p30 hu p31 a2 p12)
   k233 p27 p32
  have k523:c 32 = 1 → c 48 ≠ 1 → c 16 ≠ 2 → c 13 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k498 a0 hu a1 a2)
   let p1:=fun hu=>k176 hu p0
   let p2:=fun hu=>k195 hu a0
   let p3:=nn (fun hu=>k22 a3 p2 hu)
   let p4:=fun hu=>k175 hu p3
   k19 p1 a4 p4
  have k524:c 4 = 2 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k522 hu a0 a1 a2
   let p1:=fun hu=>k130 a0 hu
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k224 p2 hu
   let p4:=fun hu=>k333 hu a2
   let p5:=fun hu=>k378 hu p0 p3 p4
   let p6:=fun hu=>k230 p2 hu
   let p7:=fun hu=>k127 a0 hu
   let p8:=nn (fun hu=>k518 hu a1 a2)
   let p9:=fun hu=>k123 p8 hu
   let p10:=fun hu=>k449 hu a2
   let p11:=nn (fun hu=>k79 hu p9 p10)
   let p12:=fun hu=>k191 hu p11
   let p13:=fun hu=>k464 hu a2
   let p14:=nn (fun hu=>k21 p12 p13 hu)
   let p15:=fun hu=>k184 p14 hu
   let p16:=nn (fun hu=>k53 hu a1 p15)
   let p17:=fun hu=>k197 hu p16
   let p18:=fun hu=>k114 p8 hu
   let p19:=fun hu=>k523 hu p6 p7 p17 p18
   let p20:=fun hu=>k210 hu a2
   let p21:=fun hu=>k452 hu p5 p19 p20
   let p22:=fun hu=>k457 hu p21 p5 p3
   let p23:=fun hu=>k479 hu p14
   let p24:=fun hu=>k474 hu p14
   let p25:=nn (fun hu=>k68 p23 p24 hu)
   let p26:=fun hu=>k270 hu p25
   let p27:=nn (fun hu=>k36 p22 hu p26)
   let p28:=fun hu=>k521 hu a1 a2
   let p29:=nn (fun hu=>k480 p19 hu p5 p28 p20)
   k266 p27 p29
  have k525:c 2 ≠ 0 → c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k518 hu a1 a2)
   let p1:=fun hu=>k123 p0 hu
   let p2:=fun hu=>k449 hu a2
   let p3:=nn (fun hu=>k79 hu p1 p2)
   let p4:=fun hu=>k191 hu p3
   let p5:=fun hu=>k464 hu a2
   let p6:=nn (fun hu=>k21 p4 p5 hu)
   let p7:=fun hu=>k521 hu a1 a2
   let p8:=fun hu=>k524 hu a1 a2
   let p9:=nn (fun hu=>k512 hu p6 p7 a0 p8 a2)
   let p10:=fun hu=>k184 p6 hu
   let p11:=nn (fun hu=>k53 hu a1 p10)
   let p12:=fun hu=>k114 p0 hu
   let p13:=nn (fun hu=>k517 p9 p11 hu a0 p8 p12 a2)
   let p14:=nn (fun hu=>k513 p6 p7 a0 hu p8 a2)
   let p15:=fun hu=>k329 hu p14
   let p16:=fun hu=>k333 hu a2
   let p17:=nn (fun hu=>k55 hu p15 p16)
   k226 p13 p17
  have k526:c 35 ≠ 1 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k524 hu a0 a1
   let p1:=nn (fun hu=>k525 hu a0 a1)
   let p2:=fun hu=>k101 p1 hu
   let p3:=fun hu=>k210 hu a1
   let p4:=nn (fun hu=>k25 p2 hu p3)
   let p5:=fun hu=>k206 p4 hu
   let p6:=fun hu=>k521 hu a0 a1
   let p7:=nn (fun hu=>k47 hu p5 p6)
   let p8:=fun hu=>k107 p1 hu
   let p9:=fun hu=>k6 p1 hu
   let p10:=nn (fun hu=>k518 hu a0 a1)
   let p11:=fun hu=>k123 p10 hu
   let p12:=fun hu=>k449 hu a1
   let p13:=nn (fun hu=>k79 hu p11 p12)
   let p14:=fun hu=>k191 hu p13
   let p15:=fun hu=>k464 hu a1
   let p16:=nn (fun hu=>k21 p14 p15 hu)
   let p17:=fun hu=>k187 p16 hu
   let p18:=nn (fun hu=>k487 p0 p7 p8 p9 hu p17 a1)
   let p19:=fun hu=>k479 hu p16
   let p20:=fun hu=>k474 hu p16
   let p21:=nn (fun hu=>k68 p19 p20 hu)
   k270 p18 p21
  have k527:c 2 = 0 → c 4 ≠ 2 → c 32 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k101 a0 hu
   let p1:=fun hu=>k210 hu a3
   let p2:=nn (fun hu=>k25 p0 hu p1)
   let p3:=fun hu=>k206 p2 hu
   let p4:=nn (fun hu=>k47 hu p3 a2)
   let p5:=fun hu=>k313 p4 hu
   let p6:=nn (fun hu=>k526 hu a3)
   let p7:=fun hu=>k326 p6 hu
   let p8:=nn (fun hu=>k70 p5 p7 hu)
   let p9:=fun hu=>k273 hu p8
   let p10:=fun hu=>k6 a0 hu
   let p11:=fun hu=>k107 a0 hu
   let p12:=fun hu=>k333 hu a3
   let p13:=fun hu=>k379 hu p9 p10 p11 a1 p12
   let p14:=fun hu=>k104 a0 hu
   let p15:=fun hu=>k54 hu p6
   let p16:=nn (fun hu=>k487 a1 p4 p11 p10 p9 hu a3)
   let p17:=fun hu=>k187 hu p16
   let p18:=nn (fun hu=>k364 p8 p13 p14 p15 hu p17)
   let p19:=fun hu=>k268 p18 hu
   let p20:=fun hu=>k464 hu a3
   let p21:=nn (fun hu=>k21 hu p20 p17)
   let p22:=fun hu=>k188 p21 hu
   let p23:=fun hu=>k490 hu p22
   let p24:=fun hu=>k489 hu p21
   k68 p19 p23 p24
  have k528:c 32 ≠ 1 → c 4 ≠ 2 → c 32 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k527 hu a1 a2 a3
   let p1:=fun hu=>k210 hu a3
   let p2:=nn (fun hu=>k480 a0 hu p0 a2 p1)
   let p3:=fun hu=>k266 hu p2
   let p4:=nn (fun hu=>k47 hu a0 a2)
   let p5:=fun hu=>k313 p4 hu
   let p6:=nn (fun hu=>k526 hu a3)
   let p7:=fun hu=>k326 p6 hu
   let p8:=nn (fun hu=>k70 p5 p7 hu)
   let p9:=fun hu=>k273 hu p8
   let p10:=nn (fun hu=>k36 hu p3 p9)
   let p11:=fun hu=>k464 hu a3
   let p12:=fun hu=>k512 a0 hu a2 p0 a1 a3
   let p13:=nn (fun hu=>k21 hu p11 p12)
   let p14:=fun hu=>k188 p13 hu
   let p15:=fun hu=>k490 hu p14
   let p16:=fun hu=>k489 hu p13
   let p17:=nn (fun hu=>k68 hu p15 p16)
   k268 p10 p17
  have k529:c 12 = 0 → c 32 = 1 → c 4 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k515 a1 hu a3
   let p1:=fun hu=>k317 a1 hu
   let p2:=fun hu=>k191 a0 hu
   let p3:=fun hu=>k449 hu a3
   let p4:=nn (fun hu=>k79 p2 hu p3)
   let p5:=fun hu=>k254 hu p4
   let p6:=nn (fun hu=>k34 p0 p5 hu)
   let p7:=fun hu=>k249 p6 hu
   let p8:=fun hu=>k485 hu p0 p1 p7
   let p9:=nn (fun hu=>k11 p8 hu a2)
   let p10:=fun hu=>k185 a0 hu
   let p11:=nn (fun hu=>k64 p10 hu p7)
   k132 p9 p11
  have k530:c 4 ≠ 2 → c 32 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k528 hu a0 a1 a2)
   let p1:=fun hu=>k529 hu p0 a0 a2
   let p2:=fun hu=>k464 hu a2
   let p3:=nn (fun hu=>k21 p1 p2 hu)
   let p4:=fun hu=>k187 p3 hu
   let p5:=fun hu=>k511 p0 hu p4 a2
   let p6:=nn (fun hu=>k11 p5 hu a0)
   let p7:=fun hu=>k132 p6 hu
   let p8:=nn (fun hu=>k64 hu p7 p4)
   let p9:=fun hu=>k235 hu p8
   let p10:=fun hu=>k527 hu a0 a1 a2
   let p11:=fun hu=>k308 hu p0
   let p12:=fun hu=>k333 hu a2
   let p13:=fun hu=>k406 hu p10 p11 p7 a0 p12
   let p14:=fun hu=>k479 hu p3
   let p15:=fun hu=>k474 hu p3
   let p16:=nn (fun hu=>k68 p14 p15 hu)
   let p17:=fun hu=>k270 hu p16
   let p18:=nn (fun hu=>k36 p13 hu p17)
   let p19:=fun hu=>k233 hu p18
   let p20:=nn (fun hu=>k513 p3 a1 p10 hu a0 a2)
   let p21:=fun hu=>k329 hu p20
   let p22:=nn (fun hu=>k55 hu p21 p12)
   let p23:=fun hu=>k226 hu p22
   let p24:=fun hu=>k407 hu p23 p7 a0
   k31 p9 p19 p24
  have k531:c 18 ≠ 0 → c 32 = 1 → c 4 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k526 hu a3)
   let p1:=fun hu=>k120 hu p0
   let p2:=fun hu=>k130 a2 hu
   let p3:=nn (fun hu=>k29 a0 hu p2)
   let p4:=fun hu=>k230 p3 hu
   let p5:=fun hu=>k127 a2 hu
   let p6:=fun hu=>k212 hu a1
   let p7:=fun hu=>k333 hu a3
   let p8:=fun hu=>k484 a2 a0 p6 hu p7
   let p9:=nn (fun hu=>k523 a1 p4 p5 hu p8)
   let p10:=fun hu=>k173 hu p9
   let p11:=nn (fun hu=>k19 p10 p8 hu)
   let p12:=fun hu=>k115 hu p11
   let p13:=nn (fun hu=>k7 hu p1 p12)
   let p14:=nn (fun hu=>k498 a1 hu p4 p5)
   let p15:=fun hu=>k60 p14 hu
   let p16:=nn (fun hu=>k435 p3 p10 hu p15 p7)
   let p17:=fun hu=>k320 hu p16
   let p18:=fun hu=>k324 hu a3
   let p19:=nn (fun hu=>k51 hu p17 p18)
   k116 p13 p19
  have k532:c 32 = 1 → c 4 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k531 hu a0 a1 a2)
   let p1:=fun hu=>k206 hu a0
   let p2:=fun hu=>k210 hu a2
   let p3:=nn (fun hu=>k25 hu p1 p2)
   let p4:=fun hu=>k101 hu p3
   let p5:=fun hu=>k333 hu a2
   let p6:=nn (fun hu=>k482 p0 hu p4 p5)
   let p7:=fun hu=>k236 p6 hu
   let p8:=fun hu=>k133 a1 hu
   let p9:=nn (fun hu=>k64 hu p7 p8)
   let p10:=fun hu=>k185 hu p9
   let p11:=fun hu=>k464 hu a2
   let p12:=nn (fun hu=>k21 p10 p11 hu)
   let p13:=fun hu=>k479 hu p12
   let p14:=fun hu=>k474 hu p12
   let p15:=fun hu=>k308 hu a0
   let p16:=fun hu=>k226 p0 hu
   let p17:=nn (fun hu=>k55 p16 hu p5)
   let p18:=fun hu=>k329 p17 hu
   let p19:=fun hu=>k465 p15 hu p4 p18 a2
   let p20:=fun hu=>k233 p6 hu
   let p21:=nn (fun hu=>k36 p19 p20 hu)
   let p22:=fun hu=>k270 p21 hu
   k68 p13 p14 p22
  have k533:c 32 ≠ 2 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k530 hu a0 a1)
   let p1:=fun hu=>k532 hu p0 a1
   let p2:=nn (fun hu=>k47 hu p1 a0)
   let p3:=fun hu=>k310 p2 hu
   let p4:=fun hu=>k313 p2 hu
   let p5:=nn (fun hu=>k526 hu a1)
   let p6:=fun hu=>k326 p5 hu
   let p7:=nn (fun hu=>k70 p4 p6 hu)
   let p8:=fun hu=>k273 hu p7
   let p9:=nn (fun hu=>k496 p1 p8 hu a0 p0 a1)
   let p10:=fun hu=>k338 hu p9
   let p11:=nn (fun hu=>k59 p3 hu p10)
   let p12:=fun hu=>k177 hu p11
   let p13:=fun hu=>k194 hu p2
   let p14:=fun hu=>k198 hu p5
   let p15:=nn (fun hu=>k22 p13 p14 hu)
   let p16:=fun hu=>k175 hu p15
   let p17:=nn (fun hu=>k19 hu p12 p16)
   let p18:=fun hu=>k179 p17 hu
   let p19:=fun hu=>k346 hu p9
   let p20:=nn (fun hu=>k66 p18 hu p19)
   let p21:=fun hu=>k329 hu p20
   let p22:=fun hu=>k333 hu a1
   let p23:=nn (fun hu=>k55 hu p21 p22)
   let p24:=fun hu=>k226 hu p23
   let p25:=fun hu=>k130 p0 hu
   let p26:=fun hu=>k110 hu p23
   let p27:=fun hu=>k210 hu a1
   let p28:=fun hu=>k452 hu p26 p1 p27
   let p29:=fun hu=>k520 p24 p25 hu p28 p22
   let p30:=nn (fun hu=>k36 p29 hu p8)
   let p31:=nn (fun hu=>k480 p1 hu p26 a0 p27)
   k266 p30 p31
  have k534:c 44 = 1 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k526 hu a1)
   let p1:=fun hu=>k198 hu p0
   let p2:=nn (fun hu=>k533 hu a1)
   let p3:=fun hu=>k196 hu p2
   let p4:=nn (fun hu=>k22 hu p1 p3)
   let p5:=fun hu=>k173 hu p4
   let p6:=fun hu=>k180 hu a0
   let p7:=fun hu=>k320 hu a0
   let p8:=fun hu=>k324 hu a1
   let p9:=nn (fun hu=>k51 hu p7 p8)
   let p10:=fun hu=>k116 hu p9
   let p11:=fun hu=>k120 hu p0
   let p12:=nn (fun hu=>k7 p10 p11 hu)
   let p13:=fun hu=>k115 p12 hu
   k19 p5 p6 p13
  have k535:c 4 = 2 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k526 hu a1)
   let p1:=fun hu=>k198 hu p0
   let p2:=nn (fun hu=>k533 hu a1)
   let p3:=fun hu=>k196 hu p2
   let p4:=nn (fun hu=>k22 hu p1 p3)
   let p5:=fun hu=>k173 hu p4
   let p6:=fun hu=>k534 hu a1
   let p7:=fun hu=>k312 p2 hu
   let p8:=fun hu=>k333 hu a1
   let p9:=fun hu=>k435 hu p5 p6 p7 p8
   let p10:=fun hu=>k130 a0 hu
   let p11:=nn (fun hu=>k29 hu p9 p10)
   let p12:=fun hu=>k326 p0 hu
   let p13:=fun hu=>k315 p2 hu
   let p14:=nn (fun hu=>k70 hu p12 p13)
   let p15:=fun hu=>k271 hu p14
   let p16:=fun hu=>k309 hu p2
   let p17:=fun hu=>k491 a0 p9 p16 hu p8
   let p18:=fun hu=>k464 hu a1
   let p19:=nn (fun hu=>k21 p17 p18 hu)
   let p20:=fun hu=>k479 hu p19
   let p21:=fun hu=>k474 hu p19
   let p22:=nn (fun hu=>k68 p20 p21 hu)
   let p23:=fun hu=>k270 hu p22
   let p24:=nn (fun hu=>k36 p15 hu p23)
   let p25:=fun hu=>k233 hu p24
   let p26:=nn (fun hu=>k482 p11 p25 hu p8)
   let p27:=fun hu=>k266 p24 hu
   let p28:=nn (fun hu=>k44 hu p27 p16)
   k107 p26 p28
  have k536:c 12 = 2 → c 45 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k479 hu a0
   let p1:=fun hu=>k474 hu a0
   k68 p0 p1 a1
  have k537:c 2 = 0 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k533 hu a1)
   let p1:=fun hu=>k464 hu a1
   let p2:=nn (fun hu=>k526 hu a1)
   let p3:=fun hu=>k326 p2 hu
   let p4:=fun hu=>k315 p0 hu
   let p5:=nn (fun hu=>k70 hu p3 p4)
   let p6:=fun hu=>k271 hu p5
   let p7:=fun hu=>k107 a0 hu
   let p8:=fun hu=>k309 hu p0
   let p9:=nn (fun hu=>k44 p7 hu p8)
   let p10:=fun hu=>k266 hu p9
   let p11:=nn (fun hu=>k36 p6 p10 hu)
   let p12:=fun hu=>k270 p11 hu
   let p13:=fun hu=>k536 hu p12
   let p14:=nn (fun hu=>k21 hu p1 p13)
   let p15:=fun hu=>k191 p14 hu
   let p16:=fun hu=>k449 hu a1
   let p17:=nn (fun hu=>k79 p15 hu p16)
   let p18:=fun hu=>k254 hu p17
   let p19:=fun hu=>k534 hu a1
   let p20:=fun hu=>k198 hu p2
   let p21:=fun hu=>k196 hu p0
   let p22:=nn (fun hu=>k22 hu p20 p21)
   let p23:=fun hu=>k173 hu p22
   let p24:=fun hu=>k333 hu a1
   let p25:=nn (fun hu=>k493 p0 p18 p14 p19 hu p23 p24)
   let p26:=nn (fun hu=>k376 p25 p23 p19 hu)
   let p27:=fun hu=>k73 hu p26
   let p28:=fun hu=>k110 a0 hu
   let p29:=nn (fun hu=>k55 p28 hu p24)
   let p30:=fun hu=>k227 hu p29
   let p31:=fun hu=>k213 hu p0
   let p32:=fun hu=>k492 hu p27 p30 p31
   let p33:=fun hu=>k185 p14 hu
   let p34:=fun hu=>k104 a0 hu
   let p35:=fun hu=>k234 hu p11
   let p36:=nn (fun hu=>k31 p34 hu p35)
   let p37:=fun hu=>k236 p36 hu
   let p38:=nn (fun hu=>k64 p33 p37 hu)
   let p39:=fun hu=>k249 hu p38
   let p40:=nn (fun hu=>k34 hu p18 p39)
   let p41:=fun hu=>k250 p40 hu
   let p42:=fun hu=>k318 p0 hu
   let p43:=nn (fun hu=>k78 p41 hu p42)
   let p44:=fun hu=>k135 hu p43
   let p45:=fun hu=>k535 hu a1
   k11 p32 p44 p45
  have k538:c 12 = 0 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k533 hu a1)
   let p1:=fun hu=>k191 a0 hu
   let p2:=fun hu=>k449 hu a1
   let p3:=nn (fun hu=>k79 p1 hu p2)
   let p4:=fun hu=>k254 hu p3
   let p5:=fun hu=>k534 hu a1
   let p6:=nn (fun hu=>k526 hu a1)
   let p7:=fun hu=>k198 hu p6
   let p8:=fun hu=>k196 hu p0
   let p9:=nn (fun hu=>k22 hu p7 p8)
   let p10:=fun hu=>k173 hu p9
   let p11:=fun hu=>k333 hu a1
   let p12:=nn (fun hu=>k493 p0 p4 a0 p5 hu p10 p11)
   let p13:=nn (fun hu=>k376 p12 p10 p5 hu)
   let p14:=fun hu=>k73 hu p13
   let p15:=fun hu=>k312 p0 hu
   let p16:=fun hu=>k435 hu p10 p5 p15 p11
   let p17:=fun hu=>k213 hu p0
   let p18:=fun hu=>k492 hu p14 p16 p17
   let p19:=fun hu=>k535 hu a1
   let p20:=nn (fun hu=>k11 p18 hu p19)
   let p21:=fun hu=>k135 p20 hu
   let p22:=fun hu=>k318 p0 hu
   let p23:=nn (fun hu=>k78 hu p21 p22)
   let p24:=fun hu=>k250 hu p23
   let p25:=fun hu=>k185 a0 hu
   let p26:=fun hu=>k132 p20 hu
   let p27:=nn (fun hu=>k64 p25 p26 hu)
   let p28:=fun hu=>k249 hu p27
   k34 p24 p4 p28
  have k539:c 54 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k526 hu a0)
   let p1:=fun hu=>k198 hu p0
   let p2:=nn (fun hu=>k533 hu a0)
   let p3:=fun hu=>k196 hu p2
   let p4:=nn (fun hu=>k22 hu p1 p3)
   let p5:=fun hu=>k173 hu p4
   let p6:=fun hu=>k534 hu a0
   let p7:=fun hu=>k326 p0 hu
   let p8:=fun hu=>k315 p2 hu
   let p9:=nn (fun hu=>k70 hu p7 p8)
   let p10:=fun hu=>k271 hu p9
   let p11:=fun hu=>k538 hu a0
   let p12:=fun hu=>k464 hu a0
   let p13:=nn (fun hu=>k21 p11 p12 hu)
   let p14:=nn (fun hu=>k536 p13 hu)
   let p15:=fun hu=>k270 hu p14
   let p16:=nn (fun hu=>k36 p10 hu p15)
   let p17:=fun hu=>k233 hu p16
   let p18:=fun hu=>k537 hu a0
   let p19:=fun hu=>k333 hu a0
   let p20:=fun hu=>k482 hu p17 p18 p19
   let p21:=fun hu=>k312 p2 hu
   let p22:=fun hu=>k435 hu p5 p6 p21 p19
   let p23:=nn (fun hu=>k29 p20 p22 hu)
   let p24:=fun hu=>k231 p23 hu
   let p25:=fun hu=>k376 hu p5 p6 p24
   let p26:=nn (fun hu=>k59 hu p25 p21)
   let p27:=fun hu=>k336 p26 hu
   let p28:=fun hu=>k213 hu p2
   let p29:=fun hu=>k492 hu p27 p22 p28
   let p30:=fun hu=>k535 hu a0
   let p31:=nn (fun hu=>k11 p29 hu p30)
   let p32:=fun hu=>k225 p23 hu
   let p33:=nn (fun hu=>k31 hu p17 p32)
   let p34:=fun hu=>k235 p33 hu
   let p35:=fun hu=>k187 p13 hu
   let p36:=nn (fun hu=>k64 p34 hu p35)
   k132 p31 p36
  have k540:c 19 ≠ 1 → c 2 ≠ 0 → c 19 ≠ 0 → c 42 ≠ 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k31 a2 a0 hu)
   let p1:=nn (fun hu=>k407 p0 hu a3 a4)
   k482 p1 a0 a1 a5
  have k541:c 35 ≠ 1 → c 3 ≠ 1 → c 42 ≠ 1 → c 32 = 2 → c 44 ≠ 1 → c 4 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k184 a6 hu
   let p1:=nn (fun hu=>k53 hu a0 p0)
   let p2:=fun hu=>k119 hu p1
   let p3:=nn (fun hu=>k504 a6 a3 a2 a4 a5 a0 hu)
   let p4:=fun hu=>k118 hu p3
   k7 p2 a1 p4
  have k542:c 23 = 1 → c 19 ≠ 0 → c 42 ≠ 1 → c 31 ≠ 2 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k233 hu a0
   let p1:=nn (fun hu=>k540 p0 hu a1 a2 a4 a5)
   let p2:=fun hu=>k266 a0 hu
   let p3:=nn (fun hu=>k44 hu p2 a3)
   k107 p1 p3
  have k543:c 42 ≠ 1 → c 32 = 2 → c 44 ≠ 1 → c 4 ≠ 2 → c 36 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k187 a5 hu
   let p1:=nn (fun hu=>k64 hu a0 p0)
   let p2:=fun hu=>k235 hu p1
   let p3:=fun hu=>k309 hu a1
   let p4:=fun hu=>k542 hu p2 a0 p3 a3 a4
   let p5:=nn (fun hu=>k536 a5 hu)
   let p6:=fun hu=>k270 hu p5
   let p7:=nn (fun hu=>k36 hu p4 p6)
   let p8:=fun hu=>k271 p7 hu
   let p9:=fun hu=>k315 a1 hu
   let p10:=nn (fun hu=>k70 p8 hu p9)
   let p11:=fun hu=>k326 hu p10
   let p12:=nn (fun hu=>k541 p11 hu a0 a1 a2 a3 a5)
   let p13:=fun hu=>k123 p12 hu
   let p14:=fun hu=>k193 a5 hu
   let p15:=nn (fun hu=>k79 hu p13 p14)
   let p16:=fun hu=>k287 hu p15
   let p17:=nn (fun hu=>k504 a5 a1 a0 a2 a3 p11 hu)
   let p18:=fun hu=>k286 hu p17
   let p19:=nn (fun hu=>k39 p16 hu p18)
   let p20:=fun hu=>k282 p19 hu
   let p21:=fun hu=>k303 hu a1
   let p22:=nn (fun hu=>k43 hu p20 p21)
   let p23:=fun hu=>k321 p17 hu
   let p24:=nn (fun hu=>k66 hu a2 p23)
   let p25:=fun hu=>k328 hu p24
   let p26:=nn (fun hu=>k55 p25 hu a4)
   let p27:=fun hu=>k332 p26 hu
   let p28:=fun hu=>k539 hu
   let p29:=nn (fun hu=>k80 hu p27 p28)
   k304 p22 p29
  have k544:c 32 = 2 → c 11 ≠ 0 → c 44 ≠ 1 → c 4 ≠ 2 → c 18 ≠ 1 → c 36 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k543 hu a0 a2 a3 a5 a6)
   let p1:=fun hu=>k132 hu p0
   let p2:=nn (fun hu=>k11 hu p1 a3)
   let p3:=fun hu=>k213 hu a0
   let p4:=nn (fun hu=>k492 p2 hu a4 p3)
   let p5:=fun hu=>k336 hu p4
   let p6:=fun hu=>k73 p4 hu
   let p7:=fun hu=>k376 hu a1 a2 p6
   let p8:=fun hu=>k312 a0 hu
   k59 p5 p7 p8
  have k545:c 6 ≠ 1 → c 26 ≠ 0 → c 4 = 0 → c 21 ≠ 1 → c 32 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k193 a5 hu
   let p1:=fun hu=>k483 hu a1 a0 p0
   let p2:=nn (fun hu=>k34 p1 a3 hu)
   let p3:=fun hu=>k141 hu p2
   let p4:=nn (fun hu=>k12 hu a0 p3)
   let p5:=fun hu=>k187 a5 hu
   let p6:=nn (fun hu=>k485 a2 p1 hu p5)
   let p7:=fun hu=>k317 hu p6
   let p8:=nn (fun hu=>k47 hu p7 a4)
   k145 p4 p8
  have k546:c 54 = 1 → c 34 ≠ 2 → c 4 = 0 → c 21 ≠ 1 → c 32 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k323 hu a0
   let p1:=nn (fun hu=>k51 hu p0 a1)
   let p2:=fun hu=>k284 hu p1
   let p3:=nn (fun hu=>k545 hu p2 a2 a3 a4 a5)
   let p4:=fun hu=>k146 p3 hu
   let p5:=nn (fun hu=>k47 hu p4 a4)
   let p6:=fun hu=>k301 hu p5
   let p7:=fun hu=>k305 hu a0
   let p8:=fun hu=>k143 p3 hu
   let p9:=nn (fun hu=>k39 p2 p8 hu)
   let p10:=fun hu=>k283 p9 hu
   k43 p6 p7 p10
  have k547:c 54 = 0 → c 42 = 1 → c 32 ≠ 2 → c 4 ≠ 2 → c 36 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k208 hu a0
   let p1:=fun hu=>k132 hu a1
   let p2:=nn (fun hu=>k11 hu p1 a3)
   let p3:=fun hu=>k128 p2 hu
   let p4:=fun hu=>k236 hu a1
   let p5:=fun hu=>k378 hu p3 p4 a4
   let p6:=fun hu=>k331 hu a0
   let p7:=nn (fun hu=>k55 p6 hu a4)
   let p8:=fun hu=>k111 hu p7
   let p9:=nn (fun hu=>k5 p5 p8 hu)
   let p10:=fun hu=>k103 p9 hu
   let p11:=nn (fun hu=>k25 p0 hu p10)
   let p12:=nn (fun hu=>k379 a1 a5 p8 hu a3 a4)
   let p13:=fun hu=>k45 p12 hu
   let p14:=nn (fun hu=>k480 hu p13 p5 a2 p10)
   k206 p11 p14
  have k548:c 42 = 1 → c 32 ≠ 2 → c 44 ≠ 1 → c 4 ≠ 2 → c 36 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k536 a5 hu)
   let p1:=fun hu=>k270 hu p0
   let p2:=fun hu=>k547 hu a0 a1 a3 a4 p1
   let p3:=fun hu=>k533 a1 hu
   let p4:=nn (fun hu=>k80 p2 hu p3)
   let p5:=fun hu=>k332 hu p4
   let p6:=nn (fun hu=>k55 hu p5 a4)
   let p7:=fun hu=>k328 p6 hu
   let p8:=fun hu=>k132 hu a0
   let p9:=nn (fun hu=>k11 hu p8 a3)
   let p10:=fun hu=>k248 hu a0
   let p11:=nn (fun hu=>k546 p4 hu p9 p10 a1 a5)
   let p12:=fun hu=>k321 p11 hu
   k66 p7 a2 p12
  have k549:c 54 = 1 → c 19 ≠ 0 → c 42 ≠ 1 → c 32 ≠ 2 → c 4 ≠ 2 → c 36 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k209 hu a0
   let p1:=fun hu=>k332 hu a0
   let p2:=nn (fun hu=>k55 hu p1 a5)
   let p3:=fun hu=>k110 hu p2
   let p4:=nn (fun hu=>k540 hu p3 a1 a2 a4 a5)
   let p5:=fun hu=>k105 hu p4
   let p6:=nn (fun hu=>k5 p3 p5 hu)
   let p7:=fun hu=>k103 p6 hu
   let p8:=nn (fun hu=>k25 hu p0 p7)
   let p9:=fun hu=>k205 p8 hu
   let p10:=fun hu=>k233 p4 hu
   let p11:=nn (fun hu=>k36 hu p10 a6)
   let p12:=nn (fun hu=>k406 p11 p3 hu a2 a4 a5)
   let p13:=fun hu=>k308 p12 hu
   k47 p9 p13 a3
  have k550:c 32 = 0 → c 34 ≠ 0 → c 52 ≠ 1 → c 16 ≠ 1 → c 21 ≠ 0 → c 11 ≠ 0 → c 44 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k316 a0 hu
   let p1:=nn (fun hu=>k78 p0 a2 hu)
   let p2:=fun hu=>k252 hu p1
   let p3:=nn (fun hu=>k34 a4 hu p2)
   let p4:=fun hu=>k254 p3 hu
   let p5:=nn (fun hu=>k79 hu p4 a7)
   let p6:=fun hu=>k287 hu p5
   let p7:=fun hu=>k145 hu a0
   let p8:=fun hu=>k140 hu p3
   let p9:=nn (fun hu=>k12 p7 p8 hu)
   let p10:=fun hu=>k144 p9 hu
   let p11:=nn (fun hu=>k39 p6 hu p10)
   let p12:=fun hu=>k285 p11 hu
   let p13:=fun hu=>k122 hu p5
   let p14:=fun hu=>k310 a0 hu
   let p15:=fun hu=>k211 hu a0
   let p16:=nn (fun hu=>k26 p15 a3 hu)
   let p17:=fun hu=>k216 p16 hu
   let p18:=fun hu=>k376 hu a5 a6 p17
   let p19:=nn (fun hu=>k59 p14 p18 hu)
   let p20:=fun hu=>k178 hu p19
   let p21:=nn (fun hu=>k19 a5 hu p20)
   let p22:=fun hu=>k114 hu p21
   let p23:=nn (fun hu=>k7 p13 p22 hu)
   let p24:=fun hu=>k118 p23 hu
   k51 a1 p12 p24
  have k551:c 3 = 1 → c 13 ≠ 1 → c 11 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=nn (fun hu=>k53 hu p0 a3)
   let p2:=fun hu=>k197 hu p1
   let p3:=fun hu=>k114 a0 hu
   let p4:=nn (fun hu=>k19 a2 p3 hu)
   let p5:=fun hu=>k175 p4 hu
   k22 p2 a1 p5
  have k552:c 26 = 0 → c 6 ≠ 1 → c 21 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k287 a0 hu
   let p1:=nn (fun hu=>k79 p0 hu a3)
   let p2:=fun hu=>k254 hu p1
   let p3:=fun hu=>k142 hu a0
   let p4:=nn (fun hu=>k12 p3 a1 hu)
   let p5:=fun hu=>k141 p4 hu
   k34 a2 p2 p5
  have k553:c 11 ≠ 0 → c 44 ≠ 1 → c 4 ≠ 2 → c 18 ≠ 1 → c 36 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k544 hu a0 a1 a2 a3 a4 a5
   let p1:=fun hu=>k548 hu p0 a1 a2 a4 a5
   let p2:=fun hu=>k187 a5 hu
   let p3:=nn (fun hu=>k64 hu p1 p2)
   let p4:=fun hu=>k235 hu p3
   let p5:=nn (fun hu=>k536 a5 hu)
   let p6:=fun hu=>k270 hu p5
   let p7:=fun hu=>k549 hu p4 p1 p0 a2 a4 p6
   let p8:=fun hu=>k539 hu
   let p9:=nn (fun hu=>k80 hu p7 p8)
   let p10:=fun hu=>k322 hu p9
   let p11:=fun hu=>k131 hu p3
   let p12:=nn (fun hu=>k11 p11 hu a2)
   let p13:=fun hu=>k135 p12 hu
   let p14:=fun hu=>k126 p12 hu
   let p15:=fun hu=>k247 hu p3
   let p16:=fun hu=>k193 a5 hu
   let p17:=fun hu=>k550 hu p10 p13 p14 p15 a0 a1 p16
   let p18:=nn (fun hu=>k47 p17 hu p0)
   let p19:=fun hu=>k146 hu p18
   let p20:=fun hu=>k552 hu p19 p15 p16
   let p21:=fun hu=>k304 hu p9
   let p22:=fun hu=>k302 hu p18
   let p23:=nn (fun hu=>k43 p21 p22 hu)
   let p24:=fun hu=>k283 hu p23
   let p25:=nn (fun hu=>k39 p20 hu p24)
   let p26:=fun hu=>k288 p25 hu
   let p27:=nn (fun hu=>k79 hu p26 p16)
   let p28:=fun hu=>k122 hu p27
   let p29:=fun hu=>k195 hu p18
   let p30:=fun hu=>k184 a5 hu
   let p31:=fun hu=>k551 hu p29 a0 p30
   let p32:=fun hu=>k285 p25 hu
   let p33:=nn (fun hu=>k51 p10 p32 hu)
   let p34:=fun hu=>k118 hu p33
   k7 p28 p31 p34
  have k554:c 32 = 1 → c 34 ≠ 2 → c 44 ≠ 1 → c 4 ≠ 2 → c 36 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k146 hu a0
   let p1:=fun hu=>k49 a0 hu
   let p2:=fun hu=>k548 hu p1 a2 a3 a4 a5
   let p3:=fun hu=>k187 a5 hu
   let p4:=nn (fun hu=>k64 hu p2 p3)
   let p5:=fun hu=>k247 hu p4
   let p6:=fun hu=>k193 a5 hu
   let p7:=fun hu=>k552 hu p0 p5 p6
   let p8:=fun hu=>k235 hu p4
   let p9:=nn (fun hu=>k536 a5 hu)
   let p10:=fun hu=>k270 hu p9
   let p11:=fun hu=>k549 hu p8 p2 p1 a3 a4 p10
   let p12:=fun hu=>k533 p1 hu
   let p13:=nn (fun hu=>k80 hu p11 p12)
   let p14:=fun hu=>k322 hu p13
   let p15:=nn (fun hu=>k51 p14 hu a1)
   let p16:=fun hu=>k285 hu p15
   let p17:=fun hu=>k304 hu p13
   let p18:=fun hu=>k302 hu a0
   let p19:=nn (fun hu=>k43 p17 p18 hu)
   let p20:=fun hu=>k283 hu p19
   k39 p7 p16 p20
  have k555:c 42 = 0 → c 34 ≠ 2 → c 44 ≠ 1 → c 4 ≠ 2 → c 36 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k554 hu a1 a2 a3 a4 a5
   let p1:=fun hu=>k65 a0 hu
   let p2:=fun hu=>k543 p1 hu a2 a3 a4 a5
   let p3:=nn (fun hu=>k47 hu p0 p2)
   let p4:=fun hu=>k145 hu p3
   let p5:=fun hu=>k247 hu a0
   let p6:=fun hu=>k316 p3 hu
   let p7:=fun hu=>k131 hu a0
   let p8:=nn (fun hu=>k11 p7 hu a3)
   let p9:=fun hu=>k135 p8 hu
   let p10:=nn (fun hu=>k78 p6 p9 hu)
   let p11:=fun hu=>k252 hu p10
   let p12:=nn (fun hu=>k34 p5 hu p11)
   let p13:=fun hu=>k140 hu p12
   let p14:=nn (fun hu=>k12 p4 p13 hu)
   let p15:=fun hu=>k193 a5 hu
   let p16:=fun hu=>k552 hu p13 p5 p15
   let p17:=fun hu=>k235 hu a0
   let p18:=nn (fun hu=>k536 a5 hu)
   let p19:=fun hu=>k270 hu p18
   let p20:=fun hu=>k549 hu p17 p1 p2 a3 a4 p19
   let p21:=fun hu=>k539 hu
   let p22:=nn (fun hu=>k80 hu p20 p21)
   let p23:=fun hu=>k322 hu p22
   let p24:=nn (fun hu=>k51 p23 hu a1)
   let p25:=fun hu=>k285 hu p24
   let p26:=nn (fun hu=>k39 p16 p25 hu)
   k144 p14 p26
  have k556:c 44 ≠ 1 → c 4 ≠ 2 → c 18 ≠ 1 → c 36 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k553 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k173 p0 hu
   let p2:=fun hu=>k179 p0 hu
   let p3:=nn (fun hu=>k66 p2 a0 hu)
   let p4:=fun hu=>k321 hu p3
   let p5:=fun hu=>k555 hu p4 a0 a1 a3 a4
   let p6:=fun hu=>k187 a4 hu
   let p7:=nn (fun hu=>k64 p5 hu p6)
   let p8:=nn (fun hu=>k548 p7 hu a0 a1 a3 a4)
   let p9:=fun hu=>k196 hu p8
   let p10:=nn (fun hu=>k22 p1 hu p9)
   let p11:=fun hu=>k198 p10 hu
   let p12:=fun hu=>k184 a4 hu
   let p13:=nn (fun hu=>k53 hu p11 p12)
   let p14:=fun hu=>k309 hu p8
   let p15:=fun hu=>k132 hu p7
   let p16:=nn (fun hu=>k11 hu p15 a1)
   let p17:=fun hu=>k128 p16 hu
   let p18:=fun hu=>k236 hu p7
   let p19:=fun hu=>k378 hu p17 p18 a3
   let p20:=fun hu=>k457 hu p14 p19 p18
   let p21:=nn (fun hu=>k536 a4 hu)
   let p22:=fun hu=>k270 hu p21
   let p23:=nn (fun hu=>k36 p20 hu p22)
   let p24:=fun hu=>k272 p23 hu
   let p25:=fun hu=>k315 p8 hu
   let p26:=nn (fun hu=>k70 hu p24 p25)
   k325 p13 p26
  have k557:c 34 = 0 → c 11 ≠ 1 → c 32 = 2 → c 19 ≠ 1 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k309 hu a2
   let p1:=fun hu=>k322 a0 hu
   let p2:=fun hu=>k539 hu
   let p3:=nn (fun hu=>k80 p1 hu p2)
   let p4:=fun hu=>k209 hu p3
   let p5:=fun hu=>k207 hu a2
   let p6:=nn (fun hu=>k25 hu p4 p5)
   let p7:=fun hu=>k101 hu p6
   let p8:=fun hu=>k457 hu p0 p7 a3
   let p9:=nn (fun hu=>k536 a4 hu)
   let p10:=fun hu=>k270 hu p9
   let p11:=nn (fun hu=>k36 p8 hu p10)
   let p12:=fun hu=>k272 p11 hu
   let p13:=fun hu=>k315 a2 hu
   let p14:=nn (fun hu=>k70 hu p12 p13)
   let p15:=fun hu=>k325 hu p14
   let p16:=fun hu=>k184 a4 hu
   let p17:=nn (fun hu=>k53 p15 hu p16)
   let p18:=fun hu=>k198 hu p17
   let p19:=fun hu=>k196 hu a2
   let p20:=nn (fun hu=>k22 hu p18 p19)
   let p21:=fun hu=>k173 hu p20
   let p22:=fun hu=>k116 hu a0
   let p23:=fun hu=>k120 hu p17
   let p24:=nn (fun hu=>k7 p22 p23 hu)
   let p25:=fun hu=>k115 p24 hu
   k19 p21 a1 p25
  have k558:c 13 ≠ 1 → c 11 ≠ 0 → c 26 ≠ 2 → c 3 ≠ 2 → c 36 ≠ 1 → c 32 = 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k184 a6 hu
   let p1:=fun hu=>k551 hu a0 a1 p0
   let p2:=nn (fun hu=>k7 hu p1 a3)
   let p3:=fun hu=>k119 p2 hu
   let p4:=nn (fun hu=>k53 p3 hu p0)
   let p5:=fun hu=>k326 p4 hu
   let p6:=fun hu=>k315 a5 hu
   let p7:=nn (fun hu=>k70 hu p5 p6)
   let p8:=fun hu=>k271 hu p7
   let p9:=nn (fun hu=>k536 a6 hu)
   let p10:=fun hu=>k270 hu p9
   let p11:=nn (fun hu=>k36 p8 hu p10)
   let p12:=fun hu=>k266 p11 hu
   let p13:=fun hu=>k309 hu a5
   let p14:=nn (fun hu=>k44 hu p12 p13)
   let p15:=fun hu=>k107 hu p14
   let p16:=fun hu=>k122 p2 hu
   let p17:=fun hu=>k193 a6 hu
   let p18:=nn (fun hu=>k79 p16 hu p17)
   let p19:=fun hu=>k288 hu p18
   let p20:=nn (fun hu=>k39 hu p19 a2)
   let p21:=fun hu=>k281 p20 hu
   let p22:=fun hu=>k303 hu a5
   let p23:=nn (fun hu=>k43 p21 hu p22)
   let p24:=fun hu=>k305 p23 hu
   let p25:=fun hu=>k539 hu
   let p26:=nn (fun hu=>k80 hu p24 p25)
   let p27:=fun hu=>k208 hu p26
   let p28:=fun hu=>k207 hu a5
   let p29:=nn (fun hu=>k25 p27 hu p28)
   let p30:=fun hu=>k102 hu p29
   let p31:=fun hu=>k331 hu p26
   let p32:=nn (fun hu=>k55 p31 a4 hu)
   let p33:=fun hu=>k112 hu p32
   k5 p15 p30 p33
  have k559:c 35 = 0 → c 34 = 2 → c 32 = 2 → c 19 ≠ 1 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k119 hu a0
   let p1:=fun hu=>k118 hu a1
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k123 p2 hu
   let p4:=fun hu=>k193 a4 hu
   let p5:=nn (fun hu=>k79 hu p3 p4)
   let p6:=fun hu=>k287 hu p5
   let p7:=fun hu=>k286 hu a1
   let p8:=nn (fun hu=>k39 p6 hu p7)
   let p9:=fun hu=>k282 p8 hu
   let p10:=fun hu=>k303 hu a2
   let p11:=nn (fun hu=>k43 hu p9 p10)
   let p12:=fun hu=>k304 p11 hu
   let p13:=fun hu=>k325 a0 hu
   let p14:=fun hu=>k315 a2 hu
   let p15:=nn (fun hu=>k70 p13 hu p14)
   let p16:=fun hu=>k272 hu p15
   let p17:=nn (fun hu=>k536 a4 hu)
   let p18:=fun hu=>k270 hu p17
   let p19:=nn (fun hu=>k36 hu p16 p18)
   let p20:=fun hu=>k309 hu a2
   let p21:=nn (fun hu=>k457 p19 p20 hu a3)
   let p22:=fun hu=>k101 p21 hu
   let p23:=fun hu=>k207 hu a2
   let p24:=nn (fun hu=>k25 p22 hu p23)
   let p25:=fun hu=>k209 p24 hu
   let p26:=fun hu=>k324 a1 hu
   k80 p12 p25 p26
  have k560:c 44 = 1 → c 32 = 2 → c 19 ≠ 1 → c 12 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k180 hu a0
   let p1:=fun hu=>k557 hu p0 a1 a2 a3
   let p2:=fun hu=>k320 hu a0
   let p3:=nn (fun hu=>k51 p1 p2 hu)
   let p4:=fun hu=>k559 hu p3 a1 a2 a3
   let p5:=fun hu=>k184 a3 hu
   let p6:=nn (fun hu=>k53 p4 hu p5)
   let p7:=fun hu=>k120 hu p6
   let p8:=fun hu=>k118 hu p3
   let p9:=nn (fun hu=>k7 hu p7 p8)
   let p10:=fun hu=>k198 hu p6
   let p11:=fun hu=>k286 hu p3
   let p12:=fun hu=>k329 hu a0
   let p13:=nn (fun hu=>k558 p10 hu p11 p8 p12 a1 a3)
   k113 p9 p13
  have k561:c 35 = 1 → c 34 = 2 → c 32 = 2 → c 12 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k326 a0 hu
   let p1:=fun hu=>k315 a2 hu
   let p2:=nn (fun hu=>k70 hu p0 p1)
   let p3:=fun hu=>k271 hu p2
   let p4:=nn (fun hu=>k536 a3 hu)
   let p5:=fun hu=>k270 hu p4
   let p6:=nn (fun hu=>k36 p3 hu p5)
   let p7:=fun hu=>k233 hu p6
   let p8:=fun hu=>k266 p6 hu
   let p9:=fun hu=>k309 hu a2
   let p10:=nn (fun hu=>k44 hu p8 p9)
   let p11:=fun hu=>k107 hu p10
   let p12:=fun hu=>k198 hu a0
   let p13:=fun hu=>k120 hu a0
   let p14:=fun hu=>k118 hu a1
   let p15:=nn (fun hu=>k7 hu p13 p14)
   let p16:=fun hu=>k113 p15 hu
   let p17:=fun hu=>k286 hu a1
   let p18:=nn (fun hu=>k558 p12 p16 p17 p14 hu a2 a3)
   let p19:=fun hu=>k56 p18 hu
   let p20:=fun hu=>k482 hu p7 p11 p19
   let p21:=fun hu=>k227 hu p18
   let p22:=fun hu=>k329 p18 hu
   let p23:=nn (fun hu=>k556 p22 hu p21 p19 a3)
   let p24:=fun hu=>k130 p23 hu
   k29 p20 p21 p24
  have k562:c 34 = 2 → c 32 = 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k561 hu a0 a1 a2
   let p1:=fun hu=>k184 a2 hu
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k119 hu p2
   let p4:=fun hu=>k118 hu a0
   let p5:=nn (fun hu=>k7 p3 hu p4)
   let p6:=fun hu=>k123 p5 hu
   let p7:=fun hu=>k193 a2 hu
   let p8:=nn (fun hu=>k79 hu p6 p7)
   let p9:=fun hu=>k287 hu p8
   let p10:=fun hu=>k286 hu a0
   let p11:=nn (fun hu=>k39 p9 hu p10)
   let p12:=fun hu=>k282 p11 hu
   let p13:=fun hu=>k303 hu a1
   let p14:=nn (fun hu=>k43 hu p12 p13)
   let p15:=fun hu=>k304 p14 hu
   let p16:=fun hu=>k324 a0 hu
   let p17:=nn (fun hu=>k80 p15 hu p16)
   let p18:=fun hu=>k332 hu p17
   let p19:=fun hu=>k209 hu p17
   let p20:=fun hu=>k207 hu a1
   let p21:=nn (fun hu=>k25 hu p19 p20)
   let p22:=fun hu=>k101 hu p21
   let p23:=nn (fun hu=>k559 p2 a0 a1 hu a2)
   let p24:=fun hu=>k105 hu p23
   let p25:=nn (fun hu=>k5 p22 p24 hu)
   let p26:=fun hu=>k112 p25 hu
   let p27:=nn (fun hu=>k55 hu p18 p26)
   let p28:=fun hu=>k328 p27 hu
   let p29:=fun hu=>k321 a0 hu
   let p30:=nn (fun hu=>k66 p28 hu p29)
   let p31:=fun hu=>k345 p30 hu
   let p32:=fun hu=>k226 hu p27
   let p33:=fun hu=>k233 p23 hu
   let p34:=nn (fun hu=>k536 a2 hu)
   let p35:=fun hu=>k270 hu p34
   let p36:=nn (fun hu=>k36 hu p33 p35)
   let p37:=fun hu=>k309 hu a1
   let p38:=nn (fun hu=>k520 p32 hu p36 p37 p26)
   let p39:=fun hu=>k231 p38 hu
   let p40:=nn (fun hu=>k72 hu p31 p39)
   let p41:=fun hu=>k214 hu p40
   let p42:=fun hu=>k236 p23 hu
   let p43:=fun hu=>k187 a2 hu
   let p44:=nn (fun hu=>k64 hu p42 p43)
   let p45:=fun hu=>k131 hu p44
   let p46:=fun hu=>k130 hu p38
   let p47:=nn (fun hu=>k11 p45 hu p46)
   let p48:=fun hu=>k126 p47 hu
   let p49:=fun hu=>k213 hu a1
   k26 p41 p48 p49
  have k563:c 34 = 0 → c 35 ≠ 1 → c 32 = 2 → c 12 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k322 a0 hu
   let p1:=fun hu=>k526 a1 hu
   let p2:=nn (fun hu=>k80 p0 hu p1)
   let p3:=fun hu=>k332 hu p2
   let p4:=fun hu=>k209 hu p2
   let p5:=fun hu=>k207 hu a2
   let p6:=nn (fun hu=>k25 hu p4 p5)
   let p7:=fun hu=>k101 hu p6
   let p8:=fun hu=>k184 a3 hu
   let p9:=nn (fun hu=>k53 hu a1 p8)
   let p10:=fun hu=>k197 hu p9
   let p11:=fun hu=>k196 hu a2
   let p12:=nn (fun hu=>k22 p10 hu p11)
   let p13:=fun hu=>k174 hu p12
   let p14:=nn (fun hu=>k557 a0 p13 a2 hu a3)
   let p15:=fun hu=>k105 hu p14
   let p16:=nn (fun hu=>k5 p7 p15 hu)
   let p17:=fun hu=>k112 p16 hu
   let p18:=nn (fun hu=>k55 hu p3 p17)
   let p19:=fun hu=>k226 hu p18
   let p20:=fun hu=>k325 p9 hu
   let p21:=fun hu=>k315 a2 hu
   let p22:=nn (fun hu=>k70 p20 hu p21)
   let p23:=fun hu=>k272 hu p22
   let p24:=nn (fun hu=>k536 a3 hu)
   let p25:=fun hu=>k270 hu p24
   let p26:=nn (fun hu=>k36 hu p23 p25)
   let p27:=fun hu=>k309 hu a2
   let p28:=nn (fun hu=>k520 p19 hu p26 p27 p17)
   let p29:=fun hu=>k231 p28 hu
   let p30:=fun hu=>k116 hu a0
   let p31:=fun hu=>k52 a0 hu
   let p32:=nn (fun hu=>k459 p29 a2 hu p30 a1 p31)
   let p33:=fun hu=>k214 hu p32
   let p34:=fun hu=>k236 p14 hu
   let p35:=fun hu=>k187 a3 hu
   let p36:=nn (fun hu=>k64 hu p34 p35)
   let p37:=fun hu=>k131 hu p36
   let p38:=fun hu=>k130 hu p28
   let p39:=nn (fun hu=>k11 p37 hu p38)
   let p40:=fun hu=>k126 p39 hu
   let p41:=fun hu=>k213 hu a2
   k26 p33 p40 p41
  have k564:c 35 ≠ 1 → c 32 = 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k536 a2 hu)
   let p1:=fun hu=>k270 hu p0
   let p2:=fun hu=>k563 hu a0 a1 a2
   let p3:=fun hu=>k562 hu a1 a2
   let p4:=nn (fun hu=>k51 p2 hu p3)
   let p5:=fun hu=>k323 p4 hu
   let p6:=fun hu=>k526 a0 hu
   let p7:=nn (fun hu=>k80 hu p5 p6)
   let p8:=fun hu=>k208 hu p7
   let p9:=fun hu=>k207 hu a1
   let p10:=nn (fun hu=>k25 p8 hu p9)
   let p11:=fun hu=>k102 hu p10
   let p12:=fun hu=>k184 a2 hu
   let p13:=nn (fun hu=>k53 hu a0 p12)
   let p14:=fun hu=>k325 p13 hu
   let p15:=fun hu=>k315 a1 hu
   let p16:=nn (fun hu=>k70 p14 hu p15)
   let p17:=fun hu=>k272 hu p16
   let p18:=nn (fun hu=>k36 hu p17 p1)
   let p19:=fun hu=>k265 p18 hu
   let p20:=fun hu=>k320 p4 hu
   let p21:=fun hu=>k119 hu p13
   let p22:=nn (fun hu=>k460 a1 p20 hu p21 a0 p3)
   let p23:=fun hu=>k229 hu p22
   let p24:=fun hu=>k309 hu a1
   let p25:=fun hu=>k344 hu p22
   let p26:=nn (fun hu=>k66 p25 p20 hu)
   let p27:=fun hu=>k330 hu p26
   let p28:=nn (fun hu=>k520 p23 hu p18 p24 p27)
   let p29:=fun hu=>k130 hu p28
   let p30:=fun hu=>k379 hu p1 p11 p19 p29 p27
   k504 a2 a1 p30 p20 p29 a0 p3
  have k565:c 36 = 1 → c 32 = 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k227 hu a0
   let p1:=fun hu=>k329 a0 hu
   let p2:=fun hu=>k56 a0 hu
   let p3:=nn (fun hu=>k556 p1 hu p0 p2 a2)
   let p4:=fun hu=>k130 p3 hu
   let p5:=nn (fun hu=>k29 hu p0 p4)
   let p6:=nn (fun hu=>k564 hu a1 a2)
   let p7:=fun hu=>k326 p6 hu
   let p8:=fun hu=>k315 a1 hu
   let p9:=nn (fun hu=>k70 hu p7 p8)
   let p10:=fun hu=>k271 hu p9
   let p11:=nn (fun hu=>k536 a2 hu)
   let p12:=fun hu=>k270 hu p11
   let p13:=nn (fun hu=>k36 p10 hu p12)
   let p14:=fun hu=>k233 hu p13
   let p15:=nn (fun hu=>k482 p5 p14 hu p2)
   let p16:=fun hu=>k266 p13 hu
   let p17:=fun hu=>k309 hu a1
   let p18:=nn (fun hu=>k44 hu p16 p17)
   k107 p15 p18
  have k566:c 36 ≠ 2 → c 32 = 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k564 hu a1 a2)
   let p1:=fun hu=>k326 p0 hu
   let p2:=fun hu=>k315 a1 hu
   let p3:=nn (fun hu=>k70 hu p1 p2)
   let p4:=fun hu=>k271 hu p3
   let p5:=nn (fun hu=>k536 a2 hu)
   let p6:=fun hu=>k270 hu p5
   let p7:=nn (fun hu=>k36 p4 hu p6)
   let p8:=fun hu=>k233 hu p7
   let p9:=fun hu=>k560 hu a1 p8 a2
   let p10:=fun hu=>k198 hu p0
   let p11:=fun hu=>k196 hu a1
   let p12:=nn (fun hu=>k22 hu p10 p11)
   let p13:=fun hu=>k173 hu p12
   let p14:=fun hu=>k312 a1 hu
   let p15:=fun hu=>k435 hu p13 p9 p14 a0
   let p16:=nn (fun hu=>k556 p9 hu p15 a0 a2)
   let p17:=fun hu=>k565 hu a1 a2
   let p18:=nn (fun hu=>k55 hu p17 a0)
   let p19:=fun hu=>k226 hu p18
   let p20:=nn (fun hu=>k29 p19 p15 hu)
   k130 p16 p20
  have k567:c 32 = 2 → c 12 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k564 hu a0 a1)
   let p1:=fun hu=>k326 p0 hu
   let p2:=fun hu=>k315 a0 hu
   let p3:=nn (fun hu=>k70 hu p1 p2)
   let p4:=fun hu=>k271 hu p3
   let p5:=nn (fun hu=>k536 a1 hu)
   let p6:=fun hu=>k270 hu p5
   let p7:=nn (fun hu=>k36 p4 hu p6)
   let p8:=fun hu=>k266 p7 hu
   let p9:=fun hu=>k309 hu a0
   let p10:=nn (fun hu=>k44 hu p8 p9)
   let p11:=fun hu=>k107 hu p10
   let p12:=nn (fun hu=>k566 hu a0 a1)
   let p13:=fun hu=>k112 hu p12
   let p14:=nn (fun hu=>k5 p11 hu p13)
   let p15:=fun hu=>k102 p14 hu
   let p16:=fun hu=>k207 hu a0
   let p17:=nn (fun hu=>k25 hu p15 p16)
   let p18:=fun hu=>k233 hu p7
   let p19:=fun hu=>k560 hu a0 p18 a1
   let p20:=fun hu=>k330 p12 hu
   let p21:=nn (fun hu=>k66 hu p19 p20)
   let p22:=fun hu=>k319 hu p21
   let p23:=fun hu=>k562 hu a0 a1
   let p24:=nn (fun hu=>k51 p22 hu p23)
   let p25:=fun hu=>k323 p24 hu
   let p26:=fun hu=>k539 hu
   let p27:=nn (fun hu=>k80 hu p25 p26)
   k208 p17 p27
  have k568:c 32 = 1 → c 34 = 1 → c 48 ≠ 0 → c 18 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k285 hu a1
   let p1:=fun hu=>k323 a1 hu
   let p2:=fun hu=>k49 a0 hu
   let p3:=fun hu=>k533 p2 hu
   let p4:=nn (fun hu=>k80 hu p1 p3)
   let p5:=fun hu=>k304 hu p4
   let p6:=fun hu=>k302 hu a0
   let p7:=nn (fun hu=>k43 p5 p6 hu)
   let p8:=fun hu=>k283 hu p7
   let p9:=nn (fun hu=>k39 hu p0 p8)
   let p10:=fun hu=>k146 hu a0
   let p11:=fun hu=>k193 a4 hu
   let p12:=nn (fun hu=>k552 p9 p10 hu p11)
   let p13:=fun hu=>k247 p12 hu
   let p14:=fun hu=>k187 a4 hu
   let p15:=nn (fun hu=>k64 p13 hu p14)
   let p16:=fun hu=>k132 hu p15
   let p17:=fun hu=>k250 p12 hu
   let p18:=fun hu=>k317 a0 hu
   let p19:=nn (fun hu=>k78 p17 p18 hu)
   let p20:=fun hu=>k136 hu p19
   let p21:=nn (fun hu=>k11 hu p16 p20)
   let p22:=fun hu=>k128 p21 hu
   let p23:=nn (fun hu=>k29 p22 hu a3)
   let p24:=fun hu=>k230 p23 hu
   let p25:=fun hu=>k125 p21 hu
   let p26:=fun hu=>k212 hu a0
   let p27:=nn (fun hu=>k26 p25 p26 hu)
   let p28:=fun hu=>k216 p27 hu
   k72 a2 p24 p28
  have k569:c 48 = 1 → c 32 = 0 → c 34 ≠ 0 → c 11 ≠ 0 → c 44 ≠ 1 → c 18 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k230 hu a0
   let p1:=nn (fun hu=>k29 hu p0 a5)
   let p2:=fun hu=>k128 hu p1
   let p3:=fun hu=>k211 hu a1
   let p4:=fun hu=>k215 hu a0
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k127 hu p5
   let p7:=nn (fun hu=>k11 p2 hu p6)
   let p8:=fun hu=>k135 p7 hu
   let p9:=fun hu=>k193 a6 hu
   let p10:=nn (fun hu=>k550 a1 a2 p8 p4 hu a3 a4 p9)
   let p11:=fun hu=>k132 p7 hu
   let p12:=fun hu=>k187 a6 hu
   let p13:=nn (fun hu=>k64 hu p11 p12)
   k247 p10 p13
  have k570:c 34 = 1 → c 48 ≠ 0 → c 34 ≠ 0 → c 11 ≠ 0 → c 44 ≠ 1 → c 18 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k117 hu a0
   let p1:=fun hu=>k568 hu a0 a1 a5 a6
   let p2:=fun hu=>k567 hu a6
   let p3:=nn (fun hu=>k47 hu p1 p2)
   let p4:=fun hu=>k310 p3 hu
   let p5:=fun hu=>k569 hu p3 a2 a3 a4 a5 a6
   let p6:=nn (fun hu=>k72 a1 p5 hu)
   let p7:=fun hu=>k338 hu p6
   let p8:=nn (fun hu=>k59 p4 hu p7)
   let p9:=fun hu=>k177 hu p8
   let p10:=nn (fun hu=>k19 a3 p9 hu)
   let p11:=fun hu=>k115 hu p10
   let p12:=nn (fun hu=>k7 hu p0 p11)
   let p13:=fun hu=>k119 p12 hu
   let p14:=fun hu=>k194 hu p3
   let p15:=fun hu=>k175 p10 hu
   let p16:=nn (fun hu=>k22 p14 hu p15)
   let p17:=fun hu=>k198 p16 hu
   let p18:=fun hu=>k184 a6 hu
   k53 p13 p17 p18
  have k571:c 32 = 0 → c 48 = 2 → c 26 ≠ 2 → c 3 ≠ 2 → c 11 ≠ 0 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k194 hu a0
   let p1:=fun hu=>k310 a0 hu
   let p2:=fun hu=>k338 hu a1
   let p3:=nn (fun hu=>k59 p1 hu p2)
   let p4:=fun hu=>k177 hu p3
   let p5:=nn (fun hu=>k19 a4 p4 hu)
   let p6:=fun hu=>k175 p5 hu
   let p7:=nn (fun hu=>k22 p0 hu p6)
   let p8:=fun hu=>k198 p7 hu
   let p9:=fun hu=>k184 a5 hu
   let p10:=nn (fun hu=>k53 hu p8 p9)
   let p11:=fun hu=>k119 hu p10
   let p12:=nn (fun hu=>k7 p11 hu a3)
   let p13:=fun hu=>k123 p12 hu
   let p14:=fun hu=>k193 a5 hu
   let p15:=nn (fun hu=>k79 hu p13 p14)
   let p16:=fun hu=>k253 hu p15
   let p17:=fun hu=>k145 hu a0
   let p18:=fun hu=>k287 hu p15
   let p19:=nn (fun hu=>k39 p18 hu a2)
   let p20:=fun hu=>k143 hu p19
   let p21:=nn (fun hu=>k12 p17 p20 hu)
   let p22:=fun hu=>k141 p21 hu
   let p23:=nn (fun hu=>k34 p16 hu p22)
   let p24:=fun hu=>k251 p23 hu
   let p25:=fun hu=>k187 a5 hu
   let p26:=fun hu=>k485 hu p16 p24 p25
   let p27:=fun hu=>k211 hu a0
   let p28:=fun hu=>k216 hu a1
   let p29:=nn (fun hu=>k26 p27 hu p28)
   let p30:=fun hu=>k126 hu p29
   let p31:=nn (fun hu=>k11 p26 p30 hu)
   let p32:=fun hu=>k316 a0 hu
   let p33:=nn (fun hu=>k78 p32 p24 hu)
   k136 p31 p33
  have k572:c 48 = 2 → c 26 ≠ 2 → c 3 ≠ 2 → c 11 ≠ 0 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k571 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k567 hu a4
   let p2:=nn (fun hu=>k47 p0 hu p1)
   let p3:=fun hu=>k212 hu p2
   let p4:=fun hu=>k216 hu a0
   let p5:=nn (fun hu=>k26 hu p3 p4)
   let p6:=fun hu=>k125 hu p5
   let p7:=fun hu=>k195 hu p2
   let p8:=fun hu=>k184 a4 hu
   let p9:=fun hu=>k551 hu p7 a3 p8
   let p10:=nn (fun hu=>k7 hu p9 a2)
   let p11:=fun hu=>k122 p10 hu
   let p12:=fun hu=>k193 a4 hu
   let p13:=nn (fun hu=>k79 p11 hu p12)
   let p14:=fun hu=>k288 hu p13
   let p15:=nn (fun hu=>k39 hu p14 a1)
   let p16:=fun hu=>k146 hu p2
   let p17:=nn (fun hu=>k552 p15 p16 hu p12)
   let p18:=fun hu=>k247 p17 hu
   let p19:=fun hu=>k187 a4 hu
   let p20:=nn (fun hu=>k64 p18 hu p19)
   let p21:=fun hu=>k132 hu p20
   let p22:=fun hu=>k250 p17 hu
   let p23:=fun hu=>k317 p2 hu
   let p24:=nn (fun hu=>k78 p22 p23 hu)
   let p25:=fun hu=>k136 hu p24
   k11 p6 p21 p25
  have k573:c 44 ≠ 1 → c 36 = 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k330 a1 hu
   let p1:=nn (fun hu=>k66 hu a0 p0)
   let p2:=fun hu=>k344 p1 hu
   let p3:=fun hu=>k319 hu p1
   let p4:=fun hu=>k179 hu p1
   let p5:=fun hu=>k228 hu a1
   let p6:=fun hu=>k570 hu p2 p3 p4 a0 p5 a2
   let p7:=nn (fun hu=>k51 p3 p6 hu)
   let p8:=fun hu=>k286 hu p7
   let p9:=fun hu=>k118 hu p7
   let p10:=fun hu=>k572 hu p8 p9 p4 a2
   let p11:=nn (fun hu=>k72 p2 hu p10)
   let p12:=fun hu=>k230 hu p11
   let p13:=nn (fun hu=>k29 hu p12 p5)
   let p14:=fun hu=>k128 hu p13
   let p15:=fun hu=>k569 p11 hu p3 p4 a0 p5 a2
   let p16:=fun hu=>k567 hu a2
   let p17:=nn (fun hu=>k47 p15 hu p16)
   let p18:=fun hu=>k195 hu p17
   let p19:=fun hu=>k184 a2 hu
   let p20:=fun hu=>k551 hu p18 p4 p19
   let p21:=nn (fun hu=>k7 hu p20 p9)
   let p22:=fun hu=>k122 p21 hu
   let p23:=fun hu=>k193 a2 hu
   let p24:=nn (fun hu=>k79 p22 hu p23)
   let p25:=fun hu=>k288 hu p24
   let p26:=nn (fun hu=>k39 hu p25 p8)
   let p27:=fun hu=>k146 hu p17
   let p28:=nn (fun hu=>k552 p26 p27 hu p23)
   let p29:=fun hu=>k247 p28 hu
   let p30:=fun hu=>k187 a2 hu
   let p31:=nn (fun hu=>k64 p29 hu p30)
   let p32:=fun hu=>k132 hu p31
   let p33:=fun hu=>k250 p28 hu
   let p34:=fun hu=>k317 p17 hu
   let p35:=nn (fun hu=>k78 p33 p34 hu)
   let p36:=fun hu=>k136 hu p35
   k11 p14 p32 p36
  have k574:c 32 = 1 → c 4 ≠ 1 → c 48 ≠ 2 → c 44 = 1 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k180 hu a3
   let p1:=fun hu=>k311 a0 hu
   let p2:=fun hu=>k67 hu a3
   let p3:=fun hu=>k372 hu p1 p2 a2
   let p4:=nn (fun hu=>k19 hu p0 p3)
   let p5:=fun hu=>k113 hu p4
   let p6:=fun hu=>k176 p4 hu
   let p7:=fun hu=>k345 a3 hu
   let p8:=nn (fun hu=>k498 a0 p6 p7 hu)
   let p9:=fun hu=>k127 hu p8
   let p10:=nn (fun hu=>k11 hu a1 p9)
   let p11:=fun hu=>k317 a0 hu
   let p12:=fun hu=>k187 a4 hu
   let p13:=nn (fun hu=>k485 p10 hu p11 p12)
   let p14:=fun hu=>k253 p13 hu
   let p15:=fun hu=>k193 a4 hu
   let p16:=nn (fun hu=>k79 p14 hu p15)
   let p17:=fun hu=>k123 hu p16
   let p18:=nn (fun hu=>k7 p5 p17 hu)
   let p19:=fun hu=>k146 hu a0
   let p20:=nn (fun hu=>k483 p13 hu p19 p15)
   let p21:=fun hu=>k284 p20 hu
   let p22:=fun hu=>k320 hu a3
   let p23:=nn (fun hu=>k51 p21 p22 hu)
   k118 p18 p23
  have k575:c 34 = 2 → c 3 ≠ 0 → c 52 ≠ 0 → c 6 ≠ 0 → c 4 ≠ 1 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k118 hu a0
   let p1:=nn (fun hu=>k7 a1 hu p0)
   let p2:=fun hu=>k123 p1 hu
   let p3:=fun hu=>k193 a5 hu
   let p4:=nn (fun hu=>k79 hu p2 p3)
   let p5:=fun hu=>k253 hu p4
   let p6:=fun hu=>k287 hu p4
   let p7:=fun hu=>k286 hu a0
   let p8:=nn (fun hu=>k39 p6 hu p7)
   let p9:=fun hu=>k143 hu p8
   let p10:=nn (fun hu=>k12 a3 p9 hu)
   let p11:=fun hu=>k141 p10 hu
   let p12:=nn (fun hu=>k34 p5 hu p11)
   let p13:=fun hu=>k251 p12 hu
   let p14:=fun hu=>k187 a5 hu
   let p15:=fun hu=>k485 hu p5 p13 p14
   let p16:=nn (fun hu=>k11 p15 a4 hu)
   let p17:=nn (fun hu=>k78 a2 p13 hu)
   k136 p16 p17
  have k576:c 34 = 0 → c 52 ≠ 0 → c 30 ≠ 0 → c 6 ≠ 0 → c 4 ≠ 1 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k284 hu a0
   let p1:=fun hu=>k322 a0 hu
   let p2:=fun hu=>k539 hu
   let p3:=nn (fun hu=>k80 p1 hu p2)
   let p4:=fun hu=>k305 hu p3
   let p5:=nn (fun hu=>k43 a2 p4 hu)
   let p6:=fun hu=>k283 hu p5
   let p7:=nn (fun hu=>k39 p0 hu p6)
   let p8:=fun hu=>k143 hu p7
   let p9:=fun hu=>k193 a5 hu
   let p10:=fun hu=>k483 hu p0 p8 p9
   let p11:=nn (fun hu=>k12 a3 p8 hu)
   let p12:=fun hu=>k141 p11 hu
   let p13:=nn (fun hu=>k34 p10 hu p12)
   let p14:=fun hu=>k251 p13 hu
   let p15:=fun hu=>k187 a5 hu
   let p16:=fun hu=>k485 hu p10 p14 p15
   let p17:=nn (fun hu=>k11 p16 a4 hu)
   let p18:=nn (fun hu=>k78 a1 p14 hu)
   k136 p17 p18
  have k577:c 48 ≠ 2 → c 36 = 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k573 hu a1 a2)
   let p1:=fun hu=>k345 p0 hu
   let p2:=nn (fun hu=>k72 hu p1 a0)
   let p3:=fun hu=>k229 hu p2
   let p4:=fun hu=>k228 hu a1
   let p5:=nn (fun hu=>k29 p3 hu p4)
   let p6:=fun hu=>k129 hu p5
   let p7:=fun hu=>k574 hu p6 a0 p0 a2
   let p8:=fun hu=>k567 hu a2
   let p9:=nn (fun hu=>k47 hu p7 p8)
   let p10:=fun hu=>k194 hu p9
   let p11:=fun hu=>k316 p9 hu
   let p12:=fun hu=>k301 hu p9
   let p13:=fun hu=>k145 hu p9
   let p14:=fun hu=>k576 hu p11 p12 p13 p6 a2
   let p15:=fun hu=>k320 hu p0
   let p16:=nn (fun hu=>k51 p14 p15 hu)
   let p17:=nn (fun hu=>k575 p16 hu p11 p13 p6 a2)
   let p18:=fun hu=>k119 p17 hu
   let p19:=fun hu=>k184 a2 hu
   let p20:=nn (fun hu=>k53 p18 hu p19)
   let p21:=fun hu=>k198 hu p20
   let p22:=fun hu=>k113 p17 hu
   let p23:=fun hu=>k180 hu p0
   let p24:=nn (fun hu=>k19 p22 p23 hu)
   let p25:=fun hu=>k175 p24 hu
   k22 p10 p21 p25
  have k578:c 34 = 2 → c 36 = 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k577 hu a1 a2)
   let p1:=fun hu=>k286 hu a0
   let p2:=fun hu=>k118 hu a0
   let p3:=nn (fun hu=>k572 p0 p1 p2 hu a2)
   let p4:=fun hu=>k113 hu p3
   let p5:=fun hu=>k176 p3 hu
   let p6:=fun hu=>k74 hu p0
   let p7:=fun hu=>k216 hu p0
   let p8:=fun hu=>k498 hu p5 p6 p7
   let p9:=fun hu=>k567 hu a2
   let p10:=nn (fun hu=>k47 hu p8 p9)
   let p11:=fun hu=>k316 p10 hu
   let p12:=fun hu=>k145 hu p10
   let p13:=nn (fun hu=>k575 a0 p4 p11 p12 hu a2)
   let p14:=fun hu=>k211 hu p10
   let p15:=nn (fun hu=>k26 p14 hu p7)
   k126 p13 p15
  have k579:c 32 = 1 → c 3 ≠ 0 → c 16 ≠ 2 → c 48 ≠ 1 → c 11 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k195 hu a0
   let p1:=nn (fun hu=>k523 a0 a3 a2 hu a4)
   let p2:=fun hu=>k173 hu p1
   let p3:=fun hu=>k551 hu p0 p2 a5
   let p4:=nn (fun hu=>k7 a1 p3 hu)
   let p5:=nn (fun hu=>k19 p2 a4 hu)
   k115 p4 p5
  have k580:c 36 = 2 → c 12 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k573 hu a0 a1)
   let p1:=fun hu=>k320 hu p0
   let p2:=fun hu=>k578 hu a0 a1
   let p3:=nn (fun hu=>k51 hu p1 p2)
   let p4:=fun hu=>k116 hu p3
   let p5:=nn (fun hu=>k577 hu a0 a1)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k74 hu p5
   let p8:=fun hu=>k180 hu p0
   let p9:=fun hu=>k184 a1 hu
   let p10:=fun hu=>k579 hu p4 p6 p7 p8 p9
   let p11:=fun hu=>k567 hu a1
   let p12:=nn (fun hu=>k47 hu p10 p11)
   let p13:=fun hu=>k316 p12 hu
   let p14:=fun hu=>k301 hu p12
   let p15:=fun hu=>k145 hu p12
   let p16:=nn (fun hu=>k576 p3 p13 p14 p15 hu a1)
   let p17:=fun hu=>k211 hu p12
   let p18:=nn (fun hu=>k26 p17 hu p6)
   k126 p16 p18
  have k581:c 48 = 2 → c 3 ≠ 0 → c 32 = 0 → c 12 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k316 a2 hu
   let p1:=fun hu=>k301 hu a2
   let p2:=fun hu=>k145 hu a2
   let p3:=fun hu=>k211 hu a2
   let p4:=fun hu=>k216 hu a0
   let p5:=nn (fun hu=>k26 p3 hu p4)
   let p6:=fun hu=>k126 hu p5
   let p7:=fun hu=>k576 hu p0 p1 p2 p6 a3
   let p8:=fun hu=>k575 hu a1 p0 p2 p6 a3
   let p9:=nn (fun hu=>k51 p7 hu p8)
   let p10:=fun hu=>k73 hu a0
   let p11:=fun hu=>k320 p9 hu
   let p12:=fun hu=>k231 hu a0
   let p13:=nn (fun hu=>k570 p9 p10 p7 hu p11 p12 a3)
   let p14:=fun hu=>k346 hu a0
   let p15:=nn (fun hu=>k66 hu p11 p14)
   k179 p13 p15
  have k582:c 16 = 1 → c 3 ≠ 0 → c 32 = 0 → c 12 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k316 a2 hu
   let p1:=fun hu=>k301 hu a2
   let p2:=fun hu=>k145 hu a2
   let p3:=fun hu=>k126 hu a0
   let p4:=fun hu=>k576 hu p0 p1 p2 p3 a3
   let p5:=fun hu=>k575 hu a1 p0 p2 p3 a3
   let p6:=nn (fun hu=>k51 p4 hu p5)
   let p7:=fun hu=>k320 p6 hu
   let p8:=fun hu=>k323 p6 hu
   let p9:=fun hu=>k48 a2 hu
   let p10:=fun hu=>k533 p9 hu
   let p11:=nn (fun hu=>k80 hu p8 p10)
   let p12:=fun hu=>k331 hu p11
   let p13:=fun hu=>k580 hu a3
   let p14:=nn (fun hu=>k55 p12 hu p13)
   let p15:=fun hu=>k227 hu p14
   let p16:=nn (fun hu=>k556 p7 hu p15 p13 a3)
   let p17:=fun hu=>k215 a0 hu
   let p18:=fun hu=>k581 hu a1 a2 a3
   let p19:=nn (fun hu=>k72 hu p17 p18)
   let p20:=fun hu=>k229 hu p19
   let p21:=nn (fun hu=>k29 p20 p15 hu)
   k130 p16 p21
  have k583:c 44 ≠ 1 → c 4 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k580 hu a2
   let p1:=nn (fun hu=>k556 a0 a1 hu p0 a2)
   let p2:=fun hu=>k224 p1 hu
   let p3:=fun hu=>k30 hu p1
   let p4:=fun hu=>k378 hu p3 p2 p0
   let p5:=fun hu=>k567 hu a2
   let p6:=fun hu=>k548 hu p5 a0 a1 p0 a2
   let p7:=fun hu=>k187 a2 hu
   let p8:=nn (fun hu=>k64 hu p6 p7)
   let p9:=fun hu=>k235 hu p8
   k540 p2 p4 p9 p6 a1 p0
  have k584:c 42 ≠ 1 → c 4 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k583 hu a1 a2)
   let p1:=fun hu=>k329 hu p0
   let p2:=fun hu=>k580 hu a2
   let p3:=nn (fun hu=>k55 hu p1 p2)
   let p4:=fun hu=>k187 a2 hu
   let p5:=nn (fun hu=>k64 hu a0 p4)
   let p6:=fun hu=>k235 hu p5
   let p7:=fun hu=>k567 hu a2
   let p8:=nn (fun hu=>k536 a2 hu)
   let p9:=fun hu=>k270 hu p8
   let p10:=fun hu=>k549 hu p6 a0 p7 a1 p2 p9
   let p11:=fun hu=>k539 hu
   let p12:=nn (fun hu=>k80 hu p10 p11)
   k331 p3 p12
  have k585:c 3 ≠ 0 → c 32 = 0 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k316 a1 hu
   let p1:=fun hu=>k301 hu a1
   let p2:=fun hu=>k145 hu a1
   let p3:=fun hu=>k211 hu a1
   let p4:=fun hu=>k582 hu a0 a1 a2
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k127 hu p5
   let p7:=nn (fun hu=>k584 hu p6 a2)
   let p8:=fun hu=>k132 hu p7
   let p9:=fun hu=>k576 hu p0 p1 p2 p8 a2
   let p10:=nn (fun hu=>k583 hu p6 a2)
   let p11:=fun hu=>k320 hu p10
   let p12:=fun hu=>k575 hu a0 p0 p2 p8 a2
   k51 p9 p11 p12
  have k586:c 32 = 0 → c 12 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k585 hu a0 a1)
   let p1:=fun hu=>k116 p0 hu
   let p2:=fun hu=>k113 p0 hu
   let p3:=fun hu=>k194 hu a0
   let p4:=fun hu=>k119 p0 hu
   let p5:=fun hu=>k184 a1 hu
   let p6:=nn (fun hu=>k53 p4 hu p5)
   let p7:=fun hu=>k198 hu p6
   let p8:=nn (fun hu=>k22 p3 p7 hu)
   let p9:=fun hu=>k175 hu p8
   let p10:=nn (fun hu=>k19 p2 hu p9)
   let p11:=fun hu=>k180 p10 hu
   let p12:=nn (fun hu=>k583 p11 hu a1)
   let p13:=fun hu=>k130 p12 hu
   let p14:=fun hu=>k569 hu a0 p1 p2 p11 p13 a1
   let p15:=fun hu=>k310 a0 hu
   let p16:=fun hu=>k177 p10 hu
   let p17:=nn (fun hu=>k59 p15 p16 hu)
   let p18:=fun hu=>k338 p17 hu
   let p19:=nn (fun hu=>k72 hu p14 p18)
   let p20:=fun hu=>k229 hu p19
   let p21:=nn (fun hu=>k29 p20 hu p13)
   let p22:=fun hu=>k227 p21 hu
   let p23:=fun hu=>k580 hu a1
   let p24:=nn (fun hu=>k55 hu p22 p23)
   let p25:=fun hu=>k331 p24 hu
   let p26:=fun hu=>k344 hu p19
   let p27:=nn (fun hu=>k66 p26 p11 hu)
   let p28:=fun hu=>k321 hu p27
   let p29:=nn (fun hu=>k51 p1 hu p28)
   let p30:=fun hu=>k323 p29 hu
   let p31:=fun hu=>k48 a0 hu
   let p32:=fun hu=>k533 p31 hu
   k80 p25 p30 p32
  have k587:c 54 = 0 → c 4 = 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k586 hu a2
   let p1:=fun hu=>k567 hu a2
   let p2:=nn (fun hu=>k47 p0 hu p1)
   let p3:=fun hu=>k146 hu p2
   let p4:=fun hu=>k317 p2 hu
   let p5:=fun hu=>k136 a1 hu
   let p6:=nn (fun hu=>k78 hu p4 p5)
   let p7:=fun hu=>k250 hu p6
   let p8:=fun hu=>k193 a2 hu
   let p9:=fun hu=>k552 hu p3 p7 p8
   let p10:=fun hu=>k304 hu a0
   let p11:=fun hu=>k302 hu p2
   let p12:=nn (fun hu=>k43 p10 p11 hu)
   let p13:=fun hu=>k283 hu p12
   let p14:=nn (fun hu=>k39 p9 hu p13)
   let p15:=fun hu=>k288 p14 hu
   let p16:=nn (fun hu=>k79 hu p15 p8)
   let p17:=fun hu=>k122 hu p16
   let p18:=fun hu=>k195 hu p2
   let p19:=fun hu=>k331 hu a0
   let p20:=fun hu=>k580 hu a2
   let p21:=nn (fun hu=>k55 p19 hu p20)
   let p22:=fun hu=>k329 p21 hu
   let p23:=fun hu=>k322 hu a0
   let p24:=fun hu=>k212 hu p2
   let p25:=fun hu=>k127 a1 hu
   let p26:=nn (fun hu=>k26 hu p24 p25)
   let p27:=fun hu=>k214 p26 hu
   let p28:=fun hu=>k130 a1 hu
   let p29:=fun hu=>k568 p2 hu p27 p28 a2
   let p30:=nn (fun hu=>k51 p23 p29 hu)
   let p31:=fun hu=>k321 p30 hu
   let p32:=nn (fun hu=>k66 hu p22 p31)
   let p33:=fun hu=>k179 hu p32
   let p34:=fun hu=>k184 a2 hu
   let p35:=fun hu=>k551 hu p18 p33 p34
   let p36:=fun hu=>k118 hu p30
   k7 p17 p35 p36
  have k588:c 4 = 2 → c 12 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k586 hu a1
   let p1:=fun hu=>k567 hu a1
   let p2:=nn (fun hu=>k47 p0 hu p1)
   let p3:=fun hu=>k212 hu p2
   let p4:=fun hu=>k127 a0 hu
   let p5:=nn (fun hu=>k26 hu p3 p4)
   let p6:=fun hu=>k214 p5 hu
   let p7:=fun hu=>k587 hu a0 a1
   let p8:=fun hu=>k535 a0 hu
   let p9:=nn (fun hu=>k80 p7 hu p8)
   let p10:=fun hu=>k332 hu p9
   let p11:=fun hu=>k580 hu a1
   let p12:=nn (fun hu=>k55 hu p10 p11)
   let p13:=fun hu=>k226 hu p12
   let p14:=fun hu=>k130 a0 hu
   let p15:=nn (fun hu=>k29 p13 hu p14)
   let p16:=fun hu=>k230 p15 hu
   let p17:=nn (fun hu=>k72 p6 p16 hu)
   let p18:=fun hu=>k484 a0 p13 p3 hu p11
   let p19:=fun hu=>k184 a1 hu
   let p20:=nn (fun hu=>k579 p2 hu p4 p16 p18 p19)
   let p21:=fun hu=>k9 p20 hu
   let p22:=fun hu=>k113 p20 hu
   let p23:=nn (fun hu=>k572 p17 hu p21 p22 a1)
   let p24:=fun hu=>k116 p20 hu
   let p25:=fun hu=>k323 hu p9
   let p26:=nn (fun hu=>k51 p24 p25 hu)
   k286 p23 p26
  have k589:c 12 = 2 → False :=fun a0=>
   let p0:=fun hu=>k588 hu a0
   let p1:=nn (fun hu=>k584 hu p0 a0)
   let p2:=fun hu=>k132 hu p1
   let p3:=nn (fun hu=>k11 hu p2 p0)
   let p4:=fun hu=>k125 p3 hu
   let p5:=fun hu=>k586 hu a0
   let p6:=fun hu=>k567 hu a0
   let p7:=nn (fun hu=>k47 p5 hu p6)
   let p8:=fun hu=>k212 hu p7
   let p9:=nn (fun hu=>k583 hu p0 a0)
   let p10:=nn (fun hu=>k574 p7 p2 hu p9 a0)
   let p11:=fun hu=>k216 hu p10
   k26 p4 p8 p11
  have k590:c 32 = 2 → c 52 ≠ 0 → c 26 ≠ 2 → c 53 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k303 hu a0
   let p1:=nn (fun hu=>k43 hu a4 p0)
   let p2:=fun hu=>k281 hu p1
   let p3:=nn (fun hu=>k39 p2 hu a2)
   let p4:=fun hu=>k143 hu p3
   let p5:=fun hu=>k147 hu a0
   let p6:=nn (fun hu=>k12 hu p4 p5)
   let p7:=fun hu=>k139 p6 hu
   let p8:=fun hu=>k318 a0 hu
   let p9:=nn (fun hu=>k78 a1 hu p8)
   let p10:=fun hu=>k251 hu p9
   let p11:=fun hu=>k288 p3 hu
   let p12:=nn (fun hu=>k79 a3 p11 hu)
   let p13:=fun hu=>k255 hu p12
   k34 p7 p10 p13
  have k591:c 4 = 0 → c 32 ≠ 0 → c 11 = 2 → c 26 ≠ 2 → c 53 ≠ 0 → c 44 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k125 a0 hu
   let p1:=fun hu=>k134 a0 hu
   let p2:=fun hu=>k590 hu p1 a3 a4 a6
   let p3:=nn (fun hu=>k47 a1 hu p2)
   let p4:=fun hu=>k212 hu p3
   let p5:=nn (fun hu=>k26 p0 p4 hu)
   let p6:=fun hu=>k311 p3 hu
   let p7:=nn (fun hu=>k372 a2 p6 a5 hu)
   k216 p5 p7
  have k592:c 32 ≠ 0 → c 11 = 2 → c 48 ≠ 1 → c 26 ≠ 2 → c 53 ≠ 0 → c 44 ≠ 0 → c 18 ≠ 0 → c 30 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k591 hu a0 a1 a3 a4 a5 a7
   let p1:=nn (fun hu=>k11 p0 hu a8)
   let p2:=fun hu=>k129 p1 hu
   let p3:=nn (fun hu=>k29 a6 p2 hu)
   let p4:=fun hu=>k231 p3 hu
   let p5:=nn (fun hu=>k72 hu a2 p4)
   let p6:=fun hu=>k214 hu p5
   let p7:=fun hu=>k126 p1 hu
   let p8:=nn (fun hu=>k26 p6 p7 hu)
   let p9:=nn (fun hu=>k372 a1 hu a5 p4)
   let p10:=fun hu=>k311 hu p9
   let p11:=nn (fun hu=>k47 a0 p10 hu)
   k213 p8 p11
  have k593:c 3 = 0 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k332 hu a1
   let p2:=nn (fun hu=>k55 hu p1 a3)
   let p3:=fun hu=>k328 p2 hu
   let p4:=fun hu=>k116 a0 hu
   let p5:=fun hu=>k323 hu a1
   let p6:=nn (fun hu=>k51 p4 p5 hu)
   let p7:=fun hu=>k321 p6 hu
   let p8:=nn (fun hu=>k66 p3 hu p7)
   let p9:=fun hu=>k180 hu p8
   let p10:=nn (fun hu=>k19 p0 p9 hu)
   let p11:=fun hu=>k345 p8 hu
   let p12:=fun hu=>k286 hu p6
   let p13:=fun hu=>k122 a0 hu
   let p14:=fun hu=>k226 hu p2
   let p15:=fun hu=>k305 hu a1
   let p16:=nn (fun hu=>k592 hu p10 p11 p12 p13 p3 p14 p15 a2)
   let p17:=fun hu=>k313 p16 hu
   let p18:=fun hu=>k119 a0 hu
   let p19:=fun hu=>k194 hu p16
   let p20:=fun hu=>k175 p10 hu
   let p21:=nn (fun hu=>k22 p19 hu p20)
   let p22:=fun hu=>k198 p21 hu
   let p23:=nn (fun hu=>k53 p18 p22 hu)
   let p24:=fun hu=>k327 p23 hu
   let p25:=nn (fun hu=>k70 p17 hu p24)
   let p26:=fun hu=>k272 hu p25
   let p27:=fun hu=>k307 hu p16
   let p28:=fun hu=>k110 hu p2
   let p29:=fun hu=>k205 hu p16
   let p30:=fun hu=>k209 hu a1
   let p31:=nn (fun hu=>k25 p29 p30 hu)
   let p32:=fun hu=>k103 hu p31
   let p33:=nn (fun hu=>k5 p28 hu p32)
   let p34:=fun hu=>k108 p33 hu
   let p35:=nn (fun hu=>k44 p27 p34 hu)
   let p36:=fun hu=>k267 hu p35
   let p37:=nn (fun hu=>k36 hu p26 p36)
   let p38:=fun hu=>k268 p37 hu
   let p39:=nn (fun hu=>k406 p37 p28 p34 hu a2 a3)
   let p40:=fun hu=>k186 hu p39
   let p41:=fun hu=>k589 hu
   let p42:=nn (fun hu=>k21 hu p40 p41)
   let p43:=fun hu=>k188 p42 hu
   let p44:=fun hu=>k490 hu p43
   let p45:=fun hu=>k489 hu p42
   k68 p38 p44 p45
  have k594:c 23 = 0 → c 31 ≠ 1 → c 2 ≠ 0 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=nn (fun hu=>k406 a0 a2 a1 hu a3 a4)
   let p2:=fun hu=>k186 hu p1
   let p3:=fun hu=>k589 hu
   let p4:=nn (fun hu=>k21 hu p2 p3)
   let p5:=fun hu=>k188 p4 hu
   let p6:=fun hu=>k490 hu p5
   let p7:=fun hu=>k489 hu p4
   k68 p0 p6 p7
  have k595:c 32 = 0 → c 35 ≠ 1 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k332 hu a2
   let p1:=nn (fun hu=>k55 hu p0 a4)
   let p2:=fun hu=>k110 hu p1
   let p3:=fun hu=>k205 hu a0
   let p4:=fun hu=>k209 hu a2
   let p5:=nn (fun hu=>k25 p3 p4 hu)
   let p6:=fun hu=>k103 hu p5
   let p7:=nn (fun hu=>k5 p2 hu p6)
   let p8:=fun hu=>k108 p7 hu
   let p9:=fun hu=>k594 hu p8 p2 a3 a4
   let p10:=fun hu=>k307 hu a0
   let p11:=nn (fun hu=>k44 p10 p8 hu)
   let p12:=fun hu=>k267 hu p11
   let p13:=nn (fun hu=>k36 p9 hu p12)
   let p14:=fun hu=>k269 p13 hu
   let p15:=fun hu=>k451 p14 hu
   let p16:=fun hu=>k586 a0 hu
   let p17:=nn (fun hu=>k21 hu p15 p16)
   let p18:=fun hu=>k182 p17 hu
   let p19:=fun hu=>k313 a0 hu
   let p20:=fun hu=>k272 p13 hu
   let p21:=nn (fun hu=>k70 p19 p20 hu)
   let p22:=fun hu=>k327 hu p21
   k53 p18 a1 p22
  have k596:c 32 = 2 → c 53 ≠ 0 → c 48 ≠ 1 → c 26 ≠ 2 → c 18 ≠ 0 → c 30 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k590 a0 hu a3 a1 a5)
   let p1:=fun hu=>k134 hu p0
   let p2:=nn (fun hu=>k11 p1 hu a6)
   let p3:=fun hu=>k126 p2 hu
   let p4:=fun hu=>k213 hu a0
   let p5:=nn (fun hu=>k26 hu p3 p4)
   let p6:=fun hu=>k214 p5 hu
   let p7:=fun hu=>k129 p2 hu
   let p8:=nn (fun hu=>k29 a4 p7 hu)
   let p9:=fun hu=>k231 p8 hu
   k72 p6 a2 p9
  have k597:c 53 ≠ 0 → c 34 = 2 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k593 hu a2 a3 a4
   let p1:=fun hu=>k118 hu a1
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k120 p2 hu
   let p4:=fun hu=>k114 p2 hu
   let p5:=fun hu=>k595 hu p3 a2 a3 a4
   let p6:=fun hu=>k332 hu a2
   let p7:=nn (fun hu=>k55 hu p6 a4)
   let p8:=fun hu=>k328 p7 hu
   let p9:=fun hu=>k321 a1 hu
   let p10:=nn (fun hu=>k66 p8 hu p9)
   let p11:=fun hu=>k345 p10 hu
   let p12:=fun hu=>k286 hu a1
   let p13:=fun hu=>k226 hu p7
   let p14:=fun hu=>k305 hu a2
   let p15:=fun hu=>k592 p5 hu p11 p12 a0 p8 p13 p14 a3
   let p16:=nn (fun hu=>k19 hu p4 p15)
   let p17:=fun hu=>k173 p16 hu
   let p18:=fun hu=>k596 hu a0 p11 p12 p13 p14 a3
   let p19:=nn (fun hu=>k47 p5 hu p18)
   let p20:=fun hu=>k195 hu p19
   let p21:=nn (fun hu=>k22 p17 p20 hu)
   let p22:=fun hu=>k199 p21 hu
   let p23:=nn (fun hu=>k53 hu p3 p22)
   let p24:=fun hu=>k110 hu p7
   let p25:=fun hu=>k314 p19 hu
   let p26:=fun hu=>k311 p19 hu
   let p27:=fun hu=>k308 hu p19
   let p28:=fun hu=>k212 hu p19
   let p29:=fun hu=>k182 hu p23
   let p30:=fun hu=>k589 hu
   let p31:=nn (fun hu=>k21 p29 hu p30)
   let p32:=fun hu=>k186 p31 hu
   let p33:=nn (fun hu=>k444 p23 p24 p25 p26 p27 p28 p20 p4 p13 p32 hu a4)
   let p34:=nn (fun hu=>k451 hu p31)
   k269 p33 p34
  have k598:c 32 = 1 → c 23 ≠ 1 → c 42 ≠ 1 → c 35 ≠ 1 → c 11 ≠ 1 → c 36 = 0 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k212 hu a0
   let p1:=fun hu=>k195 hu a0
   let p2:=fun hu=>k110 hu a5
   let p3:=fun hu=>k314 a0 hu
   let p4:=fun hu=>k311 a0 hu
   let p5:=fun hu=>k308 hu a0
   let p6:=fun hu=>k226 hu a5
   let p7:=fun hu=>k444 hu p2 p3 p4 p5 p0 p1 a4 p6 a2 a1 a7
   let p8:=nn (fun hu=>k53 p7 a3 hu)
   let p9:=fun hu=>k199 hu p8
   let p10:=nn (fun hu=>k22 hu p1 p9)
   let p11:=fun hu=>k173 hu p10
   let p12:=nn (fun hu=>k19 p11 a4 hu)
   let p13:=fun hu=>k328 a5 hu
   let p14:=nn (fun hu=>k372 p12 p4 p13 hu)
   let p15:=fun hu=>k216 hu p14
   let p16:=nn (fun hu=>k26 hu p0 p15)
   let p17:=fun hu=>k125 hu p16
   let p18:=fun hu=>k231 hu p14
   let p19:=nn (fun hu=>k29 p6 hu p18)
   let p20:=fun hu=>k129 hu p19
   k11 p17 p20 a6
  have k599:c 16 = 0 → c 48 ≠ 1 → c 18 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k125 hu a0
   let p1:=nn (fun hu=>k11 p0 hu a3)
   let p2:=fun hu=>k129 p1 hu
   let p3:=fun hu=>k214 a0 hu
   let p4:=nn (fun hu=>k72 p3 a1 hu)
   let p5:=fun hu=>k231 hu p4
   k29 a2 p2 p5
  have k600:c 34 = 2 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k597 hu a0 a1 a2 a3)
   let p1:=fun hu=>k253 hu p0
   let p2:=fun hu=>k332 hu a1
   let p3:=nn (fun hu=>k55 hu p2 a3)
   let p4:=fun hu=>k328 p3 hu
   let p5:=fun hu=>k321 a0 hu
   let p6:=nn (fun hu=>k66 p4 hu p5)
   let p7:=fun hu=>k345 p6 hu
   let p8:=fun hu=>k226 hu p3
   let p9:=fun hu=>k599 hu p7 p8 a2
   let p10:=fun hu=>k593 hu a1 a2 a3
   let p11:=fun hu=>k118 hu a0
   let p12:=nn (fun hu=>k7 p10 hu p11)
   let p13:=fun hu=>k120 p12 hu
   let p14:=fun hu=>k595 hu p13 a1 a2 a3
   let p15:=fun hu=>k191 hu p0
   let p16:=fun hu=>k589 hu
   let p17:=nn (fun hu=>k21 p15 hu p16)
   let p18:=nn (fun hu=>k451 hu p17)
   let p19:=fun hu=>k269 hu p18
   let p20:=fun hu=>k186 p17 hu
   let p21:=fun hu=>k114 p12 hu
   let p22:=fun hu=>k598 hu p19 p20 p13 p21 p3 a2 a3
   let p23:=nn (fun hu=>k47 p14 p22 hu)
   let p24:=fun hu=>k213 hu p23
   let p25:=nn (fun hu=>k26 p9 hu p24)
   let p26:=fun hu=>k126 hu p25
   let p27:=nn (fun hu=>k11 hu p26 a2)
   let p28:=fun hu=>k134 p27 hu
   let p29:=fun hu=>k318 p23 hu
   let p30:=nn (fun hu=>k78 p28 hu p29)
   let p31:=fun hu=>k251 hu p30
   let p32:=fun hu=>k131 p27 hu
   let p33:=nn (fun hu=>k64 p32 p20 hu)
   let p34:=fun hu=>k249 hu p33
   k34 p1 p31 p34
  have k601:c 12 = 1 → c 16 = 1 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k183 a0 hu
   let p1:=fun hu=>k595 hu p0 a2 a3 a4
   let p2:=fun hu=>k212 a1 hu
   let p3:=nn (fun hu=>k47 p1 p2 hu)
   let p4:=fun hu=>k126 hu a1
   let p5:=nn (fun hu=>k11 hu p4 a3)
   let p6:=fun hu=>k134 p5 hu
   let p7:=fun hu=>k318 p3 hu
   let p8:=nn (fun hu=>k78 p6 hu p7)
   let p9:=fun hu=>k251 hu p8
   let p10:=fun hu=>k131 p5 hu
   let p11:=fun hu=>k186 a0 hu
   let p12:=nn (fun hu=>k64 p10 p11 hu)
   let p13:=fun hu=>k249 hu p12
   let p14:=nn (fun hu=>k34 hu p9 p13)
   let p15:=fun hu=>k253 p14 hu
   let p16:=fun hu=>k305 hu a2
   let p17:=nn (fun hu=>k590 p3 p6 hu p15 p16)
   let p18:=fun hu=>k192 a0 hu
   let p19:=nn (fun hu=>k79 p15 p18 hu)
   k289 p17 p19
  have k602:c 35 ≠ 1 → c 16 = 1 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k593 hu a2 a3 a4
   let p1:=fun hu=>k601 hu a1 a2 a3 a4
   let p2:=fun hu=>k589 hu
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=fun hu=>k182 p3 hu
   let p5:=nn (fun hu=>k53 p4 a0 hu)
   let p6:=fun hu=>k121 hu p5
   let p7:=nn (fun hu=>k7 p0 hu p6)
   let p8:=fun hu=>k191 p3 hu
   let p9:=fun hu=>k595 hu a0 a2 a3 a4
   let p10:=fun hu=>k212 a1 hu
   let p11:=nn (fun hu=>k47 p9 p10 hu)
   let p12:=fun hu=>k126 hu a1
   let p13:=nn (fun hu=>k11 hu p12 a3)
   let p14:=fun hu=>k134 p13 hu
   let p15:=fun hu=>k305 hu a2
   let p16:=nn (fun hu=>k590 p11 p14 hu p8 p15)
   let p17:=fun hu=>k289 p16 hu
   let p18:=nn (fun hu=>k79 p8 hu p17)
   k123 p7 p18
  have k603:c 16 = 1 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 hu a1
   let p1:=fun hu=>k323 hu a1
   let p2:=fun hu=>k600 hu a1 a2 a3
   let p3:=nn (fun hu=>k51 hu p1 p2)
   let p4:=fun hu=>k284 hu p3
   let p5:=fun hu=>k601 hu a0 a1 a2 a3
   let p6:=fun hu=>k589 hu
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k191 p7 hu
   let p9:=fun hu=>k593 hu a1 a2 a3
   let p10:=nn (fun hu=>k602 hu a0 a1 a2 a3)
   let p11:=fun hu=>k120 hu p10
   let p12:=nn (fun hu=>k7 p9 p11 hu)
   let p13:=fun hu=>k124 p12 hu
   let p14:=nn (fun hu=>k79 p8 hu p13)
   let p15:=fun hu=>k288 hu p14
   let p16:=nn (fun hu=>k39 p4 p15 hu)
   let p17:=fun hu=>k283 p16 hu
   let p18:=nn (fun hu=>k43 hu p0 p17)
   let p19:=fun hu=>k301 p18 hu
   let p20:=fun hu=>k212 a0 hu
   let p21:=nn (fun hu=>k47 p19 p20 hu)
   let p22:=fun hu=>k254 hu p14
   let p23:=fun hu=>k198 hu p10
   let p24:=fun hu=>k196 hu p21
   let p25:=nn (fun hu=>k22 hu p23 p24)
   let p26:=fun hu=>k173 hu p25
   let p27:=fun hu=>k115 p12 hu
   let p28:=nn (fun hu=>k19 p26 hu p27)
   let p29:=fun hu=>k180 p28 hu
   let p30:=fun hu=>k177 p28 hu
   k493 p21 p22 p7 p29 p30 p26 a3
  have k604:c 35 = 1 → c 32 ≠ 1 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k305 hu a2
   let p1:=fun hu=>k323 hu a2
   let p2:=fun hu=>k600 hu a2 a3 a4
   let p3:=nn (fun hu=>k51 hu p1 p2)
   let p4:=fun hu=>k284 hu p3
   let p5:=fun hu=>k183 hu a0
   let p6:=fun hu=>k589 hu
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k191 p7 hu
   let p9:=fun hu=>k593 hu a2 a3 a4
   let p10:=fun hu=>k120 hu a0
   let p11:=nn (fun hu=>k7 p9 p10 hu)
   let p12:=fun hu=>k124 p11 hu
   let p13:=nn (fun hu=>k79 p8 hu p12)
   let p14:=fun hu=>k288 hu p13
   let p15:=nn (fun hu=>k39 p4 p14 hu)
   let p16:=fun hu=>k283 p15 hu
   let p17:=nn (fun hu=>k43 hu p0 p16)
   let p18:=fun hu=>k301 p17 hu
   let p19:=nn (fun hu=>k47 p18 a1 hu)
   let p20:=fun hu=>k254 hu p13
   let p21:=fun hu=>k198 hu a0
   let p22:=fun hu=>k196 hu p19
   let p23:=nn (fun hu=>k22 hu p21 p22)
   let p24:=fun hu=>k173 hu p23
   let p25:=fun hu=>k115 p11 hu
   let p26:=nn (fun hu=>k19 p24 hu p25)
   let p27:=fun hu=>k180 p26 hu
   let p28:=fun hu=>k177 p26 hu
   k493 p19 p20 p7 p27 p28 p24 a4
  have k605:c 32 ≠ 1 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k603 hu a1 a2 a3
   let p1:=fun hu=>k604 hu a0 a1 a2 a3
   let p2:=fun hu=>k595 hu p1 a1 a2 a3
   let p3:=nn (fun hu=>k47 p2 a0 hu)
   let p4:=fun hu=>k213 hu p3
   let p5:=nn (fun hu=>k26 hu p0 p4)
   let p6:=fun hu=>k332 hu a1
   let p7:=nn (fun hu=>k55 hu p6 a3)
   let p8:=fun hu=>k226 hu p7
   let p9:=nn (fun hu=>k599 p5 hu p8 a2)
   let p10:=fun hu=>k214 p5 hu
   let p11:=fun hu=>k593 hu a1 a2 a3
   let p12:=fun hu=>k600 hu a1 a2 a3
   let p13:=nn (fun hu=>k459 hu p3 p10 p11 p1 p12)
   k74 p9 p13
  have k606:c 44 = 1 → c 35 ≠ 1 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k180 hu a0
   let p1:=nn (fun hu=>k605 hu a2 a3 a4)
   let p2:=fun hu=>k311 p1 hu
   let p3:=fun hu=>k67 hu a0
   let p4:=fun hu=>k345 a0 hu
   let p5:=fun hu=>k329 hu a0
   let p6:=nn (fun hu=>k55 hu p5 a4)
   let p7:=fun hu=>k226 hu p6
   let p8:=fun hu=>k599 hu p4 p7 a3
   let p9:=fun hu=>k603 hu a2 a3 a4
   let p10:=nn (fun hu=>k26 p8 p9 hu)
   let p11:=fun hu=>k216 p10 hu
   let p12:=fun hu=>k372 hu p2 p3 p11
   let p13:=nn (fun hu=>k19 hu p0 p12)
   let p14:=fun hu=>k173 p13 hu
   let p15:=fun hu=>k195 hu p1
   let p16:=nn (fun hu=>k22 p14 p15 hu)
   let p17:=fun hu=>k199 p16 hu
   let p18:=nn (fun hu=>k53 hu a1 p17)
   let p19:=fun hu=>k110 hu p6
   let p20:=fun hu=>k314 p1 hu
   let p21:=fun hu=>k308 hu p1
   let p22:=fun hu=>k182 hu p18
   let p23:=fun hu=>k589 hu
   let p24:=nn (fun hu=>k21 p22 hu p23)
   let p25:=fun hu=>k186 p24 hu
   let p26:=nn (fun hu=>k444 p18 p19 p20 p2 p21 p9 p15 p0 p7 p25 hu a4)
   let p27:=nn (fun hu=>k451 hu p24)
   k269 p26 p27
  have k607:c 12 = 1 → c 35 ≠ 1 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k605 hu a2 a3 a4)
   let p1:=fun hu=>k314 p0 hu
   let p2:=fun hu=>k332 hu a2
   let p3:=nn (fun hu=>k55 hu p2 a4)
   let p4:=fun hu=>k110 hu p3
   let p5:=fun hu=>k308 hu p0
   let p6:=fun hu=>k186 a0 hu
   let p7:=fun hu=>k406 hu p4 p5 p6 a3 a4
   let p8:=nn (fun hu=>k451 hu a0)
   let p9:=fun hu=>k269 hu p8
   let p10:=nn (fun hu=>k36 p7 p9 hu)
   let p11:=fun hu=>k273 p10 hu
   let p12:=nn (fun hu=>k70 hu p1 p11)
   let p13:=fun hu=>k325 hu p12
   let p14:=fun hu=>k593 hu a2 a3 a4
   let p15:=nn (fun hu=>k598 p0 p9 p6 a1 hu p3 a3 a4)
   let p16:=fun hu=>k114 hu p15
   let p17:=nn (fun hu=>k7 p14 p16 hu)
   let p18:=fun hu=>k121 p17 hu
   k53 p13 a1 p18
  have k608:c 35 ≠ 1 → c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k593 hu a1 a2 a3
   let p1:=fun hu=>k607 hu a0 a1 a2 a3
   let p2:=fun hu=>k589 hu
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=fun hu=>k182 p3 hu
   let p5:=nn (fun hu=>k53 p4 a0 hu)
   let p6:=fun hu=>k121 hu p5
   let p7:=nn (fun hu=>k7 p0 hu p6)
   let p8:=nn (fun hu=>k605 hu a1 a2 a3)
   let p9:=fun hu=>k195 hu p8
   let p10:=fun hu=>k199 hu p5
   let p11:=nn (fun hu=>k22 hu p9 p10)
   let p12:=fun hu=>k173 hu p11
   let p13:=fun hu=>k311 p8 hu
   let p14:=fun hu=>k323 hu a1
   let p15:=fun hu=>k600 hu a1 a2 a3
   let p16:=nn (fun hu=>k51 hu p14 p15)
   let p17:=fun hu=>k319 p16 hu
   let p18:=fun hu=>k606 hu a0 a1 a2 a3
   let p19:=nn (fun hu=>k66 p17 p18 hu)
   let p20:=fun hu=>k346 p19 hu
   k454 p7 p12 p13 p20 p15
  have k609:c 54 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k323 hu a0
   let p1:=fun hu=>k600 hu a0 a1 a2
   let p2:=nn (fun hu=>k51 hu p0 p1)
   let p3:=fun hu=>k284 hu p2
   let p4:=nn (fun hu=>k605 hu a0 a1 a2)
   let p5:=fun hu=>k146 hu p4
   let p6:=fun hu=>k593 hu a0 a1 a2
   let p7:=nn (fun hu=>k608 hu a0 a1 a2)
   let p8:=fun hu=>k120 hu p7
   let p9:=nn (fun hu=>k7 p6 p8 hu)
   let p10:=fun hu=>k124 p9 hu
   let p11:=fun hu=>k483 hu p3 p5 p10
   let p12:=fun hu=>k317 p4 hu
   let p13:=fun hu=>k183 hu p7
   let p14:=fun hu=>k589 hu
   let p15:=nn (fun hu=>k21 hu p13 p14)
   let p16:=fun hu=>k191 p15 hu
   let p17:=nn (fun hu=>k79 p16 hu p10)
   let p18:=fun hu=>k254 hu p17
   let p19:=nn (fun hu=>k34 p11 p18 hu)
   let p20:=fun hu=>k249 p19 hu
   let p21:=fun hu=>k485 hu p11 p12 p20
   let p22:=nn (fun hu=>k11 p21 hu a1)
   let p23:=fun hu=>k185 p15 hu
   let p24:=nn (fun hu=>k64 p23 hu p20)
   k132 p22 p24
  have k610:c 32 = 1 → c 12 = 0 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k609 hu a2 a3
   let p1:=fun hu=>k49 a0 hu
   let p2:=fun hu=>k533 p1 hu
   let p3:=nn (fun hu=>k80 hu p0 p2)
   let p4:=fun hu=>k331 hu p3
   let p5:=nn (fun hu=>k55 p4 hu a3)
   let p6:=fun hu=>k111 hu p5
   let p7:=fun hu=>k208 hu p3
   let p8:=fun hu=>k206 hu a0
   let p9:=nn (fun hu=>k25 p7 p8 hu)
   let p10:=fun hu=>k103 hu p9
   let p11:=nn (fun hu=>k5 hu p6 p10)
   let p12:=fun hu=>k104 p11 hu
   let p13:=fun hu=>k188 a1 hu
   let p14:=fun hu=>k490 hu p13
   let p15:=fun hu=>k489 hu a1
   let p16:=nn (fun hu=>k68 hu p14 p15)
   let p17:=fun hu=>k268 hu p16
   let p18:=fun hu=>k107 p11 hu
   let p19:=fun hu=>k308 hu a0
   let p20:=nn (fun hu=>k44 p18 p19 hu)
   let p21:=fun hu=>k267 hu p20
   let p22:=nn (fun hu=>k36 p17 hu p21)
   let p23:=fun hu=>k233 hu p22
   let p24:=fun hu=>k185 a1 hu
   let p25:=fun hu=>k379 hu p21 p6 p18 a2 a3
   let p26:=nn (fun hu=>k64 p24 p25 hu)
   let p27:=fun hu=>k237 hu p26
   k31 p12 p23 p27
  have k611:c 23 = 1 → c 19 ≠ 2 → c 21 ≠ 1 → c 32 ≠ 1 → c 12 = 0 → c 13 ≠ 1 → c 36 = 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=fun hu=>k233 hu a0
   let p2:=nn (fun hu=>k31 hu p1 a1)
   let p3:=fun hu=>k104 hu p2
   let p4:=fun hu=>k111 hu a6
   let p5:=nn (fun hu=>k5 p3 p4 hu)
   let p6:=fun hu=>k103 p5 hu
   let p7:=nn (fun hu=>k480 a3 p0 p3 hu p6)
   let p8:=fun hu=>k329 a6 hu
   let p9:=fun hu=>k196 hu p7
   let p10:=nn (fun hu=>k22 hu a5 p9)
   let p11:=fun hu=>k173 hu p10
   let p12:=fun hu=>k223 hu p2
   let p13:=fun hu=>k227 hu a6
   let p14:=nn (fun hu=>k29 p12 p13 hu)
   let p15:=fun hu=>k231 p14 hu
   let p16:=fun hu=>k376 hu p11 p8 p15
   k493 p7 a2 a4 p8 p16 p11 a7
  have k612:c 32 = 2 → c 3 = 2 → c 35 = 1 → c 44 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k183 hu a2
   let p1:=fun hu=>k567 a0 hu
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k191 p2 hu
   let p4:=fun hu=>k124 a1 hu
   let p5:=nn (fun hu=>k79 p3 hu p4)
   let p6:=fun hu=>k254 hu p5
   let p7:=fun hu=>k198 hu a2
   let p8:=fun hu=>k196 hu a0
   let p9:=nn (fun hu=>k22 hu p7 p8)
   let p10:=fun hu=>k173 hu p9
   let p11:=fun hu=>k115 a1 hu
   let p12:=nn (fun hu=>k19 p10 hu p11)
   let p13:=fun hu=>k177 p12 hu
   k493 a0 p6 p2 a3 p13 p10 a4
  have k613:c 3 = 2 → c 35 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k183 hu a1
   let p1:=fun hu=>k589 hu
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k188 p2 hu
   let p4:=fun hu=>k490 hu p3
   let p5:=fun hu=>k489 hu p2
   let p6:=nn (fun hu=>k68 hu p4 p5)
   let p7:=fun hu=>k268 hu p6
   let p8:=fun hu=>k610 hu p2 a2 a3
   let p9:=fun hu=>k609 hu a2 a3
   let p10:=fun hu=>k539 hu
   let p11:=nn (fun hu=>k80 hu p9 p10)
   let p12:=fun hu=>k322 hu p11
   let p13:=fun hu=>k118 a0 hu
   let p14:=nn (fun hu=>k51 p12 hu p13)
   let p15:=fun hu=>k320 p14 hu
   let p16:=fun hu=>k612 hu a0 a1 p15 a3
   let p17:=nn (fun hu=>k47 hu p8 p16)
   let p18:=fun hu=>k313 p17 hu
   let p19:=fun hu=>k326 a1 hu
   let p20:=nn (fun hu=>k70 p18 p19 hu)
   let p21:=fun hu=>k273 hu p20
   let p22:=nn (fun hu=>k36 p7 hu p21)
   let p23:=fun hu=>k185 p2 hu
   let p24:=fun hu=>k331 hu p11
   let p25:=nn (fun hu=>k55 p24 hu a3)
   let p26:=fun hu=>k111 hu p25
   let p27:=fun hu=>k307 hu p17
   let p28:=fun hu=>k379 hu p21 p26 p27 a2 a3
   let p29:=nn (fun hu=>k64 p23 p28 hu)
   let p30:=fun hu=>k237 hu p29
   let p31:=fun hu=>k191 p2 hu
   let p32:=fun hu=>k124 a0 hu
   let p33:=nn (fun hu=>k79 p31 hu p32)
   let p34:=fun hu=>k254 hu p33
   let p35:=fun hu=>k198 hu a1
   k611 p22 p30 p34 p8 p2 p35 p25 a3
  have k614:c 32 ≠ 2 → c 35 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k183 hu a1
   let p1:=fun hu=>k589 hu
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k610 hu p2 a2 a3
   let p4:=nn (fun hu=>k47 hu p3 a0)
   let p5:=fun hu=>k313 p4 hu
   let p6:=fun hu=>k326 a1 hu
   let p7:=nn (fun hu=>k70 p5 p6 hu)
   let p8:=fun hu=>k273 hu p7
   let p9:=fun hu=>k609 hu a2 a3
   let p10:=fun hu=>k533 a0 hu
   let p11:=nn (fun hu=>k80 hu p9 p10)
   let p12:=fun hu=>k331 hu p11
   let p13:=nn (fun hu=>k55 p12 hu a3)
   let p14:=fun hu=>k111 hu p13
   let p15:=fun hu=>k307 hu p4
   let p16:=fun hu=>k379 hu p8 p14 p15 a2 a3
   let p17:=fun hu=>k54 hu a1
   let p18:=fun hu=>k188 p2 hu
   let p19:=fun hu=>k490 hu p18
   let p20:=fun hu=>k489 hu p2
   let p21:=nn (fun hu=>k68 hu p19 p20)
   let p22:=fun hu=>k268 hu p21
   let p23:=nn (fun hu=>k364 p7 p16 hu p17 p22 p1)
   let p24:=fun hu=>k104 hu p23
   let p25:=nn (fun hu=>k36 p22 hu p8)
   let p26:=fun hu=>k266 p25 hu
   let p27:=nn (fun hu=>k44 p15 p26 hu)
   let p28:=fun hu=>k109 hu p27
   k5 p24 p14 p28
  have k615:c 21 = 1 → c 26 ≠ 1 → c 6 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k140 hu a0
   let p1:=nn (fun hu=>k12 hu p0 a2)
   let p2:=fun hu=>k142 p1 hu
   let p3:=fun hu=>k254 a0 hu
   let p4:=nn (fun hu=>k79 a3 p3 hu)
   let p5:=fun hu=>k289 hu p4
   k39 p2 a1 p5
  have k616:c 35 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k614 hu a0 a1 a2)
   let p1:=fun hu=>k609 hu a1 a2
   let p2:=fun hu=>k539 hu
   let p3:=nn (fun hu=>k80 hu p1 p2)
   let p4:=fun hu=>k304 hu p3
   let p5:=fun hu=>k303 hu p0
   let p6:=nn (fun hu=>k43 p4 hu p5)
   let p7:=fun hu=>k282 hu p6
   let p8:=fun hu=>k147 hu p0
   let p9:=fun hu=>k120 hu a0
   let p10:=fun hu=>k613 hu a0 a1 a2
   let p11:=nn (fun hu=>k7 hu p9 p10)
   let p12:=fun hu=>k122 p11 hu
   let p13:=fun hu=>k615 hu p7 p8 p12
   let p14:=fun hu=>k183 hu a0
   let p15:=fun hu=>k589 hu
   let p16:=nn (fun hu=>k21 hu p14 p15)
   let p17:=fun hu=>k331 hu p3
   let p18:=nn (fun hu=>k55 p17 hu a2)
   let p19:=fun hu=>k329 p18 hu
   let p20:=fun hu=>k113 p11 hu
   let p21:=nn (fun hu=>k493 p0 p13 p16 p19 hu p20 a2)
   let p22:=nn (fun hu=>k376 p21 p20 p19 hu)
   let p23:=fun hu=>k73 hu p22
   let p24:=fun hu=>k227 hu p18
   let p25:=fun hu=>k213 hu p0
   let p26:=fun hu=>k492 hu p23 p24 p25
   let p27:=nn (fun hu=>k11 p26 hu a1)
   let p28:=fun hu=>k135 p27 hu
   let p29:=fun hu=>k318 p0 hu
   let p30:=nn (fun hu=>k78 hu p28 p29)
   let p31:=fun hu=>k250 hu p30
   let p32:=fun hu=>k185 p16 hu
   let p33:=fun hu=>k132 p27 hu
   let p34:=nn (fun hu=>k64 p32 p33 hu)
   let p35:=fun hu=>k249 hu p34
   k34 p31 p13 p35
  have k617:c 48 = 0 → c 3 ≠ 2 → c 38 ≠ 2 → c 44 ≠ 1 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k336 hu a0
   let p1:=nn (fun hu=>k59 p0 hu a2)
   let p2:=fun hu=>k73 a0 hu
   let p3:=nn (fun hu=>k376 p1 hu a3 p2)
   let p4:=fun hu=>k113 hu p3
   let p5:=fun hu=>k344 hu a0
   let p6:=nn (fun hu=>k66 p5 a3 hu)
   let p7:=fun hu=>k321 hu p6
   let p8:=nn (fun hu=>k51 a4 hu p7)
   let p9:=fun hu=>k117 hu p8
   k7 p4 p9 a1
  have k618:c 12 = 0 → c 26 ≠ 1 → c 52 ≠ 2 → c 38 ≠ 2 → c 16 ≠ 2 → c 6 ≠ 2 → c 35 ≠ 1 → c 44 ≠ 1 → c 18 ≠ 1 → c 34 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=nn (fun hu=>k53 p0 a6 hu)
   let p2:=fun hu=>k121 hu p1
   let p3:=fun hu=>k617 hu p2 a3 a7 a9
   let p4:=fun hu=>k492 hu p3 a8 a4
   let p5:=nn (fun hu=>k11 p4 hu a10)
   let p6:=fun hu=>k135 p5 hu
   let p7:=nn (fun hu=>k78 hu p6 a2)
   let p8:=fun hu=>k250 hu p7
   let p9:=fun hu=>k191 a0 hu
   let p10:=fun hu=>k615 hu a1 a5 p9
   let p11:=fun hu=>k185 a0 hu
   let p12:=fun hu=>k132 p5 hu
   let p13:=nn (fun hu=>k64 p11 p12 hu)
   let p14:=fun hu=>k249 hu p13
   k34 p8 p10 p14
  have k619:c 53 = 0 → c 48 ≠ 0 → c 26 ≠ 1 → c 32 = 2 → c 35 ≠ 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k287 hu a0
   let p1:=nn (fun hu=>k39 p0 a2 hu)
   let p2:=fun hu=>k122 hu a0
   let p3:=nn (fun hu=>k460 a3 a5 a1 p2 a4 hu)
   k286 p1 p3
  have k620:c 48 ≠ 0 → c 53 ≠ 1 → c 26 ≠ 1 → c 32 = 2 → c 35 ≠ 1 → c 44 ≠ 1 → c 18 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k147 hu a3
   let p1:=fun hu=>k619 hu a0 a2 a3 a4 a5
   let p2:=fun hu=>k615 hu a2 p0 p1
   let p3:=nn (fun hu=>k79 p1 a1 hu)
   let p4:=fun hu=>k255 hu p3
   let p5:=nn (fun hu=>k34 hu p2 p4)
   let p6:=fun hu=>k213 hu a3
   let p7:=fun hu=>k492 hu a0 a6 p6
   let p8:=nn (fun hu=>k11 p7 hu a7)
   let p9:=fun hu=>k135 p8 hu
   let p10:=fun hu=>k318 a3 hu
   let p11:=nn (fun hu=>k78 hu p9 p10)
   k250 p5 p11
  have k621:c 32 = 2 → c 35 ≠ 1 → c 44 ≠ 1 → c 18 ≠ 1 → c 34 ≠ 0 → c 30 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k303 hu a0
   let p1:=nn (fun hu=>k43 a5 hu p0)
   let p2:=fun hu=>k282 hu p1
   let p3:=fun hu=>k318 a0 hu
   let p4:=fun hu=>k312 a0 hu
   let p5:=fun hu=>k213 hu a0
   let p6:=fun hu=>k147 hu a0
   let p7:=fun hu=>k618 hu p2 p3 p4 p5 p6 a1 a2 a3 a4 a6
   let p8:=fun hu=>k567 a0 hu
   let p9:=nn (fun hu=>k21 p7 hu p8)
   let p10:=fun hu=>k192 p9 hu
   let p11:=nn (fun hu=>k620 hu p10 p2 a0 a1 a2 a3 a6)
   let p12:=nn (fun hu=>k617 p11 hu p4 a2 a4)
   let p13:=fun hu=>k124 p12 hu
   let p14:=nn (fun hu=>k79 hu p10 p13)
   let p15:=fun hu=>k253 hu p14
   let p16:=fun hu=>k214 hu p11
   let p17:=nn (fun hu=>k26 p16 hu p5)
   let p18:=fun hu=>k126 hu p17
   let p19:=nn (fun hu=>k11 hu p18 a6)
   let p20:=fun hu=>k134 p19 hu
   let p21:=nn (fun hu=>k78 p20 hu p3)
   let p22:=fun hu=>k251 hu p21
   let p23:=fun hu=>k131 p19 hu
   let p24:=fun hu=>k186 p9 hu
   let p25:=nn (fun hu=>k64 p23 p24 hu)
   let p26:=fun hu=>k249 hu p25
   k34 p15 p22 p26
  have k622:c 3 = 2 → c 32 ≠ 2 → c 35 ≠ 1 → c 34 ≠ 0 → c 30 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=nn (fun hu=>k53 hu a2 p0)
   let p2:=fun hu=>k182 hu p1
   let p3:=fun hu=>k589 hu
   let p4:=nn (fun hu=>k21 p2 hu p3)
   let p5:=fun hu=>k192 p4 hu
   let p6:=fun hu=>k124 a0 hu
   let p7:=nn (fun hu=>k79 hu p5 p6)
   let p8:=fun hu=>k287 hu p7
   let p9:=fun hu=>k118 a0 hu
   let p10:=nn (fun hu=>k51 a3 hu p9)
   let p11:=fun hu=>k285 hu p10
   let p12:=nn (fun hu=>k39 p8 p11 hu)
   let p13:=fun hu=>k283 p12 hu
   let p14:=nn (fun hu=>k43 a4 hu p13)
   let p15:=fun hu=>k253 hu p7
   let p16:=fun hu=>k186 p4 hu
   let p17:=fun hu=>k453 hu a5 p8 p15 p16 p13
   let p18:=nn (fun hu=>k47 p17 hu a1)
   k302 p14 p18
  have k623:c 32 = 0 → c 38 ≠ 2 → c 48 ≠ 0 → c 11 ≠ 0 → c 44 ≠ 1 → c 18 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k310 a0 hu
   let p1:=nn (fun hu=>k59 p0 hu a1)
   let p2:=nn (fun hu=>k376 p1 a3 a4 hu)
   let p3:=fun hu=>k216 hu p2
   let p4:=fun hu=>k492 hu a2 a5 p3
   let p5:=nn (fun hu=>k11 p4 hu a6)
   let p6:=fun hu=>k211 hu a0
   let p7:=nn (fun hu=>k26 p6 hu p3)
   k126 p5 p7
  have k624:c 32 = 1 → c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k616 hu a1 a2
   let p1:=fun hu=>k610 a0 hu a1 a2
   let p2:=fun hu=>k589 hu
   let p3:=nn (fun hu=>k21 p1 hu p2)
   let p4:=nn (fun hu=>k451 hu p3)
   let p5:=fun hu=>k269 hu p4
   let p6:=fun hu=>k609 hu a1 a2
   let p7:=fun hu=>k49 a0 hu
   let p8:=fun hu=>k533 p7 hu
   let p9:=nn (fun hu=>k80 hu p6 p8)
   let p10:=fun hu=>k331 hu p9
   let p11:=nn (fun hu=>k55 p10 hu a2)
   let p12:=fun hu=>k111 hu p11
   let p13:=fun hu=>k208 hu p9
   let p14:=fun hu=>k206 hu a0
   let p15:=nn (fun hu=>k25 p13 p14 hu)
   let p16:=fun hu=>k103 hu p15
   let p17:=nn (fun hu=>k5 hu p12 p16)
   let p18:=fun hu=>k107 p17 hu
   let p19:=fun hu=>k308 hu a0
   let p20:=nn (fun hu=>k44 p18 p19 hu)
   let p21:=fun hu=>k267 hu p20
   let p22:=nn (fun hu=>k36 hu p5 p21)
   let p23:=fun hu=>k271 p22 hu
   let p24:=fun hu=>k314 a0 hu
   let p25:=nn (fun hu=>k70 p23 p24 hu)
   let p26:=fun hu=>k327 hu p25
   let p27:=nn (fun hu=>k53 hu p0 p26)
   let p28:=fun hu=>k119 hu p27
   let p29:=fun hu=>k322 hu p9
   let p30:=fun hu=>k304 hu p9
   let p31:=fun hu=>k622 hu p7 p0 p29 p30 a1
   let p32:=nn (fun hu=>k7 p28 hu p31)
   let p33:=fun hu=>k195 hu a0
   let p34:=nn (fun hu=>k551 p32 p33 hu p26)
   let p35:=fun hu=>k179 p34 hu
   let p36:=fun hu=>k329 p11 hu
   let p37:=fun hu=>k117 p32 hu
   let p38:=nn (fun hu=>k51 p29 p37 hu)
   let p39:=fun hu=>k321 p38 hu
   k66 p35 p36 p39
  have k625:c 11 = 0 → c 3 ≠ 2 → c 44 ≠ 1 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k113 hu a0
   let p1:=nn (fun hu=>k7 p0 hu a1)
   let p2:=fun hu=>k117 p1 hu
   let p3:=fun hu=>k179 a0 hu
   let p4:=nn (fun hu=>k66 p3 a2 hu)
   let p5:=fun hu=>k321 hu p4
   k51 a3 p2 p5
  have k626:c 11 = 1 → c 13 ≠ 0 → c 3 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k114 hu a0
   let p1:=nn (fun hu=>k7 hu p0 a2)
   let p2:=fun hu=>k119 p1 hu
   let p3:=fun hu=>k174 a0 hu
   let p4:=nn (fun hu=>k22 a1 p3 hu)
   let p5:=fun hu=>k199 p4 hu
   k53 p2 a3 p5
  have k627:c 4 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k624 hu a0 a1
   let p1:=fun hu=>k616 hu a0 a1
   let p2:=fun hu=>k609 hu a0 a1
   let p3:=fun hu=>k539 hu
   let p4:=nn (fun hu=>k80 hu p2 p3)
   let p5:=fun hu=>k331 hu p4
   let p6:=nn (fun hu=>k55 p5 hu a1)
   let p7:=fun hu=>k329 p6 hu
   let p8:=fun hu=>k227 hu p6
   let p9:=fun hu=>k322 hu p4
   let p10:=fun hu=>k304 hu p4
   let p11:=fun hu=>k621 hu p1 p7 p8 p9 p10 a0
   let p12:=nn (fun hu=>k47 hu p0 p11)
   let p13:=fun hu=>k622 hu p11 p1 p9 p10 a0
   let p14:=fun hu=>k625 hu p13 p7 p9
   let p15:=fun hu=>k194 hu p12
   let p16:=fun hu=>k626 hu p15 p13 p1
   let p17:=nn (fun hu=>k19 p14 p16 hu)
   let p18:=fun hu=>k178 p17 hu
   let p19:=fun hu=>k617 hu p13 p18 p7 p9
   k623 p12 p18 p19 p14 p7 p8 a0
  have k628:c 12 = 1 → c 53 ≠ 0 → c 21 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=nn (fun hu=>k64 hu p0 a3)
   let p2:=fun hu=>k247 hu p1
   let p3:=fun hu=>k192 a0 hu
   let p4:=nn (fun hu=>k79 a1 p3 hu)
   let p5:=fun hu=>k255 hu p4
   k34 p2 a2 p5
  have k629:c 3 = 0 → c 18 ≠ 1 → c 32 = 0 → c 35 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k122 a0 hu
   let p1:=fun hu=>k316 a2 hu
   let p2:=nn (fun hu=>k627 hu a4)
   let p3:=fun hu=>k136 p2 hu
   let p4:=nn (fun hu=>k78 p1 hu p3)
   let p5:=fun hu=>k251 hu p4
   let p6:=fun hu=>k133 p2 hu
   let p7:=fun hu=>k628 hu p0 p5 p6
   let p8:=fun hu=>k586 a2 hu
   let p9:=nn (fun hu=>k21 hu p7 p8)
   let p10:=fun hu=>k188 p9 hu
   let p11:=fun hu=>k490 hu p10
   let p12:=fun hu=>k489 hu p9
   let p13:=nn (fun hu=>k68 hu p11 p12)
   let p14:=fun hu=>k268 hu p13
   let p15:=fun hu=>k313 a2 hu
   let p16:=fun hu=>k119 a0 hu
   let p17:=nn (fun hu=>k53 p16 a3 hu)
   let p18:=fun hu=>k327 p17 hu
   let p19:=nn (fun hu=>k70 p15 hu p18)
   let p20:=fun hu=>k272 hu p19
   let p21:=nn (fun hu=>k491 p2 a1 hu p9 a4)
   let p22:=fun hu=>k267 hu p21
   k36 p14 p20 p22
  have k630:c 12 = 0 → c 2 ≠ 1 → c 18 ≠ 1 → c 32 = 0 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k188 a0 hu
   let p1:=fun hu=>k490 hu p0
   let p2:=fun hu=>k489 hu a0
   let p3:=nn (fun hu=>k68 hu p1 p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=fun hu=>k211 hu a3
   let p6:=nn (fun hu=>k627 hu a5)
   let p7:=fun hu=>k127 p6 hu
   let p8:=nn (fun hu=>k26 p5 hu p7)
   let p9:=fun hu=>k215 p8 hu
   let p10:=fun hu=>k313 a3 hu
   let p11:=fun hu=>k310 a3 hu
   let p12:=fun hu=>k307 hu a3
   let p13:=fun hu=>k194 hu a3
   let p14:=fun hu=>k185 a0 hu
   let p15:=fun hu=>k133 p6 hu
   let p16:=nn (fun hu=>k64 p14 hu p15)
   let p17:=fun hu=>k236 hu p16
   let p18:=fun hu=>k182 a0 hu
   let p19:=fun hu=>k433 hu a4 p9 a1 p10 p11 p12 p13 p17 p18 a5
   let p20:=nn (fun hu=>k491 p6 a2 hu a0 a5)
   let p21:=fun hu=>k267 hu p20
   k36 p4 p19 p21
  have k631:c 44 ≠ 1 → c 32 = 0 → c 35 ≠ 1 → c 34 ≠ 0 → c 3 ≠ 2 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k145 hu a1
   let p1:=fun hu=>k194 hu a1
   let p2:=fun hu=>k626 hu p1 a4 a2
   let p3:=nn (fun hu=>k19 a5 p2 hu)
   let p4:=fun hu=>k178 p3 hu
   let p5:=fun hu=>k435 hu a5 a0 p4 a6
   let p6:=nn (fun hu=>k627 hu a6)
   let p7:=fun hu=>k130 p6 hu
   let p8:=nn (fun hu=>k29 hu p5 p7)
   let p9:=fun hu=>k226 p8 hu
   let p10:=nn (fun hu=>k55 p9 hu a6)
   let p11:=fun hu=>k111 hu p10
   let p12:=fun hu=>k630 hu p11 p5 a1 a5 a6
   let p13:=fun hu=>k586 a1 hu
   let p14:=nn (fun hu=>k21 p12 hu p13)
   let p15:=fun hu=>k316 a1 hu
   let p16:=fun hu=>k136 p6 hu
   let p17:=nn (fun hu=>k78 p15 hu p16)
   let p18:=fun hu=>k251 hu p17
   let p19:=fun hu=>k133 p6 hu
   let p20:=nn (fun hu=>k628 p14 hu p18 p19)
   let p21:=fun hu=>k287 hu p20
   let p22:=fun hu=>k629 hu p5 a1 a2 a6
   let p23:=nn (fun hu=>k7 p22 hu a4)
   let p24:=fun hu=>k117 p23 hu
   let p25:=nn (fun hu=>k51 a3 p24 hu)
   let p26:=fun hu=>k286 hu p25
   let p27:=nn (fun hu=>k39 p21 hu p26)
   let p28:=fun hu=>k143 hu p27
   let p29:=fun hu=>k186 p14 hu
   let p30:=nn (fun hu=>k64 hu p29 p19)
   let p31:=fun hu=>k247 hu p30
   let p32:=nn (fun hu=>k34 p31 p18 hu)
   let p33:=fun hu=>k141 hu p32
   k12 p0 p28 p33
  have k632:c 53 = 0 → c 26 ≠ 2 → c 21 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k287 hu a0
   let p1:=nn (fun hu=>k39 p0 hu a1)
   let p2:=fun hu=>k143 hu p1
   let p3:=fun hu=>k253 hu a0
   let p4:=nn (fun hu=>k34 p3 a2 hu)
   let p5:=fun hu=>k141 hu p4
   k12 a3 p2 p5
  have k633:c 32 = 0 → c 35 ≠ 1 → c 34 ≠ 0 → c 3 ≠ 2 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k631 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k320 hu p0
   let p2:=nn (fun hu=>k51 a2 p1 hu)
   let p3:=fun hu=>k286 hu p2
   let p4:=fun hu=>k316 a0 hu
   let p5:=nn (fun hu=>k627 hu a5)
   let p6:=fun hu=>k136 p5 hu
   let p7:=nn (fun hu=>k78 p4 hu p6)
   let p8:=fun hu=>k251 hu p7
   let p9:=fun hu=>k145 hu a0
   let p10:=fun hu=>k632 hu p3 p8 p9
   let p11:=fun hu=>k133 p5 hu
   let p12:=fun hu=>k628 hu p10 p8 p11
   let p13:=fun hu=>k586 a0 hu
   let p14:=nn (fun hu=>k21 hu p12 p13)
   let p15:=fun hu=>k188 p14 hu
   let p16:=fun hu=>k490 hu p15
   let p17:=fun hu=>k489 hu p14
   let p18:=nn (fun hu=>k68 hu p16 p17)
   let p19:=fun hu=>k268 hu p18
   let p20:=fun hu=>k313 a0 hu
   let p21:=fun hu=>k182 p14 hu
   let p22:=nn (fun hu=>k53 p21 a1 hu)
   let p23:=fun hu=>k327 p22 hu
   let p24:=nn (fun hu=>k70 p20 hu p23)
   let p25:=fun hu=>k272 hu p24
   let p26:=fun hu=>k307 hu a0
   let p27:=fun hu=>k329 hu p0
   let p28:=nn (fun hu=>k55 hu p27 a5)
   let p29:=fun hu=>k110 hu p28
   let p30:=fun hu=>k205 hu a0
   let p31:=fun hu=>k331 p28 hu
   let p32:=fun hu=>k526 a1 hu
   let p33:=nn (fun hu=>k80 p31 hu p32)
   let p34:=fun hu=>k209 hu p33
   let p35:=nn (fun hu=>k25 p30 p34 hu)
   let p36:=fun hu=>k103 hu p35
   let p37:=nn (fun hu=>k5 p29 hu p36)
   let p38:=fun hu=>k108 p37 hu
   let p39:=nn (fun hu=>k44 p26 p38 hu)
   let p40:=fun hu=>k267 hu p39
   k36 p19 p25 p40
  have k634:c 12 = 0 → c 26 ≠ 2 → c 21 ≠ 0 → c 6 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=nn (fun hu=>k64 p0 hu a4)
   let p2:=fun hu=>k248 hu p1
   let p3:=nn (fun hu=>k34 a2 p2 hu)
   let p4:=fun hu=>k255 p3 hu
   let p5:=fun hu=>k552 hu a3 a2 p4
   let p6:=nn (fun hu=>k39 p5 hu a1)
   let p7:=fun hu=>k191 a0 hu
   let p8:=nn (fun hu=>k79 p7 hu p4)
   k288 p6 p8
  have k635:c 44 = 1 → c 12 = 1 → c 32 = 1 → c 35 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k314 a2 hu
   let p1:=fun hu=>k329 hu a0
   let p2:=nn (fun hu=>k55 hu p1 a4)
   let p3:=fun hu=>k110 hu p2
   let p4:=fun hu=>k311 a2 hu
   let p5:=fun hu=>k308 hu a2
   let p6:=fun hu=>k212 hu a2
   let p7:=fun hu=>k195 hu a2
   let p8:=fun hu=>k180 hu a0
   let p9:=fun hu=>k226 hu p2
   let p10:=fun hu=>k186 a1 hu
   let p11:=nn (fun hu=>k451 hu a1)
   let p12:=fun hu=>k269 hu p11
   let p13:=fun hu=>k444 hu p3 p0 p4 p5 p6 p7 p8 p9 p10 p12 a4
   let p14:=nn (fun hu=>k53 p13 a3 hu)
   let p15:=fun hu=>k327 p14 hu
   let p16:=nn (fun hu=>k70 hu p0 p15)
   let p17:=fun hu=>k271 hu p16
   let p18:=nn (fun hu=>k624 a2 hu a4)
   let p19:=fun hu=>k133 p18 hu
   let p20:=nn (fun hu=>k64 hu p10 p19)
   let p21:=fun hu=>k235 hu p20
   let p22:=fun hu=>k130 p18 hu
   let p23:=nn (fun hu=>k29 p9 hu p22)
   let p24:=fun hu=>k224 p23 hu
   let p25:=nn (fun hu=>k31 p21 p24 hu)
   let p26:=fun hu=>k234 p25 hu
   k36 p17 p12 p26
  have k636:c 35 ≠ 2 → c 13 ≠ 1 → c 35 ≠ 1 → c 3 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k53 hu a2 a0)
   let p1:=fun hu=>k119 hu p0
   let p2:=fun hu=>k551 hu a1 a4 a0
   k7 p1 p2 a3
  have k637:c 12 = 1 → c 23 ≠ 0 → c 31 ≠ 1 → c 15 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k451 hu a0)
   let p1:=fun hu=>k269 hu p0
   let p2:=nn (fun hu=>k36 a1 p1 hu)
   let p3:=fun hu=>k267 p2 hu
   let p4:=nn (fun hu=>k44 hu a2 p3)
   let p5:=fun hu=>k107 hu p4
   let p6:=fun hu=>k186 a0 hu
   let p7:=nn (fun hu=>k627 hu a4)
   let p8:=fun hu=>k133 p7 hu
   let p9:=nn (fun hu=>k64 hu p6 p8)
   let p10:=fun hu=>k235 hu p9
   let p11:=fun hu=>k234 hu p2
   let p12:=nn (fun hu=>k31 p10 hu p11)
   let p13:=fun hu=>k105 hu p12
   let p14:=nn (fun hu=>k5 p5 p13 hu)
   let p15:=fun hu=>k103 p14 hu
   let p16:=nn (fun hu=>k25 hu a3 p15)
   let p17:=fun hu=>k208 p16 hu
   let p18:=fun hu=>k224 hu p12
   let p19:=fun hu=>k130 p7 hu
   let p20:=nn (fun hu=>k29 hu p18 p19)
   let p21:=fun hu=>k226 p20 hu
   let p22:=nn (fun hu=>k55 p21 hu a4)
   let p23:=fun hu=>k332 p22 hu
   let p24:=fun hu=>k464 a0 hu
   k80 p17 p23 p24
  have k638:c 32 = 1 → c 35 ≠ 1 → c 34 ≠ 0 → c 3 ≠ 2 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k302 hu a0
   let p1:=fun hu=>k314 a0 hu
   let p2:=fun hu=>k195 hu a0
   let p3:=nn (fun hu=>k636 hu p2 a1 a3 a4)
   let p4:=fun hu=>k327 p3 hu
   let p5:=nn (fun hu=>k70 hu p1 p4)
   let p6:=fun hu=>k271 hu p5
   let p7:=fun hu=>k308 hu a0
   let p8:=fun hu=>k206 hu a0
   let p9:=fun hu=>k637 hu p6 p7 p8 a5
   let p10:=fun hu=>k589 hu
   let p11:=nn (fun hu=>k21 hu p9 p10)
   let p12:=fun hu=>k317 a0 hu
   let p13:=nn (fun hu=>k624 a0 hu a5)
   let p14:=fun hu=>k136 p13 hu
   let p15:=nn (fun hu=>k78 hu p12 p14)
   let p16:=fun hu=>k250 hu p15
   let p17:=fun hu=>k146 hu a0
   let p18:=fun hu=>k133 p13 hu
   let p19:=nn (fun hu=>k634 p11 hu p16 p17 p18)
   let p20:=fun hu=>k283 p19 hu
   let p21:=nn (fun hu=>k43 hu p0 p20)
   let p22:=fun hu=>k304 p21 hu
   let p23:=fun hu=>k286 p19 hu
   let p24:=nn (fun hu=>k51 a2 hu p23)
   let p25:=fun hu=>k323 p24 hu
   let p26:=fun hu=>k526 a1 hu
   k80 p22 p25 p26
  have k639:c 12 = 0 → c 32 = 2 → c 34 ≠ 0 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k627 hu a4)
   let p1:=fun hu=>k309 hu a1
   let p2:=nn (fun hu=>k491 p0 hu p1 a0 a4)
   let p3:=fun hu=>k312 a1 hu
   let p4:=nn (fun hu=>k435 p2 a3 hu p3 a4)
   let p5:=fun hu=>k320 hu p4
   let p6:=nn (fun hu=>k51 a2 p5 hu)
   let p7:=fun hu=>k286 hu p6
   let p8:=fun hu=>k191 a0 hu
   let p9:=fun hu=>k227 p2 hu
   let p10:=nn (fun hu=>k55 hu p9 a4)
   let p11:=fun hu=>k331 p10 hu
   let p12:=fun hu=>k538 a0 hu
   let p13:=nn (fun hu=>k80 p11 hu p12)
   let p14:=fun hu=>k305 hu p13
   let p15:=nn (fun hu=>k590 a1 hu p7 p8 p14)
   let p16:=fun hu=>k250 hu p15
   let p17:=fun hu=>k133 p0 hu
   let p18:=nn (fun hu=>k634 a0 p7 p16 hu p17)
   let p19:=fun hu=>k303 hu a1
   let p20:=nn (fun hu=>k43 hu p14 p19)
   let p21:=fun hu=>k281 hu p20
   let p22:=nn (fun hu=>k39 p21 hu p7)
   k143 p18 p22
  have k640:c 18 ≠ 0 → c 19 ≠ 0 → c 23 ≠ 1 → c 31 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k627 hu a4)
   let p1:=fun hu=>k130 p0 hu
   let p2:=nn (fun hu=>k29 a0 hu p1)
   let p3:=fun hu=>k224 p2 hu
   let p4:=fun hu=>k520 a0 p1 hu a3 a4
   let p5:=nn (fun hu=>k36 p4 a2 hu)
   let p6:=fun hu=>k234 hu p5
   k31 a1 p3 p6
  have k641:c 35 ≠ 1 → c 34 ≠ 0 → c 3 ≠ 2 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k633 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k638 hu a0 a1 a2 a3 a4
   let p2:=nn (fun hu=>k47 p0 p1 hu)
   let p3:=fun hu=>k639 hu p2 a1 a3 a4
   let p4:=fun hu=>k589 hu
   let p5:=nn (fun hu=>k21 p3 hu p4)
   let p6:=fun hu=>k186 p5 hu
   let p7:=nn (fun hu=>k627 hu a4)
   let p8:=fun hu=>k133 p7 hu
   let p9:=nn (fun hu=>k64 hu p6 p8)
   let p10:=fun hu=>k235 hu p9
   let p11:=nn (fun hu=>k451 hu p5)
   let p12:=fun hu=>k269 hu p11
   let p13:=fun hu=>k309 hu p2
   let p14:=nn (fun hu=>k640 hu p10 p12 p13 a4)
   let p15:=fun hu=>k229 p14 hu
   let p16:=fun hu=>k226 p14 hu
   let p17:=nn (fun hu=>k55 p16 hu a4)
   let p18:=fun hu=>k332 p17 hu
   let p19:=fun hu=>k526 a0 hu
   let p20:=nn (fun hu=>k80 hu p18 p19)
   let p21:=fun hu=>k304 hu p20
   let p22:=fun hu=>k303 hu p2
   let p23:=nn (fun hu=>k43 p21 hu p22)
   let p24:=fun hu=>k282 hu p23
   let p25:=fun hu=>k329 p17 hu
   let p26:=fun hu=>k619 hu p15 p24 p2 a0 p25
   let p27:=nn (fun hu=>k628 p5 p26 hu p8)
   let p28:=fun hu=>k147 hu p2
   k615 p27 p24 p28 p26
  have k642:c 36 = 1 → c 32 ≠ 2 → c 12 = 0 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k332 a0 hu
   let p1:=fun hu=>k533 a1 hu
   let p2:=nn (fun hu=>k80 hu p0 p1)
   let p3:=fun hu=>k304 hu p2
   let p4:=fun hu=>k111 hu a0
   let p5:=fun hu=>k227 hu a0
   let p6:=fun hu=>k630 a2 p4 p5 hu a3 a4
   let p7:=nn (fun hu=>k47 p6 hu a1)
   let p8:=fun hu=>k302 hu p7
   let p9:=nn (fun hu=>k43 p3 p8 hu)
   let p10:=fun hu=>k283 hu p9
   let p11:=fun hu=>k317 p7 hu
   let p12:=nn (fun hu=>k627 hu a4)
   let p13:=fun hu=>k136 p12 hu
   let p14:=nn (fun hu=>k78 hu p11 p13)
   let p15:=fun hu=>k250 hu p14
   let p16:=fun hu=>k146 hu p7
   let p17:=fun hu=>k133 p12 hu
   k634 a2 p10 p15 p16 p17
  have k643:c 34 ≠ 0 → c 3 ≠ 2 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k641 hu a0 a1 a2 a3)
   let p1:=fun hu=>k183 hu p0
   let p2:=fun hu=>k589 hu
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=fun hu=>k639 p3 hu a0 a2 a3
   let p5:=fun hu=>k642 hu p4 p3 a2 a3
   let p6:=nn (fun hu=>k55 hu p5 a3)
   let p7:=fun hu=>k331 p6 hu
   let p8:=fun hu=>k539 hu
   let p9:=nn (fun hu=>k80 p7 hu p8)
   let p10:=fun hu=>k323 hu p9
   let p11:=nn (fun hu=>k51 a0 p10 hu)
   let p12:=fun hu=>k286 hu p11
   let p13:=fun hu=>k198 hu p0
   let p14:=fun hu=>k328 p6 hu
   let p15:=fun hu=>k321 p11 hu
   let p16:=nn (fun hu=>k66 p14 hu p15)
   let p17:=fun hu=>k180 hu p16
   let p18:=nn (fun hu=>k19 a2 p17 hu)
   let p19:=fun hu=>k175 p18 hu
   let p20:=nn (fun hu=>k22 hu p13 p19)
   let p21:=fun hu=>k194 p20 hu
   let p22:=nn (fun hu=>k47 p21 hu p4)
   let p23:=fun hu=>k146 hu p22
   let p24:=nn (fun hu=>k627 hu a3)
   let p25:=fun hu=>k133 p24 hu
   let p26:=nn (fun hu=>k634 p3 p12 hu p23 p25)
   let p27:=fun hu=>k317 p22 hu
   let p28:=fun hu=>k136 p24 hu
   let p29:=nn (fun hu=>k78 hu p27 p28)
   k250 p26 p29
  have k644:c 32 = 1 → c 44 = 1 → c 53 ≠ 1 → c 35 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k635 a1 hu a0 a3 a4
   let p1:=fun hu=>k589 hu
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k191 p2 hu
   let p4:=nn (fun hu=>k79 p3 a2 hu)
   let p5:=fun hu=>k289 hu p4
   let p6:=fun hu=>k317 a0 hu
   let p7:=nn (fun hu=>k624 a0 hu a4)
   let p8:=fun hu=>k136 p7 hu
   let p9:=nn (fun hu=>k78 hu p6 p8)
   let p10:=fun hu=>k250 hu p9
   let p11:=fun hu=>k146 hu a0
   let p12:=fun hu=>k133 p7 hu
   k634 p2 p5 p10 p11 p12
  have k645:c 32 = 0 → c 2 ≠ 0 → c 30 ≠ 1 → c 15 ≠ 1 → c 35 ≠ 1 → c 4 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k301 hu a0
   let p1:=nn (fun hu=>k43 p0 a2 hu)
   let p2:=fun hu=>k283 hu p1
   let p3:=fun hu=>k316 a0 hu
   let p4:=fun hu=>k136 a5 hu
   let p5:=nn (fun hu=>k78 p3 hu p4)
   let p6:=fun hu=>k251 hu p5
   let p7:=fun hu=>k145 hu a0
   let p8:=fun hu=>k632 hu p2 p6 p7
   let p9:=fun hu=>k133 a5 hu
   let p10:=fun hu=>k628 hu p8 p6 p9
   let p11:=fun hu=>k586 a0 hu
   let p12:=nn (fun hu=>k21 hu p10 p11)
   let p13:=fun hu=>k188 p12 hu
   let p14:=fun hu=>k490 hu p13
   let p15:=fun hu=>k489 hu p12
   let p16:=nn (fun hu=>k68 hu p14 p15)
   let p17:=fun hu=>k268 hu p16
   let p18:=fun hu=>k307 hu a0
   let p19:=fun hu=>k205 hu a0
   let p20:=nn (fun hu=>k25 p19 a3 hu)
   let p21:=fun hu=>k103 hu p20
   let p22:=nn (fun hu=>k5 a1 hu p21)
   let p23:=fun hu=>k108 p22 hu
   let p24:=nn (fun hu=>k44 p18 p23 hu)
   let p25:=fun hu=>k267 hu p24
   let p26:=nn (fun hu=>k36 p17 hu p25)
   let p27:=fun hu=>k313 a0 hu
   let p28:=fun hu=>k182 p12 hu
   let p29:=nn (fun hu=>k53 p28 a4 hu)
   let p30:=fun hu=>k327 p29 hu
   let p31:=nn (fun hu=>k70 p27 hu p30)
   k272 p26 p31
  have k646:c 12 = 0 → c 32 = 2 → c 30 ≠ 1 → c 53 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=nn (fun hu=>k64 p0 hu a4)
   let p2:=fun hu=>k248 hu p1
   let p3:=fun hu=>k191 a0 hu
   let p4:=nn (fun hu=>k79 p3 a3 hu)
   let p5:=fun hu=>k255 hu p4
   let p6:=nn (fun hu=>k34 hu p2 p5)
   let p7:=fun hu=>k289 hu p4
   let p8:=nn (fun hu=>k590 a1 hu p7 p3 a2)
   k250 p6 p8
  have k647:c 3 ≠ 2 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k643 hu a0 a1 a2)
   let p1:=fun hu=>k322 p0 hu
   let p2:=fun hu=>k539 hu
   let p3:=nn (fun hu=>k80 p1 hu p2)
   let p4:=fun hu=>k332 hu p3
   let p5:=nn (fun hu=>k55 hu p4 a2)
   let p6:=fun hu=>k226 hu p5
   let p7:=fun hu=>k110 hu p5
   let p8:=fun hu=>k305 hu p3
   let p9:=fun hu=>k209 hu p3
   let p10:=fun hu=>k116 hu p0
   let p11:=nn (fun hu=>k7 p10 hu a0)
   let p12:=fun hu=>k120 p11 hu
   let p13:=nn (fun hu=>k627 hu a2)
   let p14:=fun hu=>k645 hu p7 p8 p9 p12 p13
   let p15:=fun hu=>k319 p0 hu
   let p16:=fun hu=>k114 p11 hu
   let p17:=nn (fun hu=>k19 a1 p16 hu)
   let p18:=fun hu=>k181 p17 hu
   let p19:=nn (fun hu=>k66 p15 hu p18)
   let p20:=fun hu=>k123 p11 hu
   let p21:=fun hu=>k644 hu p19 p20 p12 a2
   let p22:=nn (fun hu=>k47 p14 p21 hu)
   let p23:=fun hu=>k133 p13 hu
   let p24:=fun hu=>k646 hu p22 p8 p20 p23
   let p25:=fun hu=>k589 hu
   let p26:=nn (fun hu=>k21 p24 hu p25)
   let p27:=fun hu=>k186 p26 hu
   let p28:=nn (fun hu=>k64 hu p27 p23)
   let p29:=fun hu=>k235 hu p28
   let p30:=fun hu=>k309 hu p22
   let p31:=fun hu=>k130 p13 hu
   let p32:=nn (fun hu=>k29 p6 hu p31)
   let p33:=fun hu=>k224 p32 hu
   let p34:=fun hu=>k457 hu p30 p7 p33
   let p35:=nn (fun hu=>k637 p26 p34 hu p9 a2)
   let p36:=fun hu=>k266 hu p35
   k640 p6 p29 p36 p30 a2
  have k648:c 12 = 1 → c 32 ≠ 1 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k183 a0 hu
   let p1:=nn (fun hu=>k647 hu a2 a3)
   let p2:=fun hu=>k121 p1 hu
   let p3:=nn (fun hu=>k53 hu p0 p2)
   let p4:=fun hu=>k197 hu p3
   let p5:=fun hu=>k115 p1 hu
   let p6:=nn (fun hu=>k19 a2 hu p5)
   let p7:=fun hu=>k174 p6 hu
   let p8:=nn (fun hu=>k22 p4 p7 hu)
   let p9:=fun hu=>k196 p8 hu
   let p10:=nn (fun hu=>k47 hu a1 p9)
   let p11:=fun hu=>k211 hu p10
   let p12:=nn (fun hu=>k627 hu a3)
   let p13:=fun hu=>k127 p12 hu
   let p14:=nn (fun hu=>k26 p11 hu p13)
   let p15:=fun hu=>k215 p14 hu
   let p16:=fun hu=>k310 p10 hu
   let p17:=fun hu=>k177 p6 hu
   let p18:=nn (fun hu=>k59 p16 p17 hu)
   let p19:=fun hu=>k338 p18 hu
   let p20:=nn (fun hu=>k72 hu p15 p19)
   let p21:=fun hu=>k229 hu p20
   let p22:=fun hu=>k130 p12 hu
   let p23:=nn (fun hu=>k29 p21 hu p22)
   let p24:=fun hu=>k227 p23 hu
   let p25:=nn (fun hu=>k55 hu p24 a3)
   let p26:=fun hu=>k301 hu p10
   let p27:=fun hu=>k192 a0 hu
   let p28:=fun hu=>k124 p1 hu
   let p29:=nn (fun hu=>k79 hu p27 p28)
   let p30:=fun hu=>k316 p10 hu
   let p31:=fun hu=>k136 p12 hu
   let p32:=nn (fun hu=>k78 p30 hu p31)
   let p33:=fun hu=>k251 hu p32
   let p34:=fun hu=>k145 hu p10
   let p35:=nn (fun hu=>k632 p29 hu p33 p34)
   let p36:=fun hu=>k283 p35 hu
   let p37:=nn (fun hu=>k43 p26 hu p36)
   let p38:=fun hu=>k305 p37 hu
   let p39:=fun hu=>k464 a0 hu
   let p40:=nn (fun hu=>k80 hu p38 p39)
   k331 p25 p40
  have k649:c 32 ≠ 1 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k648 hu a0 a1 a2
   let p1:=fun hu=>k589 hu
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k185 p2 hu
   let p4:=nn (fun hu=>k627 hu a2)
   let p5:=fun hu=>k133 p4 hu
   let p6:=nn (fun hu=>k64 p3 hu p5)
   let p7:=fun hu=>k248 hu p6
   let p8:=nn (fun hu=>k647 hu a1 a2)
   let p9:=fun hu=>k115 p8 hu
   let p10:=nn (fun hu=>k19 a1 hu p9)
   let p11:=fun hu=>k180 p10 hu
   let p12:=fun hu=>k177 p10 hu
   let p13:=fun hu=>k493 hu p7 p2 p11 p12 a1 a2
   let p14:=fun hu=>k642 hu p13 p2 a1 a2
   let p15:=nn (fun hu=>k55 hu p14 a2)
   let p16:=fun hu=>k331 p15 hu
   let p17:=fun hu=>k539 hu
   let p18:=nn (fun hu=>k80 p16 hu p17)
   let p19:=fun hu=>k323 hu p18
   let p20:=fun hu=>k118 p8 hu
   let p21:=nn (fun hu=>k51 hu p19 p20)
   let p22:=fun hu=>k284 hu p21
   let p23:=fun hu=>k191 p2 hu
   let p24:=fun hu=>k124 p8 hu
   let p25:=nn (fun hu=>k79 p23 hu p24)
   let p26:=fun hu=>k288 hu p25
   let p27:=nn (fun hu=>k47 hu a0 p13)
   let p28:=fun hu=>k301 hu p27
   let p29:=fun hu=>k305 hu p18
   let p30:=nn (fun hu=>k43 p28 p29 hu)
   let p31:=fun hu=>k283 hu p30
   k39 p22 p26 p31
  have k650:c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k649 hu a0 a1)
   let p1:=fun hu=>k146 hu p0
   let p2:=fun hu=>k317 p0 hu
   let p3:=nn (fun hu=>k627 hu a1)
   let p4:=fun hu=>k136 p3 hu
   let p5:=nn (fun hu=>k78 hu p2 p4)
   let p6:=fun hu=>k250 hu p5
   let p7:=nn (fun hu=>k647 hu a0 a1)
   let p8:=fun hu=>k124 p7 hu
   let p9:=fun hu=>k552 hu p1 p6 p8
   let p10:=fun hu=>k212 hu p0
   let p11:=fun hu=>k115 p7 hu
   let p12:=nn (fun hu=>k19 a0 hu p11)
   let p13:=nn (fun hu=>k484 p3 hu p10 p12 a1)
   let p14:=fun hu=>k226 p13 hu
   let p15:=nn (fun hu=>k55 p14 hu a1)
   let p16:=fun hu=>k332 p15 hu
   let p17:=fun hu=>k539 hu
   let p18:=nn (fun hu=>k80 hu p16 p17)
   let p19:=fun hu=>k322 hu p18
   let p20:=fun hu=>k118 p7 hu
   let p21:=nn (fun hu=>k51 p19 hu p20)
   let p22:=fun hu=>k285 hu p21
   let p23:=fun hu=>k304 hu p18
   let p24:=fun hu=>k302 hu p0
   let p25:=nn (fun hu=>k43 p23 p24 hu)
   let p26:=fun hu=>k283 hu p25
   k39 p9 p22 p26
  have k651:c 32 = 1 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k146 hu a0
   let p1:=fun hu=>k317 a0 hu
   let p2:=nn (fun hu=>k624 a0 hu a1)
   let p3:=fun hu=>k136 p2 hu
   let p4:=nn (fun hu=>k78 hu p1 p3)
   let p5:=fun hu=>k250 hu p4
   let p6:=nn (fun hu=>k650 hu a1)
   let p7:=fun hu=>k176 p6 hu
   let p8:=fun hu=>k127 p2 hu
   let p9:=nn (fun hu=>k498 a0 p7 hu p8)
   let p10:=fun hu=>k345 hu p9
   let p11:=fun hu=>k230 hu p9
   let p12:=fun hu=>k130 p2 hu
   let p13:=nn (fun hu=>k29 hu p11 p12)
   let p14:=fun hu=>k226 p13 hu
   let p15:=nn (fun hu=>k55 p14 hu a1)
   let p16:=fun hu=>k332 p15 hu
   let p17:=fun hu=>k49 a0 hu
   let p18:=fun hu=>k533 p17 hu
   let p19:=nn (fun hu=>k80 hu p16 p18)
   let p20:=fun hu=>k322 hu p19
   let p21:=nn (fun hu=>k625 p6 hu p10 p20)
   let p22:=fun hu=>k124 p21 hu
   let p23:=fun hu=>k552 hu p0 p5 p22
   let p24:=fun hu=>k179 p6 hu
   let p25:=nn (fun hu=>k66 p24 p10 hu)
   let p26:=fun hu=>k321 hu p25
   let p27:=nn (fun hu=>k51 p20 hu p26)
   let p28:=fun hu=>k285 hu p27
   let p29:=fun hu=>k304 hu p19
   let p30:=fun hu=>k302 hu a0
   let p31:=nn (fun hu=>k43 p29 p30 hu)
   let p32:=fun hu=>k283 hu p31
   k39 p23 p28 p32
  have k652:c 48 = 1 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k215 hu a0
   let p1:=nn (fun hu=>k627 hu a1)
   let p2:=fun hu=>k127 p1 hu
   let p3:=nn (fun hu=>k26 hu p0 p2)
   let p4:=fun hu=>k211 p3 hu
   let p5:=fun hu=>k651 hu a1
   let p6:=nn (fun hu=>k650 hu a1)
   let p7:=fun hu=>k176 p6 hu
   let p8:=fun hu=>k337 hu a0
   let p9:=nn (fun hu=>k59 p7 p8 hu)
   let p10:=fun hu=>k312 hu p9
   k47 p4 p5 p10
  have k653:c 12 ≠ 1 → c 12 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k21 a1 a0 hu)
   k589 p0
  have k654:c 54 ≠ 1 → c 54 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k80 a1 a0 hu)
   k539 p0
  have k655:c 46 = 2 → c 23 ≠ 0 → c 35 ≠ 0 → c 42 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k364 a0 a3 a4 a2 a1 hu)
   let p1:=nn (fun hu=>k584 a3 hu p0)
   k588 p1 p0
  have k656:c 32 = 2 → c 12 = 0 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k627 hu a2)
   let p1:=fun hu=>k309 hu a0
   let p2:=nn (fun hu=>k491 p0 hu p1 a1 a2)
   let p3:=fun hu=>k227 p2 hu
   let p4:=nn (fun hu=>k55 hu p3 a2)
   let p5:=fun hu=>k331 p4 hu
   let p6:=nn (fun hu=>k654 hu p5)
   let p7:=fun hu=>k305 hu p6
   let p8:=nn (fun hu=>k650 hu a2)
   let p9:=fun hu=>k113 hu p8
   let p10:=fun hu=>k182 a1 hu
   let p11:=fun hu=>k173 p8 hu
   let p12:=fun hu=>k196 hu a0
   let p13:=nn (fun hu=>k22 p11 hu p12)
   let p14:=fun hu=>k198 p13 hu
   let p15:=nn (fun hu=>k53 p10 p14 hu)
   let p16:=fun hu=>k121 hu p15
   let p17:=nn (fun hu=>k7 p9 hu p16)
   let p18:=fun hu=>k123 p17 hu
   let p19:=fun hu=>k133 p0 hu
   k646 a1 a0 p7 p18 p19
  have k657:c 54 = 1 → c 12 = 0 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k323 hu a0
   let p1:=nn (fun hu=>k650 hu a2)
   let p2:=fun hu=>k113 hu p1
   let p3:=fun hu=>k651 hu a2
   let p4:=fun hu=>k656 hu a1 a2
   let p5:=nn (fun hu=>k47 hu p3 p4)
   let p6:=fun hu=>k332 hu a0
   let p7:=nn (fun hu=>k55 hu p6 a2)
   let p8:=fun hu=>k110 hu p7
   let p9:=fun hu=>k305 hu a0
   let p10:=fun hu=>k209 hu a0
   let p11:=nn (fun hu=>k627 hu a2)
   let p12:=nn (fun hu=>k645 p5 p8 p9 p10 hu p11)
   let p13:=fun hu=>k120 hu p12
   let p14:=nn (fun hu=>k7 p2 p13 hu)
   let p15:=fun hu=>k118 p14 hu
   let p16:=nn (fun hu=>k51 hu p0 p15)
   let p17:=fun hu=>k284 hu p16
   let p18:=fun hu=>k191 a1 hu
   let p19:=fun hu=>k124 p14 hu
   let p20:=nn (fun hu=>k79 p18 hu p19)
   let p21:=fun hu=>k288 hu p20
   let p22:=fun hu=>k301 hu p5
   let p23:=nn (fun hu=>k43 p22 p9 hu)
   let p24:=fun hu=>k283 hu p23
   k39 p17 p21 p24
  have k658:c 36 = 1 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k227 hu a0
   let p1:=nn (fun hu=>k627 hu a1)
   let p2:=fun hu=>k130 p1 hu
   let p3:=nn (fun hu=>k29 hu p0 p2)
   let p4:=fun hu=>k229 p3 hu
   let p5:=fun hu=>k652 hu a1
   let p6:=nn (fun hu=>k650 hu a1)
   let p7:=fun hu=>k179 p6 hu
   let p8:=fun hu=>k329 a0 hu
   let p9:=nn (fun hu=>k66 p7 p8 hu)
   let p10:=fun hu=>k346 p9 hu
   k72 p4 p5 p10
  have k659:c 36 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k658 hu a0
   let p1:=nn (fun hu=>k55 hu p0 a0)
   let p2:=fun hu=>k226 hu p1
   let p3:=fun hu=>k331 p1 hu
   let p4:=nn (fun hu=>k654 hu p3)
   let p5:=fun hu=>k657 p4 hu a0
   let p6:=nn (fun hu=>k653 hu p5)
   let p7:=fun hu=>k186 p6 hu
   let p8:=nn (fun hu=>k627 hu a0)
   let p9:=fun hu=>k133 p8 hu
   let p10:=nn (fun hu=>k64 hu p7 p9)
   let p11:=fun hu=>k235 hu p10
   let p12:=nn (fun hu=>k451 hu p6)
   let p13:=fun hu=>k269 hu p12
   let p14:=fun hu=>k110 hu p1
   let p15:=fun hu=>k305 hu p4
   let p16:=fun hu=>k209 hu p4
   let p17:=fun hu=>k183 p6 hu
   let p18:=fun hu=>k645 hu p14 p15 p16 p17 p8
   let p19:=fun hu=>k651 hu a0
   let p20:=nn (fun hu=>k47 p18 p19 hu)
   let p21:=fun hu=>k309 hu p20
   k640 p2 p11 p13 p21 a0
  have k660:c 2 = 2 → False :=fun a0=>
   let p0:=fun hu=>k112 a0 hu
   k659 p0
  have k661:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k130 hu a0
   let p1:=fun hu=>k228 a0 hu
   k627 p0 p1
  have k662:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k330 hu a0
   k659 p0
  have k663:c 4 = 2 → c 3 = 0 → c 15 ≠ 1 → c 12 = 1 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k451 hu a3)
   let p1:=fun hu=>k269 hu p0
   let p2:=fun hu=>k186 a3 hu
   let p3:=fun hu=>k133 a0 hu
   let p4:=nn (fun hu=>k64 hu p2 p3)
   let p5:=fun hu=>k235 hu p4
   let p6:=nn (fun hu=>k31 p5 a4 hu)
   let p7:=fun hu=>k234 p6 hu
   let p8:=nn (fun hu=>k36 hu p1 p7)
   let p9:=fun hu=>k122 a1 hu
   let p10:=nn (fun hu=>k628 a3 p9 hu p3)
   let p11:=fun hu=>k251 p10 hu
   let p12:=fun hu=>k136 a0 hu
   let p13:=nn (fun hu=>k78 hu p11 p12)
   let p14:=fun hu=>k316 hu p13
   let p15:=fun hu=>k271 p8 hu
   let p16:=fun hu=>k119 a1 hu
   let p17:=fun hu=>k183 a3 hu
   let p18:=nn (fun hu=>k53 p16 p17 hu)
   let p19:=fun hu=>k327 p18 hu
   let p20:=nn (fun hu=>k70 p15 hu p19)
   let p21:=fun hu=>k314 hu p20
   let p22:=nn (fun hu=>k47 p14 p21 hu)
   let p23:=fun hu=>k309 hu p22
   let p24:=nn (fun hu=>k457 p8 p23 hu a4)
   let p25:=fun hu=>k207 hu p22
   let p26:=nn (fun hu=>k25 hu a2 p25)
   k101 p24 p26
  have k664:c 3 = 0 → c 26 ≠ 2 → c 30 ≠ 1 → c 15 ≠ 1 → c 12 = 1 → c 16 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k129 hu a6
   let p1:=fun hu=>k224 a6 hu
   let p2:=fun hu=>k663 hu a0 a3 a4 p1
   let p3:=nn (fun hu=>k11 hu p0 p2)
   let p4:=fun hu=>k125 p3 hu
   let p5:=nn (fun hu=>k26 p4 hu a5)
   let p6:=fun hu=>k212 p5 hu
   let p7:=fun hu=>k134 p3 hu
   let p8:=fun hu=>k122 a0 hu
   let p9:=fun hu=>k590 hu p7 a1 p8 a2
   let p10:=nn (fun hu=>k47 hu p6 p9)
   let p11:=fun hu=>k307 hu p10
   let p12:=fun hu=>k30 hu a6
   let p13:=fun hu=>k186 a4 hu
   let p14:=fun hu=>k407 hu p12 p13 p2
   let p15:=nn (fun hu=>k31 hu p1 p14)
   let p16:=fun hu=>k104 hu p15
   let p17:=fun hu=>k660 hu
   let p18:=nn (fun hu=>k5 p16 hu p17)
   let p19:=fun hu=>k108 p18 hu
   let p20:=fun hu=>k232 p15 hu
   let p21:=nn (fun hu=>k451 hu a4)
   let p22:=fun hu=>k269 hu p21
   let p23:=nn (fun hu=>k36 p20 p22 hu)
   let p24:=fun hu=>k267 p23 hu
   k44 p11 p19 p24
  have k665:c 4 ≠ 2 → c 26 ≠ 2 → c 30 ≠ 1 → c 12 = 1 → c 16 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k224 a5 hu
   let p1:=fun hu=>k30 hu a5
   let p2:=fun hu=>k186 a3 hu
   let p3:=fun hu=>k407 hu p1 p2 a0
   let p4:=nn (fun hu=>k31 hu p0 p3)
   let p5:=fun hu=>k104 hu p4
   let p6:=fun hu=>k660 hu
   let p7:=nn (fun hu=>k5 p5 hu p6)
   let p8:=fun hu=>k108 p7 hu
   let p9:=fun hu=>k232 p4 hu
   let p10:=nn (fun hu=>k451 hu a3)
   let p11:=fun hu=>k269 hu p10
   let p12:=nn (fun hu=>k36 p9 p11 hu)
   let p13:=fun hu=>k267 p12 hu
   let p14:=nn (fun hu=>k44 hu p8 p13)
   let p15:=fun hu=>k307 p14 hu
   let p16:=fun hu=>k230 a5 hu
   let p17:=fun hu=>k599 hu p16 p1 a0
   let p18:=nn (fun hu=>k26 p17 hu a4)
   let p19:=fun hu=>k212 p18 hu
   let p20:=nn (fun hu=>k47 p15 p19 hu)
   let p21:=fun hu=>k129 hu a5
   let p22:=nn (fun hu=>k11 hu p21 a0)
   let p23:=fun hu=>k134 p22 hu
   let p24:=nn (fun hu=>k590 p20 p23 a1 hu a2)
   let p25:=fun hu=>k253 hu p24
   let p26:=fun hu=>k318 p20 hu
   let p27:=nn (fun hu=>k78 p23 hu p26)
   let p28:=fun hu=>k251 hu p27
   let p29:=fun hu=>k131 p22 hu
   let p30:=nn (fun hu=>k64 p29 p2 hu)
   let p31:=fun hu=>k249 hu p30
   k34 p25 p28 p31
  have k666:c 32 = 1 → c 46 ≠ 0 → c 11 ≠ 1 → c 3 ≠ 0 → c 16 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k579 a0 a3 a4 a5 a2 hu)
   let p1:=fun hu=>k314 a0 hu
   let p2:=nn (fun hu=>k70 a1 p1 hu)
   k327 p0 p2
  have k667:c 32 = 2 → c 23 = 0 → c 15 ≠ 1 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k309 hu a0
   let p1:=nn (fun hu=>k457 a1 p0 hu a3)
   let p2:=fun hu=>k207 hu a0
   let p3:=nn (fun hu=>k25 hu a2 p2)
   k101 p1 p3
  have k668:c 54 = 1 → c 12 = 1 → c 34 ≠ 0 → c 16 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k451 hu a1)
   let p1:=fun hu=>k269 hu p0
   let p2:=fun hu=>k186 a1 hu
   let p3:=fun hu=>k323 hu a0
   let p4:=nn (fun hu=>k51 a2 p3 hu)
   let p5:=fun hu=>k286 hu p4
   let p6:=fun hu=>k305 hu a0
   let p7:=nn (fun hu=>k665 hu p5 p6 a1 a3 a4)
   let p8:=fun hu=>k133 p7 hu
   let p9:=nn (fun hu=>k64 hu p2 p8)
   let p10:=fun hu=>k235 hu p9
   let p11:=fun hu=>k224 a4 hu
   let p12:=nn (fun hu=>k31 p10 p11 hu)
   let p13:=fun hu=>k234 p12 hu
   let p14:=nn (fun hu=>k36 hu p1 p13)
   let p15:=fun hu=>k271 p14 hu
   let p16:=fun hu=>k209 hu a0
   let p17:=fun hu=>k664 hu p5 p6 p16 a1 a3 a4
   let p18:=fun hu=>k118 hu p4
   let p19:=nn (fun hu=>k7 p17 hu p18)
   let p20:=fun hu=>k114 p19 hu
   let p21:=fun hu=>k230 a4 hu
   let p22:=fun hu=>k666 hu p15 p20 p17 a3 p21
   let p23:=fun hu=>k667 hu p14 p16 p11
   let p24:=nn (fun hu=>k47 hu p22 p23)
   let p25:=fun hu=>k316 p24 hu
   let p26:=fun hu=>k136 p7 hu
   let p27:=nn (fun hu=>k78 p25 hu p26)
   let p28:=fun hu=>k251 hu p27
   let p29:=nn (fun hu=>k628 a1 hu p28 p8)
   let p30:=fun hu=>k145 hu p24
   k632 p29 p5 p28 p30
  have k669:c 19 = 2 → c 3 ≠ 2 → c 52 ≠ 0 → c 6 ≠ 0 → c 12 = 1 → c 34 ≠ 0 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k186 a4 hu
   let p1:=nn (fun hu=>k407 a0 a6 p0 hu)
   let p2:=fun hu=>k136 p1 hu
   let p3:=nn (fun hu=>k78 a2 hu p2)
   let p4:=fun hu=>k251 hu p3
   let p5:=fun hu=>k237 a0 hu
   let p6:=nn (fun hu=>k628 a4 hu p4 p5)
   let p7:=fun hu=>k122 hu p6
   let p8:=nn (fun hu=>k7 p7 hu a1)
   let p9:=nn (fun hu=>k632 p6 hu p4 a3)
   let p10:=fun hu=>k286 p9 hu
   let p11:=nn (fun hu=>k51 a5 hu p10)
   k117 p8 p11
  have k670:c 32 = 0 → c 12 = 1 → c 44 = 0 → c 38 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k307 hu a0
   let p1:=fun hu=>k224 a4 hu
   let p2:=fun hu=>k179 hu a2
   let p3:=fun hu=>k310 a0 hu
   let p4:=nn (fun hu=>k59 p3 hu a3)
   let p5:=fun hu=>k177 hu p4
   let p6:=nn (fun hu=>k19 p2 p5 hu)
   let p7:=fun hu=>k115 hu p6
   let p8:=fun hu=>k316 a0 hu
   let p9:=fun hu=>k145 hu a0
   let p10:=fun hu=>k319 hu a2
   let p11:=fun hu=>k30 hu a4
   let p12:=fun hu=>k669 hu p7 p8 p9 a1 p10 p11
   let p13:=nn (fun hu=>k31 hu p1 p12)
   let p14:=fun hu=>k104 hu p13
   let p15:=fun hu=>k660 hu
   let p16:=nn (fun hu=>k5 p14 hu p15)
   let p17:=fun hu=>k108 p16 hu
   let p18:=fun hu=>k232 p13 hu
   let p19:=nn (fun hu=>k451 hu a1)
   let p20:=fun hu=>k269 hu p19
   let p21:=nn (fun hu=>k36 p18 p20 hu)
   let p22:=fun hu=>k267 p21 hu
   k44 p0 p17 p22
  have k671:c 19 = 0 → c 32 ≠ 0 → c 15 ≠ 0 → c 42 ≠ 1 → c 16 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k230 a5 hu
   let p1:=fun hu=>k30 hu a5
   let p2:=fun hu=>k235 a0 hu
   let p3:=nn (fun hu=>k64 p2 a3 hu)
   let p4:=fun hu=>k133 hu p3
   let p5:=fun hu=>k599 hu p0 p1 p4
   let p6:=nn (fun hu=>k26 p5 hu a4)
   let p7:=fun hu=>k212 p6 hu
   let p8:=fun hu=>k104 hu a0
   let p9:=fun hu=>k660 hu
   let p10:=nn (fun hu=>k5 p8 hu p9)
   let p11:=fun hu=>k102 p10 hu
   let p12:=nn (fun hu=>k25 a2 p11 hu)
   let p13:=fun hu=>k207 p12 hu
   k47 a1 p7 p13
  have k672:c 2 ≠ 0 → c 32 ≠ 0 → c 12 = 1 → c 34 ≠ 0 → c 16 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k668 hu a2 a3 a4 a5
   let p1:=nn (fun hu=>k654 p0 hu)
   let p2:=fun hu=>k208 hu p1
   let p3:=fun hu=>k660 hu
   let p4:=nn (fun hu=>k5 a0 hu p3)
   let p5:=fun hu=>k102 p4 hu
   let p6:=nn (fun hu=>k25 p2 p5 hu)
   let p7:=fun hu=>k207 p6 hu
   let p8:=nn (fun hu=>k47 a1 hu p7)
   let p9:=fun hu=>k146 hu p8
   let p10:=fun hu=>k186 a2 hu
   let p11:=fun hu=>k671 hu a1 p2 p10 a4 a5
   let p12:=fun hu=>k224 a5 hu
   let p13:=nn (fun hu=>k31 p11 p12 hu)
   let p14:=fun hu=>k237 p13 hu
   let p15:=nn (fun hu=>k64 hu p10 p14)
   let p16:=fun hu=>k247 hu p15
   let p17:=nn (fun hu=>k451 hu a2)
   let p18:=fun hu=>k269 hu p17
   let p19:=fun hu=>k234 p13 hu
   let p20:=nn (fun hu=>k36 hu p18 p19)
   let p21:=fun hu=>k271 p20 hu
   let p22:=fun hu=>k314 p8 hu
   let p23:=nn (fun hu=>k70 p21 p22 hu)
   let p24:=fun hu=>k327 hu p23
   let p25:=fun hu=>k195 hu p8
   let p26:=fun hu=>k183 a2 hu
   let p27:=fun hu=>k30 hu a5
   let p28:=nn (fun hu=>k407 p13 p27 p10 hu)
   let p29:=fun hu=>k663 p28 hu p5 a2 p12
   let p30:=fun hu=>k230 a5 hu
   let p31:=nn (fun hu=>k666 p8 p21 hu p29 a4 p30)
   let p32:=fun hu=>k20 hu p31
   let p33:=nn (fun hu=>k636 p24 p25 p26 hu p32)
   let p34:=fun hu=>k124 p33 hu
   let p35:=fun hu=>k552 hu p9 p16 p34
   let p36:=fun hu=>k304 hu p1
   let p37:=fun hu=>k302 hu p8
   let p38:=nn (fun hu=>k43 p36 p37 hu)
   let p39:=fun hu=>k283 hu p38
   let p40:=nn (fun hu=>k39 p35 hu p39)
   let p41:=fun hu=>k118 p33 hu
   let p42:=nn (fun hu=>k51 a3 hu p41)
   k285 p40 p42
  have k673:c 32 = 1 → c 21 ≠ 0 → c 46 ≠ 0 → c 30 ≠ 0 → c 35 ≠ 1 → c 44 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k146 hu a0
   let p1:=fun hu=>k314 a0 hu
   let p2:=nn (fun hu=>k70 a2 p1 hu)
   let p3:=fun hu=>k327 hu p2
   let p4:=fun hu=>k195 hu a0
   let p5:=fun hu=>k179 hu a5
   let p6:=nn (fun hu=>k636 p3 p4 a4 hu p5)
   let p7:=fun hu=>k124 p6 hu
   let p8:=fun hu=>k552 hu p0 a1 p7
   let p9:=fun hu=>k302 hu a0
   let p10:=nn (fun hu=>k43 a3 p9 hu)
   let p11:=fun hu=>k283 hu p10
   let p12:=nn (fun hu=>k39 p8 hu p11)
   let p13:=fun hu=>k319 hu a5
   let p14:=fun hu=>k118 p6 hu
   let p15:=nn (fun hu=>k51 p13 hu p14)
   k285 p12 p15
  have k674:c 12 = 1 → c 44 ≠ 1 → c 48 ≠ 0 → c 18 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k662 hu
   let p1:=nn (fun hu=>k66 hu a1 p0)
   let p2:=fun hu=>k319 hu p1
   let p3:=fun hu=>k230 a3 hu
   let p4:=nn (fun hu=>k72 a2 p3 hu)
   let p5:=fun hu=>k216 hu p4
   let p6:=fun hu=>k668 hu a0 p2 p5 a3
   let p7:=nn (fun hu=>k654 p6 hu)
   let p8:=fun hu=>k304 hu p7
   let p9:=fun hu=>k338 hu p4
   let p10:=fun hu=>k670 hu a0 p1 p9 a3
   let p11:=fun hu=>k186 a0 hu
   let p12:=nn (fun hu=>k672 hu p10 a0 p2 p5 a3)
   let p13:=fun hu=>k104 p12 hu
   let p14:=fun hu=>k224 a3 hu
   let p15:=nn (fun hu=>k31 p13 p14 hu)
   let p16:=fun hu=>k237 p15 hu
   let p17:=nn (fun hu=>k64 hu p11 p16)
   let p18:=fun hu=>k247 hu p17
   let p19:=nn (fun hu=>k451 hu a0)
   let p20:=fun hu=>k269 hu p19
   let p21:=fun hu=>k234 p15 hu
   let p22:=nn (fun hu=>k36 hu p20 p21)
   let p23:=fun hu=>k271 p22 hu
   let p24:=fun hu=>k183 a0 hu
   let p25:=fun hu=>k673 hu p18 p23 p8 p24 p1
   let p26:=nn (fun hu=>k47 p10 p25 hu)
   let p27:=fun hu=>k303 hu p26
   let p28:=nn (fun hu=>k43 p8 hu p27)
   let p29:=fun hu=>k282 hu p28
   let p30:=fun hu=>k619 hu a2 p29 p26 p24 a1
   let p31:=nn (fun hu=>k628 a0 p30 hu p16)
   let p32:=fun hu=>k147 hu p26
   k615 p31 p29 p32 p30
  have k675:c 2 = 0 → c 31 ≠ 2 → c 23 ≠ 0 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 a0 hu
   let p1:=nn (fun hu=>k44 p0 hu a1)
   let p2:=fun hu=>k266 hu p1
   let p3:=fun hu=>k104 a0 hu
   let p4:=nn (fun hu=>k31 p3 a3 hu)
   let p5:=fun hu=>k234 p4 hu
   k36 a2 p2 p5
  have k676:c 32 = 2 → c 12 = 0 → c 34 ≠ 0 → c 18 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k309 hu a0
   let p1:=fun hu=>k188 a1 hu
   let p2:=fun hu=>k490 hu p1
   let p3:=fun hu=>k489 hu a1
   let p4:=nn (fun hu=>k68 hu p2 p3)
   let p5:=fun hu=>k268 hu p4
   let p6:=fun hu=>k224 a3 hu
   let p7:=fun hu=>k675 hu p0 p5 p6
   let p8:=fun hu=>k660 hu
   let p9:=nn (fun hu=>k5 p7 hu p8)
   let p10:=fun hu=>k102 p9 hu
   let p11:=fun hu=>k207 hu a0
   let p12:=nn (fun hu=>k25 hu p10 p11)
   let p13:=fun hu=>k208 p12 hu
   let p14:=nn (fun hu=>k654 hu p13)
   let p15:=fun hu=>k323 hu p14
   let p16:=nn (fun hu=>k51 a2 p15 hu)
   let p17:=fun hu=>k286 hu p16
   let p18:=fun hu=>k191 a1 hu
   let p19:=fun hu=>k305 hu p14
   let p20:=nn (fun hu=>k590 a0 hu p17 p18 p19)
   let p21:=fun hu=>k250 hu p20
   let p22:=fun hu=>k303 hu a0
   let p23:=nn (fun hu=>k43 hu p19 p22)
   let p24:=fun hu=>k281 hu p23
   let p25:=nn (fun hu=>k39 p24 hu p17)
   let p26:=fun hu=>k143 hu p25
   let p27:=fun hu=>k230 a3 hu
   let p28:=fun hu=>k30 hu a3
   let p29:=nn (fun hu=>k596 a0 p18 p27 p17 p28 p19 hu)
   let p30:=fun hu=>k133 p29 hu
   k634 a1 p17 p21 p26 p30
  have k677:c 32 = 1 → c 12 = 0 → c 34 ≠ 0 → c 16 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=fun hu=>k212 hu a0
   let p2:=nn (fun hu=>k26 hu p1 a3)
   let p3:=fun hu=>k230 a4 hu
   let p4:=fun hu=>k30 hu a4
   let p5:=nn (fun hu=>k599 p2 p3 p4 hu)
   let p6:=fun hu=>k136 p5 hu
   let p7:=nn (fun hu=>k78 hu p0 p6)
   let p8:=fun hu=>k250 hu p7
   let p9:=fun hu=>k146 hu a0
   let p10:=fun hu=>k133 p5 hu
   let p11:=nn (fun hu=>k634 a1 hu p8 p9 p10)
   let p12:=fun hu=>k286 p11 hu
   let p13:=nn (fun hu=>k51 a2 hu p12)
   let p14:=fun hu=>k323 p13 hu
   let p15:=fun hu=>k302 hu a0
   let p16:=fun hu=>k283 p11 hu
   let p17:=nn (fun hu=>k43 hu p15 p16)
   let p18:=fun hu=>k304 p17 hu
   k654 p14 p18
  have k678:c 44 ≠ 1 → c 48 ≠ 0 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k674 hu a0 a1 a2
   let p1:=nn (fun hu=>k653 p0 hu)
   let p2:=fun hu=>k188 p1 hu
   let p3:=fun hu=>k490 hu p2
   let p4:=fun hu=>k489 hu p1
   let p5:=nn (fun hu=>k68 hu p3 p4)
   let p6:=fun hu=>k268 hu p5
   let p7:=fun hu=>k662 hu
   let p8:=nn (fun hu=>k66 hu a0 p7)
   let p9:=fun hu=>k319 hu p8
   let p10:=fun hu=>k230 a2 hu
   let p11:=nn (fun hu=>k72 a1 p10 hu)
   let p12:=fun hu=>k216 hu p11
   let p13:=fun hu=>k677 hu p1 p9 p12 a2
   let p14:=fun hu=>k676 hu p1 p9 a2
   let p15:=nn (fun hu=>k47 hu p13 p14)
   let p16:=fun hu=>k313 p15 hu
   let p17:=fun hu=>k182 p1 hu
   let p18:=fun hu=>k194 hu p15
   let p19:=fun hu=>k179 hu p8
   let p20:=fun hu=>k310 p15 hu
   let p21:=fun hu=>k338 hu p11
   let p22:=nn (fun hu=>k59 p20 hu p21)
   let p23:=fun hu=>k177 hu p22
   let p24:=nn (fun hu=>k19 p19 p23 hu)
   let p25:=fun hu=>k175 p24 hu
   let p26:=nn (fun hu=>k22 p18 hu p25)
   let p27:=fun hu=>k198 p26 hu
   let p28:=nn (fun hu=>k53 p17 p27 hu)
   let p29:=fun hu=>k327 p28 hu
   let p30:=nn (fun hu=>k70 p16 hu p29)
   let p31:=fun hu=>k272 hu p30
   let p32:=nn (fun hu=>k36 p6 p31 hu)
   let p33:=fun hu=>k267 p32 hu
   let p34:=fun hu=>k224 a2 hu
   let p35:=fun hu=>k675 hu p33 p6 p34
   let p36:=fun hu=>k660 hu
   let p37:=nn (fun hu=>k5 p35 hu p36)
   let p38:=fun hu=>k307 hu p15
   let p39:=nn (fun hu=>k44 p38 hu p33)
   k108 p37 p39
  have k679:c 35 = 1 → c 13 ≠ 0 → c 3 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 hu a0
   let p1:=nn (fun hu=>k7 hu p0 a2)
   let p2:=fun hu=>k113 p1 hu
   let p3:=fun hu=>k198 hu a0
   let p4:=nn (fun hu=>k22 a1 p3 hu)
   let p5:=fun hu=>k175 hu p4
   k19 p2 a3 p5
  have k680:c 34 ≠ 0 → c 12 = 0 → c 32 ≠ 2 → c 48 ≠ 0 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k188 a1 hu
   let p1:=fun hu=>k490 hu p0
   let p2:=fun hu=>k489 hu a1
   let p3:=nn (fun hu=>k68 hu p1 p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=fun hu=>k230 a4 hu
   let p6:=nn (fun hu=>k72 a3 p5 hu)
   let p7:=fun hu=>k216 hu p6
   let p8:=fun hu=>k677 hu a1 a0 p7 a4
   let p9:=nn (fun hu=>k47 hu p8 a2)
   let p10:=fun hu=>k313 p9 hu
   let p11:=fun hu=>k182 a1 hu
   let p12:=fun hu=>k194 hu p9
   let p13:=nn (fun hu=>k678 hu a3 a4)
   let p14:=fun hu=>k320 hu p13
   let p15:=nn (fun hu=>k51 a0 p14 hu)
   let p16:=fun hu=>k118 hu p15
   let p17:=fun hu=>k180 hu p13
   let p18:=fun hu=>k679 hu p12 p16 p17
   let p19:=nn (fun hu=>k53 p11 p18 hu)
   let p20:=fun hu=>k327 p19 hu
   let p21:=nn (fun hu=>k70 p10 hu p20)
   let p22:=fun hu=>k272 hu p21
   let p23:=nn (fun hu=>k36 p4 p22 hu)
   let p24:=fun hu=>k267 p23 hu
   let p25:=fun hu=>k224 a4 hu
   let p26:=fun hu=>k675 hu p24 p4 p25
   let p27:=fun hu=>k660 hu
   let p28:=nn (fun hu=>k5 p26 hu p27)
   let p29:=fun hu=>k307 hu p9
   let p30:=nn (fun hu=>k44 p29 hu p24)
   k108 p28 p30
  have k681:c 32 = 0 → c 30 ≠ 1 → c 26 ≠ 0 → c 23 ≠ 0 → c 53 ≠ 0 → c 35 ≠ 0 → c 11 ≠ 1 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k313 a0 hu
   let p1:=fun hu=>k194 hu a0
   let p2:=fun hu=>k301 hu a0
   let p3:=nn (fun hu=>k43 p2 a1 hu)
   let p4:=fun hu=>k283 hu p3
   let p5:=nn (fun hu=>k39 a2 hu p4)
   let p6:=fun hu=>k288 p5 hu
   let p7:=nn (fun hu=>k79 a4 p6 hu)
   let p8:=fun hu=>k124 hu p7
   let p9:=fun hu=>k679 hu p1 p8 a6
   let p10:=nn (fun hu=>k53 a5 p9 hu)
   let p11:=fun hu=>k327 p10 hu
   let p12:=nn (fun hu=>k70 p0 hu p11)
   let p13:=fun hu=>k272 hu p12
   let p14:=nn (fun hu=>k36 a3 p13 hu)
   let p15:=fun hu=>k267 p14 hu
   let p16:=fun hu=>k675 hu p15 a3 a7
   let p17:=fun hu=>k660 hu
   let p18:=nn (fun hu=>k5 p16 hu p17)
   let p19:=fun hu=>k307 hu a0
   let p20:=nn (fun hu=>k44 p19 hu p15)
   k108 p18 p20
  have k682:c 12 = 0 → c 32 ≠ 2 → c 48 ≠ 0 → c 18 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=nn (fun hu=>k680 hu a0 a1 a2 a3)
   let p2:=fun hu=>k116 hu p1
   let p3:=fun hu=>k322 p1 hu
   let p4:=nn (fun hu=>k654 hu p3)
   let p5:=fun hu=>k305 hu p4
   let p6:=fun hu=>k284 hu p1
   let p7:=fun hu=>k188 a0 hu
   let p8:=fun hu=>k490 hu p7
   let p9:=fun hu=>k489 hu a0
   let p10:=nn (fun hu=>k68 hu p8 p9)
   let p11:=fun hu=>k268 hu p10
   let p12:=fun hu=>k182 a0 hu
   let p13:=nn (fun hu=>k678 hu a2 a3)
   let p14:=fun hu=>k180 hu p13
   let p15:=fun hu=>k224 a3 hu
   let p16:=fun hu=>k681 hu p5 p6 p11 p0 p12 p14 p15
   let p17:=nn (fun hu=>k47 p16 hu a1)
   let p18:=fun hu=>k230 a3 hu
   let p19:=nn (fun hu=>k72 a2 p18 hu)
   let p20:=fun hu=>k216 hu p19
   let p21:=nn (fun hu=>k579 p17 p2 p20 p18 p14 hu)
   let p22:=fun hu=>k121 hu p21
   let p23:=nn (fun hu=>k7 p2 hu p22)
   let p24:=fun hu=>k123 p23 hu
   let p25:=nn (fun hu=>k79 p0 p24 hu)
   let p26:=fun hu=>k289 hu p25
   let p27:=fun hu=>k317 p17 hu
   let p28:=fun hu=>k212 hu p17
   let p29:=nn (fun hu=>k26 hu p28 p20)
   let p30:=fun hu=>k30 hu a3
   let p31:=nn (fun hu=>k599 p29 p18 p30 hu)
   let p32:=fun hu=>k136 p31 hu
   let p33:=nn (fun hu=>k78 hu p27 p32)
   let p34:=fun hu=>k250 hu p33
   let p35:=fun hu=>k146 hu p17
   let p36:=fun hu=>k133 p31 hu
   k634 a0 p26 p34 p35 p36
  have k683:c 32 = 1 → c 12 = 1 → c 48 ≠ 0 → c 18 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k186 a1 hu
   let p1:=fun hu=>k212 hu a0
   let p2:=fun hu=>k230 a3 hu
   let p3:=nn (fun hu=>k72 a2 p2 hu)
   let p4:=fun hu=>k216 hu p3
   let p5:=nn (fun hu=>k26 hu p1 p4)
   let p6:=fun hu=>k30 hu a3
   let p7:=nn (fun hu=>k599 p5 p2 p6 hu)
   let p8:=fun hu=>k133 p7 hu
   let p9:=nn (fun hu=>k64 hu p0 p8)
   let p10:=fun hu=>k235 hu p9
   let p11:=fun hu=>k224 a3 hu
   let p12:=nn (fun hu=>k678 hu a2 a3)
   let p13:=fun hu=>k180 hu p12
   let p14:=fun hu=>k206 hu a0
   let p15:=fun hu=>k663 p7 hu p14 a1 p11
   let p16:=nn (fun hu=>k666 a0 hu p13 p15 p4 p2)
   let p17:=fun hu=>k271 hu p16
   let p18:=nn (fun hu=>k451 hu a1)
   let p19:=fun hu=>k269 hu p18
   let p20:=nn (fun hu=>k36 p17 p19 hu)
   let p21:=fun hu=>k234 hu p20
   k31 p10 p11 p21
  have k684:c 23 ≠ 0 → c 31 ≠ 0 → c 23 ≠ 1 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k36 a0 a2 hu)
   let p1:=fun hu=>k267 p0 hu
   let p2:=fun hu=>k675 hu p1 a0 a3
   let p3:=fun hu=>k660 hu
   let p4:=nn (fun hu=>k5 p2 hu p3)
   let p5:=nn (fun hu=>k44 a1 hu p1)
   k108 p4 p5
  have k685:c 32 ≠ 2 → c 48 ≠ 0 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k682 hu a0 a1 a2
   let p1:=nn (fun hu=>k653 hu p0)
   let p2:=fun hu=>k683 hu p1 a1 a2
   let p3:=nn (fun hu=>k47 hu p2 a0)
   let p4:=fun hu=>k301 hu p3
   let p5:=fun hu=>k316 p3 hu
   let p6:=fun hu=>k307 hu p3
   let p7:=nn (fun hu=>k451 hu p1)
   let p8:=fun hu=>k269 hu p7
   let p9:=fun hu=>k224 a2 hu
   let p10:=nn (fun hu=>k684 hu p6 p8 p9)
   let p11:=fun hu=>k232 hu p10
   let p12:=nn (fun hu=>k31 p11 p9 hu)
   let p13:=fun hu=>k30 hu a2
   let p14:=fun hu=>k186 p1 hu
   let p15:=nn (fun hu=>k407 p12 p13 p14 hu)
   let p16:=fun hu=>k136 p15 hu
   let p17:=nn (fun hu=>k78 p5 hu p16)
   let p18:=fun hu=>k251 hu p17
   let p19:=fun hu=>k237 p12 hu
   let p20:=nn (fun hu=>k628 p1 hu p18 p19)
   let p21:=fun hu=>k145 hu p3
   let p22:=nn (fun hu=>k632 p20 hu p18 p21)
   let p23:=fun hu=>k283 p22 hu
   let p24:=nn (fun hu=>k43 p4 hu p23)
   let p25:=fun hu=>k305 p24 hu
   let p26:=nn (fun hu=>k678 hu a1 a2)
   let p27:=fun hu=>k320 hu p26
   let p28:=fun hu=>k286 p22 hu
   let p29:=nn (fun hu=>k51 hu p27 p28)
   let p30:=fun hu=>k322 p29 hu
   k654 p25 p30
  have k686:c 23 = 0 → c 48 ≠ 0 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k685 hu a1 a2)
   let p1:=fun hu=>k224 a2 hu
   let p2:=nn (fun hu=>k667 p0 a0 hu p1)
   let p3:=fun hu=>k209 p2 hu
   let p4:=nn (fun hu=>k654 p3 hu)
   let p5:=fun hu=>k322 hu p4
   let p6:=fun hu=>k676 p0 hu p5 a2
   let p7:=nn (fun hu=>k653 hu p6)
   let p8:=fun hu=>k304 hu p4
   let p9:=fun hu=>k303 hu p0
   let p10:=nn (fun hu=>k43 p8 hu p9)
   let p11:=fun hu=>k282 hu p10
   let p12:=nn (fun hu=>k678 hu a1 a2)
   let p13:=fun hu=>k320 hu p12
   let p14:=nn (fun hu=>k51 p5 p13 hu)
   let p15:=fun hu=>k286 hu p14
   let p16:=nn (fun hu=>k39 hu p11 p15)
   let p17:=fun hu=>k287 p16 hu
   let p18:=fun hu=>k147 hu p0
   let p19:=fun hu=>k615 hu p11 p18 p17
   let p20:=fun hu=>k232 hu a0
   let p21:=nn (fun hu=>k31 p20 p1 hu)
   let p22:=fun hu=>k237 p21 hu
   k628 p7 p17 p19 p22
  have k687:c 12 = 1 → c 48 ≠ 0 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k192 a0 hu
   let p1:=fun hu=>k224 a2 hu
   let p2:=fun hu=>k686 hu a1 a2
   let p3:=nn (fun hu=>k451 hu a0)
   let p4:=fun hu=>k269 hu p3
   let p5:=nn (fun hu=>k36 p2 p4 hu)
   let p6:=fun hu=>k234 hu p5
   let p7:=nn (fun hu=>k31 hu p1 p6)
   let p8:=fun hu=>k235 p7 hu
   let p9:=fun hu=>k186 a0 hu
   let p10:=nn (fun hu=>k64 p8 p9 hu)
   let p11:=fun hu=>k133 hu p10
   let p12:=nn (fun hu=>k685 hu a1 a2)
   let p13:=fun hu=>k309 hu p12
   let p14:=fun hu=>k675 hu p13 p2 p1
   let p15:=fun hu=>k660 hu
   let p16:=nn (fun hu=>k5 p14 hu p15)
   let p17:=fun hu=>k102 p16 hu
   let p18:=fun hu=>k207 hu p12
   let p19:=nn (fun hu=>k25 hu p17 p18)
   let p20:=fun hu=>k208 p19 hu
   let p21:=nn (fun hu=>k654 hu p20)
   let p22:=fun hu=>k305 hu p21
   let p23:=fun hu=>k213 hu p12
   let p24:=nn (fun hu=>k665 p11 hu p22 a0 p23 a2)
   let p25:=fun hu=>k289 p24 hu
   let p26:=nn (fun hu=>k79 hu p0 p25)
   let p27:=fun hu=>k253 hu p26
   let p28:=fun hu=>k129 hu a2
   let p29:=nn (fun hu=>k11 hu p28 p11)
   let p30:=fun hu=>k134 p29 hu
   let p31:=fun hu=>k318 p12 hu
   let p32:=nn (fun hu=>k78 p30 hu p31)
   let p33:=fun hu=>k251 hu p32
   let p34:=fun hu=>k249 hu p10
   k34 p27 p33 p34
  have k688:c 3 = 2 → c 35 ≠ 0 → c 13 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k115 a0 hu
   let p1:=nn (fun hu=>k19 hu a3 p0)
   let p2:=fun hu=>k173 p1 hu
   let p3:=fun hu=>k121 a0 hu
   let p4:=nn (fun hu=>k53 a1 hu p3)
   let p5:=fun hu=>k198 hu p4
   k22 p2 p5 a2
  have k689:c 48 ≠ 0 → c 18 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k685 hu a0 a1)
   let p1:=fun hu=>k687 hu a0 a1
   let p2:=nn (fun hu=>k653 p1 hu)
   let p3:=fun hu=>k191 p2 hu
   let p4:=fun hu=>k230 a1 hu
   let p5:=nn (fun hu=>k676 p0 p2 hu a1)
   let p6:=fun hu=>k116 hu p5
   let p7:=fun hu=>k182 p2 hu
   let p8:=fun hu=>k196 hu p0
   let p9:=nn (fun hu=>k678 hu a0 a1)
   let p10:=fun hu=>k180 hu p9
   let p11:=fun hu=>k688 hu p7 p8 p10
   let p12:=nn (fun hu=>k7 p6 hu p11)
   let p13:=fun hu=>k123 p12 hu
   let p14:=nn (fun hu=>k79 p3 p13 hu)
   let p15:=fun hu=>k289 hu p14
   let p16:=fun hu=>k30 hu a1
   let p17:=fun hu=>k322 p5 hu
   let p18:=nn (fun hu=>k654 hu p17)
   let p19:=fun hu=>k305 hu p18
   let p20:=nn (fun hu=>k646 p2 p0 p19 p13 hu)
   let p21:=fun hu=>k133 hu p20
   k596 p0 p3 p4 p15 p16 p19 p21
  have k690:c 32 = 2 → c 12 = 0 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k689 hu a2)
   let p1:=fun hu=>k73 p0 hu
   let p2:=nn (fun hu=>k676 a0 a1 hu a2)
   let p3:=fun hu=>k322 p2 hu
   let p4:=nn (fun hu=>k654 hu p3)
   let p5:=fun hu=>k305 hu p4
   let p6:=fun hu=>k116 hu p2
   let p7:=fun hu=>k182 a1 hu
   let p8:=fun hu=>k196 hu a0
   let p9:=fun hu=>k336 hu p0
   let p10:=fun hu=>k312 a0 hu
   let p11:=nn (fun hu=>k59 p9 hu p10)
   let p12:=fun hu=>k177 hu p11
   let p13:=fun hu=>k688 hu p7 p8 p12
   let p14:=nn (fun hu=>k7 p6 hu p13)
   let p15:=fun hu=>k123 p14 hu
   let p16:=nn (fun hu=>k646 a1 a0 p5 p15 hu)
   let p17:=fun hu=>k133 hu p16
   let p18:=fun hu=>k318 a0 hu
   let p19:=fun hu=>k191 a1 hu
   let p20:=nn (fun hu=>k79 p19 p15 hu)
   let p21:=fun hu=>k289 hu p20
   let p22:=fun hu=>k249 hu p16
   let p23:=fun hu=>k52 p2 hu
   k425 p1 a0 p17 p18 p21 p22 p13 p23
  have k691:c 32 ≠ 0 → c 30 ≠ 1 → c 4 ≠ 2 → c 3 = 1 → c 12 = 0 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k114 a3 hu
   let p1:=fun hu=>k690 hu a4 a5
   let p2:=nn (fun hu=>k47 a0 hu p1)
   let p3:=fun hu=>k311 p2 hu
   let p4:=nn (fun hu=>k689 hu a5)
   let p5:=fun hu=>k344 hu p4
   let p6:=fun hu=>k73 p4 hu
   let p7:=fun hu=>k372 hu p3 p5 p6
   let p8:=nn (fun hu=>k19 hu p0 p7)
   let p9:=fun hu=>k195 hu p2
   let p10:=fun hu=>k182 a4 hu
   let p11:=fun hu=>k120 a3 hu
   let p12:=nn (fun hu=>k53 p10 p11 hu)
   let p13:=fun hu=>k199 hu p12
   let p14:=nn (fun hu=>k22 hu p9 p13)
   k173 p8 p14
  have k692:c 32 = 0 → c 46 ≠ 2 → c 23 ≠ 0 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k307 hu a0
   let p1:=nn (fun hu=>k684 a2 p0 hu a3)
   let p2:=fun hu=>k313 a0 hu
   let p3:=nn (fun hu=>k70 p2 hu a1)
   k272 p1 p3
  have k693:c 3 = 1 → c 12 = 0 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k182 a1 hu
   let p1:=fun hu=>k120 a0 hu
   let p2:=nn (fun hu=>k53 p0 p1 hu)
   let p3:=fun hu=>k327 p2 hu
   let p4:=fun hu=>k188 a1 hu
   let p5:=fun hu=>k490 hu p4
   let p6:=fun hu=>k489 hu a1
   let p7:=nn (fun hu=>k68 hu p5 p6)
   let p8:=fun hu=>k268 hu p7
   let p9:=fun hu=>k224 a2 hu
   let p10:=fun hu=>k692 hu p3 p8 p9
   let p11:=fun hu=>k690 hu a1 a2
   let p12:=nn (fun hu=>k47 p10 hu p11)
   let p13:=fun hu=>k302 hu p12
   let p14:=nn (fun hu=>k691 p10 p13 hu a0 a1 a2)
   let p15:=nn (fun hu=>k689 hu a2)
   let p16:=fun hu=>k336 hu p15
   let p17:=fun hu=>k230 a2 hu
   let p18:=nn (fun hu=>k498 p12 p16 p17 hu)
   k127 p14 p18
  have k694:c 3 = 2 → c 12 = 0 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k689 hu a2)
   let p1:=fun hu=>k344 hu p0
   let p2:=fun hu=>k662 hu
   let p3:=nn (fun hu=>k66 p1 hu p2)
   let p4:=fun hu=>k320 hu p3
   let p5:=fun hu=>k118 a0 hu
   let p6:=nn (fun hu=>k51 hu p4 p5)
   let p7:=fun hu=>k284 hu p6
   let p8:=fun hu=>k322 p6 hu
   let p9:=nn (fun hu=>k654 hu p8)
   let p10:=fun hu=>k305 hu p9
   let p11:=fun hu=>k188 a1 hu
   let p12:=fun hu=>k490 hu p11
   let p13:=fun hu=>k489 hu a1
   let p14:=nn (fun hu=>k68 hu p12 p13)
   let p15:=fun hu=>k268 hu p14
   let p16:=fun hu=>k191 a1 hu
   let p17:=fun hu=>k182 a1 hu
   let p18:=fun hu=>k180 hu p3
   let p19:=fun hu=>k224 a2 hu
   let p20:=fun hu=>k681 hu p10 p7 p15 p16 p17 p18 p19
   let p21:=fun hu=>k690 hu a1 a2
   let p22:=nn (fun hu=>k47 p20 hu p21)
   let p23:=fun hu=>k146 hu p22
   let p24:=fun hu=>k124 a0 hu
   let p25:=fun hu=>k483 hu p7 p23 p24
   let p26:=fun hu=>k317 p22 hu
   let p27:=nn (fun hu=>k79 p16 hu p24)
   let p28:=fun hu=>k254 hu p27
   let p29:=nn (fun hu=>k34 p25 p28 hu)
   let p30:=fun hu=>k249 p29 hu
   let p31:=fun hu=>k485 hu p25 p26 p30
   let p32:=fun hu=>k129 hu a2
   let p33:=fun hu=>k336 hu p0
   let p34:=fun hu=>k230 a2 hu
   let p35:=nn (fun hu=>k498 p22 p33 p34 hu)
   let p36:=fun hu=>k127 hu p35
   k11 p31 p32 p36
  have k695:c 12 = 0 → c 18 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=fun hu=>k693 hu a0 a1
   let p2:=fun hu=>k694 hu a0 a1
   let p3:=nn (fun hu=>k7 hu p1 p2)
   let p4:=fun hu=>k113 p3 hu
   let p5:=nn (fun hu=>k689 hu a1)
   let p6:=fun hu=>k344 hu p5
   let p7:=fun hu=>k662 hu
   let p8:=nn (fun hu=>k66 p6 hu p7)
   let p9:=fun hu=>k180 hu p8
   let p10:=nn (fun hu=>k19 p4 p9 hu)
   let p11:=fun hu=>k73 p5 hu
   let p12:=nn (fun hu=>k372 p10 hu p6 p11)
   let p13:=fun hu=>k311 hu p12
   let p14:=fun hu=>k690 hu a0 a1
   let p15:=nn (fun hu=>k47 hu p13 p14)
   let p16:=fun hu=>k194 hu p15
   let p17:=fun hu=>k679 hu p16 p2 p9
   let p18:=nn (fun hu=>k53 p0 p17 hu)
   let p19:=fun hu=>k188 a0 hu
   let p20:=fun hu=>k490 hu p19
   let p21:=fun hu=>k489 hu a0
   let p22:=nn (fun hu=>k68 hu p20 p21)
   let p23:=fun hu=>k268 hu p22
   let p24:=fun hu=>k224 a1 hu
   let p25:=nn (fun hu=>k692 p15 hu p23 p24)
   k327 p18 p25
  have k696:c 32 = 1 → c 46 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k689 hu a2)
   let p1:=fun hu=>k344 hu p0
   let p2:=fun hu=>k662 hu
   let p3:=nn (fun hu=>k66 p1 hu p2)
   let p4:=fun hu=>k180 hu p3
   let p5:=fun hu=>k311 a0 hu
   let p6:=fun hu=>k73 p0 hu
   let p7:=fun hu=>k372 hu p5 p1 p6
   let p8:=nn (fun hu=>k19 hu p4 p7)
   let p9:=fun hu=>k173 p8 hu
   let p10:=fun hu=>k195 hu a0
   let p11:=fun hu=>k314 a0 hu
   let p12:=nn (fun hu=>k70 hu p11 a1)
   let p13:=fun hu=>k325 hu p12
   let p14:=fun hu=>k695 hu a2
   let p15:=nn (fun hu=>k653 hu p14)
   let p16:=fun hu=>k183 p15 hu
   let p17:=nn (fun hu=>k53 p13 p16 hu)
   let p18:=fun hu=>k199 hu p17
   k22 p9 p10 p18
  have k697:c 23 ≠ 0 → c 3 ≠ 1 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k695 hu a2
   let p1:=nn (fun hu=>k653 hu p0)
   let p2:=fun hu=>k192 p1 hu
   let p3:=nn (fun hu=>k451 hu p1)
   let p4:=fun hu=>k269 hu p3
   let p5:=fun hu=>k224 a2 hu
   let p6:=nn (fun hu=>k684 a0 hu p4 p5)
   let p7:=fun hu=>k107 hu p6
   let p8:=fun hu=>k307 p6 hu
   let p9:=nn (fun hu=>k36 a0 p4 hu)
   let p10:=fun hu=>k273 p9 hu
   let p11:=fun hu=>k696 hu p10 a2
   let p12:=nn (fun hu=>k47 p8 p11 hu)
   let p13:=fun hu=>k213 hu p12
   let p14:=nn (fun hu=>k672 p7 p8 p1 hu p13 a2)
   let p15:=fun hu=>k116 hu p14
   let p16:=nn (fun hu=>k7 p15 a1 hu)
   let p17:=fun hu=>k124 p16 hu
   let p18:=nn (fun hu=>k79 hu p2 p17)
   let p19:=fun hu=>k253 hu p18
   let p20:=fun hu=>k129 hu a2
   let p21:=fun hu=>k234 hu p9
   let p22:=nn (fun hu=>k31 hu p5 p21)
   let p23:=fun hu=>k235 p22 hu
   let p24:=fun hu=>k186 p1 hu
   let p25:=nn (fun hu=>k64 p23 p24 hu)
   let p26:=fun hu=>k133 hu p25
   let p27:=nn (fun hu=>k11 hu p20 p26)
   let p28:=fun hu=>k134 p27 hu
   let p29:=fun hu=>k318 p12 hu
   let p30:=nn (fun hu=>k78 p28 hu p29)
   let p31:=fun hu=>k251 hu p30
   let p32:=fun hu=>k249 hu p25
   k34 p19 p31 p32
  have k698:c 32 = 2 → c 3 ≠ 1 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k695 hu a2
   let p1:=nn (fun hu=>k653 hu p0)
   let p2:=nn (fun hu=>k697 hu a1 a2)
   let p3:=fun hu=>k224 a2 hu
   let p4:=nn (fun hu=>k667 a0 p2 hu p3)
   let p5:=fun hu=>k209 p4 hu
   let p6:=nn (fun hu=>k654 p5 hu)
   let p7:=fun hu=>k322 hu p6
   let p8:=nn (fun hu=>k689 hu a2)
   let p9:=fun hu=>k344 hu p8
   let p10:=fun hu=>k662 hu
   let p11:=nn (fun hu=>k66 p9 hu p10)
   let p12:=fun hu=>k320 hu p11
   let p13:=nn (fun hu=>k51 p7 p12 hu)
   let p14:=fun hu=>k118 hu p13
   let p15:=nn (fun hu=>k7 hu a1 p14)
   let p16:=fun hu=>k122 p15 hu
   let p17:=fun hu=>k304 hu p6
   let p18:=fun hu=>k303 hu a0
   let p19:=nn (fun hu=>k43 p17 hu p18)
   let p20:=fun hu=>k282 hu p19
   let p21:=fun hu=>k147 hu a0
   let p22:=fun hu=>k615 hu p20 p21 p16
   let p23:=fun hu=>k232 hu p2
   let p24:=nn (fun hu=>k31 p23 p3 hu)
   let p25:=fun hu=>k237 p24 hu
   k628 p1 p16 p22 p25
  have k699:c 3 ≠ 1 → c 18 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k689 hu a1)
   let p1:=fun hu=>k336 hu p0
   let p2:=fun hu=>k230 a1 hu
   let p3:=nn (fun hu=>k697 hu a0 a1)
   let p4:=fun hu=>k232 hu p3
   let p5:=fun hu=>k224 a1 hu
   let p6:=nn (fun hu=>k31 p4 p5 hu)
   let p7:=fun hu=>k30 hu a1
   let p8:=fun hu=>k695 hu a1
   let p9:=nn (fun hu=>k653 hu p8)
   let p10:=fun hu=>k186 p9 hu
   let p11:=nn (fun hu=>k407 p6 p7 p10 hu)
   let p12:=fun hu=>k127 p11 hu
   let p13:=fun hu=>k498 hu p1 p2 p12
   let p14:=fun hu=>k698 hu a0 a1
   let p15:=nn (fun hu=>k47 hu p13 p14)
   let p16:=fun hu=>k301 hu p15
   let p17:=fun hu=>k316 p15 hu
   let p18:=fun hu=>k136 p11 hu
   let p19:=nn (fun hu=>k78 p17 hu p18)
   let p20:=fun hu=>k251 hu p19
   let p21:=fun hu=>k237 p6 hu
   let p22:=nn (fun hu=>k628 p9 hu p20 p21)
   let p23:=fun hu=>k145 hu p15
   let p24:=nn (fun hu=>k632 p22 hu p20 p23)
   let p25:=fun hu=>k283 p24 hu
   let p26:=nn (fun hu=>k43 p16 hu p25)
   let p27:=fun hu=>k305 p26 hu
   let p28:=fun hu=>k344 hu p0
   let p29:=fun hu=>k662 hu
   let p30:=nn (fun hu=>k66 p28 hu p29)
   let p31:=fun hu=>k320 hu p30
   let p32:=fun hu=>k286 p24 hu
   let p33:=nn (fun hu=>k51 hu p31 p32)
   let p34:=fun hu=>k322 p33 hu
   k654 p27 p34
  have k700:c 32 = 0 → c 18 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k695 hu a1
   let p1:=nn (fun hu=>k653 hu p0)
   let p2:=fun hu=>k316 a0 hu
   let p3:=fun hu=>k307 hu a0
   let p4:=nn (fun hu=>k451 hu p1)
   let p5:=fun hu=>k269 hu p4
   let p6:=fun hu=>k224 a1 hu
   let p7:=nn (fun hu=>k684 hu p3 p5 p6)
   let p8:=fun hu=>k232 hu p7
   let p9:=nn (fun hu=>k31 p8 p6 hu)
   let p10:=fun hu=>k30 hu a1
   let p11:=fun hu=>k186 p1 hu
   let p12:=nn (fun hu=>k407 p9 p10 p11 hu)
   let p13:=fun hu=>k136 p12 hu
   let p14:=nn (fun hu=>k78 p2 hu p13)
   let p15:=fun hu=>k251 hu p14
   let p16:=fun hu=>k237 p9 hu
   let p17:=nn (fun hu=>k628 p1 hu p15 p16)
   let p18:=fun hu=>k145 hu a0
   let p19:=nn (fun hu=>k632 p17 hu p15 p18)
   let p20:=fun hu=>k301 hu a0
   let p21:=nn (fun hu=>k699 hu a1)
   let p22:=fun hu=>k10 p21 hu
   let p23:=nn (fun hu=>k669 p9 p22 p2 p18 p1 hu p10)
   let p24:=fun hu=>k322 p23 hu
   let p25:=nn (fun hu=>k654 hu p24)
   let p26:=fun hu=>k305 hu p25
   let p27:=nn (fun hu=>k43 p20 p26 hu)
   k283 p19 p27
  have k701:c 23 = 0 → c 18 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k695 hu a1
   let p1:=nn (fun hu=>k653 hu p0)
   let p2:=fun hu=>k700 hu a1
   let p3:=nn (fun hu=>k689 hu a1)
   let p4:=fun hu=>k336 hu p3
   let p5:=fun hu=>k230 a1 hu
   let p6:=fun hu=>k232 hu a0
   let p7:=fun hu=>k224 a1 hu
   let p8:=nn (fun hu=>k31 p6 p7 hu)
   let p9:=fun hu=>k30 hu a1
   let p10:=fun hu=>k186 p1 hu
   let p11:=nn (fun hu=>k407 p8 p9 p10 hu)
   let p12:=fun hu=>k127 p11 hu
   let p13:=fun hu=>k498 hu p4 p5 p12
   let p14:=nn (fun hu=>k47 p2 p13 hu)
   let p15:=nn (fun hu=>k667 p14 a0 hu p7)
   let p16:=fun hu=>k209 p15 hu
   let p17:=nn (fun hu=>k654 p16 hu)
   let p18:=fun hu=>k304 hu p17
   let p19:=fun hu=>k303 hu p14
   let p20:=nn (fun hu=>k43 p18 hu p19)
   let p21:=fun hu=>k282 hu p20
   let p22:=fun hu=>k322 hu p17
   let p23:=nn (fun hu=>k699 hu a1)
   let p24:=fun hu=>k117 p23 hu
   let p25:=nn (fun hu=>k51 p22 p24 hu)
   let p26:=fun hu=>k286 hu p25
   let p27:=nn (fun hu=>k39 hu p21 p26)
   let p28:=fun hu=>k287 p27 hu
   let p29:=fun hu=>k147 hu p14
   let p30:=fun hu=>k615 hu p21 p29 p28
   let p31:=fun hu=>k237 p8 hu
   k628 p1 p28 p30 p31
  have k702:c 18 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k699 hu a0)
   let p1:=fun hu=>k123 p0 hu
   let p2:=nn (fun hu=>k689 hu a0)
   let p3:=fun hu=>k73 p2 hu
   let p4:=fun hu=>k700 hu a0
   let p5:=fun hu=>k701 hu a0
   let p6:=fun hu=>k695 hu a0
   let p7:=nn (fun hu=>k653 hu p6)
   let p8:=nn (fun hu=>k451 hu p7)
   let p9:=fun hu=>k269 hu p8
   let p10:=nn (fun hu=>k36 p5 p9 hu)
   let p11:=fun hu=>k273 p10 hu
   let p12:=fun hu=>k696 hu p11 a0
   let p13:=nn (fun hu=>k47 p4 p12 hu)
   let p14:=fun hu=>k224 a0 hu
   let p15:=fun hu=>k234 hu p10
   let p16:=nn (fun hu=>k31 hu p14 p15)
   let p17:=fun hu=>k235 p16 hu
   let p18:=fun hu=>k186 p7 hu
   let p19:=nn (fun hu=>k64 p17 p18 hu)
   let p20:=fun hu=>k133 hu p19
   let p21:=fun hu=>k318 p13 hu
   let p22:=fun hu=>k249 hu p19
   let p23:=fun hu=>k10 p0 hu
   let p24:=nn (fun hu=>k684 p5 hu p9 p14)
   let p25:=fun hu=>k107 hu p24
   let p26:=fun hu=>k213 hu p13
   let p27:=nn (fun hu=>k672 p25 p4 p7 hu p26 a0)
   let p28:=fun hu=>k52 p27 hu
   let p29:=nn (fun hu=>k425 p3 p13 p20 p21 hu p22 p23 p28)
   let p30:=fun hu=>k289 p29 hu
   let p31:=nn (fun hu=>k79 hu p1 p30)
   let p32:=fun hu=>k253 hu p31
   let p33:=fun hu=>k129 hu a0
   let p34:=nn (fun hu=>k11 hu p33 p20)
   let p35:=fun hu=>k134 p34 hu
   let p36:=nn (fun hu=>k78 p35 hu p21)
   let p37:=fun hu=>k251 hu p36
   k34 p32 p37 p22
  have k703:c 18 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k702 hu
   let p1:=fun hu=>k661 hu
   k29 a0 p0 p1
  have k704:c 4 = 0 → False :=fun a0=>
   let p0:=fun hu=>k128 a0 hu
   k703 p0
  have k705:c 19 = 0 → False :=fun a0=>
   let p0:=fun hu=>k223 hu a0
   k703 p0
  have k706:c 48 = 0 → False :=fun a0=>
   let p0:=fun hu=>k229 hu a0
   k703 p0
  have k707:c 3 = 2 → c 34 = 0 → c 16 ≠ 2 → c 35 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k319 a1 hu
   let p1:=fun hu=>k662 hu
   let p2:=nn (fun hu=>k66 p0 hu p1)
   let p3:=fun hu=>k180 hu p2
   let p4:=nn (fun hu=>k688 a0 a3 hu p3)
   let p5:=fun hu=>k9 hu a0
   let p6:=fun hu=>k345 p2 hu
   let p7:=fun hu=>k121 a0 hu
   let p8:=fun hu=>k579 hu p5 a2 p6 p3 p7
   let p9:=nn (fun hu=>k47 a4 p8 hu)
   k196 p4 p9
  have k708:c 34 = 0 → c 12 = 0 → c 42 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k191 a1 hu
   let p1:=fun hu=>k116 hu a0
   let p2:=fun hu=>k704 hu
   let p3:=fun hu=>k185 a1 hu
   let p4:=nn (fun hu=>k64 p3 hu a2)
   let p5:=fun hu=>k132 hu p4
   let p6:=nn (fun hu=>k11 p2 p5 hu)
   let p7:=fun hu=>k127 p6 hu
   let p8:=fun hu=>k182 a1 hu
   let p9:=fun hu=>k707 hu a0 p7 p8 a3
   let p10:=nn (fun hu=>k7 p1 hu p9)
   let p11:=fun hu=>k123 p10 hu
   let p12:=nn (fun hu=>k79 p0 p11 hu)
   let p13:=fun hu=>k289 hu p12
   let p14:=fun hu=>k322 a0 hu
   let p15:=nn (fun hu=>k654 hu p14)
   let p16:=fun hu=>k305 hu p15
   let p17:=fun hu=>k646 a1 hu p16 p11 a2
   let p18:=nn (fun hu=>k47 a3 hu p17)
   let p19:=fun hu=>k146 hu p18
   let p20:=nn (fun hu=>k634 a1 p13 hu p19 a2)
   let p21:=fun hu=>k317 p18 hu
   let p22:=fun hu=>k136 p6 hu
   let p23:=nn (fun hu=>k78 hu p21 p22)
   k250 p20 p23
  have k709:c 32 = 1 → c 34 ≠ 0 → c 12 = 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=fun hu=>k704 hu
   let p2:=fun hu=>k185 a2 hu
   let p3:=nn (fun hu=>k64 p2 hu a3)
   let p4:=fun hu=>k132 hu p3
   let p5:=nn (fun hu=>k11 p1 p4 hu)
   let p6:=fun hu=>k136 p5 hu
   let p7:=nn (fun hu=>k78 hu p0 p6)
   let p8:=fun hu=>k250 hu p7
   let p9:=fun hu=>k146 hu a0
   let p10:=nn (fun hu=>k634 a2 hu p8 p9 a3)
   let p11:=fun hu=>k286 p10 hu
   let p12:=nn (fun hu=>k51 a1 hu p11)
   let p13:=fun hu=>k323 p12 hu
   let p14:=fun hu=>k302 hu a0
   let p15:=fun hu=>k283 p10 hu
   let p16:=nn (fun hu=>k43 hu p14 p15)
   let p17:=fun hu=>k304 p16 hu
   k654 p13 p17
  have k710:c 19 ≠ 1 → c 23 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k705 hu
   let p1:=nn (fun hu=>k31 p0 a0 hu)
   let p2:=fun hu=>k234 p1 hu
   let p3:=nn (fun hu=>k36 a1 hu p2)
   let p4:=fun hu=>k269 p3 hu
   let p5:=fun hu=>k451 p4 hu
   let p6:=nn (fun hu=>k653 p5 hu)
   let p7:=fun hu=>k237 p1 hu
   let p8:=fun hu=>k708 hu p6 p7 a2
   let p9:=fun hu=>k709 hu p8 p6 p7
   let p10:=nn (fun hu=>k47 a2 p9 hu)
   let p11:=fun hu=>k309 hu p10
   let p12:=fun hu=>k675 hu p11 a1 a0
   let p13:=fun hu=>k660 hu
   let p14:=nn (fun hu=>k5 p12 hu p13)
   let p15:=fun hu=>k102 p14 hu
   let p16:=fun hu=>k207 hu p10
   let p17:=nn (fun hu=>k25 hu p15 p16)
   let p18:=fun hu=>k208 p17 hu
   let p19:=nn (fun hu=>k654 hu p18)
   let p20:=fun hu=>k305 hu p19
   let p21:=fun hu=>k303 hu p10
   let p22:=nn (fun hu=>k43 hu p20 p21)
   let p23:=fun hu=>k281 hu p22
   let p24:=nn (fun hu=>k646 p6 p10 p20 hu p7)
   let p25:=fun hu=>k288 hu p24
   let p26:=fun hu=>k323 hu p19
   let p27:=nn (fun hu=>k51 p8 p26 hu)
   let p28:=fun hu=>k286 hu p27
   k39 p23 p25 p28
  have k711:c 12 = 0 → c 26 ≠ 1 → c 52 ≠ 2 → c 6 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=fun hu=>k615 hu a1 a3 p0
   let p2:=fun hu=>k185 a0 hu
   let p3:=nn (fun hu=>k64 p2 a4 hu)
   let p4:=fun hu=>k249 hu p3
   let p5:=nn (fun hu=>k34 hu p1 p4)
   let p6:=fun hu=>k250 p5 hu
   let p7:=fun hu=>k704 hu
   let p8:=fun hu=>k133 hu p3
   let p9:=nn (fun hu=>k11 p7 hu p8)
   let p10:=fun hu=>k135 p9 hu
   k78 p6 p10 a2
  have k712:c 42 = 2 → c 35 ≠ 1 → c 34 ≠ 0 → c 30 ≠ 0 → c 32 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k704 hu
   let p1:=fun hu=>k133 hu a0
   let p2:=nn (fun hu=>k11 p0 hu p1)
   let p3:=fun hu=>k135 p2 hu
   let p4:=fun hu=>k318 a4 hu
   let p5:=nn (fun hu=>k78 hu p3 p4)
   let p6:=fun hu=>k250 hu p5
   let p7:=fun hu=>k249 hu a0
   let p8:=nn (fun hu=>k34 p6 hu p7)
   let p9:=fun hu=>k140 hu p8
   let p10:=fun hu=>k147 hu a4
   let p11:=nn (fun hu=>k12 hu p9 p10)
   let p12:=fun hu=>k303 hu a4
   let p13:=nn (fun hu=>k43 a3 hu p12)
   let p14:=fun hu=>k282 hu p13
   let p15:=fun hu=>k702 hu
   let p16:=nn (fun hu=>k621 a4 a1 hu p15 a2 a3 p1)
   let p17:=fun hu=>k320 hu p16
   let p18:=nn (fun hu=>k51 a2 p17 hu)
   let p19:=fun hu=>k286 hu p18
   let p20:=nn (fun hu=>k39 hu p14 p19)
   k142 p11 p20
  have k713:c 53 = 0 → c 35 ≠ 1 → c 26 ≠ 1 → c 34 ≠ 0 → c 32 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k287 hu a0
   let p1:=nn (fun hu=>k39 p0 a2 hu)
   let p2:=fun hu=>k286 p1 hu
   let p3:=nn (fun hu=>k51 a3 hu p2)
   let p4:=fun hu=>k706 hu
   let p5:=fun hu=>k122 hu a0
   let p6:=nn (fun hu=>k460 a4 hu p4 p5 a1 p2)
   k320 p3 p6
  have k714:c 23 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k710 hu a0 a1)
   let p1:=fun hu=>k105 hu p0
   let p2:=fun hu=>k660 hu
   let p3:=nn (fun hu=>k5 hu p1 p2)
   let p4:=fun hu=>k101 p3 hu
   let p5:=fun hu=>k107 p3 hu
   let p6:=fun hu=>k233 p0 hu
   let p7:=nn (fun hu=>k36 a0 p6 hu)
   let p8:=fun hu=>k267 p7 hu
   let p9:=nn (fun hu=>k44 p5 hu p8)
   let p10:=fun hu=>k308 p9 hu
   let p11:=nn (fun hu=>k47 a1 p10 hu)
   let p12:=fun hu=>k207 hu p11
   let p13:=nn (fun hu=>k25 p4 hu p12)
   let p14:=fun hu=>k209 p13 hu
   let p15:=nn (fun hu=>k654 p14 hu)
   let p16:=fun hu=>k304 hu p15
   let p17:=fun hu=>k303 hu p11
   let p18:=nn (fun hu=>k43 p16 hu p17)
   let p19:=fun hu=>k282 hu p18
   let p20:=fun hu=>k318 p11 hu
   let p21:=fun hu=>k147 hu p11
   let p22:=fun hu=>k236 p0 hu
   let p23:=fun hu=>k711 hu p19 p20 p21 p22
   let p24:=nn (fun hu=>k653 hu p23)
   let p25:=fun hu=>k183 p24 hu
   let p26:=fun hu=>k322 hu p15
   let p27:=fun hu=>k713 hu p25 p19 p26 p11
   let p28:=fun hu=>k615 hu p19 p21 p27
   let p29:=fun hu=>k712 hu p25 p26 p16 p11
   k628 p24 p27 p28 p29
  have k715:c 12 = 0 → c 45 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k188 a0 hu
   let p1:=fun hu=>k490 hu p0
   let p2:=fun hu=>k489 hu a0
   k68 a1 p1 p2
  have k716:c 32 = 2 → c 23 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k268 a1 hu
   let p1:=fun hu=>k715 hu p0
   let p2:=nn (fun hu=>k653 hu p1)
   let p3:=fun hu=>k271 a1 hu
   let p4:=fun hu=>k315 a0 hu
   let p5:=nn (fun hu=>k70 p3 hu p4)
   let p6:=fun hu=>k326 hu p5
   let p7:=fun hu=>k265 a1 hu
   let p8:=fun hu=>k309 hu a0
   let p9:=nn (fun hu=>k44 p7 hu p8)
   let p10:=fun hu=>k108 hu p9
   let p11:=fun hu=>k660 hu
   let p12:=nn (fun hu=>k5 hu p10 p11)
   let p13:=fun hu=>k101 p12 hu
   let p14:=fun hu=>k207 hu a0
   let p15:=nn (fun hu=>k25 p13 hu p14)
   let p16:=fun hu=>k209 p15 hu
   let p17:=nn (fun hu=>k654 p16 hu)
   let p18:=fun hu=>k304 hu p17
   let p19:=fun hu=>k303 hu a0
   let p20:=nn (fun hu=>k43 p18 hu p19)
   let p21:=fun hu=>k282 hu p20
   let p22:=fun hu=>k322 hu p17
   let p23:=fun hu=>k713 hu p6 p21 p22 a0
   let p24:=fun hu=>k147 hu a0
   let p25:=fun hu=>k615 hu p21 p24 p23
   let p26:=fun hu=>k712 hu p6 p22 p18 a0
   k628 p2 p23 p25 p26
  have k717:c 11 = 0 → c 38 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k706 hu
   let p1:=fun hu=>k179 a0 hu
   let p2:=fun hu=>k662 hu
   let p3:=nn (fun hu=>k66 p1 hu p2)
   let p4:=fun hu=>k345 p3 hu
   let p5:=fun hu=>k176 a0 hu
   let p6:=nn (fun hu=>k59 p5 a1 hu)
   let p7:=fun hu=>k338 p6 hu
   k72 p0 p4 p7
  have k718:c 32 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k714 hu a0)
   let p1:=fun hu=>k716 hu p0
   let p2:=nn (fun hu=>k47 a0 hu p1)
   let p3:=fun hu=>k311 p2 hu
   let p4:=fun hu=>k717 hu p3
   let p5:=fun hu=>k271 p0 hu
   let p6:=fun hu=>k314 p2 hu
   let p7:=nn (fun hu=>k70 p5 p6 hu)
   let p8:=fun hu=>k327 hu p7
   let p9:=fun hu=>k195 hu p2
   let p10:=fun hu=>k268 p0 hu
   let p11:=fun hu=>k715 hu p10
   let p12:=nn (fun hu=>k653 hu p11)
   let p13:=fun hu=>k183 p12 hu
   let p14:=nn (fun hu=>k636 p8 p9 p13 hu p4)
   let p15:=fun hu=>k115 p14 hu
   let p16:=nn (fun hu=>k19 p4 hu p15)
   let p17:=fun hu=>k180 p16 hu
   let p18:=fun hu=>k662 hu
   let p19:=nn (fun hu=>k66 hu p17 p18)
   let p20:=fun hu=>k319 hu p19
   let p21:=fun hu=>k118 p14 hu
   let p22:=nn (fun hu=>k51 p20 hu p21)
   let p23:=fun hu=>k323 p22 hu
   let p24:=fun hu=>k192 p12 hu
   let p25:=fun hu=>k124 p14 hu
   let p26:=nn (fun hu=>k79 hu p24 p25)
   let p27:=fun hu=>k253 hu p26
   let p28:=nn (fun hu=>k673 p2 p27 p5 hu p13 p19)
   let p29:=fun hu=>k304 p28 hu
   k654 p23 p29
  have k719:c 6 = 0 → False :=fun a0=>
   let p0:=fun hu=>k145 a0 hu
   k718 p0
  have k720:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k194 a0 hu
   k718 p0
  have k721:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k211 a0 hu
   k718 p0
  have k722:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k301 a0 hu
   k718 p0
  have k723:c 31 = 0 → False :=fun a0=>
   let p0:=fun hu=>k265 hu a0
   let p1:=fun hu=>k307 a0 hu
   k714 p0 p1
  have k724:c 38 = 0 → False :=fun a0=>
   let p0:=fun hu=>k310 hu a0
   k718 p0
  have k725:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k271 hu a0
   let p1:=fun hu=>k313 hu a0
   k714 p0 p1
  have k726:c 52 = 0 → False :=fun a0=>
   let p0:=fun hu=>k316 hu a0
   k718 p0
  have k727:c 3 = 2 → c 44 = 0 → c 35 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k721 hu
   let p1:=fun hu=>k67 a1 hu
   let p2:=fun hu=>k344 a1 hu
   let p3:=fun hu=>k9 hu a0
   let p4:=fun hu=>k118 a0 hu
   let p5:=fun hu=>k460 hu p1 p2 p3 a2 p4
   let p6:=fun hu=>k319 hu a1
   let p7:=fun hu=>k722 hu
   let p8:=nn (fun hu=>k622 a0 p5 a2 p6 p7 hu)
   let p9:=fun hu=>k127 p8 hu
   let p10:=nn (fun hu=>k26 p0 hu p9)
   let p11:=fun hu=>k724 hu
   let p12:=fun hu=>k179 hu a1
   let p13:=fun hu=>k115 a0 hu
   let p14:=nn (fun hu=>k19 p12 hu p13)
   let p15:=fun hu=>k177 p14 hu
   let p16:=nn (fun hu=>k59 p11 p15 hu)
   let p17:=fun hu=>k338 p16 hu
   let p18:=nn (fun hu=>k72 p2 hu p17)
   k215 p10 p18
  have k728:c 35 = 0 → c 21 ≠ 1 → c 42 ≠ 2 → c 3 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k182 hu a0
   let p1:=nn (fun hu=>k653 hu p0)
   let p2:=nn (fun hu=>k628 p1 hu a1 a2)
   let p3:=fun hu=>k719 hu
   let p4:=nn (fun hu=>k632 p2 hu a1 p3)
   let p5:=fun hu=>k119 hu a0
   let p6:=nn (fun hu=>k7 p5 hu a3)
   let p7:=fun hu=>k117 p6 hu
   let p8:=nn (fun hu=>k51 a4 p7 hu)
   k286 p4 p8
  have k729:c 53 = 0 → c 21 ≠ 1 → c 3 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k719 hu
   let p1:=nn (fun hu=>k632 a0 hu a1 p0)
   let p2:=fun hu=>k122 hu a0
   let p3:=nn (fun hu=>k7 p2 hu a2)
   let p4:=fun hu=>k117 p3 hu
   let p5:=nn (fun hu=>k51 a3 p4 hu)
   k286 p1 p5
  have k730:c 44 ≠ 1 → c 35 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k726 hu
   let p1:=nn (fun hu=>k718 hu)
   let p2:=fun hu=>k662 hu
   let p3:=nn (fun hu=>k66 hu a0 p2)
   let p4:=fun hu=>k179 hu p3
   let p5:=fun hu=>k720 hu
   let p6:=fun hu=>k727 hu p3 a1
   let p7:=fun hu=>k626 hu p5 p6 a1
   let p8:=nn (fun hu=>k19 p4 p7 hu)
   let p9:=fun hu=>k178 p8 hu
   let p10:=fun hu=>k706 hu
   let p11:=fun hu=>k702 hu
   let p12:=nn (fun hu=>k623 p1 p9 p10 p4 a0 p11 hu)
   let p13:=fun hu=>k136 p12 hu
   let p14:=nn (fun hu=>k78 p0 hu p13)
   let p15:=fun hu=>k251 hu p14
   let p16:=fun hu=>k319 hu p3
   let p17:=fun hu=>k729 hu p15 p6 p16
   let p18:=fun hu=>k133 p12 hu
   let p19:=fun hu=>k628 hu p17 p15 p18
   let p20:=nn (fun hu=>k653 p19 hu)
   let p21:=nn (fun hu=>k715 p20 hu)
   let p22:=fun hu=>k268 hu p21
   let p23:=fun hu=>k723 hu
   let p24:=fun hu=>k725 hu
   let p25:=fun hu=>k728 hu p15 p18 p6 p16
   let p26:=nn (fun hu=>k53 p25 a1 hu)
   let p27:=fun hu=>k327 p26 hu
   let p28:=nn (fun hu=>k70 p24 hu p27)
   let p29:=fun hu=>k272 hu p28
   let p30:=nn (fun hu=>k684 p22 p23 p29 hu)
   let p31:=fun hu=>k185 p20 hu
   let p32:=nn (fun hu=>k64 p31 hu p18)
   k236 p30 p32
  have k731:c 12 = 0 → c 35 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k704 hu
   let p1:=fun hu=>k721 hu
   let p2:=fun hu=>k706 hu
   let p3:=nn (fun hu=>k730 hu a1)
   let p4:=fun hu=>k345 p3 hu
   let p5:=nn (fun hu=>k72 p2 p4 hu)
   let p6:=fun hu=>k216 hu p5
   let p7:=nn (fun hu=>k26 p1 hu p6)
   let p8:=fun hu=>k126 hu p7
   let p9:=fun hu=>k185 a0 hu
   let p10:=nn (fun hu=>k718 hu)
   let p11:=fun hu=>k182 a0 hu
   let p12:=nn (fun hu=>k53 p11 a1 hu)
   let p13:=fun hu=>k327 p12 hu
   let p14:=nn (fun hu=>k715 a0 hu)
   let p15:=fun hu=>k268 hu p14
   let p16:=nn (fun hu=>k692 p10 p13 p15 hu)
   let p17:=fun hu=>k236 p16 hu
   let p18:=nn (fun hu=>k64 p9 p17 hu)
   let p19:=fun hu=>k133 hu p18
   k11 p0 p8 p19
  have k732:c 35 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k722 hu
   let p1:=fun hu=>k731 hu a0
   let p2:=nn (fun hu=>k653 hu p1)
   let p3:=fun hu=>k726 hu
   let p4:=fun hu=>k704 hu
   let p5:=fun hu=>k721 hu
   let p6:=fun hu=>k706 hu
   let p7:=nn (fun hu=>k730 hu a0)
   let p8:=fun hu=>k345 p7 hu
   let p9:=nn (fun hu=>k72 p6 p8 hu)
   let p10:=fun hu=>k216 hu p9
   let p11:=nn (fun hu=>k26 p5 hu p10)
   let p12:=fun hu=>k126 hu p11
   let p13:=nn (fun hu=>k11 p4 p12 hu)
   let p14:=fun hu=>k136 p13 hu
   let p15:=nn (fun hu=>k78 p3 hu p14)
   let p16:=fun hu=>k251 hu p15
   let p17:=fun hu=>k133 p13 hu
   let p18:=nn (fun hu=>k628 p2 hu p16 p17)
   let p19:=fun hu=>k719 hu
   let p20:=nn (fun hu=>k632 p18 hu p16 p19)
   let p21:=fun hu=>k283 p20 hu
   let p22:=nn (fun hu=>k43 p0 hu p21)
   let p23:=fun hu=>k305 p22 hu
   let p24:=fun hu=>k320 hu p7
   let p25:=fun hu=>k286 p20 hu
   let p26:=nn (fun hu=>k51 hu p24 p25)
   let p27:=fun hu=>k322 p26 hu
   k654 p23 p27
  have k733:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k54 a0 hu
   k732 p0
  have k734:c 3 = 1 → False :=fun a0=>
   let p0:=fun hu=>k120 a0 hu
   k732 p0
  have k735:c 12 = 1 → False :=fun a0=>
   let p0:=fun hu=>k183 a0 hu
   k732 p0
  have k736:c 13 = 1 → False :=fun a0=>
   let p0:=fun hu=>k198 a0 hu
   k732 p0
  have k737:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k326 hu a0
   k732 p0
  have k738:c 12 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k653 hu a0)
   k735 p0
  have k739:c 13 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k720 hu
   let p1:=fun hu=>k736 hu
   k22 p0 p1 a0
  have k740:c 46 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k725 hu
   let p1:=fun hu=>k737 hu
   k70 p0 p1 a0
  have k741:c 53 = 0 → False :=fun a0=>
   let p0:=fun hu=>k191 hu a0
   let p1:=nn (fun hu=>k653 hu p0)
   k735 p1
  have k742:c 11 = 2 → False :=fun a0=>
   let p0:=fun hu=>k175 a0 hu
   k739 p0
  have k743:c 23 = 0 → False :=fun a0=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=fun hu=>k715 hu p0
   k738 p1
  have k744:c 42 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k740 hu)
   let p1:=fun hu=>k743 hu
   let p2:=fun hu=>k733 hu
   let p3:=fun hu=>k705 hu
   k655 p0 p1 p2 a0 p3
  have k745:c 4 = 1 → False :=fun a0=>
   let p0:=fun hu=>k132 a0 hu
   k744 p0
  have k746:c 4 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k704 hu
   let p1:=fun hu=>k745 hu
   k11 p0 p1 a0
  have k747:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k127 hu a0
   k746 p0
  have k748:c 16 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k721 hu
   let p1:=fun hu=>k747 hu
   k26 p0 a0 p1
  have k749:c 48 = 1 → False :=fun a0=>
   let p0:=fun hu=>k215 hu a0
   k748 p0
  have k750:c 48 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k706 hu
   let p1:=fun hu=>k749 hu
   k72 p0 p1 a0
  have k751:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k338 a0 hu
   k750 p0
  have k752:c 38 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k724 hu
   let p1:=fun hu=>k751 hu
   k59 p0 a0 p1
  have k753:c 11 = 1 → False :=fun a0=>
   let p0:=fun hu=>k177 a0 hu
   k752 p0
  have k754:c 3 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k734 hu
   let p1:=nn (fun hu=>k7 hu p0 a0)
   let p2:=fun hu=>k753 hu
   let p3:=fun hu=>k742 hu
   let p4:=nn (fun hu=>k19 hu p2 p3)
   k113 p1 p4
  have k755:c 11 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k753 hu
   let p1:=fun hu=>k742 hu
   k19 a0 p0 p1
  have k756:c 34 = 2 → False :=fun a0=>
   let p0:=fun hu=>k118 hu a0
   k754 p0
  have k757:c 53 = 2 → False :=fun a0=>
   let p0:=fun hu=>k124 hu a0
   k754 p0
  have k758:c 44 = 0 → False :=fun a0=>
   let p0:=fun hu=>k179 hu a0
   k755 p0
  have k759:c 53 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k741 hu
   let p1:=fun hu=>k757 hu
   k79 p0 a0 p1
  have k760:c 44 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k758 hu
   let p1:=fun hu=>k662 hu
   k66 p0 a0 p1
  have k761:c 26 = 1 → False :=fun a0=>
   let p0:=fun hu=>k288 a0 hu
   k759 p0
  have k762:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k320 a0 hu
   k760 p0
  have k763:c 34 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k762 hu
   let p1:=fun hu=>k756 hu
   k51 a0 p0 p1
  have k764:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k284 a0 hu
   k763 p0
  have k765:c 54 = 0 → False :=fun a0=>
   let p0:=fun hu=>k322 hu a0
   k763 p0
  have k766:c 30 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k764 hu
   let p1:=fun hu=>k761 hu
   let p2:=nn (fun hu=>k39 p0 p1 hu)
   let p3:=fun hu=>k722 hu
   let p4:=nn (fun hu=>k43 p3 a0 hu)
   k283 p2 p4
  have k767:c 54 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k654 a0 hu)
   k765 p0
  have k768:False :=
   let p0:=nn (fun hu=>k766 hu)
   let p1:=nn (fun hu=>k767 hu)
   k305 p0 p1
  exact k768
