import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27800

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

end PEqualNP.Outside.L_lib_27800

open PEqualNP.Outside.L_lib_27800 in
theorem PEqualNP.Outside.L_lib_27800 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 7), (0, 24), (0, 37), (0, 44), (1, 7), (1, 27), (1, 33), (1, 44), (2, 34), (2, 37), (2, 44), (3, 9), (3, 33), (3, 34), (4, 12), (4, 24), (4, 50), (4, 51), (4, 52), (5, 34), (5, 42), (5, 48), (6, 25), (6, 46), (6, 50), (6, 51), (7, 8), (7, 48), (8, 27), (8, 28), (8, 31), (9, 18), (9, 39), (9, 46), (10, 35), (10, 36), (10, 38), (10, 42), (10, 49), (11, 19), (11, 36), (11, 38), (11, 43), (11, 49), (12, 19), (12, 23), (12, 43), (13, 17), (13, 27), (13, 28), (13, 30), (14, 26), (14, 34), (14, 37), (15, 19), (15, 23), (15, 34), (16, 19), (16, 34), (16, 36), (17, 25), (17, 34), (18, 34), (18, 41), (20, 32), (20, 38), (20, 43), (20, 45), (21, 25), (21, 34), (21, 51), (22, 23), (22, 34), (22, 41), (23, 50), (24, 35), (24, 42), (24, 48), (25, 30), (26, 32), (26, 35), (26, 38), (26, 49), (27, 39), (28, 34), (29, 34), (29, 51), (29, 52), (30, 39), (30, 46), (31, 34), (31, 48), (32, 34), (33, 39), (33, 47), (34, 40), (34, 45), (34, 47), (35, 37), (36, 40), (37, 43), (40, 42), (41, 46), (41, 50), (43, 52), (44, 47), (45, 52)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 2) (col0 34) (col0 n)
  have h : ∀ e ∈ [(0, 7), (0, 24), (0, 37), (0, 44), (1, 7), (1, 27), (1, 33), (1, 44), (2, 34), (2, 37), (2, 44), (3, 9), (3, 33), (3, 34), (4, 12), (4, 24), (4, 50), (4, 51), (4, 52), (5, 34), (5, 42), (5, 48), (6, 25), (6, 46), (6, 50), (6, 51), (7, 8), (7, 48), (8, 27), (8, 28), (8, 31), (9, 18), (9, 39), (9, 46), (10, 35), (10, 36), (10, 38), (10, 42), (10, 49), (11, 19), (11, 36), (11, 38), (11, 43), (11, 49), (12, 19), (12, 23), (12, 43), (13, 17), (13, 27), (13, 28), (13, 30), (14, 26), (14, 34), (14, 37), (15, 19), (15, 23), (15, 34), (16, 19), (16, 34), (16, 36), (17, 25), (17, 34), (18, 34), (18, 41), (20, 32), (20, 38), (20, 43), (20, 45), (21, 25), (21, 34), (21, 51), (22, 23), (22, 34), (22, 41), (23, 50), (24, 35), (24, 42), (24, 48), (25, 30), (26, 32), (26, 35), (26, 38), (26, 49), (27, 39), (28, 34), (29, 34), (29, 51), (29, 52), (30, 39), (30, 46), (31, 34), (31, 48), (32, 34), (33, 39), (33, 47), (34, 40), (34, 45), (34, 47), (35, 37), (36, 40), (37, 43), (40, 42), (41, 46), (41, 50), (43, 52), (44, 47), (45, 52)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 2) (col0 34) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 2 = 0 := perm_left (col0 2) (col0 34)
  have cv0 : c 34 = 1 := perm_right (col0 2) (col0 34) h_uv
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
  have e106 := (peel h).1
  have k0 : c 2 ≠ 0 → False := fun h => h cu0
  have k1 : c 34 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 1 → c 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 1 = 0 → c 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k9 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k10 : c 6 = 0 → c 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k11 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k12 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k13 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k14 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k16 : c 10 = 1 → c 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k17 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k18 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k19 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k20 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k21 : c 13 = 0 → c 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k22 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k23 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k24 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k25 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k26 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k27 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k28 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k29 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k30 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k31 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k32 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k33 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k35 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k36 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k38 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k39 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k40 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k41 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k42 : c 30 = 1 → c 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k43 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k44 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k45 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k46 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k48 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k49 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k50 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k51 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k52 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k53 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k54 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k55 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k56 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k57 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k59 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k60 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k61 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k62 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k63 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k64 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k65 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k66 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k67 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k68 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k69 : c 50 = 0 → c 50 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k70 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k71 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k72 : c 0 = 0 → c 7 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k73 : c 0 = 1 → c 7 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k74 : c 0 = 2 → c 7 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k75 : c 0 = 0 → c 24 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k76 : c 0 = 1 → c 24 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k77 : c 0 = 2 → c 24 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k78 : c 0 = 1 → c 37 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k79 : c 0 = 2 → c 37 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k80 : c 0 = 1 → c 44 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k81 : c 0 = 2 → c 44 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k82 : c 1 = 0 → c 7 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k83 : c 1 = 1 → c 7 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k84 : c 1 = 2 → c 7 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k85 : c 1 = 0 → c 27 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k86 : c 1 = 1 → c 27 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k87 : c 1 = 2 → c 27 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k88 : c 1 = 0 → c 33 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k89 : c 1 = 1 → c 33 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k90 : c 1 = 2 → c 33 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k91 : c 1 = 1 → c 44 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k92 : c 1 = 2 → c 44 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k93 : c 2 = 0 → c 37 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k94 : c 2 = 0 → c 44 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k95 : c 3 = 0 → c 9 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k96 : c 3 = 2 → c 9 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k97 : c 3 = 0 → c 33 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k98 : c 3 = 2 → c 33 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k99 : c 3 = 1 → c 34 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k100 : c 4 = 0 → c 12 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k101 : c 4 = 1 → c 12 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k102 : c 4 = 2 → c 12 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k103 : c 4 = 0 → c 24 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k104 : c 4 = 1 → c 24 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k105 : c 4 = 2 → c 24 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k106 : c 4 = 0 → c 50 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k107 : c 4 = 1 → c 50 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k108 : c 4 = 2 → c 50 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k109 : c 4 = 0 → c 51 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k110 : c 4 = 1 → c 51 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k111 : c 4 = 2 → c 51 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k112 : c 4 = 0 → c 52 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k113 : c 4 = 1 → c 52 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k114 : c 4 = 2 → c 52 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k115 : c 5 = 1 → c 34 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k116 : c 5 = 0 → c 42 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k117 : c 5 = 2 → c 42 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k118 : c 5 = 0 → c 48 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k119 : c 5 = 2 → c 48 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k120 : c 6 = 0 → c 25 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k121 : c 6 = 1 → c 25 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k122 : c 6 = 2 → c 25 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k123 : c 6 = 0 → c 46 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k124 : c 6 = 1 → c 46 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k125 : c 6 = 2 → c 46 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k126 : c 6 = 0 → c 50 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k127 : c 6 = 1 → c 50 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k128 : c 6 = 2 → c 50 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k129 : c 6 = 0 → c 51 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k130 : c 6 = 1 → c 51 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k131 : c 6 = 2 → c 51 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k132 : c 7 = 0 → c 8 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k133 : c 7 = 1 → c 8 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k134 : c 7 = 2 → c 8 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k135 : c 7 = 0 → c 48 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k136 : c 7 = 1 → c 48 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k137 : c 7 = 2 → c 48 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k138 : c 8 = 0 → c 27 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k139 : c 8 = 1 → c 27 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k140 : c 8 = 2 → c 27 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k141 : c 8 = 0 → c 28 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k142 : c 8 = 2 → c 28 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k143 : c 8 = 0 → c 31 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k144 : c 8 = 2 → c 31 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k145 : c 9 = 0 → c 18 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k146 : c 9 = 2 → c 18 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k147 : c 9 = 0 → c 39 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k148 : c 9 = 1 → c 39 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k149 : c 9 = 2 → c 39 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k150 : c 9 = 0 → c 46 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k151 : c 9 = 1 → c 46 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k152 : c 9 = 2 → c 46 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k153 : c 10 = 0 → c 35 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k154 : c 10 = 1 → c 35 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k155 : c 10 = 2 → c 35 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k156 : c 10 = 0 → c 36 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k157 : c 10 = 1 → c 36 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k158 : c 10 = 2 → c 36 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k159 : c 10 = 0 → c 38 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k160 : c 10 = 1 → c 38 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k161 : c 10 = 2 → c 38 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k162 : c 10 = 0 → c 42 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k163 : c 10 = 1 → c 42 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k164 : c 10 = 2 → c 42 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k165 : c 10 = 1 → c 49 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k166 : c 11 = 0 → c 19 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k167 : c 11 = 1 → c 19 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k168 : c 11 = 2 → c 19 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k169 : c 11 = 0 → c 36 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k170 : c 11 = 1 → c 36 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k171 : c 11 = 2 → c 36 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k172 : c 11 = 0 → c 38 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k173 : c 11 = 1 → c 38 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k174 : c 11 = 2 → c 38 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k175 : c 11 = 0 → c 43 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k176 : c 11 = 1 → c 43 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k177 : c 11 = 2 → c 43 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k178 : c 11 = 0 → c 49 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k179 : c 11 = 2 → c 49 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k180 : c 12 = 0 → c 19 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k181 : c 12 = 1 → c 19 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k182 : c 12 = 2 → c 19 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k183 : c 12 = 0 → c 23 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k184 : c 12 = 1 → c 23 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k185 : c 12 = 2 → c 23 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k186 : c 12 = 0 → c 43 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k187 : c 12 = 1 → c 43 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k188 : c 12 = 2 → c 43 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k189 : c 13 = 0 → c 17 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k190 : c 13 = 2 → c 17 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k191 : c 13 = 0 → c 27 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k192 : c 13 = 1 → c 27 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k193 : c 13 = 2 → c 27 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k194 : c 13 = 0 → c 28 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k195 : c 13 = 2 → c 28 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k196 : c 13 = 0 → c 30 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k197 : c 13 = 1 → c 30 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k198 : c 13 = 2 → c 30 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k199 : c 14 = 0 → c 26 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k200 : c 14 = 1 → c 34 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k201 : c 14 = 2 → c 37 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k202 : c 15 = 0 → c 19 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k203 : c 15 = 2 → c 19 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k204 : c 15 = 0 → c 23 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k205 : c 15 = 2 → c 23 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k206 : c 15 = 1 → c 34 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k207 : c 16 = 0 → c 19 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k208 : c 16 = 2 → c 19 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k209 : c 16 = 1 → c 34 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k210 : c 16 = 0 → c 36 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k211 : c 16 = 2 → c 36 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k212 : c 17 = 0 → c 25 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k213 : c 17 = 2 → c 25 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k214 : c 17 = 1 → c 34 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k215 : c 18 = 1 → c 34 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k216 : c 18 = 0 → c 41 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k217 : c 18 = 2 → c 41 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k218 : c 20 = 0 → c 32 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k219 : c 20 = 2 → c 32 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k220 : c 20 = 0 → c 38 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k221 : c 20 = 1 → c 38 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k222 : c 20 = 2 → c 38 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k223 : c 20 = 0 → c 43 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k224 : c 20 = 1 → c 43 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k225 : c 20 = 2 → c 43 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k226 : c 20 = 0 → c 45 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k227 : c 20 = 2 → c 45 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k228 : c 21 = 0 → c 25 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k229 : c 21 = 2 → c 25 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k230 : c 21 = 1 → c 34 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k231 : c 21 = 0 → c 51 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k232 : c 21 = 2 → c 51 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k233 : c 22 = 0 → c 23 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k234 : c 22 = 2 → c 23 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k235 : c 22 = 1 → c 34 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k236 : c 22 = 0 → c 41 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k237 : c 22 = 2 → c 41 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k238 : c 23 = 0 → c 50 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k239 : c 23 = 1 → c 50 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k240 : c 23 = 2 → c 50 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k241 : c 24 = 0 → c 35 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k242 : c 24 = 1 → c 35 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k243 : c 24 = 2 → c 35 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k244 : c 24 = 0 → c 42 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k245 : c 24 = 1 → c 42 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k246 : c 24 = 2 → c 42 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k247 : c 24 = 0 → c 48 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k248 : c 24 = 1 → c 48 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k249 : c 24 = 2 → c 48 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k250 : c 25 = 0 → c 30 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k251 : c 25 = 1 → c 30 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k252 : c 25 = 2 → c 30 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k253 : c 26 = 0 → c 32 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k254 : c 26 = 2 → c 32 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k255 : c 26 = 0 → c 35 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k256 : c 26 = 1 → c 35 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k257 : c 26 = 2 → c 35 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k258 : c 26 = 1 → c 38 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k259 : c 26 = 2 → c 38 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k260 : c 26 = 2 → c 49 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k261 : c 27 = 0 → c 39 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k262 : c 27 = 1 → c 39 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k263 : c 27 = 2 → c 39 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k264 : c 28 = 1 → c 34 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k265 : c 29 = 1 → c 34 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k266 : c 29 = 0 → c 51 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k267 : c 29 = 2 → c 51 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k268 : c 29 = 0 → c 52 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k269 : c 29 = 2 → c 52 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k270 : c 30 = 0 → c 39 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k271 : c 30 = 1 → c 39 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k272 : c 30 = 2 → c 39 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k273 : c 30 = 0 → c 46 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k274 : c 30 = 1 → c 46 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k275 : c 30 = 2 → c 46 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k276 : c 31 = 1 → c 34 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k277 : c 31 = 0 → c 48 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k278 : c 31 = 2 → c 48 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k279 : c 32 = 1 → c 34 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k280 : c 33 = 0 → c 39 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k281 : c 33 = 1 → c 39 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k282 : c 33 = 2 → c 39 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k283 : c 33 = 0 → c 47 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k284 : c 33 = 2 → c 47 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k285 : c 34 = 1 → c 40 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k286 : c 34 = 1 → c 45 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k287 : c 34 = 1 → c 47 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k288 : c 35 = 1 → c 37 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k289 : c 35 = 2 → c 37 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k290 : c 36 = 0 → c 40 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k291 : c 36 = 2 → c 40 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k292 : c 37 = 1 → c 43 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k293 : c 37 = 2 → c 43 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k294 : c 40 = 0 → c 42 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k295 : c 40 = 2 → c 42 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k296 : c 41 = 0 → c 46 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k297 : c 41 = 1 → c 46 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k298 : c 41 = 2 → c 46 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k299 : c 41 = 0 → c 50 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k300 : c 41 = 1 → c 50 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k301 : c 41 = 2 → c 50 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k302 : c 43 = 0 → c 52 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k303 : c 43 = 1 → c 52 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k304 : c 43 = 2 → c 52 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k305 : c 44 = 2 → c 47 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k306 : c 45 = 0 → c 52 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k307 : c 45 = 2 → c 52 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k308:c 37 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k93 p0 a0
  have k309:c 44 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k94 p0 a0
  have k310:c 3 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k99 a0 p0
  have k311:c 5 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k115 a0 p0
  have k312:c 14 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k200 a0 p0
  have k313:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k206 a0 p0
  have k314:c 16 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k209 a0 p0
  have k315:c 17 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k214 a0 p0
  have k316:c 18 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k215 a0 p0
  have k317:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k230 a0 p0
  have k318:c 22 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k235 a0 p0
  have k319:c 28 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k264 a0 p0
  have k320:c 29 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k265 a0 p0
  have k321:c 31 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k276 a0 p0
  have k322:c 32 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k279 a0 p0
  have k323:c 40 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k285 p0 a0
  have k324:c 45 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k286 p0 a0
  have k325:c 47 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k287 p0 a0
  have k326:c 43 = 1 → c 49 = 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k312 hu
   let p1:=fun hu=>k308 hu
   let p2:=fun hu=>k292 hu a0
   let p3:=nn (fun hu=>k49 p1 p2 hu)
   let p4:=fun hu=>k201 hu p3
   let p5:=nn (fun hu=>k22 hu p0 p4)
   let p6:=fun hu=>k199 p5 hu
   let p7:=fun hu=>k176 hu a0
   let p8:=fun hu=>k179 hu a1
   let p9:=nn (fun hu=>k17 hu p7 p8)
   let p10:=fun hu=>k172 p9 hu
   let p11:=fun hu=>k224 hu a0
   let p12:=nn (fun hu=>k28 a2 p11 hu)
   let p13:=fun hu=>k222 p12 hu
   let p14:=nn (fun hu=>k50 p10 hu p13)
   let p15:=fun hu=>k258 hu p14
   let p16:=fun hu=>k260 hu a1
   k37 p6 p15 p16
  have k327:c 19 = 2 → c 12 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k313 hu
   let p1:=fun hu=>k203 hu a0
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k204 p2 hu
   let p4:=fun hu=>k182 hu a0
   let p5:=nn (fun hu=>k18 a1 hu p4)
   let p6:=fun hu=>k184 p5 hu
   k31 p3 p6 a2
  have k328:c 8 = 1 → c 27 ≠ 2 → c 1 ≠ 1 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=nn (fun hu=>k38 hu p0 a1)
   let p2:=fun hu=>k85 hu p1
   let p3:=fun hu=>k133 hu a0
   let p4:=nn (fun hu=>k11 a3 p3 hu)
   let p5:=fun hu=>k84 hu p4
   k4 p2 a2 p5
  have k329:c 13 = 0 → c 30 ≠ 2 → c 25 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k196 a0 hu
   let p1:=nn (fun hu=>k41 p0 hu a1)
   let p2:=fun hu=>k251 hu p1
   let p3:=fun hu=>k189 a0 hu
   let p4:=fun hu=>k315 hu
   let p5:=nn (fun hu=>k25 p3 p4 hu)
   let p6:=fun hu=>k213 p5 hu
   k35 a2 p2 p6
  have k330:c 13 = 2 → c 1 ≠ 1 → c 48 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k319 hu
   let p1:=fun hu=>k195 a0 hu
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k141 hu p2
   let p4:=fun hu=>k193 a0 hu
   let p5:=fun hu=>k135 hu a2
   let p6:=fun hu=>k328 hu p4 a1 p5
   let p7:=fun hu=>k277 hu a2
   let p8:=fun hu=>k321 hu
   let p9:=nn (fun hu=>k43 p7 p8 hu)
   let p10:=fun hu=>k144 hu p9
   k12 p3 p6 p10
  have k331:c 27 ≠ 2 → c 27 ≠ 1 → c 1 ≠ 1 → c 48 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k38 hu a1 a0)
   let p1:=fun hu=>k138 hu p0
   let p2:=fun hu=>k135 hu a3
   let p3:=fun hu=>k328 hu a0 a2 p2
   let p4:=nn (fun hu=>k12 p1 p3 hu)
   let p5:=fun hu=>k277 hu a3
   let p6:=fun hu=>k321 hu
   let p7:=nn (fun hu=>k43 p5 p6 hu)
   k144 p4 p7
  have k332:c 30 ≠ 2 → c 47 = 2 → c 48 = 0 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k305 hu a1
   let p2:=nn (fun hu=>k62 p0 hu p1)
   let p3:=fun hu=>k91 hu p2
   let p4:=fun hu=>k329 hu a0 a3
   let p5:=fun hu=>k330 hu p3 a2
   let p6:=nn (fun hu=>k20 p4 hu p5)
   let p7:=fun hu=>k192 p6 hu
   let p8:=nn (fun hu=>k331 hu p7 p3 a2)
   let p9:=fun hu=>k87 hu p8
   let p10:=nn (fun hu=>k4 hu p3 p9)
   let p11:=fun hu=>k88 p10 hu
   let p12:=fun hu=>k197 p6 hu
   let p13:=nn (fun hu=>k41 hu p12 a0)
   let p14:=fun hu=>k270 p13 hu
   let p15:=fun hu=>k263 p8 hu
   let p16:=nn (fun hu=>k51 p14 hu p15)
   let p17:=fun hu=>k281 hu p16
   let p18:=fun hu=>k284 hu a1
   k45 p11 p17 p18
  have k333:c 47 = 2 → c 48 = 0 → c 41 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k317 hu
   let p1:=fun hu=>k232 hu a3
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=nn (fun hu=>k332 hu a0 a1 p3)
   let p5:=fun hu=>k252 hu p4
   let p6:=nn (fun hu=>k35 p3 hu p5)
   let p7:=fun hu=>k121 hu p6
   let p8:=fun hu=>k131 hu a3
   let p9:=nn (fun hu=>k9 hu p7 p8)
   let p10:=fun hu=>k123 p9 hu
   let p11:=fun hu=>k275 p4 hu
   let p12:=nn (fun hu=>k64 p10 hu p11)
   let p13:=fun hu=>k151 hu p12
   let p14:=fun hu=>k297 hu p12
   let p15:=nn (fun hu=>k56 hu p14 a2)
   let p16:=fun hu=>k216 hu p15
   let p17:=fun hu=>k316 hu
   let p18:=nn (fun hu=>k26 p16 p17 hu)
   let p19:=fun hu=>k146 hu p18
   let p20:=nn (fun hu=>k13 hu p13 p19)
   let p21:=fun hu=>k147 p20 hu
   let p22:=fun hu=>k272 p4 hu
   let p23:=nn (fun hu=>k51 p21 hu p22)
   let p24:=fun hu=>k281 hu p23
   let p25:=fun hu=>k284 hu a0
   let p26:=nn (fun hu=>k45 hu p24 p25)
   let p27:=fun hu=>k88 hu p26
   let p28:=fun hu=>k309 hu
   let p29:=fun hu=>k305 hu a0
   let p30:=nn (fun hu=>k62 p28 hu p29)
   let p31:=fun hu=>k91 hu p30
   let p32:=fun hu=>k262 hu p23
   let p33:=nn (fun hu=>k331 hu p32 p31 a1)
   let p34:=fun hu=>k87 hu p33
   k4 p27 p31 p34
  have k334:c 9 = 0 → c 39 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k51 p0 hu a1)
   let p2:=fun hu=>k281 hu p1
   let p3:=fun hu=>k95 hu a0
   let p4:=fun hu=>k310 hu
   let p5:=nn (fun hu=>k6 p3 p4 hu)
   let p6:=fun hu=>k98 p5 hu
   k45 a2 p2 p6
  have k335:c 39 = 1 → c 46 ≠ 2 → c 9 ≠ 0 → c 41 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k317 hu
   let p1:=fun hu=>k232 hu a4
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=fun hu=>k316 hu
   let p5:=fun hu=>k148 hu a0
   let p6:=nn (fun hu=>k13 a2 p5 hu)
   let p7:=fun hu=>k146 p6 hu
   let p8:=nn (fun hu=>k26 hu p4 p7)
   let p9:=fun hu=>k216 p8 hu
   let p10:=nn (fun hu=>k56 p9 hu a3)
   let p11:=fun hu=>k297 p10 hu
   let p12:=nn (fun hu=>k64 hu p11 a1)
   let p13:=fun hu=>k123 hu p12
   let p14:=fun hu=>k131 hu a4
   let p15:=nn (fun hu=>k9 p13 hu p14)
   let p16:=fun hu=>k121 p15 hu
   let p17:=fun hu=>k273 hu p12
   let p18:=fun hu=>k271 hu a0
   let p19:=nn (fun hu=>k41 p17 p18 hu)
   let p20:=fun hu=>k252 hu p19
   k35 p3 p16 p20
  have k336:c 30 ≠ 2 → c 30 ≠ 0 → c 13 ≠ 2 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu a0 a3
   let p1:=nn (fun hu=>k41 a1 hu a0)
   let p2:=fun hu=>k197 hu p1
   k20 p0 p2 a2
  have k337:c 46 = 1 → c 9 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k297 hu a0
   let p1:=nn (fun hu=>k56 hu p0 a2)
   let p2:=fun hu=>k216 hu p1
   let p3:=fun hu=>k316 hu
   let p4:=fun hu=>k151 hu a0
   let p5:=nn (fun hu=>k13 a1 p4 hu)
   let p6:=fun hu=>k146 p5 hu
   k26 p2 p3 p6
  have k338:c 46 = 0 → c 13 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k317 hu
   let p1:=fun hu=>k232 hu a2
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=fun hu=>k123 hu a0
   let p5:=fun hu=>k131 hu a2
   let p6:=nn (fun hu=>k9 p4 hu p5)
   let p7:=fun hu=>k121 p6 hu
   let p8:=nn (fun hu=>k35 p3 p7 hu)
   let p9:=fun hu=>k273 hu a0
   let p10:=nn (fun hu=>k336 hu p9 a1 p3)
   k252 p8 p10
  have k339:c 27 = 2 → c 33 ≠ 0 → c 41 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k193 hu a0
   let p1:=fun hu=>k338 hu p0 a3
   let p2:=fun hu=>k263 a0 hu
   let p3:=fun hu=>k334 hu p2 a1
   let p4:=fun hu=>k337 hu p3 a2
   let p5:=nn (fun hu=>k64 p1 p4 hu)
   let p6:=fun hu=>k275 hu p5
   let p7:=fun hu=>k317 hu
   let p8:=fun hu=>k232 hu a3
   let p9:=nn (fun hu=>k29 hu p7 p8)
   let p10:=fun hu=>k228 p9 hu
   let p11:=nn (fun hu=>k336 p6 hu p0 p10)
   let p12:=fun hu=>k270 p11 hu
   let p13:=fun hu=>k152 hu p5
   let p14:=nn (fun hu=>k13 p3 hu p13)
   let p15:=fun hu=>k148 p14 hu
   k51 p12 p15 p2
  have k340:c 39 ≠ 2 → c 39 ≠ 0 → c 9 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 hu a0 a3
   let p1:=nn (fun hu=>k51 a1 hu a0)
   let p2:=fun hu=>k148 hu p1
   k13 p0 p2 a2
  have k341:c 1 ≠ 1 → c 13 ≠ 0 → c 27 ≠ 2 → c 48 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k330 hu a0 a3
   let p1:=nn (fun hu=>k20 a1 hu p0)
   let p2:=nn (fun hu=>k331 a2 hu a0 a3)
   k192 p1 p2
  have k342:c 46 = 2 → c 27 ≠ 2 → c 33 ≠ 0 → c 48 = 0 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k275 hu a0
   let p1:=fun hu=>k329 hu p0 a4
   let p2:=nn (fun hu=>k341 hu p1 a1 a3)
   let p3:=fun hu=>k89 p2 hu
   let p4:=nn (fun hu=>k45 a2 p3 hu)
   let p5:=fun hu=>k282 p4 hu
   let p6:=fun hu=>k86 p2 hu
   let p7:=nn (fun hu=>k38 hu p6 a1)
   let p8:=fun hu=>k261 p7 hu
   let p9:=fun hu=>k152 hu a0
   k340 p5 p8 p9 a2
  have k343:c 1 = 1 → c 48 = 0 → c 41 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k86 a0 hu
   let p1:=fun hu=>k325 hu
   let p2:=fun hu=>k333 hu a1 a2 a3
   let p3:=nn (fun hu=>k65 hu p1 p2)
   let p4:=fun hu=>k283 hu p3
   let p5:=fun hu=>k339 hu p4 a2 a3
   let p6:=nn (fun hu=>k38 hu p0 p5)
   let p7:=fun hu=>k261 p6 hu
   let p8:=fun hu=>k317 hu
   let p9:=fun hu=>k232 hu a3
   let p10:=nn (fun hu=>k29 hu p8 p9)
   let p11:=fun hu=>k228 p10 hu
   let p12:=fun hu=>k342 hu p5 p4 a1 p11
   let p13:=fun hu=>k89 a0 hu
   let p14:=nn (fun hu=>k45 p4 p13 hu)
   let p15:=fun hu=>k282 p14 hu
   let p16:=fun hu=>k334 hu p15 p4
   let p17:=fun hu=>k335 hu p12 p16 a2 a3
   k51 p7 p17 p15
  have k344:c 48 = 0 → c 41 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k343 hu a0 a1 a2
   let p1:=fun hu=>k330 hu p0 a0
   let p2:=fun hu=>k338 hu p1 a2
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k333 hu a0 a1 a2
   let p5:=nn (fun hu=>k65 hu p3 p4)
   let p6:=fun hu=>k283 hu p5
   let p7:=fun hu=>k339 hu p6 a1 a2
   let p8:=fun hu=>k317 hu
   let p9:=fun hu=>k232 hu a2
   let p10:=nn (fun hu=>k29 hu p8 p9)
   let p11:=fun hu=>k228 p10 hu
   let p12:=fun hu=>k342 hu p7 p6 a0 p11
   let p13:=nn (fun hu=>k64 p2 hu p12)
   let p14:=nn (fun hu=>k337 p13 hu a1)
   let p15:=nn (fun hu=>k341 p0 hu p7 a0)
   let p16:=nn (fun hu=>k329 p15 hu p11)
   let p17:=fun hu=>k272 p16 hu
   k334 p14 p17 p6
  have k345:c 13 = 0 → c 33 ≠ 0 → c 41 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k21 a0 hu
   let p1:=fun hu=>k338 hu p0 a3
   let p2:=fun hu=>k317 hu
   let p3:=fun hu=>k232 hu a3
   let p4:=nn (fun hu=>k29 hu p2 p3)
   let p5:=fun hu=>k228 p4 hu
   let p6:=nn (fun hu=>k329 a0 hu p5)
   let p7:=fun hu=>k272 p6 hu
   let p8:=fun hu=>k334 hu p7 a1
   let p9:=fun hu=>k337 hu p8 a2
   let p10:=fun hu=>k275 p6 hu
   k64 p1 p9 p10
  have k346:c 7 = 0 → c 1 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k72 hu a0
   let p2:=nn (fun hu=>k2 p1 hu a2)
   let p3:=fun hu=>k80 p2 hu
   let p4:=fun hu=>k82 hu a0
   let p5:=nn (fun hu=>k4 p4 a1 hu)
   let p6:=fun hu=>k92 p5 hu
   k62 p0 p3 p6
  have k347:c 8 = 0 → c 13 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k138 a0 hu
   let p1:=nn (fun hu=>k38 p0 hu a2)
   let p2:=fun hu=>k192 hu p1
   let p3:=fun hu=>k141 a0 hu
   let p4:=fun hu=>k319 hu
   let p5:=nn (fun hu=>k39 p3 p4 hu)
   let p6:=fun hu=>k195 hu p5
   k20 a1 p2 p6
  have k348:c 39 ≠ 2 → c 39 ≠ 0 → c 33 ≠ 0 → c 42 = 0 → c 41 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k340 a0 a1 hu a2)
   let p1:=nn (fun hu=>k51 a1 hu a0)
   let p2:=fun hu=>k334 hu a0 a2
   let p3:=nn (fun hu=>k335 p1 hu p2 a4 a5)
   k152 p0 p3
  have k349:c 27 = 0 → c 33 ≠ 0 → c 42 = 0 → c 41 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k261 a0 hu
   let p1:=nn (fun hu=>k348 hu p0 a1 a2 a3 a4)
   let p2:=fun hu=>k282 hu p1
   let p3:=nn (fun hu=>k45 a1 hu p2)
   let p4:=fun hu=>k89 hu p3
   let p5:=fun hu=>k244 hu a2
   let p6:=fun hu=>k344 hu a3 a4
   let p7:=fun hu=>k116 hu a2
   let p8:=fun hu=>k311 hu
   let p9:=nn (fun hu=>k8 p7 p8 hu)
   let p10:=fun hu=>k119 p9 hu
   let p11:=nn (fun hu=>k66 p6 hu p10)
   let p12:=fun hu=>k248 hu p11
   let p13:=nn (fun hu=>k32 p5 p12 hu)
   let p14:=fun hu=>k77 hu p13
   let p15:=fun hu=>k346 hu p4 p14
   let p16:=fun hu=>k136 hu p11
   let p17:=fun hu=>k85 hu a0
   let p18:=nn (fun hu=>k4 p17 p4 hu)
   let p19:=fun hu=>k84 p18 hu
   k11 p15 p16 p19
  have k350:c 33 ≠ 0 → c 42 = 0 → c 41 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k344 hu a2 a3
   let p1:=fun hu=>k116 hu a1
   let p2:=fun hu=>k311 hu
   let p3:=nn (fun hu=>k8 p1 p2 hu)
   let p4:=fun hu=>k119 p3 hu
   let p5:=nn (fun hu=>k66 p0 hu p4)
   let p6:=fun hu=>k136 hu p5
   let p7:=fun hu=>k345 hu a0 a2 a3
   let p8:=fun hu=>k339 hu a0 a2 a3
   let p9:=fun hu=>k347 hu p7 p8
   let p10:=fun hu=>k349 hu a0 a1 a2 a3
   let p11:=nn (fun hu=>k38 p10 hu p8)
   let p12:=fun hu=>k139 hu p11
   let p13:=nn (fun hu=>k12 p9 p12 hu)
   let p14:=fun hu=>k134 hu p13
   let p15:=nn (fun hu=>k11 hu p6 p14)
   let p16:=fun hu=>k86 hu p11
   let p17:=fun hu=>k244 hu a1
   let p18:=fun hu=>k248 hu p5
   let p19:=nn (fun hu=>k32 p17 p18 hu)
   let p20:=fun hu=>k77 hu p19
   k346 p15 p16 p20
  have k351:c 42 = 0 → c 41 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k350 hu a0 a1 a2)
   let p1:=fun hu=>k88 hu p0
   let p2:=fun hu=>k309 hu
   let p3:=fun hu=>k283 p0 hu
   let p4:=fun hu=>k325 hu
   let p5:=nn (fun hu=>k65 p3 p4 hu)
   let p6:=fun hu=>k305 hu p5
   let p7:=nn (fun hu=>k62 p2 hu p6)
   let p8:=fun hu=>k91 hu p7
   let p9:=nn (fun hu=>k4 p1 p8 hu)
   let p10:=fun hu=>k244 hu a0
   let p11:=fun hu=>k344 hu a1 a2
   let p12:=fun hu=>k116 hu a0
   let p13:=fun hu=>k311 hu
   let p14:=nn (fun hu=>k8 p12 p13 hu)
   let p15:=fun hu=>k119 p14 hu
   let p16:=nn (fun hu=>k66 p11 hu p15)
   let p17:=fun hu=>k248 hu p16
   let p18:=nn (fun hu=>k32 p10 p17 hu)
   let p19:=fun hu=>k77 hu p18
   let p20:=fun hu=>k346 hu p8 p19
   let p21:=fun hu=>k136 hu p16
   let p22:=nn (fun hu=>k11 p20 p21 hu)
   k84 p9 p22
  have k352:c 38 = 1 → c 26 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k258 hu a0
   let p1:=nn (fun hu=>k37 hu p0 a1)
   let p2:=fun hu=>k253 p1 hu
   let p3:=fun hu=>k322 hu
   let p4:=fun hu=>k221 hu a0
   let p5:=nn (fun hu=>k28 a2 p4 hu)
   let p6:=fun hu=>k219 p5 hu
   k44 p2 p3 p6
  have k353:c 24 = 0 → c 10 ≠ 1 → c 0 ≠ 1 → c 23 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k75 hu a0
   let p2:=nn (fun hu=>k2 p1 a2 hu)
   let p3:=fun hu=>k79 p2 hu
   let p4:=nn (fun hu=>k49 p0 hu p3)
   let p5:=fun hu=>k292 p4 hu
   let p6:=fun hu=>k304 hu a4
   let p7:=nn (fun hu=>k61 hu p5 p6)
   let p8:=fun hu=>k175 hu p7
   let p9:=fun hu=>k241 a0 hu
   let p10:=fun hu=>k288 hu p4
   let p11:=nn (fun hu=>k47 p9 p10 hu)
   let p12:=fun hu=>k155 hu p11
   let p13:=nn (fun hu=>k15 hu a1 p12)
   let p14:=fun hu=>k159 p13 hu
   let p15:=fun hu=>k257 hu p11
   let p16:=fun hu=>k324 hu
   let p17:=fun hu=>k307 hu a4
   let p18:=nn (fun hu=>k63 hu p16 p17)
   let p19:=fun hu=>k226 hu p18
   let p20:=fun hu=>k352 hu p15 p19
   let p21:=nn (fun hu=>k50 p14 p20 hu)
   let p22:=fun hu=>k174 hu p21
   let p23:=nn (fun hu=>k17 p8 hu p22)
   let p24:=fun hu=>k167 p23 hu
   let p25:=fun hu=>k186 hu p7
   let p26:=fun hu=>k327 hu p25 a3
   let p27:=nn (fun hu=>k27 hu p24 p26)
   let p28:=fun hu=>k207 hu p27
   let p29:=fun hu=>k314 hu
   let p30:=fun hu=>k156 p13 hu
   let p31:=fun hu=>k170 p23 hu
   let p32:=nn (fun hu=>k48 p30 p31 hu)
   let p33:=fun hu=>k211 hu p32
   k24 p28 p29 p33
  have k354:c 24 = 2 → c 33 = 0 → c 48 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k88 hu a1
   let p1:=fun hu=>k309 hu
   let p2:=fun hu=>k283 a1 hu
   let p3:=fun hu=>k325 hu
   let p4:=nn (fun hu=>k65 p2 p3 hu)
   let p5:=fun hu=>k305 hu p4
   let p6:=nn (fun hu=>k62 p1 hu p5)
   let p7:=fun hu=>k91 hu p6
   let p8:=nn (fun hu=>k4 p0 p7 hu)
   let p9:=fun hu=>k77 hu a0
   let p10:=fun hu=>k346 hu p7 p9
   let p11:=fun hu=>k249 a0 hu
   let p12:=nn (fun hu=>k66 a2 hu p11)
   let p13:=fun hu=>k136 hu p12
   let p14:=nn (fun hu=>k11 p10 p13 hu)
   k84 p8 p14
  have k355:c 11 = 1 → c 36 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k167 a0 hu
   let p1:=nn (fun hu=>k27 hu p0 a2)
   let p2:=fun hu=>k207 hu p1
   let p3:=fun hu=>k314 hu
   let p4:=fun hu=>k170 a0 hu
   let p5:=nn (fun hu=>k48 a1 p4 hu)
   let p6:=fun hu=>k211 hu p5
   k24 p2 p3 p6
  have k356:c 11 = 2 → c 36 ≠ 0 → c 10 ≠ 2 → c 35 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k171 a0 hu
   let p1:=nn (fun hu=>k48 a1 hu p0)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k15 hu p2 a2)
   let p4:=fun hu=>k159 p3 hu
   let p5:=fun hu=>k174 a0 hu
   let p6:=nn (fun hu=>k50 p4 hu p5)
   let p7:=fun hu=>k153 p3 hu
   let p8:=nn (fun hu=>k47 p7 a3 hu)
   let p9:=fun hu=>k257 hu p8
   k352 p6 p9 a4
  have k357:c 24 = 1 → c 42 ≠ 0 → c 23 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k323 hu
   let p1:=fun hu=>k245 a0 hu
   let p2:=nn (fun hu=>k58 a1 p1 hu)
   let p3:=fun hu=>k295 hu p2
   let p4:=nn (fun hu=>k55 hu p0 p3)
   let p5:=fun hu=>k290 hu p4
   let p6:=fun hu=>k104 hu a0
   let p7:=fun hu=>k114 hu a3
   let p8:=nn (fun hu=>k7 hu p6 p7)
   let p9:=fun hu=>k100 p8 hu
   let p10:=fun hu=>k327 hu p9 a2
   let p11:=fun hu=>k355 hu p5 p10
   let p12:=fun hu=>k164 hu p2
   let p13:=fun hu=>k242 a0 hu
   let p14:=fun hu=>k324 hu
   let p15:=fun hu=>k307 hu a3
   let p16:=nn (fun hu=>k63 hu p14 p15)
   let p17:=fun hu=>k226 hu p16
   let p18:=fun hu=>k356 hu p5 p12 p13 p17
   let p19:=nn (fun hu=>k17 hu p11 p18)
   let p20:=fun hu=>k178 p19 hu
   let p21:=fun hu=>k175 p19 hu
   let p22:=fun hu=>k304 hu a3
   let p23:=nn (fun hu=>k61 p21 hu p22)
   let p24:=fun hu=>k326 p23 hu p17
   let p25:=nn (fun hu=>k67 p20 hu p24)
   let p26:=fun hu=>k165 hu p25
   let p27:=nn (fun hu=>k15 hu p26 p12)
   let p28:=fun hu=>k308 hu
   let p29:=fun hu=>k292 hu p23
   let p30:=nn (fun hu=>k49 p28 p29 hu)
   let p31:=fun hu=>k289 hu p30
   let p32:=nn (fun hu=>k47 hu p13 p31)
   k153 p27 p32
  have k358:c 33 = 0 → c 42 ≠ 0 → c 48 ≠ 0 → c 23 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k357 hu a1 a3 a4
   let p2:=fun hu=>k354 hu a0 a2
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k75 hu p3
   let p5:=fun hu=>k309 hu
   let p6:=fun hu=>k283 a0 hu
   let p7:=fun hu=>k325 hu
   let p8:=nn (fun hu=>k65 p6 p7 hu)
   let p9:=fun hu=>k305 hu p8
   let p10:=nn (fun hu=>k62 p5 hu p9)
   let p11:=fun hu=>k80 hu p10
   let p12:=nn (fun hu=>k2 p4 p11 hu)
   let p13:=fun hu=>k79 p12 hu
   let p14:=nn (fun hu=>k49 p0 hu p13)
   let p15:=fun hu=>k292 p14 hu
   let p16:=fun hu=>k304 hu a4
   let p17:=nn (fun hu=>k61 hu p15 p16)
   let p18:=fun hu=>k175 hu p17
   let p19:=fun hu=>k323 hu
   let p20:=nn (fun hu=>k353 p3 hu p11 a3 a4)
   let p21:=fun hu=>k163 p20 hu
   let p22:=nn (fun hu=>k58 a1 p21 hu)
   let p23:=fun hu=>k295 hu p22
   let p24:=nn (fun hu=>k55 hu p19 p23)
   let p25:=fun hu=>k290 hu p24
   let p26:=fun hu=>k186 hu p17
   let p27:=fun hu=>k327 hu p26 a3
   let p28:=fun hu=>k355 hu p25 p27
   let p29:=fun hu=>k16 p20 hu
   let p30:=fun hu=>k154 p20 hu
   let p31:=fun hu=>k324 hu
   let p32:=fun hu=>k307 hu a4
   let p33:=nn (fun hu=>k63 hu p31 p32)
   let p34:=fun hu=>k226 hu p33
   let p35:=fun hu=>k356 hu p25 p29 p30 p34
   k17 p18 p28 p35
  have k359:c 1 = 1 → c 33 ≠ 0 → c 41 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k86 a0 hu
   let p1:=fun hu=>k339 hu a1 a2 a3
   let p2:=nn (fun hu=>k38 hu p0 p1)
   let p3:=fun hu=>k261 p2 hu
   let p4:=fun hu=>k89 a0 hu
   let p5:=nn (fun hu=>k45 a1 p4 hu)
   let p6:=fun hu=>k282 p5 hu
   let p7:=nn (fun hu=>k51 p3 hu p6)
   let p8:=nn (fun hu=>k340 p6 p3 hu a1)
   let p9:=fun hu=>k152 p8 hu
   let p10:=fun hu=>k334 hu p6 a1
   k335 p7 p9 p10 a2 a3
  have k360:c 7 = 1 → c 10 ≠ 1 → c 24 ≠ 1 → c 48 ≠ 0 → c 23 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k73 hu a0
   let p1:=fun hu=>k353 hu a1 p0 a4 a5
   let p2:=nn (fun hu=>k32 p1 a2 hu)
   let p3:=fun hu=>k136 a0 hu
   let p4:=nn (fun hu=>k66 a3 p3 hu)
   k249 p2 p4
  have k361:c 7 ≠ 0 → c 7 ≠ 1 → c 1 ≠ 1 → c 8 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k328 hu a4 a2 a0
   let p1:=nn (fun hu=>k11 a0 a1 hu)
   let p2:=fun hu=>k134 p1 hu
   k12 a3 p0 p2
  have k362:c 10 ≠ 1 → c 1 ≠ 1 → c 8 ≠ 0 → c 27 ≠ 2 → c 24 ≠ 1 → c 48 ≠ 0 → c 23 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k360 hu a0 a4 a5 a6 a7
   let p1:=nn (fun hu=>k361 hu p0 a1 a2 a3)
   let p2:=nn (fun hu=>k346 p1 a1 hu)
   let p3:=fun hu=>k3 hu p2
   let p4:=fun hu=>k353 hu a0 p3 a6 a7
   let p5:=fun hu=>k77 p2 hu
   k32 p4 a4 p5
  have k363:c 50 = 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k301 hu a0
   let p2:=fun hu=>k351 hu p1 a1
   let p3:=fun hu=>k240 hu a0
   let p4:=fun hu=>k357 hu p2 p3 a2
   let p5:=fun hu=>k344 hu p1 a1
   let p6:=fun hu=>k358 hu p2 p5 p3 a2
   let p7:=fun hu=>k359 hu p6 p1 a1
   let p8:=fun hu=>k345 hu p6 p1 a1
   let p9:=fun hu=>k339 hu p6 p1 a1
   let p10:=fun hu=>k347 hu p8 p9
   let p11:=nn (fun hu=>k362 hu p7 p10 p9 p4 p5 p3 a2)
   let p12:=fun hu=>k163 p11 hu
   let p13:=nn (fun hu=>k58 p2 p12 hu)
   let p14:=fun hu=>k246 hu p13
   let p15:=nn (fun hu=>k32 hu p4 p14)
   let p16:=fun hu=>k241 p15 hu
   let p17:=fun hu=>k154 p11 hu
   let p18:=nn (fun hu=>k47 p16 p17 hu)
   let p19:=fun hu=>k289 p18 hu
   let p20:=nn (fun hu=>k49 p0 hu p19)
   let p21:=fun hu=>k292 p20 hu
   let p22:=fun hu=>k304 hu a2
   let p23:=nn (fun hu=>k61 hu p21 p22)
   let p24:=fun hu=>k175 hu p23
   let p25:=fun hu=>k323 hu
   let p26:=fun hu=>k295 hu p13
   let p27:=nn (fun hu=>k55 hu p25 p26)
   let p28:=fun hu=>k290 hu p27
   let p29:=fun hu=>k186 hu p23
   let p30:=fun hu=>k327 hu p29 p3
   let p31:=fun hu=>k355 hu p28 p30
   let p32:=fun hu=>k16 p11 hu
   let p33:=fun hu=>k324 hu
   let p34:=fun hu=>k307 hu a2
   let p35:=nn (fun hu=>k63 hu p33 p34)
   let p36:=fun hu=>k226 hu p35
   let p37:=fun hu=>k356 hu p28 p32 p17 p36
   k17 p24 p31 p37
  have k364:c 41 ≠ 2 → c 23 ≠ 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k351 hu a0 a2
   let p2:=fun hu=>k357 hu p1 a1 a3
   let p3:=fun hu=>k344 hu a0 a2
   let p4:=fun hu=>k358 hu p1 p3 a1 a3
   let p5:=fun hu=>k359 hu p4 a0 a2
   let p6:=fun hu=>k345 hu p4 a0 a2
   let p7:=fun hu=>k339 hu p4 a0 a2
   let p8:=fun hu=>k347 hu p6 p7
   let p9:=nn (fun hu=>k362 hu p5 p8 p7 p2 p3 a1 a3)
   let p10:=fun hu=>k163 p9 hu
   let p11:=nn (fun hu=>k58 p1 p10 hu)
   let p12:=fun hu=>k246 hu p11
   let p13:=nn (fun hu=>k32 hu p2 p12)
   let p14:=fun hu=>k241 p13 hu
   let p15:=fun hu=>k154 p9 hu
   let p16:=nn (fun hu=>k47 p14 p15 hu)
   let p17:=fun hu=>k289 p16 hu
   let p18:=nn (fun hu=>k49 p0 hu p17)
   let p19:=fun hu=>k292 p18 hu
   let p20:=fun hu=>k304 hu a3
   let p21:=nn (fun hu=>k61 hu p19 p20)
   let p22:=fun hu=>k175 hu p21
   let p23:=fun hu=>k323 hu
   let p24:=fun hu=>k295 hu p11
   let p25:=nn (fun hu=>k55 hu p23 p24)
   let p26:=fun hu=>k290 hu p25
   let p27:=fun hu=>k186 hu p21
   let p28:=fun hu=>k327 hu p27 a1
   let p29:=fun hu=>k355 hu p26 p28
   let p30:=fun hu=>k16 p9 hu
   let p31:=fun hu=>k324 hu
   let p32:=fun hu=>k307 hu a3
   let p33:=nn (fun hu=>k63 hu p31 p32)
   let p34:=fun hu=>k226 hu p33
   let p35:=fun hu=>k356 hu p26 p30 p15 p34
   k17 p22 p29 p35
  have k365:c 42 = 2 → c 10 = 1 → c 24 ≠ 1 → c 23 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k246 hu a0
   let p2:=nn (fun hu=>k32 hu a2 p1)
   let p3:=fun hu=>k241 p2 hu
   let p4:=fun hu=>k154 a1 hu
   let p5:=nn (fun hu=>k47 p3 p4 hu)
   let p6:=fun hu=>k289 p5 hu
   let p7:=nn (fun hu=>k49 p0 hu p6)
   let p8:=fun hu=>k292 p7 hu
   let p9:=fun hu=>k304 hu a4
   let p10:=nn (fun hu=>k61 hu p8 p9)
   let p11:=fun hu=>k175 hu p10
   let p12:=fun hu=>k323 hu
   let p13:=fun hu=>k295 hu a0
   let p14:=nn (fun hu=>k55 hu p12 p13)
   let p15:=fun hu=>k290 hu p14
   let p16:=fun hu=>k186 hu p10
   let p17:=fun hu=>k327 hu p16 a3
   let p18:=fun hu=>k355 hu p15 p17
   let p19:=fun hu=>k16 a1 hu
   let p20:=fun hu=>k324 hu
   let p21:=fun hu=>k307 hu a4
   let p22:=nn (fun hu=>k63 hu p20 p21)
   let p23:=fun hu=>k226 hu p22
   let p24:=fun hu=>k356 hu p15 p19 p4 p23
   k17 p11 p18 p24
  have k366:c 1 ≠ 1 → c 7 ≠ 1 → c 0 ≠ 2 → c 8 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k346 hu a0 a2
   k361 p0 a1 a0 a3 a4
  have k367:c 42 = 0 → c 48 ≠ 0 → c 39 ≠ 1 → c 8 ≠ 0 → c 27 ≠ 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k116 hu a0
   let p1:=fun hu=>k311 hu
   let p2:=nn (fun hu=>k8 p0 p1 hu)
   let p3:=fun hu=>k119 p2 hu
   let p4:=nn (fun hu=>k66 a1 hu p3)
   let p5:=fun hu=>k136 hu p4
   let p6:=fun hu=>k244 hu a0
   let p7:=nn (fun hu=>k32 p6 a5 hu)
   let p8:=fun hu=>k77 hu p7
   let p9:=nn (fun hu=>k366 hu p5 p8 a3 a4)
   let p10:=fun hu=>k86 p9 hu
   let p11:=nn (fun hu=>k38 hu p10 a4)
   let p12:=fun hu=>k261 p11 hu
   let p13:=fun hu=>k354 p7 hu a1
   let p14:=fun hu=>k89 p9 hu
   let p15:=nn (fun hu=>k45 p13 p14 hu)
   let p16:=fun hu=>k282 p15 hu
   k51 p12 a2 p16
  have k368:c 1 = 1 → c 33 ≠ 0 → c 39 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k86 a0 hu
   let p1:=nn (fun hu=>k38 hu p0 a3)
   let p2:=fun hu=>k261 p1 hu
   let p3:=fun hu=>k89 a0 hu
   let p4:=nn (fun hu=>k45 a1 p3 hu)
   let p5:=fun hu=>k282 p4 hu
   k51 p2 a2 p5
  have k369:c 48 ≠ 0 → c 39 ≠ 1 → c 8 ≠ 0 → c 27 ≠ 2 → c 24 ≠ 1 → c 23 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k367 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k358 hu p0 a0 a5 a6
   let p2:=fun hu=>k368 hu p1 a1 a3
   let p3:=nn (fun hu=>k362 hu p2 a2 a3 a4 a0 a5 a6)
   let p4:=fun hu=>k365 hu p3 a4 a5 a6
   let p5:=nn (fun hu=>k58 p0 hu p4)
   k163 p3 p5
  have k370:c 23 ≠ 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k317 hu
   let p1:=fun hu=>k232 hu a1
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=fun hu=>k318 hu
   let p5:=nn (fun hu=>k364 hu a0 a1 a2)
   let p6:=fun hu=>k237 hu p5
   let p7:=nn (fun hu=>k30 hu p4 p6)
   let p8:=fun hu=>k233 p7 hu
   let p9:=nn (fun hu=>k31 p8 hu a0)
   let p10:=fun hu=>k239 p9 hu
   let p11:=fun hu=>k363 hu a1 a2
   let p12:=nn (fun hu=>k68 hu p10 p11)
   let p13:=fun hu=>k126 hu p12
   let p14:=fun hu=>k131 hu a1
   let p15:=nn (fun hu=>k9 p13 hu p14)
   let p16:=fun hu=>k121 p15 hu
   let p17:=nn (fun hu=>k35 p3 p16 hu)
   let p18:=fun hu=>k252 p17 hu
   let p19:=fun hu=>k124 p15 hu
   let p20:=fun hu=>k298 p5 hu
   let p21:=nn (fun hu=>k64 hu p19 p20)
   let p22:=fun hu=>k273 hu p21
   let p23:=nn (fun hu=>k336 p18 p22 hu p3)
   let p24:=nn (fun hu=>k41 p22 hu p18)
   let p25:=fun hu=>k271 p24 hu
   let p26:=fun hu=>k329 hu p18 p3
   let p27:=fun hu=>k193 p23 hu
   let p28:=fun hu=>k347 hu p26 p27
   let p29:=fun hu=>k106 hu p12
   let p30:=fun hu=>k111 hu a1
   let p31:=nn (fun hu=>k7 p29 hu p30)
   let p32:=fun hu=>k104 p31 hu
   let p33:=nn (fun hu=>k369 hu p25 p28 p27 p32 a0 a2)
   let p34:=nn (fun hu=>k330 p23 hu p33)
   let p35:=nn (fun hu=>k368 p34 hu p25 p27)
   let p36:=fun hu=>k325 hu
   let p37:=fun hu=>k332 p18 hu p33 p3
   let p38:=nn (fun hu=>k65 hu p36 p37)
   k283 p35 p38
  have k371:c 24 = 2 → c 42 ≠ 0 → c 10 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=nn (fun hu=>k58 a1 hu p0)
   let p2:=fun hu=>k163 hu p1
   let p3:=nn (fun hu=>k15 hu p2 a2)
   let p4:=fun hu=>k153 p3 hu
   let p5:=fun hu=>k243 a0 hu
   let p6:=nn (fun hu=>k47 p4 hu p5)
   let p7:=fun hu=>k256 hu p6
   let p8:=fun hu=>k159 p3 hu
   let p9:=nn (fun hu=>k50 p8 a3 hu)
   let p10:=fun hu=>k259 hu p9
   let p11:=nn (fun hu=>k37 hu p7 p10)
   let p12:=fun hu=>k199 hu p11
   let p13:=fun hu=>k312 hu
   let p14:=fun hu=>k308 hu
   let p15:=fun hu=>k288 p6 hu
   let p16:=nn (fun hu=>k49 p14 p15 hu)
   let p17:=fun hu=>k201 hu p16
   k22 p12 p13 p17
  have k372:c 4 = 0 → c 1 = 1 → c 23 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu
   let p1:=fun hu=>k323 hu
   let p2:=fun hu=>k314 hu
   let p3:=fun hu=>k313 hu
   let p4:=fun hu=>k205 hu a2
   let p5:=nn (fun hu=>k23 hu p3 p4)
   let p6:=fun hu=>k202 p5 hu
   let p7:=fun hu=>k100 a0 hu
   let p8:=fun hu=>k185 hu a2
   let p9:=nn (fun hu=>k18 p7 hu p8)
   let p10:=fun hu=>k181 p9 hu
   let p11:=nn (fun hu=>k27 p6 p10 hu)
   let p12:=fun hu=>k208 hu p11
   let p13:=nn (fun hu=>k24 hu p2 p12)
   let p14:=fun hu=>k210 p13 hu
   let p15:=fun hu=>k187 p9 hu
   let p16:=nn (fun hu=>k61 hu p15 a3)
   let p17:=fun hu=>k175 hu p16
   let p18:=fun hu=>k168 hu p11
   let p19:=nn (fun hu=>k17 p17 hu p18)
   let p20:=fun hu=>k170 p19 hu
   let p21:=nn (fun hu=>k48 p14 p20 hu)
   let p22:=fun hu=>k291 p21 hu
   let p23:=nn (fun hu=>k55 hu p1 p22)
   let p24:=fun hu=>k294 p23 hu
   let p25:=fun hu=>k103 a0 hu
   let p26:=fun hu=>k158 hu p21
   let p27:=fun hu=>k173 p19 hu
   let p28:=fun hu=>k371 hu p24 p26 p27
   let p29:=nn (fun hu=>k32 p25 hu p28)
   let p30:=fun hu=>k245 p29 hu
   let p31:=nn (fun hu=>k58 p24 p30 hu)
   let p32:=fun hu=>k117 hu p31
   let p33:=nn (fun hu=>k8 hu p0 p32)
   let p34:=fun hu=>k118 p33 hu
   let p35:=fun hu=>k248 p29 hu
   let p36:=fun hu=>k76 hu p29
   let p37:=fun hu=>k309 hu
   let p38:=fun hu=>k91 a1 hu
   let p39:=nn (fun hu=>k62 p37 p38 hu)
   let p40:=fun hu=>k81 hu p39
   let p41:=nn (fun hu=>k2 hu p36 p40)
   let p42:=fun hu=>k72 p41 hu
   let p43:=fun hu=>k83 a1 hu
   let p44:=nn (fun hu=>k11 p42 p43 hu)
   let p45:=fun hu=>k137 p44 hu
   k66 p34 p35 p45
  have k373:c 1 = 1 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k309 hu
   let p2:=fun hu=>k91 a0 hu
   let p3:=nn (fun hu=>k62 p1 p2 hu)
   let p4:=fun hu=>k305 p3 hu
   let p5:=nn (fun hu=>k65 hu p0 p4)
   let p6:=fun hu=>k283 hu p5
   let p7:=nn (fun hu=>k370 hu a1 a2)
   let p8:=fun hu=>k304 hu a2
   let p9:=fun hu=>k372 hu a0 p7 p8
   let p10:=fun hu=>k111 hu a1
   let p11:=nn (fun hu=>k7 p9 hu p10)
   let p12:=fun hu=>k107 p11 hu
   let p13:=fun hu=>k363 hu a1 a2
   let p14:=nn (fun hu=>k68 hu p12 p13)
   let p15:=fun hu=>k126 hu p14
   let p16:=fun hu=>k131 hu a1
   let p17:=nn (fun hu=>k9 p15 hu p16)
   let p18:=fun hu=>k124 p17 hu
   let p19:=nn (fun hu=>k359 a0 p6 hu a1)
   let p20:=fun hu=>k298 p19 hu
   let p21:=nn (fun hu=>k64 hu p18 p20)
   let p22:=fun hu=>k273 hu p21
   let p23:=fun hu=>k317 hu
   let p24:=fun hu=>k232 hu a1
   let p25:=nn (fun hu=>k29 hu p23 p24)
   let p26:=fun hu=>k228 p25 hu
   let p27:=fun hu=>k121 p17 hu
   let p28:=nn (fun hu=>k35 p26 p27 hu)
   let p29:=fun hu=>k252 p28 hu
   let p30:=nn (fun hu=>k41 p22 hu p29)
   let p31:=fun hu=>k271 p30 hu
   let p32:=nn (fun hu=>k336 p29 p22 hu p26)
   let p33:=fun hu=>k193 p32 hu
   k368 a0 p6 p31 p33
  have k374:c 27 ≠ 2 → c 13 ≠ 0 → c 0 ≠ 2 → c 24 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k346 hu a4 a2
   let p1:=fun hu=>k347 hu a1 a0
   let p2:=nn (fun hu=>k361 p0 hu a4 p1 a0)
   let p3:=fun hu=>k73 hu p2
   let p4:=nn (fun hu=>k2 hu p3 a2)
   let p5:=fun hu=>k75 p4 hu
   let p6:=fun hu=>k341 a4 a1 a0 hu
   let p7:=fun hu=>k136 p2 hu
   let p8:=nn (fun hu=>k66 p6 p7 hu)
   let p9:=fun hu=>k249 hu p8
   k32 p5 a3 p9
  have k375:c 4 = 1 → c 1 ≠ 1 → c 12 ≠ 2 → c 50 ≠ 2 → c 51 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k317 hu
   let p1:=fun hu=>k232 hu a4
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=fun hu=>k107 a0 hu
   let p5:=nn (fun hu=>k68 hu p4 a3)
   let p6:=fun hu=>k126 hu p5
   let p7:=fun hu=>k131 hu a4
   let p8:=nn (fun hu=>k9 p6 hu p7)
   let p9:=fun hu=>k121 p8 hu
   let p10:=nn (fun hu=>k35 p3 p9 hu)
   let p11:=fun hu=>k252 p10 hu
   let p12:=fun hu=>k329 hu p11 p3
   let p13:=fun hu=>k308 hu
   let p14:=fun hu=>k101 a0 hu
   let p15:=nn (fun hu=>k18 hu p14 a2)
   let p16:=fun hu=>k186 p15 hu
   let p17:=nn (fun hu=>k61 p16 hu a5)
   let p18:=fun hu=>k292 hu p17
   let p19:=nn (fun hu=>k49 p13 p18 hu)
   let p20:=fun hu=>k79 hu p19
   let p21:=fun hu=>k104 a0 hu
   let p22:=nn (fun hu=>k374 hu p12 p20 p21 a1)
   let p23:=fun hu=>k87 hu p22
   let p24:=nn (fun hu=>k4 hu a1 p23)
   let p25:=fun hu=>k88 p24 hu
   let p26:=fun hu=>k193 hu p22
   let p27:=fun hu=>k338 hu p26 a4
   let p28:=fun hu=>k124 p8 hu
   let p29:=nn (fun hu=>k64 p27 p28 hu)
   let p30:=fun hu=>k298 hu p29
   k339 p22 p25 p30 a4
  have k376:c 27 = 2 → c 8 ≠ 0 → c 7 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k87 hu a0
   let p1:=nn (fun hu=>k4 hu a3 p0)
   let p2:=fun hu=>k82 p1 hu
   let p3:=fun hu=>k140 hu a0
   let p4:=nn (fun hu=>k12 a1 hu p3)
   let p5:=fun hu=>k133 hu p4
   k11 p2 p5 a2
  have k377:c 1 = 0 → c 27 ≠ 2 → c 8 ≠ 0 → c 39 ≠ 2 → c 30 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k319 hu
   let p1:=fun hu=>k82 a0 hu
   let p2:=fun hu=>k328 hu a1 a5 p1
   let p3:=nn (fun hu=>k12 a2 p2 hu)
   let p4:=fun hu=>k142 p3 hu
   let p5:=nn (fun hu=>k39 hu p0 p4)
   let p6:=fun hu=>k194 hu p5
   let p7:=fun hu=>k85 a0 hu
   let p8:=nn (fun hu=>k38 p7 hu a1)
   let p9:=fun hu=>k192 hu p8
   let p10:=nn (fun hu=>k20 p6 p9 hu)
   let p11:=fun hu=>k262 p8 hu
   let p12:=nn (fun hu=>k51 hu p11 a3)
   let p13:=fun hu=>k270 hu p12
   let p14:=nn (fun hu=>k41 p13 a4 hu)
   k198 p10 p14
  have k378:c 51 = 2 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k310 hu
   let p1:=fun hu=>k316 hu
   let p2:=fun hu=>k318 hu
   let p3:=nn (fun hu=>k370 hu a0 a1)
   let p4:=fun hu=>k234 hu p3
   let p5:=nn (fun hu=>k30 hu p2 p4)
   let p6:=fun hu=>k236 p5 hu
   let p7:=fun hu=>k373 hu a0 a1
   let p8:=fun hu=>k185 hu p3
   let p9:=fun hu=>k363 hu a0 a1
   let p10:=fun hu=>k304 hu a1
   let p11:=fun hu=>k375 hu p7 p8 p9 a0 p10
   let p12:=fun hu=>k111 hu a0
   let p13:=nn (fun hu=>k7 hu p11 p12)
   let p14:=fun hu=>k106 p13 hu
   let p15:=nn (fun hu=>k68 p14 hu p9)
   let p16:=fun hu=>k300 hu p15
   let p17:=nn (fun hu=>k56 p6 p16 hu)
   let p18:=fun hu=>k217 hu p17
   let p19:=nn (fun hu=>k26 hu p1 p18)
   let p20:=fun hu=>k145 hu p19
   let p21:=fun hu=>k127 hu p15
   let p22:=fun hu=>k131 hu a0
   let p23:=nn (fun hu=>k9 hu p21 p22)
   let p24:=fun hu=>k123 p23 hu
   let p25:=fun hu=>k298 p17 hu
   let p26:=nn (fun hu=>k64 p24 hu p25)
   let p27:=fun hu=>k151 hu p26
   let p28:=nn (fun hu=>k13 p20 p27 hu)
   let p29:=fun hu=>k96 hu p28
   let p30:=nn (fun hu=>k6 hu p0 p29)
   let p31:=fun hu=>k97 p30 hu
   let p32:=fun hu=>k321 hu
   let p33:=fun hu=>k311 hu
   let p34:=fun hu=>k323 hu
   let p35:=fun hu=>k314 hu
   let p36:=fun hu=>k313 hu
   let p37:=fun hu=>k205 hu p3
   let p38:=nn (fun hu=>k23 hu p36 p37)
   let p39:=fun hu=>k202 p38 hu
   let p40:=fun hu=>k100 p13 hu
   let p41:=nn (fun hu=>k18 p40 hu p8)
   let p42:=fun hu=>k181 p41 hu
   let p43:=nn (fun hu=>k27 p39 p42 hu)
   let p44:=fun hu=>k208 hu p43
   let p45:=nn (fun hu=>k24 hu p35 p44)
   let p46:=fun hu=>k210 p45 hu
   let p47:=fun hu=>k187 p41 hu
   let p48:=nn (fun hu=>k61 hu p47 p10)
   let p49:=fun hu=>k175 hu p48
   let p50:=fun hu=>k168 hu p43
   let p51:=nn (fun hu=>k17 p49 hu p50)
   let p52:=fun hu=>k170 p51 hu
   let p53:=nn (fun hu=>k48 p46 p52 hu)
   let p54:=fun hu=>k291 p53 hu
   let p55:=nn (fun hu=>k55 hu p34 p54)
   let p56:=fun hu=>k294 p55 hu
   let p57:=fun hu=>k103 p13 hu
   let p58:=fun hu=>k158 hu p53
   let p59:=fun hu=>k173 p51 hu
   let p60:=fun hu=>k371 hu p56 p58 p59
   let p61:=nn (fun hu=>k32 p57 hu p60)
   let p62:=fun hu=>k245 p61 hu
   let p63:=nn (fun hu=>k58 p56 p62 hu)
   let p64:=fun hu=>k117 hu p63
   let p65:=nn (fun hu=>k8 hu p33 p64)
   let p66:=fun hu=>k118 p65 hu
   let p67:=fun hu=>k248 p61 hu
   let p68:=nn (fun hu=>k66 p66 p67 hu)
   let p69:=fun hu=>k278 hu p68
   let p70:=nn (fun hu=>k43 hu p32 p69)
   let p71:=fun hu=>k143 hu p70
   let p72:=fun hu=>k137 hu p68
   let p73:=fun hu=>k376 hu p71 p72 p7
   let p74:=fun hu=>k149 p28 hu
   let p75:=fun hu=>k274 hu p26
   let p76:=fun hu=>k377 hu p73 p71 p74 p75 p7
   let p77:=nn (fun hu=>k4 p76 p7 hu)
   let p78:=fun hu=>k90 p77 hu
   let p79:=nn (fun hu=>k45 p31 hu p78)
   let p80:=fun hu=>k281 p79 hu
   let p81:=nn (fun hu=>k51 hu p80 p74)
   let p82:=fun hu=>k261 hu p81
   let p83:=nn (fun hu=>k38 p82 hu p73)
   let p84:=fun hu=>k192 hu p83
   let p85:=fun hu=>k270 hu p81
   let p86:=nn (fun hu=>k41 p85 p75 hu)
   let p87:=fun hu=>k198 hu p86
   let p88:=nn (fun hu=>k20 hu p84 p87)
   let p89:=fun hu=>k194 p88 hu
   let p90:=fun hu=>k319 hu
   let p91:=fun hu=>k139 hu p83
   let p92:=nn (fun hu=>k12 p71 p91 hu)
   let p93:=fun hu=>k142 p92 hu
   k39 p89 p90 p93
  have k379:c 30 = 2 → c 8 = 2 → c 33 ≠ 2 → c 27 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k319 hu
   let p1:=fun hu=>k142 a1 hu
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k194 hu p2
   let p4:=fun hu=>k198 hu a0
   let p5:=nn (fun hu=>k20 p3 hu p4)
   let p6:=fun hu=>k192 p5 hu
   let p7:=nn (fun hu=>k38 hu p6 a3)
   let p8:=fun hu=>k261 p7 hu
   let p9:=fun hu=>k272 a0 hu
   let p10:=nn (fun hu=>k51 p8 hu p9)
   let p11:=fun hu=>k148 hu p10
   let p12:=fun hu=>k281 hu p10
   let p13:=nn (fun hu=>k45 hu p12 a2)
   let p14:=fun hu=>k97 hu p13
   let p15:=fun hu=>k310 hu
   let p16:=nn (fun hu=>k6 p14 p15 hu)
   let p17:=fun hu=>k96 p16 hu
   let p18:=nn (fun hu=>k13 hu p11 p17)
   let p19:=fun hu=>k150 p18 hu
   let p20:=fun hu=>k275 a0 hu
   let p21:=nn (fun hu=>k64 p19 hu p20)
   let p22:=fun hu=>k297 hu p21
   let p23:=fun hu=>k145 p18 hu
   let p24:=fun hu=>k316 hu
   let p25:=nn (fun hu=>k26 p23 p24 hu)
   let p26:=fun hu=>k217 p25 hu
   let p27:=nn (fun hu=>k56 hu p22 p26)
   let p28:=fun hu=>k236 hu p27
   let p29:=fun hu=>k318 hu
   let p30:=fun hu=>k320 hu
   let p31:=fun hu=>k269 hu a4
   let p32:=nn (fun hu=>k40 hu p30 p31)
   let p33:=fun hu=>k266 p32 hu
   let p34:=fun hu=>k378 hu a4
   let p35:=nn (fun hu=>k70 p33 hu p34)
   let p36:=fun hu=>k110 hu p35
   let p37:=fun hu=>k114 hu a4
   let p38:=nn (fun hu=>k7 hu p36 p37)
   let p39:=fun hu=>k103 p38 hu
   let p40:=fun hu=>k321 hu
   let p41:=fun hu=>k144 a1 hu
   let p42:=nn (fun hu=>k43 hu p40 p41)
   let p43:=fun hu=>k277 p42 hu
   let p44:=fun hu=>k354 hu p13 p43
   let p45:=nn (fun hu=>k32 p39 hu p44)
   let p46:=fun hu=>k311 hu
   let p47:=fun hu=>k248 p45 hu
   let p48:=nn (fun hu=>k66 p43 p47 hu)
   let p49:=fun hu=>k119 hu p48
   let p50:=nn (fun hu=>k8 hu p46 p49)
   let p51:=fun hu=>k116 p50 hu
   let p52:=nn (fun hu=>k357 p45 p51 hu a4)
   let p53:=fun hu=>k234 hu p52
   k30 p28 p29 p53
  have k380:c 33 = 0 → c 46 = 1 → c 48 ≠ 0 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu
   let p1:=fun hu=>k320 hu
   let p2:=fun hu=>k269 hu a3
   let p3:=nn (fun hu=>k40 hu p1 p2)
   let p4:=fun hu=>k266 p3 hu
   let p5:=fun hu=>k378 hu a3
   let p6:=nn (fun hu=>k70 p4 hu p5)
   let p7:=fun hu=>k110 hu p6
   let p8:=fun hu=>k114 hu a3
   let p9:=nn (fun hu=>k7 hu p7 p8)
   let p10:=fun hu=>k103 p9 hu
   let p11:=fun hu=>k354 hu a0 a2
   let p12:=nn (fun hu=>k32 p10 hu p11)
   let p13:=fun hu=>k248 p12 hu
   let p14:=nn (fun hu=>k66 a2 p13 hu)
   let p15:=fun hu=>k119 hu p14
   let p16:=nn (fun hu=>k8 hu p0 p15)
   let p17:=fun hu=>k297 hu a1
   let p18:=fun hu=>k151 hu a1
   let p19:=fun hu=>k97 hu a0
   let p20:=fun hu=>k310 hu
   let p21:=nn (fun hu=>k6 p19 p20 hu)
   let p22:=fun hu=>k96 p21 hu
   let p23:=nn (fun hu=>k13 hu p18 p22)
   let p24:=fun hu=>k145 p23 hu
   let p25:=fun hu=>k316 hu
   let p26:=nn (fun hu=>k26 p24 p25 hu)
   let p27:=fun hu=>k217 p26 hu
   let p28:=nn (fun hu=>k56 hu p17 p27)
   let p29:=fun hu=>k236 hu p28
   let p30:=fun hu=>k318 hu
   let p31:=nn (fun hu=>k30 p29 p30 hu)
   let p32:=fun hu=>k234 p31 hu
   let p33:=nn (fun hu=>k357 p12 hu p32 a3)
   k116 p16 p33
  have k381:c 23 ≠ 2 → c 39 ≠ 1 → c 8 ≠ 0 → c 27 ≠ 2 → c 52 = 2 → c 48 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k369 a5 a1 a2 a3 hu a0 a4)
   let p1:=nn (fun hu=>k357 p0 hu a0 a4)
   let p2:=fun hu=>k116 hu p1
   let p3:=fun hu=>k311 hu
   let p4:=fun hu=>k248 p0 hu
   let p5:=nn (fun hu=>k66 a5 p4 hu)
   let p6:=fun hu=>k119 hu p5
   k8 p2 p3 p6
  have k382:c 46 = 1 → c 39 ≠ 0 → c 48 ≠ 0 → c 8 ≠ 0 → c 33 ≠ 2 → c 27 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k151 hu a0
   let p1:=fun hu=>k380 hu a0 a2 a6
   let p2:=nn (fun hu=>k45 p1 hu a4)
   let p3:=fun hu=>k281 p2 hu
   let p4:=nn (fun hu=>k51 a1 p3 hu)
   let p5:=fun hu=>k149 hu p4
   let p6:=nn (fun hu=>k13 hu p0 p5)
   let p7:=fun hu=>k145 p6 hu
   let p8:=fun hu=>k316 hu
   let p9:=nn (fun hu=>k26 p7 p8 hu)
   let p10:=fun hu=>k318 hu
   let p11:=nn (fun hu=>k381 hu p3 a3 a5 a6 a2)
   let p12:=fun hu=>k234 hu p11
   let p13:=nn (fun hu=>k30 hu p10 p12)
   let p14:=fun hu=>k236 p13 hu
   let p15:=fun hu=>k297 hu a0
   let p16:=nn (fun hu=>k56 p14 p15 hu)
   k217 p9 p16
  have k383:c 23 ≠ 2 → c 9 ≠ 2 → c 39 ≠ 0 → c 48 ≠ 0 → c 8 ≠ 0 → c 27 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k381 a0 hu a4 a5 a6 a3)
   let p1:=fun hu=>k54 p0 hu
   let p2:=nn (fun hu=>k340 p1 a2 a1 hu)
   let p3:=nn (fun hu=>k358 p2 hu a3 a0 a6)
   let p4:=fun hu=>k244 hu p3
   let p5:=fun hu=>k354 hu p2 a3
   let p6:=nn (fun hu=>k32 p4 hu p5)
   let p7:=fun hu=>k248 p6 hu
   let p8:=fun hu=>k116 hu p3
   let p9:=fun hu=>k311 hu
   let p10:=nn (fun hu=>k8 p8 p9 hu)
   let p11:=fun hu=>k119 p10 hu
   k66 a3 p7 p11
  have k384:c 13 = 1 → c 8 = 2 → c 8 ≠ 0 → c 33 ≠ 2 → c 27 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k318 hu
   let p1:=fun hu=>k197 a0 hu
   let p2:=fun hu=>k379 hu a1 a3 a4 a5
   let p3:=nn (fun hu=>k41 hu p1 p2)
   let p4:=fun hu=>k273 p3 hu
   let p5:=fun hu=>k192 a0 hu
   let p6:=nn (fun hu=>k38 hu p5 a4)
   let p7:=fun hu=>k261 p6 hu
   let p8:=fun hu=>k321 hu
   let p9:=fun hu=>k144 a1 hu
   let p10:=nn (fun hu=>k43 hu p8 p9)
   let p11:=fun hu=>k277 p10 hu
   let p12:=fun hu=>k382 hu p7 p11 a2 a3 a4 a5
   let p13:=nn (fun hu=>k64 p4 p12 hu)
   let p14:=fun hu=>k152 hu p13
   let p15:=nn (fun hu=>k383 hu p14 p7 p11 a2 a4 a5)
   let p16:=fun hu=>k234 hu p15
   let p17:=nn (fun hu=>k30 hu p0 p16)
   let p18:=fun hu=>k236 p17 hu
   let p19:=fun hu=>k320 hu
   let p20:=fun hu=>k269 hu a5
   let p21:=nn (fun hu=>k40 hu p19 p20)
   let p22:=fun hu=>k266 p21 hu
   let p23:=fun hu=>k378 hu a5
   let p24:=nn (fun hu=>k70 p22 hu p23)
   let p25:=fun hu=>k110 hu p24
   let p26:=fun hu=>k114 hu a5
   let p27:=nn (fun hu=>k7 hu p25 p26)
   let p28:=fun hu=>k106 p27 hu
   let p29:=fun hu=>k240 p15 hu
   let p30:=nn (fun hu=>k68 p28 hu p29)
   let p31:=fun hu=>k300 hu p30
   let p32:=fun hu=>k298 hu p13
   k56 p18 p31 p32
  have k385:c 46 = 0 → c 25 ≠ 0 → c 30 ≠ 2 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 hu a0
   let p1:=nn (fun hu=>k41 p0 hu a2)
   let p2:=fun hu=>k251 hu p1
   let p3:=fun hu=>k123 hu a0
   let p4:=nn (fun hu=>k9 p3 a3 hu)
   let p5:=fun hu=>k122 p4 hu
   k35 a1 p2 p5
  have k386:c 46 = 1 → c 8 = 2 → c 8 ≠ 0 → c 33 ≠ 2 → c 27 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k274 hu a0
   let p1:=fun hu=>k379 hu a1 a3 a4 a5
   let p2:=nn (fun hu=>k41 hu p0 p1)
   let p3:=fun hu=>k270 p2 hu
   let p4:=fun hu=>k321 hu
   let p5:=fun hu=>k144 a1 hu
   let p6:=nn (fun hu=>k43 hu p4 p5)
   let p7:=fun hu=>k277 p6 hu
   k382 a0 p3 p7 a2 a3 a4 a5
  have k387:c 23 = 2 → c 41 ≠ 2 → c 50 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k318 hu
   let p1:=fun hu=>k234 hu a0
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k236 p2 hu
   let p4:=fun hu=>k240 a0 hu
   let p5:=nn (fun hu=>k68 a2 hu p4)
   let p6:=fun hu=>k300 hu p5
   k56 p3 p6 a1
  have k388:c 8 = 2 → c 8 ≠ 0 → c 33 ≠ 2 → c 27 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k315 hu
   let p1:=fun hu=>k319 hu
   let p2:=fun hu=>k142 a0 hu
   let p3:=nn (fun hu=>k39 hu p1 p2)
   let p4:=fun hu=>k194 hu p3
   let p5:=fun hu=>k384 hu a0 a1 a2 a3 a4
   let p6:=nn (fun hu=>k20 p4 p5 hu)
   let p7:=fun hu=>k190 p6 hu
   let p8:=nn (fun hu=>k25 hu p0 p7)
   let p9:=fun hu=>k212 p8 hu
   let p10:=fun hu=>k379 hu a0 a2 a3 a4
   let p11:=fun hu=>k320 hu
   let p12:=fun hu=>k269 hu a4
   let p13:=nn (fun hu=>k40 hu p11 p12)
   let p14:=fun hu=>k266 p13 hu
   let p15:=fun hu=>k378 hu a4
   let p16:=nn (fun hu=>k70 p14 hu p15)
   let p17:=fun hu=>k130 hu p16
   let p18:=fun hu=>k385 hu p9 p10 p17
   let p19:=fun hu=>k386 hu a0 a1 a2 a3 a4
   let p20:=nn (fun hu=>k64 p18 p19 hu)
   let p21:=fun hu=>k298 hu p20
   let p22:=fun hu=>k110 hu p16
   let p23:=fun hu=>k114 hu a4
   let p24:=nn (fun hu=>k7 hu p22 p23)
   let p25:=fun hu=>k106 p24 hu
   let p26:=fun hu=>k387 hu p21 p25
   let p27:=fun hu=>k152 hu p20
   let p28:=fun hu=>k321 hu
   let p29:=fun hu=>k144 a0 hu
   let p30:=nn (fun hu=>k43 hu p28 p29)
   let p31:=fun hu=>k277 p30 hu
   let p32:=nn (fun hu=>k383 p26 p27 hu p31 a1 a3 a4)
   let p33:=nn (fun hu=>k381 p26 hu a1 a3 a4 p31)
   k52 p32 p33
  have k389:c 30 ≠ 2 → c 46 = 0 → c 13 ≠ 0 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 hu a1
   let p1:=nn (fun hu=>k41 p0 hu a0)
   let p2:=fun hu=>k197 hu p1
   let p3:=nn (fun hu=>k20 a2 p2 hu)
   let p4:=nn (fun hu=>k385 a1 hu a0 a3)
   let p5:=fun hu=>k212 hu p4
   let p6:=fun hu=>k315 hu
   let p7:=nn (fun hu=>k25 p5 p6 hu)
   k190 p3 p7
  have k390:c 8 ≠ 0 → c 33 ≠ 2 → c 27 ≠ 2 → c 1 ≠ 1 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k388 hu a0 a1 a2 a4
   let p1:=nn (fun hu=>k12 a0 hu p0)
   let p2:=fun hu=>k139 p1 hu
   let p3:=nn (fun hu=>k38 hu p2 a2)
   let p4:=fun hu=>k261 p3 hu
   let p5:=fun hu=>k331 a2 p2 a3 hu
   let p6:=fun hu=>k382 hu p4 p5 a0 a1 a2 a4
   let p7:=fun hu=>k320 hu
   let p8:=fun hu=>k269 hu a4
   let p9:=nn (fun hu=>k40 hu p7 p8)
   let p10:=fun hu=>k266 p9 hu
   let p11:=fun hu=>k378 hu a4
   let p12:=nn (fun hu=>k70 p10 hu p11)
   let p13:=fun hu=>k110 hu p12
   let p14:=fun hu=>k114 hu a4
   let p15:=nn (fun hu=>k7 hu p13 p14)
   let p16:=fun hu=>k103 p15 hu
   let p17:=nn (fun hu=>k328 p1 a2 a3 hu)
   let p18:=nn (fun hu=>k346 p17 a3 hu)
   let p19:=fun hu=>k77 p18 hu
   let p20:=nn (fun hu=>k32 p16 hu p19)
   let p21:=fun hu=>k311 hu
   let p22:=fun hu=>k248 p20 hu
   let p23:=nn (fun hu=>k66 p5 p22 hu)
   let p24:=fun hu=>k119 hu p23
   let p25:=nn (fun hu=>k8 hu p21 p24)
   let p26:=fun hu=>k116 p25 hu
   let p27:=nn (fun hu=>k357 p20 p26 hu a4)
   let p28:=fun hu=>k106 p15 hu
   let p29:=nn (fun hu=>k387 p27 hu p28)
   let p30:=fun hu=>k298 p29 hu
   let p31:=nn (fun hu=>k64 hu p6 p30)
   let p32:=fun hu=>k191 hu p3
   let p33:=fun hu=>k130 hu p12
   let p34:=nn (fun hu=>k389 hu p31 p32 p33)
   let p35:=fun hu=>k272 p34 hu
   let p36:=nn (fun hu=>k51 p4 hu p35)
   let p37:=fun hu=>k281 hu p36
   let p38:=nn (fun hu=>k45 hu p37 a1)
   let p39:=fun hu=>k97 hu p38
   let p40:=fun hu=>k310 hu
   let p41:=fun hu=>k316 hu
   let p42:=fun hu=>k217 hu p29
   let p43:=nn (fun hu=>k26 hu p41 p42)
   let p44:=fun hu=>k145 hu p43
   let p45:=fun hu=>k148 hu p36
   let p46:=nn (fun hu=>k13 p44 p45 hu)
   let p47:=fun hu=>k96 hu p46
   k6 p39 p40 p47
  have k391:c 23 = 2 → c 42 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k320 hu
   let p1:=fun hu=>k269 hu a2
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k266 p2 hu
   let p4:=fun hu=>k378 hu a2
   let p5:=nn (fun hu=>k70 p3 hu p4)
   let p6:=fun hu=>k110 hu p5
   let p7:=fun hu=>k114 hu a2
   let p8:=nn (fun hu=>k7 hu p6 p7)
   let p9:=fun hu=>k103 p8 hu
   let p10:=fun hu=>k323 hu
   let p11:=fun hu=>k314 hu
   let p12:=fun hu=>k313 hu
   let p13:=fun hu=>k205 hu a0
   let p14:=nn (fun hu=>k23 hu p12 p13)
   let p15:=fun hu=>k202 p14 hu
   let p16:=fun hu=>k100 p8 hu
   let p17:=fun hu=>k185 hu a0
   let p18:=nn (fun hu=>k18 p16 hu p17)
   let p19:=fun hu=>k181 p18 hu
   let p20:=nn (fun hu=>k27 p15 p19 hu)
   let p21:=fun hu=>k208 hu p20
   let p22:=nn (fun hu=>k24 hu p11 p21)
   let p23:=fun hu=>k210 p22 hu
   let p24:=fun hu=>k187 p18 hu
   let p25:=fun hu=>k304 hu a2
   let p26:=nn (fun hu=>k61 hu p24 p25)
   let p27:=fun hu=>k175 hu p26
   let p28:=fun hu=>k168 hu p20
   let p29:=nn (fun hu=>k17 p27 hu p28)
   let p30:=fun hu=>k170 p29 hu
   let p31:=nn (fun hu=>k48 p23 p30 hu)
   let p32:=fun hu=>k291 p31 hu
   let p33:=nn (fun hu=>k55 hu p10 p32)
   let p34:=fun hu=>k294 p33 hu
   let p35:=fun hu=>k158 hu p31
   let p36:=fun hu=>k173 p29 hu
   let p37:=fun hu=>k371 hu p34 p35 p36
   let p38:=nn (fun hu=>k32 p9 hu p37)
   let p39:=nn (fun hu=>k58 p34 hu a1)
   k245 p38 p39
  have k392:c 46 = 0 → c 41 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k320 hu
   let p1:=fun hu=>k269 hu a2
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k266 p2 hu
   let p4:=fun hu=>k378 hu a2
   let p5:=nn (fun hu=>k70 p3 hu p4)
   let p6:=fun hu=>k110 hu p5
   let p7:=fun hu=>k114 hu a2
   let p8:=nn (fun hu=>k7 hu p6 p7)
   let p9:=fun hu=>k106 p8 hu
   let p10:=fun hu=>k296 hu a0
   let p11:=nn (fun hu=>k56 p10 hu a1)
   let p12:=fun hu=>k300 p11 hu
   let p13:=fun hu=>k123 hu a0
   let p14:=fun hu=>k130 hu p5
   let p15:=nn (fun hu=>k9 p13 p14 hu)
   let p16:=fun hu=>k128 p15 hu
   k68 p9 p12 p16
  have k393:c 41 ≠ 2 → c 46 ≠ 2 → c 39 ≠ 1 → c 30 ≠ 0 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k392 hu a0 a4
   let p1:=nn (fun hu=>k64 p0 hu a1)
   let p2:=nn (fun hu=>k337 p1 hu a0)
   let p3:=fun hu=>k147 p2 hu
   let p4:=fun hu=>k274 hu p1
   let p5:=nn (fun hu=>k41 a3 p4 hu)
   let p6:=fun hu=>k272 p5 hu
   k51 p3 a2 p6
  have k394:c 41 = 2 → c 23 ≠ 2 → c 50 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k318 hu
   let p1:=fun hu=>k237 hu a0
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k233 p2 hu
   let p4:=fun hu=>k301 a0 hu
   let p5:=nn (fun hu=>k68 a2 hu p4)
   let p6:=fun hu=>k239 hu p5
   k31 p3 p6 a1
  have k395:c 1 = 2 → c 27 ≠ 2 → c 1 ≠ 1 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k320 hu
   let p1:=fun hu=>k269 hu a3
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k266 p2 hu
   let p4:=fun hu=>k378 hu a3
   let p5:=nn (fun hu=>k70 p3 hu p4)
   let p6:=fun hu=>k130 hu p5
   let p7:=fun hu=>k90 a0 hu
   let p8:=nn (fun hu=>k390 hu p7 a1 a2 a3)
   let p9:=fun hu=>k132 hu p8
   let p10:=fun hu=>k84 a0 hu
   let p11:=nn (fun hu=>k11 p9 hu p10)
   let p12:=fun hu=>k136 p11 hu
   let p13:=fun hu=>k143 p8 hu
   let p14:=fun hu=>k321 hu
   let p15:=nn (fun hu=>k43 p13 p14 hu)
   let p16:=fun hu=>k278 p15 hu
   let p17:=nn (fun hu=>k66 hu p12 p16)
   let p18:=fun hu=>k118 hu p17
   let p19:=fun hu=>k311 hu
   let p20:=nn (fun hu=>k8 p18 p19 hu)
   let p21:=fun hu=>k117 p20 hu
   let p22:=fun hu=>k391 hu p21 a3
   let p23:=fun hu=>k110 hu p5
   let p24:=fun hu=>k114 hu a3
   let p25:=nn (fun hu=>k7 hu p23 p24)
   let p26:=fun hu=>k106 p25 hu
   let p27:=fun hu=>k394 hu p22 p26
   let p28:=fun hu=>k138 p8 hu
   let p29:=nn (fun hu=>k38 p28 hu a1)
   let p30:=fun hu=>k262 p29 hu
   let p31:=nn (fun hu=>k347 p8 hu a1)
   let p32:=fun hu=>k196 p31 hu
   let p33:=nn (fun hu=>k393 p27 hu p30 p32 a3)
   let p34:=fun hu=>k125 hu p33
   let p35:=nn (fun hu=>k9 hu p6 p34)
   let p36:=fun hu=>k275 hu p33
   let p37:=nn (fun hu=>k329 p31 p36 hu)
   k120 p35 p37
  have k396:c 46 = 2 → c 39 ≠ 1 → c 33 ≠ 0 → c 27 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k275 hu a0
   let p1:=fun hu=>k320 hu
   let p2:=fun hu=>k269 hu a4
   let p3:=nn (fun hu=>k40 hu p1 p2)
   let p4:=fun hu=>k266 p3 hu
   let p5:=fun hu=>k378 hu a4
   let p6:=nn (fun hu=>k70 p4 hu p5)
   let p7:=fun hu=>k130 hu p6
   let p8:=fun hu=>k125 hu a0
   let p9:=nn (fun hu=>k9 hu p7 p8)
   let p10:=fun hu=>k120 p9 hu
   let p11:=fun hu=>k329 hu p0 p10
   let p12:=fun hu=>k347 hu p11 a3
   let p13:=fun hu=>k368 hu a2 a1 a3
   let p14:=fun hu=>k341 p13 p11 a3 hu
   let p15:=nn (fun hu=>k381 hu a1 p12 a3 a4 p14)
   let p16:=fun hu=>k298 hu a0
   let p17:=fun hu=>k110 hu p6
   let p18:=fun hu=>k114 hu a4
   let p19:=nn (fun hu=>k7 hu p17 p18)
   let p20:=fun hu=>k106 p19 hu
   k387 p15 p16 p20
  have k397:c 41 ≠ 2 → c 27 ≠ 2 → c 1 ≠ 1 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k320 hu
   let p1:=fun hu=>k269 hu a3
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k266 p2 hu
   let p4:=fun hu=>k378 hu a3
   let p5:=nn (fun hu=>k70 p3 hu p4)
   let p6:=fun hu=>k110 hu p5
   let p7:=fun hu=>k114 hu a3
   let p8:=nn (fun hu=>k7 hu p6 p7)
   let p9:=fun hu=>k106 p8 hu
   let p10:=fun hu=>k387 hu a0 p9
   let p11:=fun hu=>k395 hu a1 a2 a3
   let p12:=nn (fun hu=>k4 hu a2 p11)
   let p13:=fun hu=>k85 p12 hu
   let p14:=nn (fun hu=>k38 p13 hu a1)
   let p15:=fun hu=>k262 p14 hu
   let p16:=fun hu=>k88 p12 hu
   let p17:=fun hu=>k396 hu p15 p16 a1 a3
   let p18:=nn (fun hu=>k393 a0 p17 p15 hu a3)
   let p19:=fun hu=>k196 hu p18
   let p20:=fun hu=>k347 hu p19 a1
   let p21:=fun hu=>k341 a2 p19 a1 hu
   k381 p10 p15 p20 a1 a3 p21
  have k398:c 27 ≠ 2 → c 1 ≠ 1 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k395 hu a0 a1 a2
   let p1:=nn (fun hu=>k4 hu a1 p0)
   let p2:=fun hu=>k321 hu
   let p3:=fun hu=>k311 hu
   let p4:=nn (fun hu=>k397 hu a0 a1 a2)
   let p5:=fun hu=>k320 hu
   let p6:=fun hu=>k269 hu a2
   let p7:=nn (fun hu=>k40 hu p5 p6)
   let p8:=fun hu=>k266 p7 hu
   let p9:=fun hu=>k378 hu a2
   let p10:=nn (fun hu=>k70 p8 hu p9)
   let p11:=fun hu=>k110 hu p10
   let p12:=fun hu=>k114 hu a2
   let p13:=nn (fun hu=>k7 hu p11 p12)
   let p14:=fun hu=>k106 p13 hu
   let p15:=nn (fun hu=>k394 p4 hu p14)
   let p16:=nn (fun hu=>k391 p15 hu a2)
   let p17:=fun hu=>k117 hu p16
   let p18:=nn (fun hu=>k8 hu p3 p17)
   let p19:=fun hu=>k118 p18 hu
   let p20:=fun hu=>k103 p13 hu
   let p21:=fun hu=>k246 hu p16
   let p22:=nn (fun hu=>k32 p20 hu p21)
   let p23:=fun hu=>k248 p22 hu
   let p24:=nn (fun hu=>k66 p19 p23 hu)
   let p25:=fun hu=>k278 hu p24
   let p26:=nn (fun hu=>k43 hu p2 p25)
   let p27:=fun hu=>k143 hu p26
   let p28:=nn (fun hu=>k390 p27 hu a0 a1 a2)
   let p29:=fun hu=>k282 p28 hu
   let p30:=nn (fun hu=>k377 p1 a0 p27 p29 hu a1)
   let p31:=fun hu=>k42 p30 hu
   let p32:=fun hu=>k319 hu
   let p33:=fun hu=>k82 p1 hu
   let p34:=fun hu=>k328 hu a0 a1 p33
   let p35:=nn (fun hu=>k12 p27 p34 hu)
   let p36:=fun hu=>k142 p35 hu
   let p37:=nn (fun hu=>k39 hu p32 p36)
   let p38:=fun hu=>k194 hu p37
   let p39:=fun hu=>k130 hu p10
   let p40:=fun hu=>k389 p31 hu p38 p39
   let p41:=fun hu=>k274 p30 hu
   let p42:=fun hu=>k298 p4 hu
   k64 p40 p41 p42
  have k399:c 48 = 2 → c 27 = 2 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k137 hu a0
   let p1:=nn (fun hu=>k376 a1 hu p0 a2)
   let p2:=fun hu=>k321 hu
   let p3:=fun hu=>k278 hu a0
   let p4:=nn (fun hu=>k43 hu p2 p3)
   k143 p1 p4
  have k400:c 41 ≠ 2 → c 46 ≠ 2 → c 9 ≠ 0 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k392 hu a0 a3
   let p1:=fun hu=>k337 hu a2 a0
   k64 p0 p1 a1
  have k401:c 42 = 2 → c 48 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k311 hu
   let p1:=fun hu=>k117 hu a0
   let p2:=nn (fun hu=>k8 hu p0 p1)
   let p3:=fun hu=>k118 p2 hu
   let p4:=fun hu=>k246 hu a0
   let p5:=nn (fun hu=>k32 a2 hu p4)
   let p6:=fun hu=>k248 p5 hu
   k66 p3 p6 a1
  have k402:c 1 ≠ 1 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k398 hu a0 a1)
   let p1:=fun hu=>k399 hu p0 a0
   let p2:=fun hu=>k320 hu
   let p3:=fun hu=>k269 hu a1
   let p4:=nn (fun hu=>k40 hu p2 p3)
   let p5:=fun hu=>k266 p4 hu
   let p6:=fun hu=>k378 hu a1
   let p7:=nn (fun hu=>k70 p5 hu p6)
   let p8:=fun hu=>k110 hu p7
   let p9:=fun hu=>k114 hu a1
   let p10:=nn (fun hu=>k7 hu p8 p9)
   let p11:=fun hu=>k103 p10 hu
   let p12:=fun hu=>k401 hu p1 p11
   let p13:=fun hu=>k391 hu p12 a1
   let p14:=fun hu=>k106 p10 hu
   let p15:=fun hu=>k394 hu p13 p14
   let p16:=fun hu=>k263 p0 hu
   let p17:=fun hu=>k87 hu p0
   let p18:=nn (fun hu=>k4 hu a0 p17)
   let p19:=fun hu=>k88 p18 hu
   let p20:=fun hu=>k334 hu p16 p19
   let p21:=nn (fun hu=>k400 p15 hu p20 a1)
   let p22:=fun hu=>k275 hu p21
   let p23:=fun hu=>k152 hu p21
   let p24:=nn (fun hu=>k340 p16 hu p23 p19)
   let p25:=fun hu=>k270 hu p24
   let p26:=fun hu=>k193 hu p0
   let p27:=fun hu=>k130 hu p7
   let p28:=fun hu=>k125 hu p21
   let p29:=nn (fun hu=>k9 hu p27 p28)
   let p30:=fun hu=>k120 p29 hu
   k336 p22 p25 p26 p30
  have k403:c 52 = 2 → False :=fun a0=>
   let p0:=fun hu=>k320 hu
   let p1:=fun hu=>k269 hu a0
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k266 p2 hu
   let p4:=fun hu=>k378 hu a0
   let p5:=nn (fun hu=>k70 p3 hu p4)
   let p6:=fun hu=>k110 hu p5
   let p7:=fun hu=>k114 hu a0
   let p8:=nn (fun hu=>k7 hu p6 p7)
   let p9:=nn (fun hu=>k402 hu a0)
   let p10:=fun hu=>k304 hu a0
   let p11:=fun hu=>k372 p8 p9 hu p10
   let p12:=fun hu=>k106 p8 hu
   let p13:=fun hu=>k394 hu p11 p12
   let p14:=fun hu=>k325 hu
   let p15:=fun hu=>k309 hu
   let p16:=fun hu=>k91 p9 hu
   let p17:=nn (fun hu=>k62 p15 p16 hu)
   let p18:=fun hu=>k305 p17 hu
   let p19:=nn (fun hu=>k65 hu p14 p18)
   let p20:=fun hu=>k283 hu p19
   let p21:=fun hu=>k89 p9 hu
   let p22:=nn (fun hu=>k45 p20 p21 hu)
   let p23:=fun hu=>k282 p22 hu
   let p24:=fun hu=>k334 hu p23 p20
   let p25:=nn (fun hu=>k400 p13 hu p24 a0)
   let p26:=fun hu=>k275 hu p25
   let p27:=fun hu=>k152 hu p25
   let p28:=nn (fun hu=>k340 p23 hu p27 p20)
   let p29:=fun hu=>k270 hu p28
   let p30:=fun hu=>k130 hu p5
   let p31:=fun hu=>k125 hu p25
   let p32:=nn (fun hu=>k9 hu p30 p31)
   let p33:=fun hu=>k120 p32 hu
   let p34:=nn (fun hu=>k336 p26 p29 hu p33)
   let p35:=fun hu=>k52 p28 hu
   let p36:=nn (fun hu=>k368 p9 p20 p35 hu)
   k193 p34 p36
  have k404:c 43 = 1 → c 42 ≠ 0 → c 20 ≠ 2 → c 24 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k312 hu
   let p1:=fun hu=>k308 hu
   let p2:=fun hu=>k292 hu a0
   let p3:=nn (fun hu=>k49 p1 p2 hu)
   let p4:=fun hu=>k201 hu p3
   let p5:=nn (fun hu=>k22 hu p0 p4)
   let p6:=fun hu=>k199 p5 hu
   let p7:=fun hu=>k224 hu a0
   let p8:=nn (fun hu=>k28 hu p7 a2)
   let p9:=fun hu=>k218 p8 hu
   let p10:=fun hu=>k322 hu
   let p11:=nn (fun hu=>k44 p9 p10 hu)
   let p12:=fun hu=>k254 hu p11
   let p13:=nn (fun hu=>k37 p6 hu p12)
   let p14:=fun hu=>k258 p13 hu
   let p15:=nn (fun hu=>k371 a3 a1 hu p14)
   let p16:=fun hu=>k220 p8 hu
   let p17:=nn (fun hu=>k50 p16 p14 hu)
   k161 p15 p17
  have k405:c 11 = 1 → c 36 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k170 a0 hu
   let p1:=nn (fun hu=>k48 hu p0 a1)
   let p2:=fun hu=>k210 hu p1
   let p3:=fun hu=>k314 hu
   let p4:=fun hu=>k167 a0 hu
   let p5:=nn (fun hu=>k27 a2 p4 hu)
   let p6:=fun hu=>k208 hu p5
   k24 p2 p3 p6
  have k406:c 42 ≠ 0 → c 20 ≠ 2 → c 43 ≠ 0 → c 24 = 2 → c 12 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k404 hu a0 a1 a3
   let p2:=nn (fun hu=>k61 a2 p1 hu)
   let p3:=fun hu=>k293 hu p2
   let p4:=nn (fun hu=>k49 p0 hu p3)
   let p5:=fun hu=>k288 hu p4
   let p6:=fun hu=>k243 a3 hu
   let p7:=nn (fun hu=>k47 hu p5 p6)
   let p8:=fun hu=>k153 hu p7
   let p9:=nn (fun hu=>k58 a0 hu a5)
   let p10:=fun hu=>k163 hu p9
   let p11:=nn (fun hu=>k15 p8 p10 hu)
   let p12:=fun hu=>k158 p11 hu
   let p13:=fun hu=>k188 hu p2
   let p14:=nn (fun hu=>k18 hu a4 p13)
   let p15:=fun hu=>k180 p14 hu
   let p16:=fun hu=>k405 hu p12 p15
   let p17:=fun hu=>k177 hu p2
   let p18:=nn (fun hu=>k17 hu p16 p17)
   let p19:=fun hu=>k172 p18 hu
   let p20:=fun hu=>k161 p11 hu
   let p21:=nn (fun hu=>k50 p19 hu p20)
   let p22:=fun hu=>k221 hu p21
   let p23:=nn (fun hu=>k28 hu p22 a1)
   let p24:=fun hu=>k218 p23 hu
   let p25:=fun hu=>k322 hu
   let p26:=fun hu=>k255 hu p7
   let p27:=fun hu=>k258 hu p21
   let p28:=nn (fun hu=>k37 p26 p27 hu)
   let p29:=fun hu=>k254 p28 hu
   k44 p24 p25 p29
  have k407:c 26 = 0 → c 35 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k255 a0 hu
   let p2:=nn (fun hu=>k47 p1 hu a1)
   let p3:=fun hu=>k288 p2 hu
   let p4:=fun hu=>k199 hu a0
   let p5:=fun hu=>k312 hu
   let p6:=nn (fun hu=>k22 p4 p5 hu)
   let p7:=fun hu=>k201 p6 hu
   k49 p0 p3 p7
  have k408:c 38 = 1 → c 26 ≠ 0 → c 20 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k221 hu a0
   let p1:=nn (fun hu=>k28 hu p0 a2)
   let p2:=fun hu=>k218 p1 hu
   let p3:=fun hu=>k322 hu
   let p4:=fun hu=>k258 hu a0
   let p5:=nn (fun hu=>k37 a1 p4 hu)
   let p6:=fun hu=>k254 p5 hu
   k44 p2 p3 p6
  have k409:c 38 = 0 → c 36 ≠ 2 → c 20 ≠ 2 → c 43 ≠ 0 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k172 hu a0
   let p1:=fun hu=>k220 hu a0
   let p2:=nn (fun hu=>k28 p1 hu a2)
   let p3:=fun hu=>k224 p2 hu
   let p4:=nn (fun hu=>k61 a3 p3 hu)
   let p5:=fun hu=>k177 hu p4
   let p6:=nn (fun hu=>k17 p0 hu p5)
   let p7:=fun hu=>k188 hu p4
   let p8:=nn (fun hu=>k18 hu a4 p7)
   let p9:=fun hu=>k180 p8 hu
   k405 p6 a1 p9
  have k410:c 4 = 1 → c 24 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k403 hu
   let p2:=nn (fun hu=>k71 hu p0 p1)
   let p3:=fun hu=>k306 hu p2
   let p4:=fun hu=>k324 hu
   let p5:=nn (fun hu=>k63 p3 p4 hu)
   let p6:=fun hu=>k227 hu p5
   let p7:=fun hu=>k302 hu p2
   let p8:=fun hu=>k104 a0 hu
   let p9:=nn (fun hu=>k32 a1 p8 hu)
   let p10:=fun hu=>k101 a0 hu
   let p11:=nn (fun hu=>k406 hu p6 p7 p9 p10 a2)
   let p12:=fun hu=>k162 hu p11
   let p13:=fun hu=>k294 hu p11
   let p14:=fun hu=>k323 hu
   let p15:=nn (fun hu=>k55 p13 p14 hu)
   let p16:=fun hu=>k291 hu p15
   let p17:=fun hu=>k409 hu p16 p6 p7 p10
   let p18:=fun hu=>k243 p9 hu
   let p19:=fun hu=>k407 hu p18
   let p20:=fun hu=>k408 hu p19 p6
   let p21:=nn (fun hu=>k50 p17 p20 hu)
   let p22:=fun hu=>k161 hu p21
   let p23:=nn (fun hu=>k15 p12 hu p22)
   let p24:=fun hu=>k157 p23 hu
   let p25:=nn (fun hu=>k48 hu p24 p16)
   let p26:=fun hu=>k169 hu p25
   let p27:=fun hu=>k174 hu p21
   let p28:=nn (fun hu=>k17 p26 hu p27)
   let p29:=nn (fun hu=>k405 p28 p16 hu)
   let p30:=fun hu=>k180 hu p29
   let p31:=fun hu=>k176 p28 hu
   let p32:=nn (fun hu=>k61 p7 p31 hu)
   let p33:=fun hu=>k188 hu p32
   k18 p30 p10 p33
  have k411:c 38 = 2 → c 11 ≠ 1 → c 36 ≠ 2 → c 10 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k17 hu a1 p0)
   let p2:=fun hu=>k169 p1 hu
   let p3:=fun hu=>k161 hu a0
   let p4:=nn (fun hu=>k15 a3 hu p3)
   let p5:=fun hu=>k157 p4 hu
   k48 p2 p5 a2
  have k412:c 20 = 2 → c 43 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k324 hu
   let p1:=fun hu=>k227 a0 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k306 p2 hu
   let p4:=fun hu=>k225 a0 hu
   let p5:=nn (fun hu=>k61 a1 hu p4)
   let p6:=fun hu=>k303 p5 hu
   let p7:=fun hu=>k403 hu
   k71 p3 p6 p7
  have k413:c 46 = 2 → c 24 ≠ 0 → c 42 ≠ 2 → c 1 = 1 → c 27 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k275 hu a0
   let p1:=fun hu=>k263 a4 hu
   let p2:=fun hu=>k152 hu a0
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k309 hu
   let p5:=fun hu=>k91 a3 hu
   let p6:=nn (fun hu=>k62 p4 p5 hu)
   let p7:=fun hu=>k305 p6 hu
   let p8:=nn (fun hu=>k65 hu p3 p7)
   let p9:=fun hu=>k283 hu p8
   let p10:=nn (fun hu=>k340 p1 hu p2 p9)
   let p11:=fun hu=>k270 hu p10
   let p12:=fun hu=>k193 hu a4
   let p13:=nn (fun hu=>k336 p0 p11 p12 hu)
   let p14:=fun hu=>k120 hu p13
   let p15:=fun hu=>k125 hu a0
   let p16:=nn (fun hu=>k9 p14 hu p15)
   let p17:=fun hu=>k130 p16 hu
   let p18:=fun hu=>k298 hu a0
   let p19:=fun hu=>k339 a4 p9 p18 hu
   let p20:=nn (fun hu=>k70 hu p17 p19)
   let p21:=fun hu=>k109 hu p20
   let p22:=fun hu=>k410 hu a1 a2
   let p23:=nn (fun hu=>k7 p21 p22 hu)
   let p24:=fun hu=>k105 p23 hu
   let p25:=nn (fun hu=>k32 a1 hu p24)
   let p26:=fun hu=>k245 p25 hu
   let p27:=nn (fun hu=>k58 hu p26 a2)
   let p28:=fun hu=>k294 hu p27
   let p29:=fun hu=>k323 hu
   let p30:=nn (fun hu=>k55 p28 p29 hu)
   let p31:=fun hu=>k291 hu p30
   let p32:=fun hu=>k127 p16 hu
   let p33:=fun hu=>k108 p23 hu
   let p34:=nn (fun hu=>k68 hu p32 p33)
   let p35:=fun hu=>k238 hu p34
   let p36:=nn (fun hu=>k31 p35 hu a5)
   let p37:=fun hu=>k184 hu p36
   let p38:=fun hu=>k102 p23 hu
   let p39:=nn (fun hu=>k18 hu p37 p38)
   let p40:=fun hu=>k186 p39 hu
   let p41:=fun hu=>k412 hu p40
   let p42:=fun hu=>k409 hu p31 p41 p40 p37
   let p43:=fun hu=>k180 p39 hu
   let p44:=fun hu=>k405 hu p31 p43
   let p45:=fun hu=>k162 hu p27
   let p46:=fun hu=>k411 hu p44 p31 p45
   let p47:=nn (fun hu=>k50 p42 hu p46)
   let p48:=nn (fun hu=>k408 p47 hu p41)
   let p49:=fun hu=>k160 hu p47
   let p50:=nn (fun hu=>k15 p45 p49 hu)
   let p51:=fun hu=>k155 p50 hu
   k407 p48 p51
  have k414:c 12 = 0 → c 20 ≠ 2 → c 38 ≠ 0 → c 36 ≠ 2 → c 24 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k180 a0 hu
   let p1:=fun hu=>k405 hu a3 p0
   let p2:=fun hu=>k100 hu a0
   let p3:=fun hu=>k410 hu a4 a5
   let p4:=nn (fun hu=>k7 p2 p3 hu)
   let p5:=fun hu=>k105 p4 hu
   let p6:=nn (fun hu=>k32 a4 hu p5)
   let p7:=fun hu=>k245 p6 hu
   let p8:=nn (fun hu=>k58 hu p7 a5)
   let p9:=fun hu=>k162 hu p8
   let p10:=fun hu=>k411 hu p1 a3 p9
   let p11:=nn (fun hu=>k50 a2 hu p10)
   let p12:=nn (fun hu=>k408 p11 hu a1)
   let p13:=fun hu=>k160 hu p11
   let p14:=nn (fun hu=>k15 p9 p13 hu)
   let p15:=fun hu=>k155 p14 hu
   k407 p12 p15
  have k415:c 38 = 1 → c 20 ≠ 2 → c 24 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k160 hu a0
   let p1:=nn (fun hu=>k408 a0 hu a1)
   let p2:=nn (fun hu=>k407 p1 hu)
   let p3:=fun hu=>k155 hu p2
   let p4:=nn (fun hu=>k15 hu p0 p3)
   let p5:=fun hu=>k162 p4 hu
   let p6:=fun hu=>k243 hu p2
   let p7:=nn (fun hu=>k32 a2 hu p6)
   let p8:=fun hu=>k245 p7 hu
   k58 p5 p8 a3
  have k416:c 42 ≠ 0 → c 10 ≠ 2 → c 38 ≠ 1 → c 24 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k58 a0 hu a4)
   let p1:=fun hu=>k245 hu p0
   let p2:=fun hu=>k371 hu a0 a1 a2
   k32 a3 p1 p2
  have k417:c 4 = 2 → c 12 ≠ 0 → c 46 ≠ 2 → c 9 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=nn (fun hu=>k18 a1 hu p0)
   let p2:=fun hu=>k184 p1 hu
   let p3:=nn (fun hu=>k31 hu p2 a4)
   let p4:=fun hu=>k238 p3 hu
   let p5:=fun hu=>k108 a0 hu
   let p6:=nn (fun hu=>k68 p4 hu p5)
   let p7:=fun hu=>k300 hu p6
   let p8:=fun hu=>k394 hu a4 p4
   let p9:=nn (fun hu=>k56 hu p7 p8)
   let p10:=fun hu=>k337 hu a3 p8
   let p11:=nn (fun hu=>k64 hu p10 a2)
   k296 p9 p11
  have k418:c 4 = 0 → c 46 ≠ 2 → c 9 ≠ 0 → c 1 = 1 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k106 a0 hu
   let p1:=fun hu=>k394 hu a4 p0
   let p2:=fun hu=>k337 hu a2 p1
   let p3:=nn (fun hu=>k64 hu p2 a1)
   let p4:=fun hu=>k123 hu p3
   let p5:=fun hu=>k109 a0 hu
   let p6:=fun hu=>k325 hu
   let p7:=fun hu=>k309 hu
   let p8:=fun hu=>k91 a3 hu
   let p9:=nn (fun hu=>k62 p7 p8 hu)
   let p10:=fun hu=>k305 p9 hu
   let p11:=nn (fun hu=>k65 hu p6 p10)
   let p12:=fun hu=>k283 hu p11
   let p13:=fun hu=>k359 a3 p12 p1 hu
   let p14:=nn (fun hu=>k70 p5 hu p13)
   let p15:=fun hu=>k130 hu p14
   let p16:=nn (fun hu=>k9 p4 p15 hu)
   let p17:=fun hu=>k296 hu p3
   let p18:=nn (fun hu=>k56 p17 hu p1)
   let p19:=fun hu=>k300 p18 hu
   let p20:=nn (fun hu=>k68 p0 p19 hu)
   k128 p16 p20
  have k419:c 36 ≠ 2 → c 12 = 0 → c 24 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k186 a1 hu
   let p1:=fun hu=>k412 hu p0
   let p2:=nn (fun hu=>k414 a1 p1 hu a0 a2 a3)
   let p3:=fun hu=>k19 a1 hu
   k409 p2 a0 p1 p0 p3
  have k420:c 24 ≠ 0 → c 42 ≠ 2 → c 1 = 1 → c 27 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k323 hu
   let p1:=fun hu=>k413 hu a0 a1 a2 a3 a4
   let p2:=fun hu=>k263 a3 hu
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k309 hu
   let p5:=fun hu=>k91 a2 hu
   let p6:=nn (fun hu=>k62 p4 p5 hu)
   let p7:=fun hu=>k305 p6 hu
   let p8:=nn (fun hu=>k65 hu p3 p7)
   let p9:=fun hu=>k283 hu p8
   let p10:=fun hu=>k334 hu p2 p9
   let p11:=fun hu=>k418 hu p1 p10 a2 a4
   let p12:=fun hu=>k410 hu a0 a1
   let p13:=nn (fun hu=>k7 p11 p12 hu)
   let p14:=nn (fun hu=>k417 p13 hu p1 p10 a4)
   let p15:=nn (fun hu=>k419 hu p14 a0 a1)
   let p16:=fun hu=>k291 p15 hu
   let p17:=nn (fun hu=>k55 hu p0 p16)
   let p18:=fun hu=>k158 hu p15
   let p19:=fun hu=>k186 p14 hu
   let p20:=fun hu=>k412 hu p19
   let p21:=fun hu=>k415 hu p20 a0 a1
   let p22:=nn (fun hu=>k416 hu p18 p21 a0 a1)
   k294 p17 p22
  have k421:c 43 ≠ 0 → c 20 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k61 a0 hu a2)
   let p1:=fun hu=>k224 hu p0
   let p2:=fun hu=>k412 hu a0
   k28 a1 p1 p2
  have k422:c 4 = 2 → c 12 ≠ 0 → c 33 ≠ 0 → c 27 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k263 a3 hu
   let p1:=fun hu=>k334 hu p0 a2
   let p2:=nn (fun hu=>k417 a0 a1 hu p1 a4)
   let p3:=fun hu=>k275 hu p2
   let p4:=fun hu=>k152 hu p2
   let p5:=nn (fun hu=>k340 p0 hu p4 a2)
   let p6:=fun hu=>k270 hu p5
   let p7:=fun hu=>k193 hu a3
   let p8:=nn (fun hu=>k336 p3 p6 p7 hu)
   let p9:=fun hu=>k120 hu p8
   let p10:=fun hu=>k102 a0 hu
   let p11:=nn (fun hu=>k18 a1 hu p10)
   let p12:=fun hu=>k184 p11 hu
   let p13:=nn (fun hu=>k31 hu p12 a4)
   let p14:=fun hu=>k238 p13 hu
   let p15:=fun hu=>k108 a0 hu
   let p16:=nn (fun hu=>k68 p14 hu p15)
   let p17:=fun hu=>k127 hu p16
   let p18:=fun hu=>k125 hu p2
   k9 p9 p17 p18
  have k423:c 24 = 0 → c 44 = 2 → c 27 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k103 hu a0
   let p1:=fun hu=>k322 hu
   let p2:=fun hu=>k308 hu
   let p3:=fun hu=>k75 hu a0
   let p4:=fun hu=>k81 hu a1
   let p5:=nn (fun hu=>k2 p3 hu p4)
   let p6:=fun hu=>k78 p5 hu
   let p7:=nn (fun hu=>k49 p2 p6 hu)
   let p8:=fun hu=>k289 hu p7
   let p9:=fun hu=>k407 hu p8
   let p10:=fun hu=>k241 a0 hu
   let p11:=nn (fun hu=>k47 p10 hu p8)
   let p12:=fun hu=>k256 hu p11
   let p13:=nn (fun hu=>k37 p9 p12 hu)
   let p14:=fun hu=>k254 p13 hu
   let p15:=nn (fun hu=>k44 hu p1 p14)
   let p16:=fun hu=>k218 hu p15
   let p17:=fun hu=>k293 p7 hu
   let p18:=nn (fun hu=>k421 hu p16 p17)
   let p19:=fun hu=>k186 hu p18
   let p20:=fun hu=>k325 hu
   let p21:=fun hu=>k305 a1 hu
   let p22:=nn (fun hu=>k65 hu p20 p21)
   let p23:=fun hu=>k283 hu p22
   let p24:=fun hu=>k422 hu p19 p23 a2 a3
   let p25:=nn (fun hu=>k7 p0 hu p24)
   let p26:=fun hu=>k302 p18 hu
   let p27:=fun hu=>k403 hu
   let p28:=nn (fun hu=>k71 p26 hu p27)
   k113 p25 p28
  have k424:c 1 = 1 → c 27 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k91 a0 hu
   let p2:=nn (fun hu=>k62 p0 p1 hu)
   let p3:=fun hu=>k423 hu p2 a1 a2
   let p4:=nn (fun hu=>k420 p3 hu a0 a1 a2)
   let p5:=fun hu=>k246 hu p4
   let p6:=nn (fun hu=>k32 p3 hu p5)
   let p7:=fun hu=>k76 hu p6
   let p8:=fun hu=>k81 hu p2
   let p9:=nn (fun hu=>k2 hu p7 p8)
   let p10:=fun hu=>k83 a0 hu
   let p11:=nn (fun hu=>k401 p4 hu p3)
   let p12:=fun hu=>k137 hu p11
   let p13:=nn (fun hu=>k11 hu p10 p12)
   k72 p9 p13
  have k425:c 46 = 2 → c 6 ≠ 1 → c 33 ≠ 0 → c 39 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k275 hu a0
   let p1:=fun hu=>k152 hu a0
   let p2:=nn (fun hu=>k340 a3 hu p1 a2)
   let p3:=fun hu=>k270 hu p2
   let p4:=fun hu=>k125 hu a0
   let p5:=nn (fun hu=>k9 hu a1 p4)
   let p6:=fun hu=>k120 p5 hu
   k336 p0 p3 a4 p6
  have k426:c 4 = 0 → c 27 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k106 a0 hu
   let p1:=fun hu=>k263 a1 hu
   let p2:=fun hu=>k424 hu a1 a2
   let p3:=fun hu=>k87 hu a1
   let p4:=nn (fun hu=>k4 hu p2 p3)
   let p5:=fun hu=>k88 p4 hu
   let p6:=fun hu=>k334 hu p1 p5
   let p7:=fun hu=>k394 hu a2 p0
   let p8:=fun hu=>k337 hu p6 p7
   let p9:=fun hu=>k109 a0 hu
   let p10:=fun hu=>k339 a1 p5 p7 hu
   let p11:=nn (fun hu=>k70 p9 hu p10)
   let p12:=fun hu=>k130 hu p11
   let p13:=fun hu=>k193 hu a1
   let p14:=fun hu=>k425 hu p12 p5 p1 p13
   let p15:=nn (fun hu=>k64 hu p8 p14)
   let p16:=fun hu=>k296 hu p15
   let p17:=nn (fun hu=>k56 p16 hu p7)
   let p18:=fun hu=>k300 p17 hu
   let p19:=fun hu=>k123 hu p15
   let p20:=nn (fun hu=>k9 p19 p12 hu)
   let p21:=fun hu=>k128 p20 hu
   k68 p0 p18 p21
  have k427:c 24 ≠ 0 → c 27 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k426 hu a1 a2
   let p1:=fun hu=>k424 hu a1 a2
   let p2:=fun hu=>k399 hu a1 p1
   let p3:=fun hu=>k401 hu p2 a0
   let p4:=fun hu=>k410 hu a0 p3
   let p5:=nn (fun hu=>k7 p0 p4 hu)
   let p6:=fun hu=>k105 p5 hu
   let p7:=nn (fun hu=>k32 a0 hu p6)
   let p8:=fun hu=>k245 p7 hu
   let p9:=nn (fun hu=>k58 hu p8 p3)
   let p10:=fun hu=>k294 hu p9
   let p11:=fun hu=>k323 hu
   let p12:=fun hu=>k87 hu a1
   let p13:=nn (fun hu=>k4 hu p1 p12)
   let p14:=fun hu=>k88 p13 hu
   let p15:=nn (fun hu=>k422 p5 hu p14 a1 a2)
   let p16:=nn (fun hu=>k419 hu p15 a0 p3)
   let p17:=fun hu=>k291 p16 hu
   k55 p10 p11 p17
  have k428:c 27 = 2 → c 23 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k427 hu a0 a1)
   let p1:=fun hu=>k75 hu p0
   let p2:=fun hu=>k309 hu
   let p3:=fun hu=>k423 p0 hu a0 a1
   let p4:=nn (fun hu=>k62 p2 hu p3)
   let p5:=fun hu=>k80 hu p4
   let p6:=nn (fun hu=>k2 p1 p5 hu)
   let p7:=fun hu=>k424 hu a0 a1
   let p8:=fun hu=>k87 hu a0
   let p9:=nn (fun hu=>k4 hu p7 p8)
   let p10:=fun hu=>k82 p9 hu
   let p11:=fun hu=>k247 p0 hu
   let p12:=fun hu=>k399 hu a0 p7
   let p13:=nn (fun hu=>k66 p11 hu p12)
   let p14:=fun hu=>k136 hu p13
   let p15:=nn (fun hu=>k11 p10 p14 hu)
   k74 p6 p15
  have k429:c 46 ≠ 2 → c 4 = 2 → c 12 ≠ 0 → c 30 ≠ 0 → c 33 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k417 a1 a2 a0 hu a5)
   let p1:=fun hu=>k150 p0 hu
   let p2:=nn (fun hu=>k64 p1 hu a0)
   let p3:=fun hu=>k274 hu p2
   let p4:=nn (fun hu=>k334 p0 hu a4)
   let p5:=fun hu=>k272 hu p4
   k41 a3 p3 p5
  have k430:c 1 = 0 → c 7 ≠ 1 → c 24 = 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k428 hu a3
   let p1:=fun hu=>k82 a0 hu
   let p2:=nn (fun hu=>k11 p1 a1 hu)
   let p3:=fun hu=>k74 hu p2
   let p4:=fun hu=>k33 a2 hu
   let p5:=fun hu=>k5 a0 hu
   let p6:=nn (fun hu=>k374 p0 hu p3 p4 p5)
   let p7:=fun hu=>k103 hu a2
   let p8:=fun hu=>k322 hu
   let p9:=fun hu=>k308 hu
   let p10:=fun hu=>k75 hu a2
   let p11:=nn (fun hu=>k2 p10 hu p3)
   let p12:=fun hu=>k78 p11 hu
   let p13:=nn (fun hu=>k49 p9 p12 hu)
   let p14:=fun hu=>k289 hu p13
   let p15:=fun hu=>k407 hu p14
   let p16:=fun hu=>k241 a2 hu
   let p17:=nn (fun hu=>k47 p16 hu p14)
   let p18:=fun hu=>k256 hu p17
   let p19:=nn (fun hu=>k37 p15 p18 hu)
   let p20:=fun hu=>k254 p19 hu
   let p21:=nn (fun hu=>k44 hu p8 p20)
   let p22:=fun hu=>k218 hu p21
   let p23:=fun hu=>k293 p13 hu
   let p24:=nn (fun hu=>k421 hu p22 p23)
   let p25:=fun hu=>k302 p24 hu
   let p26:=fun hu=>k402 p5 hu
   let p27:=nn (fun hu=>k71 p25 hu p26)
   let p28:=fun hu=>k113 hu p27
   let p29:=nn (fun hu=>k7 p7 p28 hu)
   let p30:=fun hu=>k186 hu p24
   let p31:=fun hu=>k196 p6 hu
   let p32:=fun hu=>k88 a0 hu
   let p33:=nn (fun hu=>k429 hu p29 p30 p31 p32 a3)
   let p34:=fun hu=>k275 hu p33
   let p35:=nn (fun hu=>k329 p6 p34 hu)
   let p36:=fun hu=>k120 hu p35
   let p37:=fun hu=>k125 hu p33
   let p38:=nn (fun hu=>k9 p36 hu p37)
   let p39:=fun hu=>k102 p29 hu
   let p40:=nn (fun hu=>k18 p30 hu p39)
   let p41:=fun hu=>k184 p40 hu
   let p42:=nn (fun hu=>k31 hu p41 a3)
   let p43:=fun hu=>k238 p42 hu
   let p44:=fun hu=>k108 p29 hu
   let p45:=nn (fun hu=>k68 p43 hu p44)
   k127 p38 p45
  have k431:c 36 ≠ 0 → c 20 ≠ 0 → c 10 ≠ 2 → c 35 ≠ 1 → c 11 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k355 hu a0 a5
   let p1:=fun hu=>k356 hu a0 a2 a3 a1
   k17 a4 p0 p1
  have k432:c 36 = 0 → c 10 ≠ 2 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k156 hu a0
   let p1:=nn (fun hu=>k15 p0 hu a1)
   let p2:=fun hu=>k163 p1 hu
   let p3:=fun hu=>k290 a0 hu
   let p4:=fun hu=>k323 hu
   let p5:=nn (fun hu=>k55 p3 p4 hu)
   let p6:=fun hu=>k295 p5 hu
   k58 a2 p2 p6
  have k433:c 35 ≠ 1 → c 11 ≠ 0 → c 43 ≠ 1 → c 19 ≠ 2 → c 24 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k241 a4 hu
   let p1:=nn (fun hu=>k47 p0 a0 hu)
   let p2:=fun hu=>k155 hu p1
   let p3:=fun hu=>k244 a4 hu
   let p4:=fun hu=>k432 hu p2 p3
   let p5:=nn (fun hu=>k431 p4 hu p2 a0 a1 a3)
   let p6:=fun hu=>k223 p5 hu
   let p7:=fun hu=>k355 hu p4 a3
   let p8:=nn (fun hu=>k17 a1 p7 hu)
   let p9:=fun hu=>k177 p8 hu
   k61 p6 a2 p9
  have k434:c 39 = 1 → c 9 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k54 a0 hu
   let p1:=fun hu=>k52 hu a0
   k340 p0 p1 a1 a2
  have k435:c 12 ≠ 0 → c 4 = 2 → c 33 ≠ 0 → c 1 ≠ 0 → c 24 = 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k102 a1 hu
   let p1:=nn (fun hu=>k18 a0 hu p0)
   let p2:=fun hu=>k184 p1 hu
   let p3:=nn (fun hu=>k31 hu p2 a5)
   let p4:=fun hu=>k238 p3 hu
   let p5:=fun hu=>k108 a1 hu
   let p6:=nn (fun hu=>k68 p4 hu p5)
   let p7:=fun hu=>k300 hu p6
   let p8:=fun hu=>k394 hu a5 p4
   let p9:=nn (fun hu=>k56 hu p7 p8)
   let p10:=fun hu=>k216 hu p9
   let p11:=fun hu=>k316 hu
   let p12:=nn (fun hu=>k26 p10 p11 hu)
   let p13:=fun hu=>k146 hu p12
   let p14:=fun hu=>k434 hu p13 a2
   let p15:=fun hu=>k428 hu a5
   let p16:=fun hu=>k368 hu a2 p14 p15
   let p17:=fun hu=>k309 hu
   let p18:=fun hu=>k75 hu a4
   let p19:=fun hu=>k308 hu
   let p20:=fun hu=>k181 p1 hu
   let p21:=fun hu=>k327 hu a0 a5
   let p22:=nn (fun hu=>k27 hu p20 p21)
   let p23:=fun hu=>k166 hu p22
   let p24:=fun hu=>k187 p1 hu
   let p25:=nn (fun hu=>k433 hu p23 p24 p21 a4)
   let p26:=fun hu=>k288 p25 hu
   let p27:=nn (fun hu=>k49 p19 p26 hu)
   let p28:=fun hu=>k79 hu p27
   let p29:=nn (fun hu=>k2 p18 hu p28)
   let p30:=fun hu=>k80 p29 hu
   let p31:=nn (fun hu=>k62 p17 p30 hu)
   let p32:=fun hu=>k92 hu p31
   k4 a3 p16 p32
  have k436:c 25 = 2 → c 6 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k317 hu
   let p1:=fun hu=>k229 hu a0
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k231 p2 hu
   let p4:=fun hu=>k122 hu a0
   let p5:=nn (fun hu=>k9 a1 hu p4)
   let p6:=fun hu=>k130 p5 hu
   k70 p3 p6 a2
  have k437:c 27 = 1 → c 13 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k192 hu a0
   let p1:=nn (fun hu=>k20 hu p0 a1)
   let p2:=fun hu=>k194 p1 hu
   let p3:=fun hu=>k319 hu
   let p4:=fun hu=>k139 hu a0
   let p5:=nn (fun hu=>k12 a2 p4 hu)
   let p6:=fun hu=>k142 p5 hu
   k39 p2 p3 p6
  have k438:c 25 = 0 → c 39 ≠ 1 → c 8 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k250 a0 hu
   let p1:=fun hu=>k212 hu a0
   let p2:=fun hu=>k315 hu
   let p3:=nn (fun hu=>k25 p1 p2 hu)
   let p4:=fun hu=>k190 hu p3
   let p5:=fun hu=>k437 hu p4 a2
   let p6:=nn (fun hu=>k38 hu p5 a3)
   let p7:=fun hu=>k191 hu p6
   let p8:=nn (fun hu=>k20 p7 hu p4)
   let p9:=fun hu=>k197 p8 hu
   let p10:=fun hu=>k261 p6 hu
   let p11:=nn (fun hu=>k51 p10 a1 hu)
   let p12:=fun hu=>k272 hu p11
   k41 p0 p9 p12
  have k439:c 30 = 2 → c 39 ≠ 1 → c 8 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 hu a0
   let p1:=fun hu=>k437 hu p0 a2
   let p2:=nn (fun hu=>k38 hu p1 a3)
   let p3:=fun hu=>k272 a0 hu
   let p4:=nn (fun hu=>k51 hu a1 p3)
   k261 p2 p4
  have k440:c 1 = 2 → c 25 ≠ 2 → c 41 ≠ 0 → c 6 ≠ 0 → c 33 ≠ 0 → c 7 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k90 a0 hu
   let p1:=nn (fun hu=>k45 a4 hu p0)
   let p2:=fun hu=>k281 p1 hu
   let p3:=fun hu=>k84 a0 hu
   let p4:=nn (fun hu=>k11 hu a5 p3)
   let p5:=fun hu=>k132 p4 hu
   let p6:=fun hu=>k438 hu p2 p5 a6
   let p7:=fun hu=>k439 hu p2 p5 a6
   let p8:=nn (fun hu=>k35 p6 hu a1)
   let p9:=fun hu=>k121 hu p8
   let p10:=fun hu=>k385 hu p6 p7 p9
   let p11:=nn (fun hu=>k9 a3 p9 hu)
   let p12:=fun hu=>k125 p11 hu
   let p13:=nn (fun hu=>k64 p10 hu p12)
   let p14:=fun hu=>k151 hu p13
   let p15:=fun hu=>k251 p8 hu
   let p16:=nn (fun hu=>k41 hu p15 p7)
   let p17:=fun hu=>k270 p16 hu
   let p18:=nn (fun hu=>k51 p17 p2 hu)
   let p19:=fun hu=>k149 hu p18
   let p20:=nn (fun hu=>k13 hu p14 p19)
   let p21:=fun hu=>k145 p20 hu
   let p22:=fun hu=>k316 hu
   let p23:=fun hu=>k297 hu p13
   let p24:=nn (fun hu=>k56 a2 p23 hu)
   let p25:=fun hu=>k217 hu p24
   k26 p21 p22 p25
  have k441:c 4 = 2 → c 33 ≠ 0 → c 7 ≠ 1 → c 24 = 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k75 hu a3
   let p2:=fun hu=>k309 hu
   let p3:=fun hu=>k430 hu a2 a3 a4
   let p4:=nn (fun hu=>k435 hu a0 a1 p3 a3 a4)
   let p5:=fun hu=>k183 p4 hu
   let p6:=nn (fun hu=>k31 p5 hu a4)
   let p7:=fun hu=>k239 p6 hu
   let p8:=fun hu=>k108 a0 hu
   let p9:=nn (fun hu=>k68 hu p7 p8)
   let p10:=fun hu=>k126 hu p9
   let p11:=fun hu=>k111 a0 hu
   let p12:=fun hu=>k436 hu p10 p11
   let p13:=fun hu=>k299 hu p9
   let p14:=fun hu=>k428 hu a4
   let p15:=fun hu=>k440 hu p12 p13 p10 a1 a2 p14
   let p16:=nn (fun hu=>k4 p3 hu p15)
   let p17:=fun hu=>k91 p16 hu
   let p18:=nn (fun hu=>k62 p2 p17 hu)
   let p19:=fun hu=>k81 hu p18
   let p20:=nn (fun hu=>k2 p1 hu p19)
   let p21:=fun hu=>k78 p20 hu
   let p22:=nn (fun hu=>k49 p0 p21 hu)
   let p23:=fun hu=>k289 hu p22
   let p24:=fun hu=>k407 hu p23
   let p25:=fun hu=>k241 a3 hu
   let p26:=nn (fun hu=>k47 p25 hu p23)
   let p27:=fun hu=>k256 hu p26
   let p28:=nn (fun hu=>k37 p24 p27 hu)
   let p29:=fun hu=>k186 p4 hu
   let p30:=fun hu=>k293 p22 hu
   let p31:=nn (fun hu=>k421 p29 hu p30)
   let p32:=fun hu=>k218 p31 hu
   let p33:=fun hu=>k322 hu
   let p34:=nn (fun hu=>k44 p32 p33 hu)
   k254 p28 p34
  have k442:c 37 = 2 → c 43 ≠ 0 → c 35 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k289 hu a0
   let p1:=fun hu=>k407 hu p0
   let p2:=nn (fun hu=>k47 a2 hu p0)
   let p3:=fun hu=>k256 hu p2
   let p4:=nn (fun hu=>k37 p1 p3 hu)
   let p5:=fun hu=>k293 a0 hu
   let p6:=nn (fun hu=>k421 a1 hu p5)
   let p7:=fun hu=>k218 p6 hu
   let p8:=fun hu=>k322 hu
   let p9:=nn (fun hu=>k44 p7 p8 hu)
   k254 p4 p9
  have k443:c 33 ≠ 0 → c 7 ≠ 1 → c 24 = 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k103 hu a2
   let p1:=fun hu=>k441 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k110 p2 hu
   let p4:=fun hu=>k113 p2 hu
   let p5:=fun hu=>k403 hu
   let p6:=nn (fun hu=>k71 hu p4 p5)
   let p7:=fun hu=>k268 hu p6
   let p8:=fun hu=>k320 hu
   let p9:=nn (fun hu=>k40 p7 p8 hu)
   let p10:=fun hu=>k267 p9 hu
   let p11:=nn (fun hu=>k70 hu p3 p10)
   let p12:=fun hu=>k129 hu p11
   let p13:=fun hu=>k430 hu a1 a2 a3
   let p14:=fun hu=>k309 hu
   let p15:=fun hu=>k75 hu a2
   let p16:=fun hu=>k308 hu
   let p17:=fun hu=>k302 hu p6
   let p18:=fun hu=>k241 a2 hu
   let p19:=fun hu=>k442 hu p17 p18
   let p20:=nn (fun hu=>k49 p16 hu p19)
   let p21:=fun hu=>k78 hu p20
   let p22:=nn (fun hu=>k2 p15 p21 hu)
   let p23:=fun hu=>k81 p22 hu
   let p24:=nn (fun hu=>k62 p14 hu p23)
   let p25:=fun hu=>k91 hu p24
   let p26:=nn (fun hu=>k4 p13 p25 hu)
   let p27:=fun hu=>k90 p26 hu
   let p28:=nn (fun hu=>k45 a0 hu p27)
   let p29:=fun hu=>k281 p28 hu
   let p30:=fun hu=>k74 p22 hu
   let p31:=nn (fun hu=>k11 hu a1 p30)
   let p32:=fun hu=>k132 p31 hu
   let p33:=fun hu=>k428 hu a3
   let p34:=fun hu=>k438 hu p29 p32 p33
   let p35:=fun hu=>k436 hu p12 p10
   let p36:=nn (fun hu=>k35 p34 hu p35)
   let p37:=fun hu=>k121 hu p36
   let p38:=nn (fun hu=>k440 p26 p35 hu p12 a0 a1 p33)
   let p39:=fun hu=>k299 p38 hu
   let p40:=fun hu=>k107 p2 hu
   let p41:=nn (fun hu=>k68 p39 p40 hu)
   let p42:=fun hu=>k128 hu p41
   k9 p12 p37 p42
  have k444:c 6 = 1 → c 46 ≠ 0 → c 25 ≠ 2 → c 8 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=nn (fun hu=>k35 hu p0 a2)
   let p2:=fun hu=>k250 p1 hu
   let p3:=fun hu=>k124 a0 hu
   let p4:=nn (fun hu=>k64 a1 p3 hu)
   let p5:=fun hu=>k275 hu p4
   let p6:=nn (fun hu=>k41 p2 hu p5)
   let p7:=nn (fun hu=>k438 p1 hu a3 a4)
   k271 p6 p7
  have k445:c 12 ≠ 0 → c 12 ≠ 2 → c 37 = 1 → c 24 = 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k288 hu a2
   let p1:=nn (fun hu=>k18 a0 hu a1)
   let p2:=fun hu=>k187 p1 hu
   let p3:=fun hu=>k327 hu a0 a4
   let p4:=nn (fun hu=>k433 p0 hu p2 p3 a3)
   let p5:=fun hu=>k181 p1 hu
   let p6:=nn (fun hu=>k27 hu p5 p3)
   k166 p4 p6
  have k446:c 6 = 1 → c 25 ≠ 2 → c 8 ≠ 0 → c 9 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k444 a0 hu a1 a2 a4)
   let p1:=fun hu=>k150 hu p0
   let p2:=nn (fun hu=>k13 p1 hu a3)
   let p3:=fun hu=>k121 a0 hu
   let p4:=nn (fun hu=>k35 hu p3 a1)
   let p5:=nn (fun hu=>k438 p4 hu a2 a4)
   k148 p2 p5
  have k447:c 50 = 2 → c 6 ≠ 1 → c 51 ≠ 2 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k128 hu a0
   let p1:=nn (fun hu=>k9 hu a1 p0)
   let p2:=fun hu=>k129 p1 hu
   let p3:=fun hu=>k108 hu a0
   let p4:=nn (fun hu=>k7 a3 hu p3)
   let p5:=fun hu=>k110 p4 hu
   k70 p2 p5 a2
  have k448:c 9 = 0 → c 46 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k64 p0 hu a1)
   let p2:=fun hu=>k297 hu p1
   let p3:=fun hu=>k145 a0 hu
   let p4:=fun hu=>k316 hu
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k217 p5 hu
   k56 a2 p2 p6
  have k449:c 6 ≠ 1 → c 51 ≠ 2 → c 50 ≠ 1 → c 8 ≠ 0 → c 9 ≠ 2 → c 4 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k447 hu a0 a1 a5
   let p1:=nn (fun hu=>k68 hu a2 p0)
   let p2:=fun hu=>k126 hu p1
   let p3:=nn (fun hu=>k9 p2 a0 hu)
   let p4:=fun hu=>k125 p3 hu
   let p5:=fun hu=>k299 hu p1
   let p6:=fun hu=>k448 hu p4 p5
   let p7:=nn (fun hu=>k13 p6 hu a4)
   let p8:=fun hu=>k151 p7 hu
   let p9:=nn (fun hu=>k64 hu p8 p4)
   let p10:=fun hu=>k148 p7 hu
   let p11:=fun hu=>k438 hu p10 a3 a6
   let p12:=fun hu=>k439 hu p10 a3 a6
   k385 p9 p11 p12 a0
  have k450:c 51 ≠ 2 → c 50 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 0 → c 9 ≠ 2 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k449 hu a0 a1 a3 a4 a5 a2)
   let p1:=fun hu=>k10 hu p0
   let p2:=fun hu=>k436 hu p1 a0
   k446 p0 p2 a3 a4 a2
  have k451:c 51 = 2 → c 4 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k320 hu
   let p1:=fun hu=>k267 hu a0
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k268 p2 hu
   let p4:=fun hu=>k111 hu a0
   let p5:=nn (fun hu=>k7 a1 hu p4)
   let p6:=fun hu=>k113 p5 hu
   let p7:=fun hu=>k378 a0 hu
   k71 p3 p6 p7
  have k452:c 7 ≠ 1 → c 24 = 0 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k103 hu a1
   let p1:=fun hu=>k451 hu p0
   let p2:=fun hu=>k428 hu a2
   let p3:=fun hu=>k75 hu a1
   let p4:=fun hu=>k309 hu
   let p5:=nn (fun hu=>k443 hu a0 a1 a2)
   let p6:=fun hu=>k283 p5 hu
   let p7:=fun hu=>k325 hu
   let p8:=nn (fun hu=>k65 p6 p7 hu)
   let p9:=fun hu=>k305 hu p8
   let p10:=nn (fun hu=>k62 p4 hu p9)
   let p11:=fun hu=>k80 hu p10
   let p12:=nn (fun hu=>k2 p3 p11 hu)
   let p13:=fun hu=>k74 p12 hu
   let p14:=nn (fun hu=>k11 hu a0 p13)
   let p15:=fun hu=>k132 p14 hu
   let p16:=fun hu=>k97 hu p5
   let p17:=fun hu=>k310 hu
   let p18:=nn (fun hu=>k6 p16 p17 hu)
   let p19:=fun hu=>k96 p18 hu
   let p20:=nn (fun hu=>k450 p1 hu p2 p15 p19 p0)
   let p21:=fun hu=>k239 hu p20
   let p22:=nn (fun hu=>k31 hu p21 a2)
   let p23:=fun hu=>k183 hu p22
   let p24:=fun hu=>k107 hu p20
   let p25:=nn (fun hu=>k7 p0 p24 hu)
   let p26:=fun hu=>k102 p25 hu
   let p27:=fun hu=>k308 hu
   let p28:=fun hu=>k79 p12 hu
   let p29:=nn (fun hu=>k49 p27 hu p28)
   k445 p23 p26 p29 a1 a2
  have k453:c 50 = 1 → c 24 = 0 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k75 hu a1
   let p1:=nn (fun hu=>k452 hu a1 a2)
   let p2:=fun hu=>k73 hu p1
   let p3:=nn (fun hu=>k2 p0 p2 hu)
   let p4:=fun hu=>k308 hu
   let p5:=fun hu=>k239 hu a0
   let p6:=nn (fun hu=>k31 hu p5 a2)
   let p7:=fun hu=>k183 hu p6
   let p8:=fun hu=>k103 hu a1
   let p9:=fun hu=>k107 hu a0
   let p10:=nn (fun hu=>k7 p8 p9 hu)
   let p11:=fun hu=>k102 p10 hu
   let p12:=fun hu=>k445 p7 p11 hu a1 a2
   let p13:=nn (fun hu=>k49 p4 p12 hu)
   k79 p3 p13
  have k454:c 39 ≠ 1 → c 25 ≠ 2 → c 39 ≠ 2 → c 8 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k438 hu a0 a3 a4
   let p1:=nn (fun hu=>k35 p0 hu a1)
   let p2:=nn (fun hu=>k51 hu a0 a2)
   let p3:=fun hu=>k270 hu p2
   let p4:=fun hu=>k439 hu a0 a3 a4
   let p5:=nn (fun hu=>k41 p3 hu p4)
   k251 p1 p5
  have k455:c 39 = 1 → c 33 ≠ 0 → c 39 ≠ 2 → c 8 ≠ 0 → c 1 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k271 hu a0
   let p1:=fun hu=>k377 hu a5 a3 a2 p0 a4
   let p2:=nn (fun hu=>k4 p1 a4 hu)
   let p3:=fun hu=>k281 hu a0
   let p4:=nn (fun hu=>k45 a1 p3 hu)
   k90 p2 p4
  have k456:c 24 = 0 → c 23 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k310 hu
   let p1:=fun hu=>k103 hu a0
   let p2:=fun hu=>k451 hu p1
   let p3:=fun hu=>k453 hu a0 a1
   let p4:=fun hu=>k428 hu a1
   let p5:=fun hu=>k321 hu
   let p6:=fun hu=>k247 a0 hu
   let p7:=nn (fun hu=>k452 hu a0 a1)
   let p8:=fun hu=>k136 p7 hu
   let p9:=nn (fun hu=>k66 p6 p8 hu)
   let p10:=fun hu=>k278 hu p9
   let p11:=nn (fun hu=>k43 hu p5 p10)
   let p12:=fun hu=>k143 hu p11
   let p13:=nn (fun hu=>k450 p2 p3 p4 p12 hu p1)
   let p14:=fun hu=>k96 hu p13
   let p15:=nn (fun hu=>k6 hu p0 p14)
   let p16:=fun hu=>k97 p15 hu
   let p17:=fun hu=>k149 p13 hu
   let p18:=fun hu=>k83 hu p7
   let p19:=fun hu=>k455 hu p16 p17 p12 p18 p4
   let p20:=nn (fun hu=>k454 p19 hu p17 p12 p4)
   let p21:=nn (fun hu=>k436 p20 hu p2)
   let p22:=nn (fun hu=>k51 hu p19 p17)
   let p23:=fun hu=>k270 hu p22
   let p24:=fun hu=>k439 hu p19 p12 p4
   let p25:=nn (fun hu=>k41 p23 hu p24)
   let p26:=fun hu=>k274 p25 hu
   let p27:=fun hu=>k152 p13 hu
   let p28:=nn (fun hu=>k64 hu p26 p27)
   k123 p21 p28
  have k457:c 43 = 0 → c 36 ≠ 0 → c 10 ≠ 2 → c 35 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k223 hu a0
   let p1:=fun hu=>k175 hu a0
   k431 a1 p0 a2 a3 p1 a4
  have k458:c 24 = 1 → c 43 ≠ 1 → c 42 ≠ 0 → c 19 ≠ 2 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k245 a0 hu
   let p1:=nn (fun hu=>k58 a2 p0 hu)
   let p2:=fun hu=>k164 hu p1
   let p3:=fun hu=>k432 hu p2 a2
   let p4:=fun hu=>k355 hu p3 a3
   let p5:=fun hu=>k242 a0 hu
   let p6:=fun hu=>k457 hu p3 p2 p5 a3
   let p7:=nn (fun hu=>k61 p6 a1 hu)
   let p8:=fun hu=>k177 hu p7
   let p9:=nn (fun hu=>k17 hu p4 p8)
   let p10:=fun hu=>k166 p9 hu
   let p11:=fun hu=>k188 hu p7
   let p12:=nn (fun hu=>k18 a4 hu p11)
   let p13:=fun hu=>k181 p12 hu
   k27 p10 p13 a3
  have k459:c 39 ≠ 1 → c 25 = 2 → c 9 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k428 hu a3
   let p1:=fun hu=>k252 a1 hu
   let p2:=fun hu=>k36 hu a1
   let p3:=fun hu=>k329 hu p1 p2
   let p4:=fun hu=>k456 hu a3
   let p5:=fun hu=>k149 a2 hu
   let p6:=nn (fun hu=>k51 hu a0 p5)
   let p7:=fun hu=>k270 hu p6
   let p8:=nn (fun hu=>k41 p7 hu p1)
   let p9:=fun hu=>k274 p8 hu
   let p10:=fun hu=>k152 a2 hu
   let p11:=nn (fun hu=>k64 hu p9 p10)
   let p12:=fun hu=>k123 hu p11
   let p13:=nn (fun hu=>k436 a1 p12 hu)
   let p14:=nn (fun hu=>k451 p13 hu)
   let p15:=fun hu=>k112 p14 hu
   let p16:=fun hu=>k403 hu
   let p17:=nn (fun hu=>k71 p15 hu p16)
   let p18:=fun hu=>k303 hu p17
   let p19:=fun hu=>k106 p14 hu
   let p20:=fun hu=>k394 hu a3 p19
   let p21:=fun hu=>k351 hu p20 p13
   let p22:=fun hu=>k100 p14 hu
   let p23:=fun hu=>k327 hu p22 a3
   let p24:=fun hu=>k458 hu p18 p21 p23 p22
   let p25:=nn (fun hu=>k32 p4 p24 hu)
   let p26:=fun hu=>k77 hu p25
   let p27:=fun hu=>k310 hu
   let p28:=fun hu=>k96 hu a2
   let p29:=nn (fun hu=>k6 hu p27 p28)
   let p30:=fun hu=>k97 p29 hu
   let p31:=fun hu=>k368 hu p30 a0 p0
   k374 p0 p3 p26 p24 p31
  have k460:c 4 = 1 → c 24 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k104 a0 hu
   let p1:=nn (fun hu=>k32 a1 p0 hu)
   let p2:=nn (fun hu=>k410 a0 a1 hu)
   k246 p1 p2
  have k461:c 1 = 1 → c 9 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k456 hu a2
   let p1:=fun hu=>k152 a1 hu
   let p2:=fun hu=>k14 hu a1
   let p3:=fun hu=>k418 hu p1 p2 a0 a2
   let p4:=fun hu=>k460 hu p0
   let p5:=nn (fun hu=>k7 p3 p4 hu)
   let p6:=fun hu=>k105 p5 hu
   let p7:=nn (fun hu=>k32 p0 hu p6)
   let p8:=fun hu=>k245 p7 hu
   let p9:=fun hu=>k76 hu p7
   let p10:=fun hu=>k309 hu
   let p11:=fun hu=>k91 a0 hu
   let p12:=nn (fun hu=>k62 p10 p11 hu)
   let p13:=fun hu=>k81 hu p12
   let p14:=nn (fun hu=>k2 hu p9 p13)
   let p15:=fun hu=>k72 p14 hu
   let p16:=fun hu=>k83 a0 hu
   let p17:=nn (fun hu=>k11 p15 p16 hu)
   let p18:=fun hu=>k137 p17 hu
   let p19:=fun hu=>k401 hu p18 p0
   let p20:=nn (fun hu=>k58 hu p8 p19)
   let p21:=fun hu=>k294 hu p20
   let p22:=fun hu=>k323 hu
   let p23:=nn (fun hu=>k417 p5 hu p1 p2 a2)
   let p24:=nn (fun hu=>k419 hu p23 p0 p19)
   let p25:=fun hu=>k291 p24 hu
   k55 p21 p22 p25
  have k462:c 42 ≠ 2 → c 42 ≠ 1 → c 12 = 0 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k419 hu a2 a3 a0)
   let p1:=nn (fun hu=>k58 hu a1 a0)
   let p2:=fun hu=>k294 hu p1
   let p3:=fun hu=>k323 hu
   let p4:=nn (fun hu=>k55 p2 p3 hu)
   k291 p0 p4
  have k463:c 4 ≠ 0 → c 9 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k456 hu a2
   let p1:=fun hu=>k460 hu p0
   let p2:=nn (fun hu=>k7 a0 p1 hu)
   let p3:=fun hu=>k152 a1 hu
   let p4:=fun hu=>k14 hu a1
   let p5:=nn (fun hu=>k417 p2 hu p3 p4 a2)
   let p6:=fun hu=>k183 p5 hu
   let p7:=nn (fun hu=>k31 p6 hu a2)
   let p8:=fun hu=>k239 p7 hu
   let p9:=fun hu=>k108 p2 hu
   let p10:=nn (fun hu=>k68 hu p8 p9)
   let p11:=fun hu=>k126 hu p10
   let p12:=fun hu=>k451 hu a0
   let p13:=fun hu=>k436 hu p11 p12
   let p14:=fun hu=>k149 a1 hu
   let p15:=fun hu=>k321 hu
   let p16:=fun hu=>k105 p2 hu
   let p17:=nn (fun hu=>k32 p0 hu p16)
   let p18:=fun hu=>k245 p17 hu
   let p19:=nn (fun hu=>k462 hu p18 p5 p0)
   let p20:=nn (fun hu=>k401 p19 hu p0)
   let p21:=fun hu=>k278 hu p20
   let p22:=nn (fun hu=>k43 hu p15 p21)
   let p23:=fun hu=>k143 hu p22
   let p24:=fun hu=>k428 hu a2
   let p25:=nn (fun hu=>k454 hu p13 p14 p23 p24)
   let p26:=fun hu=>k310 hu
   let p27:=fun hu=>k96 hu a1
   let p28:=nn (fun hu=>k6 hu p26 p27)
   let p29:=fun hu=>k97 p28 hu
   let p30:=fun hu=>k461 hu a1 a2
   k455 p25 p29 p14 p23 p30 p24
  have k464:c 9 = 2 → c 23 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k152 a0 hu
   let p1:=fun hu=>k14 hu a0
   let p2:=nn (fun hu=>k463 hu a0 a1)
   let p3:=fun hu=>k106 p2 hu
   let p4:=fun hu=>k394 hu a1 p3
   let p5:=fun hu=>k109 p2 hu
   let p6:=fun hu=>k316 hu
   let p7:=fun hu=>k146 a0 hu
   let p8:=nn (fun hu=>k26 hu p6 p7)
   let p9:=fun hu=>k216 p8 hu
   let p10:=nn (fun hu=>k56 p9 hu p4)
   let p11:=fun hu=>k297 p10 hu
   let p12:=nn (fun hu=>k64 hu p11 p0)
   let p13:=fun hu=>k123 hu p12
   let p14:=fun hu=>k300 p10 hu
   let p15:=nn (fun hu=>k68 p3 p14 hu)
   let p16:=fun hu=>k128 hu p15
   let p17:=nn (fun hu=>k9 p13 hu p16)
   let p18:=fun hu=>k130 p17 hu
   let p19:=nn (fun hu=>k70 p5 p18 hu)
   let p20:=fun hu=>k335 hu p0 p1 p4 p19
   let p21:=fun hu=>k149 a0 hu
   let p22:=fun hu=>k310 hu
   let p23:=fun hu=>k96 hu a0
   let p24:=nn (fun hu=>k6 hu p22 p23)
   let p25:=fun hu=>k97 p24 hu
   let p26:=fun hu=>k345 hu p25 p4 p19
   let p27:=fun hu=>k428 hu a1
   let p28:=fun hu=>k347 hu p26 p27
   let p29:=nn (fun hu=>k454 p20 hu p21 p28 p27)
   k459 p20 p29 a0 a1
  have k465:c 4 = 0 → c 9 ≠ 0 → c 46 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k428 hu a3
   let p1:=fun hu=>k464 hu a3
   let p2:=nn (fun hu=>k13 a1 hu p1)
   let p3:=fun hu=>k151 p2 hu
   let p4:=nn (fun hu=>k64 hu p3 a2)
   let p5:=fun hu=>k109 a0 hu
   let p6:=fun hu=>k123 hu p4
   let p7:=fun hu=>k106 a0 hu
   let p8:=fun hu=>k296 hu p4
   let p9:=fun hu=>k394 hu a3 p7
   let p10:=nn (fun hu=>k56 p8 hu p9)
   let p11:=fun hu=>k300 p10 hu
   let p12:=nn (fun hu=>k68 p7 p11 hu)
   let p13:=fun hu=>k128 hu p12
   let p14:=nn (fun hu=>k9 p6 hu p13)
   let p15:=fun hu=>k130 p14 hu
   let p16:=nn (fun hu=>k70 p5 p15 hu)
   let p17:=nn (fun hu=>k338 p4 hu p16)
   let p18:=fun hu=>k21 hu p17
   let p19:=fun hu=>k103 a0 hu
   let p20:=fun hu=>k112 a0 hu
   let p21:=fun hu=>k400 p9 a2 a1 hu
   let p22:=nn (fun hu=>k71 p20 hu p21)
   let p23:=fun hu=>k303 hu p22
   let p24:=fun hu=>k351 hu p9 p16
   let p25:=fun hu=>k100 a0 hu
   let p26:=fun hu=>k327 hu p25 a3
   let p27:=fun hu=>k458 hu p23 p24 p26 p25
   let p28:=nn (fun hu=>k32 p19 p27 hu)
   let p29:=fun hu=>k77 hu p28
   let p30:=fun hu=>k418 a0 a2 a1 hu a3
   k374 p0 p18 p29 p27 p30
  have k466:c 9 ≠ 0 → c 46 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k465 hu a0 a1 a2
   let p1:=fun hu=>k456 hu a2
   let p2:=fun hu=>k460 hu p1
   let p3:=nn (fun hu=>k7 p0 p2 hu)
   let p4:=fun hu=>k111 p3 hu
   let p5:=nn (fun hu=>k417 p3 hu a1 a0 a2)
   let p6:=fun hu=>k183 p5 hu
   let p7:=nn (fun hu=>k31 p6 hu a2)
   let p8:=fun hu=>k239 p7 hu
   let p9:=fun hu=>k428 hu a2
   let p10:=fun hu=>k464 hu a2
   let p11:=nn (fun hu=>k450 p4 p8 p9 hu p10 p0)
   let p12:=fun hu=>k143 p11 hu
   let p13:=fun hu=>k321 hu
   let p14:=fun hu=>k105 p3 hu
   let p15:=nn (fun hu=>k32 p1 hu p14)
   let p16:=fun hu=>k245 p15 hu
   let p17:=nn (fun hu=>k462 hu p16 p5 p1)
   let p18:=nn (fun hu=>k401 p17 hu p1)
   let p19:=fun hu=>k278 hu p18
   k43 p12 p13 p19
  have k467:c 8 = 0 → c 30 ≠ 1 → c 39 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k347 a0 hu a3)
   let p1:=fun hu=>k196 p0 hu
   let p2:=nn (fun hu=>k41 p1 a1 hu)
   let p3:=fun hu=>k138 a0 hu
   let p4:=nn (fun hu=>k38 p3 hu a3)
   let p5:=fun hu=>k262 p4 hu
   let p6:=nn (fun hu=>k51 a2 p5 hu)
   k272 p2 p6
  have k468:c 1 = 1 → c 33 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k89 a0 hu
   let p1:=nn (fun hu=>k45 hu p0 a1)
   let p2:=fun hu=>k283 p1 hu
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k309 hu
   let p5:=fun hu=>k91 a0 hu
   let p6:=nn (fun hu=>k62 p4 p5 hu)
   let p7:=fun hu=>k305 p6 hu
   k65 p2 p3 p7
  have k469:c 4 ≠ 0 → c 42 ≠ 0 → c 24 = 1 → c 8 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k451 hu a0
   let p1:=fun hu=>k428 hu a4
   let p2:=fun hu=>k464 hu a4
   let p3:=nn (fun hu=>k450 p0 hu p1 a3 p2 a0)
   let p4:=fun hu=>k239 hu p3
   let p5:=nn (fun hu=>k31 hu p4 a4)
   let p6:=fun hu=>k183 hu p5
   let p7:=fun hu=>k104 hu a2
   let p8:=nn (fun hu=>k7 a0 p7 hu)
   let p9:=fun hu=>k102 p8 hu
   let p10:=nn (fun hu=>k18 p6 hu p9)
   let p11:=fun hu=>k327 hu p6 a4
   let p12:=nn (fun hu=>k458 a2 hu a1 p11 p6)
   k187 p10 p12
  have k470:c 42 ≠ 0 → c 24 = 1 → c 23 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k469 hu a0 a1 a3 a2)
   let p1:=fun hu=>k100 p0 hu
   let p2:=fun hu=>k327 hu p1 a2
   let p3:=nn (fun hu=>k458 a1 hu a0 p2 p1)
   let p4:=fun hu=>k112 p0 hu
   let p5:=fun hu=>k357 a1 a0 a2 hu
   let p6:=nn (fun hu=>k71 p4 hu p5)
   k303 p3 p6
  have k471:c 7 ≠ 0 → c 33 = 0 → c 46 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu
   let p1:=fun hu=>k321 hu
   let p2:=nn (fun hu=>k466 hu a2 a3)
   let p3:=fun hu=>k150 p2 hu
   let p4:=nn (fun hu=>k64 p3 hu a2)
   let p5:=fun hu=>k274 hu p4
   let p6:=fun hu=>k280 a1 hu
   let p7:=fun hu=>k428 hu a3
   let p8:=fun hu=>k467 hu p5 p6 p7
   let p9:=fun hu=>k46 a1 hu
   let p10:=fun hu=>k468 hu p9
   let p11:=fun hu=>k328 hu p7 p10 a0
   let p12:=nn (fun hu=>k12 p8 p11 hu)
   let p13:=fun hu=>k144 p12 hu
   let p14:=nn (fun hu=>k43 hu p1 p13)
   let p15:=fun hu=>k277 p14 hu
   let p16:=fun hu=>k88 hu a1
   let p17:=nn (fun hu=>k4 p16 p10 hu)
   let p18:=fun hu=>k84 p17 hu
   let p19:=nn (fun hu=>k11 a0 hu p18)
   let p20:=fun hu=>k136 p19 hu
   let p21:=nn (fun hu=>k66 p15 p20 hu)
   let p22:=fun hu=>k119 hu p21
   let p23:=nn (fun hu=>k8 hu p0 p22)
   let p24:=fun hu=>k456 hu a3
   let p25:=fun hu=>k354 hu a1 p15
   let p26:=nn (fun hu=>k32 p24 hu p25)
   let p27:=nn (fun hu=>k470 hu p26 a3 p8)
   k116 p23 p27
  have k472:c 33 = 0 → c 46 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k456 hu a2
   let p1:=nn (fun hu=>k471 hu a0 a1 a2)
   let p2:=fun hu=>k135 p1 hu
   let p3:=fun hu=>k354 hu a0 p2
   let p4:=nn (fun hu=>k32 p0 hu p3)
   let p5:=fun hu=>k132 p1 hu
   let p6:=nn (fun hu=>k470 hu p4 a2 p5)
   let p7:=fun hu=>k116 hu p6
   let p8:=fun hu=>k311 hu
   let p9:=fun hu=>k248 p4 hu
   let p10:=nn (fun hu=>k66 p2 p9 hu)
   let p11:=fun hu=>k119 hu p10
   k8 p7 p8 p11
  have k473:c 24 = 1 → c 46 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k466 hu a1 a2)
   let p1:=fun hu=>k150 p0 hu
   let p2:=nn (fun hu=>k64 p1 hu a1)
   let p3:=fun hu=>k274 hu p2
   let p4:=fun hu=>k147 p0 hu
   let p5:=fun hu=>k428 hu a2
   let p6:=fun hu=>k467 hu p3 p4 p5
   let p7:=nn (fun hu=>k470 hu a0 a2 p6)
   let p8:=fun hu=>k116 hu p7
   let p9:=fun hu=>k311 hu
   let p10:=nn (fun hu=>k8 p8 p9 hu)
   let p11:=fun hu=>k472 hu a1 a2
   let p12:=fun hu=>k464 hu a2
   let p13:=fun hu=>k434 hu p12 p11
   let p14:=fun hu=>k368 hu p11 p13 p5
   let p15:=nn (fun hu=>k334 p0 hu p11)
   let p16:=fun hu=>k272 hu p15
   let p17:=nn (fun hu=>k41 hu p3 p16)
   let p18:=fun hu=>k196 hu p17
   let p19:=fun hu=>k341 p14 p18 p5 hu
   let p20:=fun hu=>k248 a0 hu
   let p21:=nn (fun hu=>k66 p19 p20 hu)
   k119 p10 p21
  have k474:c 46 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k428 hu a1
   let p1:=fun hu=>k456 hu a1
   let p2:=fun hu=>k473 hu a0 a1
   let p3:=nn (fun hu=>k32 p1 p2 hu)
   let p4:=fun hu=>k77 hu p3
   let p5:=fun hu=>k472 hu a0 a1
   let p6:=fun hu=>k464 hu a1
   let p7:=fun hu=>k434 hu p6 p5
   let p8:=fun hu=>k368 hu p5 p7 p0
   let p9:=nn (fun hu=>k374 p0 hu p4 p2 p8)
   let p10:=nn (fun hu=>k466 hu a0 a1)
   let p11:=fun hu=>k150 p10 hu
   let p12:=nn (fun hu=>k64 p11 hu a0)
   let p13:=fun hu=>k274 hu p12
   let p14:=nn (fun hu=>k334 p10 hu p5)
   let p15:=fun hu=>k272 hu p14
   let p16:=nn (fun hu=>k41 hu p13 p15)
   k196 p9 p16
  have k475:c 33 ≠ 0 → c 24 ≠ 1 → c 8 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k428 hu a3
   let p1:=nn (fun hu=>k474 hu a3)
   let p2:=fun hu=>k275 hu p1
   let p3:=fun hu=>k464 hu a3
   let p4:=fun hu=>k434 hu p3 a0
   let p5:=fun hu=>k438 hu p4 a2 p0
   let p6:=fun hu=>k329 hu p2 p5
   let p7:=fun hu=>k456 hu a3
   let p8:=nn (fun hu=>k32 p7 a1 hu)
   let p9:=fun hu=>k77 hu p8
   let p10:=fun hu=>k368 hu a0 p4 p0
   k374 p0 p6 p9 a1 p10
  have k476:c 24 ≠ 1 → c 8 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k428 hu a2
   let p1:=nn (fun hu=>k475 hu a0 a1 a2)
   let p2:=fun hu=>k46 p1 hu
   let p3:=fun hu=>k468 hu p2
   let p4:=fun hu=>k456 hu a2
   let p5:=nn (fun hu=>k32 p4 a0 hu)
   let p6:=nn (fun hu=>k354 p5 p1 hu)
   let p7:=nn (fun hu=>k331 p0 hu p3 p6)
   let p8:=fun hu=>k330 hu p3 p6
   k437 p7 p8 a1
  have k477:c 8 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k476 hu a0 a1)
   let p1:=fun hu=>k248 p0 hu
   let p2:=nn (fun hu=>k470 hu p0 a1 a0)
   let p3:=fun hu=>k116 hu p2
   let p4:=fun hu=>k311 hu
   let p5:=nn (fun hu=>k8 p3 p4 hu)
   let p6:=fun hu=>k119 p5 hu
   let p7:=nn (fun hu=>k66 hu p1 p6)
   let p8:=fun hu=>k277 hu p7
   let p9:=fun hu=>k321 hu
   let p10:=nn (fun hu=>k43 p8 p9 hu)
   let p11:=fun hu=>k144 hu p10
   let p12:=nn (fun hu=>k12 a0 hu p11)
   let p13:=fun hu=>k428 hu a1
   let p14:=fun hu=>k135 hu p7
   let p15:=nn (fun hu=>k328 p12 p13 hu p14)
   let p16:=nn (fun hu=>k468 p15 hu)
   let p17:=fun hu=>k282 p16 hu
   let p18:=fun hu=>k139 p12 hu
   let p19:=nn (fun hu=>k38 hu p18 p13)
   let p20:=fun hu=>k261 p19 hu
   let p21:=fun hu=>k464 hu a1
   let p22:=fun hu=>k46 hu p16
   k340 p17 p20 p21 p22
  have k478:c 23 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k477 hu a0)
   let p1:=fun hu=>k143 p0 hu
   let p2:=fun hu=>k321 hu
   let p3:=nn (fun hu=>k43 p1 p2 hu)
   let p4:=fun hu=>k278 p3 hu
   let p5:=fun hu=>k456 hu a0
   let p6:=fun hu=>k401 hu p4 p5
   let p7:=fun hu=>k428 hu a0
   let p8:=nn (fun hu=>k347 p0 hu p7)
   let p9:=nn (fun hu=>k474 hu a0)
   let p10:=fun hu=>k275 hu p9
   let p11:=nn (fun hu=>k329 p8 p10 hu)
   let p12:=fun hu=>k120 hu p11
   let p13:=fun hu=>k125 hu p9
   let p14:=nn (fun hu=>k9 p12 hu p13)
   let p15:=fun hu=>k130 p14 hu
   let p16:=fun hu=>k228 hu p11
   let p17:=fun hu=>k317 hu
   let p18:=nn (fun hu=>k29 p16 p17 hu)
   let p19:=fun hu=>k232 p18 hu
   let p20:=nn (fun hu=>k70 hu p15 p19)
   let p21:=fun hu=>k109 hu p20
   let p22:=fun hu=>k460 hu p5
   let p23:=nn (fun hu=>k7 p21 p22 hu)
   let p24:=fun hu=>k105 p23 hu
   let p25:=nn (fun hu=>k32 p5 hu p24)
   let p26:=fun hu=>k245 p25 hu
   let p27:=fun hu=>k462 p6 p26 hu p5
   let p28:=fun hu=>k102 p23 hu
   let p29:=nn (fun hu=>k18 p27 hu p28)
   let p30:=fun hu=>k127 p14 hu
   let p31:=fun hu=>k108 p23 hu
   let p32:=nn (fun hu=>k68 hu p30 p31)
   let p33:=fun hu=>k238 hu p32
   let p34:=nn (fun hu=>k31 p33 hu a0)
   k184 p29 p34
  have k479:c 12 = 2 → False :=fun a0=>
   let p0:=fun hu=>k185 a0 hu
   k478 p0
  have k480:c 15 = 2 → False :=fun a0=>
   let p0:=fun hu=>k205 a0 hu
   k478 p0
  have k481:c 50 = 2 → False :=fun a0=>
   let p0:=fun hu=>k240 hu a0
   k478 p0
  have k482:c 15 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k313 hu
   let p1:=fun hu=>k480 hu
   k23 a0 p0 p1
  have k483:c 19 = 0 → False :=fun a0=>
   let p0:=fun hu=>k202 hu a0
   k482 p0
  have k484:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k57 a0 hu
   let p1:=fun hu=>k299 a0 hu
   let p2:=fun hu=>k387 hu p0 p1
   k478 p2
  have k485:c 24 = 1 → c 48 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k245 a0 hu
   let p1:=fun hu=>k33 hu a0
   let p2:=fun hu=>k401 hu a1 p1
   let p3:=nn (fun hu=>k58 hu p0 p2)
   let p4:=fun hu=>k294 hu p3
   let p5:=fun hu=>k323 hu
   let p6:=nn (fun hu=>k55 p4 p5 hu)
   let p7:=fun hu=>k291 hu p6
   let p8:=fun hu=>k483 hu
   let p9:=fun hu=>k405 hu p7 p8
   let p10:=fun hu=>k462 p2 p0 hu p1
   let p11:=fun hu=>k479 hu
   let p12:=nn (fun hu=>k18 p10 hu p11)
   let p13:=fun hu=>k181 p12 hu
   let p14:=nn (fun hu=>k27 p8 p13 hu)
   let p15:=fun hu=>k168 hu p14
   let p16:=nn (fun hu=>k17 hu p9 p15)
   let p17:=fun hu=>k172 p16 hu
   let p18:=fun hu=>k175 p16 hu
   let p19:=fun hu=>k412 hu p18
   let p20:=fun hu=>k415 hu p19 p1 p2
   let p21:=fun hu=>k162 hu p3
   let p22:=fun hu=>k411 hu p9 p7 p21
   k50 p17 p20 p22
  have k486:c 42 = 0 → False :=fun a0=>
   let p0:=fun hu=>k294 hu a0
   let p1:=fun hu=>k323 hu
   let p2:=nn (fun hu=>k55 p0 p1 hu)
   let p3:=fun hu=>k291 hu p2
   let p4:=fun hu=>k483 hu
   let p5:=fun hu=>k405 hu p3 p4
   let p6:=fun hu=>k60 a0 hu
   let p7:=fun hu=>k59 a0 hu
   let p8:=fun hu=>k244 hu a0
   let p9:=fun hu=>k462 p6 p7 hu p8
   let p10:=fun hu=>k479 hu
   let p11:=nn (fun hu=>k18 p9 hu p10)
   let p12:=fun hu=>k181 p11 hu
   let p13:=nn (fun hu=>k27 p4 p12 hu)
   let p14:=fun hu=>k168 hu p13
   let p15:=nn (fun hu=>k17 hu p5 p14)
   let p16:=fun hu=>k172 p15 hu
   let p17:=fun hu=>k175 p15 hu
   let p18:=fun hu=>k412 hu p17
   let p19:=fun hu=>k415 hu p18 p8 p6
   let p20:=fun hu=>k162 hu a0
   let p21:=fun hu=>k411 hu p5 p3 p20
   k50 p16 p19 p21
  have k487:c 11 = 0 → c 42 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k486 hu
   let p1:=fun hu=>k172 a0 hu
   let p2:=fun hu=>k175 a0 hu
   let p3:=fun hu=>k412 hu p2
   let p4:=fun hu=>k415 hu p3 a2 a1
   let p5:=nn (fun hu=>k50 p1 p4 hu)
   let p6:=fun hu=>k161 hu p5
   k416 p0 p6 p4 a2 a1
  have k488:c 24 ≠ 0 → c 48 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k485 hu a1
   let p1:=nn (fun hu=>k32 a0 p0 hu)
   let p2:=fun hu=>k486 hu
   let p3:=fun hu=>k401 hu a1 a0
   let p4:=fun hu=>k487 hu p3 a0
   let p5:=fun hu=>k483 hu
   let p6:=fun hu=>k410 hu a0 p3
   let p7:=fun hu=>k105 hu p1
   let p8:=nn (fun hu=>k7 hu p6 p7)
   let p9:=fun hu=>k100 p8 hu
   let p10:=fun hu=>k479 hu
   let p11:=nn (fun hu=>k18 p9 hu p10)
   let p12:=fun hu=>k181 p11 hu
   let p13:=nn (fun hu=>k27 p5 p12 hu)
   let p14:=fun hu=>k168 hu p13
   let p15:=nn (fun hu=>k17 p4 hu p14)
   let p16:=fun hu=>k173 p15 hu
   let p17:=nn (fun hu=>k371 p1 p2 hu p16)
   let p18:=nn (fun hu=>k405 p15 hu p5)
   k158 p17 p18
  have k489:c 8 = 0 → False :=fun a0=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k143 a0 hu
   let p2:=fun hu=>k321 hu
   let p3:=nn (fun hu=>k43 p1 p2 hu)
   let p4:=fun hu=>k278 p3 hu
   let p5:=nn (fun hu=>k488 hu p4)
   let p6:=fun hu=>k75 hu p5
   let p7:=fun hu=>k132 hu a0
   let p8:=fun hu=>k247 p5 hu
   let p9:=nn (fun hu=>k66 p8 hu p4)
   let p10:=fun hu=>k136 hu p9
   let p11:=nn (fun hu=>k11 p7 p10 hu)
   let p12:=fun hu=>k74 hu p11
   let p13:=nn (fun hu=>k2 p6 hu p12)
   let p14:=fun hu=>k78 p13 hu
   let p15:=nn (fun hu=>k49 p0 p14 hu)
   let p16:=fun hu=>k241 p5 hu
   let p17:=nn (fun hu=>k442 p15 hu p16)
   let p18:=fun hu=>k175 hu p17
   let p19:=fun hu=>k483 hu
   let p20:=fun hu=>k186 hu p17
   let p21:=fun hu=>k479 hu
   let p22:=nn (fun hu=>k18 p20 hu p21)
   let p23:=fun hu=>k181 p22 hu
   let p24:=nn (fun hu=>k27 p19 p23 hu)
   let p25:=fun hu=>k168 hu p24
   let p26:=nn (fun hu=>k17 p18 hu p25)
   let p27:=fun hu=>k173 p26 hu
   let p28:=fun hu=>k289 hu p15
   let p29:=fun hu=>k407 hu p28
   let p30:=nn (fun hu=>k47 p16 hu p28)
   let p31:=fun hu=>k256 hu p30
   let p32:=nn (fun hu=>k37 p29 p31 hu)
   let p33:=fun hu=>k259 p32 hu
   let p34:=nn (fun hu=>k50 hu p27 p33)
   let p35:=fun hu=>k159 hu p34
   let p36:=fun hu=>k154 hu p30
   let p37:=nn (fun hu=>k405 p26 hu p19)
   let p38:=fun hu=>k158 hu p37
   k15 p35 p36 p38
  have k490:c 39 ≠ 1 → c 39 ≠ 0 → c 27 ≠ 2 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k478 hu)
   let p1:=fun hu=>k451 hu a3
   let p2:=fun hu=>k489 hu
   let p3:=nn (fun hu=>k51 a1 a0 hu)
   let p4:=fun hu=>k149 hu p3
   let p5:=nn (fun hu=>k450 p1 hu a2 p2 p4 a3)
   let p6:=fun hu=>k69 hu p5
   let p7:=nn (fun hu=>k387 p0 hu p6)
   let p8:=fun hu=>k298 p7 hu
   let p9:=fun hu=>k484 hu
   let p10:=fun hu=>k448 hu p8 p9
   let p11:=nn (fun hu=>k13 p10 hu p4)
   let p12:=fun hu=>k438 hu a0 p2 a2
   let p13:=fun hu=>k272 hu p3
   let p14:=fun hu=>k127 hu p5
   let p15:=fun hu=>k385 hu p12 p13 p14
   let p16:=nn (fun hu=>k64 p15 hu p8)
   k151 p11 p16
  have k491:c 35 ≠ 2 → c 26 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k407 hu a0
   let p1:=nn (fun hu=>k47 a2 hu a0)
   let p2:=fun hu=>k256 hu p1
   k37 p0 p2 a1
  have k492:c 39 = 1 → c 0 = 2 → c 4 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k148 hu a0
   let p1:=fun hu=>k54 a0 hu
   let p2:=fun hu=>k489 hu
   let p3:=fun hu=>k309 hu
   let p4:=fun hu=>k81 a1 hu
   let p5:=nn (fun hu=>k62 p3 hu p4)
   let p6:=fun hu=>k91 hu p5
   let p7:=fun hu=>k74 a1 hu
   let p8:=fun hu=>k376 hu p2 p7 p6
   let p9:=nn (fun hu=>k455 a0 hu p1 p2 p6 p8)
   let p10:=fun hu=>k97 hu p9
   let p11:=fun hu=>k310 hu
   let p12:=nn (fun hu=>k6 p10 p11 hu)
   let p13:=fun hu=>k96 p12 hu
   let p14:=nn (fun hu=>k13 hu p0 p13)
   let p15:=fun hu=>k145 p14 hu
   let p16:=fun hu=>k316 hu
   let p17:=nn (fun hu=>k26 p15 p16 hu)
   let p18:=nn (fun hu=>k478 hu)
   let p19:=fun hu=>k451 hu a2
   let p20:=nn (fun hu=>k450 p19 hu p8 p2 p13 a2)
   let p21:=fun hu=>k69 hu p20
   let p22:=nn (fun hu=>k387 p18 hu p21)
   k217 p17 p22
  have k493:c 0 = 2 → c 4 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k478 hu)
   let p1:=fun hu=>k492 hu a0 a1
   let p2:=fun hu=>k489 hu
   let p3:=fun hu=>k74 a0 hu
   let p4:=fun hu=>k309 hu
   let p5:=fun hu=>k81 a0 hu
   let p6:=nn (fun hu=>k62 p4 hu p5)
   let p7:=fun hu=>k91 hu p6
   let p8:=fun hu=>k376 hu p2 p3 p7
   let p9:=nn (fun hu=>k490 p1 hu p8 a1)
   let p10:=fun hu=>k53 p9 hu
   let p11:=nn (fun hu=>k454 p1 hu p10 p2 p8)
   let p12:=fun hu=>k451 hu a1
   let p13:=nn (fun hu=>k436 p11 hu p12)
   let p14:=fun hu=>k126 p13 hu
   let p15:=nn (fun hu=>k387 p0 hu p14)
   let p16:=fun hu=>k123 p13 hu
   let p17:=fun hu=>k270 hu p9
   let p18:=fun hu=>k439 hu p1 p2 p8
   let p19:=nn (fun hu=>k41 p17 hu p18)
   let p20:=fun hu=>k274 p19 hu
   let p21:=nn (fun hu=>k64 p16 p20 hu)
   k298 p15 p21
  have k494:c 11 = 1 → c 10 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k50 hu p0 a2)
   let p2:=fun hu=>k159 hu p1
   let p3:=nn (fun hu=>k15 p2 a1 hu)
   let p4:=fun hu=>k483 hu
   let p5:=nn (fun hu=>k405 a0 hu p4)
   k158 p3 p5
  have k495:c 24 = 0 → False :=fun a0=>
   let p0:=fun hu=>k483 hu
   let p1:=fun hu=>k308 hu
   let p2:=fun hu=>k75 hu a0
   let p3:=fun hu=>k103 hu a0
   let p4:=fun hu=>k493 hu p3
   let p5:=nn (fun hu=>k2 p2 hu p4)
   let p6:=fun hu=>k78 p5 hu
   let p7:=nn (fun hu=>k49 p1 p6 hu)
   let p8:=fun hu=>k241 a0 hu
   let p9:=nn (fun hu=>k442 p7 hu p8)
   let p10:=fun hu=>k186 hu p9
   let p11:=fun hu=>k479 hu
   let p12:=nn (fun hu=>k18 p10 hu p11)
   let p13:=fun hu=>k181 p12 hu
   let p14:=fun hu=>k175 hu p9
   let p15:=fun hu=>k289 hu p7
   let p16:=nn (fun hu=>k47 p8 hu p15)
   let p17:=fun hu=>k154 hu p16
   let p18:=nn (fun hu=>k491 p15 hu p8)
   let p19:=fun hu=>k259 p18 hu
   let p20:=fun hu=>k494 hu p17 p19
   let p21:=nn (fun hu=>k17 p14 p20 hu)
   let p22:=fun hu=>k168 p21 hu
   k27 p0 p13 p22
  have k496:c 7 = 2 → False :=fun a0=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=nn (fun hu=>k488 hu p0)
   k495 p1
  have k497:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k34 hu a0
   let p1:=fun hu=>k249 a0 hu
   k488 p0 p1
  have k498:c 24 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k495 hu
   let p1:=fun hu=>k497 hu
   k32 p0 a0 p1
  have k499:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k76 a0 hu
   k498 p0
  have k500:c 39 = 0 → c 4 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k478 hu)
   let p1:=fun hu=>k52 a0 hu
   let p2:=fun hu=>k53 a0 hu
   let p3:=fun hu=>k489 hu
   let p4:=fun hu=>k496 hu
   let p5:=fun hu=>k499 hu
   let p6:=fun hu=>k493 hu a1
   let p7:=nn (fun hu=>k2 hu p5 p6)
   let p8:=fun hu=>k72 p7 hu
   let p9:=nn (fun hu=>k11 p8 hu p4)
   let p10:=fun hu=>k83 hu p9
   let p11:=fun hu=>k376 hu p3 p4 p10
   let p12:=nn (fun hu=>k454 p1 hu p2 p3 p11)
   let p13:=fun hu=>k451 hu a1
   let p14:=nn (fun hu=>k436 p12 hu p13)
   let p15:=fun hu=>k126 p14 hu
   let p16:=nn (fun hu=>k387 p0 hu p15)
   let p17:=fun hu=>k123 p14 hu
   let p18:=fun hu=>k270 hu a0
   let p19:=fun hu=>k439 hu p1 p3 p11
   let p20:=nn (fun hu=>k41 p18 hu p19)
   let p21:=fun hu=>k274 p20 hu
   let p22:=nn (fun hu=>k64 p17 p21 hu)
   k298 p16 p22
  have k501:c 4 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k500 hu a0
   let p1:=fun hu=>k489 hu
   let p2:=fun hu=>k496 hu
   let p3:=fun hu=>k499 hu
   let p4:=fun hu=>k493 hu a0
   let p5:=nn (fun hu=>k2 hu p3 p4)
   let p6:=fun hu=>k72 p5 hu
   let p7:=nn (fun hu=>k11 p6 hu p2)
   let p8:=fun hu=>k83 hu p7
   let p9:=fun hu=>k376 hu p1 p2 p8
   let p10:=nn (fun hu=>k490 hu p0 p9 a0)
   let p11:=fun hu=>k148 hu p10
   let p12:=fun hu=>k54 p10 hu
   let p13:=nn (fun hu=>k455 p10 hu p12 p1 p8 p9)
   let p14:=fun hu=>k97 hu p13
   let p15:=fun hu=>k310 hu
   let p16:=nn (fun hu=>k6 p14 p15 hu)
   let p17:=fun hu=>k96 p16 hu
   let p18:=nn (fun hu=>k13 hu p11 p17)
   let p19:=fun hu=>k145 p18 hu
   let p20:=fun hu=>k316 hu
   let p21:=nn (fun hu=>k26 p19 p20 hu)
   let p22:=nn (fun hu=>k478 hu)
   let p23:=fun hu=>k451 hu a0
   let p24:=nn (fun hu=>k450 p23 hu p9 p1 p17 a0)
   let p25:=fun hu=>k69 hu p24
   let p26:=nn (fun hu=>k387 p22 hu p25)
   k217 p21 p26
  have k502:c 50 = 0 → False :=fun a0=>
   let p0:=fun hu=>k106 hu a0
   k501 p0
  have k503:c 50 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k502 hu
   let p1:=fun hu=>k481 hu
   k68 p0 a0 p1
  have k504:c 41 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k484 hu
   let p1:=nn (fun hu=>k56 p0 hu a0)
   let p2:=nn (fun hu=>k503 hu)
   k300 p1 p2
  have k505:c 6 = 1 → False :=fun a0=>
   let p0:=fun hu=>k127 a0 hu
   k503 p0
  have k506:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k217 a0 hu
   k504 p0
  have k507:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k298 hu a0
   k504 p0
  have k508:c 18 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k316 hu
   let p1:=fun hu=>k506 hu
   k26 a0 p0 p1
  have k509:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k145 a0 hu
   k508 p0
  have k510:c 1 = 1 → False :=fun a0=>
   let p0:=fun hu=>k83 a0 hu
   let p1:=fun hu=>k496 hu
   let p2:=nn (fun hu=>k11 hu p0 p1)
   let p3:=fun hu=>k72 hu p2
   let p4:=fun hu=>k499 hu
   let p5:=fun hu=>k309 hu
   let p6:=fun hu=>k91 a0 hu
   let p7:=nn (fun hu=>k62 p5 p6 hu)
   let p8:=fun hu=>k81 hu p7
   k2 p3 p4 p8
  have k511:c 27 = 2 → False :=fun a0=>
   let p0:=fun hu=>k489 hu
   let p1:=fun hu=>k496 hu
   let p2:=fun hu=>k510 hu
   k376 a0 p0 p1 p2
  have k512:c 39 ≠ 2 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k310 hu
   let p1:=fun hu=>k509 hu
   let p2:=fun hu=>k148 hu a1
   let p3:=nn (fun hu=>k13 p1 p2 hu)
   let p4:=fun hu=>k96 hu p3
   let p5:=nn (fun hu=>k6 hu p0 p4)
   let p6:=fun hu=>k489 hu
   let p7:=fun hu=>k510 hu
   let p8:=fun hu=>k511 hu
   let p9:=nn (fun hu=>k455 a1 hu a0 p6 p7 p8)
   k97 p5 p9
  have k513:c 39 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k51 a1 hu a0)
   k512 a0 p0
  have k514:c 39 = 2 → False :=fun a0=>
   let p0:=fun hu=>k509 hu
   let p1:=fun hu=>k149 hu a0
   let p2:=nn (fun hu=>k13 p0 hu p1)
   let p3:=fun hu=>k151 p2 hu
   let p4:=fun hu=>k507 hu
   let p5:=nn (fun hu=>k64 hu p3 p4)
   let p6:=fun hu=>k54 hu a0
   let p7:=fun hu=>k489 hu
   let p8:=fun hu=>k263 hu a0
   let p9:=fun hu=>k438 hu p6 p7 p8
   let p10:=fun hu=>k272 hu a0
   let p11:=fun hu=>k505 hu
   k385 p5 p9 p10 p11
  have k515:c 27 = 0 → False :=fun a0=>
   let p0:=fun hu=>k261 a0 hu
   let p1:=nn (fun hu=>k513 hu p0)
   k514 p1
  have k516:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k270 a0 hu
   let p1:=nn (fun hu=>k513 hu p0)
   k514 p1
  have k517:c 25 = 0 → False :=fun a0=>
   let p0:=fun hu=>k515 hu
   let p1:=fun hu=>k511 hu
   let p2:=nn (fun hu=>k38 p0 hu p1)
   let p3:=fun hu=>k212 hu a0
   let p4:=fun hu=>k315 hu
   let p5:=nn (fun hu=>k25 p3 p4 hu)
   let p6:=fun hu=>k190 hu p5
   let p7:=fun hu=>k489 hu
   k437 p2 p6 p7
  have k518:c 30 = 2 → False :=fun a0=>
   let p0:=fun hu=>k515 hu
   let p1:=fun hu=>k511 hu
   let p2:=nn (fun hu=>k38 p0 hu p1)
   let p3:=fun hu=>k198 hu a0
   let p4:=fun hu=>k489 hu
   k437 p2 p3 p4
  have k519:c 25 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k517 hu
   let p1:=nn (fun hu=>k35 p0 hu a0)
   let p2:=fun hu=>k516 hu
   let p3:=fun hu=>k518 hu
   let p4:=nn (fun hu=>k41 p2 hu p3)
   k251 p1 p4
  have k520:c 30 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k516 hu
   let p1:=fun hu=>k518 hu
   k41 p0 a0 p1
  have k521:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k123 hu a0
   let p1:=fun hu=>k505 hu
   let p2:=nn (fun hu=>k9 p0 p1 hu)
   let p3:=nn (fun hu=>k519 hu)
   k122 p2 p3
  have k522:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k274 hu a0
   k520 p0
  have k523:False :=
   let p0:=fun hu=>k521 hu
   let p1:=fun hu=>k522 hu
   let p2:=fun hu=>k507 hu
   k64 p0 p1 p2
  exact k523
