import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27644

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

end PEqualNP.Outside.L_lib_27644

open PEqualNP.Outside.L_lib_27644 in
theorem PEqualNP.Outside.L_lib_27644 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 22), (0, 26), (0, 30), (0, 43), (1, 4), (1, 24), (1, 44), (1, 46), (1, 49), (2, 6), (2, 7), (2, 18), (2, 48), (3, 20), (3, 22), (3, 43), (3, 48), (4, 28), (4, 40), (4, 52), (5, 10), (5, 14), (5, 16), (5, 27), (6, 40), (6, 47), (6, 51), (7, 11), (7, 26), (7, 30), (8, 9), (8, 36), (8, 38), (8, 52), (9, 12), (9, 31), (9, 42), (10, 35), (10, 39), (10, 41), (11, 18), (11, 20), (11, 21), (12, 33), (12, 34), (13, 18), (13, 21), (13, 23), (14, 19), (14, 41), (14, 44), (15, 29), (15, 45), (15, 50), (15, 53), (16, 32), (16, 35), (16, 37), (17, 19), (17, 38), (17, 44), (17, 46), (18, 31), (18, 41), (18, 44), (19, 27), (19, 49), (20, 26), (20, 51), (21, 47), (21, 51), (22, 26), (22, 43), (23, 40), (23, 47), (24, 28), (24, 37), (24, 53), (25, 32), (25, 37), (25, 50), (25, 53), (26, 52), (27, 28), (27, 37), (28, 49), (29, 36), (29, 38), (29, 46), (30, 43), (30, 48), (31, 34), (31, 52), (32, 33), (33, 35), (33, 39), (33, 42), (33, 45), (33, 50), (34, 39), (34, 41), (36, 42), (36, 45), (38, 49), (46, 53), (48, 51), (49, 52)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 0) (col0 43) (col0 n)
  have h : ∀ e ∈ [(0, 22), (0, 26), (0, 30), (0, 43), (1, 4), (1, 24), (1, 44), (1, 46), (1, 49), (2, 6), (2, 7), (2, 18), (2, 48), (3, 20), (3, 22), (3, 43), (3, 48), (4, 28), (4, 40), (4, 52), (5, 10), (5, 14), (5, 16), (5, 27), (6, 40), (6, 47), (6, 51), (7, 11), (7, 26), (7, 30), (8, 9), (8, 36), (8, 38), (8, 52), (9, 12), (9, 31), (9, 42), (10, 35), (10, 39), (10, 41), (11, 18), (11, 20), (11, 21), (12, 33), (12, 34), (13, 18), (13, 21), (13, 23), (14, 19), (14, 41), (14, 44), (15, 29), (15, 45), (15, 50), (15, 53), (16, 32), (16, 35), (16, 37), (17, 19), (17, 38), (17, 44), (17, 46), (18, 31), (18, 41), (18, 44), (19, 27), (19, 49), (20, 26), (20, 51), (21, 47), (21, 51), (22, 26), (22, 43), (23, 40), (23, 47), (24, 28), (24, 37), (24, 53), (25, 32), (25, 37), (25, 50), (25, 53), (26, 52), (27, 28), (27, 37), (28, 49), (29, 36), (29, 38), (29, 46), (30, 43), (30, 48), (31, 34), (31, 52), (32, 33), (33, 35), (33, 39), (33, 42), (33, 45), (33, 50), (34, 39), (34, 41), (36, 42), (36, 45), (38, 49), (46, 53), (48, 51), (49, 52)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 43) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 0 = 0 := perm_left (col0 0) (col0 43)
  have cv0 : c 43 = 1 := perm_right (col0 0) (col0 43) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have k0 : c 0 ≠ 0 → False := fun h => h cu0
  have k1 : c 43 ≠ 1 → False := fun h => h cv0
  have k2 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k3 : c 1 = 0 → c 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k9 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k10 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k13 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k14 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k15 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k18 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k20 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k21 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k22 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k23 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k24 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k25 : c 17 = 1 → c 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k26 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k27 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k28 : c 19 = 0 → c 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k29 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k30 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k31 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k32 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k33 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k34 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k35 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k36 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k37 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k38 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k39 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k40 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k41 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k42 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k43 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k44 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k45 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k46 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k47 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k48 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k49 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k51 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k52 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k53 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k54 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k56 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k57 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k59 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k60 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k61 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k62 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k63 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k64 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k65 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k66 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k67 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k68 : c 49 = 0 → c 49 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k69 : c 49 = 0 → c 49 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k70 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k71 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k72 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k73 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k74 : c 19 = 0 → c 49 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k75 : c 19 = 1 → c 49 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k76 : c 19 = 2 → c 49 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k77 : c 20 = 1 → c 26 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k78 : c 3 = 1 → c 43 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k79 : c 2 = 2 → c 6 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k80 : c 49 = 0 → c 52 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k81 : c 49 = 2 → c 52 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k82 : c 16 = 0 → c 32 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k83 : c 16 = 1 → c 32 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k84 : c 16 = 2 → c 32 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k85 : c 0 = 0 → c 26 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k86 : c 23 = 0 → c 47 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k87 : c 17 = 0 → c 19 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k88 : c 17 = 1 → c 19 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k89 : c 17 = 2 → c 19 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k90 : c 27 = 0 → c 28 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k91 : c 27 = 1 → c 28 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k92 : c 27 = 2 → c 28 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k93 : c 6 = 0 → c 51 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k94 : c 8 = 0 → c 52 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k95 : c 8 = 2 → c 52 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k96 : c 36 = 0 → c 42 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k97 : c 36 = 1 → c 42 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k98 : c 36 = 2 → c 42 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k99 : c 11 = 1 → c 21 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k100 : c 25 = 0 → c 32 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k101 : c 25 = 1 → c 32 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k102 : c 25 = 2 → c 32 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k103 : c 10 = 0 → c 35 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k104 : c 10 = 1 → c 35 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k105 : c 10 = 2 → c 35 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k106 : c 14 = 0 → c 41 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k107 : c 14 = 1 → c 41 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k108 : c 14 = 2 → c 41 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k109 : c 15 = 0 → c 45 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k110 : c 15 = 1 → c 45 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k111 : c 15 = 2 → c 45 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k112 : c 25 = 0 → c 37 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k113 : c 25 = 1 → c 37 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k114 : c 25 = 2 → c 37 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k115 : c 17 = 0 → c 38 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k116 : c 17 = 1 → c 38 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k117 : c 17 = 2 → c 38 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k118 : c 8 = 0 → c 38 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k119 : c 8 = 1 → c 38 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k120 : c 8 = 2 → c 38 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k121 : c 25 = 0 → c 50 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k122 : c 25 = 1 → c 50 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k123 : c 25 = 2 → c 50 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k124 : c 11 = 2 → c 20 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k125 : c 23 = 2 → c 40 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k126 : c 20 = 2 → c 51 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k127 : c 17 = 1 → c 44 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k128 : c 17 = 2 → c 44 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k129 : c 1 = 0 → c 49 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k130 : c 1 = 1 → c 49 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k131 : c 1 = 2 → c 49 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k132 : c 5 = 0 → c 14 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k133 : c 5 = 1 → c 14 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k134 : c 5 = 2 → c 14 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k135 : c 12 = 0 → c 34 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k136 : c 12 = 1 → c 34 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k137 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k138 : c 8 = 0 → c 9 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k139 : c 8 = 1 → c 9 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k140 : c 8 = 2 → c 9 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k141 : c 19 = 0 → c 27 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k142 : c 19 = 1 → c 27 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k143 : c 19 = 2 → c 27 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k144 : c 2 = 0 → c 7 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k145 : c 13 = 0 → c 18 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k146 : c 17 = 0 → c 46 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k147 : c 17 = 1 → c 46 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k148 : c 17 = 2 → c 46 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k149 : c 34 = 0 → c 39 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k150 : c 34 = 1 → c 39 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k151 : c 34 = 2 → c 39 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k152 : c 27 = 0 → c 37 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k153 : c 27 = 1 → c 37 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k154 : c 27 = 2 → c 37 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k155 : c 1 = 1 → c 44 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k156 : c 1 = 2 → c 44 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k157 : c 13 = 1 → c 23 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k158 : c 14 = 0 → c 44 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k159 : c 14 = 1 → c 44 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k160 : c 14 = 2 → c 44 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k161 : c 28 = 0 → c 49 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k162 : c 28 = 1 → c 49 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k163 : c 28 = 2 → c 49 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k164 : c 48 = 1 → c 51 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k165 : c 16 = 0 → c 35 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k166 : c 16 = 1 → c 35 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k167 : c 16 = 2 → c 35 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k168 : c 30 = 2 → c 48 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k169 : c 18 = 0 → c 41 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k170 : c 9 = 0 → c 42 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k171 : c 9 = 1 → c 42 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k172 : c 9 = 2 → c 42 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k173 : c 5 = 0 → c 27 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k174 : c 5 = 1 → c 27 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k175 : c 5 = 2 → c 27 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k176 : c 10 = 0 → c 41 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k177 : c 10 = 1 → c 41 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k178 : c 10 = 2 → c 41 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k179 : c 11 = 1 → c 18 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k180 : c 4 = 0 → c 40 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k181 : c 21 = 0 → c 51 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k182 : c 1 = 0 → c 24 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k183 : c 1 = 1 → c 24 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k184 : c 1 = 2 → c 24 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k185 : c 6 = 1 → c 40 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k186 : c 1 = 0 → c 46 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k187 : c 1 = 1 → c 46 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k188 : c 1 = 2 → c 46 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k189 : c 9 = 0 → c 12 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k190 : c 9 = 1 → c 12 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k191 : c 9 = 2 → c 12 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k192 : c 33 = 0 → c 42 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k193 : c 33 = 1 → c 42 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k194 : c 33 = 2 → c 42 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k195 : c 13 = 2 → c 21 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k196 : c 0 = 0 → c 30 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k197 : c 15 = 0 → c 29 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k198 : c 15 = 1 → c 29 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k199 : c 15 = 2 → c 29 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k200 : c 3 = 0 → c 48 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k201 : c 10 = 0 → c 39 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k202 : c 10 = 1 → c 39 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k203 : c 10 = 2 → c 39 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k204 : c 18 = 0 → c 31 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k205 : c 22 = 1 → c 43 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k206 : c 5 = 0 → c 16 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k207 : c 5 = 1 → c 16 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k208 : c 5 = 2 → c 16 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k209 : c 2 = 1 → c 48 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k210 : c 14 = 0 → c 19 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k211 : c 14 = 1 → c 19 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k212 : c 14 = 2 → c 19 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k213 : c 29 = 0 → c 46 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k214 : c 29 = 1 → c 46 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k215 : c 29 = 2 → c 46 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k216 : c 33 = 0 → c 45 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k217 : c 33 = 1 → c 45 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k218 : c 33 = 2 → c 45 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k219 : c 26 = 1 → c 52 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k220 : c 29 = 0 → c 38 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k221 : c 29 = 1 → c 38 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k222 : c 29 = 2 → c 38 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k223 : c 4 = 2 → c 52 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k224 : c 24 = 0 → c 37 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k225 : c 24 = 1 → c 37 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k226 : c 24 = 2 → c 37 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k227 : c 12 = 0 → c 33 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k228 : c 12 = 1 → c 33 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k229 : c 12 = 2 → c 33 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k230 : c 31 = 1 → c 34 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k231 : c 31 = 2 → c 34 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k232 : c 5 = 0 → c 10 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k233 : c 5 = 1 → c 10 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k234 : c 5 = 2 → c 10 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k235 : c 0 = 0 → c 22 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k236 : c 36 = 0 → c 45 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k237 : c 36 = 1 → c 45 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k238 : c 36 = 2 → c 45 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k239 : c 31 = 2 → c 52 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k240 : c 16 = 0 → c 37 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k241 : c 16 = 1 → c 37 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k242 : c 16 = 2 → c 37 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k243 : c 34 = 1 → c 41 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k244 : c 34 = 2 → c 41 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k245 : c 15 = 0 → c 50 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k246 : c 15 = 1 → c 50 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k247 : c 15 = 2 → c 50 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k248 : c 33 = 0 → c 39 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k249 : c 33 = 1 → c 39 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k250 : c 33 = 2 → c 39 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k251 : c 6 = 1 → c 47 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k252 : c 22 = 2 → c 26 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k253 : c 30 = 1 → c 43 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k254 : c 24 = 0 → c 53 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k255 : c 24 = 1 → c 53 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k256 : c 24 = 2 → c 53 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k257 : c 18 = 0 → c 44 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k258 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k259 : c 7 = 0 → c 11 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k260 : c 32 = 0 → c 33 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k261 : c 32 = 1 → c 33 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k262 : c 32 = 2 → c 33 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k263 : c 46 = 0 → c 53 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k264 : c 46 = 1 → c 53 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k265 : c 46 = 2 → c 53 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k266 : c 1 = 1 → c 4 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k267 : c 15 = 0 → c 53 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k268 : c 15 = 1 → c 53 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k269 : c 15 = 2 → c 53 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k270 : c 24 = 0 → c 28 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k271 : c 24 = 1 → c 28 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k272 : c 24 = 2 → c 28 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k273 : c 2 = 2 → c 18 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k274 : c 21 = 2 → c 47 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k275 : c 33 = 0 → c 50 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k276 : c 33 = 1 → c 50 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k277 : c 33 = 2 → c 50 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k278 : c 29 = 0 → c 36 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k279 : c 29 = 1 → c 36 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k280 : c 29 = 2 → c 36 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k281 : c 3 = 0 → c 20 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k282 : c 38 = 0 → c 49 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k283 : c 38 = 1 → c 49 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k284 : c 38 = 2 → c 49 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k285 : c 4 = 1 → c 28 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k286 : c 4 = 2 → c 28 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k287 : c 7 = 1 → c 26 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k288 : c 8 = 0 → c 36 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k289 : c 8 = 1 → c 36 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k290 : c 8 = 2 → c 36 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k291 : c 9 = 1 → c 31 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k292 : c 9 = 2 → c 31 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k293 : c 33 = 0 → c 35 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k294 : c 33 = 1 → c 35 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k295 : c 33 = 2 → c 35 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k296 : c 3 = 2 → c 22 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k297 : c 25 = 0 → c 53 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k298 : c 25 = 1 → c 53 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k299 : c 25 = 2 → c 53 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k300:c 3 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k78 a0 p0
  have k301:c 26 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k85 p0 a0
  have k302:c 30 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k196 p0 a0
  have k303:c 22 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k205 a0 p0
  have k304:c 22 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k235 p0 a0
  have k305:c 22 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k304 hu
   let p1:=fun hu=>k303 hu
   k31 p0 p1 a0
  have k306:c 26 = 2 → False :=fun a0=>
   let p0:=fun hu=>k252 hu a0
   k305 p0
  have k307:c 26 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k306 hu
   k37 p0 a0 p1
  have k308:c 20 = 1 → False :=fun a0=>
   let p0:=fun hu=>k77 a0 hu
   k307 p0
  have k309:c 52 = 1 → False :=fun a0=>
   let p0:=fun hu=>k219 hu a0
   k307 p0
  have k310:c 30 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k253 a0 p0
  have k311:c 30 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k302 hu
   let p1:=fun hu=>k310 hu
   k42 p0 p1 a0
  have k312:c 48 = 2 → False :=fun a0=>
   let p0:=fun hu=>k168 hu a0
   k311 p0
  have k313:c 7 = 2 → False :=fun a0=>
   let p0:=fun hu=>k258 a0 hu
   k311 p0
  have k314:c 7 = 1 → False :=fun a0=>
   let p0:=fun hu=>k287 a0 hu
   k307 p0
  have k315:c 7 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k314 hu
   let p1:=fun hu=>k313 hu
   k12 a0 p0 p1
  have k316:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k144 a0 hu
   k315 p0
  have k317:c 11 = 0 → False :=fun a0=>
   let p0:=fun hu=>k259 hu a0
   k315 p0
  have k318:c 3 = 2 → False :=fun a0=>
   let p0:=fun hu=>k296 a0 hu
   k305 p0
  have k319:c 3 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k318 hu
   k6 a0 p0 p1
  have k320:c 48 = 0 → False :=fun a0=>
   let p0:=fun hu=>k200 hu a0
   k319 p0
  have k321:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k281 hu a0
   k319 p0
  have k322:c 48 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k320 hu
   let p1:=fun hu=>k312 hu
   k66 p0 a0 p1
  have k323:c 20 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k321 hu
   let p1:=fun hu=>k308 hu
   k29 p0 p1 a0
  have k324:c 51 = 1 → False :=fun a0=>
   let p0:=fun hu=>k164 hu a0
   k322 p0
  have k325:c 2 = 1 → False :=fun a0=>
   let p0:=fun hu=>k209 a0 hu
   k322 p0
  have k326:c 11 = 2 → False :=fun a0=>
   let p0:=fun hu=>k124 a0 hu
   k323 p0
  have k327:c 51 = 2 → False :=fun a0=>
   let p0:=fun hu=>k126 hu a0
   k323 p0
  have k328:c 51 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k324 hu
   let p1:=fun hu=>k327 hu
   k71 a0 p0 p1
  have k329:c 2 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k316 hu
   let p1:=fun hu=>k325 hu
   k5 p0 p1 a0
  have k330:c 11 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k317 hu
   let p1:=fun hu=>k326 hu
   k16 p0 a0 p1
  have k331:c 6 = 0 → False :=fun a0=>
   let p0:=fun hu=>k93 a0 hu
   k328 p0
  have k332:c 21 = 0 → False :=fun a0=>
   let p0:=fun hu=>k181 a0 hu
   k328 p0
  have k333:c 6 = 2 → False :=fun a0=>
   let p0:=fun hu=>k79 hu a0
   k329 p0
  have k334:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k273 hu a0
   k329 p0
  have k335:c 21 = 1 → False :=fun a0=>
   let p0:=fun hu=>k99 hu a0
   k330 p0
  have k336:c 18 = 1 → False :=fun a0=>
   let p0:=fun hu=>k179 hu a0
   k330 p0
  have k337:c 6 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k331 hu
   let p1:=fun hu=>k333 hu
   k11 p0 a0 p1
  have k338:c 21 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k335 hu
   k30 p0 p1 a0
  have k339:c 18 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k336 hu
   let p1:=fun hu=>k334 hu
   k26 a0 p0 p1
  have k340:c 40 = 1 → False :=fun a0=>
   let p0:=fun hu=>k185 hu a0
   k337 p0
  have k341:c 47 = 1 → False :=fun a0=>
   let p0:=fun hu=>k251 hu a0
   k337 p0
  have k342:c 13 = 2 → False :=fun a0=>
   let p0:=fun hu=>k195 a0 hu
   k338 p0
  have k343:c 47 = 2 → False :=fun a0=>
   let p0:=fun hu=>k274 hu a0
   k338 p0
  have k344:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k145 a0 hu
   k339 p0
  have k345:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k169 hu a0
   k339 p0
  have k346:c 31 = 0 → False :=fun a0=>
   let p0:=fun hu=>k204 hu a0
   k339 p0
  have k347:c 44 = 0 → False :=fun a0=>
   let p0:=fun hu=>k257 hu a0
   k339 p0
  have k348:c 47 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k341 hu
   let p1:=fun hu=>k343 hu
   k65 a0 p0 p1
  have k349:c 13 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k344 hu
   let p1:=fun hu=>k342 hu
   k19 p0 a0 p1
  have k350:c 23 = 0 → False :=fun a0=>
   let p0:=fun hu=>k86 a0 hu
   k348 p0
  have k351:c 23 = 1 → False :=fun a0=>
   let p0:=fun hu=>k157 hu a0
   k349 p0
  have k352:c 23 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k351 hu
   k32 p0 p1 a0
  have k353:c 40 = 2 → False :=fun a0=>
   let p0:=fun hu=>k125 hu a0
   k352 p0
  have k354:c 40 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k340 hu
   let p1:=fun hu=>k353 hu
   k58 a0 p0 p1
  have k355:c 4 = 0 → False :=fun a0=>
   let p0:=fun hu=>k180 a0 hu
   k354 p0
  have k356:c 44 = 2 → c 36 ≠ 2 → c 46 = 1 → c 49 = 1 → c 33 ≠ 2 → c 52 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k214 hu a2
   let p2:=fun hu=>k147 hu a2
   let p3:=fun hu=>k128 hu a0
   let p4:=nn (fun hu=>k24 hu p2 p3)
   let p5:=fun hu=>k115 p4 hu
   let p6:=fun hu=>k283 hu a3
   let p7:=nn (fun hu=>k52 p5 p6 hu)
   let p8:=fun hu=>k222 hu p7
   let p9:=nn (fun hu=>k40 hu p1 p8)
   let p10:=fun hu=>k278 p9 hu
   let p11:=nn (fun hu=>k48 p10 hu a1)
   let p12:=fun hu=>k97 p11 hu
   let p13:=fun hu=>k289 hu p11
   let p14:=fun hu=>k95 hu a5
   let p15:=nn (fun hu=>k13 hu p13 p14)
   let p16:=fun hu=>k138 p15 hu
   let p17:=fun hu=>k346 hu
   let p18:=fun hu=>k239 hu a5
   let p19:=nn (fun hu=>k43 p17 hu p18)
   let p20:=fun hu=>k291 hu p19
   let p21:=nn (fun hu=>k14 p16 p20 hu)
   let p22:=fun hu=>k172 p21 hu
   let p23:=nn (fun hu=>k60 hu p12 p22)
   let p24:=fun hu=>k192 hu p23
   let p25:=nn (fun hu=>k45 p24 hu a4)
   let p26:=fun hu=>k228 hu p25
   let p27:=fun hu=>k191 p21 hu
   let p28:=nn (fun hu=>k17 hu p26 p27)
   let p29:=fun hu=>k135 p28 hu
   let p30:=fun hu=>k230 p19 hu
   let p31:=nn (fun hu=>k46 p29 p30 hu)
   let p32:=fun hu=>k244 p31 hu
   let p33:=nn (fun hu=>k59 p0 hu p32)
   let p34:=fun hu=>k107 hu p33
   let p35:=fun hu=>k160 hu a0
   let p36:=nn (fun hu=>k20 hu p34 p35)
   let p37:=fun hu=>k132 hu p36
   let p38:=fun hu=>k249 p25 hu
   let p39:=fun hu=>k151 p31 hu
   let p40:=nn (fun hu=>k56 hu p38 p39)
   let p41:=fun hu=>k201 hu p40
   let p42:=fun hu=>k177 hu p33
   let p43:=nn (fun hu=>k15 p41 p42 hu)
   let p44:=fun hu=>k234 hu p43
   let p45:=nn (fun hu=>k8 p37 hu p44)
   let p46:=fun hu=>k174 p45 hu
   let p47:=fun hu=>k87 p4 hu
   let p48:=fun hu=>k75 hu a3
   let p49:=nn (fun hu=>k27 p47 p48 hu)
   let p50:=fun hu=>k143 p49 hu
   let p51:=nn (fun hu=>k38 hu p46 p50)
   let p52:=fun hu=>k152 p51 hu
   let p53:=fun hu=>k130 hu a3
   let p54:=fun hu=>k156 hu a0
   let p55:=nn (fun hu=>k2 hu p53 p54)
   let p56:=fun hu=>k182 p55 hu
   let p57:=nn (fun hu=>k33 p56 hu a6)
   let p58:=fun hu=>k225 p57 hu
   let p59:=fun hu=>k294 p25 hu
   let p60:=fun hu=>k105 p43 hu
   let p61:=nn (fun hu=>k47 hu p59 p60)
   let p62:=fun hu=>k165 hu p61
   let p63:=fun hu=>k207 p45 hu
   let p64:=nn (fun hu=>k23 p62 p63 hu)
   let p65:=fun hu=>k242 p64 hu
   k50 p52 p58 p65
  have k357:c 42 = 0 → c 14 ≠ 1 → c 36 ≠ 2 → c 17 ≠ 1 → c 49 = 1 → c 33 ≠ 2 → c 52 = 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k192 hu a0
   let p1:=nn (fun hu=>k45 p0 hu a5)
   let p2:=fun hu=>k261 hu p1
   let p3:=fun hu=>k294 p1 hu
   let p4:=fun hu=>k249 p1 hu
   let p5:=fun hu=>k228 hu p1
   let p6:=fun hu=>k170 hu a0
   let p7:=fun hu=>k346 hu
   let p8:=fun hu=>k239 hu a6
   let p9:=nn (fun hu=>k43 p7 hu p8)
   let p10:=fun hu=>k291 hu p9
   let p11:=nn (fun hu=>k14 p6 p10 hu)
   let p12:=fun hu=>k191 p11 hu
   let p13:=nn (fun hu=>k17 hu p5 p12)
   let p14:=fun hu=>k135 p13 hu
   let p15:=fun hu=>k230 p9 hu
   let p16:=nn (fun hu=>k46 p14 p15 hu)
   let p17:=fun hu=>k151 p16 hu
   let p18:=nn (fun hu=>k56 hu p4 p17)
   let p19:=fun hu=>k201 hu p18
   let p20:=fun hu=>k345 hu
   let p21:=fun hu=>k244 p16 hu
   let p22:=nn (fun hu=>k59 p20 hu p21)
   let p23:=fun hu=>k177 hu p22
   let p24:=nn (fun hu=>k15 p19 p23 hu)
   let p25:=fun hu=>k105 p24 hu
   let p26:=nn (fun hu=>k47 hu p3 p25)
   let p27:=fun hu=>k165 hu p26
   let p28:=fun hu=>k96 hu a0
   let p29:=nn (fun hu=>k48 p28 hu a2)
   let p30:=fun hu=>k289 hu p29
   let p31:=fun hu=>k95 hu a6
   let p32:=nn (fun hu=>k13 hu p30 p31)
   let p33:=fun hu=>k118 p32 hu
   let p34:=fun hu=>k283 hu a4
   let p35:=nn (fun hu=>k52 p33 p34 hu)
   let p36:=fun hu=>k117 hu p35
   let p37:=nn (fun hu=>k24 hu a3 p36)
   let p38:=fun hu=>k87 p37 hu
   let p39:=fun hu=>k75 hu a4
   let p40:=nn (fun hu=>k27 p38 p39 hu)
   let p41:=fun hu=>k212 hu p40
   let p42:=nn (fun hu=>k20 hu a1 p41)
   let p43:=fun hu=>k132 hu p42
   let p44:=fun hu=>k234 hu p24
   let p45:=nn (fun hu=>k8 p43 hu p44)
   let p46:=fun hu=>k207 p45 hu
   let p47:=nn (fun hu=>k23 p27 p46 hu)
   let p48:=fun hu=>k84 p47 hu
   let p49:=nn (fun hu=>k44 hu p2 p48)
   let p50:=fun hu=>k100 hu p49
   let p51:=fun hu=>k174 p45 hu
   let p52:=fun hu=>k143 p40 hu
   let p53:=nn (fun hu=>k38 hu p51 p52)
   let p54:=fun hu=>k152 p53 hu
   let p55:=fun hu=>k242 p47 hu
   let p56:=nn (fun hu=>k50 p54 hu p55)
   let p57:=fun hu=>k113 hu p56
   k34 p50 p57 a7
  have k358:c 37 = 1 → c 27 ≠ 0 → c 28 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k225 hu a0
   let p1:=nn (fun hu=>k33 hu p0 a3)
   let p2:=fun hu=>k270 p1 hu
   let p3:=fun hu=>k153 hu a0
   let p4:=nn (fun hu=>k38 a1 p3 hu)
   let p5:=fun hu=>k92 p4 hu
   k39 p2 a2 p5
  have k359:c 16 = 1 → c 10 ≠ 1 → c 5 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k207 hu a0
   let p1:=nn (fun hu=>k8 hu p0 a2)
   let p2:=fun hu=>k232 p1 hu
   let p3:=fun hu=>k166 a0 hu
   let p4:=nn (fun hu=>k47 a3 p3 hu)
   let p5:=fun hu=>k105 hu p4
   k15 p2 a1 p5
  have k360:c 35 = 2 → c 16 ≠ 1 → c 37 ≠ 1 → c 10 ≠ 1 → c 5 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k23 hu a1 p0)
   let p2:=fun hu=>k206 hu p1
   let p3:=nn (fun hu=>k8 p2 hu a4)
   let p4:=fun hu=>k174 p3 hu
   let p5:=fun hu=>k240 p1 hu
   let p6:=nn (fun hu=>k50 p5 a2 hu)
   let p7:=fun hu=>k154 hu p6
   k38 a5 p4 p7
  have k361:c 16 = 0 → c 37 ≠ 1 → c 5 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k206 hu a0
   let p1:=nn (fun hu=>k8 p0 hu a2)
   let p2:=fun hu=>k174 p1 hu
   let p3:=fun hu=>k240 a0 hu
   let p4:=nn (fun hu=>k50 p3 a1 hu)
   let p5:=fun hu=>k154 hu p4
   k38 a3 p2 p5
  have k362:c 42 = 1 → c 14 ≠ 1 → c 36 ≠ 2 → c 46 = 1 → c 49 = 1 → c 33 ≠ 2 → c 28 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k75 hu a4
   let p1:=fun hu=>k283 hu a4
   let p2:=fun hu=>k97 hu a0
   let p3:=nn (fun hu=>k48 hu p2 a2)
   let p4:=fun hu=>k278 hu p3
   let p5:=fun hu=>k214 hu a3
   let p6:=nn (fun hu=>k40 p4 p5 hu)
   let p7:=fun hu=>k222 p6 hu
   let p8:=nn (fun hu=>k52 hu p1 p7)
   let p9:=fun hu=>k115 hu p8
   let p10:=fun hu=>k147 hu a3
   let p11:=nn (fun hu=>k24 p9 p10 hu)
   let p12:=fun hu=>k89 p11 hu
   let p13:=nn (fun hu=>k27 hu p0 p12)
   let p14:=fun hu=>k141 p13 hu
   let p15:=fun hu=>k256 hu a7
   let p16:=fun hu=>k358 hu p14 a6 p15
   let p17:=fun hu=>k210 hu p13
   let p18:=nn (fun hu=>k20 p17 a1 hu)
   let p19:=fun hu=>k134 hu p18
   let p20:=fun hu=>k361 hu p16 p19 p14
   let p21:=fun hu=>k345 hu
   let p22:=fun hu=>k108 p18 hu
   let p23:=nn (fun hu=>k59 p21 hu p22)
   let p24:=fun hu=>k177 hu p23
   let p25:=fun hu=>k193 hu a0
   let p26:=nn (fun hu=>k45 hu p25 a5)
   let p27:=fun hu=>k293 p26 hu
   let p28:=fun hu=>k359 hu p24 p19 p27
   let p29:=nn (fun hu=>k23 p20 p28 hu)
   let p30:=fun hu=>k242 p29 hu
   let p31:=nn (fun hu=>k50 hu p16 p30)
   let p32:=fun hu=>k112 hu p31
   let p33:=fun hu=>k260 hu p26
   let p34:=fun hu=>k84 p29 hu
   let p35:=nn (fun hu=>k44 p33 hu p34)
   let p36:=fun hu=>k101 hu p35
   let p37:=fun hu=>k299 hu a7
   k34 p32 p36 p37
  have k363:c 16 = 2 → c 10 ≠ 1 → c 37 ≠ 1 → c 12 ≠ 0 → c 33 ≠ 2 → c 34 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=nn (fun hu=>k50 hu a2 p0)
   let p2:=fun hu=>k112 hu p1
   let p3:=nn (fun hu=>k34 p2 hu a6)
   let p4:=fun hu=>k101 p3 hu
   let p5:=fun hu=>k84 a0 hu
   let p6:=nn (fun hu=>k44 hu p4 p5)
   let p7:=fun hu=>k260 p6 hu
   let p8:=nn (fun hu=>k45 p7 hu a4)
   let p9:=fun hu=>k228 hu p8
   let p10:=nn (fun hu=>k17 a3 p9 hu)
   let p11:=fun hu=>k137 p10 hu
   let p12:=nn (fun hu=>k46 hu a5 p11)
   let p13:=fun hu=>k149 p12 hu
   let p14:=fun hu=>k249 p8 hu
   let p15:=fun hu=>k294 p8 hu
   let p16:=fun hu=>k167 a0 hu
   let p17:=nn (fun hu=>k47 hu p15 p16)
   let p18:=fun hu=>k103 hu p17
   let p19:=nn (fun hu=>k15 p18 a1 hu)
   let p20:=fun hu=>k203 p19 hu
   k56 p13 p14 p20
  have k364:c 36 ≠ 2 → c 46 = 1 → c 49 = 1 → c 33 ≠ 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k75 hu a2
   let p1:=fun hu=>k283 hu a2
   let p2:=fun hu=>k346 hu
   let p3:=fun hu=>k239 hu a4
   let p4:=nn (fun hu=>k43 p2 hu p3)
   let p5:=fun hu=>k291 hu p4
   let p6:=fun hu=>k347 hu
   let p7:=fun hu=>k256 hu a5
   let p8:=fun hu=>k356 hu a0 a1 a2 a3 a4 p7
   let p9:=nn (fun hu=>k61 p6 hu p8)
   let p10:=fun hu=>k159 hu p9
   let p11:=fun hu=>k147 hu a1
   let p12:=fun hu=>k299 hu a5
   let p13:=fun hu=>k357 hu p10 a0 p11 a2 a3 a4 p12
   let p14:=fun hu=>k162 hu a2
   let p15:=fun hu=>k362 hu p10 a0 a1 a2 a3 p14 a5
   let p16:=nn (fun hu=>k60 p13 p15 hu)
   let p17:=fun hu=>k172 hu p16
   let p18:=nn (fun hu=>k14 hu p5 p17)
   let p19:=fun hu=>k138 hu p18
   let p20:=fun hu=>k95 hu a4
   let p21:=nn (fun hu=>k13 p19 hu p20)
   let p22:=fun hu=>k289 p21 hu
   let p23:=nn (fun hu=>k48 hu p22 a0)
   let p24:=fun hu=>k278 hu p23
   let p25:=fun hu=>k214 hu a1
   let p26:=nn (fun hu=>k40 p24 p25 hu)
   let p27:=fun hu=>k222 p26 hu
   let p28:=nn (fun hu=>k52 hu p1 p27)
   let p29:=fun hu=>k115 hu p28
   let p30:=nn (fun hu=>k24 p29 p11 hu)
   let p31:=fun hu=>k89 p30 hu
   let p32:=nn (fun hu=>k27 hu p0 p31)
   let p33:=fun hu=>k141 p32 hu
   let p34:=fun hu=>k358 hu p33 p14 p7
   let p35:=fun hu=>k210 hu p32
   let p36:=nn (fun hu=>k20 p35 p10 hu)
   let p37:=fun hu=>k134 hu p36
   let p38:=fun hu=>k361 hu p34 p37 p33
   let p39:=fun hu=>k345 hu
   let p40:=fun hu=>k108 p36 hu
   let p41:=nn (fun hu=>k59 p39 hu p40)
   let p42:=fun hu=>k177 hu p41
   let p43:=fun hu=>k189 p18 hu
   let p44:=fun hu=>k230 p4 hu
   let p45:=fun hu=>k363 hu p42 p34 p43 a3 p44 p12
   let p46:=nn (fun hu=>k23 p38 hu p45)
   let p47:=nn (fun hu=>k359 p46 p42 p37 hu)
   let p48:=fun hu=>k293 hu p47
   let p49:=nn (fun hu=>k45 p48 hu a3)
   let p50:=fun hu=>k249 p49 hu
   let p51:=fun hu=>k103 hu p47
   let p52:=nn (fun hu=>k15 p51 p42 hu)
   let p53:=fun hu=>k203 p52 hu
   let p54:=nn (fun hu=>k56 hu p50 p53)
   let p55:=fun hu=>k149 hu p54
   let p56:=fun hu=>k228 hu p49
   let p57:=nn (fun hu=>k17 p43 p56 hu)
   let p58:=fun hu=>k137 p57 hu
   k46 p55 p44 p58
  have k365:c 46 = 1 → c 49 = 1 → c 33 ≠ 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k214 hu a0
   let p1:=nn (fun hu=>k364 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k280 hu p1
   let p3:=nn (fun hu=>k40 hu p0 p2)
   let p4:=fun hu=>k197 hu p3
   let p5:=fun hu=>k269 hu a4
   let p6:=nn (fun hu=>k22 p4 hu p5)
   let p7:=fun hu=>k110 p6 hu
   let p8:=fun hu=>k238 p1 hu
   let p9:=nn (fun hu=>k62 hu p7 p8)
   let p10:=fun hu=>k216 hu p9
   let p11:=nn (fun hu=>k45 p10 hu a2)
   let p12:=fun hu=>k261 hu p11
   let p13:=fun hu=>k294 p11 hu
   let p14:=fun hu=>k249 p11 hu
   let p15:=fun hu=>k228 hu p11
   let p16:=fun hu=>k193 p11 hu
   let p17:=fun hu=>k98 p1 hu
   let p18:=nn (fun hu=>k60 hu p16 p17)
   let p19:=fun hu=>k170 hu p18
   let p20:=fun hu=>k346 hu
   let p21:=fun hu=>k239 hu a3
   let p22:=nn (fun hu=>k43 p20 hu p21)
   let p23:=fun hu=>k291 hu p22
   let p24:=nn (fun hu=>k14 p19 p23 hu)
   let p25:=fun hu=>k191 p24 hu
   let p26:=nn (fun hu=>k17 hu p15 p25)
   let p27:=fun hu=>k135 p26 hu
   let p28:=fun hu=>k230 p22 hu
   let p29:=nn (fun hu=>k46 p27 p28 hu)
   let p30:=fun hu=>k151 p29 hu
   let p31:=nn (fun hu=>k56 hu p14 p30)
   let p32:=fun hu=>k201 hu p31
   let p33:=fun hu=>k345 hu
   let p34:=fun hu=>k244 p29 hu
   let p35:=nn (fun hu=>k59 p33 hu p34)
   let p36:=fun hu=>k177 hu p35
   let p37:=nn (fun hu=>k15 p32 p36 hu)
   let p38:=fun hu=>k105 p37 hu
   let p39:=nn (fun hu=>k47 hu p13 p38)
   let p40:=fun hu=>k165 hu p39
   let p41:=fun hu=>k107 hu p35
   let p42:=fun hu=>k147 hu a0
   let p43:=fun hu=>k220 p3 hu
   let p44:=fun hu=>k283 hu a1
   let p45:=nn (fun hu=>k52 p43 p44 hu)
   let p46:=fun hu=>k117 hu p45
   let p47:=nn (fun hu=>k24 hu p42 p46)
   let p48:=fun hu=>k87 p47 hu
   let p49:=fun hu=>k75 hu a1
   let p50:=nn (fun hu=>k27 p48 p49 hu)
   let p51:=fun hu=>k212 hu p50
   let p52:=nn (fun hu=>k20 hu p41 p51)
   let p53:=fun hu=>k132 hu p52
   let p54:=fun hu=>k234 hu p37
   let p55:=nn (fun hu=>k8 p53 hu p54)
   let p56:=fun hu=>k207 p55 hu
   let p57:=nn (fun hu=>k23 p40 p56 hu)
   let p58:=fun hu=>k84 p57 hu
   let p59:=nn (fun hu=>k44 hu p12 p58)
   let p60:=fun hu=>k100 hu p59
   let p61:=fun hu=>k174 p55 hu
   let p62:=fun hu=>k143 p50 hu
   let p63:=nn (fun hu=>k38 hu p61 p62)
   let p64:=fun hu=>k152 p63 hu
   let p65:=fun hu=>k242 p57 hu
   let p66:=nn (fun hu=>k50 p64 hu p65)
   let p67:=fun hu=>k113 hu p66
   let p68:=fun hu=>k299 hu a4
   k34 p60 p67 p68
  have k366:c 12 = 0 → c 49 = 1 → c 33 ≠ 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k227 a0 hu
   let p1:=nn (fun hu=>k45 p0 hu a2)
   let p2:=fun hu=>k217 p1 hu
   let p3:=fun hu=>k193 p1 hu
   let p4:=fun hu=>k189 hu a0
   let p5:=fun hu=>k346 hu
   let p6:=fun hu=>k239 hu a3
   let p7:=nn (fun hu=>k43 p5 hu p6)
   let p8:=fun hu=>k291 hu p7
   let p9:=nn (fun hu=>k14 p4 p8 hu)
   let p10:=fun hu=>k172 p9 hu
   let p11:=nn (fun hu=>k60 hu p3 p10)
   let p12:=fun hu=>k345 hu
   let p13:=fun hu=>k135 a0 hu
   let p14:=fun hu=>k230 p7 hu
   let p15:=nn (fun hu=>k46 p13 p14 hu)
   let p16:=fun hu=>k244 p15 hu
   let p17:=nn (fun hu=>k59 p12 hu p16)
   let p18:=fun hu=>k107 hu p17
   let p19:=fun hu=>k347 hu
   let p20:=fun hu=>k365 hu a1 a2 a3 a4
   let p21:=fun hu=>k265 hu a4
   let p22:=nn (fun hu=>k63 hu p20 p21)
   let p23:=fun hu=>k186 hu p22
   let p24:=fun hu=>k130 hu a1
   let p25:=nn (fun hu=>k2 p23 p24 hu)
   let p26:=fun hu=>k156 p25 hu
   let p27:=nn (fun hu=>k61 p19 hu p26)
   let p28:=fun hu=>k127 hu p27
   let p29:=fun hu=>k299 hu a4
   let p30:=nn (fun hu=>k357 p11 p18 hu p28 a1 a2 a3 p29)
   let p31:=fun hu=>k238 p30 hu
   let p32:=nn (fun hu=>k62 hu p2 p31)
   let p33:=fun hu=>k109 hu p32
   let p34:=fun hu=>k213 hu p22
   let p35:=fun hu=>k280 hu p30
   let p36:=nn (fun hu=>k40 p34 hu p35)
   let p37:=fun hu=>k198 hu p36
   let p38:=fun hu=>k269 hu a4
   k22 p33 p37 p38
  have k367:c 49 = 1 → c 33 ≠ 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k75 hu a0
   let p1:=fun hu=>k365 hu a0 a1 a2 a3
   let p2:=fun hu=>k265 hu a3
   let p3:=nn (fun hu=>k63 hu p1 p2)
   let p4:=fun hu=>k146 hu p3
   let p5:=fun hu=>k347 hu
   let p6:=fun hu=>k186 hu p3
   let p7:=fun hu=>k130 hu a0
   let p8:=nn (fun hu=>k2 p6 p7 hu)
   let p9:=fun hu=>k156 p8 hu
   let p10:=nn (fun hu=>k61 p5 hu p9)
   let p11:=fun hu=>k127 hu p10
   let p12:=nn (fun hu=>k24 p4 p11 hu)
   let p13:=fun hu=>k89 p12 hu
   let p14:=nn (fun hu=>k27 hu p0 p13)
   let p15:=fun hu=>k141 p14 hu
   let p16:=fun hu=>k162 hu a0
   let p17:=fun hu=>k256 hu a3
   let p18:=fun hu=>k358 hu p15 p16 p17
   let p19:=fun hu=>k210 hu p14
   let p20:=fun hu=>k159 hu p10
   let p21:=nn (fun hu=>k20 p19 p20 hu)
   let p22:=fun hu=>k134 hu p21
   let p23:=fun hu=>k361 hu p18 p22 p15
   let p24:=fun hu=>k345 hu
   let p25:=fun hu=>k108 p21 hu
   let p26:=nn (fun hu=>k59 p24 hu p25)
   let p27:=fun hu=>k177 hu p26
   let p28:=fun hu=>k366 hu a0 a1 a2 a3
   let p29:=fun hu=>k346 hu
   let p30:=fun hu=>k239 hu a2
   let p31:=nn (fun hu=>k43 p29 hu p30)
   let p32:=fun hu=>k230 p31 hu
   let p33:=fun hu=>k299 hu a3
   let p34:=fun hu=>k363 hu p27 p18 p28 a1 p32 p33
   let p35:=nn (fun hu=>k23 p23 hu p34)
   let p36:=nn (fun hu=>k359 p35 p27 p22 hu)
   let p37:=fun hu=>k293 hu p36
   let p38:=nn (fun hu=>k45 p37 hu a1)
   let p39:=fun hu=>k249 p38 hu
   let p40:=fun hu=>k103 hu p36
   let p41:=nn (fun hu=>k15 p40 p27 hu)
   let p42:=fun hu=>k203 p41 hu
   let p43:=nn (fun hu=>k56 hu p39 p42)
   let p44:=fun hu=>k149 hu p43
   let p45:=fun hu=>k228 hu p38
   let p46:=nn (fun hu=>k17 p28 p45 hu)
   let p47:=fun hu=>k137 p46 hu
   k46 p44 p32 p47
  have k368:c 9 = 0 → c 42 ≠ 1 → c 17 ≠ 1 → c 38 ≠ 0 → c 8 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k138 hu a0
   let p1:=nn (fun hu=>k13 p0 hu a4)
   let p2:=fun hu=>k119 p1 hu
   let p3:=nn (fun hu=>k52 a3 p2 hu)
   let p4:=fun hu=>k117 hu p3
   let p5:=nn (fun hu=>k24 hu a2 p4)
   let p6:=fun hu=>k146 p5 hu
   let p7:=fun hu=>k289 p1 hu
   let p8:=fun hu=>k170 a0 hu
   let p9:=nn (fun hu=>k60 p8 a1 hu)
   let p10:=fun hu=>k98 hu p9
   let p11:=nn (fun hu=>k48 hu p7 p10)
   let p12:=fun hu=>k278 hu p11
   let p13:=fun hu=>k222 hu p3
   let p14:=nn (fun hu=>k40 p12 hu p13)
   let p15:=fun hu=>k214 p14 hu
   k63 p6 p15 a5
  have k369:c 5 = 0 → c 14 ≠ 1 → c 27 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k38 p0 hu a2)
   let p2:=fun hu=>k142 hu p1
   let p3:=fun hu=>k132 a0 hu
   let p4:=nn (fun hu=>k20 p3 a1 hu)
   let p5:=fun hu=>k212 p4 hu
   k27 a3 p2 p5
  have k370:c 33 = 1 → c 39 ≠ 0 → c 49 = 0 → c 52 = 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=fun hu=>k347 hu
   let p2:=fun hu=>k129 hu a2
   let p3:=fun hu=>k355 hu
   let p4:=fun hu=>k223 hu a3
   let p5:=nn (fun hu=>k7 p3 hu p4)
   let p6:=fun hu=>k266 hu p5
   let p7:=nn (fun hu=>k2 p2 p6 hu)
   let p8:=fun hu=>k156 p7 hu
   let p9:=nn (fun hu=>k61 p1 hu p8)
   let p10:=fun hu=>k127 hu p9
   let p11:=fun hu=>k282 hu a2
   let p12:=fun hu=>k95 hu a3
   let p13:=fun hu=>k368 hu p0 p10 p11 p12 a4
   let p14:=fun hu=>k346 hu
   let p15:=fun hu=>k239 hu a3
   let p16:=nn (fun hu=>k43 p14 hu p15)
   let p17:=fun hu=>k291 hu p16
   let p18:=fun hu=>k230 p16 hu
   let p19:=fun hu=>k249 a0 hu
   let p20:=nn (fun hu=>k56 a1 p19 hu)
   let p21:=fun hu=>k151 hu p20
   let p22:=nn (fun hu=>k46 hu p18 p21)
   let p23:=fun hu=>k135 hu p22
   let p24:=fun hu=>k228 hu a0
   let p25:=nn (fun hu=>k17 p23 p24 hu)
   let p26:=fun hu=>k191 hu p25
   k14 p13 p17 p26
  have k371:c 36 = 0 → c 29 ≠ 1 → c 38 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k288 hu a0
   let p1:=nn (fun hu=>k13 p0 hu a3)
   let p2:=fun hu=>k119 p1 hu
   let p3:=fun hu=>k278 hu a0
   let p4:=nn (fun hu=>k40 p3 a1 hu)
   let p5:=fun hu=>k222 p4 hu
   k52 a2 p2 p5
  have k372:c 36 = 2 → c 45 ≠ 0 → c 29 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k280 hu a0
   let p1:=nn (fun hu=>k40 hu a2 p0)
   let p2:=fun hu=>k197 hu p1
   let p3:=fun hu=>k238 a0 hu
   let p4:=nn (fun hu=>k62 a1 hu p3)
   let p5:=fun hu=>k110 hu p4
   k22 p2 p5 a3
  have k373:c 33 = 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 49 = 0 → c 52 = 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k345 hu
   let p1:=nn (fun hu=>k370 a0 hu a3 a4 a5)
   let p2:=fun hu=>k201 hu p1
   let p3:=nn (fun hu=>k15 p2 a1 hu)
   let p4:=fun hu=>k178 p3 hu
   let p5:=nn (fun hu=>k59 p0 hu p4)
   let p6:=fun hu=>k107 hu p5
   let p7:=fun hu=>k161 hu a3
   let p8:=fun hu=>k355 hu
   let p9:=fun hu=>k223 hu a4
   let p10:=nn (fun hu=>k7 p8 hu p9)
   let p11:=fun hu=>k285 p10 hu
   let p12:=nn (fun hu=>k39 p7 p11 hu)
   let p13:=fun hu=>k92 hu p12
   let p14:=fun hu=>k74 hu a3
   let p15:=fun hu=>k369 hu p6 p13 p14
   let p16:=fun hu=>k234 hu p3
   let p17:=nn (fun hu=>k8 p15 hu p16)
   let p18:=fun hu=>k294 a0 hu
   let p19:=fun hu=>k105 p3 hu
   let p20:=nn (fun hu=>k47 hu p18 p19)
   let p21:=fun hu=>k165 hu p20
   let p22:=nn (fun hu=>k23 p21 hu a2)
   k207 p17 p22
  have k374:c 42 ≠ 1 → c 42 ≠ 0 → c 49 = 0 → c 52 = 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k239 hu a3
   let p2:=nn (fun hu=>k43 p0 hu p1)
   let p3:=fun hu=>k291 hu p2
   let p4:=nn (fun hu=>k60 a1 a0 hu)
   let p5:=fun hu=>k172 hu p4
   let p6:=nn (fun hu=>k14 hu p3 p5)
   let p7:=fun hu=>k282 hu a2
   let p8:=fun hu=>k95 hu a3
   let p9:=nn (fun hu=>k368 p6 a0 hu p7 p8 a4)
   let p10:=fun hu=>k347 hu
   let p11:=fun hu=>k129 hu a2
   let p12:=fun hu=>k355 hu
   let p13:=fun hu=>k223 hu a3
   let p14:=nn (fun hu=>k7 p12 hu p13)
   let p15:=fun hu=>k266 hu p14
   let p16:=nn (fun hu=>k2 p11 p15 hu)
   let p17:=fun hu=>k156 p16 hu
   let p18:=nn (fun hu=>k61 p10 hu p17)
   k127 p9 p18
  have k375:c 29 ≠ 1 → c 36 ≠ 1 → c 45 ≠ 0 → c 38 ≠ 0 → c 8 ≠ 2 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k371 hu a0 a3 a4
   let p1:=fun hu=>k372 hu a2 a0 a5
   k48 p0 a1 p1
  have k376:c 29 = 1 → c 17 ≠ 1 → c 38 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 a0 hu
   let p1:=nn (fun hu=>k63 hu p0 a3)
   let p2:=fun hu=>k146 hu p1
   let p3:=fun hu=>k221 a0 hu
   let p4:=nn (fun hu=>k52 a2 p3 hu)
   let p5:=fun hu=>k117 hu p4
   k24 p2 a1 p5
  have k377:c 33 = 1 → c 16 ≠ 2 → c 49 = 0 → c 52 = 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k370 a0 hu a2 a3 a4)
   let p1:=fun hu=>k149 hu p0
   let p2:=fun hu=>k346 hu
   let p3:=fun hu=>k239 hu a3
   let p4:=nn (fun hu=>k43 p2 hu p3)
   let p5:=fun hu=>k230 p4 hu
   let p6:=nn (fun hu=>k46 p1 p5 hu)
   let p7:=fun hu=>k345 hu
   let p8:=nn (fun hu=>k373 a0 hu a1 a2 a3 a4)
   let p9:=fun hu=>k177 p8 hu
   let p10:=nn (fun hu=>k59 p7 p9 hu)
   k244 p6 p10
  have k378:c 33 = 0 → c 49 = 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k192 a0 hu
   let p2:=fun hu=>k265 hu a3
   let p3:=nn (fun hu=>k374 hu p1 a1 a2 p2)
   let p4:=fun hu=>k97 hu p3
   let p5:=fun hu=>k216 a0 hu
   let p6:=fun hu=>k282 hu a1
   let p7:=fun hu=>k95 hu a2
   let p8:=fun hu=>k269 hu a3
   let p9:=nn (fun hu=>k375 hu p4 p5 p6 p7 p8)
   let p10:=nn (fun hu=>k376 p9 hu p6 p2)
   let p11:=fun hu=>k127 p10 hu
   let p12:=fun hu=>k129 hu a1
   let p13:=fun hu=>k355 hu
   let p14:=fun hu=>k223 hu a2
   let p15:=nn (fun hu=>k7 p13 hu p14)
   let p16:=fun hu=>k266 hu p15
   let p17:=nn (fun hu=>k2 p12 p16 hu)
   let p18:=fun hu=>k156 p17 hu
   k61 p0 p11 p18
  have k379:c 33 ≠ 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k367 hu a0 a1 a2
   let p2:=fun hu=>k81 hu a1
   let p3:=nn (fun hu=>k67 hu p1 p2)
   let p4:=fun hu=>k129 hu p3
   let p5:=fun hu=>k355 hu
   let p6:=fun hu=>k223 hu a1
   let p7:=nn (fun hu=>k7 p5 hu p6)
   let p8:=fun hu=>k266 hu p7
   let p9:=nn (fun hu=>k2 p4 p8 hu)
   let p10:=fun hu=>k156 p9 hu
   let p11:=nn (fun hu=>k61 p0 hu p10)
   let p12:=fun hu=>k159 hu p11
   let p13:=fun hu=>k161 hu p3
   let p14:=fun hu=>k285 p7 hu
   let p15:=nn (fun hu=>k39 p13 p14 hu)
   let p16:=fun hu=>k92 hu p15
   let p17:=fun hu=>k74 hu p3
   let p18:=fun hu=>k369 hu p12 p16 p17
   let p19:=fun hu=>k378 hu p3 a1 a2
   let p20:=nn (fun hu=>k45 p19 hu a0)
   let p21:=fun hu=>k265 hu a2
   let p22:=nn (fun hu=>k377 p20 hu p3 a1 p21)
   let p23:=fun hu=>k208 hu p22
   let p24:=nn (fun hu=>k8 p18 hu p23)
   let p25:=fun hu=>k174 p24 hu
   let p26:=nn (fun hu=>k38 hu p25 p16)
   let p27:=fun hu=>k152 p26 hu
   let p28:=fun hu=>k261 hu p20
   let p29:=fun hu=>k84 p22 hu
   let p30:=nn (fun hu=>k44 hu p28 p29)
   let p31:=fun hu=>k100 hu p30
   let p32:=fun hu=>k299 hu a2
   let p33:=nn (fun hu=>k34 p31 hu p32)
   let p34:=fun hu=>k113 p33 hu
   let p35:=fun hu=>k242 p22 hu
   k50 p27 p34 p35
  have k380:c 45 ≠ 0 → c 29 ≠ 1 → c 38 ≠ 0 → c 45 ≠ 2 → c 8 ≠ 2 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k62 a0 hu a3)
   let p1:=fun hu=>k237 hu p0
   k375 a1 p1 a0 a2 a4 a5
  have k381:c 16 = 2 → c 37 ≠ 1 → c 5 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=nn (fun hu=>k50 hu a1 p0)
   let p2:=fun hu=>k152 hu p1
   let p3:=fun hu=>k208 hu a0
   let p4:=nn (fun hu=>k8 a2 hu p3)
   let p5:=fun hu=>k174 p4 hu
   k38 p2 p5 a3
  have k382:c 10 = 1 → c 39 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k202 a0 hu
   let p1:=nn (fun hu=>k56 hu p0 a1)
   let p2:=fun hu=>k149 hu p1
   let p3:=fun hu=>k345 hu
   let p4:=fun hu=>k177 a0 hu
   let p5:=nn (fun hu=>k59 p3 p4 hu)
   let p6:=fun hu=>k244 hu p5
   k46 p2 a2 p6
  have k383:c 19 ≠ 0 → c 5 = 0 → c 14 ≠ 1 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k223 hu a3
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k285 p2 hu
   let p4:=nn (fun hu=>k369 a1 a2 hu a0)
   let p5:=fun hu=>k92 p4 hu
   let p6:=nn (fun hu=>k39 hu p3 p5)
   let p7:=fun hu=>k161 p6 hu
   let p8:=fun hu=>k143 hu p4
   let p9:=nn (fun hu=>k27 a0 hu p8)
   let p10:=fun hu=>k75 p9 hu
   let p11:=fun hu=>k81 hu a3
   k67 p7 p10 p11
  have k384:c 27 ≠ 0 → c 16 = 0 → c 5 ≠ 2 → c 28 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k358 hu a0 a3 a4
   k361 a1 p0 a2 a0
  have k385:c 17 = 1 → c 1 ≠ 1 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k63 hu p0 a2)
   let p2:=fun hu=>k186 hu p1
   let p3:=fun hu=>k347 hu
   let p4:=fun hu=>k127 a0 hu
   let p5:=nn (fun hu=>k61 p3 p4 hu)
   let p6:=fun hu=>k156 hu p5
   k2 p2 a1 p6
  have k386:c 38 ≠ 0 → c 45 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k379 hu a2 a3)
   let p1:=fun hu=>k218 p0 hu
   let p2:=fun hu=>k95 hu a2
   let p3:=fun hu=>k269 hu a3
   let p4:=nn (fun hu=>k380 a1 hu a0 p1 p2 p3)
   let p5:=fun hu=>k355 hu
   let p6:=fun hu=>k223 hu a2
   let p7:=nn (fun hu=>k7 p5 hu p6)
   let p8:=fun hu=>k266 hu p7
   let p9:=fun hu=>k265 hu a3
   let p10:=fun hu=>k385 hu p8 p9
   k376 p4 p10 a0 p9
  have k387:c 16 = 0 → c 5 ≠ 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k223 hu a2
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k285 p2 hu
   let p4:=fun hu=>k256 hu a3
   let p5:=nn (fun hu=>k384 hu a0 a1 p3 p4)
   let p6:=fun hu=>k141 hu p5
   let p7:=fun hu=>k82 a0 hu
   let p8:=nn (fun hu=>k379 hu a2 a3)
   let p9:=fun hu=>k262 hu p8
   let p10:=nn (fun hu=>k44 p7 hu p9)
   let p11:=fun hu=>k101 hu p10
   let p12:=fun hu=>k299 hu a3
   let p13:=nn (fun hu=>k34 hu p11 p12)
   let p14:=fun hu=>k121 p13 hu
   let p15:=fun hu=>k277 p8 hu
   let p16:=nn (fun hu=>k70 p14 hu p15)
   let p17:=fun hu=>k246 hu p16
   let p18:=fun hu=>k269 hu a3
   let p19:=nn (fun hu=>k22 hu p17 p18)
   let p20:=fun hu=>k109 p19 hu
   let p21:=nn (fun hu=>k386 hu p20 a2 a3)
   let p22:=fun hu=>k282 p21 hu
   let p23:=fun hu=>k81 hu a2
   let p24:=nn (fun hu=>k67 p22 hu p23)
   let p25:=fun hu=>k75 hu p24
   let p26:=fun hu=>k115 hu p21
   let p27:=fun hu=>k266 hu p2
   let p28:=fun hu=>k265 hu a3
   let p29:=fun hu=>k385 hu p27 p28
   let p30:=nn (fun hu=>k24 p26 p29 hu)
   let p31:=fun hu=>k89 p30 hu
   k27 p6 p25 p31
  have k388:c 25 = 0 → c 37 ≠ 1 → c 16 ≠ 0 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k100 a0 hu
   let p1:=nn (fun hu=>k44 p0 hu a3)
   let p2:=fun hu=>k83 hu p1
   let p3:=fun hu=>k112 a0 hu
   let p4:=nn (fun hu=>k50 p3 a1 hu)
   let p5:=fun hu=>k242 hu p4
   k23 a2 p2 p5
  have k389:c 38 = 0 → c 19 ≠ 2 → c 16 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k282 a0 hu
   let p1:=fun hu=>k81 hu a3
   let p2:=nn (fun hu=>k67 p0 hu p1)
   let p3:=fun hu=>k75 hu p2
   let p4:=nn (fun hu=>k27 hu p3 a1)
   let p5:=fun hu=>k141 p4 hu
   let p6:=fun hu=>k162 hu p2
   let p7:=fun hu=>k256 hu a4
   let p8:=fun hu=>k358 hu p5 p6 p7
   let p9:=nn (fun hu=>k379 hu a3 a4)
   let p10:=fun hu=>k262 hu p9
   let p11:=fun hu=>k388 hu p8 a2 p10
   let p12:=fun hu=>k299 hu a4
   let p13:=nn (fun hu=>k34 p11 hu p12)
   let p14:=fun hu=>k122 p13 hu
   let p15:=fun hu=>k277 p9 hu
   let p16:=nn (fun hu=>k70 hu p14 p15)
   let p17:=fun hu=>k245 hu p16
   let p18:=fun hu=>k269 hu a4
   let p19:=nn (fun hu=>k22 p17 hu p18)
   let p20:=fun hu=>k110 p19 hu
   let p21:=fun hu=>k218 p9 hu
   let p22:=nn (fun hu=>k62 hu p20 p21)
   let p23:=fun hu=>k236 hu p22
   let p24:=fun hu=>k118 hu a0
   let p25:=fun hu=>k95 hu a3
   let p26:=nn (fun hu=>k13 p24 hu p25)
   let p27:=fun hu=>k289 p26 hu
   let p28:=fun hu=>k220 hu a0
   let p29:=fun hu=>k198 p19 hu
   let p30:=nn (fun hu=>k40 p28 p29 hu)
   let p31:=fun hu=>k280 p30 hu
   k48 p23 p27 p31
  have k390:c 5 = 0 → c 19 ≠ 0 → c 10 ≠ 1 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k345 hu
   let p1:=nn (fun hu=>k383 a1 a0 hu a3)
   let p2:=fun hu=>k107 p1 hu
   let p3:=fun hu=>k232 a0 hu
   let p4:=nn (fun hu=>k15 p3 a2 hu)
   let p5:=fun hu=>k178 p4 hu
   k59 p0 p2 p5
  have k391:c 19 ≠ 0 → c 37 ≠ 1 → c 16 ≠ 0 → c 5 ≠ 2 → c 10 ≠ 1 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k223 hu a5
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k285 p2 hu
   let p4:=fun hu=>k390 hu a0 a4 a5
   let p5:=nn (fun hu=>k8 p4 hu a3)
   let p6:=fun hu=>k207 p5 hu
   let p7:=nn (fun hu=>k23 a2 p6 hu)
   let p8:=nn (fun hu=>k381 p7 a1 p4 hu)
   let p9:=fun hu=>k92 p8 hu
   let p10:=nn (fun hu=>k39 hu p3 p9)
   let p11:=fun hu=>k161 p10 hu
   let p12:=fun hu=>k143 hu p8
   let p13:=nn (fun hu=>k27 a0 hu p12)
   let p14:=fun hu=>k75 p13 hu
   let p15:=fun hu=>k81 hu a5
   k67 p11 p14 p15
  have k392:c 19 = 0 → c 16 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k87 hu a0
   let p1:=fun hu=>k74 a0 hu
   let p2:=fun hu=>k81 hu a2
   let p3:=nn (fun hu=>k67 p1 hu p2)
   let p4:=fun hu=>k130 hu p3
   let p5:=fun hu=>k265 hu a3
   let p6:=fun hu=>k385 hu p4 p5
   let p7:=nn (fun hu=>k24 p0 p6 hu)
   let p8:=fun hu=>k28 a0 hu
   let p9:=fun hu=>k389 hu p8 a1 a2 a3
   let p10:=fun hu=>k283 hu p3
   let p11:=nn (fun hu=>k52 p9 p10 hu)
   k117 p7 p11
  have k393:c 5 ≠ 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k387 hu a0 a1 a2
   let p1:=fun hu=>k392 hu p0 a1 a2
   let p2:=nn (fun hu=>k379 hu a1 a2)
   let p3:=fun hu=>k250 p2 hu
   let p4:=fun hu=>k346 hu
   let p5:=fun hu=>k239 hu a1
   let p6:=nn (fun hu=>k43 p4 hu p5)
   let p7:=fun hu=>k230 p6 hu
   let p8:=fun hu=>k382 hu p3 p7
   let p9:=nn (fun hu=>k391 p1 hu p0 a0 p8 a1)
   let p10:=fun hu=>k113 hu p9
   let p11:=fun hu=>k299 hu a2
   let p12:=nn (fun hu=>k34 hu p10 p11)
   let p13:=fun hu=>k121 p12 hu
   let p14:=fun hu=>k277 p2 hu
   let p15:=nn (fun hu=>k70 p13 hu p14)
   let p16:=fun hu=>k246 hu p15
   let p17:=fun hu=>k269 hu a2
   let p18:=nn (fun hu=>k22 hu p16 p17)
   let p19:=fun hu=>k109 p18 hu
   let p20:=nn (fun hu=>k386 hu p19 a1 a2)
   let p21:=fun hu=>k115 hu p20
   let p22:=fun hu=>k355 hu
   let p23:=fun hu=>k223 hu a1
   let p24:=nn (fun hu=>k7 p22 hu p23)
   let p25:=fun hu=>k266 hu p24
   let p26:=fun hu=>k265 hu a2
   let p27:=fun hu=>k385 hu p25 p26
   let p28:=nn (fun hu=>k389 p20 hu p0 a1 a2)
   let p29:=fun hu=>k89 hu p28
   k24 p21 p27 p29
  have k394:c 52 = 2 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k379 hu a0 a1)
   let p1:=fun hu=>k250 p0 hu
   let p2:=fun hu=>k346 hu
   let p3:=fun hu=>k239 hu a0
   let p4:=nn (fun hu=>k43 p2 hu p3)
   let p5:=fun hu=>k230 p4 hu
   let p6:=fun hu=>k382 hu p1 p5
   let p7:=nn (fun hu=>k393 hu a0 a1)
   let p8:=fun hu=>k234 p7 hu
   let p9:=nn (fun hu=>k15 hu p6 p8)
   let p10:=fun hu=>k103 p9 hu
   let p11:=fun hu=>k295 p0 hu
   let p12:=nn (fun hu=>k47 p10 hu p11)
   let p13:=fun hu=>k166 hu p12
   let p14:=fun hu=>k208 p7 hu
   let p15:=nn (fun hu=>k23 hu p13 p14)
   let p16:=fun hu=>k82 p15 hu
   let p17:=fun hu=>k262 hu p0
   let p18:=nn (fun hu=>k44 p16 hu p17)
   let p19:=fun hu=>k101 hu p18
   let p20:=fun hu=>k299 hu a1
   let p21:=nn (fun hu=>k34 hu p19 p20)
   let p22:=fun hu=>k121 p21 hu
   let p23:=fun hu=>k277 p0 hu
   let p24:=nn (fun hu=>k70 p22 hu p23)
   let p25:=fun hu=>k246 hu p24
   let p26:=fun hu=>k269 hu a1
   let p27:=nn (fun hu=>k22 hu p25 p26)
   let p28:=fun hu=>k109 p27 hu
   let p29:=nn (fun hu=>k386 hu p28 a0 a1)
   let p30:=fun hu=>k282 p29 hu
   let p31:=fun hu=>k81 hu a0
   let p32:=nn (fun hu=>k67 p30 hu p31)
   let p33:=fun hu=>k75 hu p32
   let p34:=fun hu=>k115 hu p29
   let p35:=fun hu=>k355 hu
   let p36:=fun hu=>k223 hu a0
   let p37:=nn (fun hu=>k7 p35 hu p36)
   let p38:=fun hu=>k266 hu p37
   let p39:=fun hu=>k265 hu a1
   let p40:=fun hu=>k385 hu p38 p39
   let p41:=nn (fun hu=>k24 p34 p40 hu)
   let p42:=fun hu=>k89 p41 hu
   let p43:=nn (fun hu=>k27 hu p33 p42)
   let p44:=fun hu=>k210 hu p43
   let p45:=fun hu=>k347 hu
   let p46:=fun hu=>k128 p41 hu
   let p47:=nn (fun hu=>k61 p45 hu p46)
   let p48:=fun hu=>k159 hu p47
   let p49:=fun hu=>k134 p7 hu
   k20 p44 p48 p49
  have k395:c 5 = 2 → c 19 = 0 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k87 hu a1
   let p1:=fun hu=>k347 hu
   let p2:=fun hu=>k210 hu a1
   let p3:=fun hu=>k134 a0 hu
   let p4:=nn (fun hu=>k20 p2 hu p3)
   let p5:=fun hu=>k159 p4 hu
   let p6:=nn (fun hu=>k61 p1 p5 hu)
   let p7:=fun hu=>k128 hu p6
   let p8:=nn (fun hu=>k24 p0 hu p7)
   let p9:=fun hu=>k265 hu a2
   let p10:=nn (fun hu=>k385 p8 hu p9)
   let p11:=fun hu=>k183 p10 hu
   let p12:=fun hu=>k256 hu a2
   let p13:=nn (fun hu=>k33 hu p11 p12)
   let p14:=fun hu=>k270 p13 hu
   let p15:=fun hu=>k141 a1 hu
   let p16:=fun hu=>k175 a0 hu
   let p17:=nn (fun hu=>k38 p15 hu p16)
   let p18:=fun hu=>k91 p17 hu
   let p19:=fun hu=>k74 a1 hu
   let p20:=fun hu=>k130 p10 hu
   let p21:=nn (fun hu=>k67 p19 p20 hu)
   let p22:=fun hu=>k163 hu p21
   k39 p14 p18 p22
  have k396:c 14 = 1 → c 10 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k133 hu a0
   let p1:=nn (fun hu=>k8 hu p0 a2)
   let p2:=fun hu=>k232 p1 hu
   let p3:=fun hu=>k345 hu
   let p4:=fun hu=>k107 a0 hu
   let p5:=nn (fun hu=>k59 p3 p4 hu)
   let p6:=fun hu=>k178 hu p5
   k15 p2 a1 p6
  have k397:c 9 = 1 → c 12 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=nn (fun hu=>k17 hu p0 a1)
   let p2:=fun hu=>k135 p1 hu
   let p3:=fun hu=>k346 hu
   let p4:=fun hu=>k291 a0 hu
   let p5:=nn (fun hu=>k43 p3 p4 hu)
   let p6:=fun hu=>k231 p5 hu
   k46 p2 a2 p6
  have k398:c 36 = 2 → c 29 ≠ 1 → c 38 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k280 hu a0
   let p1:=nn (fun hu=>k40 hu a1 p0)
   let p2:=fun hu=>k220 p1 hu
   let p3:=fun hu=>k290 hu a0
   let p4:=nn (fun hu=>k13 a3 hu p3)
   let p5:=fun hu=>k119 p4 hu
   k52 p2 p5 a2
  have k399:c 1 = 0 → c 10 = 0 → c 10 ≠ 1 → c 19 = 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=fun hu=>k256 hu a4
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k225 p2 hu
   let p4:=fun hu=>k395 hu a3 a4
   let p5:=fun hu=>k141 a3 hu
   let p6:=fun hu=>k361 hu p3 p4 p5
   let p7:=fun hu=>k232 hu a1
   let p8:=nn (fun hu=>k8 p7 hu p4)
   let p9:=fun hu=>k207 p8 hu
   let p10:=nn (fun hu=>k23 p6 p9 hu)
   let p11:=fun hu=>k84 p10 hu
   let p12:=fun hu=>k388 hu p3 p6 p11
   let p13:=fun hu=>k299 hu a4
   let p14:=nn (fun hu=>k34 p12 hu p13)
   let p15:=fun hu=>k122 p14 hu
   let p16:=fun hu=>k101 p14 hu
   let p17:=nn (fun hu=>k44 hu p16 p11)
   let p18:=fun hu=>k260 p17 hu
   let p19:=fun hu=>k103 a1 hu
   let p20:=fun hu=>k360 hu p9 p3 a2 p4 p5
   let p21:=nn (fun hu=>k47 p19 hu p20)
   let p22:=fun hu=>k294 hu p21
   let p23:=nn (fun hu=>k45 p18 p22 hu)
   let p24:=fun hu=>k277 p23 hu
   let p25:=nn (fun hu=>k70 hu p15 p24)
   let p26:=fun hu=>k245 hu p25
   let p27:=fun hu=>k269 hu a4
   let p28:=nn (fun hu=>k22 p26 hu p27)
   let p29:=fun hu=>k110 p28 hu
   let p30:=fun hu=>k218 p23 hu
   let p31:=nn (fun hu=>k62 hu p29 p30)
   let p32:=fun hu=>k236 hu p31
   let p33:=fun hu=>k186 a0 hu
   let p34:=fun hu=>k265 hu a4
   let p35:=nn (fun hu=>k63 p33 hu p34)
   let p36:=fun hu=>k214 hu p35
   let p37:=fun hu=>k87 hu a3
   let p38:=fun hu=>k3 a0 hu
   let p39:=fun hu=>k385 hu p38 p34
   let p40:=nn (fun hu=>k24 p37 p39 hu)
   let p41:=fun hu=>k117 p40 hu
   let p42:=fun hu=>k309 hu
   let p43:=fun hu=>k394 hu a4
   let p44:=nn (fun hu=>k72 hu p42 p43)
   let p45:=fun hu=>k94 hu p44
   let p46:=fun hu=>k398 hu p36 p41 p45
   let p47:=nn (fun hu=>k48 p32 hu p46)
   let p48:=fun hu=>k97 p47 hu
   let p49:=fun hu=>k194 p23 hu
   let p50:=nn (fun hu=>k60 hu p48 p49)
   let p51:=fun hu=>k170 hu p50
   let p52:=fun hu=>k229 hu p23
   let p53:=fun hu=>k176 a1 hu
   let p54:=fun hu=>k210 hu a3
   let p55:=fun hu=>k396 hu a2 p4
   let p56:=nn (fun hu=>k20 p54 p55 hu)
   let p57:=fun hu=>k108 p56 hu
   let p58:=nn (fun hu=>k59 p53 hu p57)
   let p59:=fun hu=>k243 hu p58
   let p60:=fun hu=>k397 hu p52 p59
   let p61:=fun hu=>k289 hu p47
   let p62:=nn (fun hu=>k13 p45 p61 hu)
   let p63:=fun hu=>k140 p62 hu
   k14 p51 p60 p63
  have k400:c 10 = 0 → c 10 ≠ 1 → c 19 = 0 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k141 a2 hu
   let p1:=fun hu=>k74 a2 hu
   let p2:=fun hu=>k399 hu a0 a1 a2 a3
   let p3:=fun hu=>k347 hu
   let p4:=fun hu=>k210 hu a2
   let p5:=fun hu=>k395 hu a2 a3
   let p6:=fun hu=>k396 hu a1 p5
   let p7:=nn (fun hu=>k20 p4 p6 hu)
   let p8:=fun hu=>k160 p7 hu
   let p9:=nn (fun hu=>k61 p3 hu p8)
   let p10:=fun hu=>k155 hu p9
   let p11:=nn (fun hu=>k2 p2 p10 hu)
   let p12:=fun hu=>k131 p11 hu
   let p13:=nn (fun hu=>k67 p1 hu p12)
   let p14:=fun hu=>k162 hu p13
   let p15:=fun hu=>k256 hu a3
   let p16:=fun hu=>k358 hu p0 p14 p15
   let p17:=fun hu=>k232 hu a0
   let p18:=nn (fun hu=>k8 p17 hu p5)
   let p19:=fun hu=>k174 p18 hu
   let p20:=nn (fun hu=>k38 p0 p19 hu)
   let p21:=fun hu=>k154 p20 hu
   let p22:=nn (fun hu=>k50 hu p16 p21)
   let p23:=fun hu=>k112 hu p22
   let p24:=fun hu=>k299 hu a3
   let p25:=nn (fun hu=>k34 p23 hu p24)
   let p26:=fun hu=>k122 p25 hu
   let p27:=fun hu=>k101 p25 hu
   let p28:=fun hu=>k361 hu p16 p5 p0
   let p29:=fun hu=>k207 p18 hu
   let p30:=nn (fun hu=>k23 p28 p29 hu)
   let p31:=fun hu=>k84 p30 hu
   let p32:=nn (fun hu=>k44 hu p27 p31)
   let p33:=fun hu=>k260 p32 hu
   let p34:=fun hu=>k103 a0 hu
   let p35:=fun hu=>k360 hu p29 p16 a1 p5 p0
   let p36:=nn (fun hu=>k47 p34 hu p35)
   let p37:=fun hu=>k294 hu p36
   let p38:=nn (fun hu=>k45 p33 p37 hu)
   let p39:=fun hu=>k277 p38 hu
   let p40:=nn (fun hu=>k70 hu p26 p39)
   let p41:=fun hu=>k245 hu p40
   let p42:=fun hu=>k269 hu a3
   let p43:=nn (fun hu=>k22 p41 hu p42)
   let p44:=fun hu=>k110 p43 hu
   let p45:=fun hu=>k218 p38 hu
   let p46:=nn (fun hu=>k62 hu p44 p45)
   let p47:=fun hu=>k236 hu p46
   let p48:=fun hu=>k198 p43 hu
   let p49:=fun hu=>k87 hu a2
   let p50:=fun hu=>k127 hu p9
   let p51:=nn (fun hu=>k24 p49 p50 hu)
   let p52:=fun hu=>k117 p51 hu
   let p53:=fun hu=>k309 hu
   let p54:=fun hu=>k394 hu a3
   let p55:=nn (fun hu=>k72 hu p53 p54)
   let p56:=fun hu=>k94 hu p55
   let p57:=fun hu=>k398 hu p48 p52 p56
   let p58:=nn (fun hu=>k48 p47 hu p57)
   let p59:=fun hu=>k97 p58 hu
   let p60:=fun hu=>k194 p38 hu
   let p61:=nn (fun hu=>k60 hu p59 p60)
   let p62:=fun hu=>k170 hu p61
   let p63:=fun hu=>k229 hu p38
   let p64:=fun hu=>k176 a0 hu
   let p65:=fun hu=>k108 p7 hu
   let p66:=nn (fun hu=>k59 p64 hu p65)
   let p67:=fun hu=>k243 hu p66
   let p68:=fun hu=>k397 hu p63 p67
   let p69:=fun hu=>k289 hu p58
   let p70:=nn (fun hu=>k13 p56 p69 hu)
   let p71:=fun hu=>k140 p70 hu
   k14 p62 p68 p71
  have k401:c 33 = 2 → c 42 ≠ 1 → c 9 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 hu a0
   let p1:=fun hu=>k397 hu p0 a3
   let p2:=nn (fun hu=>k14 hu p1 a2)
   let p3:=fun hu=>k194 a0 hu
   let p4:=nn (fun hu=>k60 hu a1 p3)
   k170 p2 p4
  have k402:c 37 = 1 → c 1 ≠ 1 → c 27 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k225 hu a0
   let p1:=fun hu=>k256 hu a3
   let p2:=nn (fun hu=>k33 hu p0 p1)
   let p3:=fun hu=>k182 hu p2
   let p4:=nn (fun hu=>k2 p3 a1 hu)
   let p5:=fun hu=>k309 hu
   let p6:=fun hu=>k394 hu a3
   let p7:=nn (fun hu=>k72 hu p5 p6)
   let p8:=fun hu=>k80 hu p7
   let p9:=nn (fun hu=>k358 a0 a2 hu p1)
   let p10:=fun hu=>k162 p9 hu
   let p11:=nn (fun hu=>k67 p8 p10 hu)
   k131 p4 p11
  have k403:c 12 = 0 → c 9 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k189 hu a0
   let p1:=fun hu=>k18 a0 hu
   let p2:=fun hu=>k397 hu p1 a2
   k14 p0 p2 a1
  have k404:c 33 = 1 → c 12 ≠ 0 → c 39 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k249 a0 hu
   let p1:=nn (fun hu=>k56 hu p0 a2)
   let p2:=fun hu=>k149 hu p1
   let p3:=fun hu=>k228 hu a0
   let p4:=nn (fun hu=>k17 a1 p3 hu)
   let p5:=fun hu=>k137 p4 hu
   k46 p2 a3 p5
  have k405:c 33 ≠ 2 → c 33 ≠ 1 → c 12 ≠ 0 → c 16 ≠ 0 → c 37 ≠ 1 → c 34 ≠ 1 → c 10 ≠ 1 → c 5 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k45 hu a1 a0)
   let p1:=fun hu=>k293 p0 hu
   let p2:=fun hu=>k359 hu a6 a7 p1
   let p3:=fun hu=>k363 hu a6 a4 a2 a0 a5 a8
   k23 a3 p2 p3
  have k406:c 8 = 2 → c 16 ≠ 0 → c 37 ≠ 1 → c 39 ≠ 2 → c 34 ≠ 1 → c 10 ≠ 1 → c 5 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k140 a0 hu
   let p1:=fun hu=>k403 hu p0 a4
   let p2:=fun hu=>k404 hu p1 a3 a4
   let p3:=fun hu=>k299 hu a7
   let p4:=nn (fun hu=>k405 hu p2 p1 a1 a2 a4 a5 a6 p3)
   let p5:=fun hu=>k262 hu p4
   let p6:=fun hu=>k388 hu a2 a1 p5
   let p7:=nn (fun hu=>k34 p6 hu p3)
   let p8:=fun hu=>k122 p7 hu
   let p9:=fun hu=>k277 p4 hu
   let p10:=nn (fun hu=>k70 hu p8 p9)
   let p11:=fun hu=>k245 hu p10
   let p12:=fun hu=>k269 hu a7
   let p13:=nn (fun hu=>k22 p11 hu p12)
   let p14:=nn (fun hu=>k401 p4 hu p0 a4)
   let p15:=fun hu=>k97 hu p14
   let p16:=fun hu=>k290 a0 hu
   let p17:=nn (fun hu=>k48 hu p15 p16)
   let p18:=fun hu=>k236 p17 hu
   let p19:=fun hu=>k218 p4 hu
   let p20:=nn (fun hu=>k62 p18 hu p19)
   k110 p13 p20
  have k407:c 33 = 2 → c 36 ≠ 1 → c 16 ≠ 0 → c 37 ≠ 1 → c 38 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k262 hu a0
   let p1:=fun hu=>k388 hu a3 a2 p0
   let p2:=fun hu=>k299 hu a5
   let p3:=nn (fun hu=>k34 p1 hu p2)
   let p4:=fun hu=>k122 p3 hu
   let p5:=fun hu=>k277 a0 hu
   let p6:=nn (fun hu=>k70 hu p4 p5)
   let p7:=fun hu=>k245 hu p6
   let p8:=fun hu=>k269 hu a5
   let p9:=nn (fun hu=>k22 p7 hu p8)
   let p10:=fun hu=>k198 p9 hu
   let p11:=fun hu=>k309 hu
   let p12:=fun hu=>k394 hu a5
   let p13:=nn (fun hu=>k72 hu p11 p12)
   let p14:=fun hu=>k94 hu p13
   let p15:=fun hu=>k398 hu p10 a4 p14
   let p16:=nn (fun hu=>k48 hu a1 p15)
   let p17:=fun hu=>k110 p9 hu
   let p18:=fun hu=>k218 a0 hu
   let p19:=nn (fun hu=>k62 hu p17 p18)
   k236 p16 p19
  have k408:c 33 = 1 → c 42 ≠ 0 → c 39 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k404 a0 hu a2 a3)
   let p1:=fun hu=>k193 a0 hu
   let p2:=nn (fun hu=>k60 a1 p1 hu)
   let p3:=fun hu=>k172 hu p2
   k403 p0 p3 a3
  have k409:c 33 ≠ 1 → c 33 ≠ 2 → c 25 ≠ 2 → c 16 ≠ 0 → c 37 ≠ 1 → c 34 ≠ 1 → c 10 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k45 hu a0 a1)
   let p1:=fun hu=>k227 hu p0
   k405 a1 a0 p1 a3 a4 a5 a6 a7 a2
  have k410:c 10 ≠ 1 → c 19 = 0 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k394 hu a2
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k94 hu p2
   let p4:=fun hu=>k347 hu
   let p5:=fun hu=>k210 hu a1
   let p6:=fun hu=>k395 hu a1 a2
   let p7:=fun hu=>k396 hu a0 p6
   let p8:=nn (fun hu=>k20 p5 p7 hu)
   let p9:=fun hu=>k160 p8 hu
   let p10:=nn (fun hu=>k61 p4 hu p9)
   let p11:=fun hu=>k155 hu p10
   let p12:=fun hu=>k141 a1 hu
   let p13:=fun hu=>k402 hu p11 p12 a2
   let p14:=fun hu=>k361 hu p13 p6 p12
   let p15:=fun hu=>k400 hu a0 a1 a2
   let p16:=nn (fun hu=>k15 p15 a0 hu)
   let p17:=fun hu=>k203 p16 hu
   let p18:=fun hu=>k345 hu
   let p19:=fun hu=>k108 p8 hu
   let p20:=nn (fun hu=>k59 p18 hu p19)
   let p21:=fun hu=>k243 hu p20
   let p22:=fun hu=>k406 hu p14 p13 p17 p21 a0 p6 a2
   let p23:=nn (fun hu=>k13 p3 hu p22)
   let p24:=fun hu=>k289 p23 hu
   let p25:=fun hu=>k87 hu a1
   let p26:=fun hu=>k127 hu p10
   let p27:=nn (fun hu=>k24 p25 p26 hu)
   let p28:=fun hu=>k117 p27 hu
   let p29:=fun hu=>k407 hu p24 p14 p13 p28 a2
   let p30:=fun hu=>k299 hu a2
   let p31:=nn (fun hu=>k409 hu p29 p30 p14 p13 p21 a0 p6)
   let p32:=fun hu=>k217 p31 hu
   let p33:=nn (fun hu=>k408 p31 hu p17 p21)
   let p34:=fun hu=>k96 hu p33
   let p35:=nn (fun hu=>k48 p34 p24 hu)
   let p36:=fun hu=>k238 p35 hu
   let p37:=nn (fun hu=>k62 hu p32 p36)
   let p38:=fun hu=>k109 hu p37
   let p39:=nn (fun hu=>k398 p35 hu p28 p3)
   let p40:=fun hu=>k198 hu p39
   let p41:=fun hu=>k269 hu a2
   k22 p38 p40 p41
  have k411:c 19 = 0 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k410 hu a0 a1)
   let p1:=fun hu=>k104 p0 hu
   let p2:=fun hu=>k233 hu p0
   let p3:=fun hu=>k395 hu a0 a1
   let p4:=nn (fun hu=>k8 hu p2 p3)
   let p5:=fun hu=>k206 p4 hu
   let p6:=fun hu=>k87 hu a0
   let p7:=fun hu=>k347 hu
   let p8:=fun hu=>k210 hu a0
   let p9:=fun hu=>k345 hu
   let p10:=fun hu=>k177 p0 hu
   let p11:=nn (fun hu=>k59 p9 p10 hu)
   let p12:=fun hu=>k108 hu p11
   let p13:=nn (fun hu=>k20 p8 hu p12)
   let p14:=fun hu=>k159 p13 hu
   let p15:=nn (fun hu=>k61 p7 p14 hu)
   let p16:=fun hu=>k128 hu p15
   let p17:=nn (fun hu=>k24 p6 hu p16)
   let p18:=fun hu=>k265 hu a1
   let p19:=nn (fun hu=>k385 p17 hu p18)
   let p20:=fun hu=>k183 p19 hu
   let p21:=fun hu=>k256 hu a1
   let p22:=nn (fun hu=>k33 hu p20 p21)
   let p23:=fun hu=>k224 p22 hu
   let p24:=fun hu=>k141 a0 hu
   let p25:=fun hu=>k270 p22 hu
   let p26:=fun hu=>k74 a0 hu
   let p27:=fun hu=>k130 p19 hu
   let p28:=nn (fun hu=>k67 p26 p27 hu)
   let p29:=fun hu=>k163 hu p28
   let p30:=nn (fun hu=>k39 p25 hu p29)
   let p31:=fun hu=>k91 hu p30
   let p32:=nn (fun hu=>k38 p24 p31 hu)
   let p33:=fun hu=>k154 p32 hu
   let p34:=nn (fun hu=>k50 p23 hu p33)
   let p35:=fun hu=>k241 hu p34
   let p36:=nn (fun hu=>k23 p5 p35 hu)
   let p37:=fun hu=>k167 p36 hu
   let p38:=nn (fun hu=>k47 hu p1 p37)
   let p39:=fun hu=>k293 hu p38
   let p40:=fun hu=>k113 hu p34
   let p41:=fun hu=>k299 hu a1
   let p42:=nn (fun hu=>k34 hu p40 p41)
   let p43:=fun hu=>k100 p42 hu
   let p44:=fun hu=>k84 p36 hu
   let p45:=nn (fun hu=>k44 p43 hu p44)
   let p46:=fun hu=>k261 p45 hu
   let p47:=nn (fun hu=>k45 p39 p46 hu)
   let p48:=fun hu=>k250 p47 hu
   let p49:=nn (fun hu=>k382 p0 p48 hu)
   let p50:=fun hu=>k136 hu p49
   let p51:=fun hu=>k229 hu p47
   let p52:=nn (fun hu=>k17 hu p50 p51)
   let p53:=fun hu=>k189 hu p52
   let p54:=fun hu=>k346 hu
   let p55:=fun hu=>k230 hu p49
   let p56:=nn (fun hu=>k43 p54 p55 hu)
   let p57:=fun hu=>k292 hu p56
   let p58:=nn (fun hu=>k14 p53 hu p57)
   let p59:=fun hu=>k171 p58 hu
   let p60:=fun hu=>k194 p47 hu
   let p61:=nn (fun hu=>k60 hu p59 p60)
   let p62:=fun hu=>k96 hu p61
   let p63:=fun hu=>k121 p42 hu
   let p64:=fun hu=>k277 p47 hu
   let p65:=nn (fun hu=>k70 p63 hu p64)
   let p66:=fun hu=>k246 hu p65
   let p67:=fun hu=>k269 hu a1
   let p68:=nn (fun hu=>k22 hu p66 p67)
   let p69:=fun hu=>k109 p68 hu
   let p70:=fun hu=>k218 p47 hu
   let p71:=nn (fun hu=>k62 p69 hu p70)
   let p72:=fun hu=>k237 hu p71
   let p73:=fun hu=>k309 hu
   let p74:=fun hu=>k394 hu a1
   let p75:=nn (fun hu=>k72 hu p73 p74)
   let p76:=fun hu=>k94 hu p75
   let p77:=fun hu=>k139 hu p58
   let p78:=nn (fun hu=>k13 p76 p77 hu)
   let p79:=fun hu=>k290 p78 hu
   k48 p62 p72 p79
  have k412:c 1 = 1 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k411 hu a1
   let p1:=fun hu=>k187 a0 hu
   let p2:=fun hu=>k265 hu a1
   let p3:=nn (fun hu=>k63 hu p1 p2)
   let p4:=fun hu=>k146 hu p3
   let p5:=fun hu=>k347 hu
   let p6:=fun hu=>k155 a0 hu
   let p7:=nn (fun hu=>k61 p5 p6 hu)
   let p8:=fun hu=>k128 hu p7
   let p9:=nn (fun hu=>k24 p4 hu p8)
   let p10:=fun hu=>k88 p9 hu
   let p11:=fun hu=>k309 hu
   let p12:=fun hu=>k394 hu a1
   let p13:=nn (fun hu=>k72 hu p11 p12)
   let p14:=fun hu=>k80 hu p13
   let p15:=fun hu=>k130 a0 hu
   let p16:=nn (fun hu=>k67 p14 p15 hu)
   let p17:=fun hu=>k76 hu p16
   k27 p0 p10 p17
  have k413:c 49 = 2 → c 5 ≠ 1 → c 14 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k412 hu a3
   let p1:=fun hu=>k131 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k182 p2 hu
   let p4:=fun hu=>k256 hu a3
   let p5:=nn (fun hu=>k33 p3 hu p4)
   let p6:=fun hu=>k271 p5 hu
   let p7:=fun hu=>k163 hu a0
   let p8:=nn (fun hu=>k39 hu p6 p7)
   let p9:=fun hu=>k90 hu p8
   let p10:=fun hu=>k411 hu a3
   let p11:=fun hu=>k76 hu a0
   let p12:=nn (fun hu=>k27 p10 hu p11)
   let p13:=fun hu=>k142 p12 hu
   let p14:=fun hu=>k211 hu p12
   let p15:=nn (fun hu=>k20 hu p14 a2)
   let p16:=fun hu=>k132 hu p15
   let p17:=nn (fun hu=>k8 p16 a1 hu)
   let p18:=fun hu=>k175 p17 hu
   k38 p9 p13 p18
  have k414:c 34 = 1 → c 33 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k394 hu a2
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k80 hu p2
   let p4:=fun hu=>k150 a0 hu
   let p5:=fun hu=>k250 a1 hu
   let p6:=nn (fun hu=>k56 hu p4 p5)
   let p7:=fun hu=>k201 hu p6
   let p8:=fun hu=>k345 hu
   let p9:=fun hu=>k243 a0 hu
   let p10:=nn (fun hu=>k59 p8 p9 hu)
   let p11:=fun hu=>k178 hu p10
   let p12:=nn (fun hu=>k15 p7 hu p11)
   let p13:=fun hu=>k233 hu p12
   let p14:=fun hu=>k108 hu p10
   let p15:=fun hu=>k413 hu p13 p14 a2
   let p16:=nn (fun hu=>k67 p3 hu p15)
   let p17:=fun hu=>k283 hu p16
   let p18:=fun hu=>k94 hu p2
   let p19:=fun hu=>k136 hu a0
   let p20:=fun hu=>k229 hu a1
   let p21:=nn (fun hu=>k17 hu p19 p20)
   let p22:=fun hu=>k189 hu p21
   let p23:=fun hu=>k346 hu
   let p24:=fun hu=>k230 hu a0
   let p25:=nn (fun hu=>k43 p23 p24 hu)
   let p26:=fun hu=>k292 hu p25
   let p27:=nn (fun hu=>k14 p22 hu p26)
   let p28:=fun hu=>k139 hu p27
   let p29:=nn (fun hu=>k13 p18 p28 hu)
   let p30:=fun hu=>k120 p29 hu
   let p31:=nn (fun hu=>k52 hu p17 p30)
   let p32:=fun hu=>k115 hu p31
   let p33:=fun hu=>k412 hu a2
   let p34:=fun hu=>k265 hu a2
   let p35:=fun hu=>k385 hu p33 p34
   let p36:=fun hu=>k411 hu a2
   let p37:=fun hu=>k75 hu p16
   let p38:=nn (fun hu=>k27 p36 p37 hu)
   let p39:=fun hu=>k89 hu p38
   k24 p32 p35 p39
  have k415:c 10 = 0 → c 16 ≠ 0 → c 37 ≠ 1 → c 27 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k232 hu a0
   let p1:=fun hu=>k381 hu a2 p0 a3
   let p2:=nn (fun hu=>k23 a1 hu p1)
   let p3:=fun hu=>k103 a0 hu
   let p4:=nn (fun hu=>k47 p3 hu a4)
   k166 p2 p4
  have k416:c 49 = 1 → c 33 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k250 a1 hu
   let p1:=fun hu=>k414 hu a1 a2
   let p2:=fun hu=>k382 hu p0 p1
   let p3:=fun hu=>k130 hu a0
   let p4:=fun hu=>k265 hu a2
   let p5:=fun hu=>k385 hu p3 p4
   let p6:=fun hu=>k411 hu a2
   let p7:=fun hu=>k75 hu a0
   let p8:=nn (fun hu=>k27 p6 p7 hu)
   let p9:=fun hu=>k89 hu p8
   let p10:=nn (fun hu=>k24 hu p5 p9)
   let p11:=fun hu=>k115 p10 hu
   let p12:=fun hu=>k376 hu p5 p11 p4
   let p13:=fun hu=>k218 a1 hu
   let p14:=fun hu=>k283 hu a0
   let p15:=nn (fun hu=>k52 p11 p14 hu)
   let p16:=fun hu=>k120 hu p15
   let p17:=fun hu=>k269 hu a2
   let p18:=nn (fun hu=>k380 hu p12 p11 p13 p16 p17)
   let p19:=fun hu=>k109 hu p18
   let p20:=nn (fun hu=>k22 p19 hu p17)
   let p21:=fun hu=>k246 p20 hu
   let p22:=fun hu=>k277 a1 hu
   let p23:=nn (fun hu=>k70 hu p21 p22)
   let p24:=fun hu=>k121 hu p23
   let p25:=fun hu=>k299 hu a2
   let p26:=nn (fun hu=>k34 p24 hu p25)
   let p27:=fun hu=>k101 p26 hu
   let p28:=fun hu=>k262 hu a1
   let p29:=nn (fun hu=>k44 hu p27 p28)
   let p30:=fun hu=>k82 hu p29
   let p31:=fun hu=>k113 p26 hu
   let p32:=fun hu=>k143 p8 hu
   let p33:=fun hu=>k295 a1 hu
   let p34:=fun hu=>k415 hu p30 p31 p32 p33
   let p35:=nn (fun hu=>k15 p34 p2 hu)
   let p36:=fun hu=>k234 hu p35
   let p37:=fun hu=>k396 hu p2 p36
   let p38:=fun hu=>k212 hu p8
   let p39:=nn (fun hu=>k20 hu p37 p38)
   let p40:=fun hu=>k132 hu p39
   let p41:=nn (fun hu=>k8 p40 hu p36)
   let p42:=fun hu=>k381 hu p31 p40 p32
   let p43:=nn (fun hu=>k23 p30 hu p42)
   k207 p41 p43
  have k417:c 33 = 2 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k394 hu a1
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k94 hu p2
   let p4:=fun hu=>k412 hu a1
   let p5:=fun hu=>k80 hu p2
   let p6:=fun hu=>k416 hu a0 a1
   let p7:=nn (fun hu=>k67 p5 p6 hu)
   let p8:=fun hu=>k131 hu p7
   let p9:=nn (fun hu=>k2 hu p4 p8)
   let p10:=fun hu=>k182 p9 hu
   let p11:=fun hu=>k256 hu a1
   let p12:=nn (fun hu=>k33 p10 hu p11)
   let p13:=fun hu=>k225 p12 hu
   let p14:=fun hu=>k271 p12 hu
   let p15:=fun hu=>k163 hu p7
   let p16:=nn (fun hu=>k39 hu p14 p15)
   let p17:=fun hu=>k90 hu p16
   let p18:=fun hu=>k411 hu a1
   let p19:=fun hu=>k76 hu p7
   let p20:=nn (fun hu=>k27 p18 hu p19)
   let p21:=fun hu=>k142 p20 hu
   let p22:=nn (fun hu=>k38 p17 p21 hu)
   let p23:=fun hu=>k175 hu p22
   let p24:=fun hu=>k361 hu p13 p23 p17
   let p25:=fun hu=>k250 a0 hu
   let p26:=fun hu=>k414 hu a0 a1
   let p27:=fun hu=>k382 hu p25 p26
   let p28:=fun hu=>k406 hu p24 p13 p25 p26 p27 p23 a1
   let p29:=nn (fun hu=>k13 p3 hu p28)
   let p30:=fun hu=>k284 hu p7
   let p31:=nn (fun hu=>k407 a0 hu p24 p13 p30 a1)
   k289 p29 p31
  have k418:c 34 ≠ 1 → c 42 ≠ 0 → c 10 ≠ 1 → c 19 = 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k412 hu a4
   let p1:=fun hu=>k309 hu
   let p2:=fun hu=>k394 hu a4
   let p3:=nn (fun hu=>k72 hu p1 p2)
   let p4:=fun hu=>k80 hu p3
   let p5:=fun hu=>k75 a3 hu
   let p6:=nn (fun hu=>k67 p4 p5 hu)
   let p7:=fun hu=>k131 hu p6
   let p8:=nn (fun hu=>k2 hu p0 p7)
   let p9:=fun hu=>k182 p8 hu
   let p10:=fun hu=>k256 hu a4
   let p11:=nn (fun hu=>k33 p9 hu p10)
   let p12:=fun hu=>k225 p11 hu
   let p13:=fun hu=>k271 p11 hu
   let p14:=fun hu=>k163 hu p6
   let p15:=nn (fun hu=>k39 hu p13 p14)
   let p16:=fun hu=>k90 hu p15
   let p17:=fun hu=>k142 a3 hu
   let p18:=nn (fun hu=>k38 p16 p17 hu)
   let p19:=fun hu=>k175 hu p18
   let p20:=fun hu=>k361 hu p12 p19 p16
   let p21:=fun hu=>k417 hu a4
   let p22:=fun hu=>k299 hu a4
   let p23:=nn (fun hu=>k409 hu p21 p22 p20 p12 a0 a2 p19)
   let p24:=nn (fun hu=>k408 p23 a1 hu a0)
   let p25:=fun hu=>k203 hu p24
   let p26:=nn (fun hu=>k15 hu a2 p25)
   let p27:=fun hu=>k103 p26 hu
   let p28:=fun hu=>k359 hu a2 p19 p27
   let p29:=fun hu=>k193 p23 hu
   let p30:=nn (fun hu=>k60 a1 p29 hu)
   let p31:=fun hu=>k172 hu p30
   let p32:=fun hu=>k403 hu p31 a0
   let p33:=fun hu=>k363 hu a2 p12 p32 p21 a0 p22
   k23 p20 p28 p33
  have k419:c 41 = 2 → c 10 ≠ 1 → c 19 = 1 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 hu a0
   let p1:=nn (fun hu=>k15 hu a1 p0)
   let p2:=fun hu=>k103 p1 hu
   let p3:=fun hu=>k309 hu
   let p4:=fun hu=>k394 hu a3
   let p5:=nn (fun hu=>k72 hu p3 p4)
   let p6:=fun hu=>k80 hu p5
   let p7:=fun hu=>k75 a2 hu
   let p8:=nn (fun hu=>k67 p6 p7 hu)
   let p9:=fun hu=>k108 hu a0
   let p10:=nn (fun hu=>k413 p8 hu p9 a3)
   let p11:=fun hu=>k207 p10 hu
   let p12:=fun hu=>k412 hu a3
   let p13:=fun hu=>k131 hu p8
   let p14:=nn (fun hu=>k2 hu p12 p13)
   let p15:=fun hu=>k182 p14 hu
   let p16:=fun hu=>k256 hu a3
   let p17:=nn (fun hu=>k33 p15 hu p16)
   let p18:=fun hu=>k225 p17 hu
   let p19:=fun hu=>k10 p10 hu
   let p20:=fun hu=>k271 p17 hu
   let p21:=fun hu=>k163 hu p8
   let p22:=nn (fun hu=>k39 hu p20 p21)
   let p23:=fun hu=>k90 hu p22
   let p24:=fun hu=>k360 hu p11 p18 a1 p19 p23
   let p25:=nn (fun hu=>k47 p2 hu p24)
   let p26:=fun hu=>k294 hu p25
   let p27:=fun hu=>k417 hu a3
   let p28:=nn (fun hu=>k45 hu p26 p27)
   let p29:=fun hu=>k260 hu p28
   let p30:=fun hu=>k361 hu p18 p19 p23
   let p31:=nn (fun hu=>k23 p30 p11 hu)
   let p32:=fun hu=>k84 p31 hu
   let p33:=fun hu=>k388 hu p18 p30 p32
   let p34:=fun hu=>k299 hu a3
   let p35:=nn (fun hu=>k34 p33 hu p34)
   let p36:=fun hu=>k101 p35 hu
   k44 p29 p36 p32
  have k420:c 10 ≠ 1 → c 19 = 1 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k412 hu a2
   let p1:=fun hu=>k309 hu
   let p2:=fun hu=>k394 hu a2
   let p3:=nn (fun hu=>k72 hu p1 p2)
   let p4:=fun hu=>k80 hu p3
   let p5:=fun hu=>k75 a1 hu
   let p6:=nn (fun hu=>k67 p4 p5 hu)
   let p7:=fun hu=>k131 hu p6
   let p8:=nn (fun hu=>k2 hu p0 p7)
   let p9:=fun hu=>k182 p8 hu
   let p10:=fun hu=>k256 hu a2
   let p11:=nn (fun hu=>k33 p9 hu p10)
   let p12:=fun hu=>k225 p11 hu
   let p13:=fun hu=>k271 p11 hu
   let p14:=fun hu=>k163 hu p6
   let p15:=nn (fun hu=>k39 hu p13 p14)
   let p16:=fun hu=>k90 hu p15
   let p17:=fun hu=>k142 a1 hu
   let p18:=nn (fun hu=>k38 p16 p17 hu)
   let p19:=fun hu=>k175 hu p18
   let p20:=fun hu=>k361 hu p12 p19 p16
   let p21:=fun hu=>k94 hu p3
   let p22:=fun hu=>k345 hu
   let p23:=fun hu=>k419 hu a0 a1 a2
   let p24:=nn (fun hu=>k59 p22 hu p23)
   let p25:=fun hu=>k243 hu p24
   let p26:=nn (fun hu=>k418 p25 hu a0 a1 a2)
   let p27:=fun hu=>k96 hu p26
   let p28:=fun hu=>k186 p8 hu
   let p29:=fun hu=>k265 hu a2
   let p30:=nn (fun hu=>k63 p28 hu p29)
   let p31:=fun hu=>k214 hu p30
   let p32:=fun hu=>k284 hu p6
   let p33:=fun hu=>k398 hu p31 p32 p21
   let p34:=nn (fun hu=>k48 p27 hu p33)
   let p35:=fun hu=>k289 hu p34
   let p36:=nn (fun hu=>k13 p21 p35 hu)
   let p37:=fun hu=>k140 p36 hu
   let p38:=fun hu=>k403 hu p37 p25
   let p39:=fun hu=>k417 hu a2
   let p40:=fun hu=>k299 hu a2
   let p41:=fun hu=>k363 hu a0 p12 p38 p39 p25 p40
   let p42:=nn (fun hu=>k23 p20 hu p41)
   let p43:=fun hu=>k192 hu p26
   let p44:=nn (fun hu=>k45 p43 hu p39)
   let p45:=nn (fun hu=>k404 p44 p38 hu p25)
   let p46:=fun hu=>k203 hu p45
   let p47:=nn (fun hu=>k15 hu a0 p46)
   let p48:=fun hu=>k103 p47 hu
   k359 p42 a0 p19 p48
  have k421:c 19 = 1 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k394 hu a1
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k80 hu p2
   let p4:=fun hu=>k75 a0 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=nn (fun hu=>k420 hu a0 a1)
   let p7:=fun hu=>k233 hu p6
   let p8:=fun hu=>k345 hu
   let p9:=fun hu=>k177 p6 hu
   let p10:=nn (fun hu=>k59 p8 p9 hu)
   let p11:=fun hu=>k108 hu p10
   k413 p5 p7 p11 a1
  have k422:c 53 = 2 → False :=fun a0=>
   let p0:=fun hu=>k412 hu a0
   let p1:=fun hu=>k265 hu a0
   let p2:=fun hu=>k385 hu p0 p1
   let p3:=fun hu=>k411 hu a0
   let p4:=fun hu=>k421 hu a0
   let p5:=nn (fun hu=>k27 p3 p4 hu)
   let p6:=fun hu=>k89 hu p5
   let p7:=nn (fun hu=>k24 hu p2 p6)
   let p8:=fun hu=>k115 p7 hu
   let p9:=fun hu=>k376 hu p2 p8 p1
   let p10:=fun hu=>k309 hu
   let p11:=fun hu=>k394 hu a0
   let p12:=nn (fun hu=>k72 hu p10 p11)
   let p13:=fun hu=>k94 hu p12
   let p14:=fun hu=>k80 hu p12
   let p15:=fun hu=>k76 p5 hu
   let p16:=nn (fun hu=>k67 p14 hu p15)
   let p17:=fun hu=>k283 hu p16
   let p18:=nn (fun hu=>k52 p8 p17 hu)
   let p19:=fun hu=>k120 hu p18
   let p20:=nn (fun hu=>k13 p13 hu p19)
   let p21:=fun hu=>k289 p20 hu
   let p22:=fun hu=>k269 hu a0
   let p23:=nn (fun hu=>k375 p9 p21 hu p8 p19 p22)
   let p24:=fun hu=>k216 hu p23
   let p25:=fun hu=>k417 hu a0
   let p26:=nn (fun hu=>k45 p24 hu p25)
   let p27:=fun hu=>k261 hu p26
   let p28:=fun hu=>k294 p26 hu
   let p29:=fun hu=>k249 p26 hu
   let p30:=fun hu=>k228 hu p26
   let p31:=fun hu=>k193 p26 hu
   let p32:=fun hu=>k368 hu p31 p2 p8 p19 p1
   let p33:=fun hu=>k139 p20 hu
   let p34:=nn (fun hu=>k14 p32 p33 hu)
   let p35:=fun hu=>k191 p34 hu
   let p36:=nn (fun hu=>k17 hu p30 p35)
   let p37:=fun hu=>k135 p36 hu
   let p38:=fun hu=>k346 hu
   let p39:=fun hu=>k292 p34 hu
   let p40:=nn (fun hu=>k43 p38 hu p39)
   let p41:=fun hu=>k230 p40 hu
   let p42:=nn (fun hu=>k46 p37 p41 hu)
   let p43:=fun hu=>k151 p42 hu
   let p44:=nn (fun hu=>k56 hu p29 p43)
   let p45:=fun hu=>k201 hu p44
   let p46:=fun hu=>k382 hu p43 p41
   let p47:=nn (fun hu=>k15 p45 p46 hu)
   let p48:=fun hu=>k105 p47 hu
   let p49:=nn (fun hu=>k47 hu p28 p48)
   let p50:=fun hu=>k165 hu p49
   let p51:=fun hu=>k345 hu
   let p52:=fun hu=>k244 p42 hu
   let p53:=nn (fun hu=>k59 p51 hu p52)
   let p54:=fun hu=>k107 hu p53
   let p55:=fun hu=>k143 p5 hu
   let p56:=fun hu=>k369 hu p54 p55 p3
   let p57:=fun hu=>k234 hu p47
   let p58:=nn (fun hu=>k8 p56 hu p57)
   let p59:=fun hu=>k207 p58 hu
   let p60:=nn (fun hu=>k23 p50 p59 hu)
   let p61:=fun hu=>k84 p60 hu
   let p62:=nn (fun hu=>k44 hu p27 p61)
   let p63:=fun hu=>k100 hu p62
   let p64:=nn (fun hu=>k381 p60 hu p56 p55)
   let p65:=fun hu=>k113 hu p64
   let p66:=fun hu=>k299 hu a0
   k34 p63 p65 p66
  have k423:c 24 = 0 → c 1 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k182 hu a0
   let p1:=nn (fun hu=>k2 p0 a1 hu)
   let p2:=fun hu=>k188 p1 hu
   let p3:=fun hu=>k385 hu a1 p2
   let p4:=nn (fun hu=>k24 hu p3 a2)
   let p5:=fun hu=>k254 a0 hu
   let p6:=fun hu=>k422 hu
   let p7:=nn (fun hu=>k73 p5 hu p6)
   let p8:=fun hu=>k264 hu p7
   let p9:=nn (fun hu=>k63 hu p8 p2)
   k146 p4 p9
  have k424:c 33 = 0 → c 8 ≠ 2 → c 38 ≠ 0 → c 29 ≠ 1 → c 17 ≠ 1 → c 46 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k216 a0 hu
   let p2:=fun hu=>k275 a0 hu
   let p3:=nn (fun hu=>k70 p2 a6 hu)
   let p4:=fun hu=>k247 hu p3
   let p5:=nn (fun hu=>k375 a3 hu p1 a2 a1 p4)
   let p6:=fun hu=>k97 p5 hu
   let p7:=fun hu=>k368 hu p6 a4 a2 a1 a5
   let p8:=fun hu=>k192 a0 hu
   let p9:=nn (fun hu=>k60 p8 p6 hu)
   let p10:=fun hu=>k172 hu p9
   let p11:=nn (fun hu=>k14 p7 hu p10)
   let p12:=fun hu=>k291 p11 hu
   let p13:=fun hu=>k289 hu p5
   let p14:=nn (fun hu=>k13 hu p13 a1)
   let p15:=fun hu=>k94 p14 hu
   let p16:=fun hu=>k309 hu
   let p17:=nn (fun hu=>k72 p15 p16 hu)
   let p18:=fun hu=>k239 hu p17
   k43 p0 p12 p18
  have k425:c 46 ≠ 2 → c 33 ≠ 2 → c 50 ≠ 1 → c 35 ≠ 0 → c 46 ≠ 0 → c 38 ≠ 1 → c 1 ≠ 1 → c 34 ≠ 1 → c 10 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k63 a4 hu a0)
   let p1:=fun hu=>k147 hu p0
   let p2:=nn (fun hu=>k24 hu p1 a9)
   let p3:=fun hu=>k115 p2 hu
   let p4:=nn (fun hu=>k52 p3 a5 hu)
   let p5:=fun hu=>k120 hu p4
   let p6:=fun hu=>k214 hu p0
   let p7:=fun hu=>k424 hu p5 p3 p6 p1 a0 a2
   let p8:=nn (fun hu=>k45 p7 hu a1)
   let p9:=fun hu=>k193 p8 hu
   let p10:=fun hu=>k368 hu p9 p1 p3 p5 a0
   let p11:=fun hu=>k294 p8 hu
   let p12:=nn (fun hu=>k47 a3 p11 hu)
   let p13:=fun hu=>k105 hu p12
   let p14:=nn (fun hu=>k15 hu a8 p13)
   let p15:=fun hu=>k201 p14 hu
   let p16:=fun hu=>k249 p8 hu
   let p17:=nn (fun hu=>k56 p15 p16 hu)
   let p18:=fun hu=>k151 hu p17
   let p19:=nn (fun hu=>k46 hu a7 p18)
   let p20:=fun hu=>k135 hu p19
   let p21:=fun hu=>k228 hu p8
   let p22:=nn (fun hu=>k17 p20 p21 hu)
   let p23:=fun hu=>k191 hu p22
   let p24:=nn (fun hu=>k14 p10 hu p23)
   let p25:=fun hu=>k139 hu p24
   let p26:=nn (fun hu=>k13 hu p25 p5)
   let p27:=fun hu=>k94 p26 hu
   let p28:=fun hu=>k309 hu
   let p29:=fun hu=>k346 hu
   let p30:=fun hu=>k291 p24 hu
   let p31:=nn (fun hu=>k43 p29 p30 hu)
   let p32:=fun hu=>k239 p31 hu
   k72 p27 p28 p32
  have k426:c 8 = 0 → c 9 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k138 a0 hu
   let p2:=nn (fun hu=>k14 p1 hu a1)
   let p3:=fun hu=>k291 p2 hu
   let p4:=fun hu=>k94 a0 hu
   let p5:=fun hu=>k309 hu
   let p6:=nn (fun hu=>k72 p4 p5 hu)
   let p7:=fun hu=>k239 hu p6
   k43 p0 p3 p7
  have k427:c 33 = 1 → c 9 ≠ 2 → c 8 ≠ 2 → c 38 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k426 hu a1
   let p1:=nn (fun hu=>k13 p0 hu a2)
   let p2:=fun hu=>k289 p1 hu
   let p3:=fun hu=>k139 p1 hu
   let p4:=nn (fun hu=>k14 hu p3 a1)
   let p5:=fun hu=>k170 p4 hu
   let p6:=fun hu=>k193 a0 hu
   let p7:=nn (fun hu=>k60 p5 p6 hu)
   let p8:=fun hu=>k98 hu p7
   let p9:=nn (fun hu=>k48 hu p2 p8)
   let p10:=nn (fun hu=>k371 p9 hu a3 a2)
   let p11:=fun hu=>k198 hu p10
   let p12:=fun hu=>k236 p9 hu
   let p13:=fun hu=>k217 a0 hu
   let p14:=nn (fun hu=>k62 p12 p13 hu)
   let p15:=fun hu=>k111 hu p14
   k22 a4 p11 p15
  have k428:c 9 ≠ 2 → c 8 ≠ 2 → c 38 ≠ 0 → c 33 ≠ 2 → c 50 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k427 hu a0 a1 a2 a5
   let p1:=nn (fun hu=>k45 hu p0 a3)
   let p2:=fun hu=>k275 p1 hu
   let p3:=nn (fun hu=>k70 p2 a4 hu)
   let p4:=fun hu=>k247 hu p3
   let p5:=nn (fun hu=>k22 a5 hu p4)
   let p6:=fun hu=>k426 hu a0
   let p7:=nn (fun hu=>k13 p6 hu a1)
   let p8:=fun hu=>k289 p7 hu
   let p9:=fun hu=>k216 p1 hu
   let p10:=nn (fun hu=>k375 hu p8 p9 a2 a1 p4)
   k198 p5 p10
  have k429:c 33 = 0 → c 42 ≠ 2 → c 8 ≠ 2 → c 38 ≠ 0 → c 50 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=nn (fun hu=>k70 p0 a4 hu)
   let p2:=fun hu=>k247 hu p1
   let p3:=nn (fun hu=>k22 a5 hu p2)
   let p4:=fun hu=>k192 a0 hu
   let p5:=nn (fun hu=>k60 p4 hu a1)
   let p6:=fun hu=>k97 hu p5
   let p7:=fun hu=>k216 a0 hu
   let p8:=nn (fun hu=>k375 hu p6 p7 a3 a2 p2)
   k198 p3 p8
  have k430:c 38 ≠ 0 → c 33 ≠ 2 → c 50 ≠ 1 → c 35 ≠ 0 → c 15 ≠ 0 → c 38 ≠ 1 → c 34 ≠ 1 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k52 a0 a5 hu)
   let p1:=fun hu=>k120 hu p0
   let p2:=nn (fun hu=>k428 hu p1 a0 a1 a2 a4)
   let p3:=fun hu=>k172 p2 hu
   let p4:=fun hu=>k429 hu p3 p1 a0 a2 a4
   let p5:=nn (fun hu=>k45 p4 hu a1)
   let p6:=fun hu=>k294 p5 hu
   let p7:=nn (fun hu=>k47 a3 p6 hu)
   let p8:=fun hu=>k105 hu p7
   let p9:=nn (fun hu=>k15 hu a7 p8)
   let p10:=fun hu=>k201 p9 hu
   let p11:=fun hu=>k249 p5 hu
   let p12:=fun hu=>k228 hu p5
   let p13:=fun hu=>k191 p2 hu
   let p14:=nn (fun hu=>k17 hu p12 p13)
   let p15:=fun hu=>k135 p14 hu
   let p16:=nn (fun hu=>k46 p15 a6 hu)
   let p17:=fun hu=>k151 p16 hu
   k56 p10 p11 p17
  have k431:c 33 ≠ 2 → c 50 ≠ 1 → c 35 ≠ 0 → c 15 ≠ 0 → c 46 ≠ 0 → c 38 ≠ 1 → c 1 ≠ 1 → c 34 ≠ 1 → c 10 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k430 hu a0 a1 a2 a3 a5 a7 a8)
   let p1:=fun hu=>k220 hu p0
   let p2:=nn (fun hu=>k425 hu a0 a1 a2 a4 a5 a6 a7 a8 a9)
   let p3:=fun hu=>k215 hu p2
   let p4:=nn (fun hu=>k40 p1 hu p3)
   let p5:=fun hu=>k198 hu p4
   let p6:=nn (fun hu=>k22 a3 p5 hu)
   let p7:=fun hu=>k247 p6 hu
   let p8:=nn (fun hu=>k70 hu a1 p7)
   let p9:=fun hu=>k275 hu p8
   let p10:=nn (fun hu=>k45 p9 hu a0)
   let p11:=fun hu=>k294 p10 hu
   let p12:=nn (fun hu=>k47 a2 p11 hu)
   let p13:=fun hu=>k105 hu p12
   let p14:=nn (fun hu=>k15 hu a8 p13)
   let p15:=fun hu=>k201 p14 hu
   let p16:=fun hu=>k249 p10 hu
   let p17:=nn (fun hu=>k56 p15 p16 hu)
   let p18:=fun hu=>k151 hu p17
   let p19:=nn (fun hu=>k46 hu a7 p18)
   let p20:=fun hu=>k135 hu p19
   let p21:=fun hu=>k228 hu p10
   let p22:=fun hu=>k193 p10 hu
   let p23:=fun hu=>k217 p10 hu
   let p24:=fun hu=>k111 p6 hu
   let p25:=nn (fun hu=>k62 hu p23 p24)
   let p26:=fun hu=>k236 hu p25
   let p27:=fun hu=>k279 p4 hu
   let p28:=nn (fun hu=>k48 p26 p27 hu)
   let p29:=fun hu=>k98 p28 hu
   let p30:=nn (fun hu=>k60 hu p22 p29)
   let p31:=fun hu=>k170 hu p30
   let p32:=fun hu=>k118 hu p0
   let p33:=fun hu=>k290 hu p28
   let p34:=nn (fun hu=>k13 p32 hu p33)
   let p35:=fun hu=>k139 p34 hu
   let p36:=nn (fun hu=>k14 p31 p35 hu)
   let p37:=fun hu=>k191 p36 hu
   k17 p20 p21 p37
  have k432:c 49 = 1 → c 5 = 1 → c 41 = 1 → c 10 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k207 a1 hu
   let p1:=fun hu=>k130 hu a0
   let p2:=fun hu=>k89 hu a4
   let p3:=fun hu=>k423 hu p1 p2
   let p4:=fun hu=>k174 a1 hu
   let p5:=fun hu=>k143 a4 hu
   let p6:=nn (fun hu=>k38 hu p4 p5)
   let p7:=fun hu=>k90 p6 hu
   let p8:=fun hu=>k162 hu a0
   let p9:=nn (fun hu=>k39 p7 p8 hu)
   let p10:=fun hu=>k272 hu p9
   let p11:=nn (fun hu=>k33 p3 hu p10)
   let p12:=fun hu=>k225 p11 hu
   let p13:=fun hu=>k9 hu a1
   let p14:=fun hu=>k381 hu p12 p13 p5
   let p15:=nn (fun hu=>k23 hu p0 p14)
   let p16:=fun hu=>k82 p15 hu
   let p17:=fun hu=>k255 p11 hu
   let p18:=fun hu=>k422 hu
   let p19:=nn (fun hu=>k73 hu p17 p18)
   let p20:=fun hu=>k297 hu p19
   let p21:=fun hu=>k152 p6 hu
   let p22:=nn (fun hu=>k50 p21 p12 hu)
   let p23:=fun hu=>k114 hu p22
   let p24:=nn (fun hu=>k34 p20 hu p23)
   let p25:=fun hu=>k101 p24 hu
   let p26:=nn (fun hu=>k44 p16 p25 hu)
   let p27:=fun hu=>k122 p24 hu
   let p28:=fun hu=>k165 p15 hu
   let p29:=fun hu=>k267 hu p19
   let p30:=fun hu=>k263 hu p19
   let p31:=fun hu=>k283 hu a0
   let p32:=fun hu=>k243 hu a2
   let p33:=nn (fun hu=>k431 hu p27 p28 p29 p30 p31 p1 p32 a3 p2)
   k262 p26 p33
  have k433:c 5 = 1 → c 41 = 1 → c 10 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k28 hu a3
   let p1:=fun hu=>k355 hu
   let p2:=fun hu=>k432 hu a0 a1 a2 a3
   let p3:=fun hu=>k76 a3 hu
   let p4:=nn (fun hu=>k67 hu p2 p3)
   let p5:=fun hu=>k80 p4 hu
   let p6:=fun hu=>k309 hu
   let p7:=nn (fun hu=>k72 p5 p6 hu)
   let p8:=fun hu=>k223 hu p7
   let p9:=nn (fun hu=>k7 p1 hu p8)
   let p10:=fun hu=>k266 hu p9
   let p11:=fun hu=>k89 hu a3
   let p12:=fun hu=>k423 hu p10 p11
   let p13:=fun hu=>k129 hu p4
   let p14:=nn (fun hu=>k2 p13 p10 hu)
   let p15:=fun hu=>k184 p14 hu
   let p16:=nn (fun hu=>k33 p12 hu p15)
   let p17:=fun hu=>k225 p16 hu
   let p18:=fun hu=>k10 a0 hu
   let p19:=nn (fun hu=>k391 p0 p17 hu p18 a2 p7)
   let p20:=fun hu=>k82 p19 hu
   let p21:=fun hu=>k255 p16 hu
   let p22:=fun hu=>k422 hu
   let p23:=nn (fun hu=>k73 hu p21 p22)
   let p24:=fun hu=>k297 hu p23
   let p25:=fun hu=>k174 a0 hu
   let p26:=fun hu=>k143 a3 hu
   let p27:=nn (fun hu=>k38 hu p25 p26)
   let p28:=fun hu=>k152 p27 hu
   let p29:=nn (fun hu=>k50 p28 p17 hu)
   let p30:=fun hu=>k114 hu p29
   let p31:=nn (fun hu=>k34 p24 hu p30)
   let p32:=fun hu=>k101 p31 hu
   let p33:=nn (fun hu=>k44 p20 p32 hu)
   let p34:=fun hu=>k95 hu p7
   let p35:=fun hu=>k282 hu p4
   let p36:=fun hu=>k188 p14 hu
   let p37:=fun hu=>k385 hu p10 p36
   let p38:=fun hu=>k376 hu p37 p35 p36
   let p39:=fun hu=>k122 p31 hu
   let p40:=fun hu=>k424 hu p34 p35 p38 p37 p36 p39
   let p41:=fun hu=>k9 hu a0
   let p42:=fun hu=>k381 hu p17 p41 p26
   let p43:=fun hu=>k377 hu p42 p4 p7 p36
   let p44:=nn (fun hu=>k45 p40 p43 hu)
   k262 p33 p44
  have k434:c 49 = 0 → c 50 ≠ 1 → c 33 ≠ 2 → c 15 ≠ 0 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k80 a0 hu
   let p1:=fun hu=>k309 hu
   let p2:=nn (fun hu=>k72 p0 p1 hu)
   let p3:=fun hu=>k95 hu p2
   let p4:=fun hu=>k282 hu a0
   let p5:=nn (fun hu=>k428 hu p3 p4 a2 a1 a3)
   let p6:=fun hu=>k172 p5 hu
   let p7:=fun hu=>k429 hu p6 p3 p4 a1 a3
   let p8:=nn (fun hu=>k45 p7 hu a2)
   let p9:=fun hu=>k129 hu a0
   let p10:=fun hu=>k355 hu
   let p11:=fun hu=>k223 hu p2
   let p12:=nn (fun hu=>k7 p10 hu p11)
   let p13:=fun hu=>k266 hu p12
   let p14:=nn (fun hu=>k2 p9 p13 hu)
   let p15:=fun hu=>k188 p14 hu
   k370 p8 a4 a0 p2 p15
  have k435:c 50 ≠ 1 → c 33 ≠ 2 → c 53 = 0 → c 41 = 1 → c 10 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k107 hu a3
   let p1:=fun hu=>k143 a5 hu
   let p2:=fun hu=>k28 hu a5
   let p3:=fun hu=>k369 hu p0 p1 p2
   let p4:=fun hu=>k433 hu a3 a4 a5
   let p5:=nn (fun hu=>k8 p3 p4 hu)
   let p6:=fun hu=>k234 p5 hu
   let p7:=nn (fun hu=>k15 hu a4 p6)
   let p8:=fun hu=>k103 p7 hu
   let p9:=fun hu=>k267 hu a2
   let p10:=fun hu=>k263 hu a2
   let p11:=fun hu=>k201 p7 hu
   let p12:=fun hu=>k434 hu a0 a1 p9 p11
   let p13:=fun hu=>k76 a5 hu
   let p14:=nn (fun hu=>k67 p12 hu p13)
   let p15:=fun hu=>k283 hu p14
   let p16:=fun hu=>k130 hu p14
   let p17:=fun hu=>k243 hu a3
   let p18:=fun hu=>k89 hu a5
   k431 a1 a0 p8 p9 p10 p15 p16 p17 a4 p18
  have k436:c 28 = 1 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=nn (fun hu=>k67 hu p0 a1)
   let p2:=fun hu=>k80 p1 hu
   let p3:=fun hu=>k309 hu
   let p4:=fun hu=>k355 hu
   let p5:=fun hu=>k285 hu a0
   let p6:=nn (fun hu=>k7 p4 p5 hu)
   let p7:=fun hu=>k223 p6 hu
   k72 p2 p3 p7
  have k437:c 33 ≠ 2 → c 49 = 0 → c 53 = 0 → c 41 = 1 → c 10 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k254 hu a2
   let p1:=fun hu=>k161 hu a1
   let p2:=fun hu=>k69 a1 hu
   let p3:=fun hu=>k436 hu p2
   let p4:=nn (fun hu=>k39 p1 p3 hu)
   let p5:=fun hu=>k272 hu p4
   let p6:=nn (fun hu=>k33 p0 hu p5)
   let p7:=fun hu=>k225 p6 hu
   let p8:=fun hu=>k297 hu a2
   let p9:=nn (fun hu=>k435 hu a0 a2 a3 a4 a5)
   let p10:=fun hu=>k122 hu p9
   let p11:=nn (fun hu=>k34 p8 p10 hu)
   let p12:=fun hu=>k114 p11 hu
   let p13:=nn (fun hu=>k50 hu p7 p12)
   let p14:=fun hu=>k240 hu p13
   let p15:=fun hu=>k276 hu p9
   let p16:=nn (fun hu=>k45 hu p15 a0)
   let p17:=fun hu=>k260 hu p16
   let p18:=fun hu=>k102 p11 hu
   let p19:=nn (fun hu=>k44 p17 hu p18)
   let p20:=fun hu=>k83 hu p19
   let p21:=fun hu=>k107 hu a3
   let p22:=fun hu=>k143 a5 hu
   let p23:=fun hu=>k28 hu a5
   let p24:=fun hu=>k369 hu p21 p22 p23
   let p25:=fun hu=>k433 hu a3 a4 a5
   let p26:=nn (fun hu=>k8 p24 p25 hu)
   let p27:=fun hu=>k208 p26 hu
   k23 p14 p20 p27
  have k438:c 49 = 0 → c 53 = 0 → c 41 = 1 → c 10 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k297 hu a1
   let p1:=fun hu=>k107 hu a2
   let p2:=fun hu=>k143 a4 hu
   let p3:=fun hu=>k28 hu a4
   let p4:=fun hu=>k369 hu p1 p2 p3
   let p5:=fun hu=>k433 hu a2 a3 a4
   let p6:=nn (fun hu=>k8 p4 p5 hu)
   let p7:=fun hu=>k234 p6 hu
   let p8:=nn (fun hu=>k15 hu a3 p7)
   let p9:=fun hu=>k254 hu a1
   let p10:=fun hu=>k161 hu a0
   let p11:=fun hu=>k69 a0 hu
   let p12:=fun hu=>k436 hu p11
   let p13:=nn (fun hu=>k39 p10 p12 hu)
   let p14:=fun hu=>k272 hu p13
   let p15:=nn (fun hu=>k33 p9 hu p14)
   let p16:=fun hu=>k225 p15 hu
   let p17:=nn (fun hu=>k437 hu a0 a1 a2 a3 a4)
   let p18:=fun hu=>k295 p17 hu
   let p19:=nn (fun hu=>k415 p8 hu p16 p2 p18)
   let p20:=fun hu=>k82 p19 hu
   let p21:=fun hu=>k262 hu p17
   let p22:=nn (fun hu=>k44 p20 hu p21)
   let p23:=fun hu=>k101 hu p22
   let p24:=fun hu=>k240 p19 hu
   let p25:=nn (fun hu=>k50 p24 p16 hu)
   let p26:=fun hu=>k114 hu p25
   k34 p0 p23 p26
  have k439:c 37 = 1 → c 24 ≠ 0 → c 19 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k153 hu a0
   let p1:=fun hu=>k143 a2 hu
   let p2:=nn (fun hu=>k38 hu p0 p1)
   let p3:=fun hu=>k90 p2 hu
   let p4:=fun hu=>k76 a2 hu
   let p5:=fun hu=>k436 hu p4
   let p6:=fun hu=>k225 hu a0
   let p7:=nn (fun hu=>k33 a1 p6 hu)
   let p8:=fun hu=>k272 p7 hu
   k39 p3 p5 p8
  have k440:c 16 ≠ 0 → c 53 = 0 → c 41 = 1 → c 10 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k107 hu a2
   let p1:=fun hu=>k143 a4 hu
   let p2:=fun hu=>k28 hu a4
   let p3:=fun hu=>k369 hu p0 p1 p2
   let p4:=fun hu=>k433 hu a2 a3 a4
   let p5:=nn (fun hu=>k8 p3 p4 hu)
   let p6:=fun hu=>k234 p5 hu
   let p7:=nn (fun hu=>k15 hu a3 p6)
   let p8:=fun hu=>k254 hu a1
   let p9:=fun hu=>k439 hu p8 a4
   let p10:=nn (fun hu=>k415 p7 a0 p9 p1 hu)
   let p11:=fun hu=>k295 hu p10
   let p12:=fun hu=>k103 p7 hu
   let p13:=fun hu=>k267 hu a1
   let p14:=fun hu=>k263 hu a1
   let p15:=fun hu=>k438 hu a1 a2 a3 a4
   let p16:=fun hu=>k76 a4 hu
   let p17:=nn (fun hu=>k67 p15 hu p16)
   let p18:=fun hu=>k283 hu p17
   let p19:=fun hu=>k130 hu p17
   let p20:=fun hu=>k243 hu a2
   let p21:=fun hu=>k89 hu a4
   let p22:=nn (fun hu=>k431 p11 hu p12 p13 p14 p18 p19 p20 a3 p21)
   let p23:=fun hu=>k276 hu p22
   let p24:=nn (fun hu=>k45 hu p23 p11)
   let p25:=fun hu=>k260 hu p24
   let p26:=fun hu=>k208 p5 hu
   let p27:=nn (fun hu=>k23 a0 hu p26)
   let p28:=fun hu=>k83 p27 hu
   let p29:=fun hu=>k297 hu a1
   let p30:=fun hu=>k122 hu p22
   let p31:=nn (fun hu=>k34 p29 p30 hu)
   let p32:=fun hu=>k102 p31 hu
   k44 p25 p28 p32
  have k441:c 53 = 0 → c 41 = 1 → c 10 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k440 hu a0 a1 a2 a3)
   let p1:=fun hu=>k82 p0 hu
   let p2:=fun hu=>k297 hu a0
   let p3:=fun hu=>k240 p0 hu
   let p4:=fun hu=>k254 hu a0
   let p5:=fun hu=>k439 hu p4 a3
   let p6:=nn (fun hu=>k50 p3 p5 hu)
   let p7:=fun hu=>k114 hu p6
   let p8:=nn (fun hu=>k34 p2 hu p7)
   let p9:=fun hu=>k101 p8 hu
   let p10:=nn (fun hu=>k44 p1 p9 hu)
   let p11:=fun hu=>k122 p8 hu
   let p12:=fun hu=>k165 p0 hu
   let p13:=fun hu=>k267 hu a0
   let p14:=fun hu=>k263 hu a0
   let p15:=fun hu=>k438 hu a0 a1 a2 a3
   let p16:=fun hu=>k76 a3 hu
   let p17:=nn (fun hu=>k67 p15 hu p16)
   let p18:=fun hu=>k283 hu p17
   let p19:=fun hu=>k130 hu p17
   let p20:=fun hu=>k243 hu a1
   let p21:=fun hu=>k89 hu a3
   let p22:=nn (fun hu=>k431 hu p11 p12 p13 p14 p18 p19 p20 a2 p21)
   k262 p10 p22
  have k442:c 24 = 0 → c 19 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k89 hu a1
   let p2:=nn (fun hu=>k423 a0 hu p1)
   let p3:=fun hu=>k266 p2 hu
   let p4:=fun hu=>k270 a0 hu
   let p5:=fun hu=>k76 a1 hu
   let p6:=fun hu=>k436 hu p5
   let p7:=nn (fun hu=>k39 p4 p6 hu)
   let p8:=fun hu=>k286 hu p7
   k7 p0 p3 p8
  have k443:c 37 ≠ 1 → c 41 = 1 → c 10 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 hu a1
   let p1:=fun hu=>k143 a3 hu
   let p2:=fun hu=>k28 hu a3
   let p3:=fun hu=>k369 hu p0 p1 p2
   let p4:=fun hu=>k433 hu a1 a2 a3
   let p5:=nn (fun hu=>k8 p3 p4 hu)
   let p6:=fun hu=>k234 p5 hu
   let p7:=nn (fun hu=>k15 hu a2 p6)
   let p8:=fun hu=>k442 hu a3
   let p9:=fun hu=>k441 hu a1 a2 a3
   let p10:=fun hu=>k422 hu
   let p11:=nn (fun hu=>k73 p9 hu p10)
   let p12:=fun hu=>k255 hu p11
   let p13:=nn (fun hu=>k33 p8 p12 hu)
   let p14:=fun hu=>k226 p13 hu
   let p15:=nn (fun hu=>k50 hu a0 p14)
   let p16:=fun hu=>k240 hu p15
   let p17:=nn (fun hu=>k415 p7 p16 a0 p1 hu)
   let p18:=fun hu=>k295 hu p17
   let p19:=fun hu=>k381 hu a0 p3 p1
   let p20:=nn (fun hu=>k23 p16 hu p19)
   let p21:=fun hu=>k83 p20 hu
   let p22:=fun hu=>k112 hu p15
   let p23:=fun hu=>k298 hu p11
   let p24:=nn (fun hu=>k34 p22 p23 hu)
   let p25:=fun hu=>k102 p24 hu
   let p26:=nn (fun hu=>k44 hu p21 p25)
   let p27:=fun hu=>k260 p26 hu
   let p28:=nn (fun hu=>k45 p27 hu p18)
   let p29:=fun hu=>k276 p28 hu
   let p30:=fun hu=>k103 p7 hu
   let p31:=fun hu=>k76 a3 hu
   let p32:=fun hu=>k436 hu p31
   let p33:=fun hu=>k272 p13 hu
   let p34:=nn (fun hu=>k39 hu p32 p33)
   let p35:=fun hu=>k161 p34 hu
   let p36:=nn (fun hu=>k67 p35 hu p31)
   let p37:=fun hu=>k130 hu p36
   let p38:=fun hu=>k184 hu p13
   let p39:=nn (fun hu=>k2 hu p37 p38)
   let p40:=fun hu=>k186 p39 hu
   let p41:=fun hu=>k283 hu p36
   let p42:=fun hu=>k243 hu a1
   let p43:=fun hu=>k89 hu a3
   let p44:=nn (fun hu=>k431 p18 p29 p30 hu p40 p41 p37 p42 a2 p43)
   let p45:=fun hu=>k123 p24 hu
   let p46:=nn (fun hu=>k70 hu p29 p45)
   k245 p44 p46
  have k444:c 34 ≠ 1 → c 38 ≠ 1 → c 15 ≠ 0 → c 50 ≠ 1 → c 33 ≠ 2 → c 1 ≠ 1 → c 35 ≠ 0 → c 10 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k430 hu a4 a3 a6 a2 a1 a0 a7)
   let p1:=fun hu=>k115 hu p0
   let p2:=nn (fun hu=>k431 a4 a3 a6 a2 hu a1 a5 a0 a7 a8)
   let p3:=fun hu=>k64 p2 hu
   let p4:=fun hu=>k385 hu a5 p3
   k24 p1 p4 a8
  have k445:c 46 = 0 → c 1 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k146 hu a0
   let p1:=fun hu=>k64 a0 hu
   let p2:=fun hu=>k385 hu a1 p1
   k24 p0 p2 a2
  have k446:c 38 ≠ 0 → c 9 ≠ 2 → c 38 ≠ 1 → c 15 ≠ 0 → c 33 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k52 a0 a2 hu)
   let p1:=fun hu=>k120 hu p0
   k427 a4 a1 p1 a0 a3
  have k447:c 25 = 2 → c 16 ≠ 0 → c 1 ≠ 1 → c 10 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k89 hu a4
   let p1:=fun hu=>k423 hu a2 p0
   let p2:=fun hu=>k439 hu p1 a4
   let p3:=fun hu=>k345 hu
   let p4:=fun hu=>k443 p2 hu a3 a4
   let p5:=nn (fun hu=>k59 p3 p4 hu)
   let p6:=fun hu=>k178 hu p5
   let p7:=nn (fun hu=>k15 hu a3 p6)
   let p8:=fun hu=>k232 hu p7
   let p9:=fun hu=>k143 a4 hu
   let p10:=fun hu=>k381 hu p2 p8 p9
   let p11:=nn (fun hu=>k23 a1 hu p10)
   let p12:=fun hu=>k83 p11 hu
   let p13:=fun hu=>k102 a0 hu
   let p14:=nn (fun hu=>k44 hu p12 p13)
   let p15:=fun hu=>k260 p14 hu
   let p16:=nn (fun hu=>k415 p7 a1 p2 p9 hu)
   let p17:=fun hu=>k295 hu p16
   let p18:=nn (fun hu=>k45 p15 hu p17)
   let p19:=fun hu=>k193 p18 hu
   let p20:=fun hu=>k217 p18 hu
   let p21:=fun hu=>k276 p18 hu
   let p22:=fun hu=>k123 a0 hu
   let p23:=nn (fun hu=>k70 hu p21 p22)
   let p24:=fun hu=>k245 hu p23
   let p25:=fun hu=>k346 hu
   let p26:=fun hu=>k201 p7 hu
   let p27:=fun hu=>k434 hu p21 p17 p24 p26
   let p28:=fun hu=>k76 a4 hu
   let p29:=nn (fun hu=>k67 p27 hu p28)
   let p30:=fun hu=>k283 hu p29
   let p31:=fun hu=>k103 p7 hu
   let p32:=nn (fun hu=>k444 hu p30 p24 p21 p17 a2 p31 a3 p0)
   let p33:=fun hu=>k230 hu p32
   let p34:=nn (fun hu=>k43 p25 p33 hu)
   let p35:=fun hu=>k292 hu p34
   let p36:=nn (fun hu=>k446 hu p35 p30 p24 p18)
   let p37:=fun hu=>k220 hu p36
   let p38:=fun hu=>k115 hu p36
   let p39:=nn (fun hu=>k24 p38 hu p0)
   let p40:=nn (fun hu=>k385 p39 a2 hu)
   let p41:=fun hu=>k215 hu p40
   let p42:=nn (fun hu=>k40 p37 hu p41)
   let p43:=fun hu=>k198 hu p42
   let p44:=nn (fun hu=>k22 p24 p43 hu)
   let p45:=fun hu=>k111 p44 hu
   let p46:=nn (fun hu=>k62 hu p20 p45)
   let p47:=fun hu=>k236 hu p46
   let p48:=fun hu=>k279 p42 hu
   let p49:=nn (fun hu=>k48 p47 p48 hu)
   let p50:=fun hu=>k98 p49 hu
   let p51:=nn (fun hu=>k60 hu p19 p50)
   let p52:=fun hu=>k170 hu p51
   let p53:=fun hu=>k426 hu p35
   let p54:=fun hu=>k290 hu p49
   let p55:=nn (fun hu=>k13 p53 hu p54)
   let p56:=fun hu=>k139 p55 hu
   k14 p52 p56 p35
  have k448:c 33 = 1 → c 29 ≠ 2 → c 9 ≠ 2 → c 38 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=fun hu=>k217 a0 hu
   let p2:=nn (fun hu=>k446 hu a2 a3 a4 a0)
   let p3:=fun hu=>k220 hu p2
   let p4:=nn (fun hu=>k40 p3 hu a1)
   let p5:=fun hu=>k198 hu p4
   let p6:=nn (fun hu=>k22 a4 p5 hu)
   let p7:=fun hu=>k111 p6 hu
   let p8:=nn (fun hu=>k62 hu p1 p7)
   let p9:=fun hu=>k236 hu p8
   let p10:=fun hu=>k279 p4 hu
   let p11:=nn (fun hu=>k48 p9 p10 hu)
   let p12:=fun hu=>k98 p11 hu
   let p13:=nn (fun hu=>k60 hu p0 p12)
   let p14:=fun hu=>k170 hu p13
   let p15:=fun hu=>k426 hu a2
   let p16:=fun hu=>k290 hu p11
   let p17:=nn (fun hu=>k13 p15 hu p16)
   let p18:=fun hu=>k139 p17 hu
   k14 p14 p18 a2
  have k449:c 38 ≠ 0 → c 9 ≠ 2 → c 38 ≠ 1 → c 15 ≠ 0 → c 50 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k52 a0 a2 hu)
   let p1:=fun hu=>k120 hu p0
   k428 a1 p1 a0 a5 a4 a3
  have k450:c 38 ≠ 1 → c 15 ≠ 0 → c 17 ≠ 2 → c 50 ≠ 1 → c 33 ≠ 2 → c 1 ≠ 1 → c 35 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k346 hu
   let p1:=nn (fun hu=>k444 hu a0 a1 a3 a4 a5 a6 a7 a2)
   let p2:=fun hu=>k230 hu p1
   let p3:=nn (fun hu=>k43 p0 p2 hu)
   let p4:=fun hu=>k292 hu p3
   let p5:=nn (fun hu=>k449 hu p4 a0 a1 a3 a4)
   let p6:=fun hu=>k220 hu p5
   let p7:=fun hu=>k115 hu p5
   let p8:=nn (fun hu=>k24 p7 hu a2)
   let p9:=nn (fun hu=>k385 p8 a5 hu)
   let p10:=fun hu=>k215 hu p9
   let p11:=nn (fun hu=>k40 p6 hu p10)
   let p12:=fun hu=>k198 hu p11
   let p13:=nn (fun hu=>k22 a1 p12 hu)
   let p14:=fun hu=>k448 hu p10 p4 a0 a1
   let p15:=nn (fun hu=>k45 hu p14 a4)
   let p16:=fun hu=>k275 p15 hu
   let p17:=nn (fun hu=>k70 p16 a3 hu)
   k247 p13 p17
  have k451:c 37 = 0 → c 1 ≠ 1 → c 10 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k112 hu a0
   let p1:=fun hu=>k240 hu a0
   let p2:=fun hu=>k447 hu p1 a1 a2 a3
   let p3:=nn (fun hu=>k34 p0 hu p2)
   let p4:=fun hu=>k298 p3 hu
   let p5:=fun hu=>k422 hu
   let p6:=nn (fun hu=>k73 hu p4 p5)
   let p7:=fun hu=>k267 hu p6
   let p8:=fun hu=>k89 hu a3
   let p9:=fun hu=>k122 p3 hu
   let p10:=fun hu=>k345 hu
   let p11:=fun hu=>k51 a0 hu
   let p12:=fun hu=>k443 p11 hu a2 a3
   let p13:=nn (fun hu=>k59 p10 p12 hu)
   let p14:=fun hu=>k178 hu p13
   let p15:=nn (fun hu=>k15 hu a2 p14)
   let p16:=fun hu=>k143 a3 hu
   let p17:=nn (fun hu=>k415 p15 p1 p11 p16 hu)
   let p18:=fun hu=>k295 hu p17
   let p19:=fun hu=>k103 p15 hu
   let p20:=nn (fun hu=>k450 hu p7 p8 p9 p18 a1 p19 a2)
   let p21:=fun hu=>k201 p15 hu
   let p22:=fun hu=>k434 hu p9 p18 p7 p21
   let p23:=fun hu=>k76 a3 hu
   let p24:=nn (fun hu=>k67 p22 hu p23)
   k283 p20 p24
  have k452:c 33 = 2 → c 32 ≠ 1 → c 10 = 0 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 hu a0
   let p1:=nn (fun hu=>k44 hu a1 p0)
   let p2:=fun hu=>k82 hu p1
   let p3:=fun hu=>k143 a3 hu
   let p4:=fun hu=>k295 a0 hu
   let p5:=nn (fun hu=>k415 a2 p2 hu p3 p4)
   let p6:=fun hu=>k442 hu a3
   k439 p5 p6 a3
  have k453:c 1 ≠ 1 → c 10 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k89 hu a2
   let p1:=fun hu=>k423 hu a0 p0
   let p2:=fun hu=>k451 hu a0 a1 a2
   let p3:=fun hu=>k439 hu p1 a2
   let p4:=nn (fun hu=>k50 p2 p3 hu)
   let p5:=fun hu=>k226 hu p4
   let p6:=nn (fun hu=>k33 p1 hu p5)
   let p7:=fun hu=>k255 p6 hu
   let p8:=fun hu=>k422 hu
   let p9:=nn (fun hu=>k73 hu p7 p8)
   let p10:=fun hu=>k267 hu p9
   let p11:=fun hu=>k297 hu p9
   let p12:=fun hu=>k114 hu p4
   let p13:=nn (fun hu=>k34 p11 hu p12)
   let p14:=fun hu=>k122 p13 hu
   let p15:=fun hu=>k101 p13 hu
   let p16:=fun hu=>k345 hu
   let p17:=fun hu=>k443 p3 hu a1 a2
   let p18:=nn (fun hu=>k59 p16 p17 hu)
   let p19:=fun hu=>k178 hu p18
   let p20:=nn (fun hu=>k15 hu a1 p19)
   let p21:=fun hu=>k452 hu p15 p20 a2
   let p22:=fun hu=>k103 p20 hu
   let p23:=nn (fun hu=>k450 hu p10 p0 p14 p21 a0 p22 a1)
   let p24:=fun hu=>k201 p20 hu
   let p25:=fun hu=>k434 hu p14 p21 p10 p24
   let p26:=fun hu=>k76 a2 hu
   let p27:=nn (fun hu=>k67 p25 hu p26)
   k283 p23 p27
  have k454:c 1 = 1 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k67 hu p0 a1)
   let p2:=fun hu=>k161 hu p1
   let p3:=fun hu=>k436 hu a1
   let p4:=fun hu=>k355 hu
   let p5:=fun hu=>k266 a0 hu
   let p6:=nn (fun hu=>k7 p4 p5 hu)
   let p7:=fun hu=>k286 p6 hu
   k39 p2 p3 p7
  have k455:c 49 = 0 → c 19 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k442 hu a1
   let p1:=fun hu=>k439 hu p0 a1
   let p2:=fun hu=>k129 hu a0
   let p3:=fun hu=>k69 a0 hu
   let p4:=fun hu=>k454 hu p3
   let p5:=nn (fun hu=>k2 p2 p4 hu)
   let p6:=fun hu=>k184 p5 hu
   let p7:=nn (fun hu=>k33 p0 hu p6)
   let p8:=fun hu=>k255 p7 hu
   let p9:=fun hu=>k422 hu
   let p10:=nn (fun hu=>k73 hu p8 p9)
   let p11:=fun hu=>k297 hu p10
   let p12:=nn (fun hu=>k453 p4 hu a1)
   let p13:=fun hu=>k346 hu
   let p14:=fun hu=>k80 a0 hu
   let p15:=fun hu=>k309 hu
   let p16:=nn (fun hu=>k72 p14 p15 hu)
   let p17:=fun hu=>k239 hu p16
   let p18:=nn (fun hu=>k43 p13 hu p17)
   let p19:=fun hu=>k230 p18 hu
   let p20:=nn (fun hu=>k382 p12 hu p19)
   let p21:=fun hu=>k250 hu p20
   let p22:=fun hu=>k267 hu p10
   let p23:=fun hu=>k57 hu p20
   let p24:=nn (fun hu=>k434 a0 hu p21 p22 p23)
   let p25:=fun hu=>k122 hu p24
   let p26:=nn (fun hu=>k34 p11 p25 hu)
   let p27:=fun hu=>k114 p26 hu
   let p28:=nn (fun hu=>k50 hu p1 p27)
   let p29:=fun hu=>k240 hu p28
   let p30:=fun hu=>k188 p5 hu
   let p31:=fun hu=>k370 hu p23 a0 p16 p30
   let p32:=nn (fun hu=>k45 hu p31 p21)
   let p33:=fun hu=>k260 hu p32
   let p34:=fun hu=>k102 p26 hu
   let p35:=nn (fun hu=>k44 p33 hu p34)
   let p36:=fun hu=>k83 hu p35
   let p37:=fun hu=>k347 hu
   let p38:=fun hu=>k156 p5 hu
   let p39:=nn (fun hu=>k61 p37 hu p38)
   let p40:=fun hu=>k159 hu p39
   let p41:=fun hu=>k143 a1 hu
   let p42:=fun hu=>k28 hu a1
   let p43:=fun hu=>k369 hu p40 p41 p42
   let p44:=fun hu=>k381 hu p1 p43 p41
   k23 p29 p36 p44
  have k456:c 37 = 2 → c 25 ≠ 1 → c 24 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k114 hu a0
   let p1:=nn (fun hu=>k34 hu a1 p0)
   let p2:=fun hu=>k297 p1 hu
   let p3:=fun hu=>k226 hu a0
   let p4:=nn (fun hu=>k33 a2 hu p3)
   let p5:=fun hu=>k255 p4 hu
   let p6:=fun hu=>k422 hu
   k73 p2 p5 p6
  have k457:c 50 = 1 → c 33 ≠ 2 → c 19 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k442 hu a2
   let p1:=fun hu=>k439 hu p0 a2
   let p2:=fun hu=>k122 hu a0
   let p3:=fun hu=>k456 hu p2 p0
   let p4:=nn (fun hu=>k50 hu p1 p3)
   let p5:=fun hu=>k240 hu p4
   let p6:=fun hu=>k276 hu a0
   let p7:=nn (fun hu=>k45 hu p6 a1)
   let p8:=fun hu=>k293 p7 hu
   let p9:=fun hu=>k76 a2 hu
   let p10:=fun hu=>k454 hu p9
   let p11:=nn (fun hu=>k453 p10 hu a2)
   let p12:=fun hu=>k104 p11 hu
   let p13:=nn (fun hu=>k47 p8 p12 hu)
   let p14:=fun hu=>k167 hu p13
   let p15:=nn (fun hu=>k23 p5 hu p14)
   let p16:=fun hu=>k260 hu p7
   let p17:=fun hu=>k112 hu p4
   let p18:=nn (fun hu=>k34 p17 p2 hu)
   let p19:=fun hu=>k102 p18 hu
   let p20:=nn (fun hu=>k44 p16 hu p19)
   k83 p15 p20
  have k458:c 33 = 1 → c 15 ≠ 0 → c 34 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k76 a3 hu
   let p1:=fun hu=>k454 hu p0
   let p2:=nn (fun hu=>k453 p1 hu a3)
   let p3:=nn (fun hu=>k382 p2 hu a2)
   let p4:=fun hu=>k151 hu p3
   let p5:=nn (fun hu=>k46 hu a2 p4)
   let p6:=fun hu=>k135 hu p5
   let p7:=fun hu=>k228 hu a0
   let p8:=nn (fun hu=>k17 p6 p7 hu)
   let p9:=fun hu=>k191 hu p8
   let p10:=fun hu=>k455 hu a3
   let p11:=nn (fun hu=>k67 p10 hu p0)
   let p12:=fun hu=>k283 hu p11
   let p13:=nn (fun hu=>k446 hu p9 p12 a1 a0)
   let p14:=fun hu=>k115 hu p13
   let p15:=nn (fun hu=>k448 a0 hu p9 p12 a1)
   let p16:=fun hu=>k215 p15 hu
   let p17:=fun hu=>k385 hu p1 p16
   let p18:=fun hu=>k89 hu a3
   k24 p14 p17 p18
  have k459:c 46 ≠ 2 → c 15 ≠ 0 → c 52 = 2 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k239 hu a2
   let p2:=nn (fun hu=>k43 p0 hu p1)
   let p3:=fun hu=>k230 p2 hu
   let p4:=fun hu=>k458 hu a1 p3 a3
   let p5:=fun hu=>k76 a3 hu
   let p6:=fun hu=>k454 hu p5
   let p7:=nn (fun hu=>k453 p6 hu a3)
   let p8:=nn (fun hu=>k382 p7 hu p3)
   let p9:=fun hu=>k250 hu p8
   let p10:=nn (fun hu=>k45 hu p4 p9)
   let p11:=fun hu=>k95 hu a2
   let p12:=fun hu=>k385 hu p6 a0
   let p13:=fun hu=>k89 hu a3
   let p14:=nn (fun hu=>k24 hu p12 p13)
   let p15:=fun hu=>k115 p14 hu
   let p16:=fun hu=>k445 hu p6 p13
   let p17:=nn (fun hu=>k63 p16 hu a0)
   let p18:=fun hu=>k214 hu p17
   let p19:=fun hu=>k457 hu p9 a3
   k424 p10 p11 p15 p18 p12 a0 p19
  have k460:c 15 ≠ 0 → c 52 = 2 → c 19 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k95 hu a1
   let p1:=fun hu=>k346 hu
   let p2:=fun hu=>k239 hu a1
   let p3:=nn (fun hu=>k43 p1 hu p2)
   let p4:=fun hu=>k230 p3 hu
   let p5:=fun hu=>k458 hu a0 p4 a2
   let p6:=fun hu=>k76 a2 hu
   let p7:=fun hu=>k454 hu p6
   let p8:=nn (fun hu=>k453 p7 hu a2)
   let p9:=nn (fun hu=>k382 p8 hu p4)
   let p10:=fun hu=>k250 hu p9
   let p11:=nn (fun hu=>k45 hu p5 p10)
   let p12:=fun hu=>k275 p11 hu
   let p13:=fun hu=>k457 hu p10 a2
   let p14:=nn (fun hu=>k70 p12 p13 hu)
   let p15:=fun hu=>k247 hu p14
   let p16:=nn (fun hu=>k22 a0 hu p15)
   let p17:=fun hu=>k198 p16 hu
   let p18:=nn (fun hu=>k459 hu a0 a1 a2)
   let p19:=fun hu=>k215 hu p18
   let p20:=nn (fun hu=>k40 hu p17 p19)
   let p21:=fun hu=>k220 p20 hu
   let p22:=nn (fun hu=>k428 hu p0 p21 p10 p13 a0)
   let p23:=nn (fun hu=>k429 p11 hu p0 p21 p13 a0)
   k172 p22 p23
  have k461:c 52 = 2 → c 19 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k442 hu a1
   let p1:=fun hu=>k439 hu p0 a1
   let p2:=nn (fun hu=>k460 hu a0 a1)
   let p3:=fun hu=>k267 p2 hu
   let p4:=fun hu=>k394 a0 hu
   let p5:=nn (fun hu=>k73 p3 hu p4)
   let p6:=fun hu=>k298 hu p5
   let p7:=fun hu=>k456 hu p6 p0
   let p8:=nn (fun hu=>k50 hu p1 p7)
   let p9:=fun hu=>k112 hu p8
   let p10:=nn (fun hu=>k34 p9 p6 hu)
   let p11:=fun hu=>k245 p2 hu
   let p12:=fun hu=>k76 a1 hu
   let p13:=fun hu=>k454 hu p12
   let p14:=nn (fun hu=>k453 p13 hu a1)
   let p15:=fun hu=>k346 hu
   let p16:=fun hu=>k239 hu a0
   let p17:=nn (fun hu=>k43 p15 hu p16)
   let p18:=fun hu=>k230 p17 hu
   let p19:=nn (fun hu=>k382 p14 hu p18)
   let p20:=fun hu=>k250 hu p19
   let p21:=fun hu=>k457 hu p20 a1
   let p22:=nn (fun hu=>k70 p11 p21 hu)
   k123 p10 p22
  have k462:c 15 = 0 → c 50 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=fun hu=>k422 hu
   let p2:=nn (fun hu=>k73 p0 hu p1)
   let p3:=fun hu=>k298 hu p2
   let p4:=fun hu=>k245 a0 hu
   let p5:=nn (fun hu=>k70 p4 a1 hu)
   let p6:=fun hu=>k123 hu p5
   let p7:=nn (fun hu=>k34 hu p3 p6)
   let p8:=fun hu=>k442 hu a2
   let p9:=fun hu=>k439 hu p8 a2
   let p10:=fun hu=>k456 hu p3 p8
   let p11:=nn (fun hu=>k50 hu p9 p10)
   k112 p7 p11
  have k463:c 29 = 0 → c 36 ≠ 2 → c 19 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k461 hu a2
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k94 hu p2
   let p4:=fun hu=>k278 a0 hu
   let p5:=nn (fun hu=>k48 p4 hu a1)
   let p6:=fun hu=>k289 hu p5
   let p7:=nn (fun hu=>k13 p3 p6 hu)
   let p8:=fun hu=>k220 a0 hu
   let p9:=fun hu=>k455 hu a2
   let p10:=fun hu=>k76 a2 hu
   let p11:=nn (fun hu=>k67 p9 hu p10)
   let p12:=fun hu=>k283 hu p11
   let p13:=nn (fun hu=>k52 p8 p12 hu)
   k120 p7 p13
  have k464:c 29 = 2 → c 19 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k76 a1 hu
   let p1:=fun hu=>k454 hu p0
   let p2:=fun hu=>k215 a0 hu
   let p3:=fun hu=>k385 hu p1 p2
   let p4:=fun hu=>k89 hu a1
   let p5:=nn (fun hu=>k24 hu p3 p4)
   let p6:=fun hu=>k455 hu a1
   let p7:=nn (fun hu=>k67 p6 hu p0)
   let p8:=fun hu=>k283 hu p7
   let p9:=fun hu=>k222 a0 hu
   let p10:=nn (fun hu=>k52 hu p8 p9)
   k115 p5 p10
  have k465:c 50 = 2 → c 50 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k462 hu a1 a2
   let p1:=fun hu=>k247 hu a0
   let p2:=nn (fun hu=>k22 p0 hu p1)
   let p3:=fun hu=>k198 p2 hu
   let p4:=fun hu=>k464 hu a2
   let p5:=nn (fun hu=>k40 hu p3 p4)
   let p6:=nn (fun hu=>k463 p5 hu a2)
   let p7:=fun hu=>k98 p6 hu
   let p8:=fun hu=>k220 p5 hu
   let p9:=fun hu=>k455 hu a2
   let p10:=fun hu=>k76 a2 hu
   let p11:=nn (fun hu=>k67 p9 hu p10)
   let p12:=fun hu=>k283 hu p11
   let p13:=nn (fun hu=>k52 p8 p12 hu)
   let p14:=fun hu=>k120 hu p13
   let p15:=fun hu=>k429 hu p7 p14 p8 a1 p0
   let p16:=fun hu=>k277 hu a0
   let p17:=nn (fun hu=>k45 p15 hu p16)
   let p18:=fun hu=>k346 hu
   let p19:=nn (fun hu=>k449 p8 hu p12 p0 a1 p16)
   let p20:=fun hu=>k292 p19 hu
   let p21:=nn (fun hu=>k43 p18 hu p20)
   let p22:=fun hu=>k230 p21 hu
   k458 p17 p0 p22 a2
  have k466:c 33 ≠ 2 → c 38 ≠ 0 → c 50 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k455 hu a3
   let p2:=fun hu=>k76 a3 hu
   let p3:=nn (fun hu=>k67 p1 hu p2)
   let p4:=fun hu=>k283 hu p3
   let p5:=fun hu=>k462 hu a2 a3
   let p6:=nn (fun hu=>k449 a1 hu p4 p5 a2 a0)
   let p7:=fun hu=>k292 p6 hu
   let p8:=nn (fun hu=>k43 p0 hu p7)
   let p9:=fun hu=>k465 hu a2 a3
   let p10:=nn (fun hu=>k70 hu a2 p9)
   let p11:=fun hu=>k275 hu p10
   let p12:=nn (fun hu=>k45 p11 hu a0)
   let p13:=nn (fun hu=>k458 p12 p5 hu a3)
   k230 p8 p13
  have k467:c 38 ≠ 0 → c 50 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k76 a2 hu
   let p1:=fun hu=>k454 hu p0
   let p2:=nn (fun hu=>k453 p1 hu a2)
   let p3:=nn (fun hu=>k466 hu a0 a1 a2)
   let p4:=fun hu=>k250 p3 hu
   let p5:=nn (fun hu=>k382 p2 p4 hu)
   let p6:=fun hu=>k136 hu p5
   let p7:=fun hu=>k229 hu p3
   let p8:=nn (fun hu=>k17 hu p6 p7)
   let p9:=fun hu=>k189 hu p8
   let p10:=fun hu=>k309 hu
   let p11:=fun hu=>k461 hu a2
   let p12:=nn (fun hu=>k72 hu p10 p11)
   let p13:=fun hu=>k94 hu p12
   let p14:=fun hu=>k455 hu a2
   let p15:=nn (fun hu=>k67 p14 hu p0)
   let p16:=fun hu=>k283 hu p15
   let p17:=nn (fun hu=>k52 a0 p16 hu)
   let p18:=fun hu=>k120 hu p17
   let p19:=nn (fun hu=>k13 p13 hu p18)
   let p20:=fun hu=>k139 p19 hu
   let p21:=fun hu=>k346 hu
   let p22:=fun hu=>k230 hu p5
   let p23:=nn (fun hu=>k43 p21 p22 hu)
   let p24:=fun hu=>k292 hu p23
   k14 p9 p20 p24
  have k468:c 33 = 2 → c 36 ≠ 1 → c 19 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k76 a2 hu
   let p1:=fun hu=>k454 hu p0
   let p2:=nn (fun hu=>k453 p1 hu a2)
   let p3:=fun hu=>k250 a0 hu
   let p4:=nn (fun hu=>k382 p2 p3 hu)
   let p5:=fun hu=>k136 hu p4
   let p6:=fun hu=>k229 hu a0
   let p7:=nn (fun hu=>k17 hu p5 p6)
   let p8:=fun hu=>k189 hu p7
   let p9:=fun hu=>k346 hu
   let p10:=fun hu=>k230 hu p4
   let p11:=nn (fun hu=>k43 p9 p10 hu)
   let p12:=fun hu=>k292 hu p11
   let p13:=nn (fun hu=>k14 p8 hu p12)
   let p14:=fun hu=>k171 p13 hu
   let p15:=fun hu=>k194 a0 hu
   let p16:=nn (fun hu=>k60 hu p14 p15)
   let p17:=fun hu=>k96 hu p16
   let p18:=fun hu=>k309 hu
   let p19:=fun hu=>k461 hu a2
   let p20:=nn (fun hu=>k72 hu p18 p19)
   let p21:=fun hu=>k94 hu p20
   let p22:=fun hu=>k139 hu p13
   let p23:=nn (fun hu=>k13 p21 p22 hu)
   let p24:=fun hu=>k290 p23 hu
   k48 p17 a1 p24
  have k469:c 50 ≠ 1 → c 19 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k465 hu a0 a1
   let p2:=nn (fun hu=>k70 hu a0 p1)
   let p3:=fun hu=>k275 hu p2
   let p4:=nn (fun hu=>k467 hu a0 a1)
   let p5:=fun hu=>k220 hu p4
   let p6:=fun hu=>k464 hu a1
   let p7:=nn (fun hu=>k40 p5 hu p6)
   let p8:=fun hu=>k279 p7 hu
   let p9:=fun hu=>k468 hu p8 a1
   let p10:=nn (fun hu=>k45 p3 hu p9)
   let p11:=fun hu=>k462 hu a0 a1
   let p12:=nn (fun hu=>k458 p10 p11 hu a1)
   let p13:=fun hu=>k230 hu p12
   let p14:=fun hu=>k53 p4 hu
   let p15:=nn (fun hu=>k448 p10 p6 hu p14 p11)
   let p16:=fun hu=>k292 p15 hu
   k43 p0 p13 p16
  have k470:c 19 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k469 hu a0)
   let p1:=nn (fun hu=>k457 p0 hu a0)
   let p2:=nn (fun hu=>k468 p1 hu a0)
   let p3:=fun hu=>k49 p2 hu
   let p4:=fun hu=>k463 hu p3 a0
   let p5:=fun hu=>k279 hu p2
   let p6:=fun hu=>k464 hu a0
   k40 p4 p5 p6
  have k471:c 38 = 0 → c 15 ≠ 0 → c 29 ≠ 1 → c 16 ≠ 0 → c 5 ≠ 1 → c 49 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k40 p0 a2 hu)
   let p2:=fun hu=>k199 hu p1
   let p3:=nn (fun hu=>k22 a1 hu p2)
   let p4:=fun hu=>k268 p3 hu
   let p5:=fun hu=>k422 hu
   let p6:=nn (fun hu=>k73 hu p4 p5)
   let p7:=fun hu=>k254 hu p6
   let p8:=fun hu=>k347 hu
   let p9:=fun hu=>k115 hu a0
   let p10:=fun hu=>k263 hu p6
   let p11:=fun hu=>k215 p1 hu
   let p12:=nn (fun hu=>k63 p10 hu p11)
   let p13:=fun hu=>k147 hu p12
   let p14:=nn (fun hu=>k24 p9 p13 hu)
   let p15:=fun hu=>k128 p14 hu
   let p16:=nn (fun hu=>k61 p8 hu p15)
   let p17:=fun hu=>k159 hu p16
   let p18:=nn (fun hu=>k20 hu p17 a6)
   let p19:=fun hu=>k210 p18 hu
   let p20:=fun hu=>k470 hu
   let p21:=nn (fun hu=>k27 p19 hu p20)
   let p22:=fun hu=>k142 p21 hu
   let p23:=fun hu=>k132 hu p18
   let p24:=nn (fun hu=>k8 p23 a4 hu)
   let p25:=fun hu=>k175 p24 hu
   let p26:=nn (fun hu=>k38 hu p22 p25)
   let p27:=fun hu=>k90 p26 hu
   let p28:=fun hu=>k75 p21 hu
   let p29:=nn (fun hu=>k67 a5 p28 hu)
   let p30:=fun hu=>k163 hu p29
   let p31:=nn (fun hu=>k39 p27 hu p30)
   let p32:=fun hu=>k271 hu p31
   let p33:=fun hu=>k152 p26 hu
   let p34:=fun hu=>k208 p24 hu
   let p35:=nn (fun hu=>k23 a3 hu p34)
   let p36:=fun hu=>k241 p35 hu
   let p37:=nn (fun hu=>k50 p33 p36 hu)
   let p38:=fun hu=>k226 hu p37
   k33 p7 p32 p38
  have k472:c 14 = 0 → c 24 ≠ 0 → c 28 ≠ 2 → c 16 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=fun hu=>k470 hu
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k142 p2 hu
   let p4:=fun hu=>k132 hu a0
   let p5:=nn (fun hu=>k8 p4 a4 hu)
   let p6:=fun hu=>k175 p5 hu
   let p7:=nn (fun hu=>k38 hu p3 p6)
   let p8:=fun hu=>k90 p7 hu
   let p9:=nn (fun hu=>k39 p8 hu a2)
   let p10:=fun hu=>k271 hu p9
   let p11:=fun hu=>k152 p7 hu
   let p12:=fun hu=>k208 p5 hu
   let p13:=nn (fun hu=>k23 a3 hu p12)
   let p14:=fun hu=>k241 p13 hu
   let p15:=nn (fun hu=>k50 p11 p14 hu)
   let p16:=fun hu=>k226 hu p15
   k33 a1 p10 p16
  have k473:c 14 = 1 → c 17 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=fun hu=>k470 hu
   let p2:=nn (fun hu=>k27 hu p0 p1)
   let p3:=fun hu=>k87 hu p2
   let p4:=fun hu=>k347 hu
   let p5:=fun hu=>k159 a0 hu
   let p6:=nn (fun hu=>k61 p4 p5 hu)
   let p7:=fun hu=>k128 hu p6
   k24 p3 a1 p7
  have k474:c 34 = 1 → c 33 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=fun hu=>k250 a1 hu
   let p2:=nn (fun hu=>k56 hu p0 p1)
   let p3:=fun hu=>k201 hu p2
   let p4:=fun hu=>k345 hu
   let p5:=fun hu=>k243 a0 hu
   let p6:=nn (fun hu=>k59 p4 p5 hu)
   let p7:=fun hu=>k178 hu p6
   let p8:=nn (fun hu=>k15 p3 hu p7)
   let p9:=fun hu=>k104 p8 hu
   let p10:=fun hu=>k295 a1 hu
   let p11:=nn (fun hu=>k47 hu p9 p10)
   let p12:=fun hu=>k165 hu p11
   let p13:=fun hu=>k136 hu a0
   let p14:=fun hu=>k229 hu a1
   let p15:=nn (fun hu=>k17 hu p13 p14)
   let p16:=fun hu=>k189 hu p15
   let p17:=fun hu=>k346 hu
   let p18:=fun hu=>k230 hu a0
   let p19:=nn (fun hu=>k43 p17 p18 hu)
   let p20:=fun hu=>k292 hu p19
   let p21:=nn (fun hu=>k14 p16 hu p20)
   let p22:=fun hu=>k171 p21 hu
   let p23:=fun hu=>k194 a1 hu
   let p24:=nn (fun hu=>k60 hu p22 p23)
   let p25:=fun hu=>k96 hu p24
   let p26:=fun hu=>k426 hu p20
   let p27:=fun hu=>k139 hu p21
   let p28:=nn (fun hu=>k13 p26 p27 hu)
   let p29:=fun hu=>k290 p28 hu
   let p30:=nn (fun hu=>k48 p25 hu p29)
   let p31:=fun hu=>k237 p30 hu
   let p32:=fun hu=>k218 a1 hu
   let p33:=nn (fun hu=>k62 hu p31 p32)
   let p34:=fun hu=>k109 hu p33
   let p35:=fun hu=>k279 hu p30
   let p36:=fun hu=>k233 hu p8
   let p37:=fun hu=>k309 hu
   let p38:=fun hu=>k239 p19 hu
   let p39:=nn (fun hu=>k72 hu p37 p38)
   let p40:=fun hu=>k80 hu p39
   let p41:=fun hu=>k108 hu p6
   let p42:=fun hu=>k471 hu p34 p35 p12 p36 p40 p41
   let p43:=fun hu=>k120 p28 hu
   let p44:=nn (fun hu=>k52 p42 hu p43)
   let p45:=fun hu=>k116 hu p44
   let p46:=fun hu=>k473 hu p45
   let p47:=nn (fun hu=>k20 hu p46 p41)
   let p48:=fun hu=>k132 hu p47
   let p49:=nn (fun hu=>k8 p48 p36 hu)
   let p50:=fun hu=>k208 p49 hu
   let p51:=nn (fun hu=>k23 p12 hu p50)
   let p52:=fun hu=>k241 p51 hu
   let p53:=fun hu=>k262 hu a1
   let p54:=fun hu=>k388 hu p52 p12 p53
   let p55:=fun hu=>k283 p44 hu
   let p56:=nn (fun hu=>k67 p40 p55 hu)
   let p57:=fun hu=>k163 hu p56
   let p58:=nn (fun hu=>k472 p47 hu p57 p12 p36)
   let p59:=fun hu=>k254 p58 hu
   let p60:=fun hu=>k417 a1 hu
   let p61:=nn (fun hu=>k73 p59 hu p60)
   let p62:=fun hu=>k298 hu p61
   let p63:=nn (fun hu=>k34 p54 p62 hu)
   let p64:=fun hu=>k224 p58 hu
   let p65:=nn (fun hu=>k50 p64 p52 hu)
   k114 p63 p65
  have k475:c 49 = 2 → c 24 = 0 → c 38 = 1 → c 17 ≠ 1 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k81 a0 hu
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k94 hu p2
   let p4:=fun hu=>k119 hu a2
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k140 p5 hu
   let p7:=fun hu=>k474 hu a4
   let p8:=nn (fun hu=>k401 a4 hu p6 p7)
   let p9:=fun hu=>k97 hu p8
   let p10:=fun hu=>k221 hu a2
   let p11:=fun hu=>k55 a2 hu
   let p12:=fun hu=>k398 hu p10 p11 p3
   let p13:=nn (fun hu=>k48 hu p9 p12)
   let p14:=fun hu=>k278 hu p13
   let p15:=fun hu=>k347 hu
   let p16:=fun hu=>k182 hu a1
   let p17:=fun hu=>k131 hu a0
   let p18:=nn (fun hu=>k2 p16 hu p17)
   let p19:=fun hu=>k155 p18 hu
   let p20:=nn (fun hu=>k61 p15 p19 hu)
   let p21:=fun hu=>k128 hu p20
   let p22:=nn (fun hu=>k24 hu a3 p21)
   let p23:=fun hu=>k146 p22 hu
   let p24:=fun hu=>k187 p18 hu
   let p25:=nn (fun hu=>k63 p23 p24 hu)
   let p26:=fun hu=>k215 hu p25
   k40 p14 p10 p26
  have k476:c 24 = 0 → c 38 = 1 → c 19 = 1 → c 33 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=fun hu=>k417 a3 hu
   let p2:=nn (fun hu=>k73 p0 hu p1)
   let p3:=fun hu=>k268 hu p2
   let p4:=fun hu=>k264 hu p2
   let p5:=fun hu=>k182 hu a0
   let p6:=fun hu=>k88 hu a2
   let p7:=fun hu=>k475 hu a0 a1 p6 a3
   let p8:=fun hu=>k454 hu p7
   let p9:=nn (fun hu=>k2 p5 p8 hu)
   let p10:=fun hu=>k188 p9 hu
   let p11:=nn (fun hu=>k63 hu p4 p10)
   let p12:=fun hu=>k213 hu p11
   let p13:=fun hu=>k221 hu a1
   let p14:=nn (fun hu=>k40 p12 p13 hu)
   let p15:=fun hu=>k199 hu p14
   let p16:=nn (fun hu=>k22 hu p3 p15)
   let p17:=fun hu=>k53 hu a1
   let p18:=fun hu=>k218 a3 hu
   let p19:=fun hu=>k75 a2 hu
   let p20:=nn (fun hu=>k67 hu p19 p7)
   let p21:=fun hu=>k80 p20 hu
   let p22:=fun hu=>k309 hu
   let p23:=nn (fun hu=>k72 p21 p22 hu)
   let p24:=fun hu=>k95 hu p23
   let p25:=nn (fun hu=>k380 hu p13 p17 p18 p24 p15)
   k109 p16 p25
  have k477:c 37 = 2 → c 37 ≠ 1 → c 24 ≠ 0 → c 5 ≠ 0 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k456 a0 hu a2)
   let p1:=fun hu=>k101 p0 hu
   let p2:=fun hu=>k262 hu a4
   let p3:=nn (fun hu=>k44 hu p1 p2)
   let p4:=fun hu=>k82 hu p3
   let p5:=fun hu=>k242 hu a0
   let p6:=nn (fun hu=>k23 p4 hu p5)
   let p7:=fun hu=>k207 hu p6
   let p8:=fun hu=>k154 hu a0
   let p9:=fun hu=>k295 a4 hu
   let p10:=fun hu=>k415 hu p4 a1 p8 p9
   let p11:=fun hu=>k250 a4 hu
   let p12:=fun hu=>k474 hu a4
   let p13:=fun hu=>k382 hu p11 p12
   let p14:=nn (fun hu=>k15 p10 p13 hu)
   let p15:=fun hu=>k234 hu p14
   k8 a3 p7 p15
  have k478:c 52 = 0 → c 38 = 1 → c 19 = 1 → c 33 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k94 hu a0
   let p2:=fun hu=>k119 hu a1
   let p3:=nn (fun hu=>k13 p1 p2 hu)
   let p4:=fun hu=>k140 p3 hu
   let p5:=fun hu=>k474 hu a3
   let p6:=nn (fun hu=>k401 a3 hu p4 p5)
   let p7:=fun hu=>k97 hu p6
   let p8:=fun hu=>k221 hu a1
   let p9:=fun hu=>k55 a1 hu
   let p10:=fun hu=>k398 hu p8 p9 p1
   let p11:=nn (fun hu=>k48 hu p7 p10)
   let p12:=fun hu=>k236 p11 hu
   let p13:=fun hu=>k218 a3 hu
   let p14:=nn (fun hu=>k62 p12 hu p13)
   let p15:=fun hu=>k110 hu p14
   let p16:=fun hu=>k278 hu p11
   let p17:=nn (fun hu=>k40 p16 p8 hu)
   let p18:=fun hu=>k199 hu p17
   let p19:=nn (fun hu=>k22 hu p15 p18)
   let p20:=fun hu=>k267 p19 hu
   let p21:=fun hu=>k417 a3 hu
   let p22:=nn (fun hu=>k73 p20 hu p21)
   let p23:=fun hu=>k264 hu p22
   let p24:=fun hu=>k215 p17 hu
   let p25:=nn (fun hu=>k63 hu p23 p24)
   let p26:=fun hu=>k186 hu p25
   let p27:=fun hu=>k80 hu a0
   let p28:=fun hu=>k75 a2 hu
   let p29:=nn (fun hu=>k67 p27 p28 hu)
   let p30:=fun hu=>k131 hu p29
   let p31:=nn (fun hu=>k2 p26 hu p30)
   let p32:=fun hu=>k155 p31 hu
   let p33:=fun hu=>k146 hu p25
   let p34:=fun hu=>k88 hu a2
   let p35:=nn (fun hu=>k24 p33 p34 hu)
   let p36:=fun hu=>k128 p35 hu
   k61 p0 p32 p36
  have k479:c 38 = 1 → c 14 = 0 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k210 a1 hu
   let p1:=fun hu=>k470 hu
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k142 p2 hu
   let p4:=fun hu=>k283 a0 hu
   let p5:=fun hu=>k478 hu a0 p2 a2
   let p6:=fun hu=>k309 hu
   let p7:=nn (fun hu=>k72 p5 p6 hu)
   let p8:=fun hu=>k81 hu p7
   let p9:=nn (fun hu=>k67 hu p4 p8)
   let p10:=fun hu=>k161 hu p9
   let p11:=fun hu=>k436 hu p8
   let p12:=nn (fun hu=>k39 p10 p11 hu)
   let p13:=fun hu=>k92 hu p12
   let p14:=nn (fun hu=>k38 hu p3 p13)
   let p15:=fun hu=>k152 p14 hu
   let p16:=fun hu=>k476 hu a0 p2 a2
   let p17:=fun hu=>k129 hu p9
   let p18:=fun hu=>k454 hu p8
   let p19:=nn (fun hu=>k2 p17 p18 hu)
   let p20:=fun hu=>k184 p19 hu
   let p21:=nn (fun hu=>k33 p16 hu p20)
   let p22:=fun hu=>k225 p21 hu
   let p23:=fun hu=>k132 hu a1
   let p24:=fun hu=>k477 hu p22 p16 p23 a2
   k50 p15 p22 p24
  have k480:c 49 ≠ 2 → c 14 = 0 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k210 a1 hu
   let p1:=fun hu=>k470 hu
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k142 p2 hu
   let p4:=fun hu=>k75 p2 hu
   let p5:=nn (fun hu=>k67 hu p4 a0)
   let p6:=fun hu=>k161 hu p5
   let p7:=fun hu=>k436 hu a0
   let p8:=nn (fun hu=>k39 p6 p7 hu)
   let p9:=fun hu=>k92 hu p8
   let p10:=nn (fun hu=>k38 hu p3 p9)
   let p11:=fun hu=>k152 p10 hu
   let p12:=fun hu=>k454 hu a0
   let p13:=fun hu=>k282 hu p5
   let p14:=fun hu=>k479 hu a1 a2
   let p15:=nn (fun hu=>k52 p13 p14 hu)
   let p16:=fun hu=>k117 hu p15
   let p17:=fun hu=>k423 hu p12 p16
   let p18:=fun hu=>k129 hu p5
   let p19:=nn (fun hu=>k2 p18 p12 hu)
   let p20:=fun hu=>k184 p19 hu
   let p21:=nn (fun hu=>k33 p17 hu p20)
   let p22:=fun hu=>k225 p21 hu
   let p23:=fun hu=>k132 hu a1
   let p24:=fun hu=>k477 hu p22 p17 p23 a2
   k50 p11 p22 p24
  have k481:c 14 = 0 → c 33 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k309 hu
   let p1:=nn (fun hu=>k480 hu a0 a1)
   let p2:=fun hu=>k81 p1 hu
   let p3:=nn (fun hu=>k72 hu p0 p2)
   let p4:=fun hu=>k94 hu p3
   let p5:=fun hu=>k158 a0 hu
   let p6:=fun hu=>k479 hu a0 a1
   let p7:=fun hu=>k284 hu p1
   let p8:=nn (fun hu=>k52 hu p6 p7)
   let p9:=fun hu=>k115 hu p8
   let p10:=fun hu=>k210 a0 hu
   let p11:=fun hu=>k470 hu
   let p12:=nn (fun hu=>k27 p10 hu p11)
   let p13:=fun hu=>k88 hu p12
   let p14:=nn (fun hu=>k24 p9 p13 hu)
   let p15:=fun hu=>k128 p14 hu
   let p16:=nn (fun hu=>k61 p5 hu p15)
   let p17:=fun hu=>k155 hu p16
   let p18:=fun hu=>k131 hu p1
   let p19:=nn (fun hu=>k2 hu p17 p18)
   let p20:=fun hu=>k186 p19 hu
   let p21:=fun hu=>k148 p14 hu
   let p22:=nn (fun hu=>k63 p20 hu p21)
   let p23:=fun hu=>k264 p22 hu
   let p24:=fun hu=>k417 a1 hu
   let p25:=nn (fun hu=>k73 hu p23 p24)
   let p26:=fun hu=>k267 hu p25
   let p27:=fun hu=>k220 hu p8
   let p28:=fun hu=>k214 hu p22
   let p29:=nn (fun hu=>k40 p27 p28 hu)
   let p30:=fun hu=>k199 hu p29
   let p31:=nn (fun hu=>k22 p26 hu p30)
   let p32:=fun hu=>k110 p31 hu
   let p33:=fun hu=>k218 a1 hu
   let p34:=nn (fun hu=>k62 hu p32 p33)
   let p35:=fun hu=>k236 hu p34
   let p36:=fun hu=>k398 hu p28 p7 p4
   let p37:=nn (fun hu=>k48 p35 hu p36)
   let p38:=fun hu=>k289 hu p37
   let p39:=nn (fun hu=>k13 p4 p38 hu)
   let p40:=fun hu=>k97 p37 hu
   let p41:=fun hu=>k474 hu a1
   let p42:=nn (fun hu=>k401 a1 p40 hu p41)
   k140 p39 p42
  have k482:c 49 = 2 → c 38 ≠ 1 → c 44 = 1 → c 33 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k81 a0 hu
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k94 hu p2
   let p4:=fun hu=>k155 hu a2
   let p5:=fun hu=>k131 hu a0
   let p6:=nn (fun hu=>k2 hu p4 p5)
   let p7:=fun hu=>k186 p6 hu
   let p8:=fun hu=>k284 hu a0
   let p9:=nn (fun hu=>k52 hu a1 p8)
   let p10:=fun hu=>k115 hu p9
   let p11:=fun hu=>k127 hu a2
   let p12:=nn (fun hu=>k24 p10 p11 hu)
   let p13:=fun hu=>k148 p12 hu
   let p14:=nn (fun hu=>k63 p7 hu p13)
   let p15:=fun hu=>k264 p14 hu
   let p16:=fun hu=>k417 a3 hu
   let p17:=nn (fun hu=>k73 hu p15 p16)
   let p18:=fun hu=>k267 hu p17
   let p19:=fun hu=>k220 hu p9
   let p20:=fun hu=>k214 hu p14
   let p21:=nn (fun hu=>k40 p19 p20 hu)
   let p22:=fun hu=>k199 hu p21
   let p23:=nn (fun hu=>k22 p18 hu p22)
   let p24:=fun hu=>k110 p23 hu
   let p25:=fun hu=>k218 a3 hu
   let p26:=nn (fun hu=>k62 hu p24 p25)
   let p27:=fun hu=>k236 hu p26
   let p28:=fun hu=>k398 hu p20 p8 p3
   let p29:=nn (fun hu=>k48 p27 hu p28)
   let p30:=fun hu=>k289 hu p29
   let p31:=nn (fun hu=>k13 p3 p30 hu)
   let p32:=fun hu=>k97 p29 hu
   let p33:=fun hu=>k474 hu a3
   let p34:=nn (fun hu=>k401 a3 p32 hu p33)
   k140 p31 p34
  have k483:c 1 = 0 → c 49 ≠ 2 → c 38 ≠ 1 → c 17 ≠ 1 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k67 p0 hu a1)
   let p2:=fun hu=>k75 hu p1
   let p3:=fun hu=>k470 hu
   let p4:=nn (fun hu=>k27 hu p2 p3)
   let p5:=fun hu=>k87 hu p4
   let p6:=nn (fun hu=>k24 p5 a3 hu)
   let p7:=fun hu=>k117 p6 hu
   let p8:=nn (fun hu=>k52 hu a2 p7)
   let p9:=fun hu=>k118 hu p8
   let p10:=fun hu=>k186 a0 hu
   let p11:=fun hu=>k148 p6 hu
   let p12:=nn (fun hu=>k63 p10 hu p11)
   let p13:=fun hu=>k264 p12 hu
   let p14:=fun hu=>k417 a4 hu
   let p15:=nn (fun hu=>k73 hu p13 p14)
   let p16:=fun hu=>k267 hu p15
   let p17:=fun hu=>k220 hu p8
   let p18:=fun hu=>k214 hu p12
   let p19:=nn (fun hu=>k40 p17 p18 hu)
   let p20:=fun hu=>k199 hu p19
   let p21:=nn (fun hu=>k22 p16 hu p20)
   let p22:=fun hu=>k110 p21 hu
   let p23:=fun hu=>k218 a4 hu
   let p24:=nn (fun hu=>k62 hu p22 p23)
   let p25:=fun hu=>k236 hu p24
   let p26:=fun hu=>k398 hu p18 p7 p9
   let p27:=nn (fun hu=>k48 p25 hu p26)
   let p28:=fun hu=>k289 hu p27
   let p29:=nn (fun hu=>k13 p9 p28 hu)
   let p30:=fun hu=>k97 p27 hu
   let p31:=fun hu=>k474 hu a4
   let p32:=nn (fun hu=>k401 a4 p30 hu p31)
   k140 p29 p32
  have k484:c 15 = 0 → c 25 ≠ 0 → c 37 ≠ 1 → c 24 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=fun hu=>k422 hu
   let p2:=nn (fun hu=>k73 p0 hu p1)
   let p3:=fun hu=>k255 hu p2
   let p4:=nn (fun hu=>k33 hu p3 a3)
   let p5:=fun hu=>k224 p4 hu
   let p6:=fun hu=>k245 a0 hu
   let p7:=nn (fun hu=>k70 p6 hu a4)
   let p8:=fun hu=>k122 hu p7
   let p9:=nn (fun hu=>k34 a1 p8 hu)
   let p10:=fun hu=>k114 p9 hu
   k50 p5 a2 p10
  have k485:c 36 = 1 → c 8 ≠ 0 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=fun hu=>k289 hu a0
   let p2:=nn (fun hu=>k13 a1 p1 hu)
   let p3:=fun hu=>k140 p2 hu
   let p4:=fun hu=>k474 hu a2
   k401 a2 p0 p3 p4
  have k486:c 53 = 1 → c 25 ≠ 0 → c 37 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k255 hu a0
   let p1:=nn (fun hu=>k33 hu p0 a3)
   let p2:=fun hu=>k224 p1 hu
   let p3:=fun hu=>k298 hu a0
   let p4:=nn (fun hu=>k34 a1 p3 hu)
   let p5:=fun hu=>k114 p4 hu
   k50 p2 a2 p5
  have k487:c 38 ≠ 2 → c 46 ≠ 2 → c 24 ≠ 2 → c 49 ≠ 2 → c 38 ≠ 1 → c 5 ≠ 2 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k52 hu a4 a0)
   let p1:=fun hu=>k282 p0 hu
   let p2:=nn (fun hu=>k67 p1 hu a3)
   let p3:=fun hu=>k75 hu p2
   let p4:=fun hu=>k470 hu
   let p5:=nn (fun hu=>k27 hu p3 p4)
   let p6:=fun hu=>k141 p5 hu
   let p7:=fun hu=>k436 hu a3
   let p8:=fun hu=>k358 hu p6 p7 a2
   let p9:=fun hu=>k361 hu p8 a5 p6
   let p10:=fun hu=>k262 hu a6
   let p11:=fun hu=>k388 hu p8 p9 p10
   let p12:=fun hu=>k277 a6 hu
   let p13:=fun hu=>k484 hu p11 p8 a2 p12
   let p14:=fun hu=>k220 hu p0
   let p15:=fun hu=>k486 hu p11 p8 a2
   let p16:=fun hu=>k417 a6 hu
   let p17:=nn (fun hu=>k73 hu p15 p16)
   let p18:=fun hu=>k263 hu p17
   let p19:=nn (fun hu=>k63 p18 hu a1)
   let p20:=fun hu=>k214 hu p19
   let p21:=nn (fun hu=>k40 p14 p20 hu)
   let p22:=fun hu=>k199 hu p21
   let p23:=nn (fun hu=>k22 p13 hu p22)
   let p24:=fun hu=>k118 hu p0
   let p25:=fun hu=>k485 hu p24 a6
   let p26:=fun hu=>k398 hu p20 a0 p24
   let p27:=nn (fun hu=>k48 hu p25 p26)
   let p28:=fun hu=>k236 p27 hu
   let p29:=fun hu=>k218 a6 hu
   let p30:=nn (fun hu=>k62 p28 hu p29)
   k110 p23 p30
  have k488:c 38 ≠ 1 → c 14 = 2 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k160 a1 hu
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k127 hu p2
   let p4:=fun hu=>k482 hu a0 p2 a2
   let p5:=fun hu=>k483 hu p4 a0 p3 a2
   let p6:=fun hu=>k155 hu p2
   let p7:=nn (fun hu=>k2 p5 p6 hu)
   let p8:=fun hu=>k188 p7 hu
   let p9:=fun hu=>k184 p7 hu
   let p10:=fun hu=>k134 hu a1
   let p11:=nn (fun hu=>k487 hu p8 p9 p4 a0 p10 a2)
   let p12:=fun hu=>k117 hu p11
   let p13:=nn (fun hu=>k24 hu p3 p12)
   let p14:=fun hu=>k87 p13 hu
   let p15:=fun hu=>k212 a1 hu
   let p16:=nn (fun hu=>k27 p14 hu p15)
   let p17:=fun hu=>k142 p16 hu
   let p18:=fun hu=>k75 p16 hu
   let p19:=nn (fun hu=>k67 hu p18 p4)
   let p20:=fun hu=>k161 hu p19
   let p21:=fun hu=>k436 hu p4
   let p22:=nn (fun hu=>k39 p20 p21 hu)
   let p23:=fun hu=>k92 hu p22
   let p24:=nn (fun hu=>k38 hu p17 p23)
   let p25:=fun hu=>k423 hu p6 p12
   let p26:=nn (fun hu=>k33 p25 hu p9)
   let p27:=fun hu=>k225 p26 hu
   let p28:=fun hu=>k21 hu a1
   let p29:=fun hu=>k369 hu p28 p23 p14
   let p30:=fun hu=>k477 hu p27 p25 p29 a2
   let p31:=nn (fun hu=>k50 hu p27 p30)
   k152 p24 p31
  have k489:c 1 = 2 → c 38 = 1 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k283 a1 hu
   let p1:=fun hu=>k131 a0 hu
   let p2:=nn (fun hu=>k67 hu p0 p1)
   let p3:=fun hu=>k74 hu p2
   let p4:=fun hu=>k470 hu
   let p5:=nn (fun hu=>k27 p3 hu p4)
   let p6:=fun hu=>k142 p5 hu
   let p7:=fun hu=>k161 hu p2
   let p8:=fun hu=>k436 hu p1
   let p9:=nn (fun hu=>k39 p7 p8 hu)
   let p10:=fun hu=>k92 hu p9
   let p11:=nn (fun hu=>k38 hu p6 p10)
   let p12:=fun hu=>k152 p11 hu
   let p13:=fun hu=>k476 hu a1 p5 a2
   let p14:=fun hu=>k184 a0 hu
   let p15:=nn (fun hu=>k33 p13 hu p14)
   let p16:=fun hu=>k225 p15 hu
   let p17:=fun hu=>k116 hu a1
   let p18:=fun hu=>k473 hu p17
   let p19:=fun hu=>k369 hu p18 p10 p3
   let p20:=fun hu=>k477 hu p16 p13 p19 a2
   k50 p12 p16 p20
  have k490:c 14 = 2 → c 33 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k347 hu
   let p2:=fun hu=>k160 a0 hu
   let p3:=nn (fun hu=>k61 p1 hu p2)
   let p4:=fun hu=>k155 hu p3
   let p5:=nn (fun hu=>k488 hu a0 a1)
   let p6:=fun hu=>k489 hu p5 a1
   let p7:=nn (fun hu=>k2 hu p4 p6)
   let p8:=fun hu=>k129 p7 hu
   let p9:=fun hu=>k283 p5 hu
   let p10:=nn (fun hu=>k67 p8 p9 hu)
   let p11:=fun hu=>k81 p10 hu
   let p12:=nn (fun hu=>k72 hu p0 p11)
   let p13:=fun hu=>k94 hu p12
   let p14:=fun hu=>k485 hu p13 a1
   let p15:=fun hu=>k221 hu p5
   let p16:=fun hu=>k55 p5 hu
   let p17:=fun hu=>k398 hu p15 p16 p13
   let p18:=nn (fun hu=>k48 hu p14 p17)
   let p19:=fun hu=>k236 p18 hu
   let p20:=fun hu=>k218 a1 hu
   let p21:=nn (fun hu=>k62 p19 hu p20)
   let p22:=fun hu=>k110 hu p21
   let p23:=fun hu=>k278 hu p18
   let p24:=nn (fun hu=>k40 p23 p15 hu)
   let p25:=fun hu=>k199 hu p24
   let p26:=nn (fun hu=>k22 hu p22 p25)
   let p27:=fun hu=>k267 p26 hu
   let p28:=fun hu=>k186 p7 hu
   let p29:=fun hu=>k478 p12 p5 hu a1
   let p30:=fun hu=>k212 a0 hu
   let p31:=nn (fun hu=>k27 hu p29 p30)
   let p32:=fun hu=>k87 hu p31
   let p33:=fun hu=>k116 hu p5
   let p34:=nn (fun hu=>k24 p32 p33 hu)
   let p35:=fun hu=>k148 p34 hu
   let p36:=nn (fun hu=>k63 p28 hu p35)
   let p37:=fun hu=>k264 p36 hu
   let p38:=fun hu=>k417 a1 hu
   k73 p27 p37 p38
  have k491:c 33 = 2 → False :=fun a0=>
   let p0:=fun hu=>k250 a0 hu
   let p1:=fun hu=>k474 hu a0
   let p2:=fun hu=>k382 hu p0 p1
   let p3:=fun hu=>k345 hu
   let p4:=fun hu=>k481 hu a0
   let p5:=fun hu=>k490 hu a0
   let p6:=nn (fun hu=>k20 p4 hu p5)
   let p7:=fun hu=>k107 p6 hu
   let p8:=nn (fun hu=>k59 p3 p7 hu)
   let p9:=fun hu=>k178 hu p8
   let p10:=nn (fun hu=>k15 hu p2 p9)
   let p11:=fun hu=>k211 p6 hu
   let p12:=fun hu=>k470 hu
   let p13:=nn (fun hu=>k27 hu p11 p12)
   let p14:=fun hu=>k141 p13 hu
   let p15:=nn (fun hu=>k396 p6 p2 hu)
   let p16:=fun hu=>k175 p15 hu
   let p17:=nn (fun hu=>k38 p14 hu p16)
   let p18:=fun hu=>k153 p17 hu
   let p19:=fun hu=>k295 a0 hu
   let p20:=nn (fun hu=>k415 p10 hu p18 p16 p19)
   let p21:=fun hu=>k240 p20 hu
   let p22:=nn (fun hu=>k50 p21 p18 hu)
   let p23:=fun hu=>k82 p20 hu
   let p24:=fun hu=>k262 hu a0
   let p25:=nn (fun hu=>k44 p23 hu p24)
   let p26:=fun hu=>k101 hu p25
   let p27:=nn (fun hu=>k456 p22 p26 hu)
   let p28:=fun hu=>k270 p27 hu
   let p29:=fun hu=>k91 p17 hu
   let p30:=nn (fun hu=>k39 p28 p29 hu)
   let p31:=nn (fun hu=>k473 p6 hu)
   let p32:=fun hu=>k25 p31 hu
   let p33:=nn (fun hu=>k423 p27 hu p32)
   let p34:=nn (fun hu=>k454 p33 hu)
   k163 p30 p34
  have k492:c 24 = 0 → c 37 ≠ 1 → c 27 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k270 a0 hu
   let p1:=nn (fun hu=>k39 p0 hu a3)
   let p2:=fun hu=>k91 hu p1
   let p3:=fun hu=>k224 a0 hu
   let p4:=nn (fun hu=>k50 p3 a1 hu)
   let p5:=fun hu=>k154 hu p4
   k38 a2 p2 p5
  have k493:c 16 = 2 → c 35 ≠ 0 → c 14 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k208 hu a0
   let p1:=nn (fun hu=>k396 a2 hu p0)
   let p2:=fun hu=>k167 a0 hu
   let p3:=nn (fun hu=>k47 a1 hu p2)
   k104 p1 p3
  have k494:c 16 = 1 → c 32 ≠ 0 → c 25 ≠ 1 → c 27 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k83 a0 hu
   let p1:=nn (fun hu=>k44 a1 p0 hu)
   let p2:=fun hu=>k102 hu p1
   let p3:=nn (fun hu=>k34 hu a2 p2)
   let p4:=fun hu=>k241 a0 hu
   let p5:=fun hu=>k492 hu p4 a3 a4
   let p6:=fun hu=>k456 hu a2 p5
   let p7:=nn (fun hu=>k50 hu p4 p6)
   k112 p3 p7
  have k495:c 16 = 0 → c 25 ≠ 1 → c 5 ≠ 1 → c 27 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=fun hu=>k206 hu a0
   let p2:=nn (fun hu=>k8 p1 a2 hu)
   let p3:=fun hu=>k175 p2 hu
   let p4:=nn (fun hu=>k38 a3 hu p3)
   let p5:=fun hu=>k153 p4 hu
   let p6:=nn (fun hu=>k50 p0 p5 hu)
   let p7:=fun hu=>k492 hu p5 a3 a4
   k456 p6 a1 p7
  have k496:c 32 = 0 → c 50 ≠ 0 → c 25 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k260 a0 hu
   let p1:=fun hu=>k491 hu
   let p2:=nn (fun hu=>k45 p0 hu p1)
   let p3:=fun hu=>k276 p2 hu
   let p4:=fun hu=>k100 hu a0
   let p5:=nn (fun hu=>k34 p4 a2 hu)
   let p6:=fun hu=>k123 p5 hu
   k70 a1 p3 p6
  have k497:c 32 ≠ 0 → c 25 ≠ 1 → c 14 = 1 → c 27 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k133 hu a2
   let p1:=fun hu=>k495 hu a1 p0 a3 a4
   let p2:=fun hu=>k494 hu a0 a1 a3 a4
   let p3:=nn (fun hu=>k23 p1 p2 hu)
   let p4:=nn (fun hu=>k493 p3 hu a2)
   let p5:=fun hu=>k293 hu p4
   let p6:=fun hu=>k84 p3 hu
   let p7:=nn (fun hu=>k44 a0 hu p6)
   let p8:=fun hu=>k261 p7 hu
   let p9:=fun hu=>k491 hu
   k45 p5 p8 p9
  have k498:c 25 ≠ 1 → c 14 = 1 → c 14 ≠ 2 → c 27 ≠ 0 → c 49 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k163 hu a4
   let p1:=nn (fun hu=>k497 hu a0 a1 a3 p0)
   let p2:=fun hu=>k260 p1 hu
   let p3:=fun hu=>k491 hu
   let p4:=nn (fun hu=>k45 p2 hu p3)
   let p5:=fun hu=>k228 hu p4
   let p6:=fun hu=>k284 hu a4
   let p7:=nn (fun hu=>k52 hu a5 p6)
   let p8:=nn (fun hu=>k496 p1 hu a0)
   let p9:=fun hu=>k245 hu p8
   let p10:=fun hu=>k133 hu a1
   let p11:=fun hu=>k495 hu a0 p10 a3 p0
   let p12:=fun hu=>k69 hu a4
   let p13:=nn (fun hu=>k471 p7 p9 hu p11 p10 p12 a2)
   let p14:=fun hu=>k41 p13 hu
   let p15:=nn (fun hu=>k448 p4 p14 hu a5 p9)
   let p16:=fun hu=>k191 p15 hu
   let p17:=nn (fun hu=>k17 hu p5 p16)
   let p18:=fun hu=>k135 p17 hu
   let p19:=fun hu=>k346 hu
   let p20:=fun hu=>k292 p15 hu
   let p21:=nn (fun hu=>k43 p19 hu p20)
   let p22:=fun hu=>k230 p21 hu
   let p23:=fun hu=>k345 hu
   let p24:=fun hu=>k107 a1 hu
   let p25:=nn (fun hu=>k59 p23 p24 hu)
   let p26:=fun hu=>k244 hu p25
   k46 p18 p22 p26
  have k499:c 14 ≠ 2 → c 19 = 0 → c 49 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 hu a1
   let p1:=nn (fun hu=>k20 p0 hu a0)
   let p2:=fun hu=>k141 a1 hu
   let p3:=nn (fun hu=>k498 hu p1 a0 p2 a2 a3)
   let p4:=fun hu=>k122 p3 hu
   let p5:=fun hu=>k298 p3 hu
   let p6:=fun hu=>k411 a1 hu
   let p7:=nn (fun hu=>k73 hu p5 p6)
   let p8:=fun hu=>k267 hu p7
   let p9:=fun hu=>k284 hu a2
   let p10:=nn (fun hu=>k52 hu a3 p9)
   let p11:=fun hu=>k220 hu p10
   let p12:=fun hu=>k263 hu p7
   let p13:=nn (fun hu=>k473 p1 hu)
   let p14:=fun hu=>k147 p13 hu
   let p15:=nn (fun hu=>k63 p12 p14 hu)
   let p16:=fun hu=>k215 hu p15
   let p17:=nn (fun hu=>k40 p11 hu p16)
   let p18:=fun hu=>k198 hu p17
   let p19:=nn (fun hu=>k22 p8 p18 hu)
   let p20:=fun hu=>k247 p19 hu
   let p21:=nn (fun hu=>k70 hu p4 p20)
   let p22:=fun hu=>k275 hu p21
   let p23:=fun hu=>k491 hu
   let p24:=nn (fun hu=>k45 p22 hu p23)
   let p25:=fun hu=>k228 hu p24
   let p26:=nn (fun hu=>k448 p24 p16 hu a3 p8)
   let p27:=fun hu=>k191 p26 hu
   let p28:=nn (fun hu=>k17 hu p25 p27)
   let p29:=fun hu=>k135 p28 hu
   let p30:=fun hu=>k346 hu
   let p31:=fun hu=>k292 p26 hu
   let p32:=nn (fun hu=>k43 p30 hu p31)
   let p33:=fun hu=>k230 p32 hu
   let p34:=fun hu=>k345 hu
   let p35:=fun hu=>k107 p1 hu
   let p36:=nn (fun hu=>k59 p34 p35 hu)
   let p37:=fun hu=>k244 hu p36
   k46 p29 p33 p37
  have k500:c 9 = 2 → c 42 ≠ 1 → c 36 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k172 a0 hu
   let p1:=nn (fun hu=>k60 hu a1 p0)
   let p2:=fun hu=>k96 hu p1
   let p3:=fun hu=>k140 hu a0
   let p4:=nn (fun hu=>k13 a3 hu p3)
   let p5:=fun hu=>k289 p4 hu
   k48 p2 p5 a2
  have k501:c 25 = 1 → c 36 ≠ 2 → c 34 ≠ 1 → c 10 ≠ 1 → c 5 ≠ 2 → c 27 ≠ 0 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k361 hu p0 a4 a5
   let p2:=fun hu=>k491 hu
   let p3:=fun hu=>k36 a0 hu
   let p4:=nn (fun hu=>k409 hu p2 p3 p1 p0 a2 a3 a4)
   let p5:=fun hu=>k193 p4 hu
   let p6:=fun hu=>k500 hu p5 a1 a6
   let p7:=fun hu=>k403 hu p6 a2
   let p8:=fun hu=>k363 hu a3 p0 p7 p2 a2 p3
   let p9:=nn (fun hu=>k23 p1 hu p8)
   let p10:=nn (fun hu=>k404 p4 p7 hu a2)
   let p11:=fun hu=>k203 hu p10
   let p12:=nn (fun hu=>k15 hu a3 p11)
   let p13:=fun hu=>k103 p12 hu
   k359 p9 a3 a4 p13
  have k502:c 19 = 0 → c 49 = 2 → c 38 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 hu
   let p1:=nn (fun hu=>k499 hu a0 a1 a2)
   let p2:=fun hu=>k160 p1 hu
   let p3:=nn (fun hu=>k61 p0 hu p2)
   let p4:=fun hu=>k155 hu p3
   let p5:=nn (fun hu=>k2 hu p4 a3)
   let p6:=fun hu=>k186 p5 hu
   let p7:=fun hu=>k87 hu a0
   let p8:=fun hu=>k127 hu p3
   let p9:=nn (fun hu=>k24 p7 p8 hu)
   let p10:=fun hu=>k148 p9 hu
   let p11:=nn (fun hu=>k63 p6 hu p10)
   let p12:=fun hu=>k264 p11 hu
   let p13:=fun hu=>k411 a0 hu
   let p14:=nn (fun hu=>k73 hu p12 p13)
   let p15:=fun hu=>k267 hu p14
   let p16:=fun hu=>k284 hu a1
   let p17:=nn (fun hu=>k52 hu a2 p16)
   let p18:=fun hu=>k220 hu p17
   let p19:=fun hu=>k214 hu p11
   let p20:=nn (fun hu=>k40 p18 p19 hu)
   let p21:=fun hu=>k199 hu p20
   let p22:=nn (fun hu=>k22 p15 hu p21)
   let p23:=fun hu=>k246 p22 hu
   let p24:=fun hu=>k297 hu p14
   let p25:=fun hu=>k309 hu
   let p26:=fun hu=>k81 a1 hu
   let p27:=nn (fun hu=>k72 hu p25 p26)
   let p28:=fun hu=>k94 hu p27
   let p29:=fun hu=>k398 hu p19 p16 p28
   let p30:=fun hu=>k345 hu
   let p31:=fun hu=>k108 p1 hu
   let p32:=nn (fun hu=>k59 p30 hu p31)
   let p33:=fun hu=>k243 hu p32
   let p34:=fun hu=>k177 hu p32
   let p35:=fun hu=>k134 hu p1
   let p36:=fun hu=>k141 a0 hu
   let p37:=fun hu=>k501 hu p29 p33 p34 p35 p36 p28
   let p38:=nn (fun hu=>k34 p24 p37 hu)
   let p39:=fun hu=>k123 p38 hu
   let p40:=nn (fun hu=>k70 hu p23 p39)
   let p41:=fun hu=>k275 hu p40
   let p42:=fun hu=>k491 hu
   let p43:=nn (fun hu=>k45 p41 hu p42)
   let p44:=fun hu=>k261 hu p43
   let p45:=fun hu=>k102 p38 hu
   let p46:=nn (fun hu=>k44 hu p44 p45)
   let p47:=fun hu=>k82 hu p46
   let p48:=fun hu=>k193 p43 hu
   let p49:=fun hu=>k500 hu p48 p29 p28
   let p50:=fun hu=>k403 hu p49 p33
   let p51:=nn (fun hu=>k404 p43 p50 hu p33)
   let p52:=fun hu=>k203 hu p51
   let p53:=nn (fun hu=>k15 hu p34 p52)
   let p54:=fun hu=>k103 p53 hu
   let p55:=fun hu=>k359 hu p34 p35 p54
   let p56:=nn (fun hu=>k23 p47 p55 hu)
   let p57:=fun hu=>k294 p43 hu
   let p58:=nn (fun hu=>k47 p54 p57 hu)
   k167 p56 p58
  have k503:c 41 = 1 → c 16 ≠ 0 → c 5 ≠ 2 → c 9 ≠ 2 → c 33 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k177 hu a0
   let p1:=fun hu=>k243 hu a0
   let p2:=fun hu=>k403 hu a3 p1
   let p3:=nn (fun hu=>k404 a4 p2 hu p1)
   let p4:=fun hu=>k203 hu p3
   let p5:=nn (fun hu=>k15 hu p0 p4)
   let p6:=fun hu=>k103 p5 hu
   let p7:=fun hu=>k359 hu p0 a2 p6
   let p8:=nn (fun hu=>k23 a1 p7 hu)
   let p9:=fun hu=>k294 a4 hu
   let p10:=nn (fun hu=>k47 p6 p9 hu)
   k167 p8 p10
  have k504:c 16 ≠ 0 → c 5 ≠ 2 → c 9 ≠ 2 → c 33 = 1 → c 15 ≠ 0 → c 29 ≠ 1 → c 38 = 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k503 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k59 p0 p1 hu)
   let p3:=fun hu=>k108 hu p2
   let p4:=nn (fun hu=>k471 a6 a4 a5 a0 hu a7 p3)
   let p5:=fun hu=>k233 p4 hu
   let p6:=fun hu=>k178 hu p2
   let p7:=nn (fun hu=>k15 hu p5 p6)
   let p8:=fun hu=>k103 p7 hu
   let p9:=fun hu=>k294 a3 hu
   let p10:=fun hu=>k207 p4 hu
   let p11:=nn (fun hu=>k23 a0 p10 hu)
   let p12:=fun hu=>k167 p11 hu
   k47 p8 p9 p12
  have k505:c 27 ≠ 0 → c 9 ≠ 2 → c 33 = 1 → c 25 ≠ 0 → c 15 ≠ 0 → c 29 ≠ 1 → c 27 ≠ 1 → c 38 = 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k38 a0 a6 hu)
   let p1:=fun hu=>k175 hu p0
   let p2:=nn (fun hu=>k504 hu p1 a1 a2 a4 a5 a7 a8)
   let p3:=nn (fun hu=>k361 p2 hu p1 a0)
   let p4:=fun hu=>k113 hu p3
   let p5:=fun hu=>k82 p2 hu
   let p6:=fun hu=>k261 hu a2
   let p7:=nn (fun hu=>k44 p5 p6 hu)
   let p8:=fun hu=>k102 hu p7
   k34 a3 p4 p8
  have k506:c 33 = 1 → c 25 ≠ 0 → c 15 ≠ 0 → c 36 ≠ 2 → c 29 ≠ 1 → c 24 ≠ 0 → c 27 ≠ 1 → c 8 ≠ 0 → c 38 = 0 → c 28 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k261 hu a0
   let p1:=fun hu=>k193 a0 hu
   let p2:=fun hu=>k500 hu p1 a3 a7
   let p3:=nn (fun hu=>k505 hu p2 a0 a1 a2 a4 a6 a8 a10)
   let p4:=fun hu=>k152 p3 hu
   let p5:=fun hu=>k90 p3 hu
   let p6:=nn (fun hu=>k39 p5 hu a9)
   let p7:=fun hu=>k271 hu p6
   let p8:=nn (fun hu=>k33 a5 p7 hu)
   let p9:=fun hu=>k226 p8 hu
   let p10:=nn (fun hu=>k50 p4 hu p9)
   let p11:=fun hu=>k113 hu p10
   let p12:=nn (fun hu=>k34 a1 p11 hu)
   let p13:=fun hu=>k102 p12 hu
   let p14:=nn (fun hu=>k44 hu p0 p13)
   let p15:=fun hu=>k82 hu p14
   let p16:=nn (fun hu=>k504 p15 hu p2 a0 a2 a4 a8 a10)
   let p17:=fun hu=>k241 hu p10
   let p18:=nn (fun hu=>k23 p15 p17 hu)
   k208 p16 p18
  have k507:c 16 ≠ 0 → c 16 ≠ 2 → c 35 ≠ 0 → c 15 ≠ 0 → c 29 ≠ 1 → c 38 = 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k23 a0 hu a1)
   let p1:=fun hu=>k207 hu p0
   let p2:=nn (fun hu=>k471 a5 a3 a4 a0 p1 a6 hu)
   let p3:=fun hu=>k134 hu p2
   let p4:=nn (fun hu=>k359 p0 hu p3 a2)
   let p5:=fun hu=>k345 hu
   let p6:=fun hu=>k108 p2 hu
   let p7:=nn (fun hu=>k59 p5 hu p6)
   k177 p4 p7
  have k508:c 49 = 2 → c 38 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k502 hu a0 a1 a2
   let p1:=fun hu=>k76 hu a0
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k142 p2 hu
   let p4:=fun hu=>k347 hu
   let p5:=fun hu=>k284 hu a0
   let p6:=nn (fun hu=>k52 hu a1 p5)
   let p7:=fun hu=>k115 hu p6
   let p8:=fun hu=>k88 hu p2
   let p9:=nn (fun hu=>k24 p7 p8 hu)
   let p10:=fun hu=>k128 p9 hu
   let p11:=nn (fun hu=>k61 p4 hu p10)
   let p12:=fun hu=>k155 hu p11
   let p13:=nn (fun hu=>k2 hu p12 a2)
   let p14:=fun hu=>k186 p13 hu
   let p15:=fun hu=>k148 p9 hu
   let p16:=nn (fun hu=>k63 p14 hu p15)
   let p17:=fun hu=>k264 p16 hu
   let p18:=fun hu=>k422 hu
   let p19:=nn (fun hu=>k73 hu p17 p18)
   let p20:=fun hu=>k297 hu p19
   let p21:=fun hu=>k267 hu p19
   let p22:=fun hu=>k214 hu p16
   let p23:=fun hu=>k309 hu
   let p24:=fun hu=>k81 a0 hu
   let p25:=nn (fun hu=>k72 hu p23 p24)
   let p26:=fun hu=>k94 hu p25
   let p27:=fun hu=>k398 hu p22 p5 p26
   let p28:=fun hu=>k182 p13 hu
   let p29:=fun hu=>k163 hu a0
   let p30:=fun hu=>k69 hu a0
   let p31:=fun hu=>k506 hu p20 p21 p27 p22 p28 p3 p26 p6 p29 p30
   let p32:=fun hu=>k491 hu
   let p33:=nn (fun hu=>k45 hu p31 p32)
   let p34:=fun hu=>k260 hu p33
   let p35:=fun hu=>k275 p33 hu
   let p36:=fun hu=>k220 hu p6
   let p37:=nn (fun hu=>k40 p36 p22 hu)
   let p38:=fun hu=>k199 hu p37
   let p39:=nn (fun hu=>k22 p21 hu p38)
   let p40:=fun hu=>k246 p39 hu
   let p41:=nn (fun hu=>k70 p35 p40 hu)
   let p42:=fun hu=>k123 hu p41
   let p43:=nn (fun hu=>k34 p20 hu p42)
   let p44:=fun hu=>k101 p43 hu
   let p45:=nn (fun hu=>k44 p34 p44 hu)
   let p46:=fun hu=>k84 hu p45
   let p47:=fun hu=>k293 p33 hu
   let p48:=nn (fun hu=>k507 hu p46 p47 p21 p22 p6 p30)
   let p49:=fun hu=>k240 p48 hu
   let p50:=fun hu=>k113 p43 hu
   let p51:=nn (fun hu=>k50 p49 p50 hu)
   let p52:=fun hu=>k154 hu p51
   let p53:=nn (fun hu=>k38 hu p3 p52)
   let p54:=fun hu=>k90 p53 hu
   let p55:=fun hu=>k226 hu p51
   let p56:=nn (fun hu=>k33 p28 hu p55)
   let p57:=fun hu=>k271 p56 hu
   k39 p54 p57 p29
  have k509:c 38 ≠ 2 → c 29 ≠ 1 → c 16 = 0 → c 14 ≠ 0 → c 27 ≠ 0 → c 46 ≠ 0 → c 24 ≠ 0 → c 49 ≠ 0 → c 1 ≠ 1 → c 28 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k52 hu a10 a0)
   let p1:=fun hu=>k220 hu p0
   let p2:=nn (fun hu=>k40 p1 a1 hu)
   let p3:=fun hu=>k215 p2 hu
   let p4:=nn (fun hu=>k63 a5 hu p3)
   let p5:=fun hu=>k264 p4 hu
   let p6:=fun hu=>k422 hu
   let p7:=nn (fun hu=>k73 hu p5 p6)
   let p8:=fun hu=>k297 hu p7
   let p9:=fun hu=>k267 hu p7
   let p10:=fun hu=>k118 hu p0
   let p11:=fun hu=>k398 hu a1 a0 p10
   let p12:=fun hu=>k385 hu a8 p3
   let p13:=fun hu=>k473 hu p12
   let p14:=nn (fun hu=>k20 a3 p13 hu)
   let p15:=fun hu=>k134 hu p14
   let p16:=nn (fun hu=>k361 a2 hu p15 a4)
   let p17:=fun hu=>k153 hu p16
   let p18:=nn (fun hu=>k384 a4 a2 p15 a9 hu)
   let p19:=fun hu=>k272 p18 hu
   let p20:=fun hu=>k506 hu p8 p9 p11 a1 a6 p17 p10 p0 p19 a7
   let p21:=fun hu=>k491 hu
   let p22:=nn (fun hu=>k45 hu p20 p21)
   let p23:=fun hu=>k275 p22 hu
   let p24:=fun hu=>k199 hu p2
   let p25:=nn (fun hu=>k22 p9 hu p24)
   let p26:=fun hu=>k246 p25 hu
   let p27:=fun hu=>k113 hu p16
   let p28:=nn (fun hu=>k34 p8 p27 hu)
   let p29:=fun hu=>k123 p28 hu
   k70 p23 p26 p29
  have k510:c 29 ≠ 1 → c 16 = 0 → c 14 ≠ 0 → c 27 ≠ 0 → c 17 ≠ 0 → c 46 ≠ 0 → c 24 ≠ 0 → c 49 ≠ 0 → c 1 ≠ 1 → c 28 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k509 hu a0 a1 a2 a3 a5 a6 a7 a8 a9 a10)
   let p1:=fun hu=>k120 hu p0
   let p2:=fun hu=>k54 hu p0
   let p3:=fun hu=>k491 hu
   let p4:=fun hu=>k240 a1 hu
   let p5:=fun hu=>k206 hu a1
   let p6:=fun hu=>k347 hu
   let p7:=fun hu=>k117 hu p0
   let p8:=nn (fun hu=>k24 a4 hu p7)
   let p9:=fun hu=>k127 p8 hu
   let p10:=nn (fun hu=>k61 p6 p9 hu)
   let p11:=fun hu=>k160 hu p10
   let p12:=nn (fun hu=>k20 a2 hu p11)
   let p13:=fun hu=>k133 hu p12
   let p14:=nn (fun hu=>k8 p5 p13 hu)
   let p15:=fun hu=>k175 p14 hu
   let p16:=nn (fun hu=>k38 a3 hu p15)
   let p17:=fun hu=>k153 p16 hu
   let p18:=nn (fun hu=>k50 p4 p17 hu)
   let p19:=nn (fun hu=>k456 p18 hu a6)
   let p20:=fun hu=>k122 p19 hu
   let p21:=fun hu=>k222 hu p0
   let p22:=nn (fun hu=>k40 hu a0 p21)
   let p23:=fun hu=>k197 hu p22
   let p24:=nn (fun hu=>k428 hu p1 p2 p3 p20 p23)
   let p25:=fun hu=>k172 p24 hu
   let p26:=fun hu=>k429 hu p25 p1 p2 p20 p23
   let p27:=nn (fun hu=>k45 p26 hu p3)
   let p28:=fun hu=>k228 hu p27
   let p29:=fun hu=>k191 p24 hu
   let p30:=nn (fun hu=>k17 hu p28 p29)
   let p31:=fun hu=>k346 hu
   let p32:=fun hu=>k292 p24 hu
   let p33:=nn (fun hu=>k43 p31 hu p32)
   let p34:=fun hu=>k230 p33 hu
   let p35:=fun hu=>k345 hu
   let p36:=fun hu=>k107 p12 hu
   let p37:=nn (fun hu=>k59 p35 p36 hu)
   let p38:=fun hu=>k244 hu p37
   let p39:=nn (fun hu=>k46 hu p34 p38)
   k135 p30 p39
  have k511:c 16 = 0 → c 14 ≠ 0 → c 27 ≠ 0 → c 17 ≠ 0 → c 46 ≠ 0 → c 24 ≠ 0 → c 49 ≠ 0 → c 1 ≠ 1 → c 28 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=fun hu=>k206 hu a0
   let p2:=fun hu=>k347 hu
   let p3:=nn (fun hu=>k510 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
   let p4:=fun hu=>k214 p3 hu
   let p5:=nn (fun hu=>k63 a4 p4 hu)
   let p6:=fun hu=>k148 hu p5
   let p7:=nn (fun hu=>k24 a3 hu p6)
   let p8:=fun hu=>k127 p7 hu
   let p9:=nn (fun hu=>k61 p2 p8 hu)
   let p10:=fun hu=>k160 hu p9
   let p11:=nn (fun hu=>k20 a1 hu p10)
   let p12:=fun hu=>k133 hu p11
   let p13:=nn (fun hu=>k8 p1 p12 hu)
   let p14:=fun hu=>k175 p13 hu
   let p15:=nn (fun hu=>k38 a2 hu p14)
   let p16:=fun hu=>k153 p15 hu
   let p17:=nn (fun hu=>k50 p0 p16 hu)
   let p18:=nn (fun hu=>k456 p17 hu a5)
   let p19:=fun hu=>k122 p18 hu
   let p20:=fun hu=>k226 hu p17
   let p21:=nn (fun hu=>k33 a5 hu p20)
   let p22:=fun hu=>k255 p21 hu
   let p23:=fun hu=>k422 hu
   let p24:=nn (fun hu=>k73 hu p22 p23)
   let p25:=fun hu=>k267 hu p24
   let p26:=fun hu=>k198 hu p3
   let p27:=nn (fun hu=>k22 p25 p26 hu)
   let p28:=fun hu=>k247 p27 hu
   let p29:=nn (fun hu=>k70 hu p19 p28)
   let p30:=fun hu=>k275 hu p29
   let p31:=fun hu=>k491 hu
   let p32:=nn (fun hu=>k45 p30 hu p31)
   let p33:=fun hu=>k228 hu p32
   let p34:=fun hu=>k41 p3 hu
   let p35:=nn (fun hu=>k448 p32 p34 hu a9 p25)
   let p36:=fun hu=>k191 p35 hu
   let p37:=nn (fun hu=>k17 hu p33 p36)
   let p38:=fun hu=>k135 p37 hu
   let p39:=fun hu=>k346 hu
   let p40:=fun hu=>k292 p35 hu
   let p41:=nn (fun hu=>k43 p39 hu p40)
   let p42:=fun hu=>k230 p41 hu
   let p43:=fun hu=>k345 hu
   let p44:=fun hu=>k107 p11 hu
   let p45:=nn (fun hu=>k59 p43 p44 hu)
   let p46:=fun hu=>k244 hu p45
   k46 p38 p42 p46
  have k512:c 33 = 1 → c 15 ≠ 0 → c 34 ≠ 2 → c 29 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k228 hu a0
   let p1:=nn (fun hu=>k448 a0 a3 hu a4 a1)
   let p2:=fun hu=>k191 p1 hu
   let p3:=nn (fun hu=>k17 hu p0 p2)
   let p4:=fun hu=>k135 p3 hu
   let p5:=fun hu=>k346 hu
   let p6:=fun hu=>k292 p1 hu
   let p7:=nn (fun hu=>k43 p5 hu p6)
   let p8:=fun hu=>k230 p7 hu
   k46 p4 p8 a2
  have k513:c 15 ≠ 0 → c 14 = 1 → c 15 ≠ 1 → c 29 ≠ 2 → c 16 ≠ 0 → c 24 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k107 a1 hu
   let p2:=nn (fun hu=>k59 p0 p1 hu)
   let p3:=fun hu=>k244 hu p2
   let p4:=fun hu=>k512 hu a0 p3 a3 a6
   let p5:=fun hu=>k491 hu
   let p6:=nn (fun hu=>k45 hu p4 p5)
   let p7:=fun hu=>k293 p6 hu
   let p8:=fun hu=>k493 hu p7 a1
   let p9:=nn (fun hu=>k23 a4 hu p8)
   let p10:=fun hu=>k241 p9 hu
   let p11:=fun hu=>k275 p6 hu
   let p12:=nn (fun hu=>k22 a0 a2 hu)
   let p13:=fun hu=>k247 p12 hu
   let p14:=nn (fun hu=>k70 p11 hu p13)
   let p15:=fun hu=>k122 hu p14
   let p16:=fun hu=>k456 hu p15 a5
   let p17:=nn (fun hu=>k50 hu p10 p16)
   let p18:=fun hu=>k112 hu p17
   let p19:=fun hu=>k260 hu p6
   let p20:=fun hu=>k83 p9 hu
   let p21:=nn (fun hu=>k44 p19 p20 hu)
   let p22:=fun hu=>k102 hu p21
   k34 p18 p15 p22
  have k514:c 29 = 1 → c 16 ≠ 0 → c 14 ≠ 0 → c 27 ≠ 0 → c 17 ≠ 0 → c 46 ≠ 0 → c 24 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k214 a0 hu
   let p2:=nn (fun hu=>k63 a5 p1 hu)
   let p3:=fun hu=>k148 hu p2
   let p4:=nn (fun hu=>k24 a4 hu p3)
   let p5:=fun hu=>k127 p4 hu
   let p6:=nn (fun hu=>k61 p0 p5 hu)
   let p7:=fun hu=>k160 hu p6
   let p8:=nn (fun hu=>k20 a2 hu p7)
   let p9:=fun hu=>k198 hu a0
   let p10:=fun hu=>k41 a0 hu
   let p11:=nn (fun hu=>k513 hu p8 p9 p10 a1 a6 a7)
   let p12:=fun hu=>k267 p11 hu
   let p13:=fun hu=>k422 hu
   let p14:=nn (fun hu=>k73 p12 hu p13)
   let p15:=fun hu=>k255 hu p14
   let p16:=nn (fun hu=>k33 a6 p15 hu)
   let p17:=fun hu=>k245 p11 hu
   let p18:=fun hu=>k298 hu p14
   let p19:=fun hu=>k496 hu p17 p18
   let p20:=nn (fun hu=>k497 p19 p18 p8 a3 hu)
   k272 p16 p20
  have k515:c 15 = 0 → c 29 ≠ 1 → c 46 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=fun hu=>k422 hu
   let p2:=nn (fun hu=>k73 p0 hu p1)
   let p3:=fun hu=>k264 hu p2
   let p4:=fun hu=>k197 a0 hu
   let p5:=nn (fun hu=>k40 p4 a1 hu)
   let p6:=fun hu=>k215 p5 hu
   k63 a2 p3 p6
  have k516:c 29 = 2 → c 15 ≠ 0 → c 16 ≠ 0 → c 14 ≠ 0 → c 27 ≠ 0 → c 1 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k215 a0 hu
   let p2:=fun hu=>k385 hu a5 p1
   let p3:=fun hu=>k473 hu p2
   let p4:=nn (fun hu=>k20 a3 p3 hu)
   let p5:=fun hu=>k108 p4 hu
   let p6:=nn (fun hu=>k59 p0 hu p5)
   let p7:=fun hu=>k134 hu p4
   let p8:=fun hu=>k199 hu a0
   let p9:=nn (fun hu=>k22 a1 hu p8)
   let p10:=fun hu=>k246 p9 hu
   let p11:=fun hu=>k268 p9 hu
   let p12:=fun hu=>k422 hu
   let p13:=nn (fun hu=>k73 hu p11 p12)
   let p14:=fun hu=>k297 hu p13
   let p15:=fun hu=>k280 a0 hu
   let p16:=fun hu=>k243 hu p6
   let p17:=fun hu=>k177 hu p6
   let p18:=fun hu=>k222 a0 hu
   let p19:=nn (fun hu=>k52 hu a6 p18)
   let p20:=fun hu=>k118 hu p19
   let p21:=fun hu=>k501 hu p15 p16 p17 p7 a4 p20
   let p22:=nn (fun hu=>k34 p14 p21 hu)
   let p23:=fun hu=>k123 p22 hu
   let p24:=nn (fun hu=>k70 hu p10 p23)
   let p25:=fun hu=>k275 hu p24
   let p26:=fun hu=>k491 hu
   let p27:=nn (fun hu=>k45 p25 hu p26)
   let p28:=fun hu=>k193 p27 hu
   let p29:=fun hu=>k500 hu p28 p15 p20
   k503 p6 a2 p7 p29 p27
  have k517:c 14 ≠ 0 → c 38 ≠ 1 → c 27 ≠ 0 → c 17 ≠ 0 → c 46 ≠ 0 → c 24 ≠ 0 → c 49 ≠ 0 → c 1 ≠ 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k511 hu a0 a2 a3 a4 a5 a6 a7 a8 a1
   let p1:=fun hu=>k514 hu p0 a0 a2 a3 a4 a5 a1
   let p2:=fun hu=>k515 hu p1 a4
   let p3:=fun hu=>k345 hu
   let p4:=fun hu=>k347 hu
   let p5:=fun hu=>k516 hu p2 p0 a0 a2 a7 a1
   let p6:=nn (fun hu=>k40 hu p1 p5)
   let p7:=fun hu=>k220 p6 hu
   let p8:=nn (fun hu=>k52 p7 a1 hu)
   let p9:=fun hu=>k117 hu p8
   let p10:=nn (fun hu=>k24 a3 hu p9)
   let p11:=fun hu=>k127 p10 hu
   let p12:=nn (fun hu=>k61 p4 p11 hu)
   let p13:=fun hu=>k160 hu p12
   let p14:=nn (fun hu=>k20 a0 hu p13)
   let p15:=fun hu=>k107 p14 hu
   let p16:=nn (fun hu=>k59 p3 p15 hu)
   let p17:=fun hu=>k244 hu p16
   let p18:=fun hu=>k512 hu p2 p17 p5 a1
   let p19:=fun hu=>k491 hu
   let p20:=nn (fun hu=>k45 hu p18 p19)
   let p21:=fun hu=>k120 hu p8
   let p22:=nn (fun hu=>k513 p2 p14 hu p5 p0 a5 a1)
   let p23:=fun hu=>k246 p22 hu
   let p24:=nn (fun hu=>k428 hu p21 p7 p19 p23 p2)
   let p25:=fun hu=>k172 p24 hu
   k429 p20 p25 p21 p7 p23 p2
  have k518:c 38 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k508 hu a0 a1
   let p1:=fun hu=>k454 hu p0
   let p2:=nn (fun hu=>k2 hu p1 a1)
   let p3:=fun hu=>k129 p2 hu
   let p4:=nn (fun hu=>k67 p3 hu p0)
   let p5:=fun hu=>k75 hu p4
   let p6:=fun hu=>k470 hu
   let p7:=nn (fun hu=>k27 hu p5 p6)
   let p8:=fun hu=>k210 hu p7
   let p9:=fun hu=>k141 p7 hu
   let p10:=fun hu=>k87 hu p7
   let p11:=fun hu=>k186 p2 hu
   let p12:=fun hu=>k182 p2 hu
   let p13:=fun hu=>k436 hu p0
   k517 p8 a0 p9 p10 p11 p12 p3 p1 p13
  have k519:c 33 = 0 → c 45 ≠ 1 → c 50 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=nn (fun hu=>k70 p0 hu a2)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k216 a0 hu
   let p4:=nn (fun hu=>k62 p3 a1 hu)
   let p5:=fun hu=>k111 hu p4
   k22 a3 p2 p5
  have k520:c 33 = 1 → c 32 ≠ 2 → c 9 ≠ 2 → c 41 = 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k503 a3 hu a4 a2 a0)
   let p1:=fun hu=>k261 hu a0
   let p2:=nn (fun hu=>k44 hu p1 a1)
   k82 p0 p2
  have k521:c 45 = 1 → c 36 ≠ 2 → c 15 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k237 hu a0
   let p1:=nn (fun hu=>k48 hu p0 a1)
   let p2:=fun hu=>k278 hu p1
   let p3:=fun hu=>k110 hu a0
   let p4:=nn (fun hu=>k22 a2 p3 hu)
   let p5:=fun hu=>k199 p4 hu
   k40 p2 a3 p5
  have k522:c 50 = 2 → c 25 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k123 hu a0
   let p1:=nn (fun hu=>k34 hu a1 p0)
   let p2:=fun hu=>k297 p1 hu
   let p3:=fun hu=>k247 hu a0
   let p4:=nn (fun hu=>k22 a2 hu p3)
   let p5:=fun hu=>k268 p4 hu
   let p6:=fun hu=>k422 hu
   k73 p2 p5 p6
  have k523:c 14 = 2 → c 15 ≠ 0 → c 27 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k518 hu a3)
   let p1:=fun hu=>k221 hu p0
   let p2:=fun hu=>k55 p0 hu
   let p3:=fun hu=>k309 hu
   let p4:=fun hu=>k347 hu
   let p5:=fun hu=>k160 a0 hu
   let p6:=nn (fun hu=>k61 p4 hu p5)
   let p7:=fun hu=>k155 hu p6
   let p8:=nn (fun hu=>k2 hu p7 a3)
   let p9:=fun hu=>k129 p8 hu
   let p10:=fun hu=>k283 p0 hu
   let p11:=nn (fun hu=>k67 p9 p10 hu)
   let p12:=fun hu=>k81 p11 hu
   let p13:=nn (fun hu=>k72 hu p3 p12)
   let p14:=fun hu=>k94 hu p13
   let p15:=fun hu=>k398 hu p1 p2 p14
   let p16:=fun hu=>k521 hu p15 a1 p1
   let p17:=fun hu=>k345 hu
   let p18:=fun hu=>k108 a0 hu
   let p19:=nn (fun hu=>k59 p17 hu p18)
   let p20:=fun hu=>k243 hu p19
   let p21:=fun hu=>k177 hu p19
   let p22:=fun hu=>k134 hu a0
   let p23:=fun hu=>k501 hu p15 p20 p21 p22 a2 p14
   let p24:=fun hu=>k522 hu p23 a1
   let p25:=fun hu=>k519 hu p16 p24 a1
   let p26:=fun hu=>k490 a0 hu
   let p27:=nn (fun hu=>k45 p25 hu p26)
   let p28:=fun hu=>k276 p27 hu
   let p29:=nn (fun hu=>k70 hu p28 p24)
   let p30:=fun hu=>k121 hu p29
   let p31:=fun hu=>k119 hu p0
   let p32:=nn (fun hu=>k13 p14 p31 hu)
   let p33:=fun hu=>k140 p32 hu
   let p34:=nn (fun hu=>k520 p27 hu p33 p19 p22)
   let p35:=fun hu=>k102 hu p34
   k34 p30 p23 p35
  have k524:c 25 = 1 → c 36 ≠ 2 → c 8 ≠ 0 → c 35 ≠ 1 → c 14 = 0 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k298 a0 hu
   let p1:=fun hu=>k422 hu
   let p2:=nn (fun hu=>k73 hu p0 p1)
   let p3:=fun hu=>k254 hu p2
   let p4:=fun hu=>k210 a4 hu
   let p5:=fun hu=>k122 a0 hu
   let p6:=fun hu=>k469 p5 hu
   let p7:=nn (fun hu=>k27 p4 hu p6)
   let p8:=fun hu=>k142 p7 hu
   let p9:=nn (fun hu=>k38 a5 p8 hu)
   let p10:=fun hu=>k92 p9 hu
   let p11:=fun hu=>k113 a0 hu
   let p12:=fun hu=>k175 hu p9
   let p13:=fun hu=>k361 hu p11 p12 a5
   let p14:=nn (fun hu=>k472 a4 p3 p10 p13 hu)
   let p15:=fun hu=>k207 p14 hu
   let p16:=fun hu=>k233 p14 hu
   let p17:=fun hu=>k360 hu p15 p11 p16 p12 a5
   let p18:=nn (fun hu=>k47 hu a3 p17)
   let p19:=fun hu=>k103 hu p18
   let p20:=nn (fun hu=>k15 p19 p16 hu)
   let p21:=fun hu=>k106 a4 hu
   let p22:=nn (fun hu=>k501 a0 a1 hu p16 p12 a5 a2)
   let p23:=fun hu=>k243 p22 hu
   let p24:=nn (fun hu=>k59 p21 p23 hu)
   k178 p20 p24
  have k525:c 8 ≠ 0 → c 25 ≠ 0 → c 33 = 1 → c 14 = 0 → c 27 ≠ 0 → c 38 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k132 hu a3
   let p1:=fun hu=>k210 a3 hu
   let p2:=fun hu=>k276 a2 hu
   let p3:=fun hu=>k469 p2 hu
   let p4:=nn (fun hu=>k27 p1 hu p3)
   let p5:=fun hu=>k142 p4 hu
   let p6:=nn (fun hu=>k38 a4 p5 hu)
   let p7:=fun hu=>k175 hu p6
   let p8:=nn (fun hu=>k8 p0 hu p7)
   let p9:=fun hu=>k233 p8 hu
   let p10:=fun hu=>k106 a3 hu
   let p11:=fun hu=>k261 hu a2
   let p12:=fun hu=>k221 hu a5
   let p13:=fun hu=>k55 a5 hu
   let p14:=fun hu=>k398 hu p12 p13 a0
   let p15:=fun hu=>k294 a2 hu
   let p16:=fun hu=>k524 hu p14 a0 p15 a3 a4
   let p17:=nn (fun hu=>k34 a1 p16 hu)
   let p18:=fun hu=>k102 p17 hu
   let p19:=nn (fun hu=>k44 hu p11 p18)
   let p20:=fun hu=>k82 hu p19
   let p21:=fun hu=>k193 a2 hu
   let p22:=fun hu=>k500 hu p21 p14 a0
   let p23:=fun hu=>k503 hu p20 p7 p22 a2
   let p24:=nn (fun hu=>k59 p10 p23 hu)
   let p25:=fun hu=>k178 hu p24
   let p26:=nn (fun hu=>k15 hu p9 p25)
   let p27:=fun hu=>k103 p26 hu
   let p28:=fun hu=>k207 p8 hu
   let p29:=nn (fun hu=>k23 p20 p28 hu)
   let p30:=fun hu=>k167 p29 hu
   k47 p27 p15 p30
  have k526:c 49 ≠ 2 → c 28 ≠ 2 → c 49 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k67 hu a2 a0)
   let p1:=fun hu=>k161 hu p0
   let p2:=fun hu=>k436 hu a0
   k39 p1 p2 a1
  have k527:c 33 = 1 → c 14 = 0 → c 15 ≠ 0 → c 27 ≠ 0 → c 38 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k210 a1 hu
   let p2:=fun hu=>k276 a0 hu
   let p3:=fun hu=>k469 p2 hu
   let p4:=nn (fun hu=>k27 p1 hu p3)
   let p5:=fun hu=>k142 p4 hu
   let p6:=nn (fun hu=>k38 a3 p5 hu)
   let p7:=fun hu=>k92 p6 hu
   let p8:=fun hu=>k283 a4 hu
   let p9:=nn (fun hu=>k526 hu p7 p8)
   let p10:=fun hu=>k81 p9 hu
   let p11:=nn (fun hu=>k72 hu p0 p10)
   let p12:=fun hu=>k94 hu p11
   let p13:=nn (fun hu=>k525 p12 hu a0 a1 a3 a4)
   let p14:=fun hu=>k121 p13 hu
   let p15:=fun hu=>k221 hu a4
   let p16:=fun hu=>k55 a4 hu
   let p17:=fun hu=>k398 hu p15 p16 p12
   let p18:=fun hu=>k294 a0 hu
   let p19:=fun hu=>k524 hu p17 p12 p18 a1 a3
   let p20:=fun hu=>k522 hu p19 a2
   k70 p14 p2 p20
  have k528:c 15 ≠ 0 → c 27 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k518 hu a2)
   let p1:=fun hu=>k116 hu p0
   let p2:=fun hu=>k473 hu p1
   let p3:=fun hu=>k523 hu a0 a1 a2
   let p4:=nn (fun hu=>k20 hu p2 p3)
   let p5:=fun hu=>k527 hu p4 a0 a1 p0
   let p6:=fun hu=>k491 hu
   let p7:=nn (fun hu=>k45 hu p5 p6)
   let p8:=fun hu=>k221 hu p0
   let p9:=fun hu=>k55 p0 hu
   let p10:=fun hu=>k309 hu
   let p11:=fun hu=>k210 p4 hu
   let p12:=fun hu=>k470 hu
   let p13:=nn (fun hu=>k27 p11 hu p12)
   let p14:=fun hu=>k142 p13 hu
   let p15:=nn (fun hu=>k38 a1 p14 hu)
   let p16:=fun hu=>k92 p15 hu
   let p17:=fun hu=>k283 p0 hu
   let p18:=nn (fun hu=>k526 hu p16 p17)
   let p19:=fun hu=>k81 p18 hu
   let p20:=nn (fun hu=>k72 hu p10 p19)
   let p21:=fun hu=>k94 hu p20
   let p22:=fun hu=>k398 hu p8 p9 p21
   let p23:=fun hu=>k521 hu p22 a0 p8
   let p24:=nn (fun hu=>k519 p7 p23 hu a0)
   let p25:=nn (fun hu=>k522 p24 hu a0)
   let p26:=fun hu=>k113 p25 hu
   let p27:=fun hu=>k175 hu p15
   let p28:=fun hu=>k361 hu p26 p27 a1
   let p29:=fun hu=>k132 hu p4
   let p30:=nn (fun hu=>k8 p29 hu p27)
   let p31:=fun hu=>k207 p30 hu
   let p32:=nn (fun hu=>k23 p28 p31 hu)
   let p33:=fun hu=>k260 hu p7
   let p34:=fun hu=>k101 p25 hu
   let p35:=nn (fun hu=>k44 p33 p34 hu)
   k84 p32 p35
  have k529:c 46 = 0 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k146 hu a0
   let p1:=nn (fun hu=>k518 hu a1)
   let p2:=fun hu=>k116 hu p1
   let p3:=nn (fun hu=>k24 p0 p2 hu)
   let p4:=fun hu=>k347 hu
   let p5:=fun hu=>k186 hu a0
   let p6:=nn (fun hu=>k2 p5 hu a1)
   let p7:=fun hu=>k155 p6 hu
   let p8:=nn (fun hu=>k61 p4 p7 hu)
   k128 p3 p8
  have k530:c 25 ≠ 1 → c 8 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k518 hu a2)
   let p1:=fun hu=>k221 hu p0
   let p2:=fun hu=>k55 p0 hu
   let p3:=fun hu=>k398 hu p1 p2 a1
   let p4:=fun hu=>k529 hu a2
   let p5:=fun hu=>k515 hu p1 p4
   let p6:=fun hu=>k521 hu p3 p5 p1
   let p7:=fun hu=>k522 hu a0 p5
   let p8:=fun hu=>k519 hu p6 p7 p5
   let p9:=fun hu=>k491 hu
   let p10:=nn (fun hu=>k45 p8 hu p9)
   let p11:=fun hu=>k294 p10 hu
   let p12:=fun hu=>k261 hu p10
   let p13:=fun hu=>k276 p10 hu
   let p14:=nn (fun hu=>k70 hu p13 p7)
   let p15:=fun hu=>k121 hu p14
   let p16:=nn (fun hu=>k34 p15 a0 hu)
   let p17:=fun hu=>k102 p16 hu
   let p18:=nn (fun hu=>k44 hu p12 p17)
   let p19:=fun hu=>k82 hu p18
   let p20:=nn (fun hu=>k528 p5 hu a2)
   let p21:=fun hu=>k152 p20 hu
   let p22:=fun hu=>k114 p16 hu
   let p23:=nn (fun hu=>k50 p21 hu p22)
   let p24:=fun hu=>k241 hu p23
   let p25:=nn (fun hu=>k23 p19 p24 hu)
   let p26:=fun hu=>k167 p25 hu
   let p27:=nn (fun hu=>k47 hu p11 p26)
   let p28:=fun hu=>k103 hu p27
   let p29:=fun hu=>k173 hu p20
   let p30:=fun hu=>k208 hu p25
   let p31:=nn (fun hu=>k8 p29 hu p30)
   let p32:=fun hu=>k233 p31 hu
   let p33:=fun hu=>k345 hu
   let p34:=fun hu=>k119 hu p0
   let p35:=nn (fun hu=>k13 a1 p34 hu)
   let p36:=fun hu=>k140 p35 hu
   let p37:=fun hu=>k503 hu p19 p30 p36 p10
   let p38:=nn (fun hu=>k59 p33 p37 hu)
   let p39:=fun hu=>k178 hu p38
   k15 p28 p32 p39
  have k531:c 1 = 1 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k309 hu
   let p1:=nn (fun hu=>k454 a0 hu)
   let p2:=fun hu=>k81 p1 hu
   let p3:=nn (fun hu=>k72 hu p0 p2)
   let p4:=fun hu=>k94 hu p3
   let p5:=nn (fun hu=>k530 hu p4 a1)
   let p6:=fun hu=>k298 p5 hu
   let p7:=fun hu=>k412 a0 hu
   let p8:=nn (fun hu=>k73 hu p6 p7)
   let p9:=fun hu=>k254 hu p8
   let p10:=fun hu=>k183 a0 hu
   let p11:=nn (fun hu=>k518 hu a1)
   let p12:=fun hu=>k221 hu p11
   let p13:=fun hu=>k529 hu a1
   let p14:=fun hu=>k515 hu p12 p13
   let p15:=nn (fun hu=>k528 p14 hu a1)
   let p16:=fun hu=>k152 p15 hu
   let p17:=fun hu=>k113 p5 hu
   let p18:=nn (fun hu=>k50 p16 p17 hu)
   let p19:=fun hu=>k226 hu p18
   k33 p9 p10 p19
  have k532:c 1 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k518 hu a0)
   let p1:=fun hu=>k221 hu p0
   let p2:=fun hu=>k529 hu a0
   let p3:=fun hu=>k515 hu p1 p2
   let p4:=nn (fun hu=>k528 p3 hu a0)
   let p5:=fun hu=>k152 p4 hu
   let p6:=fun hu=>k309 hu
   let p7:=fun hu=>k531 hu a0
   let p8:=nn (fun hu=>k2 hu p7 a0)
   let p9:=fun hu=>k129 p8 hu
   let p10:=fun hu=>k283 p0 hu
   let p11:=nn (fun hu=>k67 p9 p10 hu)
   let p12:=fun hu=>k81 p11 hu
   let p13:=nn (fun hu=>k72 hu p6 p12)
   let p14:=fun hu=>k94 hu p13
   let p15:=nn (fun hu=>k530 hu p14 a0)
   let p16:=fun hu=>k113 p15 hu
   let p17:=fun hu=>k182 p8 hu
   let p18:=fun hu=>k90 p4 hu
   let p19:=fun hu=>k163 hu p11
   let p20:=nn (fun hu=>k39 p18 hu p19)
   let p21:=fun hu=>k271 hu p20
   let p22:=nn (fun hu=>k33 p17 p21 hu)
   let p23:=fun hu=>k226 p22 hu
   k50 p5 p16 p23
  have k533:c 1 = 1 → False :=fun a0=>
   let p0:=fun hu=>k4 a0 hu
   k531 a0 p0
  have k534:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k131 hu a0
   k532 p0
  have k535:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k156 hu a0
   k532 p0
  have k536:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k184 hu a0
   k532 p0
  have k537:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k188 hu a0
   k532 p0
  have k538:c 28 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k436 a0 hu)
   k534 p0
  have k539:c 44 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k535 hu
   k61 p0 a0 p1
  have k540:c 17 = 1 → False :=fun a0=>
   let p0:=fun hu=>k127 a0 hu
   k539 p0
  have k541:c 14 = 1 → False :=fun a0=>
   let p0:=fun hu=>k159 a0 hu
   k539 p0
  have k542:c 49 ≠ 0 → c 53 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k534 hu
   let p1:=nn (fun hu=>k67 a0 hu p0)
   let p2:=fun hu=>k75 hu p1
   let p3:=fun hu=>k470 hu
   let p4:=nn (fun hu=>k27 hu p2 p3)
   let p5:=fun hu=>k210 hu p4
   let p6:=fun hu=>k283 hu p1
   let p7:=fun hu=>k141 p4 hu
   let p8:=fun hu=>k87 hu p4
   let p9:=fun hu=>k263 hu a1
   let p10:=fun hu=>k254 hu a1
   let p11:=fun hu=>k533 hu
   let p12:=fun hu=>k538 hu
   k517 p5 p6 p7 p8 p9 p10 a0 p11 p12
  have k543:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k298 a0 hu
   let p1:=fun hu=>k422 hu
   let p2:=nn (fun hu=>k73 hu p0 p1)
   let p3:=nn (fun hu=>k542 hu p2)
   let p4:=fun hu=>k122 a0 hu
   let p5:=fun hu=>k491 hu
   let p6:=fun hu=>k267 hu p2
   let p7:=nn (fun hu=>k434 p3 p4 p5 p6 hu)
   let p8:=fun hu=>k248 hu p7
   let p9:=nn (fun hu=>k45 p8 hu p5)
   let p10:=fun hu=>k113 a0 hu
   let p11:=fun hu=>k541 hu
   let p12:=fun hu=>k534 hu
   let p13:=fun hu=>k68 p3 hu
   let p14:=nn (fun hu=>k526 p12 hu p13)
   let p15:=fun hu=>k92 hu p14
   let p16:=fun hu=>k74 hu p3
   let p17:=fun hu=>k369 hu p11 p15 p16
   let p18:=fun hu=>k381 hu p10 p17 p15
   let p19:=fun hu=>k80 p3 hu
   let p20:=fun hu=>k309 hu
   let p21:=nn (fun hu=>k72 p19 p20 hu)
   let p22:=fun hu=>k537 hu
   k377 p9 p18 p3 p21 p22
  have k544:c 53 = 0 → False :=fun a0=>
   let p0:=fun hu=>k254 hu a0
   let p1:=fun hu=>k536 hu
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k225 p2 hu
   let p4:=fun hu=>k297 hu a0
   let p5:=fun hu=>k543 hu
   let p6:=nn (fun hu=>k34 p4 p5 hu)
   let p7:=fun hu=>k114 p6 hu
   let p8:=nn (fun hu=>k50 hu p3 p7)
   let p9:=fun hu=>k152 hu p8
   let p10:=nn (fun hu=>k542 hu a0)
   let p11:=fun hu=>k74 hu p10
   let p12:=fun hu=>k470 hu
   let p13:=nn (fun hu=>k27 p11 hu p12)
   let p14:=fun hu=>k142 p13 hu
   let p15:=fun hu=>k534 hu
   let p16:=fun hu=>k68 p10 hu
   let p17:=nn (fun hu=>k526 p15 hu p16)
   let p18:=fun hu=>k92 hu p17
   k38 p9 p14 p18
  have k545:c 53 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k544 hu
   let p1:=fun hu=>k422 hu
   k73 p0 a0 p1
  have k546:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k264 a0 hu
   k545 p0
  have k547:c 15 = 1 → False :=fun a0=>
   let p0:=fun hu=>k268 a0 hu
   k545 p0
  have k548:c 46 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k546 hu
   let p1:=fun hu=>k537 hu
   k63 a0 p0 p1
  have k549:c 17 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k540 hu
   let p1:=nn (fun hu=>k24 hu p0 a0)
   let p2:=nn (fun hu=>k548 hu)
   k146 p1 p2
  have k550:c 29 = 0 → False :=fun a0=>
   let p0:=fun hu=>k213 a0 hu
   k548 p0
  have k551:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k117 hu a0
   k549 p0
  have k552:c 52 = 2 → c 8 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k545 hu)
   let p1:=fun hu=>k95 hu a0
   let p2:=nn (fun hu=>k13 a1 hu p1)
   let p3:=fun hu=>k119 p2 hu
   let p4:=fun hu=>k551 hu
   let p5:=nn (fun hu=>k52 hu p3 p4)
   let p6:=fun hu=>k282 p5 hu
   let p7:=fun hu=>k81 hu a0
   let p8:=nn (fun hu=>k67 p6 hu p7)
   let p9:=fun hu=>k75 hu p8
   let p10:=fun hu=>k461 a0 hu
   let p11:=nn (fun hu=>k27 hu p9 p10)
   let p12:=fun hu=>k141 p11 hu
   let p13:=fun hu=>k436 hu p7
   let p14:=fun hu=>k536 hu
   let p15:=fun hu=>k358 hu p12 p13 p14
   let p16:=nn (fun hu=>k486 p0 hu p15 p14)
   let p17:=fun hu=>k121 p16 hu
   let p18:=fun hu=>k491 hu
   let p19:=fun hu=>k35 p16 hu
   let p20:=fun hu=>k210 hu p11
   let p21:=fun hu=>k541 hu
   let p22:=nn (fun hu=>k20 p20 p21 hu)
   let p23:=fun hu=>k134 hu p22
   let p24:=fun hu=>k361 hu p15 p23 p12
   let p25:=fun hu=>k346 hu
   let p26:=fun hu=>k239 hu a0
   let p27:=nn (fun hu=>k43 p25 hu p26)
   let p28:=fun hu=>k230 p27 hu
   let p29:=fun hu=>k345 hu
   let p30:=fun hu=>k108 p22 hu
   let p31:=nn (fun hu=>k59 p29 hu p30)
   let p32:=fun hu=>k177 hu p31
   let p33:=nn (fun hu=>k409 hu p18 p19 p24 p15 p28 p32 p23)
   let p34:=fun hu=>k276 p33 hu
   let p35:=nn (fun hu=>k70 p17 p34 hu)
   let p36:=fun hu=>k543 hu
   let p37:=nn (fun hu=>k522 p35 p36 hu)
   let p38:=fun hu=>k217 p33 hu
   let p39:=nn (fun hu=>k503 p31 p24 p23 hu p33)
   let p40:=fun hu=>k193 p33 hu
   let p41:=nn (fun hu=>k500 p39 p40 hu a1)
   let p42:=fun hu=>k238 p41 hu
   let p43:=nn (fun hu=>k62 hu p38 p42)
   k109 p37 p43
  have k553:c 8 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k545 hu)
   let p1:=fun hu=>k309 hu
   let p2:=fun hu=>k552 hu a0
   let p3:=nn (fun hu=>k72 hu p1 p2)
   let p4:=fun hu=>k80 hu p3
   let p5:=fun hu=>k534 hu
   let p6:=nn (fun hu=>k67 p4 hu p5)
   let p7:=fun hu=>k75 hu p6
   let p8:=fun hu=>k470 hu
   let p9:=nn (fun hu=>k27 hu p7 p8)
   let p10:=fun hu=>k141 p9 hu
   let p11:=fun hu=>k538 hu
   let p12:=fun hu=>k536 hu
   let p13:=fun hu=>k358 hu p10 p11 p12
   let p14:=nn (fun hu=>k486 p0 hu p13 p12)
   let p15:=fun hu=>k121 p14 hu
   let p16:=fun hu=>k491 hu
   let p17:=fun hu=>k35 p14 hu
   let p18:=fun hu=>k210 hu p9
   let p19:=fun hu=>k541 hu
   let p20:=nn (fun hu=>k20 p18 p19 hu)
   let p21:=fun hu=>k134 hu p20
   let p22:=fun hu=>k361 hu p13 p21 p10
   let p23:=fun hu=>k345 hu
   let p24:=fun hu=>k108 p20 hu
   let p25:=nn (fun hu=>k59 p23 hu p24)
   let p26:=fun hu=>k243 hu p25
   let p27:=fun hu=>k177 hu p25
   let p28:=nn (fun hu=>k409 hu p16 p17 p22 p13 p26 p27 p21)
   let p29:=fun hu=>k276 p28 hu
   let p30:=nn (fun hu=>k70 p15 p29 hu)
   let p31:=fun hu=>k543 hu
   let p32:=nn (fun hu=>k522 p30 p31 hu)
   let p33:=fun hu=>k217 p28 hu
   let p34:=nn (fun hu=>k503 p25 p22 p21 hu p28)
   let p35:=fun hu=>k193 p28 hu
   let p36:=nn (fun hu=>k500 p34 p35 hu a0)
   let p37:=fun hu=>k238 p36 hu
   let p38:=nn (fun hu=>k62 hu p33 p37)
   k109 p32 p38
  have k554:c 52 = 0 → False :=fun a0=>
   let p0:=fun hu=>k94 hu a0
   k553 p0
  have k555:c 38 = 0 → False :=fun a0=>
   let p0:=fun hu=>k118 hu a0
   k553 p0
  have k556:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k288 hu a0
   k553 p0
  have k557:c 52 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k554 hu
   let p1:=fun hu=>k309 hu
   k72 p0 p1 a0
  have k558:c 29 = 1 → False :=fun a0=>
   let p0:=fun hu=>k555 hu
   let p1:=fun hu=>k221 a0 hu
   let p2:=fun hu=>k551 hu
   k52 p0 p1 p2
  have k559:c 38 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k555 hu
   let p1:=fun hu=>k551 hu
   k52 p0 a0 p1
  have k560:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k172 hu a0
   let p1:=fun hu=>k426 hu p0
   k553 p1
  have k561:c 29 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k550 hu
   let p1:=fun hu=>k558 hu
   k40 p0 p1 a0
  have k562:c 49 = 1 → False :=fun a0=>
   let p0:=fun hu=>k283 hu a0
   k559 p0
  have k563:c 15 = 2 → False :=fun a0=>
   let p0:=fun hu=>k199 a0 hu
   k561 p0
  have k564:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k280 hu a0
   k561 p0
  have k565:c 49 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k562 hu
   let p1:=fun hu=>k534 hu
   k67 a0 p0 p1
  have k566:c 15 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k547 hu
   let p1:=fun hu=>k563 hu
   k22 a0 p0 p1
  have k567:c 36 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k556 hu
   let p1:=fun hu=>k564 hu
   k48 p0 a0 p1
  have k568:c 50 = 0 → False :=fun a0=>
   let p0:=fun hu=>k245 hu a0
   k566 p0
  have k569:c 42 = 1 → False :=fun a0=>
   let p0:=fun hu=>k97 hu a0
   k567 p0
  have k570:c 32 = 0 → False :=fun a0=>
   let p0:=fun hu=>k568 hu
   let p1:=fun hu=>k543 hu
   k496 a0 p0 p1
  have k571:c 42 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k569 hu
   let p1:=fun hu=>k560 hu
   k60 a0 p0 p1
  have k572:c 33 = 0 → False :=fun a0=>
   let p0:=fun hu=>k192 a0 hu
   k571 p0
  have k573:c 33 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k572 hu
   let p1:=fun hu=>k491 hu
   k45 p0 a0 p1
  have k574:c 32 = 1 → False :=fun a0=>
   let p0:=fun hu=>k261 a0 hu
   k573 p0
  have k575:c 16 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k573 hu)
   let p1:=nn (fun hu=>k565 hu)
   let p2:=nn (fun hu=>k557 hu)
   let p3:=fun hu=>k537 hu
   k377 p0 a0 p1 p2 p3
  have k576:c 32 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k570 hu
   let p1:=fun hu=>k574 hu
   k44 p0 p1 a0
  have k577:False :=
   let p0:=nn (fun hu=>k575 hu)
   let p1:=nn (fun hu=>k576 hu)
   k84 p0 p1
  exact k577
