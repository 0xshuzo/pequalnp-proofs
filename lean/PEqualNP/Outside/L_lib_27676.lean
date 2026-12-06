import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27676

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

end PEqualNP.Outside.L_lib_27676

open PEqualNP.Outside.L_lib_27676 in
theorem PEqualNP.Outside.L_lib_27676 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 23), (0, 31), (1, 2), (1, 5), (1, 21), (1, 28), (2, 9), (2, 19), (2, 45), (3, 23), (3, 24), (3, 52), (4, 10), (4, 26), (4, 33), (5, 16), (5, 20), (5, 46), (6, 42), (6, 50), (6, 55), (7, 18), (7, 26), (7, 33), (7, 53), (8, 23), (8, 31), (8, 40), (9, 21), (9, 37), (9, 54), (10, 16), (10, 20), (10, 31), (11, 19), (11, 26), (11, 51), (11, 53), (12, 17), (12, 34), (12, 41), (12, 46), (13, 17), (13, 30), (13, 34), (13, 44), (14, 20), (14, 31), (14, 32), (14, 40), (15, 35), (15, 48), (15, 50), (16, 26), (16, 51), (17, 32), (17, 45), (18, 23), (18, 52), (19, 41), (19, 54), (20, 28), (21, 34), (21, 46), (22, 42), (22, 48), (22, 50), (23, 25), (23, 33), (23, 36), (23, 50), (24, 30), (24, 38), (24, 49), (25, 27), (25, 40), (27, 30), (27, 38), (27, 44), (28, 32), (28, 45), (29, 43), (29, 47), (29, 50), (30, 37), (32, 44), (34, 37), (35, 47), (35, 55), (35, 56), (36, 42), (36, 55), (36, 56), (37, 49), (38, 43), (39, 47), (39, 50), (39, 55), (40, 44), (41, 45), (41, 51), (42, 43), (43, 48), (46, 51), (47, 48), (49, 52), (49, 54), (50, 56), (52, 53), (53, 54)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 0) (col0 23) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 23), (0, 31), (1, 2), (1, 5), (1, 21), (1, 28), (2, 9), (2, 19), (2, 45), (3, 23), (3, 24), (3, 52), (4, 10), (4, 26), (4, 33), (5, 16), (5, 20), (5, 46), (6, 42), (6, 50), (6, 55), (7, 18), (7, 26), (7, 33), (7, 53), (8, 23), (8, 31), (8, 40), (9, 21), (9, 37), (9, 54), (10, 16), (10, 20), (10, 31), (11, 19), (11, 26), (11, 51), (11, 53), (12, 17), (12, 34), (12, 41), (12, 46), (13, 17), (13, 30), (13, 34), (13, 44), (14, 20), (14, 31), (14, 32), (14, 40), (15, 35), (15, 48), (15, 50), (16, 26), (16, 51), (17, 32), (17, 45), (18, 23), (18, 52), (19, 41), (19, 54), (20, 28), (21, 34), (21, 46), (22, 42), (22, 48), (22, 50), (23, 25), (23, 33), (23, 36), (23, 50), (24, 30), (24, 38), (24, 49), (25, 27), (25, 40), (27, 30), (27, 38), (27, 44), (28, 32), (28, 45), (29, 43), (29, 47), (29, 50), (30, 37), (32, 44), (34, 37), (35, 47), (35, 55), (35, 56), (36, 42), (36, 55), (36, 56), (37, 49), (38, 43), (39, 47), (39, 50), (39, 55), (40, 44), (41, 45), (41, 51), (42, 43), (43, 48), (46, 51), (47, 48), (49, 52), (49, 54), (50, 56), (52, 53), (53, 54)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 23) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 0 = 0 := perm_left (col0 0) (col0 23)
  have cv0 : c 23 = 1 := perm_right (col0 0) (col0 23) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e110 := (peel h).1
  have k0 : c 0 ≠ 0 → False := fun h => h cu0
  have k1 : c 23 ≠ 1 → False := fun h => h cv0
  have k2 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k3 : c 1 = 0 → c 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k6 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k13 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k14 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k15 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k16 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k17 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k18 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k19 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k20 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k21 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k22 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k23 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k24 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k25 : c 13 = 1 → c 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k26 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k27 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k28 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k30 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k31 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k32 : c 16 = 1 → c 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k33 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k34 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k35 : c 17 = 1 → c 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k36 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k37 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k38 : c 19 = 0 → c 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k39 : c 19 = 0 → c 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k40 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k41 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k42 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k43 : c 20 = 1 → c 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k44 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k45 : c 21 = 0 → c 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k48 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k49 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k50 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k51 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k54 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k55 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k56 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k58 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k59 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k60 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k61 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k62 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k63 : c 32 = 0 → c 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k64 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k65 : c 32 = 1 → c 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k66 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k67 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k68 : c 34 = 0 → c 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k69 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k70 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k71 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k72 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k73 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k74 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k75 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k76 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k77 : c 41 = 0 → c 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k78 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k79 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k80 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k81 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k82 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k83 : c 45 = 0 → c 45 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k84 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k85 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k86 : c 46 = 0 → c 46 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k87 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k88 : c 46 = 1 → c 46 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k89 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k90 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k91 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k92 : c 49 = 0 → c 49 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k93 : c 49 = 0 → c 49 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k94 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k95 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k96 : c 51 = 0 → c 51 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k97 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k98 : c 52 = 0 → c 52 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k99 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k100 : c 53 = 0 → c 53 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k101 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k102 : c 54 = 0 → c 54 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k103 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k104 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k105 : c 27 = 0 → c 38 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k106 : c 27 = 2 → c 38 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k107 : c 7 = 0 → c 33 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k108 : c 11 = 0 → c 26 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k109 : c 11 = 1 → c 26 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k110 : c 11 = 2 → c 26 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k111 : c 12 = 0 → c 41 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k112 : c 12 = 1 → c 41 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k113 : c 12 = 2 → c 41 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k114 : c 12 = 0 → c 17 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k115 : c 12 = 1 → c 17 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k116 : c 12 = 2 → c 17 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k117 : c 27 = 0 → c 30 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k118 : c 27 = 1 → c 30 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k119 : c 27 = 2 → c 30 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k120 : c 13 = 0 → c 30 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k121 : c 13 = 1 → c 30 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k122 : c 13 = 2 → c 30 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k123 : c 9 = 0 → c 21 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k124 : c 9 = 1 → c 21 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k125 : c 9 = 2 → c 21 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k126 : c 15 = 0 → c 50 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k127 : c 15 = 2 → c 50 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k128 : c 6 = 0 → c 55 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k129 : c 6 = 1 → c 55 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k130 : c 6 = 2 → c 55 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k131 : c 42 = 0 → c 43 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k132 : c 42 = 1 → c 43 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k133 : c 42 = 2 → c 43 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k134 : c 22 = 0 → c 48 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k135 : c 22 = 1 → c 48 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k136 : c 22 = 2 → c 48 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k137 : c 14 = 0 → c 20 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k138 : c 14 = 1 → c 20 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k139 : c 14 = 2 → c 20 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k140 : c 23 = 1 → c 33 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k141 : c 30 = 0 → c 37 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k142 : c 30 = 1 → c 37 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k143 : c 30 = 2 → c 37 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k144 : c 4 = 1 → c 10 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k145 : c 4 = 2 → c 10 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k146 : c 21 = 0 → c 46 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k147 : c 21 = 1 → c 46 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k148 : c 21 = 2 → c 46 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k149 : c 28 = 0 → c 45 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k150 : c 28 = 1 → c 45 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k151 : c 28 = 2 → c 45 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k152 : c 1 = 0 → c 21 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k153 : c 1 = 1 → c 21 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k154 : c 1 = 2 → c 21 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k155 : c 8 = 1 → c 23 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k156 : c 7 = 1 → c 53 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k157 : c 7 = 2 → c 53 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k158 : c 7 = 0 → c 18 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k159 : c 7 = 2 → c 18 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k160 : c 1 = 0 → c 5 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k161 : c 1 = 1 → c 5 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k162 : c 1 = 2 → c 5 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k163 : c 36 = 0 → c 55 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k164 : c 36 = 2 → c 55 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k165 : c 8 = 2 → c 31 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k166 : c 53 = 0 → c 54 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k167 : c 53 = 1 → c 54 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k168 : c 53 = 2 → c 54 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k169 : c 11 = 0 → c 19 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k170 : c 11 = 1 → c 19 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k171 : c 11 = 2 → c 19 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k172 : c 9 = 0 → c 37 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k173 : c 9 = 1 → c 37 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k174 : c 9 = 2 → c 37 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k175 : c 0 = 0 → c 31 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k176 : c 49 = 0 → c 54 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k177 : c 49 = 1 → c 54 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k178 : c 49 = 2 → c 54 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k179 : c 36 = 0 → c 56 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k180 : c 36 = 2 → c 56 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k181 : c 12 = 0 → c 46 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k182 : c 12 = 1 → c 46 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k183 : c 12 = 2 → c 46 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k184 : c 1 = 0 → c 2 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k185 : c 1 = 1 → c 2 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k186 : c 1 = 2 → c 2 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k187 : c 4 = 2 → c 33 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k188 : c 40 = 1 → c 44 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k189 : c 40 = 2 → c 44 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k190 : c 13 = 0 → c 34 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k191 : c 13 = 1 → c 34 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k192 : c 13 = 2 → c 34 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k193 : c 2 = 0 → c 9 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k194 : c 2 = 1 → c 9 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k195 : c 2 = 2 → c 9 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k196 : c 24 = 0 → c 38 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k197 : c 24 = 2 → c 38 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k198 : c 46 = 0 → c 51 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k199 : c 46 = 1 → c 51 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k200 : c 46 = 2 → c 51 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k201 : c 36 = 0 → c 42 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k202 : c 36 = 2 → c 42 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k203 : c 19 = 0 → c 41 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k204 : c 19 = 1 → c 41 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k205 : c 19 = 2 → c 41 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k206 : c 35 = 1 → c 56 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k207 : c 35 = 2 → c 56 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k208 : c 41 = 0 → c 45 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k209 : c 41 = 1 → c 45 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k210 : c 41 = 2 → c 45 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k211 : c 39 = 0 → c 47 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k212 : c 39 = 1 → c 47 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k213 : c 39 = 2 → c 47 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k214 : c 3 = 1 → c 23 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k215 : c 7 = 0 → c 26 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k216 : c 7 = 1 → c 26 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k217 : c 7 = 2 → c 26 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k218 : c 2 = 0 → c 45 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k219 : c 2 = 1 → c 45 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k220 : c 2 = 2 → c 45 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k221 : c 3 = 0 → c 52 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k222 : c 3 = 2 → c 52 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k223 : c 11 = 0 → c 53 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k224 : c 11 = 1 → c 53 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k225 : c 11 = 2 → c 53 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k226 : c 29 = 1 → c 47 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k227 : c 29 = 2 → c 47 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k228 : c 15 = 0 → c 48 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k229 : c 15 = 1 → c 48 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k230 : c 15 = 2 → c 48 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k231 : c 32 = 0 → c 44 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k232 : c 32 = 1 → c 44 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k233 : c 32 = 2 → c 44 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k234 : c 12 = 0 → c 34 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k235 : c 12 = 1 → c 34 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k236 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k237 : c 35 = 0 → c 47 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k238 : c 35 = 2 → c 47 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k239 : c 17 = 0 → c 45 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k240 : c 17 = 1 → c 45 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k241 : c 17 = 2 → c 45 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k242 : c 35 = 0 → c 55 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k243 : c 35 = 1 → c 55 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k244 : c 35 = 2 → c 55 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k245 : c 27 = 0 → c 44 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k246 : c 27 = 1 → c 44 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k247 : c 27 = 2 → c 44 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k248 : c 25 = 0 → c 27 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k249 : c 25 = 2 → c 27 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k250 : c 5 = 0 → c 16 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k251 : c 5 = 1 → c 16 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k252 : c 5 = 2 → c 16 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k253 : c 20 = 0 → c 28 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k254 : c 20 = 1 → c 28 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k255 : c 20 = 2 → c 28 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k256 : c 17 = 0 → c 32 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k257 : c 17 = 1 → c 32 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k258 : c 17 = 2 → c 32 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k259 : c 37 = 0 → c 49 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k260 : c 37 = 1 → c 49 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k261 : c 37 = 2 → c 49 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k262 : c 19 = 0 → c 54 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k263 : c 19 = 1 → c 54 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k264 : c 19 = 2 → c 54 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k265 : c 0 = 0 → c 4 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k266 : c 50 = 0 → c 56 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k267 : c 50 = 2 → c 56 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k268 : c 29 = 0 → c 50 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k269 : c 29 = 2 → c 50 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k270 : c 16 = 0 → c 51 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k271 : c 16 = 1 → c 51 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k272 : c 16 = 2 → c 51 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k273 : c 11 = 0 → c 51 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k274 : c 11 = 1 → c 51 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k275 : c 11 = 2 → c 51 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k276 : c 24 = 0 → c 30 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k277 : c 24 = 1 → c 30 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k278 : c 24 = 2 → c 30 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k279 : c 13 = 0 → c 17 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k280 : c 13 = 1 → c 17 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k281 : c 13 = 2 → c 17 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k282 : c 10 = 1 → c 31 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k283 : c 10 = 2 → c 31 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k284 : c 41 = 0 → c 51 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k285 : c 41 = 1 → c 51 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k286 : c 41 = 2 → c 51 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k287 : c 34 = 0 → c 37 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k288 : c 34 = 1 → c 37 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k289 : c 34 = 2 → c 37 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k290 : c 23 = 1 → c 36 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k291 : c 10 = 0 → c 16 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k292 : c 10 = 1 → c 16 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k293 : c 10 = 2 → c 16 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k294 : c 22 = 0 → c 50 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k295 : c 22 = 2 → c 50 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k296 : c 18 = 0 → c 52 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k297 : c 18 = 2 → c 52 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k298 : c 52 = 0 → c 53 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k299 : c 52 = 1 → c 53 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k300 : c 52 = 2 → c 53 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k301 : c 14 = 1 → c 31 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k302 : c 14 = 2 → c 31 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k303 : c 14 = 0 → c 32 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k304 : c 14 = 1 → c 32 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k305 : c 14 = 2 → c 32 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k306 : c 2 = 0 → c 19 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k307 : c 2 = 1 → c 19 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k308 : c 2 = 2 → c 19 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k309 : c 25 = 0 → c 40 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k310 : c 25 = 2 → c 40 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k311 : c 39 = 0 → c 50 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k312 : c 39 = 2 → c 50 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k313 : c 6 = 0 → c 50 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k314 : c 6 = 2 → c 50 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k315 : c 28 = 0 → c 32 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k316 : c 28 = 1 → c 32 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k317 : c 28 = 2 → c 32 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k318 : c 6 = 0 → c 42 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k319 : c 6 = 1 → c 42 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k320 : c 6 = 2 → c 42 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k321 : c 4 = 1 → c 26 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k322 : c 4 = 2 → c 26 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k323 : c 1 = 0 → c 28 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k324 : c 1 = 1 → c 28 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k325 : c 1 = 2 → c 28 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k326 : c 3 = 0 → c 24 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k327 : c 3 = 2 → c 24 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k328 : c 21 = 0 → c 34 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k329 : c 21 = 1 → c 34 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k330 : c 21 = 2 → c 34 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k331 : c 22 = 0 → c 42 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k332 : c 22 = 1 → c 42 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k333 : c 22 = 2 → c 42 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k334 : c 47 = 0 → c 48 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k335 : c 47 = 1 → c 48 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k336 : c 47 = 2 → c 48 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k337 : c 8 = 0 → c 40 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k338 : c 13 = 0 → c 44 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k339 : c 13 = 1 → c 44 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k340 : c 13 = 2 → c 44 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k341 : c 15 = 0 → c 35 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k342 : c 15 = 1 → c 35 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k343 : c 15 = 2 → c 35 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k344 : c 39 = 0 → c 55 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k345 : c 39 = 1 → c 55 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k346 : c 39 = 2 → c 55 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k347 : c 16 = 0 → c 26 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k348 : c 16 = 1 → c 26 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k349 : c 16 = 2 → c 26 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k350 : c 24 = 0 → c 49 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k351 : c 24 = 1 → c 49 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k352 : c 24 = 2 → c 49 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k353 : c 43 = 0 → c 48 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k354 : c 43 = 2 → c 48 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k355 : c 49 = 0 → c 52 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k356 : c 49 = 1 → c 52 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k357 : c 49 = 2 → c 52 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k358 : c 23 = 1 → c 25 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k359 : c 23 = 1 → c 50 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k360 : c 38 = 1 → c 43 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k361 : c 9 = 0 → c 54 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k362 : c 9 = 1 → c 54 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k363 : c 9 = 2 → c 54 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k364 : c 5 = 0 → c 20 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k365 : c 5 = 1 → c 20 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k366 : c 5 = 2 → c 20 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k367 : c 10 = 0 → c 20 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k368 : c 10 = 1 → c 20 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k369 : c 10 = 2 → c 20 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k370 : c 5 = 0 → c 46 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k371 : c 5 = 1 → c 46 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k372 : c 5 = 2 → c 46 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k373 : c 18 = 1 → c 23 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k374 : c 29 = 0 → c 43 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k375 : c 29 = 1 → c 43 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k376 : c 29 = 2 → c 43 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k377 : c 14 = 0 → c 40 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k378 : c 14 = 1 → c 40 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k379 : c 14 = 2 → c 40 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k380:c 33 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k140 p0 a0
  have k381:c 8 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k155 a0 p0
  have k382:c 31 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k175 p0 a0
  have k383:c 3 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k214 a0 p0
  have k384:c 4 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k265 p0 a0
  have k385:c 36 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k290 p0 a0
  have k386:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k358 p0 a0
  have k387:c 50 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k359 p0 a0
  have k388:c 18 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k373 a0 p0
  have k389:c 48 = 2 → c 47 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k267 hu a2
   let p2:=nn (fun hu=>k94 hu p0 p1)
   let p3:=fun hu=>k126 hu p2
   let p4:=fun hu=>k230 hu a0
   let p5:=nn (fun hu=>k29 p3 hu p4)
   let p6:=fun hu=>k336 hu a0
   let p7:=nn (fun hu=>k89 hu a1 p6)
   let p8:=fun hu=>k237 hu p7
   let p9:=fun hu=>k207 hu a2
   let p10:=nn (fun hu=>k69 p8 hu p9)
   k342 p5 p10
  have k390:c 55 = 2 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k267 hu a1
   let p2:=nn (fun hu=>k94 hu p0 p1)
   let p3:=fun hu=>k268 hu p2
   let p4:=fun hu=>k294 hu p2
   let p5:=fun hu=>k385 hu
   let p6:=fun hu=>k164 hu a0
   let p7:=nn (fun hu=>k70 hu p5 p6)
   let p8:=fun hu=>k201 p7 hu
   let p9:=fun hu=>k313 hu p2
   let p10:=fun hu=>k130 hu a0
   let p11:=nn (fun hu=>k11 p9 hu p10)
   let p12:=fun hu=>k319 p11 hu
   let p13:=nn (fun hu=>k78 p8 p12 hu)
   let p14:=fun hu=>k333 hu p13
   let p15:=nn (fun hu=>k47 p4 hu p14)
   let p16:=fun hu=>k135 p15 hu
   let p17:=fun hu=>k311 hu p2
   let p18:=fun hu=>k346 hu a0
   let p19:=nn (fun hu=>k74 p17 hu p18)
   let p20:=fun hu=>k212 p19 hu
   let p21:=fun hu=>k389 hu p20 a1
   let p22:=nn (fun hu=>k90 hu p16 p21)
   let p23:=fun hu=>k353 hu p22
   let p24:=fun hu=>k133 p13 hu
   let p25:=nn (fun hu=>k79 p23 hu p24)
   let p26:=fun hu=>k375 hu p25
   let p27:=fun hu=>k334 hu p22
   let p28:=nn (fun hu=>k89 p27 p20 hu)
   let p29:=fun hu=>k227 hu p28
   k57 p3 p26 p29
  have k391:c 56 = 2 → False :=fun a0=>
   let p0:=fun hu=>k385 hu
   let p1:=fun hu=>k180 hu a0
   let p2:=nn (fun hu=>k70 hu p0 p1)
   let p3:=fun hu=>k201 p2 hu
   let p4:=fun hu=>k387 hu
   let p5:=fun hu=>k267 hu a0
   let p6:=nn (fun hu=>k94 hu p4 p5)
   let p7:=fun hu=>k313 hu p6
   let p8:=fun hu=>k163 p2 hu
   let p9:=fun hu=>k390 hu a0
   let p10:=nn (fun hu=>k103 p8 hu p9)
   let p11:=fun hu=>k129 hu p10
   let p12:=nn (fun hu=>k11 p7 p11 hu)
   let p13:=fun hu=>k320 p12 hu
   let p14:=nn (fun hu=>k78 p3 hu p13)
   let p15:=fun hu=>k132 p14 hu
   let p16:=fun hu=>k268 hu p6
   let p17:=fun hu=>k243 hu p10
   let p18:=fun hu=>k207 hu a0
   let p19:=nn (fun hu=>k69 hu p17 p18)
   let p20:=fun hu=>k237 p19 hu
   let p21:=fun hu=>k311 hu p6
   let p22:=fun hu=>k345 hu p10
   let p23:=nn (fun hu=>k74 p21 p22 hu)
   let p24:=fun hu=>k213 p23 hu
   let p25:=nn (fun hu=>k89 p20 hu p24)
   let p26:=fun hu=>k226 hu p25
   let p27:=nn (fun hu=>k57 p16 p26 hu)
   let p28:=fun hu=>k376 p27 hu
   let p29:=nn (fun hu=>k79 hu p15 p28)
   let p30:=fun hu=>k335 p25 hu
   let p31:=fun hu=>k294 hu p6
   let p32:=fun hu=>k332 hu p14
   let p33:=nn (fun hu=>k47 p31 p32 hu)
   let p34:=fun hu=>k136 p33 hu
   let p35:=nn (fun hu=>k90 hu p30 p34)
   k353 p29 p35
  have k392:c 45 = 2 → c 28 ≠ 0 → c 1 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k4 hu a3 p0)
   let p2:=fun hu=>k184 hu p1
   let p3:=fun hu=>k151 hu a0
   let p4:=nn (fun hu=>k54 a1 hu p3)
   let p5:=fun hu=>k324 hu p4
   k2 p2 p5 a2
  have k393:c 46 = 1 → c 14 ≠ 2 → c 20 ≠ 1 → c 45 ≠ 0 → c 12 ≠ 0 → c 5 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k371 hu a0
   let p1:=nn (fun hu=>k9 a5 p0 hu)
   let p2:=fun hu=>k366 p1 hu
   let p3:=nn (fun hu=>k41 hu a2 p2)
   let p4:=fun hu=>k253 p3 hu
   let p5:=fun hu=>k162 hu p1
   let p6:=fun hu=>k392 hu p4 p5 a6
   let p7:=nn (fun hu=>k81 a3 hu p6)
   let p8:=fun hu=>k240 hu p7
   let p9:=fun hu=>k182 hu a0
   let p10:=nn (fun hu=>k19 a4 p9 hu)
   let p11:=fun hu=>k116 p10 hu
   let p12:=nn (fun hu=>k33 hu p8 p11)
   let p13:=fun hu=>k256 p12 hu
   let p14:=fun hu=>k137 hu p3
   let p15:=nn (fun hu=>k26 p14 hu a1)
   let p16:=fun hu=>k304 p15 hu
   let p17:=fun hu=>k150 hu p7
   let p18:=nn (fun hu=>k54 p4 p17 hu)
   let p19:=fun hu=>k317 p18 hu
   k62 p13 p16 p19
  have k394:c 34 = 2 → c 37 ≠ 1 → c 21 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=nn (fun hu=>k71 hu a1 p0)
   let p2:=fun hu=>k172 hu p1
   let p3:=fun hu=>k330 hu a0
   let p4:=nn (fun hu=>k44 a2 hu p3)
   let p5:=fun hu=>k124 hu p4
   k14 p2 p5 a3
  have k395:c 28 = 2 → c 32 ≠ 0 → c 10 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k368 a2 hu
   let p1:=fun hu=>k255 hu a0
   let p2:=nn (fun hu=>k41 hu p0 p1)
   let p3:=fun hu=>k137 hu p2
   let p4:=fun hu=>k317 a0 hu
   let p5:=nn (fun hu=>k62 a1 hu p4)
   let p6:=fun hu=>k304 hu p5
   let p7:=fun hu=>k382 hu
   let p8:=fun hu=>k282 a2 hu
   let p9:=nn (fun hu=>k61 p7 p8 hu)
   let p10:=fun hu=>k302 hu p9
   k26 p3 p6 p10
  have k396:c 1 = 2 → c 21 ≠ 0 → c 2 ≠ 1 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=nn (fun hu=>k4 hu a2 p0)
   let p2:=fun hu=>k193 p1 hu
   let p3:=fun hu=>k154 a0 hu
   let p4:=nn (fun hu=>k44 a1 hu p3)
   let p5:=fun hu=>k124 hu p4
   k14 p2 p5 a3
  have k397:c 21 = 1 → c 34 ≠ 2 → c 1 ≠ 2 → c 10 = 1 → c 45 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k153 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a2)
   let p2:=fun hu=>k323 p1 hu
   let p3:=fun hu=>k392 hu p2 a2 a5
   let p4:=nn (fun hu=>k81 a4 hu p3)
   let p5:=fun hu=>k150 hu p4
   let p6:=nn (fun hu=>k54 p2 p5 hu)
   let p7:=nn (fun hu=>k395 p6 hu a3)
   let p8:=fun hu=>k231 p7 hu
   let p9:=fun hu=>k329 a0 hu
   let p10:=nn (fun hu=>k67 hu p9 a1)
   let p11:=fun hu=>k190 hu p10
   let p12:=fun hu=>k256 hu p7
   let p13:=fun hu=>k240 hu p4
   let p14:=nn (fun hu=>k33 p12 p13 hu)
   let p15:=fun hu=>k281 hu p14
   let p16:=nn (fun hu=>k23 p11 hu p15)
   let p17:=fun hu=>k339 p16 hu
   let p18:=fun hu=>k381 hu
   let p19:=fun hu=>k382 hu
   let p20:=fun hu=>k282 a3 hu
   let p21:=nn (fun hu=>k61 p19 p20 hu)
   let p22:=fun hu=>k165 hu p21
   let p23:=nn (fun hu=>k13 hu p18 p22)
   let p24:=fun hu=>k337 p23 hu
   let p25:=fun hu=>k368 a3 hu
   let p26:=fun hu=>k255 hu p6
   let p27:=nn (fun hu=>k41 hu p25 p26)
   let p28:=fun hu=>k137 hu p27
   let p29:=fun hu=>k302 hu p21
   let p30:=nn (fun hu=>k26 p28 hu p29)
   let p31:=fun hu=>k378 p30 hu
   let p32:=nn (fun hu=>k75 p24 p31 hu)
   let p33:=fun hu=>k189 p32 hu
   k80 p8 p17 p33
  have k398:c 28 ≠ 0 → c 34 ≠ 2 → c 1 ≠ 2 → c 10 = 1 → c 45 ≠ 0 → c 12 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k392 hu a0 a2 a6
   let p1:=nn (fun hu=>k81 a4 hu p0)
   let p2:=fun hu=>k150 hu p1
   let p3:=nn (fun hu=>k54 a0 p2 hu)
   let p4:=nn (fun hu=>k395 p3 hu a3)
   let p5:=fun hu=>k256 hu p4
   let p6:=fun hu=>k240 hu p1
   let p7:=nn (fun hu=>k33 p5 p6 hu)
   let p8:=fun hu=>k116 hu p7
   let p9:=nn (fun hu=>k19 a5 hu p8)
   let p10:=fun hu=>k235 p9 hu
   let p11:=nn (fun hu=>k67 hu p10 a1)
   let p12:=fun hu=>k190 hu p11
   let p13:=fun hu=>k231 p4 hu
   let p14:=fun hu=>k381 hu
   let p15:=fun hu=>k382 hu
   let p16:=fun hu=>k282 a3 hu
   let p17:=nn (fun hu=>k61 p15 p16 hu)
   let p18:=fun hu=>k165 hu p17
   let p19:=nn (fun hu=>k13 hu p14 p18)
   let p20:=fun hu=>k337 p19 hu
   let p21:=fun hu=>k368 a3 hu
   let p22:=fun hu=>k255 hu p3
   let p23:=nn (fun hu=>k41 hu p21 p22)
   let p24:=fun hu=>k137 hu p23
   let p25:=fun hu=>k302 hu p17
   let p26:=nn (fun hu=>k26 p24 hu p25)
   let p27:=fun hu=>k378 p26 hu
   let p28:=nn (fun hu=>k75 p20 p27 hu)
   let p29:=fun hu=>k189 p28 hu
   let p30:=nn (fun hu=>k80 p13 hu p29)
   let p31:=fun hu=>k339 hu p30
   let p32:=fun hu=>k281 hu p7
   k23 p12 p31 p32
  have k399:c 28 = 0 → c 1 ≠ 2 → c 20 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k323 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a1)
   let p2:=fun hu=>k161 p1 hu
   let p3:=fun hu=>k253 hu a0
   let p4:=nn (fun hu=>k41 p3 a2 hu)
   let p5:=fun hu=>k366 hu p4
   k9 a3 p2 p5
  have k400:c 51 = 2 → c 26 ≠ 2 → c 11 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k275 hu a0
   let p2:=nn (fun hu=>k18 hu a2 p1)
   let p3:=fun hu=>k108 p2 hu
   let p4:=nn (fun hu=>k50 p3 hu a1)
   let p5:=fun hu=>k348 hu p4
   let p6:=fun hu=>k272 hu a0
   let p7:=nn (fun hu=>k30 hu p5 p6)
   let p8:=fun hu=>k291 hu p7
   let p9:=fun hu=>k384 hu
   let p10:=fun hu=>k321 hu p4
   let p11:=nn (fun hu=>k8 p9 p10 hu)
   let p12:=fun hu=>k145 p11 hu
   let p13:=nn (fun hu=>k17 p8 hu p12)
   let p14:=fun hu=>k282 p13 hu
   let p15:=nn (fun hu=>k61 p0 p14 hu)
   let p16:=fun hu=>k302 hu p15
   let p17:=fun hu=>k368 p13 hu
   let p18:=fun hu=>k169 p2 hu
   let p19:=fun hu=>k264 hu a3
   let p20:=nn (fun hu=>k37 p18 hu p19)
   let p21:=fun hu=>k204 p20 hu
   let p22:=fun hu=>k286 hu a0
   let p23:=nn (fun hu=>k76 hu p21 p22)
   let p24:=fun hu=>k208 p23 hu
   let p25:=fun hu=>k111 hu p23
   let p26:=fun hu=>k250 hu p7
   let p27:=fun hu=>k307 hu p20
   let p28:=fun hu=>k393 hu p16 p17 p24 p25 p26 p27
   let p29:=fun hu=>k200 hu a0
   let p30:=nn (fun hu=>k85 hu p28 p29)
   let p31:=fun hu=>k146 hu p30
   let p32:=fun hu=>k363 hu a3
   let p33:=fun hu=>k396 hu p31 p27 p32
   let p34:=fun hu=>k399 hu p33 p17 p26
   let p35:=fun hu=>k392 hu p34 p33 p27
   let p36:=nn (fun hu=>k81 p24 hu p35)
   let p37:=fun hu=>k150 hu p36
   let p38:=nn (fun hu=>k54 p34 p37 hu)
   let p39:=nn (fun hu=>k395 p38 hu p13)
   let p40:=fun hu=>k231 p39 hu
   let p41:=fun hu=>k381 hu
   let p42:=fun hu=>k165 hu p15
   let p43:=nn (fun hu=>k13 hu p41 p42)
   let p44:=fun hu=>k337 p43 hu
   let p45:=fun hu=>k255 hu p38
   let p46:=nn (fun hu=>k41 hu p17 p45)
   let p47:=fun hu=>k137 hu p46
   let p48:=nn (fun hu=>k26 p47 hu p16)
   let p49:=fun hu=>k378 p48 hu
   let p50:=nn (fun hu=>k75 p44 p49 hu)
   let p51:=fun hu=>k189 p50 hu
   let p52:=nn (fun hu=>k80 p40 hu p51)
   let p53:=fun hu=>k339 hu p52
   let p54:=nn (fun hu=>k398 p34 hu p33 p13 p24 p25 p27)
   let p55:=fun hu=>k192 hu p54
   let p56:=nn (fun hu=>k23 hu p53 p55)
   let p57:=fun hu=>k120 p56 hu
   let p58:=nn (fun hu=>k394 p54 hu p31 p32)
   let p59:=fun hu=>k142 hu p58
   let p60:=fun hu=>k386 hu
   let p61:=fun hu=>k310 hu p50
   let p62:=nn (fun hu=>k49 hu p60 p61)
   let p63:=fun hu=>k248 p62 hu
   let p64:=fun hu=>k246 hu p52
   let p65:=nn (fun hu=>k53 p63 p64 hu)
   let p66:=fun hu=>k119 p65 hu
   k58 p57 p59 p66
  have k401:c 32 = 0 → c 30 ≠ 1 → c 13 ≠ 2 → c 31 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k165 hu a3
   let p3:=nn (fun hu=>k13 hu p1 p2)
   let p4:=fun hu=>k337 p3 hu
   let p5:=fun hu=>k303 hu a0
   let p6:=fun hu=>k302 hu a3
   let p7:=nn (fun hu=>k26 p5 hu p6)
   let p8:=fun hu=>k378 p7 hu
   let p9:=nn (fun hu=>k75 p4 p8 hu)
   let p10:=fun hu=>k189 p9 hu
   let p11:=nn (fun hu=>k80 p0 hu p10)
   let p12:=fun hu=>k339 hu p11
   let p13:=nn (fun hu=>k23 hu p12 a2)
   let p14:=fun hu=>k120 p13 hu
   let p15:=fun hu=>k386 hu
   let p16:=fun hu=>k310 hu p9
   let p17:=nn (fun hu=>k49 hu p15 p16)
   let p18:=fun hu=>k248 p17 hu
   let p19:=fun hu=>k246 hu p11
   let p20:=nn (fun hu=>k53 p18 p19 hu)
   let p21:=fun hu=>k119 p20 hu
   k58 p14 a1 p21
  have k402:c 34 = 2 → c 10 = 1 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k330 hu a0
   let p1:=nn (fun hu=>k44 a4 hu p0)
   let p2:=fun hu=>k153 hu p1
   let p3:=nn (fun hu=>k2 hu p2 a3)
   let p4:=fun hu=>k323 p3 hu
   let p5:=nn (fun hu=>k394 a0 hu a4 a5)
   let p6:=fun hu=>k142 hu p5
   let p7:=fun hu=>k192 hu a0
   let p8:=fun hu=>k382 hu
   let p9:=fun hu=>k282 a1 hu
   let p10:=nn (fun hu=>k61 p8 p9 hu)
   let p11:=fun hu=>k401 hu p6 p7 p10
   let p12:=fun hu=>k395 hu p11 a1
   let p13:=nn (fun hu=>k54 p4 hu p12)
   let p14:=fun hu=>k150 p13 hu
   let p15:=fun hu=>k392 hu p4 a3 a2
   let p16:=nn (fun hu=>k81 hu p14 p15)
   let p17:=fun hu=>k239 hu p16
   let p18:=fun hu=>k316 p13 hu
   let p19:=nn (fun hu=>k62 p11 p18 hu)
   let p20:=fun hu=>k258 hu p19
   let p21:=nn (fun hu=>k33 p17 hu p20)
   let p22:=fun hu=>k280 hu p21
   let p23:=nn (fun hu=>k23 hu p22 p7)
   let p24:=fun hu=>k338 p23 hu
   let p25:=fun hu=>k233 p19 hu
   let p26:=nn (fun hu=>k80 p24 hu p25)
   let p27:=fun hu=>k246 hu p26
   let p28:=fun hu=>k120 p23 hu
   let p29:=nn (fun hu=>k58 p28 p6 hu)
   let p30:=fun hu=>k119 hu p29
   let p31:=nn (fun hu=>k53 hu p27 p30)
   let p32:=fun hu=>k248 hu p31
   let p33:=fun hu=>k386 hu
   let p34:=fun hu=>k381 hu
   let p35:=fun hu=>k165 hu p10
   let p36:=nn (fun hu=>k13 hu p34 p35)
   let p37:=fun hu=>k337 p36 hu
   let p38:=fun hu=>k188 hu p26
   let p39:=nn (fun hu=>k75 p37 p38 hu)
   let p40:=fun hu=>k310 hu p39
   k49 p32 p33 p40
  have k403:c 28 ≠ 0 → c 17 ≠ 2 → c 12 ≠ 0 → c 28 ≠ 2 → c 34 ≠ 2 → c 10 = 1 → c 2 ≠ 1 → c 1 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k54 a0 hu a3)
   let p1:=fun hu=>k324 hu p0
   let p2:=nn (fun hu=>k2 hu p1 a7)
   let p3:=fun hu=>k160 p2 hu
   let p4:=nn (fun hu=>k398 a0 a4 a7 a5 hu a2 a6)
   let p5:=fun hu=>k208 hu p4
   let p6:=fun hu=>k239 hu p4
   let p7:=nn (fun hu=>k33 p6 hu a1)
   let p8:=fun hu=>k115 hu p7
   let p9:=nn (fun hu=>k19 a2 p8 hu)
   let p10:=fun hu=>k113 p9 hu
   let p11:=nn (fun hu=>k76 p5 hu p10)
   let p12:=fun hu=>k285 p11 hu
   let p13:=nn (fun hu=>k95 hu p12 a8)
   let p14:=fun hu=>k198 hu p13
   let p15:=fun hu=>k183 p9 hu
   let p16:=nn (fun hu=>k85 p14 hu p15)
   let p17:=fun hu=>k371 hu p16
   let p18:=fun hu=>k270 hu p13
   let p19:=fun hu=>k292 a5 hu
   let p20:=nn (fun hu=>k30 p18 p19 hu)
   let p21:=fun hu=>k252 hu p20
   k9 p3 p17 p21
  have k404:c 28 = 0 → c 45 ≠ 2 → c 12 ≠ 0 → c 34 ≠ 2 → c 10 = 1 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k368 a4 hu
   let p1:=nn (fun hu=>k399 a0 a6 p0 hu)
   let p2:=fun hu=>k370 p1 hu
   let p3:=fun hu=>k149 a0 hu
   let p4:=fun hu=>k397 hu a3 a6 a4 p3 a5
   let p5:=nn (fun hu=>k44 a7 p4 hu)
   let p6:=fun hu=>k148 p5 hu
   let p7:=nn (fun hu=>k85 p2 hu p6)
   let p8:=fun hu=>k199 p7 hu
   let p9:=nn (fun hu=>k95 hu p8 a8)
   let p10:=fun hu=>k284 hu p9
   let p11:=nn (fun hu=>k81 p3 hu a1)
   let p12:=fun hu=>k209 hu p11
   let p13:=fun hu=>k182 hu p7
   let p14:=nn (fun hu=>k19 a2 p13 hu)
   let p15:=fun hu=>k113 p14 hu
   k76 p10 p12 p15
  have k405:c 37 = 1 → c 32 ≠ 0 → c 28 ≠ 2 → c 10 = 1 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a8)
   let p2:=fun hu=>k193 hu p1
   let p3:=nn (fun hu=>k4 p2 a4 hu)
   let p4:=fun hu=>k220 p3 hu
   let p5:=fun hu=>k288 hu a0
   let p6:=fun hu=>k402 hu a3 a4 a5 a6 a8
   let p7:=nn (fun hu=>k67 hu p5 p6)
   let p8:=fun hu=>k234 hu p7
   let p9:=fun hu=>k404 hu p4 p8 p6 a3 a4 a5 a6 a7
   let p10:=nn (fun hu=>k403 p9 hu p8 a2 p6 a3 a4 a5 a7)
   let p11:=nn (fun hu=>k54 p9 hu a2)
   let p12:=fun hu=>k316 p11 hu
   let p13:=nn (fun hu=>k62 a1 p12 hu)
   k258 p10 p13
  have k406:c 28 ≠ 0 → c 32 ≠ 0 → c 28 ≠ 2 → c 34 ≠ 2 → c 10 = 1 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k54 a0 hu a2)
   let p1:=fun hu=>k316 p0 hu
   let p2:=nn (fun hu=>k62 a1 p1 hu)
   let p3:=fun hu=>k258 hu p2
   let p4:=nn (fun hu=>k403 a0 p3 hu a2 a3 a4 a5 a6 a8)
   let p5:=fun hu=>k181 p4 hu
   let p6:=fun hu=>k234 p4 hu
   let p7:=nn (fun hu=>k67 p6 hu a3)
   let p8:=fun hu=>k329 hu p7
   let p9:=nn (fun hu=>k44 a7 p8 hu)
   let p10:=fun hu=>k148 p9 hu
   let p11:=nn (fun hu=>k85 p5 hu p10)
   let p12:=fun hu=>k199 p11 hu
   let p13:=nn (fun hu=>k95 hu p12 a8)
   let p14:=fun hu=>k270 hu p13
   let p15:=fun hu=>k292 a4 hu
   let p16:=fun hu=>k324 hu p0
   let p17:=nn (fun hu=>k2 hu p16 a6)
   let p18:=fun hu=>k160 p17 hu
   let p19:=fun hu=>k371 hu p11
   let p20:=nn (fun hu=>k9 p18 p19 hu)
   let p21:=fun hu=>k252 p20 hu
   k30 p14 p15 p21
  have k407:c 45 = 2 → c 41 ≠ 0 → c 2 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k4 hu a2 p0)
   let p2:=fun hu=>k306 p1 hu
   let p3:=fun hu=>k210 hu a0
   let p4:=nn (fun hu=>k76 a1 hu p3)
   let p5:=fun hu=>k204 hu p4
   k37 p2 p5 a3
  have k408:c 30 = 1 → c 27 ≠ 2 → c 24 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 hu a0
   let p1:=nn (fun hu=>k53 hu p0 a1)
   let p2:=fun hu=>k105 p1 hu
   let p3:=fun hu=>k277 hu a0
   let p4:=nn (fun hu=>k48 a2 p3 hu)
   let p5:=fun hu=>k197 p4 hu
   k73 p2 a3 p5
  have k409:c 32 ≠ 0 → c 28 ≠ 2 → c 10 = 1 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → c 24 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k363 hu a8
   let p1:=fun hu=>k405 hu a0 a1 a2 a3 a4 a5 a6 p0
   let p2:=fun hu=>k402 hu a2 a3 a4 a5 p0
   let p3:=nn (fun hu=>k406 hu a0 a1 p2 a2 a3 a4 a5 a6)
   let p4:=fun hu=>k368 a2 hu
   let p5:=nn (fun hu=>k399 p3 a4 p4 hu)
   let p6:=fun hu=>k370 p5 hu
   let p7:=fun hu=>k149 p3 hu
   let p8:=fun hu=>k397 hu p2 a4 a2 p7 a3
   let p9:=nn (fun hu=>k44 a5 p8 hu)
   let p10:=fun hu=>k148 p9 hu
   let p11:=nn (fun hu=>k85 p6 hu p10)
   let p12:=fun hu=>k199 p11 hu
   let p13:=nn (fun hu=>k95 hu p12 a6)
   let p14:=fun hu=>k284 hu p13
   let p15:=fun hu=>k264 hu a8
   let p16:=fun hu=>k407 hu p14 a3 p15
   let p17:=nn (fun hu=>k404 p3 p16 hu p2 a2 a3 a4 a5 a6)
   let p18:=fun hu=>k234 p17 hu
   let p19:=nn (fun hu=>k67 p18 hu p2)
   let p20:=fun hu=>k191 hu p19
   let p21:=fun hu=>k114 p17 hu
   let p22:=nn (fun hu=>k81 p7 hu p16)
   let p23:=fun hu=>k240 hu p22
   let p24:=nn (fun hu=>k33 p21 p23 hu)
   let p25:=fun hu=>k281 hu p24
   let p26:=nn (fun hu=>k23 hu p20 p25)
   let p27:=fun hu=>k120 p26 hu
   let p28:=fun hu=>k338 p26 hu
   let p29:=fun hu=>k258 p24 hu
   let p30:=nn (fun hu=>k62 a0 hu p29)
   let p31:=fun hu=>k232 p30 hu
   let p32:=nn (fun hu=>k80 p28 p31 hu)
   let p33:=fun hu=>k247 hu p32
   let p34:=fun hu=>k408 hu p33 a7 a9
   let p35:=nn (fun hu=>k58 p27 p34 hu)
   let p36:=fun hu=>k143 p35 hu
   let p37:=nn (fun hu=>k71 hu p1 p36)
   let p38:=fun hu=>k259 p37 hu
   let p39:=fun hu=>k278 hu p35
   let p40:=nn (fun hu=>k48 a7 hu p39)
   let p41:=fun hu=>k351 p40 hu
   let p42:=fun hu=>k178 hu a8
   k91 p38 p41 p42
  have k410:c 46 = 1 → c 5 ≠ 0 → c 16 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=nn (fun hu=>k95 hu p0 a3)
   let p2:=fun hu=>k270 hu p1
   let p3:=fun hu=>k371 hu a0
   let p4:=nn (fun hu=>k9 a1 p3 hu)
   let p5:=fun hu=>k252 p4 hu
   k30 p2 a2 p5
  have k411:c 34 = 0 → c 13 ≠ 1 → c 28 ≠ 0 → c 28 ≠ 2 → c 34 ≠ 2 → c 10 = 1 → c 2 ≠ 1 → c 1 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k190 hu a0
   let p1:=nn (fun hu=>k23 p0 a1 hu)
   let p2:=fun hu=>k234 hu a0
   let p3:=nn (fun hu=>k403 a2 hu p2 a3 a4 a5 a6 a7 a8)
   k281 p1 p3
  have k412:c 28 ≠ 2 → c 10 = 1 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → c 24 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k409 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k315 hu p0
   let p2:=nn (fun hu=>k54 p1 hu a0)
   let p3:=fun hu=>k324 hu p2
   let p4:=nn (fun hu=>k2 hu p3 a3)
   let p5:=fun hu=>k160 p4 hu
   let p6:=fun hu=>k292 a1 hu
   let p7:=fun hu=>k410 hu p5 p6 a5
   let p8:=fun hu=>k231 p0 hu
   let p9:=fun hu=>k381 hu
   let p10:=fun hu=>k382 hu
   let p11:=fun hu=>k282 a1 hu
   let p12:=nn (fun hu=>k61 p10 p11 hu)
   let p13:=fun hu=>k165 hu p12
   let p14:=nn (fun hu=>k13 hu p9 p13)
   let p15:=fun hu=>k337 p14 hu
   let p16:=fun hu=>k303 hu p0
   let p17:=fun hu=>k302 hu p12
   let p18:=nn (fun hu=>k26 p16 hu p17)
   let p19:=fun hu=>k378 p18 hu
   let p20:=nn (fun hu=>k75 p15 p19 hu)
   let p21:=fun hu=>k189 p20 hu
   let p22:=nn (fun hu=>k80 p8 hu p21)
   let p23:=fun hu=>k339 hu p22
   let p24:=fun hu=>k363 hu a7
   let p25:=fun hu=>k402 hu a1 a2 a3 a4 p24
   let p26:=fun hu=>k411 hu p23 p1 a0 p25 a1 a2 a3 a5
   let p27:=nn (fun hu=>k67 p26 hu p25)
   let p28:=fun hu=>k329 hu p27
   let p29:=nn (fun hu=>k44 a4 p28 hu)
   let p30:=fun hu=>k148 p29 hu
   let p31:=nn (fun hu=>k85 hu p7 p30)
   let p32:=fun hu=>k181 hu p31
   let p33:=fun hu=>k235 hu p27
   let p34:=nn (fun hu=>k19 p32 p33 hu)
   let p35:=nn (fun hu=>k403 p1 hu p32 a0 p25 a1 a2 a3 a5)
   k116 p34 p35
  have k413:c 17 = 2 → c 13 ≠ 1 → c 46 ≠ 1 → c 34 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k281 hu a0
   let p1:=nn (fun hu=>k23 hu a1 p0)
   let p2:=fun hu=>k190 p1 hu
   let p3:=nn (fun hu=>k67 p2 hu a3)
   let p4:=fun hu=>k235 hu p3
   let p5:=fun hu=>k116 hu a0
   let p6:=nn (fun hu=>k19 hu p4 p5)
   let p7:=fun hu=>k181 p6 hu
   let p8:=fun hu=>k329 hu p3
   let p9:=nn (fun hu=>k44 a4 p8 hu)
   let p10:=fun hu=>k148 p9 hu
   k85 p7 a2 p10
  have k414:c 12 = 0 → c 46 ≠ 1 → c 34 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=nn (fun hu=>k67 p0 hu a2)
   let p2:=fun hu=>k329 hu p1
   let p3:=fun hu=>k181 a0 hu
   let p4:=nn (fun hu=>k85 p3 a1 hu)
   let p5:=fun hu=>k148 hu p4
   k44 a3 p2 p5
  have k415:c 10 = 1 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → c 24 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k368 a0 hu
   let p1:=nn (fun hu=>k412 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p2:=fun hu=>k255 hu p1
   let p3:=nn (fun hu=>k41 hu p0 p2)
   let p4:=fun hu=>k364 hu p3
   let p5:=fun hu=>k292 a0 hu
   let p6:=fun hu=>k410 hu p4 p5 a4
   let p7:=fun hu=>k363 hu a6
   let p8:=fun hu=>k402 hu a0 a1 a2 a3 p7
   let p9:=fun hu=>k414 hu p6 p8 a3
   let p10:=nn (fun hu=>k395 p1 hu a0)
   let p11:=fun hu=>k256 hu p10
   let p12:=fun hu=>k231 p10 hu
   let p13:=fun hu=>k381 hu
   let p14:=fun hu=>k382 hu
   let p15:=fun hu=>k282 a0 hu
   let p16:=nn (fun hu=>k61 p14 p15 hu)
   let p17:=fun hu=>k165 hu p16
   let p18:=nn (fun hu=>k13 hu p13 p17)
   let p19:=fun hu=>k337 p18 hu
   let p20:=fun hu=>k137 hu p3
   let p21:=fun hu=>k302 hu p16
   let p22:=nn (fun hu=>k26 p20 hu p21)
   let p23:=fun hu=>k378 p22 hu
   let p24:=nn (fun hu=>k75 p19 p23 hu)
   let p25:=fun hu=>k189 p24 hu
   let p26:=nn (fun hu=>k80 p12 hu p25)
   let p27:=fun hu=>k339 hu p26
   let p28:=fun hu=>k413 hu p27 p6 p8 a3
   let p29:=nn (fun hu=>k33 p11 hu p28)
   let p30:=fun hu=>k115 hu p29
   let p31:=nn (fun hu=>k19 p9 p30 hu)
   let p32:=fun hu=>k183 p31 hu
   let p33:=nn (fun hu=>k85 hu p6 p32)
   let p34:=fun hu=>k198 p33 hu
   let p35:=fun hu=>k55 hu p1
   let p36:=nn (fun hu=>k398 p35 p8 a2 a0 hu p9 a1)
   let p37:=fun hu=>k208 hu p36
   let p38:=fun hu=>k113 p31 hu
   let p39:=nn (fun hu=>k76 p37 hu p38)
   let p40:=fun hu=>k285 p39 hu
   k95 p34 p40 a4
  have k416:c 28 = 2 → c 45 ≠ 0 → c 32 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=nn (fun hu=>k62 hu a2 p0)
   let p2:=fun hu=>k256 hu p1
   let p3:=fun hu=>k151 a0 hu
   let p4:=nn (fun hu=>k81 a1 hu p3)
   let p5:=fun hu=>k240 hu p4
   k33 p2 p5 a3
  have k417:c 32 = 0 → c 45 ≠ 0 → c 17 ≠ 2 → c 2 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k315 hu a0
   let p1:=fun hu=>k63 a0 hu
   let p2:=fun hu=>k416 hu a1 p1 a2
   let p3:=nn (fun hu=>k54 p0 hu p2)
   let p4:=fun hu=>k392 hu p0 a4 a3
   let p5:=nn (fun hu=>k81 a1 hu p4)
   k150 p3 p5
  have k418:c 16 = 0 → c 10 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k384 hu
   let p1:=fun hu=>k347 a0 hu
   let p2:=nn (fun hu=>k50 p1 hu a2)
   let p3:=fun hu=>k321 hu p2
   let p4:=fun hu=>k291 hu a0
   let p5:=nn (fun hu=>k17 p4 a1 hu)
   let p6:=fun hu=>k145 hu p5
   k8 p0 p3 p6
  have k419:c 46 = 0 → c 5 ≠ 0 → c 12 ≠ 0 → c 34 ≠ 2 → c 16 ≠ 0 → c 10 ≠ 1 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=nn (fun hu=>k95 p0 hu a9)
   let p2:=fun hu=>k271 hu p1
   let p3:=nn (fun hu=>k30 a4 p2 hu)
   let p4:=fun hu=>k252 hu p3
   let p5:=nn (fun hu=>k9 a1 hu p4)
   let p6:=fun hu=>k365 p5 hu
   let p7:=fun hu=>k399 hu a7 p6 a1
   let p8:=fun hu=>k293 hu p3
   let p9:=nn (fun hu=>k17 hu a5 p8)
   let p10:=fun hu=>k367 p9 hu
   let p11:=nn (fun hu=>k41 p10 p6 hu)
   let p12:=fun hu=>k255 p11 hu
   let p13:=nn (fun hu=>k54 p7 hu p12)
   let p14:=fun hu=>k316 p13 hu
   let p15:=fun hu=>k150 p13 hu
   let p16:=fun hu=>k392 hu p7 a7 a6
   let p17:=nn (fun hu=>k81 hu p15 p16)
   let p18:=fun hu=>k239 hu p17
   let p19:=fun hu=>k208 hu p17
   let p20:=fun hu=>k285 hu p1
   let p21:=nn (fun hu=>k76 p19 p20 hu)
   let p22:=fun hu=>k113 hu p21
   let p23:=nn (fun hu=>k19 a2 hu p22)
   let p24:=fun hu=>k115 p23 hu
   let p25:=nn (fun hu=>k33 p18 p24 hu)
   let p26:=fun hu=>k258 p25 hu
   let p27:=nn (fun hu=>k62 hu p14 p26)
   let p28:=fun hu=>k303 hu p27
   let p29:=fun hu=>k139 hu p11
   let p30:=nn (fun hu=>k26 p28 hu p29)
   let p31:=fun hu=>k382 hu
   let p32:=fun hu=>k86 a0 hu
   let p33:=nn (fun hu=>k413 p25 hu p32 a3 a8)
   let p34:=fun hu=>k121 p33 hu
   let p35:=fun hu=>k281 hu p25
   let p36:=fun hu=>k401 p27 p34 p35 hu
   let p37:=nn (fun hu=>k61 p31 hu p36)
   k301 p30 p37
  have k420:c 16 ≠ 1 → c 5 ≠ 0 → c 12 ≠ 0 → c 34 ≠ 2 → c 16 ≠ 0 → c 10 ≠ 1 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k30 a4 a0 hu)
   let p1:=fun hu=>k252 hu p0
   let p2:=nn (fun hu=>k9 a1 hu p1)
   let p3:=fun hu=>k365 p2 hu
   let p4:=fun hu=>k399 hu a7 p3 a1
   let p5:=fun hu=>k293 hu p0
   let p6:=nn (fun hu=>k17 hu a5 p5)
   let p7:=fun hu=>k367 p6 hu
   let p8:=nn (fun hu=>k41 p7 p3 hu)
   let p9:=fun hu=>k255 p8 hu
   let p10:=nn (fun hu=>k54 p4 hu p9)
   let p11:=fun hu=>k316 p10 hu
   let p12:=fun hu=>k150 p10 hu
   let p13:=fun hu=>k392 hu p4 a7 a6
   let p14:=nn (fun hu=>k81 hu p12 p13)
   let p15:=fun hu=>k239 hu p14
   let p16:=fun hu=>k419 hu a1 a2 a3 a4 a5 a6 a7 a8 a9
   let p17:=fun hu=>k410 hu a1 a0 a9
   let p18:=nn (fun hu=>k85 p16 p17 hu)
   let p19:=fun hu=>k183 hu p18
   let p20:=nn (fun hu=>k19 a2 hu p19)
   let p21:=fun hu=>k115 p20 hu
   let p22:=nn (fun hu=>k33 p15 p21 hu)
   let p23:=fun hu=>k258 p22 hu
   let p24:=nn (fun hu=>k62 hu p11 p23)
   let p25:=fun hu=>k303 hu p24
   let p26:=fun hu=>k139 hu p8
   let p27:=nn (fun hu=>k26 p25 hu p26)
   let p28:=fun hu=>k382 hu
   let p29:=nn (fun hu=>k413 p22 hu p17 a3 a8)
   let p30:=fun hu=>k121 p29 hu
   let p31:=fun hu=>k281 hu p22
   let p32:=fun hu=>k401 p24 p30 p31 hu
   let p33:=nn (fun hu=>k61 p28 hu p32)
   k301 p27 p33
  have k421:c 30 = 2 → c 37 ≠ 1 → c 24 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 a0 hu
   let p1:=nn (fun hu=>k71 hu a1 p0)
   let p2:=fun hu=>k259 p1 hu
   let p3:=fun hu=>k278 hu a0
   let p4:=nn (fun hu=>k48 a2 hu p3)
   let p5:=fun hu=>k351 p4 hu
   k91 p2 p5 a3
  have k422:c 27 = 2 → c 40 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k249 hu a0
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k309 p2 hu
   let p4:=fun hu=>k247 a0 hu
   let p5:=nn (fun hu=>k80 a2 hu p4)
   let p6:=fun hu=>k188 hu p5
   k75 p3 p6 a1
  have k423:c 30 = 2 → c 13 ≠ 1 → c 34 ≠ 2 → c 24 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k122 hu a0
   let p1:=nn (fun hu=>k23 hu a1 p0)
   let p2:=fun hu=>k190 p1 hu
   let p3:=nn (fun hu=>k421 a0 hu a3 a4)
   let p4:=fun hu=>k288 hu p3
   k67 p2 p4 a2
  have k424:c 20 = 1 → c 30 ≠ 2 → c 13 ≠ 1 → c 32 ≠ 1 → c 28 ≠ 0 → c 24 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=nn (fun hu=>k54 a4 p0 hu)
   let p2:=fun hu=>k317 p1 hu
   let p3:=nn (fun hu=>k62 hu a3 p2)
   let p4:=fun hu=>k231 p3 hu
   let p5:=fun hu=>k303 hu p3
   let p6:=fun hu=>k138 hu a0
   let p7:=nn (fun hu=>k26 p5 p6 hu)
   let p8:=fun hu=>k379 p7 hu
   let p9:=fun hu=>k422 hu p8 p4
   let p10:=fun hu=>k408 hu p9 a5 a6
   let p11:=nn (fun hu=>k58 hu p10 a1)
   let p12:=fun hu=>k117 hu p11
   let p13:=nn (fun hu=>k53 p12 hu p9)
   let p14:=fun hu=>k246 p13 hu
   let p15:=fun hu=>k120 hu p11
   let p16:=nn (fun hu=>k23 p15 a2 hu)
   let p17:=fun hu=>k340 p16 hu
   k80 p4 p14 p17
  have k425:c 5 ≠ 0 → c 12 ≠ 0 → c 34 ≠ 2 → c 16 ≠ 0 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → c 24 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k415 hu a4 a5 a6 a7 a8 a9 a10
   let p1:=nn (fun hu=>k420 hu a0 a1 a2 a3 p0 a4 a5 a6 a7)
   let p2:=fun hu=>k271 p1 hu
   let p3:=nn (fun hu=>k95 hu p2 a7)
   let p4:=fun hu=>k284 hu p3
   let p5:=fun hu=>k419 hu a0 a1 a2 a3 p0 a4 a5 a6 a7
   let p6:=fun hu=>k251 hu p1
   let p7:=nn (fun hu=>k9 a0 p6 hu)
   let p8:=fun hu=>k372 p7 hu
   let p9:=nn (fun hu=>k85 p5 hu p8)
   let p10:=fun hu=>k182 hu p9
   let p11:=nn (fun hu=>k19 a1 p10 hu)
   let p12:=fun hu=>k113 p11 hu
   let p13:=nn (fun hu=>k76 p4 hu p12)
   let p14:=fun hu=>k209 p13 hu
   let p15:=fun hu=>k264 hu a9
   let p16:=fun hu=>k407 hu p4 a4 p15
   let p17:=nn (fun hu=>k81 hu p14 p16)
   let p18:=fun hu=>k239 hu p17
   let p19:=fun hu=>k116 p11 hu
   let p20:=nn (fun hu=>k33 p18 hu p19)
   let p21:=fun hu=>k257 p20 hu
   let p22:=fun hu=>k280 hu p20
   let p23:=fun hu=>k178 hu a9
   let p24:=fun hu=>k423 hu p22 a2 a8 p23
   let p25:=fun hu=>k149 hu p17
   let p26:=fun hu=>k424 hu p24 p22 p21 p25 a8 a10
   let p27:=fun hu=>k366 p7 hu
   let p28:=nn (fun hu=>k41 hu p26 p27)
   let p29:=fun hu=>k137 hu p28
   let p30:=fun hu=>k382 hu
   let p31:=fun hu=>k367 hu p28
   let p32:=nn (fun hu=>k17 p31 p0 hu)
   let p33:=fun hu=>k283 p32 hu
   let p34:=nn (fun hu=>k61 p30 hu p33)
   let p35:=fun hu=>k301 hu p34
   let p36:=nn (fun hu=>k26 p29 p35 hu)
   let p37:=fun hu=>k305 p36 hu
   let p38:=nn (fun hu=>k62 hu p21 p37)
   let p39:=fun hu=>k231 p38 hu
   let p40:=fun hu=>k379 p36 hu
   let p41:=fun hu=>k422 hu p40 p39
   let p42:=fun hu=>k408 hu p41 a8 a10
   let p43:=nn (fun hu=>k58 hu p42 p24)
   let p44:=fun hu=>k117 hu p43
   let p45:=nn (fun hu=>k53 p44 hu p41)
   let p46:=fun hu=>k246 p45 hu
   let p47:=fun hu=>k120 hu p43
   let p48:=nn (fun hu=>k23 p47 p22 hu)
   let p49:=fun hu=>k340 p48 hu
   k80 p39 p46 p49
  have k426:c 12 ≠ 0 → c 34 ≠ 2 → c 16 ≠ 0 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → c 24 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k425 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
   let p1:=fun hu=>k364 p0 hu
   let p2:=fun hu=>k370 p0 hu
   let p3:=fun hu=>k160 hu p0
   let p4:=nn (fun hu=>k2 p3 hu a4)
   let p5:=fun hu=>k153 p4 hu
   let p6:=nn (fun hu=>k44 a5 p5 hu)
   let p7:=fun hu=>k148 p6 hu
   let p8:=nn (fun hu=>k85 p2 hu p7)
   let p9:=fun hu=>k199 p8 hu
   let p10:=nn (fun hu=>k95 hu p9 a6)
   let p11:=fun hu=>k284 hu p10
   let p12:=fun hu=>k182 hu p8
   let p13:=nn (fun hu=>k19 a0 p12 hu)
   let p14:=fun hu=>k113 p13 hu
   let p15:=nn (fun hu=>k76 p11 hu p14)
   let p16:=fun hu=>k209 p15 hu
   let p17:=fun hu=>k264 hu a8
   let p18:=fun hu=>k407 hu p11 a3 p17
   let p19:=nn (fun hu=>k81 hu p16 p18)
   let p20:=fun hu=>k239 hu p19
   let p21:=fun hu=>k116 p13 hu
   let p22:=nn (fun hu=>k33 p20 hu p21)
   let p23:=fun hu=>k280 hu p22
   let p24:=fun hu=>k178 hu a8
   let p25:=fun hu=>k423 hu p23 a1 a7 p24
   let p26:=fun hu=>k257 p22 hu
   let p27:=fun hu=>k149 hu p19
   let p28:=fun hu=>k424 hu p25 p23 p26 p27 a7 a9
   let p29:=fun hu=>k324 p4 hu
   let p30:=nn (fun hu=>k54 p27 p29 hu)
   let p31:=fun hu=>k255 hu p30
   k41 p1 p28 p31
  have k427:c 20 = 2 → c 28 ≠ 0 → c 5 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k366 hu a0
   let p1:=nn (fun hu=>k9 hu a2 p0)
   let p2:=fun hu=>k160 hu p1
   let p3:=fun hu=>k255 a0 hu
   let p4:=nn (fun hu=>k54 a1 hu p3)
   let p5:=fun hu=>k324 hu p4
   k2 p2 p5 a3
  have k428:c 17 = 1 → c 30 ≠ 2 → c 13 ≠ 1 → c 5 ≠ 1 → c 45 ≠ 2 → c 10 ≠ 1 → c 1 ≠ 2 → c 24 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k257 a0 hu
   let p1:=fun hu=>k240 a0 hu
   let p2:=nn (fun hu=>k81 hu p1 a4)
   let p3:=fun hu=>k149 hu p2
   let p4:=fun hu=>k424 hu a1 a2 p0 p3 a7 a8
   let p5:=fun hu=>k427 hu p3 a3 a6
   let p6:=nn (fun hu=>k41 hu p4 p5)
   let p7:=fun hu=>k137 hu p6
   let p8:=fun hu=>k382 hu
   let p9:=fun hu=>k367 hu p6
   let p10:=nn (fun hu=>k17 p9 a5 hu)
   let p11:=fun hu=>k283 p10 hu
   let p12:=nn (fun hu=>k61 p8 hu p11)
   let p13:=fun hu=>k301 hu p12
   let p14:=nn (fun hu=>k26 p7 p13 hu)
   let p15:=fun hu=>k305 p14 hu
   let p16:=nn (fun hu=>k62 hu p0 p15)
   let p17:=fun hu=>k231 p16 hu
   let p18:=fun hu=>k379 p14 hu
   let p19:=fun hu=>k422 hu p18 p17
   let p20:=fun hu=>k408 hu p19 a7 a8
   let p21:=nn (fun hu=>k58 hu p20 a1)
   let p22:=fun hu=>k117 hu p21
   let p23:=nn (fun hu=>k53 p22 hu p19)
   let p24:=fun hu=>k246 p23 hu
   let p25:=fun hu=>k120 hu p21
   let p26:=nn (fun hu=>k23 p25 a2 hu)
   let p27:=fun hu=>k340 p26 hu
   k80 p17 p24 p27
  have k429:c 34 ≠ 2 → c 16 ≠ 0 → c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → c 24 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k426 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k234 p0 hu
   let p2:=nn (fun hu=>k67 p1 hu a0)
   let p3:=fun hu=>k288 p2 hu
   let p4:=fun hu=>k178 hu a7
   let p5:=fun hu=>k421 hu p3 a6 p4
   let p6:=fun hu=>k191 hu p2
   let p7:=fun hu=>k114 p0 hu
   let p8:=nn (fun hu=>k414 p0 hu a0 a4)
   let p9:=fun hu=>k371 hu p8
   let p10:=fun hu=>k111 p0 hu
   let p11:=fun hu=>k264 hu a7
   let p12:=fun hu=>k407 hu p10 a2 p11
   let p13:=fun hu=>k415 hu a2 a3 a4 a5 a6 a7 a8
   let p14:=fun hu=>k428 hu p5 p6 p9 p12 p13 a3 a6 a8
   let p15:=nn (fun hu=>k33 p7 p14 hu)
   let p16:=fun hu=>k281 hu p15
   let p17:=nn (fun hu=>k23 hu p6 p16)
   let p18:=fun hu=>k338 p17 hu
   let p19:=fun hu=>k120 p17 hu
   let p20:=nn (fun hu=>k58 p19 hu p5)
   let p21:=nn (fun hu=>k408 p20 hu a6 a8)
   let p22:=nn (fun hu=>k422 p21 hu p18)
   let p23:=fun hu=>k189 p22 hu
   let p24:=nn (fun hu=>k80 p18 hu p23)
   let p25:=fun hu=>k232 hu p24
   let p26:=fun hu=>k258 p15 hu
   let p27:=nn (fun hu=>k62 hu p25 p26)
   let p28:=fun hu=>k315 hu p27
   let p29:=fun hu=>k424 hu p5 p6 p25 p28 a6 a8
   let p30:=fun hu=>k427 hu p28 p9 a3
   let p31:=nn (fun hu=>k41 hu p29 p30)
   let p32:=fun hu=>k367 hu p31
   let p33:=nn (fun hu=>k17 p32 p13 hu)
   let p34:=fun hu=>k382 hu
   let p35:=fun hu=>k303 hu p27
   let p36:=fun hu=>k379 hu p22
   let p37:=nn (fun hu=>k26 p35 hu p36)
   let p38:=fun hu=>k301 p37 hu
   let p39:=nn (fun hu=>k61 p34 p38 hu)
   k283 p33 p39
  have k430:c 16 = 1 → c 5 ≠ 0 → c 46 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k271 a0 hu
   let p1:=nn (fun hu=>k95 hu p0 a3)
   let p2:=fun hu=>k198 hu p1
   let p3:=fun hu=>k251 hu a0
   let p4:=nn (fun hu=>k9 a1 p3 hu)
   let p5:=fun hu=>k372 p4 hu
   k85 p2 a2 p5
  have k431:c 32 = 0 → c 14 ≠ 2 → c 30 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k303 hu a0
   let p1:=nn (fun hu=>k26 p0 hu a1)
   let p2:=fun hu=>k382 hu
   let p3:=fun hu=>k401 a0 a2 a3 hu
   let p4:=nn (fun hu=>k61 p2 hu p3)
   k301 p1 p4
  have k432:c 20 = 2 → c 45 ≠ 2 → c 28 ≠ 0 → c 30 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k255 a0 hu
   let p2:=nn (fun hu=>k54 a2 hu p1)
   let p3:=fun hu=>k150 p2 hu
   let p4:=nn (fun hu=>k81 hu p3 a1)
   let p5:=fun hu=>k239 hu p4
   let p6:=fun hu=>k139 hu a0
   let p7:=fun hu=>k431 hu p6 a3 a4
   let p8:=fun hu=>k316 p2 hu
   let p9:=nn (fun hu=>k62 p7 p8 hu)
   let p10:=fun hu=>k258 hu p9
   let p11:=nn (fun hu=>k33 p5 hu p10)
   let p12:=fun hu=>k280 hu p11
   let p13:=nn (fun hu=>k23 hu p12 a4)
   let p14:=fun hu=>k338 p13 hu
   let p15:=fun hu=>k233 p9 hu
   let p16:=nn (fun hu=>k80 p14 hu p15)
   let p17:=fun hu=>k188 hu p16
   let p18:=fun hu=>k246 hu p16
   let p19:=fun hu=>k120 p13 hu
   let p20:=nn (fun hu=>k58 p19 a3 hu)
   let p21:=fun hu=>k119 hu p20
   let p22:=nn (fun hu=>k53 hu p18 p21)
   let p23:=fun hu=>k248 hu p22
   let p24:=fun hu=>k386 hu
   let p25:=nn (fun hu=>k49 p23 p24 hu)
   let p26:=fun hu=>k310 p25 hu
   let p27:=nn (fun hu=>k75 hu p17 p26)
   let p28:=fun hu=>k377 hu p27
   let p29:=nn (fun hu=>k26 p28 hu p6)
   let p30:=fun hu=>k301 p29 hu
   let p31:=fun hu=>k337 hu p27
   let p32:=fun hu=>k381 hu
   let p33:=nn (fun hu=>k13 p31 p32 hu)
   let p34:=fun hu=>k165 p33 hu
   k61 p0 p30 p34
  have k433:c 2 ≠ 1 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k415 hu a0 a1 a2 a3 a5 a6 a7
   let p1:=fun hu=>k418 hu p0 a4
   let p2:=nn (fun hu=>k429 hu p1 a0 a1 a2 a3 a5 a6 a7)
   let p3:=fun hu=>k330 hu p2
   let p4:=nn (fun hu=>k44 a2 hu p3)
   let p5:=fun hu=>k153 hu p4
   let p6:=nn (fun hu=>k2 hu p5 a1)
   let p7:=fun hu=>k160 p6 hu
   let p8:=fun hu=>k147 p4 hu
   let p9:=fun hu=>k430 hu p7 p8 a3
   let p10:=nn (fun hu=>k30 p1 p9 hu)
   let p11:=fun hu=>k293 hu p10
   let p12:=nn (fun hu=>k17 hu p0 p11)
   let p13:=fun hu=>k367 p12 hu
   let p14:=fun hu=>k252 hu p10
   let p15:=nn (fun hu=>k9 p7 hu p14)
   let p16:=fun hu=>k365 p15 hu
   let p17:=fun hu=>k323 p6 hu
   let p18:=fun hu=>k392 hu p17 a1 a0
   let p19:=fun hu=>k363 hu a6
   let p20:=nn (fun hu=>k394 p2 hu a2 p19)
   let p21:=fun hu=>k142 hu p20
   let p22:=fun hu=>k192 hu p2
   let p23:=fun hu=>k432 hu p18 p17 p21 p22
   k41 p13 p16 p23
  have k434:c 31 = 2 → c 17 ≠ 0 → c 14 ≠ 0 → c 30 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k165 hu a0
   let p3:=nn (fun hu=>k13 hu p1 p2)
   let p4:=fun hu=>k337 p3 hu
   let p5:=fun hu=>k302 hu a0
   let p6:=nn (fun hu=>k26 a2 hu p5)
   let p7:=fun hu=>k378 p6 hu
   let p8:=nn (fun hu=>k75 p4 p7 hu)
   let p9:=fun hu=>k310 hu p8
   let p10:=nn (fun hu=>k49 hu p0 p9)
   let p11:=fun hu=>k248 p10 hu
   let p12:=fun hu=>k401 hu a3 a4 a0
   let p13:=fun hu=>k304 p6 hu
   let p14:=nn (fun hu=>k62 p12 p13 hu)
   let p15:=fun hu=>k258 hu p14
   let p16:=nn (fun hu=>k33 a1 hu p15)
   let p17:=fun hu=>k280 hu p16
   let p18:=nn (fun hu=>k23 hu p17 a4)
   let p19:=fun hu=>k338 p18 hu
   let p20:=fun hu=>k189 p8 hu
   let p21:=nn (fun hu=>k80 p19 hu p20)
   let p22:=fun hu=>k246 hu p21
   let p23:=fun hu=>k120 p18 hu
   let p24:=nn (fun hu=>k58 p23 a3 hu)
   let p25:=fun hu=>k119 hu p24
   k53 p11 p22 p25
  have k435:c 10 ≠ 1 → c 10 ≠ 0 → c 16 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k418 hu a0 a3
   let p1:=nn (fun hu=>k17 a1 a0 hu)
   let p2:=fun hu=>k293 p1 hu
   k30 p0 a2 p2
  have k436:c 17 = 0 → c 12 ≠ 2 → c 41 ≠ 0 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k114 hu a0
   let p1:=nn (fun hu=>k19 p0 hu a1)
   let p2:=fun hu=>k112 p1 hu
   let p3:=fun hu=>k239 a0 hu
   let p4:=nn (fun hu=>k81 p3 a3 hu)
   let p5:=fun hu=>k210 hu p4
   k76 a2 p2 p5
  have k437:c 10 ≠ 1 → c 16 ≠ 1 → c 20 ≠ 2 → c 5 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k418 hu a0 a4
   let p1:=nn (fun hu=>k30 p0 a1 hu)
   let p2:=fun hu=>k252 hu p1
   let p3:=nn (fun hu=>k9 a3 hu p2)
   let p4:=nn (fun hu=>k435 a0 hu a1 a4)
   let p5:=fun hu=>k367 p4 hu
   let p6:=nn (fun hu=>k41 p5 hu a2)
   k365 p3 p6
  have k438:c 34 = 2 → c 20 ≠ 2 → c 41 ≠ 0 → c 5 ≠ 0 → c 45 ≠ 1 → c 21 ≠ 0 → c 51 ≠ 2 → c 26 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k330 hu a0
   let p2:=nn (fun hu=>k44 a5 hu p1)
   let p3:=fun hu=>k147 p2 hu
   let p4:=fun hu=>k430 hu a3 p3 a6
   let p5:=nn (fun hu=>k437 hu p4 a1 a3 a7)
   let p6:=fun hu=>k282 p5 hu
   let p7:=nn (fun hu=>k61 p0 p6 hu)
   let p8:=fun hu=>k236 hu a0
   let p9:=fun hu=>k436 hu p8 a2 a4
   let p10:=fun hu=>k368 p5 hu
   let p11:=nn (fun hu=>k41 hu p10 a1)
   let p12:=fun hu=>k137 hu p11
   let p13:=nn (fun hu=>k394 a0 hu a5 a8)
   let p14:=fun hu=>k142 hu p13
   let p15:=fun hu=>k192 hu a0
   k434 p7 p9 p12 p14 p15
  have k439:c 12 = 2 → c 46 ≠ 1 → c 41 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k183 a0 hu
   let p1:=nn (fun hu=>k85 hu a1 p0)
   let p2:=fun hu=>k198 p1 hu
   let p3:=fun hu=>k113 a0 hu
   let p4:=nn (fun hu=>k76 a2 hu p3)
   let p5:=fun hu=>k285 p4 hu
   k95 p2 p5 a3
  have k440:c 31 = 2 → c 20 = 0 → c 34 ≠ 2 → c 41 ≠ 0 → c 5 ≠ 0 → c 45 ≠ 1 → c 21 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k367 hu a1
   let p1:=fun hu=>k283 hu a0
   let p2:=nn (fun hu=>k17 p0 hu p1)
   let p3:=fun hu=>k292 p2 hu
   let p4:=fun hu=>k410 hu a4 p3 a7
   let p5:=fun hu=>k439 hu p4 a3 a7
   let p6:=fun hu=>k436 hu p5 a3 a5
   let p7:=fun hu=>k414 hu p4 a2 a6
   let p8:=nn (fun hu=>k19 p7 hu p5)
   let p9:=fun hu=>k115 p8 hu
   let p10:=nn (fun hu=>k33 p6 p9 hu)
   let p11:=nn (fun hu=>k413 p10 hu p4 a2 a6)
   let p12:=fun hu=>k137 hu a1
   let p13:=fun hu=>k281 hu p10
   let p14:=nn (fun hu=>k434 a0 p6 p12 hu p13)
   k121 p11 p14
  have k441:c 44 = 0 → c 13 ≠ 1 → c 17 ≠ 0 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k231 hu a0
   let p1:=nn (fun hu=>k62 p0 hu a3)
   let p2:=fun hu=>k257 hu p1
   let p3:=fun hu=>k338 hu a0
   let p4:=nn (fun hu=>k23 p3 a1 hu)
   let p5:=fun hu=>k281 p4 hu
   k33 a2 p2 p5
  have k442:c 13 ≠ 1 → c 17 ≠ 0 → c 14 = 2 → c 34 ≠ 2 → c 24 ≠ 0 → c 49 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k305 a2 hu
   let p1:=fun hu=>k441 hu a0 a1 p0
   let p2:=fun hu=>k379 a2 hu
   let p3:=fun hu=>k422 hu p2 p1
   let p4:=fun hu=>k408 hu p3 a4 a6
   let p5:=fun hu=>k423 hu a0 a3 a4 a5
   let p6:=nn (fun hu=>k58 hu p4 p5)
   let p7:=fun hu=>k117 hu p6
   let p8:=nn (fun hu=>k53 p7 hu p3)
   let p9:=fun hu=>k246 p8 hu
   let p10:=fun hu=>k120 hu p6
   let p11:=nn (fun hu=>k23 p10 a0 hu)
   let p12:=fun hu=>k340 p11 hu
   k80 p1 p9 p12
  have k443:c 17 ≠ 0 → c 12 ≠ 1 → c 14 = 2 → c 34 ≠ 2 → c 24 ≠ 0 → c 49 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k442 hu a0 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k191 p0 hu
   let p2:=nn (fun hu=>k67 hu p1 a3)
   let p3:=fun hu=>k234 hu p2
   let p4:=fun hu=>k280 p0 hu
   let p5:=nn (fun hu=>k33 a0 p4 hu)
   let p6:=fun hu=>k116 hu p5
   k19 p3 a1 p6
  have k444:c 20 = 0 → c 34 ≠ 2 → c 41 ≠ 0 → c 28 ≠ 0 → c 5 ≠ 0 → c 45 ≠ 1 → c 21 ≠ 0 → c 51 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 0 → c 49 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k440 hu a0 a1 a2 a4 a5 a6 a7
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k282 hu p2
   let p4:=fun hu=>k367 hu a0
   let p5:=nn (fun hu=>k435 p3 p4 hu a8)
   let p6:=nn (fun hu=>k430 p5 a4 hu a7)
   let p7:=fun hu=>k182 hu p6
   let p8:=fun hu=>k137 hu a0
   let p9:=fun hu=>k301 hu p2
   let p10:=nn (fun hu=>k26 p8 p9 hu)
   let p11:=nn (fun hu=>k443 hu p7 p10 a1 a9 a10 a11)
   let p12:=fun hu=>k256 p11 hu
   let p13:=fun hu=>k305 p10 hu
   let p14:=nn (fun hu=>k62 p12 hu p13)
   let p15:=fun hu=>k316 hu p14
   let p16:=fun hu=>k239 p11 hu
   let p17:=nn (fun hu=>k81 p16 a5 hu)
   let p18:=fun hu=>k151 hu p17
   k54 a3 p15 p18
  have k445:c 20 ≠ 2 → c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k433 hu a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k307 p0 hu
   let p2:=fun hu=>k264 hu a6
   let p3:=nn (fun hu=>k37 hu p1 p2)
   let p4:=fun hu=>k203 p3 hu
   let p5:=fun hu=>k185 hu p0
   let p6:=nn (fun hu=>k2 hu p5 a1)
   let p7:=fun hu=>k160 p6 hu
   let p8:=fun hu=>k219 p0 hu
   let p9:=fun hu=>k363 hu a6
   let p10:=fun hu=>k438 hu a0 p4 p7 p8 a2 a3 a4 p9
   let p11:=fun hu=>k323 p6 hu
   let p12:=fun hu=>k178 hu a6
   let p13:=fun hu=>k444 hu p10 p4 p11 p7 p8 a2 a3 a4 a5 p12 a7
   let p14:=nn (fun hu=>k41 p13 hu a0)
   let p15:=fun hu=>k368 hu p14
   let p16:=nn (fun hu=>k437 p15 hu a0 p7 a4)
   let p17:=nn (fun hu=>k430 p16 p7 hu a3)
   let p18:=fun hu=>k182 hu p17
   let p19:=fun hu=>k254 p14 hu
   let p20:=nn (fun hu=>k54 p11 p19 hu)
   let p21:=fun hu=>k151 p20 hu
   let p22:=nn (fun hu=>k81 hu p8 p21)
   let p23:=fun hu=>k239 hu p22
   let p24:=fun hu=>k138 hu p14
   let p25:=fun hu=>k443 p23 p18 hu p10 a5 p12 a7
   let p26:=nn (fun hu=>k26 hu p24 p25)
   let p27:=fun hu=>k303 p26 hu
   let p28:=fun hu=>k317 p20 hu
   let p29:=nn (fun hu=>k62 p27 hu p28)
   let p30:=fun hu=>k257 hu p29
   let p31:=nn (fun hu=>k33 p23 p30 hu)
   let p32:=fun hu=>k116 hu p31
   let p33:=nn (fun hu=>k19 hu p18 p32)
   let p34:=fun hu=>k234 p33 hu
   let p35:=nn (fun hu=>k67 p34 hu p10)
   let p36:=fun hu=>k191 hu p35
   let p37:=fun hu=>k281 hu p31
   let p38:=nn (fun hu=>k23 hu p36 p37)
   let p39:=fun hu=>k120 p38 hu
   let p40:=fun hu=>k441 hu p36 p23 p28
   let p41:=fun hu=>k232 p29 hu
   let p42:=nn (fun hu=>k80 p40 p41 hu)
   let p43:=fun hu=>k247 hu p42
   let p44:=fun hu=>k408 hu p43 a5 a7
   let p45:=fun hu=>k288 p35 hu
   let p46:=fun hu=>k421 hu p45 a5 p12
   k58 p39 p44 p46
  have k446:c 34 ≠ 2 → c 17 ≠ 0 → c 12 ≠ 2 → c 46 ≠ 1 → c 20 = 2 → c 41 ≠ 0 → c 28 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k414 hu a3 a0 a7
   let p1:=nn (fun hu=>k19 p0 hu a2)
   let p2:=fun hu=>k115 p1 hu
   let p3:=nn (fun hu=>k33 a1 p2 hu)
   let p4:=nn (fun hu=>k413 p3 hu a3 a0 a7)
   let p5:=fun hu=>k112 p1 hu
   let p6:=nn (fun hu=>k76 a5 p5 hu)
   let p7:=fun hu=>k210 p6 hu
   let p8:=fun hu=>k281 hu p3
   let p9:=nn (fun hu=>k432 a4 p7 a6 hu p8)
   k121 p4 p9
  have k447:c 1 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k445 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=nn (fun hu=>k433 hu a0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k185 hu p1
   let p3:=nn (fun hu=>k2 hu p2 a0)
   let p4:=fun hu=>k323 p3 hu
   let p5:=nn (fun hu=>k427 p0 p4 hu a0)
   let p6:=fun hu=>k371 p5 hu
   let p7:=fun hu=>k307 p1 hu
   let p8:=fun hu=>k264 hu a5
   let p9:=nn (fun hu=>k37 hu p7 p8)
   let p10:=fun hu=>k203 p9 hu
   let p11:=fun hu=>k439 hu p6 p10 a2
   let p12:=fun hu=>k219 p1 hu
   let p13:=fun hu=>k436 hu p11 p10 p12
   let p14:=nn (fun hu=>k446 hu p13 p11 p6 p0 p10 p4 a1)
   let p15:=fun hu=>k363 hu a5
   let p16:=nn (fun hu=>k394 p14 hu a1 p15)
   let p17:=fun hu=>k142 hu p16
   let p18:=fun hu=>k192 hu p14
   let p19:=nn (fun hu=>k432 p0 hu p4 p17 p18)
   let p20:=fun hu=>k241 hu p19
   let p21:=nn (fun hu=>k33 p13 hu p20)
   let p22:=fun hu=>k280 hu p21
   let p23:=nn (fun hu=>k23 hu p22 p18)
   let p24:=fun hu=>k338 p23 hu
   let p25:=fun hu=>k139 hu p0
   let p26:=fun hu=>k431 hu p25 p17 p18
   let p27:=fun hu=>k255 p0 hu
   let p28:=nn (fun hu=>k54 p4 hu p27)
   let p29:=fun hu=>k316 p28 hu
   let p30:=nn (fun hu=>k62 p26 p29 hu)
   let p31:=fun hu=>k233 p30 hu
   let p32:=nn (fun hu=>k80 p24 hu p31)
   let p33:=fun hu=>k188 hu p32
   let p34:=fun hu=>k246 hu p32
   let p35:=fun hu=>k120 p23 hu
   let p36:=nn (fun hu=>k58 p35 p17 hu)
   let p37:=fun hu=>k119 hu p36
   let p38:=nn (fun hu=>k53 hu p34 p37)
   let p39:=fun hu=>k248 hu p38
   let p40:=fun hu=>k386 hu
   let p41:=nn (fun hu=>k49 p39 p40 hu)
   let p42:=fun hu=>k310 p41 hu
   let p43:=nn (fun hu=>k75 hu p33 p42)
   let p44:=fun hu=>k377 hu p43
   let p45:=nn (fun hu=>k26 p44 hu p25)
   let p46:=fun hu=>k382 hu
   let p47:=fun hu=>k434 hu p13 p44 p17 p18
   let p48:=nn (fun hu=>k61 p46 hu p47)
   k301 p45 p48
  have k448:c 14 ≠ 0 → c 30 ≠ 1 → c 13 ≠ 2 → c 14 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k382 hu
   let p1:=nn (fun hu=>k26 a0 hu a3)
   let p2:=fun hu=>k301 p1 hu
   let p3:=fun hu=>k434 hu a4 a0 a1 a2
   k61 p0 p2 p3
  have k449:c 17 = 1 → c 40 ≠ 0 → c 32 ≠ 0 → c 30 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k280 hu a0
   let p1:=nn (fun hu=>k23 hu p0 a4)
   let p2:=fun hu=>k338 p1 hu
   let p3:=fun hu=>k257 a0 hu
   let p4:=nn (fun hu=>k62 a2 p3 hu)
   let p5:=fun hu=>k233 p4 hu
   let p6:=nn (fun hu=>k80 p2 hu p5)
   let p7:=fun hu=>k246 hu p6
   let p8:=fun hu=>k120 p1 hu
   let p9:=nn (fun hu=>k58 p8 a3 hu)
   let p10:=fun hu=>k119 hu p9
   let p11:=nn (fun hu=>k53 hu p7 p10)
   let p12:=fun hu=>k248 hu p11
   let p13:=fun hu=>k386 hu
   let p14:=fun hu=>k188 hu p6
   let p15:=nn (fun hu=>k75 a1 p14 hu)
   let p16:=fun hu=>k310 hu p15
   k49 p12 p13 p16
  have k450:c 34 = 2 → c 20 = 2 → c 17 ≠ 0 → c 45 ≠ 1 → c 21 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k394 a0 hu a4 a5)
   let p1:=fun hu=>k142 hu p0
   let p2:=fun hu=>k192 hu a0
   let p3:=fun hu=>k139 hu a1
   let p4:=nn (fun hu=>k448 hu p1 p2 p3 a2)
   let p5:=fun hu=>k377 p4 hu
   let p6:=fun hu=>k431 hu p3 p1 p2
   let p7:=fun hu=>k449 hu p5 p6 p1 p2
   let p8:=nn (fun hu=>k33 a2 p7 hu)
   let p9:=fun hu=>k241 p8 hu
   let p10:=nn (fun hu=>k432 a1 p9 hu p1 p2)
   let p11:=nn (fun hu=>k81 hu a3 p9)
   k149 p10 p11
  have k451:c 20 = 2 → c 12 ≠ 2 → c 41 ≠ 0 → c 46 ≠ 1 → c 45 ≠ 1 → c 21 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k436 hu a1 a2 a4
   let p1:=fun hu=>k450 hu a0 p0 a4 a5 a6
   let p2:=fun hu=>k414 hu a3 p1 a5
   let p3:=nn (fun hu=>k19 p2 hu a1)
   let p4:=fun hu=>k112 p3 hu
   let p5:=nn (fun hu=>k76 a2 p4 hu)
   let p6:=nn (fun hu=>k446 p1 p0 a1 a3 a0 a2 hu a5)
   let p7:=fun hu=>k149 p6 hu
   let p8:=nn (fun hu=>k81 p7 a4 hu)
   k210 p5 p8
  have k452:c 34 ≠ 2 → c 20 ≠ 2 → c 41 ≠ 0 → c 46 ≠ 1 → c 45 ≠ 1 → c 28 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 0 → c 49 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k414 hu a3 a0 a6
   let p1:=fun hu=>k439 hu a3 a2 a7
   let p2:=nn (fun hu=>k19 p0 hu p1)
   let p3:=fun hu=>k112 p2 hu
   let p4:=nn (fun hu=>k76 a2 p3 hu)
   let p5:=fun hu=>k210 p4 hu
   let p6:=nn (fun hu=>k81 hu a4 p5)
   let p7:=fun hu=>k149 hu p6
   let p8:=nn (fun hu=>k54 p7 hu a5)
   let p9:=fun hu=>k254 hu p8
   let p10:=nn (fun hu=>k41 hu p9 a1)
   let p11:=fun hu=>k364 hu p10
   k444 p10 a0 a2 p7 p11 a4 a6 a7 a8 a9 a10 a11
  have k453:c 21 ≠ 0 → c 51 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k447 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k154 p0 hu
   let p2:=nn (fun hu=>k44 a0 hu p1)
   let p3:=fun hu=>k147 p2 hu
   let p4:=fun hu=>k363 hu a4
   let p5:=nn (fun hu=>k396 p0 a0 hu p4)
   let p6:=fun hu=>k307 p5 hu
   let p7:=fun hu=>k264 hu a4
   let p8:=nn (fun hu=>k37 hu p6 p7)
   let p9:=fun hu=>k203 p8 hu
   let p10:=fun hu=>k439 hu p3 p9 a1
   let p11:=fun hu=>k219 p5 hu
   let p12:=fun hu=>k436 hu p10 p9 p11
   let p13:=fun hu=>k451 hu p10 p9 p3 p11 a0 p4
   let p14:=fun hu=>k325 p0 hu
   let p15:=fun hu=>k178 hu a4
   let p16:=nn (fun hu=>k452 hu p13 p9 p3 p11 p14 a0 a1 a2 a3 p15 a5)
   let p17:=nn (fun hu=>k438 p16 p13 p9 hu p11 a0 a1 a2 p4)
   let p18:=fun hu=>k364 p17 hu
   let p19:=nn (fun hu=>k41 p18 hu p13)
   let p20:=fun hu=>k254 p19 hu
   let p21:=nn (fun hu=>k54 hu p20 p14)
   let p22:=fun hu=>k149 p21 hu
   let p23:=nn (fun hu=>k81 p22 p11 hu)
   let p24:=fun hu=>k241 hu p23
   let p25:=nn (fun hu=>k33 p12 hu p24)
   let p26:=fun hu=>k315 p21 hu
   let p27:=nn (fun hu=>k394 p16 hu a0 p4)
   let p28:=fun hu=>k142 hu p27
   let p29:=fun hu=>k192 hu p16
   let p30:=nn (fun hu=>k449 p25 hu p26 p28 p29)
   let p31:=fun hu=>k377 hu p30
   let p32:=fun hu=>k257 p25 hu
   let p33:=nn (fun hu=>k62 p26 p32 hu)
   let p34:=fun hu=>k305 hu p33
   k448 p31 p28 p29 p34 p12
  have k454:c 45 = 0 → c 14 ≠ 2 → c 32 ≠ 1 → c 13 ≠ 1 → c 30 ≠ 2 → c 2 ≠ 1 → c 1 ≠ 0 → c 46 ≠ 0 → c 51 ≠ 2 → c 24 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k149 hu a0
   let p1:=fun hu=>k424 hu a4 a3 a2 p0 a9 a10
   let p2:=fun hu=>k218 hu a0
   let p3:=nn (fun hu=>k4 p2 a5 hu)
   let p4:=fun hu=>k186 hu p3
   let p5:=nn (fun hu=>k2 a6 hu p4)
   let p6:=fun hu=>k161 p5 hu
   let p7:=fun hu=>k427 hu p0 p6 p4
   let p8:=nn (fun hu=>k41 hu p1 p7)
   let p9:=fun hu=>k367 hu p8
   let p10:=fun hu=>k382 hu
   let p11:=fun hu=>k137 hu p8
   let p12:=nn (fun hu=>k26 p11 hu a1)
   let p13:=fun hu=>k301 p12 hu
   let p14:=nn (fun hu=>k61 p10 p13 hu)
   let p15:=fun hu=>k283 hu p14
   let p16:=nn (fun hu=>k17 p9 hu p15)
   let p17:=fun hu=>k364 hu p8
   let p18:=nn (fun hu=>k9 p17 p6 hu)
   let p19:=fun hu=>k372 p18 hu
   let p20:=nn (fun hu=>k85 a7 hu p19)
   let p21:=nn (fun hu=>k410 p20 p17 hu a8)
   k292 p16 p21
  have k455:c 45 = 2 → c 17 ≠ 0 → c 12 ≠ 2 → c 2 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k407 a0 hu a3 a4)
   let p1:=fun hu=>k111 hu p0
   let p2:=fun hu=>k241 hu a0
   let p3:=nn (fun hu=>k33 a1 hu p2)
   let p4:=fun hu=>k115 hu p3
   k19 p1 p4 a2
  have k456:c 34 = 2 → c 30 ≠ 2 → c 2 ≠ 1 → c 37 ≠ 1 → c 1 ≠ 0 → c 46 ≠ 0 → c 51 ≠ 2 → c 24 ≠ 0 → c 19 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=nn (fun hu=>k71 hu a3 p0)
   let p2:=fun hu=>k141 hu p1
   let p3:=nn (fun hu=>k58 p2 hu a1)
   let p4:=fun hu=>k121 hu p3
   let p5:=fun hu=>k192 hu a0
   let p6:=nn (fun hu=>k23 hu p4 p5)
   let p7:=fun hu=>k338 p6 hu
   let p8:=nn (fun hu=>k408 p3 hu a7 a9)
   let p9:=fun hu=>k247 p8 hu
   let p10:=nn (fun hu=>k80 p7 hu p9)
   let p11:=fun hu=>k232 hu p10
   let p12:=fun hu=>k279 p6 hu
   let p13:=nn (fun hu=>k422 p8 hu p7)
   let p14:=fun hu=>k379 hu p13
   let p15:=fun hu=>k454 hu p14 p11 p4 a1 a2 a4 a5 a6 a7 a9
   let p16:=fun hu=>k236 hu a0
   let p17:=fun hu=>k455 hu p12 p16 a2 a8
   let p18:=nn (fun hu=>k81 p15 hu p17)
   let p19:=fun hu=>k240 hu p18
   let p20:=nn (fun hu=>k33 p12 p19 hu)
   let p21:=fun hu=>k258 p20 hu
   let p22:=nn (fun hu=>k62 hu p11 p21)
   let p23:=fun hu=>k315 hu p22
   let p24:=fun hu=>k424 hu a1 p4 p11 p23 a7 a9
   let p25:=fun hu=>k150 hu p18
   let p26:=nn (fun hu=>k54 p23 p25 hu)
   let p27:=fun hu=>k255 hu p26
   let p28:=nn (fun hu=>k41 hu p24 p27)
   let p29:=fun hu=>k364 hu p28
   let p30:=fun hu=>k367 hu p28
   let p31:=fun hu=>k382 hu
   let p32:=fun hu=>k303 hu p22
   let p33:=nn (fun hu=>k26 p32 hu p14)
   let p34:=fun hu=>k301 p33 hu
   let p35:=nn (fun hu=>k61 p31 p34 hu)
   let p36:=fun hu=>k283 hu p35
   let p37:=nn (fun hu=>k17 p30 hu p36)
   let p38:=fun hu=>k292 p37 hu
   let p39:=fun hu=>k410 hu p29 p38 a6
   let p40:=fun hu=>k325 hu p26
   let p41:=nn (fun hu=>k2 a4 hu p40)
   let p42:=fun hu=>k161 p41 hu
   let p43:=nn (fun hu=>k9 p29 p42 hu)
   let p44:=fun hu=>k372 p43 hu
   k85 a5 p39 p44
  have k457:c 17 ≠ 0 → c 45 = 1 → c 13 ≠ 1 → c 34 ≠ 2 → c 30 ≠ 2 → c 1 ≠ 0 → c 46 ≠ 0 → c 51 ≠ 2 → c 24 ≠ 0 → c 49 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k240 hu a1
   let p1:=nn (fun hu=>k33 a0 p0 hu)
   let p2:=fun hu=>k258 p1 hu
   let p3:=fun hu=>k441 hu a2 a0 p2
   let p4:=fun hu=>k281 hu p1
   let p5:=nn (fun hu=>k23 hu a2 p4)
   let p6:=fun hu=>k120 p5 hu
   let p7:=nn (fun hu=>k58 p6 hu a4)
   let p8:=nn (fun hu=>k408 p7 hu a8 a10)
   let p9:=nn (fun hu=>k422 p8 hu p3)
   let p10:=fun hu=>k189 p9 hu
   let p11:=nn (fun hu=>k80 p3 hu p10)
   let p12:=fun hu=>k232 hu p11
   let p13:=nn (fun hu=>k62 hu p12 p2)
   let p14:=fun hu=>k315 hu p13
   let p15:=fun hu=>k424 hu a4 a2 p12 p14 a8 a10
   let p16:=fun hu=>k150 hu a1
   let p17:=nn (fun hu=>k54 p14 p16 hu)
   let p18:=fun hu=>k255 hu p17
   let p19:=nn (fun hu=>k41 hu p15 p18)
   let p20:=fun hu=>k364 hu p19
   let p21:=fun hu=>k367 hu p19
   let p22:=fun hu=>k382 hu
   let p23:=fun hu=>k303 hu p13
   let p24:=fun hu=>k442 a2 a0 hu a3 a8 a9 a10
   let p25:=nn (fun hu=>k26 p23 hu p24)
   let p26:=fun hu=>k301 p25 hu
   let p27:=nn (fun hu=>k61 p22 p26 hu)
   let p28:=fun hu=>k283 hu p27
   let p29:=nn (fun hu=>k17 p21 hu p28)
   let p30:=fun hu=>k292 p29 hu
   let p31:=fun hu=>k410 hu p20 p30 a7
   let p32:=fun hu=>k325 hu p17
   let p33:=nn (fun hu=>k2 a5 hu p32)
   let p34:=fun hu=>k161 p33 hu
   let p35:=nn (fun hu=>k9 p20 p34 hu)
   let p36:=fun hu=>k372 p35 hu
   k85 a6 p31 p36
  have k458:c 45 = 1 → c 12 ≠ 1 → c 13 ≠ 1 → c 34 ≠ 2 → c 30 ≠ 2 → c 1 ≠ 0 → c 46 ≠ 0 → c 51 ≠ 2 → c 24 ≠ 0 → c 49 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k209 hu a0
   let p1:=nn (fun hu=>k457 hu a0 a2 a3 a4 a5 a6 a7 a8 a9 a10)
   let p2:=fun hu=>k114 hu p1
   let p3:=nn (fun hu=>k19 p2 a1 hu)
   let p4:=fun hu=>k113 p3 hu
   let p5:=nn (fun hu=>k76 hu p0 p4)
   let p6:=fun hu=>k284 p5 hu
   let p7:=fun hu=>k183 p3 hu
   let p8:=nn (fun hu=>k85 a6 hu p7)
   let p9:=fun hu=>k199 p8 hu
   k95 p6 p9 a7
  have k459:c 17 = 0 → c 45 ≠ 1 → c 12 ≠ 1 → c 2 ≠ 1 → c 46 ≠ 0 → c 51 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k239 a0 hu
   let p1:=nn (fun hu=>k81 p0 a1 hu)
   let p2:=nn (fun hu=>k407 p1 hu a3 a6)
   let p3:=fun hu=>k284 p2 hu
   let p4:=fun hu=>k114 hu a0
   let p5:=nn (fun hu=>k19 p4 a2 hu)
   let p6:=fun hu=>k183 p5 hu
   let p7:=nn (fun hu=>k85 a4 hu p6)
   let p8:=fun hu=>k199 p7 hu
   k95 p3 p8 a5
  have k460:c 32 = 1 → c 17 ≠ 0 → c 13 ≠ 1 → c 30 ≠ 2 → c 24 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k257 hu a0
   let p1:=nn (fun hu=>k33 a1 p0 hu)
   let p2:=fun hu=>k281 hu p1
   let p3:=nn (fun hu=>k23 hu a2 p2)
   let p4:=fun hu=>k65 a0 hu
   let p5:=fun hu=>k441 hu a2 a1 p4
   let p6:=fun hu=>k232 a0 hu
   let p7:=nn (fun hu=>k80 p5 p6 hu)
   let p8:=fun hu=>k247 hu p7
   let p9:=fun hu=>k408 hu p8 a4 a5
   let p10:=nn (fun hu=>k58 hu p9 a3)
   k120 p3 p10
  have k461:c 52 = 2 → c 53 = 1 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k297 hu a0
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k158 hu p2
   let p4:=fun hu=>k156 hu a1
   let p5:=nn (fun hu=>k12 p3 p4 hu)
   let p6:=fun hu=>k217 p5 hu
   let p7:=fun hu=>k224 hu a1
   let p8:=fun hu=>k400 hu p6 p7 a2
   let p9:=fun hu=>k383 hu
   let p10:=fun hu=>k222 hu a0
   let p11:=nn (fun hu=>k7 hu p9 p10)
   let p12:=fun hu=>k326 p11 hu
   let p13:=nn (fun hu=>k453 hu p8 p6 p12 a2 a3)
   let p14:=fun hu=>k146 p13 hu
   let p15:=fun hu=>k328 p13 hu
   let p16:=fun hu=>k123 hu p13
   let p17:=fun hu=>k363 hu a2
   let p18:=nn (fun hu=>k14 p16 hu p17)
   let p19:=fun hu=>k173 p18 hu
   let p20:=fun hu=>k178 hu a2
   let p21:=fun hu=>k421 hu p19 p12 p20
   let p22:=fun hu=>k194 hu p18
   let p23:=fun hu=>k152 hu p13
   let p24:=fun hu=>k264 hu a2
   let p25:=fun hu=>k456 hu p21 p22 p19 p23 p14 p8 p12 p24 a3
   let p26:=nn (fun hu=>k67 p15 hu p25)
   let p27:=fun hu=>k191 hu p26
   let p28:=fun hu=>k235 hu p26
   let p29:=fun hu=>k458 hu p28 p27 p25 p21 p23 p14 p8 p12 p20 a3
   let p30:=fun hu=>k459 hu p29 p28 p22 p14 p8 p24
   let p31:=fun hu=>k442 p27 p30 hu p25 p12 p20 a3
   let p32:=fun hu=>k460 hu p30 p27 p21 p12 a3
   let p33:=fun hu=>k454 hu p31 p32 p27 p21 p22 p23 p14 p8 p12 a3
   let p34:=nn (fun hu=>k81 p33 p29 hu)
   let p35:=nn (fun hu=>k455 p34 p30 hu p22 p24)
   let p36:=fun hu=>k183 p35 hu
   let p37:=nn (fun hu=>k85 p14 hu p36)
   let p38:=nn (fun hu=>k407 p34 hu p22 p24)
   let p39:=fun hu=>k284 p38 hu
   let p40:=nn (fun hu=>k95 p39 hu p8)
   k199 p37 p40
  have k462:c 46 = 2 → c 1 ≠ 0 → c 5 ≠ 0 → c 17 ≠ 0 → c 45 ≠ 1 → c 2 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k372 hu a0
   let p1:=nn (fun hu=>k9 a2 hu p0)
   let p2:=fun hu=>k161 hu p1
   let p3:=nn (fun hu=>k2 a1 p2 hu)
   let p4:=fun hu=>k183 hu a0
   let p5:=fun hu=>k455 hu a3 p4 a5 a6
   let p6:=nn (fun hu=>k81 hu a4 p5)
   let p7:=fun hu=>k218 hu p6
   let p8:=nn (fun hu=>k4 p7 a5 hu)
   k186 p3 p8
  have k463:c 32 = 2 → c 27 = 0 → c 14 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k26 hu a2 p0)
   let p2:=fun hu=>k377 p1 hu
   let p3:=fun hu=>k245 a1 hu
   let p4:=fun hu=>k233 a0 hu
   let p5:=nn (fun hu=>k80 p3 hu p4)
   let p6:=fun hu=>k188 hu p5
   let p7:=fun hu=>k248 hu a1
   let p8:=fun hu=>k386 hu
   let p9:=nn (fun hu=>k49 p7 p8 hu)
   let p10:=fun hu=>k310 p9 hu
   k75 p2 p6 p10
  have k464:c 21 = 0 → c 5 ≠ 0 → c 46 ≠ 1 → c 17 ≠ 0 → c 45 ≠ 1 → c 2 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k146 a0 hu
   let p1:=fun hu=>k152 hu a0
   let p2:=fun hu=>k462 hu p1 a1 a3 a4 a5 a6
   k85 p0 a2 p2
  have k465:c 17 ≠ 2 → c 12 ≠ 0 → c 1 ≠ 2 → c 14 ≠ 1 → c 46 ≠ 1 → c 51 ≠ 2 → c 17 ≠ 0 → c 2 ≠ 1 → c 27 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k33 a6 hu a0)
   let p1:=fun hu=>k115 hu p0
   let p2:=nn (fun hu=>k19 a1 p1 hu)
   let p3:=nn (fun hu=>k439 p2 a4 hu a5)
   let p4:=fun hu=>k208 p3 hu
   let p5:=fun hu=>k417 hu p4 a0 a7 a2
   let p6:=fun hu=>k257 p0 hu
   let p7:=nn (fun hu=>k62 p5 p6 hu)
   let p8:=fun hu=>k305 hu p7
   let p9:=nn (fun hu=>k26 hu a3 p8)
   let p10:=fun hu=>k377 p9 hu
   let p11:=fun hu=>k463 p7 hu a3
   let p12:=nn (fun hu=>k53 p11 hu a8)
   let p13:=fun hu=>k118 p12 hu
   let p14:=nn (fun hu=>k449 p0 p10 p5 p13 hu)
   let p15:=nn (fun hu=>k58 a9 p13 hu)
   k122 p14 p15
  have k466:c 51 ≠ 2 → c 17 ≠ 0 → c 45 ≠ 1 → c 2 ≠ 1 → c 51 ≠ 0 → c 16 ≠ 2 → c 10 ≠ 1 → c 27 ≠ 2 → c 30 ≠ 0 → c 37 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k95 a4 hu a0)
   let p1:=fun hu=>k199 hu p0
   let p2:=fun hu=>k271 hu p0
   let p3:=nn (fun hu=>k30 hu p2 a5)
   let p4:=fun hu=>k250 hu p3
   let p5:=fun hu=>k264 hu a10
   let p6:=fun hu=>k464 hu p4 p1 a1 a2 a3 p5
   let p7:=fun hu=>k363 hu a10
   let p8:=fun hu=>k394 hu a9 p6 p7
   let p9:=fun hu=>k414 hu p1 p8 p6
   let p10:=fun hu=>k396 hu p6 a3 p7
   let p11:=fun hu=>k382 hu
   let p12:=fun hu=>k291 hu p3
   let p13:=nn (fun hu=>k17 p12 a6 hu)
   let p14:=fun hu=>k283 p13 hu
   let p15:=nn (fun hu=>k61 p11 hu p14)
   let p16:=fun hu=>k301 hu p15
   let p17:=nn (fun hu=>k465 hu p9 p10 p16 p1 a0 a1 a3 a7 a8)
   let p18:=nn (fun hu=>k413 p17 hu p1 p8 p6)
   let p19:=fun hu=>k191 p18 hu
   let p20:=nn (fun hu=>k67 hu p19 p8)
   let p21:=fun hu=>k287 p20 hu
   let p22:=fun hu=>k121 p18 hu
   let p23:=nn (fun hu=>k58 a8 p22 hu)
   let p24:=fun hu=>k143 p23 hu
   k71 p21 a9 p24
  have k467:c 46 = 0 → c 17 = 1 → c 45 = 2 → c 45 ≠ 0 → c 2 ≠ 1 → c 27 ≠ 2 → c 30 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k146 hu a0
   let p1:=fun hu=>k396 hu p0 a4 a7
   let p2:=nn (fun hu=>k392 a2 hu p1 a4)
   let p3:=fun hu=>k370 hu a0
   let p4:=nn (fun hu=>k399 p2 p1 hu p3)
   let p5:=fun hu=>k138 hu p4
   let p6:=fun hu=>k35 a1 hu
   let p7:=fun hu=>k417 hu a3 p6 a4 p1
   let p8:=fun hu=>k257 a1 hu
   let p9:=nn (fun hu=>k62 p7 p8 hu)
   let p10:=fun hu=>k305 hu p9
   let p11:=nn (fun hu=>k26 hu p5 p10)
   let p12:=fun hu=>k377 p11 hu
   let p13:=fun hu=>k463 p9 hu p5
   let p14:=nn (fun hu=>k53 p13 hu a5)
   let p15:=fun hu=>k118 p14 hu
   let p16:=nn (fun hu=>k449 a1 p12 p7 p15 hu)
   let p17:=nn (fun hu=>k58 a6 p15 hu)
   k122 p16 p17
  have k468:c 14 ≠ 1 → c 32 ≠ 0 → c 17 = 1 → c 27 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k257 a2 hu
   let p1:=nn (fun hu=>k62 a1 p0 hu)
   let p2:=fun hu=>k305 hu p1
   let p3:=nn (fun hu=>k26 hu a0 p2)
   let p4:=fun hu=>k377 p3 hu
   let p5:=fun hu=>k463 p1 hu a0
   let p6:=nn (fun hu=>k53 p5 hu a3)
   let p7:=fun hu=>k118 p6 hu
   let p8:=nn (fun hu=>k449 a2 p4 a1 p7 hu)
   let p9:=nn (fun hu=>k58 a4 p7 hu)
   k122 p8 p9
  have k469:c 32 ≠ 0 → c 17 = 1 → c 30 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k382 hu
   let p1:=nn (fun hu=>k468 hu a0 a1 a3 a2)
   let p2:=fun hu=>k301 p1 hu
   let p3:=nn (fun hu=>k61 p0 p2 hu)
   let p4:=fun hu=>k34 hu a1
   let p5:=fun hu=>k27 hu p1
   let p6:=fun hu=>k386 hu
   let p7:=fun hu=>k381 hu
   let p8:=fun hu=>k165 hu p3
   let p9:=nn (fun hu=>k13 hu p7 p8)
   let p10:=fun hu=>k337 p9 hu
   let p11:=fun hu=>k378 p1 hu
   let p12:=nn (fun hu=>k75 p10 p11 hu)
   let p13:=fun hu=>k310 hu p12
   let p14:=nn (fun hu=>k49 hu p6 p13)
   let p15:=fun hu=>k248 p14 hu
   let p16:=nn (fun hu=>k53 p15 hu a3)
   let p17:=fun hu=>k118 p16 hu
   let p18:=nn (fun hu=>k434 p3 p4 p5 p17 hu)
   let p19:=nn (fun hu=>k58 a2 p17 hu)
   k122 p18 p19
  have k470:c 17 ≠ 0 → c 45 ≠ 1 → c 2 ≠ 1 → c 41 ≠ 1 → c 51 ≠ 0 → c 16 ≠ 2 → c 10 ≠ 1 → c 27 ≠ 2 → c 30 ≠ 0 → c 37 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k382 hu
   let p3:=nn (fun hu=>k466 hu a0 a1 a2 a4 a5 a6 a7 a8 a9 a10)
   let p4:=fun hu=>k286 hu p3
   let p5:=nn (fun hu=>k76 hu a3 p4)
   let p6:=fun hu=>k208 p5 hu
   let p7:=nn (fun hu=>k81 p6 a1 hu)
   let p8:=fun hu=>k241 hu p7
   let p9:=nn (fun hu=>k33 a0 hu p8)
   let p10:=nn (fun hu=>k469 hu p9 a8 a7)
   let p11:=fun hu=>k303 hu p10
   let p12:=fun hu=>k363 hu a10
   let p13:=fun hu=>k467 hu p9 p7 p6 a2 a7 a8 p12
   let p14:=fun hu=>k200 hu p3
   let p15:=nn (fun hu=>k85 p13 hu p14)
   let p16:=fun hu=>k371 hu p15
   let p17:=fun hu=>k315 hu p10
   let p18:=nn (fun hu=>k392 p7 p17 hu a2)
   let p19:=fun hu=>k162 p18 hu
   let p20:=nn (fun hu=>k9 hu p16 p19)
   let p21:=fun hu=>k364 p20 hu
   let p22:=fun hu=>k151 hu p7
   let p23:=nn (fun hu=>k54 p17 hu p22)
   let p24:=fun hu=>k254 hu p23
   let p25:=nn (fun hu=>k41 p21 p24 hu)
   let p26:=fun hu=>k139 hu p25
   let p27:=nn (fun hu=>k26 p11 hu p26)
   let p28:=fun hu=>k301 p27 hu
   let p29:=nn (fun hu=>k61 p2 p28 hu)
   let p30:=fun hu=>k165 hu p29
   let p31:=nn (fun hu=>k13 hu p1 p30)
   let p32:=fun hu=>k337 p31 hu
   let p33:=fun hu=>k378 p27 hu
   let p34:=nn (fun hu=>k75 p32 p33 hu)
   let p35:=fun hu=>k310 hu p34
   let p36:=nn (fun hu=>k49 hu p0 p35)
   let p37:=fun hu=>k248 p36 hu
   let p38:=fun hu=>k231 p10 hu
   let p39:=fun hu=>k189 p34 hu
   let p40:=nn (fun hu=>k80 p38 hu p39)
   let p41:=fun hu=>k246 hu p40
   k53 p37 p41 a7
  have k471:c 14 = 1 → c 17 = 0 → c 51 ≠ 0 → c 16 ≠ 2 → c 10 ≠ 1 → c 27 ≠ 2 → c 30 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k382 hu
   let p3:=fun hu=>k301 a0 hu
   let p4:=nn (fun hu=>k61 p2 p3 hu)
   let p5:=fun hu=>k165 hu p4
   let p6:=nn (fun hu=>k13 hu p1 p5)
   let p7:=fun hu=>k337 p6 hu
   let p8:=fun hu=>k378 a0 hu
   let p9:=nn (fun hu=>k75 p7 p8 hu)
   let p10:=fun hu=>k310 hu p9
   let p11:=nn (fun hu=>k49 hu p0 p10)
   let p12:=fun hu=>k248 p11 hu
   let p13:=nn (fun hu=>k53 p12 hu a5)
   let p14:=fun hu=>k118 p13 hu
   let p15:=nn (fun hu=>k58 a6 p14 hu)
   let p16:=fun hu=>k143 p15 hu
   let p17:=nn (fun hu=>k71 hu a7 p16)
   let p18:=fun hu=>k287 hu p17
   let p19:=fun hu=>k279 hu a1
   let p20:=fun hu=>k122 hu p15
   let p21:=nn (fun hu=>k23 p19 hu p20)
   let p22:=fun hu=>k191 p21 hu
   let p23:=fun hu=>k114 hu a1
   let p24:=fun hu=>k283 hu p4
   let p25:=nn (fun hu=>k17 hu a4 p24)
   let p26:=fun hu=>k291 p25 hu
   let p27:=nn (fun hu=>k30 p26 hu a3)
   let p28:=fun hu=>k251 hu p27
   let p29:=fun hu=>k367 p25 hu
   let p30:=fun hu=>k138 a0 hu
   let p31:=nn (fun hu=>k41 p29 p30 hu)
   let p32:=fun hu=>k366 hu p31
   let p33:=nn (fun hu=>k9 hu p28 p32)
   let p34:=fun hu=>k370 p33 hu
   let p35:=fun hu=>k271 p27 hu
   let p36:=nn (fun hu=>k95 a2 p35 hu)
   let p37:=fun hu=>k200 hu p36
   let p38:=nn (fun hu=>k85 p34 hu p37)
   let p39:=fun hu=>k182 hu p38
   let p40:=nn (fun hu=>k19 p23 p39 hu)
   let p41:=fun hu=>k236 p40 hu
   k67 p18 p22 p41
  have k472:c 20 = 0 → c 14 ≠ 1 → c 28 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 a0 hu
   let p1:=nn (fun hu=>k54 p0 hu a2)
   let p2:=fun hu=>k316 p1 hu
   let p3:=fun hu=>k137 hu a0
   let p4:=nn (fun hu=>k26 p3 a1 hu)
   let p5:=fun hu=>k305 p4 hu
   k62 a3 p2 p5
  have k473:c 30 = 2 → c 34 ≠ 2 → c 13 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 a0 hu
   let p1:=nn (fun hu=>k71 hu a3 p0)
   let p2:=fun hu=>k287 hu p1
   let p3:=fun hu=>k122 hu a0
   let p4:=nn (fun hu=>k23 a2 hu p3)
   let p5:=fun hu=>k191 p4 hu
   k67 p2 p5 a1
  have k474:c 30 = 1 → c 14 ≠ 1 → c 13 ≠ 0 → c 32 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k118 hu a0
   let p1:=nn (fun hu=>k53 hu p0 a4)
   let p2:=fun hu=>k463 hu p1 a1
   let p3:=nn (fun hu=>k62 a3 hu p2)
   let p4:=fun hu=>k245 p1 hu
   let p5:=fun hu=>k121 hu a0
   let p6:=nn (fun hu=>k23 a2 p5 hu)
   let p7:=fun hu=>k340 p6 hu
   let p8:=nn (fun hu=>k80 p4 hu p7)
   k232 p3 p8
  have k475:c 45 ≠ 1 → c 2 ≠ 1 → c 41 ≠ 1 → c 51 ≠ 0 → c 16 ≠ 2 → c 10 ≠ 1 → c 27 ≠ 2 → c 30 ≠ 0 → c 37 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k470 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
   let p1:=fun hu=>k471 hu p0 a3 a4 a5 a6 a7 a8
   let p2:=fun hu=>k239 p0 hu
   let p3:=nn (fun hu=>k81 p2 a0 hu)
   let p4:=fun hu=>k151 hu p3
   let p5:=fun hu=>k256 p0 hu
   let p6:=fun hu=>k472 hu p1 p4 p5
   let p7:=fun hu=>k279 hu p0
   let p8:=fun hu=>k474 hu p1 p7 p5 a6
   let p9:=nn (fun hu=>k58 a7 p8 hu)
   let p10:=nn (fun hu=>k473 p9 hu p7 a8)
   let p11:=fun hu=>k363 hu a9
   let p12:=nn (fun hu=>k394 p10 a8 hu p11)
   let p13:=fun hu=>k146 p12 hu
   let p14:=fun hu=>k114 hu p0
   let p15:=fun hu=>k236 hu p10
   let p16:=nn (fun hu=>k19 p14 hu p15)
   let p17:=fun hu=>k182 p16 hu
   let p18:=nn (fun hu=>k85 p13 p17 hu)
   let p19:=fun hu=>k200 p18 hu
   let p20:=nn (fun hu=>k95 a3 hu p19)
   let p21:=fun hu=>k271 hu p20
   let p22:=nn (fun hu=>k30 hu p21 a4)
   let p23:=fun hu=>k250 hu p22
   let p24:=fun hu=>k372 hu p18
   let p25:=nn (fun hu=>k9 p23 hu p24)
   let p26:=fun hu=>k365 p25 hu
   let p27:=fun hu=>k291 hu p22
   let p28:=nn (fun hu=>k17 p27 a5 hu)
   let p29:=fun hu=>k369 p28 hu
   k41 p6 p26 p29
  have k476:c 17 = 0 → c 51 ≠ 0 → c 16 ≠ 2 → c 10 ≠ 1 → c 27 ≠ 2 → c 30 ≠ 0 → c 37 ≠ 1 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k471 hu a0 a1 a2 a3 a4 a5 a6
   let p1:=fun hu=>k279 hu a0
   let p2:=fun hu=>k256 a0 hu
   let p3:=fun hu=>k474 hu p0 p1 p2 a4
   let p4:=nn (fun hu=>k58 a5 p3 hu)
   let p5:=nn (fun hu=>k473 p4 hu p1 a6)
   let p6:=nn (fun hu=>k394 p5 a6 hu a7)
   let p7:=fun hu=>k146 p6 hu
   let p8:=fun hu=>k114 hu a0
   let p9:=fun hu=>k236 hu p5
   let p10:=nn (fun hu=>k19 p8 hu p9)
   let p11:=fun hu=>k182 p10 hu
   let p12:=nn (fun hu=>k85 p7 p11 hu)
   let p13:=fun hu=>k200 p12 hu
   let p14:=nn (fun hu=>k95 a1 hu p13)
   let p15:=fun hu=>k271 hu p14
   let p16:=nn (fun hu=>k30 hu p15 a2)
   let p17:=fun hu=>k250 hu p16
   let p18:=fun hu=>k372 hu p12
   let p19:=nn (fun hu=>k9 p17 hu p18)
   let p20:=fun hu=>k365 p19 hu
   let p21:=fun hu=>k291 hu p16
   let p22:=nn (fun hu=>k17 p21 a3 hu)
   let p23:=fun hu=>k369 p22 hu
   let p24:=nn (fun hu=>k41 hu p20 p23)
   let p25:=fun hu=>k152 hu p6
   let p26:=fun hu=>k161 hu p19
   let p27:=nn (fun hu=>k2 p25 p26 hu)
   let p28:=fun hu=>k325 p27 hu
   k472 p24 p0 p28 p2
  have k477:c 51 = 2 → c 46 ≠ 0 → c 12 ≠ 2 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k286 hu a0
   let p1:=nn (fun hu=>k76 hu a3 p0)
   let p2:=fun hu=>k111 hu p1
   let p3:=fun hu=>k200 hu a0
   let p4:=nn (fun hu=>k85 a1 hu p3)
   let p5:=fun hu=>k182 hu p4
   k19 p2 p5 a2
  have k478:c 21 = 0 → c 12 ≠ 2 → c 28 ≠ 1 → c 41 ≠ 1 → c 51 ≠ 0 → c 16 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k146 a0 hu
   let p1:=fun hu=>k477 hu p0 a1 a3
   let p2:=nn (fun hu=>k95 a4 hu p1)
   let p3:=fun hu=>k271 hu p2
   let p4:=nn (fun hu=>k30 hu p3 a5)
   let p5:=fun hu=>k250 hu p4
   let p6:=fun hu=>k199 hu p2
   let p7:=nn (fun hu=>k85 p0 p6 hu)
   let p8:=fun hu=>k372 hu p7
   let p9:=nn (fun hu=>k9 p5 hu p8)
   let p10:=fun hu=>k365 p9 hu
   let p11:=fun hu=>k291 hu p4
   let p12:=nn (fun hu=>k17 p11 a6 hu)
   let p13:=fun hu=>k369 p12 hu
   let p14:=nn (fun hu=>k41 hu p10 p13)
   let p15:=fun hu=>k253 p14 hu
   let p16:=fun hu=>k152 hu a0
   let p17:=fun hu=>k161 hu p9
   let p18:=nn (fun hu=>k2 p16 p17 hu)
   let p19:=fun hu=>k325 p18 hu
   k54 p15 a2 p19
  have k479:c 46 = 1 → c 12 ≠ 2 → c 41 ≠ 1 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=fun hu=>k86 hu a0
   let p2:=fun hu=>k477 hu p1 a1 a2
   k95 a3 p0 p2
  have k480:c 53 = 1 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k299 hu a0
   let p1:=fun hu=>k461 hu a0 a1 a2
   let p2:=nn (fun hu=>k97 hu p0 p1)
   let p3:=fun hu=>k355 hu p2
   let p4:=fun hu=>k178 hu a1
   let p5:=nn (fun hu=>k91 p3 hu p4)
   let p6:=fun hu=>k351 hu p5
   let p7:=fun hu=>k221 hu p2
   let p8:=fun hu=>k383 hu
   let p9:=nn (fun hu=>k7 p7 p8 hu)
   let p10:=fun hu=>k327 p9 hu
   let p11:=nn (fun hu=>k48 hu p6 p10)
   let p12:=fun hu=>k276 p11 hu
   let p13:=fun hu=>k224 hu a0
   let p14:=fun hu=>k156 hu a0
   let p15:=fun hu=>k296 hu p2
   let p16:=fun hu=>k388 hu
   let p17:=nn (fun hu=>k36 p15 p16 hu)
   let p18:=fun hu=>k159 hu p17
   let p19:=nn (fun hu=>k12 hu p14 p18)
   let p20:=fun hu=>k215 p19 hu
   let p21:=fun hu=>k384 hu
   let p22:=fun hu=>k107 p19 hu
   let p23:=fun hu=>k380 hu
   let p24:=nn (fun hu=>k66 p22 p23 hu)
   let p25:=fun hu=>k187 hu p24
   let p26:=nn (fun hu=>k8 p21 hu p25)
   let p27:=fun hu=>k321 p26 hu
   let p28:=nn (fun hu=>k50 p20 p27 hu)
   let p29:=fun hu=>k110 hu p28
   let p30:=nn (fun hu=>k18 hu p13 p29)
   let p31:=fun hu=>k273 p30 hu
   let p32:=fun hu=>k349 hu p28
   let p33:=fun hu=>k144 p26 hu
   let p34:=fun hu=>k196 p11 hu
   let p35:=nn (fun hu=>k73 p34 a2 hu)
   let p36:=fun hu=>k106 hu p35
   let p37:=fun hu=>k260 hu p5
   let p38:=fun hu=>k363 hu a1
   let p39:=fun hu=>k476 hu p31 p32 p33 p36 p12 p37 p38
   let p40:=fun hu=>k169 p30 hu
   let p41:=fun hu=>k264 hu a1
   let p42:=nn (fun hu=>k37 p40 hu p41)
   let p43:=fun hu=>k307 hu p42
   let p44:=fun hu=>k204 p42 hu
   let p45:=nn (fun hu=>k475 hu p43 p44 p31 p32 p33 p36 p12 p37 a1)
   let p46:=fun hu=>k240 hu p45
   let p47:=nn (fun hu=>k33 p39 p46 hu)
   let p48:=fun hu=>k116 hu p47
   let p49:=fun hu=>k479 hu p48 p44 p31
   let p50:=fun hu=>k150 hu p45
   let p51:=fun hu=>k478 hu p48 p50 p44 p31 p32 p33
   let p52:=fun hu=>k394 hu p37 p51 p38
   let p53:=nn (fun hu=>k413 p47 hu p49 p52 p51)
   let p54:=fun hu=>k121 p53 hu
   let p55:=fun hu=>k24 hu p53
   let p56:=fun hu=>k473 hu p52 p55 p37
   k58 p12 p54 p56
  have k481:c 24 = 0 → c 52 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k350 a0 hu
   let p1:=nn (fun hu=>k91 p0 hu a2)
   let p2:=fun hu=>k356 p1 hu
   let p3:=fun hu=>k326 hu a0
   let p4:=fun hu=>k383 hu
   let p5:=nn (fun hu=>k7 p3 p4 hu)
   let p6:=fun hu=>k222 p5 hu
   k97 a1 p2 p6
  have k482:c 17 = 2 → c 32 ≠ 1 → c 30 ≠ 2 → c 13 ≠ 1 → c 14 ≠ 2 → c 1 ≠ 2 → c 45 ≠ 1 → c 10 ≠ 1 → c 5 ≠ 1 → c 24 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=nn (fun hu=>k81 hu a6 p0)
   let p2:=fun hu=>k149 hu p1
   let p3:=fun hu=>k424 hu a2 a3 a1 p2 a9 a10
   let p4:=fun hu=>k427 hu p2 a8 a5
   let p5:=nn (fun hu=>k41 hu p3 p4)
   let p6:=fun hu=>k367 hu p5
   let p7:=nn (fun hu=>k17 p6 a7 hu)
   let p8:=fun hu=>k382 hu
   let p9:=fun hu=>k258 a0 hu
   let p10:=nn (fun hu=>k62 hu a1 p9)
   let p11:=fun hu=>k303 hu p10
   let p12:=nn (fun hu=>k26 p11 hu a4)
   let p13:=fun hu=>k301 p12 hu
   let p14:=nn (fun hu=>k61 p8 p13 hu)
   k283 p7 p14
  have k483:c 26 ≠ 2 → c 21 ≠ 0 → c 12 ≠ 2 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k480 hu a3 a4
   let p2:=fun hu=>k168 hu a3
   let p3:=nn (fun hu=>k99 hu p1 p2)
   let p4:=fun hu=>k298 hu p3
   let p5:=fun hu=>k178 hu a3
   let p6:=fun hu=>k481 hu p4 p5
   let p7:=nn (fun hu=>k453 a1 hu a0 p6 a3 a4)
   let p8:=nn (fun hu=>k400 p7 a0 hu a3)
   let p9:=fun hu=>k170 p8 hu
   let p10:=fun hu=>k264 hu a3
   let p11:=nn (fun hu=>k37 hu p9 p10)
   let p12:=fun hu=>k203 p11 hu
   let p13:=fun hu=>k286 hu p7
   let p14:=nn (fun hu=>k76 p12 hu p13)
   let p15:=fun hu=>k112 hu p14
   let p16:=nn (fun hu=>k19 hu p15 a2)
   let p17:=fun hu=>k234 p16 hu
   let p18:=fun hu=>k181 p16 hu
   let p19:=fun hu=>k200 hu p7
   let p20:=nn (fun hu=>k85 p18 hu p19)
   let p21:=fun hu=>k147 hu p20
   let p22:=nn (fun hu=>k44 a1 p21 hu)
   let p23:=fun hu=>k330 p22 hu
   let p24:=nn (fun hu=>k67 p17 hu p23)
   let p25:=fun hu=>k288 p24 hu
   let p26:=fun hu=>k421 hu p25 p6 p5
   let p27:=fun hu=>k191 hu p24
   let p28:=fun hu=>k209 p14 hu
   let p29:=fun hu=>k436 hu a2 p12 p28
   let p30:=fun hu=>k460 hu p29 p27 p26 p6 a4
   let p31:=fun hu=>k443 p29 p15 hu p23 p6 p5 a4
   let p32:=fun hu=>k154 hu p22
   let p33:=fun hu=>k109 p8 hu
   let p34:=nn (fun hu=>k50 hu p33 a0)
   let p35:=fun hu=>k347 hu p34
   let p36:=fun hu=>k272 hu p7
   let p37:=nn (fun hu=>k30 p35 hu p36)
   let p38:=fun hu=>k292 hu p37
   let p39:=fun hu=>k251 hu p37
   let p40:=fun hu=>k482 hu p30 p26 p27 p31 p32 p28 p38 p39 p6 a4
   let p41:=nn (fun hu=>k33 p29 hu p40)
   let p42:=nn (fun hu=>k428 p41 p26 p27 p39 hu p38 p32 p6 a4)
   let p43:=nn (fun hu=>k455 p42 p29 a2 hu p10)
   let p44:=fun hu=>k185 hu p43
   let p45:=nn (fun hu=>k2 hu p44 p32)
   let p46:=fun hu=>k323 p45 hu
   let p47:=fun hu=>k424 hu p26 p27 p30 p46 p6 a4
   let p48:=fun hu=>k427 hu p46 p39 p32
   let p49:=nn (fun hu=>k41 hu p47 p48)
   let p50:=fun hu=>k137 hu p49
   let p51:=nn (fun hu=>k26 p50 hu p31)
   let p52:=fun hu=>k301 p51 hu
   let p53:=fun hu=>k367 hu p49
   let p54:=nn (fun hu=>k17 p53 p38 hu)
   let p55:=fun hu=>k283 p54 hu
   k61 p0 p52 p55
  have k484:c 21 ≠ 0 → c 12 ≠ 2 → c 51 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k480 hu a3 a4
   let p2:=fun hu=>k168 hu a3
   let p3:=nn (fun hu=>k99 hu p1 p2)
   let p4:=fun hu=>k223 hu p3
   let p5:=nn (fun hu=>k483 hu a0 a1 a3 a4)
   let p6:=fun hu=>k110 hu p5
   let p7:=nn (fun hu=>k18 p4 hu p6)
   let p8:=fun hu=>k170 p7 hu
   let p9:=fun hu=>k264 hu a3
   let p10:=nn (fun hu=>k37 hu p8 p9)
   let p11:=fun hu=>k203 p10 hu
   let p12:=fun hu=>k274 p7 hu
   let p13:=nn (fun hu=>k95 a2 p12 hu)
   let p14:=fun hu=>k286 hu p13
   let p15:=nn (fun hu=>k76 p11 hu p14)
   let p16:=fun hu=>k112 hu p15
   let p17:=nn (fun hu=>k19 hu p16 a1)
   let p18:=fun hu=>k234 p17 hu
   let p19:=fun hu=>k181 p17 hu
   let p20:=fun hu=>k200 hu p13
   let p21:=nn (fun hu=>k85 p19 hu p20)
   let p22:=fun hu=>k147 hu p21
   let p23:=nn (fun hu=>k44 a0 p22 hu)
   let p24:=fun hu=>k330 p23 hu
   let p25:=nn (fun hu=>k67 p18 hu p24)
   let p26:=fun hu=>k288 p25 hu
   let p27:=fun hu=>k298 hu p3
   let p28:=fun hu=>k178 hu a3
   let p29:=fun hu=>k481 hu p27 p28
   let p30:=fun hu=>k421 hu p26 p29 p28
   let p31:=fun hu=>k191 hu p25
   let p32:=fun hu=>k209 p15 hu
   let p33:=fun hu=>k436 hu a1 p11 p32
   let p34:=fun hu=>k460 hu p33 p31 p30 p29 a4
   let p35:=fun hu=>k443 p33 p16 hu p24 p29 p28 a4
   let p36:=fun hu=>k154 hu p23
   let p37:=fun hu=>k384 hu
   let p38:=fun hu=>k322 hu p5
   let p39:=nn (fun hu=>k8 p37 hu p38)
   let p40:=fun hu=>k144 p39 hu
   let p41:=fun hu=>k371 hu p21
   let p42:=fun hu=>k482 hu p34 p30 p31 p35 p36 p32 p40 p41 p29 a4
   let p43:=nn (fun hu=>k33 p33 hu p42)
   let p44:=nn (fun hu=>k428 p43 p30 p31 p41 hu p40 p36 p29 a4)
   let p45:=nn (fun hu=>k455 p44 p33 a1 hu p9)
   let p46:=fun hu=>k185 hu p45
   let p47:=nn (fun hu=>k2 hu p46 p36)
   let p48:=fun hu=>k323 p47 hu
   let p49:=fun hu=>k424 hu p30 p31 p34 p48 p29 a4
   let p50:=fun hu=>k427 hu p48 p41 p36
   let p51:=nn (fun hu=>k41 hu p49 p50)
   let p52:=fun hu=>k137 hu p51
   let p53:=nn (fun hu=>k26 p52 hu p35)
   let p54:=fun hu=>k301 p53 hu
   let p55:=fun hu=>k367 hu p51
   let p56:=nn (fun hu=>k17 p55 p40 hu)
   let p57:=fun hu=>k283 p56 hu
   k61 p0 p54 p57
  have k485:c 10 = 1 → c 26 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=nn (fun hu=>k30 hu p0 a2)
   let p2:=fun hu=>k347 p1 hu
   let p3:=fun hu=>k384 hu
   let p4:=fun hu=>k144 hu a0
   let p5:=nn (fun hu=>k8 p3 p4 hu)
   let p6:=fun hu=>k322 p5 hu
   k50 p2 a1 p6
  have k486:c 13 ≠ 1 → c 10 ≠ 1 → c 32 ≠ 2 → c 5 ≠ 1 → c 1 ≠ 2 → c 17 ≠ 0 → c 45 ≠ 2 → c 45 ≠ 1 → c 30 ≠ 2 → c 24 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k428 hu a8 a0 a3 a6 a1 a4 a9 a10
   let p1:=nn (fun hu=>k33 a5 p0 hu)
   let p2:=fun hu=>k281 hu p1
   let p3:=nn (fun hu=>k23 hu a0 p2)
   let p4:=fun hu=>k120 p3 hu
   let p5:=nn (fun hu=>k58 p4 hu a8)
   let p6:=fun hu=>k460 hu a5 a0 a8 a9 a10
   let p7:=nn (fun hu=>k482 p1 p6 a8 a0 hu a4 a7 a1 a3 a9 a10)
   let p8:=fun hu=>k379 p7 hu
   let p9:=fun hu=>k441 hu a0 a5 a2
   let p10:=fun hu=>k422 hu p8 p9
   k408 p5 p10 a9 a10
  have k487:c 13 = 1 → c 30 ≠ 2 → c 37 ≠ 1 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=nn (fun hu=>k58 hu p0 a1)
   let p2:=fun hu=>k141 p1 hu
   let p3:=fun hu=>k191 a0 hu
   let p4:=nn (fun hu=>k67 a3 p3 hu)
   let p5:=fun hu=>k289 p4 hu
   k71 p2 a2 p5
  have k488:c 45 ≠ 1 → c 45 ≠ 2 → c 28 ≠ 1 → c 1 ≠ 2 → c 5 ≠ 1 → c 10 ≠ 1 → c 13 ≠ 1 → c 30 ≠ 2 → c 24 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k81 hu a0 a1)
   let p1:=fun hu=>k239 hu p0
   let p2:=fun hu=>k428 hu a7 a6 a4 a1 a5 a3 a8 a9
   let p3:=nn (fun hu=>k33 p1 p2 hu)
   let p4:=nn (fun hu=>k486 a6 a5 hu a4 a3 p1 a1 a0 a7 a8 a9)
   k258 p3 p4
  have k489:c 45 = 1 → c 2 ≠ 1 → c 37 ≠ 1 → c 34 ≠ 0 → c 1 ≠ 0 → c 46 ≠ 0 → c 12 ≠ 2 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k480 hu a7 a8
   let p1:=fun hu=>k168 hu a7
   let p2:=nn (fun hu=>k99 hu p0 p1)
   let p3:=fun hu=>k298 hu p2
   let p4:=fun hu=>k178 hu a7
   let p5:=fun hu=>k481 hu p3 p4
   let p6:=fun hu=>k421 hu a2 p5 p4
   let p7:=fun hu=>k209 hu a0
   let p8:=fun hu=>k477 hu a5 a6 p7
   let p9:=fun hu=>k264 hu a7
   let p10:=fun hu=>k456 hu p6 a1 a2 a4 a5 p8 p5 p9 a8
   let p11:=nn (fun hu=>k67 a3 hu p10)
   let p12:=fun hu=>k235 hu p11
   let p13:=fun hu=>k487 hu p6 a2 a3
   k458 a0 p12 p13 p10 p6 a4 a5 p8 p5 p4 a8
  have k490:c 41 = 0 → c 2 ≠ 1 → c 37 ≠ 1 → c 34 ≠ 0 → c 1 ≠ 0 → c 46 ≠ 0 → c 12 ≠ 2 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k111 hu a0
   let p1:=nn (fun hu=>k19 p0 hu a6)
   let p2:=fun hu=>k235 p1 hu
   let p3:=nn (fun hu=>k67 a3 p2 hu)
   let p4:=fun hu=>k480 hu a7 a8
   let p5:=fun hu=>k168 hu a7
   let p6:=nn (fun hu=>k99 hu p4 p5)
   let p7:=fun hu=>k298 hu p6
   let p8:=fun hu=>k178 hu a7
   let p9:=fun hu=>k481 hu p7 p8
   let p10:=fun hu=>k421 hu a2 p9 p8
   let p11:=fun hu=>k77 a0 hu
   let p12:=fun hu=>k477 hu a5 a6 p11
   let p13:=fun hu=>k264 hu a7
   k456 p3 p10 a1 a2 a4 a5 p12 p9 p13 a8
  have k491:c 12 ≠ 2 → c 51 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k484 hu a0 a1 a2 a3)
   let p1:=fun hu=>k123 hu p0
   let p2:=fun hu=>k363 hu a2
   let p3:=nn (fun hu=>k14 p1 hu p2)
   let p4:=fun hu=>k173 p3 hu
   let p5:=fun hu=>k480 hu a2 a3
   let p6:=fun hu=>k168 hu a2
   let p7:=nn (fun hu=>k99 hu p5 p6)
   let p8:=fun hu=>k298 hu p7
   let p9:=fun hu=>k178 hu a2
   let p10:=fun hu=>k481 hu p8 p9
   let p11:=fun hu=>k421 hu p4 p10 p9
   let p12:=fun hu=>k328 p0 hu
   let p13:=fun hu=>k487 hu p11 p4 p12
   let p14:=fun hu=>k194 hu p3
   let p15:=fun hu=>k152 hu p0
   let p16:=fun hu=>k146 p0 hu
   let p17:=fun hu=>k490 hu p14 p4 p12 p15 p16 a0 a2 a3
   let p18:=fun hu=>k489 hu p14 p4 p12 p15 p16 a0 a2 a3
   let p19:=fun hu=>k436 hu a0 p17 p18
   let p20:=fun hu=>k460 hu p19 p13 p11 p10 a3
   let p21:=fun hu=>k264 hu a2
   let p22:=fun hu=>k407 hu p17 p14 p21
   let p23:=nn (fun hu=>k81 hu p18 p22)
   let p24:=fun hu=>k149 hu p23
   let p25:=fun hu=>k424 hu p11 p13 p20 p24 p10 a3
   let p26:=fun hu=>k218 hu p23
   let p27:=nn (fun hu=>k4 p26 p14 hu)
   let p28:=fun hu=>k186 hu p27
   let p29:=nn (fun hu=>k2 p15 hu p28)
   let p30:=fun hu=>k161 p29 hu
   let p31:=fun hu=>k427 hu p24 p30 p28
   let p32:=nn (fun hu=>k41 hu p25 p31)
   let p33:=fun hu=>k364 hu p32
   let p34:=nn (fun hu=>k464 p0 p33 hu p19 p18 p14 p21)
   let p35:=fun hu=>k324 p29 hu
   let p36:=nn (fun hu=>k488 p18 p22 p35 p28 p30 hu p13 p11 p10 a3)
   let p37:=fun hu=>k292 p36 hu
   let p38:=nn (fun hu=>k410 p34 p33 p37 hu)
   let p39:=fun hu=>k384 hu
   let p40:=fun hu=>k144 hu p36
   let p41:=nn (fun hu=>k8 p39 p40 hu)
   let p42:=fun hu=>k322 p41 hu
   let p43:=nn (fun hu=>k9 p33 p30 hu)
   let p44:=fun hu=>k252 p43 hu
   let p45:=nn (fun hu=>k485 p36 hu p44)
   let p46:=fun hu=>k109 hu p45
   k400 p38 p42 p46 a2
  have k492:c 21 = 0 → c 13 ≠ 1 → c 45 ≠ 2 → c 30 ≠ 2 → c 51 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k146 a0 hu
   let p1:=nn (fun hu=>k491 hu a4 a5 a6)
   let p2:=fun hu=>k183 p1 hu
   let p3:=nn (fun hu=>k85 p0 hu p2)
   let p4:=fun hu=>k371 hu p3
   let p5:=fun hu=>k480 hu a5 a6
   let p6:=fun hu=>k168 hu a5
   let p7:=nn (fun hu=>k99 hu p5 p6)
   let p8:=fun hu=>k223 hu p7
   let p9:=fun hu=>k199 p3 hu
   let p10:=nn (fun hu=>k95 a4 p9 hu)
   let p11:=fun hu=>k275 hu p10
   let p12:=nn (fun hu=>k18 p8 hu p11)
   let p13:=fun hu=>k109 p12 hu
   let p14:=fun hu=>k272 hu p10
   let p15:=fun hu=>k485 hu p13 p14
   let p16:=fun hu=>k170 p12 hu
   let p17:=fun hu=>k264 hu a5
   let p18:=nn (fun hu=>k37 hu p16 p17)
   let p19:=fun hu=>k306 hu p18
   let p20:=fun hu=>k123 hu a0
   let p21:=fun hu=>k363 hu a5
   let p22:=nn (fun hu=>k14 p20 hu p21)
   let p23:=fun hu=>k194 hu p22
   let p24:=nn (fun hu=>k4 p19 p23 hu)
   let p25:=fun hu=>k186 hu p24
   let p26:=fun hu=>k298 hu p7
   let p27:=fun hu=>k178 hu a5
   let p28:=fun hu=>k481 hu p26 p27
   let p29:=fun hu=>k428 hu a3 a1 p4 a2 p15 p25 p28 a6
   let p30:=fun hu=>k116 p1 hu
   let p31:=nn (fun hu=>k33 hu p29 p30)
   let p32:=fun hu=>k203 p18 hu
   let p33:=fun hu=>k113 p1 hu
   let p34:=nn (fun hu=>k76 p32 hu p33)
   let p35:=fun hu=>k209 p34 hu
   let p36:=nn (fun hu=>k81 hu p35 a2)
   k239 p31 p36
  have k493:c 51 = 2 → c 1 ≠ 2 → c 13 ≠ 1 → c 45 ≠ 2 → c 30 ≠ 2 → c 12 = 2 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k480 hu a6 a7
   let p1:=fun hu=>k168 hu a6
   let p2:=nn (fun hu=>k99 hu p0 p1)
   let p3:=fun hu=>k223 hu p2
   let p4:=fun hu=>k275 hu a0
   let p5:=nn (fun hu=>k18 p3 hu p4)
   let p6:=fun hu=>k170 p5 hu
   let p7:=fun hu=>k264 hu a6
   let p8:=nn (fun hu=>k37 hu p6 p7)
   let p9:=fun hu=>k203 p8 hu
   let p10:=fun hu=>k113 a5 hu
   let p11:=nn (fun hu=>k76 p9 hu p10)
   let p12:=fun hu=>k209 p11 hu
   let p13:=nn (fun hu=>k81 hu p12 a3)
   let p14:=fun hu=>k239 hu p13
   let p15:=fun hu=>k298 hu p2
   let p16:=fun hu=>k178 hu a6
   let p17:=fun hu=>k481 hu p15 p16
   let p18:=fun hu=>k460 hu p14 a2 a4 p17 a7
   let p19:=fun hu=>k149 hu p13
   let p20:=fun hu=>k424 hu a4 a2 p18 p19 p17 a7
   let p21:=fun hu=>k116 a5 hu
   let p22:=nn (fun hu=>k33 p14 hu p21)
   let p23:=fun hu=>k109 p5 hu
   let p24:=fun hu=>k272 hu a0
   let p25:=fun hu=>k485 hu p23 p24
   let p26:=nn (fun hu=>k428 p22 a4 a2 hu a3 p25 a1 p17 a7)
   let p27:=fun hu=>k251 p26 hu
   let p28:=nn (fun hu=>k30 hu p27 p24)
   let p29:=fun hu=>k291 hu p28
   let p30:=nn (fun hu=>k17 p29 p25 hu)
   let p31:=fun hu=>k369 p30 hu
   let p32:=nn (fun hu=>k41 hu p20 p31)
   let p33:=fun hu=>k137 hu p32
   let p34:=fun hu=>k382 hu
   let p35:=fun hu=>k283 p30 hu
   let p36:=nn (fun hu=>k61 p34 hu p35)
   let p37:=fun hu=>k301 hu p36
   let p38:=fun hu=>k236 a5 hu
   let p39:=fun hu=>k442 a2 p14 hu p38 p17 p16 a7
   k26 p33 p37 p39
  have k494:c 34 ≠ 0 → c 37 ≠ 1 → c 45 ≠ 2 → c 30 ≠ 2 → c 51 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k480 hu a5 a6
   let p1:=fun hu=>k168 hu a5
   let p2:=nn (fun hu=>k99 hu p0 p1)
   let p3:=fun hu=>k223 hu p2
   let p4:=fun hu=>k487 hu a3 a1 a0
   let p5:=fun hu=>k492 hu p4 a2 a3 a4 a5 a6
   let p6:=nn (fun hu=>k491 hu a4 a5 a6)
   let p7:=fun hu=>k236 p6 hu
   let p8:=nn (fun hu=>k67 a0 hu p7)
   let p9:=fun hu=>k329 hu p8
   let p10:=nn (fun hu=>k44 p5 p9 hu)
   let p11:=fun hu=>k154 hu p10
   let p12:=fun hu=>k493 hu p11 p4 a2 a3 p6 a5 a6
   let p13:=nn (fun hu=>k95 a4 hu p12)
   let p14:=fun hu=>k274 hu p13
   let p15:=nn (fun hu=>k18 p3 p14 hu)
   let p16:=fun hu=>k298 hu p2
   let p17:=fun hu=>k178 hu a5
   let p18:=fun hu=>k481 hu p16 p17
   let p19:=nn (fun hu=>k453 p5 p12 hu p18 a5 a6)
   k110 p15 p19
  have k495:c 51 ≠ 2 → c 21 ≠ 0 → c 51 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k480 hu a3 a4
   let p1:=fun hu=>k168 hu a3
   let p2:=nn (fun hu=>k99 hu p0 p1)
   let p3:=fun hu=>k223 hu p2
   let p4:=nn (fun hu=>k95 a2 hu a0)
   let p5:=fun hu=>k274 hu p4
   let p6:=nn (fun hu=>k18 p3 p5 hu)
   let p7:=fun hu=>k110 p6 hu
   let p8:=fun hu=>k298 hu p2
   let p9:=fun hu=>k178 hu a3
   let p10:=fun hu=>k481 hu p8 p9
   k453 a1 a0 p7 p10 a3 a4
  have k496:c 21 ≠ 0 → c 45 ≠ 2 → c 30 ≠ 2 → c 51 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k480 hu a4 a5
   let p1:=fun hu=>k168 hu a4
   let p2:=nn (fun hu=>k99 hu p0 p1)
   let p3:=fun hu=>k223 hu p2
   let p4:=nn (fun hu=>k495 hu a0 a3 a4 a5)
   let p5:=fun hu=>k275 hu p4
   let p6:=nn (fun hu=>k18 p3 hu p5)
   let p7:=fun hu=>k170 p6 hu
   let p8:=fun hu=>k264 hu a4
   let p9:=nn (fun hu=>k37 hu p7 p8)
   let p10:=fun hu=>k203 p9 hu
   let p11:=nn (fun hu=>k491 hu a3 a4 a5)
   let p12:=fun hu=>k113 p11 hu
   let p13:=nn (fun hu=>k76 p10 hu p12)
   let p14:=fun hu=>k209 p13 hu
   let p15:=nn (fun hu=>k81 hu p14 a1)
   let p16:=fun hu=>k239 hu p15
   let p17:=fun hu=>k116 p11 hu
   let p18:=nn (fun hu=>k33 p16 hu p17)
   let p19:=fun hu=>k280 hu p18
   let p20:=fun hu=>k257 p18 hu
   let p21:=fun hu=>k149 hu p15
   let p22:=fun hu=>k298 hu p2
   let p23:=fun hu=>k178 hu a4
   let p24:=fun hu=>k481 hu p22 p23
   let p25:=fun hu=>k424 hu a2 p19 p20 p21 p24 a5
   let p26:=nn (fun hu=>k493 p4 hu p19 a1 a2 p11 a4 a5)
   let p27:=fun hu=>k154 p26 hu
   let p28:=nn (fun hu=>k44 a0 hu p27)
   let p29:=fun hu=>k147 p28 hu
   let p30:=fun hu=>k183 p11 hu
   let p31:=nn (fun hu=>k85 hu p29 p30)
   let p32:=fun hu=>k370 hu p31
   let p33:=fun hu=>k162 p26 hu
   let p34:=nn (fun hu=>k9 p32 hu p33)
   let p35:=fun hu=>k251 p34 hu
   let p36:=fun hu=>k272 hu p4
   let p37:=nn (fun hu=>k30 hu p35 p36)
   let p38:=fun hu=>k291 hu p37
   let p39:=fun hu=>k109 p6 hu
   let p40:=fun hu=>k485 hu p39 p36
   let p41:=nn (fun hu=>k17 p38 p40 hu)
   let p42:=fun hu=>k369 p41 hu
   let p43:=nn (fun hu=>k41 hu p25 p42)
   let p44:=fun hu=>k137 hu p43
   let p45:=fun hu=>k382 hu
   let p46:=fun hu=>k283 p41 hu
   let p47:=nn (fun hu=>k61 p45 hu p46)
   let p48:=fun hu=>k301 hu p47
   let p49:=fun hu=>k22 hu p11
   let p50:=fun hu=>k236 p11 hu
   let p51:=fun hu=>k443 p16 p49 hu p50 p24 p23 a5
   k26 p44 p48 p51
  have k497:c 45 ≠ 2 → c 30 ≠ 2 → c 51 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k496 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k123 hu p0
   let p2:=fun hu=>k363 hu a3
   let p3:=nn (fun hu=>k14 p1 hu p2)
   let p4:=fun hu=>k328 p0 hu
   let p5:=nn (fun hu=>k494 p4 hu a0 a1 a2 a3 a4)
   k173 p3 p5
  have k498:c 21 = 0 → c 2 ≠ 2 → c 46 ≠ 2 → c 51 ≠ 0 → c 11 ≠ 0 → c 9 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k146 a0 hu
   let p1:=nn (fun hu=>k85 p0 hu a2)
   let p2:=fun hu=>k199 p1 hu
   let p3:=nn (fun hu=>k95 a3 p2 hu)
   let p4:=fun hu=>k275 hu p3
   let p5:=nn (fun hu=>k18 a4 hu p4)
   let p6:=fun hu=>k123 hu a0
   let p7:=nn (fun hu=>k14 p6 hu a5)
   let p8:=fun hu=>k194 hu p7
   let p9:=nn (fun hu=>k4 hu p8 a1)
   let p10:=fun hu=>k306 p9 hu
   let p11:=nn (fun hu=>k37 p10 hu a6)
   k170 p5 p11
  have k499:c 20 = 0 → c 10 ≠ 1 → c 28 ≠ 2 → c 12 = 2 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k367 hu a0
   let p2:=nn (fun hu=>k17 p1 a1 hu)
   let p3:=fun hu=>k283 p2 hu
   let p4:=nn (fun hu=>k61 p0 hu p3)
   let p5:=fun hu=>k301 hu p4
   let p6:=nn (fun hu=>k472 a0 p5 a2 hu)
   let p7:=fun hu=>k256 hu p6
   let p8:=fun hu=>k22 hu a3
   let p9:=fun hu=>k137 hu a0
   let p10:=nn (fun hu=>k26 p9 p5 hu)
   let p11:=fun hu=>k236 a3 hu
   let p12:=fun hu=>k480 hu a4 a5
   let p13:=fun hu=>k168 hu a4
   let p14:=nn (fun hu=>k99 hu p12 p13)
   let p15:=fun hu=>k298 hu p14
   let p16:=fun hu=>k178 hu a4
   let p17:=fun hu=>k481 hu p15 p16
   k443 p7 p8 p10 p11 p17 p16 a5
  have k500:c 1 ≠ 2 → c 20 ≠ 0 → c 1 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k2 hu a2 a0)
   let p1:=fun hu=>k323 p0 hu
   let p2:=nn (fun hu=>k54 p1 hu a5)
   let p3:=fun hu=>k254 hu p2
   let p4:=nn (fun hu=>k41 a1 p3 hu)
   let p5:=fun hu=>k369 hu p4
   let p6:=nn (fun hu=>k17 hu a3 p5)
   let p7:=fun hu=>k291 p6 hu
   let p8:=nn (fun hu=>k427 p4 p1 hu a0)
   let p9:=fun hu=>k251 p8 hu
   k30 p7 p9 a4
  have k501:c 45 = 2 → c 51 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k491 hu a1 a2 a3)
   let p2:=fun hu=>k183 p1 hu
   let p3:=fun hu=>k480 hu a2 a3
   let p4:=fun hu=>k168 hu a2
   let p5:=nn (fun hu=>k99 hu p3 p4)
   let p6:=fun hu=>k223 hu p5
   let p7:=fun hu=>k363 hu a2
   let p8:=fun hu=>k264 hu a2
   let p9:=fun hu=>k498 hu p0 p2 a1 p6 p7 p8
   let p10:=nn (fun hu=>k495 hu p9 a1 a2 a3)
   let p11:=fun hu=>k275 hu p10
   let p12:=nn (fun hu=>k18 p6 hu p11)
   let p13:=fun hu=>k109 p12 hu
   let p14:=fun hu=>k272 hu p10
   let p15:=fun hu=>k485 hu p13 p14
   let p16:=fun hu=>k151 hu a0
   let p17:=fun hu=>k499 hu p15 p16 p1 a2 a3
   let p18:=fun hu=>k170 p12 hu
   let p19:=nn (fun hu=>k37 hu p18 p8)
   let p20:=fun hu=>k203 p19 hu
   let p21:=nn (fun hu=>k407 a0 p20 hu p8)
   let p22:=fun hu=>k185 hu p21
   let p23:=nn (fun hu=>k500 hu p17 p22 p15 p14 p16)
   let p24:=fun hu=>k154 p23 hu
   let p25:=nn (fun hu=>k44 p9 hu p24)
   let p26:=fun hu=>k147 p25 hu
   let p27:=nn (fun hu=>k85 hu p26 p2)
   let p28:=fun hu=>k370 hu p27
   let p29:=fun hu=>k162 p23 hu
   let p30:=nn (fun hu=>k9 p28 hu p29)
   let p31:=fun hu=>k251 p30 hu
   let p32:=nn (fun hu=>k30 hu p31 p14)
   let p33:=fun hu=>k291 hu p32
   let p34:=fun hu=>k365 p30 hu
   let p35:=nn (fun hu=>k41 p17 p34 hu)
   let p36:=fun hu=>k369 hu p35
   k17 p33 p15 p36
  have k502:c 51 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k501 hu a0 a1 a2
   let p1:=nn (fun hu=>k497 p0 hu a0 a1 a2)
   let p2:=nn (fun hu=>k491 hu a0 a1 a2)
   let p3:=fun hu=>k236 p2 hu
   let p4:=fun hu=>k480 hu a1 a2
   let p5:=fun hu=>k168 hu a1
   let p6:=nn (fun hu=>k99 hu p4 p5)
   let p7:=fun hu=>k298 hu p6
   let p8:=fun hu=>k178 hu a1
   let p9:=fun hu=>k481 hu p7 p8
   let p10:=nn (fun hu=>k423 p1 hu p3 p9 p8)
   let p11:=fun hu=>k280 p10 hu
   let p12:=fun hu=>k116 p2 hu
   let p13:=nn (fun hu=>k33 hu p11 p12)
   let p14:=fun hu=>k239 p13 hu
   let p15:=nn (fun hu=>k81 p14 hu p0)
   let p16:=fun hu=>k209 hu p15
   let p17:=fun hu=>k113 p2 hu
   let p18:=nn (fun hu=>k76 hu p16 p17)
   let p19:=fun hu=>k203 hu p18
   let p20:=fun hu=>k223 hu p6
   let p21:=nn (fun hu=>k421 p1 hu p9 p8)
   let p22:=fun hu=>k173 hu p21
   let p23:=fun hu=>k363 hu a1
   let p24:=nn (fun hu=>k14 hu p22 p23)
   let p25:=fun hu=>k123 p24 hu
   let p26:=nn (fun hu=>k495 hu p25 a0 a1 a2)
   let p27:=fun hu=>k275 hu p26
   let p28:=nn (fun hu=>k18 p20 hu p27)
   let p29:=fun hu=>k170 p28 hu
   let p30:=fun hu=>k264 hu a1
   k37 p19 p29 p30
  have k503:c 21 ≠ 0 → c 12 = 2 → c 45 ≠ 2 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k502 hu a3 a4)
   let p1:=fun hu=>k284 hu p0
   let p2:=fun hu=>k113 a1 hu
   let p3:=nn (fun hu=>k76 p1 hu p2)
   let p4:=fun hu=>k209 p3 hu
   let p5:=nn (fun hu=>k81 hu p4 a2)
   let p6:=fun hu=>k239 hu p5
   let p7:=fun hu=>k116 a1 hu
   let p8:=nn (fun hu=>k33 p6 hu p7)
   let p9:=fun hu=>k280 hu p8
   let p10:=fun hu=>k236 a1 hu
   let p11:=fun hu=>k480 hu a3 a4
   let p12:=fun hu=>k168 hu a3
   let p13:=nn (fun hu=>k99 hu p11 p12)
   let p14:=fun hu=>k298 hu p13
   let p15:=fun hu=>k178 hu a3
   let p16:=fun hu=>k481 hu p14 p15
   let p17:=fun hu=>k423 hu p9 p10 p16 p15
   let p18:=fun hu=>k96 p0 hu
   let p19:=nn (fun hu=>k439 a1 hu p1 p18)
   let p20:=fun hu=>k371 hu p19
   let p21:=nn (fun hu=>k453 a0 p18 hu p16 a3 a4)
   let p22:=fun hu=>k52 hu p21
   let p23:=fun hu=>k349 hu p21
   let p24:=fun hu=>k485 hu p22 p23
   let p25:=fun hu=>k147 hu p19
   let p26:=nn (fun hu=>k44 a0 p25 hu)
   let p27:=fun hu=>k154 hu p26
   k428 p8 p17 p9 p20 a2 p24 p27 p16 a4
  have k504:c 12 = 2 → c 45 ≠ 2 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k502 hu a2 a3)
   let p1:=fun hu=>k284 hu p0
   let p2:=fun hu=>k113 a0 hu
   let p3:=nn (fun hu=>k76 p1 hu p2)
   let p4:=fun hu=>k209 p3 hu
   let p5:=nn (fun hu=>k81 hu p4 a1)
   let p6:=nn (fun hu=>k503 hu a0 a1 a2 a3)
   let p7:=fun hu=>k328 p6 hu
   let p8:=fun hu=>k236 a0 hu
   let p9:=nn (fun hu=>k67 p7 hu p8)
   let p10:=fun hu=>k191 hu p9
   let p11:=fun hu=>k22 hu a0
   let p12:=fun hu=>k123 hu p6
   let p13:=fun hu=>k363 hu a2
   let p14:=nn (fun hu=>k14 p12 hu p13)
   let p15:=fun hu=>k194 hu p14
   let p16:=fun hu=>k146 p6 hu
   let p17:=fun hu=>k96 p0 hu
   let p18:=fun hu=>k264 hu a2
   let p19:=fun hu=>k459 hu p4 p11 p15 p16 p17 p18
   let p20:=fun hu=>k480 hu a2 a3
   let p21:=fun hu=>k168 hu a2
   let p22:=nn (fun hu=>k99 hu p20 p21)
   let p23:=fun hu=>k298 hu p22
   let p24:=fun hu=>k178 hu a2
   let p25:=fun hu=>k481 hu p23 p24
   let p26:=fun hu=>k442 p10 p19 hu p8 p25 p24 a3
   let p27:=fun hu=>k173 p14 hu
   let p28:=fun hu=>k421 hu p27 p25 p24
   let p29:=fun hu=>k460 hu p19 p10 p28 p25 a3
   let p30:=fun hu=>k152 hu p6
   k454 p5 p26 p29 p10 p28 p15 p30 p16 p17 p25 a3
  have k505:c 21 = 0 → c 45 ≠ 2 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 hu a0
   let p1:=fun hu=>k363 hu a2
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k194 hu p2
   let p4:=fun hu=>k173 p2 hu
   let p5:=fun hu=>k328 a0 hu
   let p6:=fun hu=>k152 hu a0
   let p7:=fun hu=>k146 a0 hu
   let p8:=fun hu=>k504 hu a1 a2 a3
   let p9:=fun hu=>k489 hu p3 p4 p5 p6 p7 p8 a2 a3
   let p10:=nn (fun hu=>k81 hu p9 a1)
   let p11:=fun hu=>k480 hu a2 a3
   let p12:=fun hu=>k168 hu a2
   let p13:=nn (fun hu=>k99 hu p11 p12)
   let p14:=fun hu=>k298 hu p13
   let p15:=fun hu=>k178 hu a2
   let p16:=fun hu=>k481 hu p14 p15
   let p17:=fun hu=>k421 hu p4 p16 p15
   let p18:=fun hu=>k487 hu p17 p4 p5
   let p19:=fun hu=>k239 hu p10
   let p20:=nn (fun hu=>k502 hu a2 a3)
   let p21:=fun hu=>k96 p20 hu
   let p22:=fun hu=>k264 hu a2
   let p23:=fun hu=>k456 hu p17 p3 p4 p6 p7 p21 p16 p22 a3
   let p24:=fun hu=>k442 p18 p19 hu p23 p16 p15 a3
   let p25:=nn (fun hu=>k454 p10 p24 hu p18 p17 p3 p6 p7 p21 p16 a3)
   k460 p25 p19 p18 p17 p16 a3
  have k506:c 2 ≠ 1 → c 34 ≠ 2 → c 21 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k502 hu a3 a4)
   let p1:=fun hu=>k270 hu p0
   let p2:=fun hu=>k363 hu a3
   let p3:=fun hu=>k396 hu a2 a0 p2
   let p4:=fun hu=>k96 p0 hu
   let p5:=nn (fun hu=>k429 a1 p1 a0 p3 a2 p4 hu a3 a4)
   let p6:=fun hu=>k480 hu a3 a4
   let p7:=fun hu=>k168 hu a3
   let p8:=nn (fun hu=>k99 hu p6 p7)
   let p9:=fun hu=>k298 hu p8
   let p10:=fun hu=>k178 hu a3
   k481 p5 p9 p10
  have k507:c 1 ≠ 2 → c 14 ≠ 2 → c 17 ≠ 0 → c 45 ≠ 1 → c 13 ≠ 1 → c 30 ≠ 2 → c 5 ≠ 1 → c 10 ≠ 1 → c 45 ≠ 2 → c 24 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k428 hu a5 a4 a6 a8 a7 a0 a9 a10
   let p1:=fun hu=>k460 hu a2 a4 a5 a9 a10
   let p2:=fun hu=>k482 hu p1 a5 a4 a1 a0 a3 a7 a6 a9 a10
   k33 a2 p0 p2
  have k508:c 21 = 1 → c 16 = 1 → c 21 ≠ 0 → c 12 ≠ 2 → c 45 ≠ 2 → c 41 ≠ 0 → c 51 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k430 a1 hu p0 a6)
   let p2:=fun hu=>k160 hu p1
   let p3:=fun hu=>k153 hu a0
   let p4:=nn (fun hu=>k2 p2 p3 hu)
   let p5:=nn (fun hu=>k396 p4 a2 hu a7)
   let p6:=fun hu=>k219 p5 hu
   let p7:=nn (fun hu=>k81 hu p6 a4)
   let p8:=fun hu=>k149 hu p7
   let p9:=fun hu=>k364 p1 hu
   let p10:=fun hu=>k451 hu a3 a5 p0 p6 a2 a7
   let p11:=nn (fun hu=>k41 p9 hu p10)
   let p12:=fun hu=>k254 p11 hu
   let p13:=fun hu=>k325 p4 hu
   k54 p8 p12 p13
  have k509:c 45 ≠ 2 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k505 hu a0 a1 a2
   let p1:=nn (fun hu=>k502 hu a1 a2)
   let p2:=fun hu=>k270 hu p1
   let p3:=fun hu=>k504 hu a0 a1 a2
   let p4:=nn (fun hu=>k483 hu p0 p3 a1 a2)
   let p5:=fun hu=>k349 hu p4
   let p6:=nn (fun hu=>k30 p2 hu p5)
   let p7:=fun hu=>k284 hu p1
   let p8:=fun hu=>k96 p1 hu
   let p9:=fun hu=>k363 hu a1
   let p10:=fun hu=>k508 hu p6 p0 p3 a0 p7 p8 p9
   let p11:=nn (fun hu=>k44 p0 p10 hu)
   let p12:=fun hu=>k154 hu p11
   let p13:=fun hu=>k330 p11 hu
   let p14:=fun hu=>k480 hu a1 a2
   let p15:=fun hu=>k168 hu a1
   let p16:=nn (fun hu=>k99 hu p14 p15)
   let p17:=fun hu=>k298 hu p16
   let p18:=fun hu=>k178 hu a1
   let p19:=fun hu=>k481 hu p17 p18
   let p20:=nn (fun hu=>k429 p13 p2 hu p12 p0 p8 p19 a1 a2)
   let p21:=fun hu=>k219 p20 hu
   let p22:=fun hu=>k436 hu p3 p7 p21
   let p23:=fun hu=>k198 hu p1
   let p24:=fun hu=>k148 p11 hu
   let p25:=nn (fun hu=>k85 p23 hu p24)
   let p26:=fun hu=>k182 hu p25
   let p27:=fun hu=>k443 p22 p26 hu p13 p19 p18 a2
   let p28:=nn (fun hu=>k19 hu p26 p3)
   let p29:=fun hu=>k234 p28 hu
   let p30:=nn (fun hu=>k67 p29 hu p13)
   let p31:=fun hu=>k191 hu p30
   let p32:=fun hu=>k288 p30 hu
   let p33:=fun hu=>k421 hu p32 p19 p18
   let p34:=fun hu=>k251 hu p6
   let p35:=fun hu=>k52 hu p4
   let p36:=fun hu=>k485 hu p35 p5
   k507 p12 p27 p22 p21 p31 p33 p34 p36 a0 p19 a2
  have k510:c 21 = 2 → c 17 ≠ 0 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k509 hu a2 a3)
   let p1:=fun hu=>k241 hu p0
   let p2:=nn (fun hu=>k33 a1 hu p1)
   let p3:=fun hu=>k280 hu p2
   let p4:=fun hu=>k330 a0 hu
   let p5:=fun hu=>k480 hu a2 a3
   let p6:=fun hu=>k168 hu a2
   let p7:=nn (fun hu=>k99 hu p5 p6)
   let p8:=fun hu=>k298 hu p7
   let p9:=fun hu=>k178 hu a2
   let p10:=fun hu=>k481 hu p8 p9
   let p11:=fun hu=>k423 hu p3 p4 p10 p9
   let p12:=fun hu=>k257 p2 hu
   let p13:=fun hu=>k46 hu a0
   let p14:=nn (fun hu=>k506 hu p4 p13 a2 a3)
   let p15:=fun hu=>k185 hu p14
   let p16:=fun hu=>k154 hu a0
   let p17:=nn (fun hu=>k2 hu p15 p16)
   let p18:=fun hu=>k323 p17 hu
   let p19:=fun hu=>k424 hu p11 p3 p12 p18 p10 a3
   let p20:=nn (fun hu=>k502 hu a2 a3)
   let p21:=fun hu=>k198 hu p20
   let p22:=fun hu=>k148 a0 hu
   let p23:=nn (fun hu=>k85 p21 hu p22)
   let p24:=fun hu=>k371 hu p23
   let p25:=fun hu=>k427 hu p18 p24 p16
   let p26:=nn (fun hu=>k41 hu p19 p25)
   let p27:=fun hu=>k137 hu p26
   let p28:=fun hu=>k442 p3 a1 hu p4 p10 p9 a3
   let p29:=nn (fun hu=>k26 p27 hu p28)
   let p30:=fun hu=>k382 hu
   let p31:=fun hu=>k284 hu p20
   let p32:=fun hu=>k160 p17 hu
   let p33:=fun hu=>k84 hu p0
   let p34:=fun hu=>k96 p20 hu
   let p35:=fun hu=>k440 hu p26 p4 p31 p32 p33 p13 p34
   let p36:=nn (fun hu=>k61 p30 hu p35)
   k301 p29 p36
  have k511:c 12 ≠ 2 → c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k502 hu a1 a2)
   let p1:=fun hu=>k270 hu p0
   let p2:=nn (fun hu=>k509 hu a1 a2)
   let p3:=fun hu=>k284 hu p0
   let p4:=fun hu=>k264 hu a1
   let p5:=nn (fun hu=>k407 p2 p3 hu p4)
   let p6:=fun hu=>k194 p5 hu
   let p7:=fun hu=>k363 hu a1
   let p8:=nn (fun hu=>k14 hu p6 p7)
   let p9:=fun hu=>k123 p8 hu
   let p10:=fun hu=>k96 p0 hu
   let p11:=fun hu=>k480 hu a1 a2
   let p12:=fun hu=>k168 hu a1
   let p13:=nn (fun hu=>k99 hu p11 p12)
   let p14:=fun hu=>k298 hu p13
   let p15:=fun hu=>k178 hu a1
   let p16:=fun hu=>k481 hu p14 p15
   let p17:=nn (fun hu=>k453 p9 p10 hu p16 a1 a2)
   let p18:=fun hu=>k349 hu p17
   let p19:=nn (fun hu=>k30 p1 hu p18)
   let p20:=fun hu=>k84 hu p2
   let p21:=fun hu=>k436 hu a0 p3 p20
   let p22:=fun hu=>k510 hu p21 a1 a2
   let p23:=nn (fun hu=>k44 p9 hu p22)
   let p24:=fun hu=>k147 p23 hu
   let p25:=nn (fun hu=>k430 p19 hu p24 p10)
   let p26:=fun hu=>k364 p25 hu
   let p27:=fun hu=>k210 hu p2
   let p28:=nn (fun hu=>k76 p3 hu p27)
   let p29:=fun hu=>k112 hu p28
   let p30:=nn (fun hu=>k19 hu p29 a0)
   let p31:=nn (fun hu=>k414 p30 p24 hu p9)
   let p32:=fun hu=>k450 p31 hu p21 p20 p9 p7
   let p33:=nn (fun hu=>k41 p26 hu p32)
   let p34:=fun hu=>k254 p33 hu
   let p35:=fun hu=>k151 hu p2
   let p36:=nn (fun hu=>k54 hu p34 p35)
   let p37:=fun hu=>k241 hu p2
   let p38:=nn (fun hu=>k33 p21 hu p37)
   let p39:=fun hu=>k280 hu p38
   let p40:=fun hu=>k192 hu p31
   let p41:=nn (fun hu=>k23 hu p39 p40)
   let p42:=fun hu=>k120 p41 hu
   let p43:=nn (fun hu=>k394 p31 hu p9 p7)
   let p44:=fun hu=>k142 hu p43
   let p45:=nn (fun hu=>k58 p42 p44 hu)
   let p46:=fun hu=>k119 hu p45
   let p47:=nn (fun hu=>k469 hu p38 p42 p46)
   k315 p36 p47
  have k512:c 54 = 2 → c 38 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k509 hu a0 a1)
   let p1:=nn (fun hu=>k502 hu a0 a1)
   let p2:=fun hu=>k284 hu p1
   let p3:=fun hu=>k264 hu a0
   let p4:=nn (fun hu=>k407 p0 p2 hu p3)
   let p5:=fun hu=>k194 p4 hu
   let p6:=fun hu=>k363 hu a0
   let p7:=nn (fun hu=>k14 hu p5 p6)
   let p8:=fun hu=>k123 p7 hu
   let p9:=nn (fun hu=>k511 hu a0 a1)
   let p10:=fun hu=>k96 p1 hu
   let p11:=nn (fun hu=>k439 p9 hu p2 p10)
   let p12:=fun hu=>k147 hu p11
   let p13:=nn (fun hu=>k44 p8 p12 hu)
   let p14:=fun hu=>k154 hu p13
   let p15:=fun hu=>k480 hu a0 a1
   let p16:=fun hu=>k168 hu a0
   let p17:=nn (fun hu=>k99 hu p15 p16)
   let p18:=fun hu=>k298 hu p17
   let p19:=fun hu=>k178 hu a0
   let p20:=fun hu=>k481 hu p18 p19
   let p21:=nn (fun hu=>k453 p8 p10 hu p20 a0 a1)
   let p22:=fun hu=>k52 hu p21
   let p23:=fun hu=>k349 hu p21
   let p24:=fun hu=>k485 hu p22 p23
   let p25:=fun hu=>k151 hu p0
   let p26:=fun hu=>k499 hu p24 p25 p9 a0 a1
   let p27:=fun hu=>k185 hu p4
   k500 p14 p26 p27 p24 p23 p25
  have k513:c 49 = 1 → c 24 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k356 a0 hu
   let p1:=nn (fun hu=>k97 hu p0 a2)
   let p2:=fun hu=>k221 hu p1
   let p3:=fun hu=>k383 hu
   let p4:=fun hu=>k351 hu a0
   let p5:=nn (fun hu=>k48 a1 p4 hu)
   let p6:=fun hu=>k327 hu p5
   k7 p2 p3 p6
  have k514:c 24 ≠ 0 → c 52 ≠ 2 → c 49 ≠ 0 → c 37 ≠ 1 → c 32 ≠ 0 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k513 hu a0 a1
   let p1:=nn (fun hu=>k91 a2 p0 hu)
   let p2:=fun hu=>k261 hu p1
   let p3:=nn (fun hu=>k71 hu a3 p2)
   let p4:=fun hu=>k141 hu p3
   let p5:=fun hu=>k352 hu p1
   let p6:=nn (fun hu=>k48 a0 hu p5)
   let p7:=fun hu=>k277 p6 hu
   let p8:=nn (fun hu=>k58 p4 p7 hu)
   let p9:=fun hu=>k236 a5 hu
   let p10:=nn (fun hu=>k473 p8 p9 hu a3)
   let p11:=fun hu=>k119 hu p8
   let p12:=fun hu=>k469 a4 hu p4 p11
   let p13:=fun hu=>k116 a5 hu
   let p14:=nn (fun hu=>k33 hu p12 p13)
   k279 p10 p14
  have k515:c 1 = 1 → c 28 ≠ 2 → c 11 ≠ 0 → c 9 ≠ 2 → c 41 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k382 hu
   let p2:=fun hu=>k185 a0 hu
   let p3:=fun hu=>k324 a0 hu
   let p4:=nn (fun hu=>k54 hu p3 a1)
   let p5:=fun hu=>k149 p4 hu
   let p6:=fun hu=>k113 a5 hu
   let p7:=nn (fun hu=>k76 a4 hu p6)
   let p8:=fun hu=>k209 p7 hu
   let p9:=nn (fun hu=>k81 p5 p8 hu)
   let p10:=fun hu=>k220 hu p9
   let p11:=nn (fun hu=>k4 hu p2 p10)
   let p12:=fun hu=>k193 p11 hu
   let p13:=nn (fun hu=>k14 p12 hu a3)
   let p14:=fun hu=>k362 p13 hu
   let p15:=fun hu=>k512 hu a6
   let p16:=nn (fun hu=>k101 hu p14 p15)
   let p17:=fun hu=>k166 hu p16
   let p18:=nn (fun hu=>k407 p9 a4 p2 hu)
   let p19:=fun hu=>k171 hu p18
   let p20:=nn (fun hu=>k18 a2 hu p19)
   let p21:=fun hu=>k224 p20 hu
   let p22:=nn (fun hu=>k99 p17 p21 hu)
   let p23:=fun hu=>k300 hu p22
   let p24:=fun hu=>k176 hu p16
   let p25:=fun hu=>k173 p13 hu
   let p26:=fun hu=>k315 p4 hu
   let p27:=nn (fun hu=>k514 hu p23 p24 p25 p26 a5)
   let p28:=fun hu=>k276 p27 hu
   let p29:=fun hu=>k236 a5 hu
   let p30:=fun hu=>k196 p27 hu
   let p31:=nn (fun hu=>k73 p30 a6 hu)
   let p32:=fun hu=>k106 hu p31
   let p33:=fun hu=>k469 p26 hu p28 p32
   let p34:=fun hu=>k116 a5 hu
   let p35:=nn (fun hu=>k33 hu p33 p34)
   let p36:=fun hu=>k279 hu p35
   let p37:=fun hu=>k473 hu p29 p36 p25
   let p38:=nn (fun hu=>k58 p28 hu p37)
   let p39:=nn (fun hu=>k474 p38 hu p36 p26 p32)
   let p40:=fun hu=>k301 p39 hu
   let p41:=nn (fun hu=>k61 p1 p40 hu)
   let p42:=fun hu=>k165 hu p41
   let p43:=nn (fun hu=>k13 hu p0 p42)
   let p44:=fun hu=>k378 p39 hu
   let p45:=fun hu=>k118 hu p38
   let p46:=nn (fun hu=>k53 hu p45 p32)
   let p47:=fun hu=>k248 hu p46
   let p48:=fun hu=>k386 hu
   let p49:=nn (fun hu=>k49 p47 p48 hu)
   let p50:=fun hu=>k310 p49 hu
   let p51:=nn (fun hu=>k75 hu p44 p50)
   k337 p43 p51
  have k516:c 28 ≠ 2 → c 20 ≠ 0 → c 51 ≠ 2 → c 21 = 2 → c 41 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k439 a5 hu a4 a2)
   let p1:=fun hu=>k199 p0 hu
   let p2:=nn (fun hu=>k95 hu p1 a2)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k125 hu a3
   let p5:=fun hu=>k515 hu a0 p3 p4 a4 a5 a6
   let p6:=fun hu=>k154 hu a3
   let p7:=nn (fun hu=>k2 hu p5 p6)
   let p8:=fun hu=>k323 p7 hu
   let p9:=fun hu=>k371 hu p0
   let p10:=fun hu=>k427 hu p8 p9 p6
   let p11:=nn (fun hu=>k41 a1 hu p10)
   let p12:=nn (fun hu=>k54 p8 hu a0)
   k254 p11 p12
  have k517:c 9 = 1 → c 2 ≠ 0 → c 19 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=nn (fun hu=>k101 hu p0 a3)
   let p2:=fun hu=>k262 hu p1
   let p3:=fun hu=>k194 hu a0
   let p4:=nn (fun hu=>k4 a1 p3 hu)
   let p5:=fun hu=>k308 p4 hu
   k37 p2 a2 p5
  have k518:c 24 = 0 → c 49 ≠ 1 → c 37 ≠ 0 → c 13 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k350 a0 hu
   let p1:=nn (fun hu=>k91 p0 a1 hu)
   let p2:=fun hu=>k261 hu p1
   let p3:=nn (fun hu=>k71 a2 hu p2)
   let p4:=fun hu=>k288 hu p3
   let p5:=nn (fun hu=>k67 hu p4 a4)
   let p6:=fun hu=>k190 hu p5
   let p7:=fun hu=>k276 a0 hu
   let p8:=fun hu=>k142 hu p3
   let p9:=nn (fun hu=>k58 p7 p8 hu)
   let p10:=fun hu=>k122 hu p9
   k23 p6 a3 p10
  have k519:c 20 ≠ 0 → c 51 ≠ 2 → c 21 = 2 → c 41 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k113 a4 hu
   let p1:=nn (fun hu=>k76 a3 hu p0)
   let p2:=fun hu=>k209 p1 hu
   let p3:=nn (fun hu=>k516 hu a0 a1 a2 a3 a4 a5)
   let p4:=fun hu=>k151 p3 hu
   let p5:=nn (fun hu=>k81 hu p2 p4)
   let p6:=fun hu=>k239 hu p5
   let p7:=fun hu=>k116 a4 hu
   let p8:=nn (fun hu=>k33 p6 hu p7)
   let p9:=fun hu=>k280 hu p8
   let p10:=fun hu=>k255 hu p3
   let p11:=nn (fun hu=>k41 a0 hu p10)
   let p12:=fun hu=>k257 p8 hu
   let p13:=fun hu=>k55 hu p3
   let p14:=fun hu=>k218 hu p5
   let p15:=fun hu=>k204 hu p1
   let p16:=fun hu=>k512 hu a5
   let p17:=fun hu=>k517 hu p14 p15 p16
   let p18:=fun hu=>k125 hu a2
   let p19:=nn (fun hu=>k14 hu p17 p18)
   let p20:=fun hu=>k361 p19 hu
   let p21:=nn (fun hu=>k101 p20 hu p16)
   let p22:=fun hu=>k177 hu p21
   let p23:=fun hu=>k172 p19 hu
   let p24:=fun hu=>k236 a4 hu
   let p25:=fun hu=>k518 hu p22 p23 p9 p24
   let p26:=nn (fun hu=>k424 p11 hu p9 p12 p13 p25 a5)
   let p27:=fun hu=>k122 hu p26
   let p28:=nn (fun hu=>k23 hu p9 p27)
   let p29:=fun hu=>k190 p28 hu
   let p30:=fun hu=>k143 p26 hu
   let p31:=nn (fun hu=>k71 p23 hu p30)
   let p32:=fun hu=>k288 hu p31
   k67 p29 p32 p24
  have k520:c 17 = 0 → c 14 ≠ 1 → c 20 = 0 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k256 a0 hu
   let p1:=nn (fun hu=>k472 a2 a1 hu p0)
   let p2:=fun hu=>k239 a0 hu
   let p3:=nn (fun hu=>k81 p2 a3 hu)
   k151 p1 p3
  have k521:c 37 = 1 → c 27 ≠ 2 → c 44 ≠ 0 → c 13 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k142 hu a0
   let p1:=fun hu=>k288 hu a0
   let p2:=nn (fun hu=>k67 hu p1 a4)
   let p3:=fun hu=>k190 hu p2
   let p4:=nn (fun hu=>k23 p3 a3 hu)
   let p5:=fun hu=>k122 p4 hu
   let p6:=nn (fun hu=>k58 hu p0 p5)
   let p7:=fun hu=>k117 hu p6
   let p8:=fun hu=>k340 p4 hu
   let p9:=nn (fun hu=>k80 a2 hu p8)
   let p10:=fun hu=>k246 hu p9
   k53 p7 p10 a1
  have k522:c 54 = 1 → c 17 ≠ 0 → c 14 = 2 → c 9 ≠ 2 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k362 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a3)
   let p2:=fun hu=>k172 p1 hu
   let p3:=fun hu=>k379 a2 hu
   let p4:=fun hu=>k116 a4 hu
   let p5:=nn (fun hu=>k33 a1 hu p4)
   let p6:=fun hu=>k280 hu p5
   let p7:=fun hu=>k305 a2 hu
   let p8:=fun hu=>k441 hu p6 a1 p7
   let p9:=fun hu=>k422 hu p3 p8
   let p10:=fun hu=>k236 a4 hu
   let p11:=fun hu=>k521 hu p9 p8 p6 p10
   let p12:=nn (fun hu=>k71 p2 p11 hu)
   let p13:=fun hu=>k177 hu a0
   let p14:=fun hu=>k518 hu p13 p2 p6 p10
   let p15:=nn (fun hu=>k442 p6 a1 a2 p10 p14 hu a5)
   k261 p12 p15
  have k523:c 51 ≠ 2 → c 21 = 2 → c 41 ≠ 0 → c 12 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k382 hu
   let p1:=nn (fun hu=>k519 hu a0 a1 a2 a3 a5)
   let p2:=fun hu=>k236 a3 hu
   let p3:=fun hu=>k364 hu p1
   let p4:=fun hu=>k113 a3 hu
   let p5:=nn (fun hu=>k76 a2 hu p4)
   let p6:=fun hu=>k209 p5 hu
   let p7:=fun hu=>k440 hu p1 p2 a2 p3 p6 a4 a0
   let p8:=nn (fun hu=>k61 p0 hu p7)
   let p9:=fun hu=>k301 hu p8
   let p10:=fun hu=>k520 hu p9 p1 p6
   let p11:=fun hu=>k137 hu p1
   let p12:=nn (fun hu=>k26 p11 p9 hu)
   let p13:=fun hu=>k125 hu a1
   let p14:=fun hu=>k522 hu p10 p12 p13 a3 a5
   let p15:=fun hu=>k512 hu a5
   let p16:=nn (fun hu=>k101 hu p14 p15)
   let p17:=fun hu=>k361 hu p16
   let p18:=nn (fun hu=>k14 p17 hu p13)
   let p19:=fun hu=>k204 hu p5
   let p20:=nn (fun hu=>k517 p18 hu p19 p15)
   let p21:=fun hu=>k116 a3 hu
   let p22:=nn (fun hu=>k33 p10 hu p21)
   let p23:=fun hu=>k257 p22 hu
   let p24:=fun hu=>k305 p12 hu
   let p25:=nn (fun hu=>k62 hu p23 p24)
   let p26:=fun hu=>k194 hu p18
   let p27:=fun hu=>k154 hu a1
   let p28:=nn (fun hu=>k417 p25 hu p21 p26 p27)
   k218 p20 p28
  have k524:c 14 = 2 → c 17 ≠ 0 → c 21 = 2 → c 19 ≠ 1 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k125 hu a2
   let p1:=fun hu=>k522 hu a1 a0 p0 a4 a5
   let p2:=fun hu=>k512 hu a5
   let p3:=nn (fun hu=>k101 hu p1 p2)
   let p4:=fun hu=>k361 hu p3
   let p5:=nn (fun hu=>k14 p4 hu p0)
   let p6:=nn (fun hu=>k517 p5 hu a3 p2)
   let p7:=fun hu=>k116 a4 hu
   let p8:=nn (fun hu=>k33 a1 hu p7)
   let p9:=fun hu=>k257 p8 hu
   let p10:=fun hu=>k305 a0 hu
   let p11:=nn (fun hu=>k62 hu p9 p10)
   let p12:=fun hu=>k194 hu p5
   let p13:=fun hu=>k154 hu a2
   let p14:=nn (fun hu=>k417 p11 hu p7 p12 p13)
   k218 p6 p14
  have k525:c 20 = 0 → c 14 ≠ 2 → c 11 ≠ 2 → c 16 ≠ 2 → c 1 ≠ 2 → c 9 ≠ 2 → c 19 ≠ 1 → c 12 = 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k367 hu a0
   let p1:=fun hu=>k382 hu
   let p2:=fun hu=>k137 hu a0
   let p3:=nn (fun hu=>k26 p2 hu a1)
   let p4:=fun hu=>k301 p3 hu
   let p5:=nn (fun hu=>k61 p1 p4 hu)
   let p6:=fun hu=>k283 hu p5
   let p7:=nn (fun hu=>k17 p0 hu p6)
   let p8:=nn (fun hu=>k485 p7 hu a3)
   let p9:=fun hu=>k109 hu p8
   let p10:=nn (fun hu=>k18 hu p9 a2)
   let p11:=fun hu=>k223 p10 hu
   let p12:=fun hu=>k380 hu
   let p13:=fun hu=>k384 hu
   let p14:=fun hu=>k144 hu p7
   let p15:=nn (fun hu=>k8 p13 p14 hu)
   let p16:=fun hu=>k187 p15 hu
   let p17:=nn (fun hu=>k66 hu p12 p16)
   let p18:=fun hu=>k107 hu p17
   let p19:=fun hu=>k216 hu p8
   let p20:=nn (fun hu=>k12 p18 p19 hu)
   let p21:=fun hu=>k157 p20 hu
   let p22:=nn (fun hu=>k99 p11 hu p21)
   let p23:=fun hu=>k167 p22 hu
   let p24:=nn (fun hu=>k101 hu p23 a8)
   let p25:=fun hu=>k361 hu p24
   let p26:=nn (fun hu=>k14 p25 hu a5)
   let p27:=nn (fun hu=>k517 p26 hu a6 a8)
   let p28:=fun hu=>k253 a0 hu
   let p29:=fun hu=>k236 a7 hu
   let p30:=fun hu=>k21 hu a7
   let p31:=fun hu=>k194 hu p26
   let p32:=nn (fun hu=>k398 p28 p29 a4 p7 hu p30 p31)
   k218 p27 p32
  have k526:c 24 = 0 → c 32 ≠ 0 → c 17 = 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k276 a0 hu
   let p1:=nn (fun hu=>k469 a1 a2 p0 hu)
   let p2:=fun hu=>k196 a0 hu
   let p3:=nn (fun hu=>k73 p2 a3 hu)
   k106 p1 p3
  have k527:c 54 = 0 → c 20 = 2 → c 17 = 1 → c 16 ≠ 2 → c 1 ≠ 2 → c 9 ≠ 2 → c 41 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k361 hu a0
   let p2:=nn (fun hu=>k14 p1 hu a5)
   let p3:=fun hu=>k113 a7 hu
   let p4:=nn (fun hu=>k76 a6 hu p3)
   let p5:=fun hu=>k204 hu p4
   let p6:=fun hu=>k102 a0 hu
   let p7:=nn (fun hu=>k517 p2 hu p5 p6)
   let p8:=fun hu=>k218 p7 hu
   let p9:=fun hu=>k35 a2 hu
   let p10:=fun hu=>k194 hu p2
   let p11:=fun hu=>k417 hu p8 p9 p10 a4
   let p12:=fun hu=>k526 hu p11 a2 a8
   let p13:=fun hu=>k176 hu a0
   let p14:=fun hu=>k173 p2 hu
   let p15:=nn (fun hu=>k514 p12 hu p13 p14 p11 a7)
   let p16:=fun hu=>k297 hu p15
   let p17:=nn (fun hu=>k36 hu p0 p16)
   let p18:=fun hu=>k158 hu p17
   let p19:=fun hu=>k166 hu a0
   let p20:=fun hu=>k300 p15 hu
   let p21:=nn (fun hu=>k99 p19 hu p20)
   let p22:=fun hu=>k156 hu p21
   let p23:=nn (fun hu=>k12 p18 p22 hu)
   let p24:=fun hu=>k184 hu p7
   let p25:=nn (fun hu=>k2 p24 hu a4)
   let p26:=fun hu=>k255 a1 hu
   let p27:=nn (fun hu=>k515 p25 p26 hu a5 a6 a7 a8)
   let p28:=fun hu=>k108 p27 hu
   let p29:=fun hu=>k240 a2 hu
   let p30:=nn (fun hu=>k81 p8 p29 hu)
   let p31:=nn (fun hu=>k392 p30 hu a4 p10)
   let p32:=fun hu=>k43 hu a1
   let p33:=nn (fun hu=>k399 p31 a4 p32 hu)
   let p34:=fun hu=>k250 p33 hu
   let p35:=nn (fun hu=>k30 p34 hu a3)
   let p36:=fun hu=>k348 p35 hu
   let p37:=nn (fun hu=>k50 p28 p36 hu)
   k217 p23 p37
  have k528:c 10 = 1 → c 53 ≠ 1 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k384 hu
   let p2:=fun hu=>k144 hu a0
   let p3:=nn (fun hu=>k8 p1 p2 hu)
   let p4:=fun hu=>k187 p3 hu
   let p5:=nn (fun hu=>k66 hu p0 p4)
   let p6:=fun hu=>k107 hu p5
   let p7:=fun hu=>k272 hu a2
   let p8:=nn (fun hu=>k485 a0 hu p7)
   let p9:=fun hu=>k216 hu p8
   let p10:=nn (fun hu=>k12 p6 p9 hu)
   let p11:=fun hu=>k109 hu p8
   let p12:=fun hu=>k275 hu a2
   let p13:=nn (fun hu=>k18 hu p11 p12)
   let p14:=fun hu=>k223 p13 hu
   let p15:=nn (fun hu=>k99 p14 a1 hu)
   k157 p10 p15
  have k529:c 20 = 2 → c 20 ≠ 0 → c 17 = 1 → c 51 = 2 → c 1 ≠ 2 → c 9 ≠ 2 → c 41 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k272 hu a3
   let p1:=fun hu=>k527 hu a0 a2 p0 a4 a5 a6 a7 a8
   let p2:=fun hu=>k512 hu a8
   let p3:=nn (fun hu=>k101 p1 hu p2)
   let p4:=fun hu=>k362 hu p3
   let p5:=nn (fun hu=>k14 hu p4 a5)
   let p6:=fun hu=>k193 hu p5
   let p7:=fun hu=>k167 hu p3
   let p8:=fun hu=>k528 hu p7 a3
   let p9:=fun hu=>k255 a0 hu
   let p10:=nn (fun hu=>k500 a4 a1 hu p8 p0 p9)
   let p11:=fun hu=>k185 p10 hu
   let p12:=nn (fun hu=>k4 p6 p11 hu)
   let p13:=nn (fun hu=>k515 p10 p9 hu a5 a6 a7 a8)
   let p14:=fun hu=>k169 p13 hu
   let p15:=fun hu=>k113 a7 hu
   let p16:=nn (fun hu=>k76 a6 hu p15)
   let p17:=fun hu=>k204 hu p16
   let p18:=nn (fun hu=>k37 p14 p17 hu)
   k308 p12 p18
  have k530:c 17 ≠ 0 → c 51 = 2 → c 21 = 2 → c 41 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k113 a4 hu
   let p1:=nn (fun hu=>k76 a3 hu p0)
   let p2:=fun hu=>k204 hu p1
   let p3:=fun hu=>k524 hu a0 a2 p2 a4 a5
   let p4:=fun hu=>k275 hu a1
   let p5:=fun hu=>k272 hu a1
   let p6:=fun hu=>k154 hu a2
   let p7:=fun hu=>k125 hu a2
   let p8:=fun hu=>k512 hu a5
   let p9:=fun hu=>k525 hu p3 p4 p5 p6 p7 p2 a4 p8
   let p10:=fun hu=>k116 a4 hu
   let p11:=nn (fun hu=>k33 a0 hu p10)
   let p12:=fun hu=>k529 hu p9 p11 a1 p6 p7 a3 a4 a5
   let p13:=nn (fun hu=>k41 p9 hu p12)
   let p14:=fun hu=>k368 hu p13
   let p15:=fun hu=>k388 hu
   let p16:=fun hu=>k138 hu p13
   let p17:=nn (fun hu=>k26 hu p16 p3)
   let p18:=fun hu=>k303 p17 hu
   let p19:=fun hu=>k526 hu p18 p11 a5
   let p20:=fun hu=>k257 p11 hu
   let p21:=nn (fun hu=>k62 p18 p20 hu)
   let p22:=fun hu=>k317 hu p21
   let p23:=nn (fun hu=>k500 p6 p9 hu p14 p5 p22)
   let p24:=fun hu=>k185 p23 hu
   let p25:=fun hu=>k254 p13 hu
   let p26:=nn (fun hu=>k54 hu p25 p22)
   let p27:=fun hu=>k149 p26 hu
   let p28:=fun hu=>k209 p1 hu
   let p29:=nn (fun hu=>k81 p27 p28 hu)
   let p30:=fun hu=>k220 hu p29
   let p31:=nn (fun hu=>k4 hu p24 p30)
   let p32:=fun hu=>k193 p31 hu
   let p33:=nn (fun hu=>k14 p32 hu p7)
   let p34:=fun hu=>k362 p33 hu
   let p35:=nn (fun hu=>k101 hu p34 p8)
   let p36:=fun hu=>k176 hu p35
   let p37:=fun hu=>k173 p33 hu
   let p38:=nn (fun hu=>k514 p19 hu p36 p37 p18 a4)
   let p39:=fun hu=>k297 hu p38
   let p40:=nn (fun hu=>k36 hu p15 p39)
   let p41:=fun hu=>k158 hu p40
   let p42:=nn (fun hu=>k515 p23 p22 hu p7 a3 a4 a5)
   let p43:=fun hu=>k223 p42 hu
   let p44:=fun hu=>k300 p38 hu
   let p45:=nn (fun hu=>k99 p43 hu p44)
   let p46:=fun hu=>k156 hu p45
   let p47:=nn (fun hu=>k12 p41 p46 hu)
   let p48:=fun hu=>k217 p47 hu
   let p49:=fun hu=>k418 hu p14 p48
   let p50:=nn (fun hu=>k30 p49 hu p5)
   let p51:=fun hu=>k108 p42 hu
   let p52:=nn (fun hu=>k50 p51 hu p48)
   k348 p50 p52
  have k531:c 26 = 1 → c 10 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k52 a0 hu
   let p1:=fun hu=>k418 hu a1 p0
   let p2:=fun hu=>k348 hu a0
   k30 p1 p2 a2
  have k532:c 10 ≠ 1 → c 7 ≠ 1 → c 26 ≠ 0 → c 37 ≠ 1 → c 49 ≠ 0 → c 17 = 0 → c 16 ≠ 2 → c 51 ≠ 0 → c 9 ≠ 2 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k531 hu a0 a6
   let p1:=nn (fun hu=>k50 a2 p0 hu)
   let p2:=fun hu=>k217 hu p1
   let p3:=nn (fun hu=>k12 hu a1 p2)
   let p4:=fun hu=>k158 p3 hu
   let p5:=fun hu=>k388 hu
   let p6:=nn (fun hu=>k36 p4 p5 hu)
   let p7:=fun hu=>k297 p6 hu
   let p8:=fun hu=>k256 a5 hu
   let p9:=nn (fun hu=>k514 hu p7 a4 a3 p8 a9)
   let p10:=fun hu=>k276 p9 hu
   let p11:=nn (fun hu=>k476 a5 a7 a6 a0 hu p10 a3 a8)
   let p12:=fun hu=>k196 p9 hu
   let p13:=nn (fun hu=>k73 p12 a10 hu)
   k106 p11 p13
  have k533:c 10 = 1 → c 28 = 0 → c 16 ≠ 2 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k368 a0 hu
   let p1:=nn (fun hu=>k399 a1 a3 p0 hu)
   let p2:=fun hu=>k292 a0 hu
   let p3:=nn (fun hu=>k30 hu p2 a2)
   k250 p1 p3
  have k534:c 54 = 0 → c 17 = 0 → c 16 ≠ 2 → c 51 ≠ 0 → c 1 ≠ 2 → c 9 ≠ 2 → c 41 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k239 a1 hu
   let p1:=fun hu=>k113 a7 hu
   let p2:=nn (fun hu=>k76 a6 hu p1)
   let p3:=fun hu=>k209 p2 hu
   let p4:=nn (fun hu=>k81 p0 p3 hu)
   let p5:=fun hu=>k361 hu a0
   let p6:=nn (fun hu=>k14 p5 hu a5)
   let p7:=fun hu=>k194 hu p6
   let p8:=nn (fun hu=>k392 p4 hu a4 p7)
   let p9:=fun hu=>k533 hu p8 a2 a4
   let p10:=fun hu=>k166 hu a0
   let p11:=fun hu=>k204 hu p2
   let p12:=fun hu=>k102 a0 hu
   let p13:=nn (fun hu=>k517 p6 hu p11 p12)
   let p14:=fun hu=>k184 hu p13
   let p15:=nn (fun hu=>k2 p14 hu a4)
   let p16:=fun hu=>k151 hu p4
   let p17:=nn (fun hu=>k515 p15 p16 hu a5 a6 a7 a8)
   let p18:=fun hu=>k108 p17 hu
   let p19:=fun hu=>k173 p6 hu
   let p20:=fun hu=>k176 hu a0
   let p21:=nn (fun hu=>k532 p9 hu p18 p19 p20 a1 a2 a3 a5 a7 a8)
   let p22:=fun hu=>k156 p21 hu
   let p23:=nn (fun hu=>k99 p10 p22 hu)
   let p24:=fun hu=>k300 hu p23
   let p25:=fun hu=>k256 a1 hu
   let p26:=nn (fun hu=>k514 hu p24 p20 p19 p25 a7)
   let p27:=fun hu=>k276 p26 hu
   let p28:=nn (fun hu=>k476 a1 a3 a2 p9 hu p27 p19 a5)
   let p29:=fun hu=>k196 p26 hu
   let p30:=nn (fun hu=>k73 p29 a8 hu)
   k106 p28 p30
  have k535:c 21 = 2 → c 41 ≠ 0 → c 12 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k523 hu a0 a1 a2 a3 a4)
   let p1:=nn (fun hu=>k530 hu p0 a0 a1 a2 a4)
   let p2:=fun hu=>k154 hu a0
   let p3:=fun hu=>k272 hu p0
   let p4:=fun hu=>k96 hu p0
   let p5:=fun hu=>k125 hu a0
   let p6:=fun hu=>k534 hu p1 p3 p4 p2 p5 a1 a2 a4
   let p7:=fun hu=>k512 hu a4
   let p8:=nn (fun hu=>k101 p6 hu p7)
   let p9:=fun hu=>k362 hu p8
   let p10:=nn (fun hu=>k14 hu p9 p5)
   let p11:=fun hu=>k193 hu p10
   let p12:=fun hu=>k239 p1 hu
   let p13:=fun hu=>k113 a2 hu
   let p14:=nn (fun hu=>k76 a1 hu p13)
   let p15:=fun hu=>k209 p14 hu
   let p16:=nn (fun hu=>k81 p12 p15 hu)
   let p17:=fun hu=>k220 hu p16
   let p18:=nn (fun hu=>k4 p11 hu p17)
   let p19:=fun hu=>k185 hu p18
   let p20:=fun hu=>k167 hu p8
   let p21:=fun hu=>k528 hu p20 p0
   let p22:=fun hu=>k151 hu p16
   let p23:=nn (fun hu=>k500 p2 hu p19 p21 p3 p22)
   let p24:=nn (fun hu=>k520 p1 hu p23 p15)
   let p25:=fun hu=>k275 hu p0
   let p26:=fun hu=>k204 hu p14
   let p27:=nn (fun hu=>k525 p23 hu p25 p3 p2 p5 p26 a2 p7)
   k28 p24 p27
  have k536:c 1 ≠ 2 → c 9 ≠ 2 → c 17 = 0 → c 10 ≠ 1 → c 11 ≠ 2 → c 16 ≠ 2 → c 1 ≠ 1 → c 45 ≠ 1 → c 19 ≠ 1 → c 12 = 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k239 a2 hu
   let p1:=nn (fun hu=>k81 p0 a7 hu)
   let p2:=fun hu=>k151 hu p1
   let p3:=nn (fun hu=>k500 a0 hu a6 a3 a5 p2)
   let p4:=nn (fun hu=>k520 a2 hu p3 a7)
   let p5:=nn (fun hu=>k525 p3 hu a4 a5 a0 a1 a8 a9 a10)
   k28 p4 p5
  have k537:c 5 = 1 → c 17 = 0 → c 10 ≠ 1 → c 16 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k365 a0 hu
   let p1:=fun hu=>k251 a0 hu
   let p2:=nn (fun hu=>k30 hu p1 a3)
   let p3:=fun hu=>k291 hu p2
   let p4:=nn (fun hu=>k17 p3 a2 hu)
   let p5:=fun hu=>k369 p4 hu
   let p6:=nn (fun hu=>k41 hu p0 p5)
   let p7:=fun hu=>k382 hu
   let p8:=fun hu=>k283 p4 hu
   let p9:=nn (fun hu=>k61 p7 hu p8)
   let p10:=fun hu=>k301 hu p9
   let p11:=fun hu=>k239 a1 hu
   let p12:=nn (fun hu=>k81 p11 a4 hu)
   let p13:=fun hu=>k151 hu p12
   let p14:=fun hu=>k256 a1 hu
   k472 p6 p10 p13 p14
  have k538:c 17 = 0 → c 10 ≠ 1 → c 16 ≠ 2 → c 5 ≠ 0 → c 1 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k537 hu a0 a1 a2 a5
   let p1:=nn (fun hu=>k9 a3 p0 hu)
   let p2:=fun hu=>k162 hu p1
   let p3:=fun hu=>k239 a0 hu
   let p4:=nn (fun hu=>k81 p3 a5 hu)
   let p5:=fun hu=>k151 hu p4
   let p6:=nn (fun hu=>k500 p2 hu a4 a1 a2 p5)
   let p7:=fun hu=>k367 hu p6
   let p8:=nn (fun hu=>k17 p7 a1 hu)
   let p9:=fun hu=>k382 hu
   let p10:=nn (fun hu=>k520 a0 hu p6 a5)
   let p11:=fun hu=>k301 p10 hu
   let p12:=nn (fun hu=>k61 p9 p11 hu)
   k283 p8 p12
  have k539:c 14 = 2 → c 17 ≠ 0 → c 21 = 1 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k124 hu a2
   let p1:=fun hu=>k329 a2 hu
   let p2:=fun hu=>k236 a3 hu
   let p3:=nn (fun hu=>k67 hu p1 p2)
   let p4:=fun hu=>k287 p3 hu
   let p5:=fun hu=>k379 a0 hu
   let p6:=fun hu=>k116 a3 hu
   let p7:=nn (fun hu=>k33 a1 hu p6)
   let p8:=fun hu=>k280 hu p7
   let p9:=fun hu=>k305 a0 hu
   let p10:=fun hu=>k441 hu p8 a1 p9
   let p11:=fun hu=>k422 hu p5 p10
   let p12:=fun hu=>k521 hu p11 p10 p8 p2
   let p13:=nn (fun hu=>k71 p4 p12 hu)
   let p14:=fun hu=>k174 hu p13
   let p15:=nn (fun hu=>k14 hu p0 p14)
   let p16:=fun hu=>k522 hu a1 a0 p14 a3 a4
   let p17:=fun hu=>k512 hu a4
   let p18:=nn (fun hu=>k101 hu p16 p17)
   k361 p15 p18
  have k540:c 14 = 0 → c 32 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 5 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=fun hu=>k303 a0 hu
   let p2:=nn (fun hu=>k62 p1 a1 hu)
   let p3:=fun hu=>k317 hu p2
   let p4:=nn (fun hu=>k500 hu p0 a5 a2 a3 p3)
   let p5:=fun hu=>k162 p4 hu
   let p6:=nn (fun hu=>k9 a4 hu p5)
   let p7:=fun hu=>k251 p6 hu
   let p8:=nn (fun hu=>k30 hu p7 a3)
   let p9:=fun hu=>k291 hu p8
   let p10:=fun hu=>k365 p6 hu
   let p11:=nn (fun hu=>k41 p0 p10 hu)
   let p12:=fun hu=>k369 hu p11
   k17 p9 a2 p12
  have k541:c 10 ≠ 1 → c 16 ≠ 2 → c 21 = 1 → c 45 ≠ 1 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k147 a2 hu
   let p1:=fun hu=>k183 a4 hu
   let p2:=nn (fun hu=>k85 hu p0 p1)
   let p3:=fun hu=>k370 hu p2
   let p4:=fun hu=>k382 hu
   let p5:=fun hu=>k153 hu a2
   let p6:=fun hu=>k538 hu a0 a1 p3 p5 a3
   let p7:=fun hu=>k116 a4 hu
   let p8:=nn (fun hu=>k33 p6 hu p7)
   let p9:=fun hu=>k257 p8 hu
   let p10:=fun hu=>k540 hu p9 a0 a1 p3 p5
   let p11:=fun hu=>k539 hu p6 a2 a4 a5
   let p12:=nn (fun hu=>k26 p10 hu p11)
   let p13:=fun hu=>k301 p12 hu
   let p14:=nn (fun hu=>k61 p4 p13 hu)
   let p15:=fun hu=>k283 hu p14
   let p16:=nn (fun hu=>k17 hu a0 p15)
   let p17:=fun hu=>k291 p16 hu
   let p18:=nn (fun hu=>k30 p17 hu a1)
   let p19:=fun hu=>k251 hu p18
   let p20:=fun hu=>k367 p16 hu
   let p21:=fun hu=>k138 p12 hu
   let p22:=nn (fun hu=>k41 p20 p21 hu)
   let p23:=fun hu=>k366 hu p22
   k9 p3 p19 p23
  have k542:c 41 ≠ 0 → c 12 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k535 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k44 a2 hu p0)
   let p2:=fun hu=>k147 p1 hu
   let p3:=nn (fun hu=>k439 a1 p2 a0 hu)
   let p4:=fun hu=>k272 hu p3
   let p5:=fun hu=>k113 a1 hu
   let p6:=nn (fun hu=>k76 a0 hu p5)
   let p7:=fun hu=>k209 p6 hu
   let p8:=nn (fun hu=>k541 hu p4 p1 p7 a1 a3)
   let p9:=nn (fun hu=>k528 p8 hu p3)
   let p10:=fun hu=>k167 p9 hu
   let p11:=fun hu=>k512 hu a3
   let p12:=nn (fun hu=>k101 hu p10 p11)
   let p13:=fun hu=>k176 hu p12
   let p14:=fun hu=>k329 p1 hu
   let p15:=fun hu=>k236 a1 hu
   let p16:=nn (fun hu=>k67 hu p14 p15)
   let p17:=fun hu=>k287 p16 hu
   let p18:=fun hu=>k361 hu p12
   let p19:=fun hu=>k124 hu p1
   let p20:=nn (fun hu=>k14 p18 p19 hu)
   let p21:=fun hu=>k174 p20 hu
   let p22:=nn (fun hu=>k71 p17 hu p21)
   let p23:=fun hu=>k260 p22 hu
   let p24:=nn (fun hu=>k91 p13 p23 hu)
   let p25:=fun hu=>k388 hu
   let p26:=fun hu=>k380 hu
   let p27:=fun hu=>k384 hu
   let p28:=fun hu=>k144 hu p8
   let p29:=nn (fun hu=>k8 p27 p28 hu)
   let p30:=fun hu=>k187 p29 hu
   let p31:=nn (fun hu=>k66 hu p26 p30)
   let p32:=fun hu=>k107 hu p31
   let p33:=fun hu=>k156 hu p9
   let p34:=nn (fun hu=>k12 p32 p33 hu)
   let p35:=fun hu=>k159 p34 hu
   let p36:=nn (fun hu=>k36 hu p25 p35)
   let p37:=fun hu=>k296 p36 hu
   let p38:=fun hu=>k299 hu p9
   let p39:=nn (fun hu=>k97 p37 p38 hu)
   k357 p24 p39
  have k543:c 53 = 1 → c 37 ≠ 0 → c 9 ≠ 1 → c 52 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k167 a0 hu
   let p1:=nn (fun hu=>k101 hu p0 a4)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k299 hu a0
   let p4:=nn (fun hu=>k97 a3 p3 hu)
   let p5:=fun hu=>k357 hu p4
   let p6:=nn (fun hu=>k91 p2 hu p5)
   let p7:=fun hu=>k260 hu p6
   let p8:=fun hu=>k361 hu p1
   let p9:=nn (fun hu=>k14 p8 a2 hu)
   let p10:=fun hu=>k174 p9 hu
   k71 a1 p7 p10
  have k544:c 53 = 0 → c 11 ≠ 1 → c 19 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=nn (fun hu=>k101 p0 hu a3)
   let p2:=fun hu=>k263 hu p1
   let p3:=fun hu=>k223 hu a0
   let p4:=nn (fun hu=>k18 p3 a1 hu)
   let p5:=fun hu=>k171 p4 hu
   k37 a2 p2 p5
  have k545:c 21 = 1 → c 53 = 1 → c 52 ≠ 0 → c 34 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k329 a0 hu
   let p1:=nn (fun hu=>k67 hu p0 a3)
   let p2:=fun hu=>k124 hu a0
   let p3:=nn (fun hu=>k543 a1 hu p2 a2 a4)
   k287 p1 p3
  have k546:c 10 = 1 → c 16 ≠ 2 → c 45 ≠ 0 → c 19 ≠ 0 → c 34 ≠ 2 → c 12 ≠ 0 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k485 a0 hu a1)
   let p1:=fun hu=>k109 hu p0
   let p2:=fun hu=>k544 hu p1 a3 a7
   let p3:=fun hu=>k380 hu
   let p4:=fun hu=>k384 hu
   let p5:=fun hu=>k144 hu a0
   let p6:=nn (fun hu=>k8 p4 p5 hu)
   let p7:=fun hu=>k187 p6 hu
   let p8:=nn (fun hu=>k66 hu p3 p7)
   let p9:=fun hu=>k107 hu p8
   let p10:=fun hu=>k216 hu p0
   let p11:=nn (fun hu=>k12 p9 p10 hu)
   let p12:=fun hu=>k157 p11 hu
   let p13:=nn (fun hu=>k99 p2 hu p12)
   let p14:=fun hu=>k388 hu
   let p15:=fun hu=>k159 p11 hu
   let p16:=nn (fun hu=>k36 hu p14 p15)
   let p17:=fun hu=>k296 p16 hu
   let p18:=fun hu=>k545 hu p13 p17 a4 a7
   let p19:=nn (fun hu=>k44 a6 p18 hu)
   let p20:=fun hu=>k154 hu p19
   let p21:=fun hu=>k368 a0 hu
   let p22:=fun hu=>k292 a0 hu
   let p23:=nn (fun hu=>k30 hu p22 a1)
   let p24:=fun hu=>k250 hu p23
   let p25:=fun hu=>k399 hu p20 p21 p24
   let p26:=fun hu=>k167 p13 hu
   let p27:=nn (fun hu=>k101 hu p26 a7)
   let p28:=fun hu=>k361 hu p27
   let p29:=fun hu=>k125 hu p19
   let p30:=nn (fun hu=>k14 p28 hu p29)
   let p31:=fun hu=>k194 hu p30
   k398 p25 a4 p20 a0 a2 a5 p31
  have k547:c 26 ≠ 2 → c 11 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 51 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k531 hu a2 a3
   let p1:=nn (fun hu=>k50 hu p0 a0)
   let p2:=fun hu=>k108 hu p1
   let p3:=nn (fun hu=>k18 p2 a1 hu)
   let p4:=fun hu=>k418 hu a2 a0
   let p5:=nn (fun hu=>k30 p4 hu a3)
   let p6:=fun hu=>k271 p5 hu
   let p7:=nn (fun hu=>k95 a4 p6 hu)
   k275 p3 p7
  have k548:c 21 = 2 → c 53 = 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 51 ≠ 0 → c 45 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k156 hu a1
   let p1:=fun hu=>k224 hu a1
   let p2:=nn (fun hu=>k547 hu p1 a2 a3 a4)
   let p3:=fun hu=>k217 hu p2
   let p4:=nn (fun hu=>k12 hu p0 p3)
   let p5:=fun hu=>k158 p4 hu
   let p6:=fun hu=>k388 hu
   let p7:=nn (fun hu=>k36 p5 p6 hu)
   let p8:=fun hu=>k297 p7 hu
   let p9:=fun hu=>k167 a1 hu
   let p10:=fun hu=>k480 a1 hu a7
   let p11:=nn (fun hu=>k101 hu p9 p10)
   let p12:=fun hu=>k176 hu p11
   let p13:=fun hu=>k361 hu p11
   let p14:=fun hu=>k125 hu a0
   let p15:=nn (fun hu=>k14 p13 hu p14)
   let p16:=fun hu=>k173 p15 hu
   let p17:=fun hu=>k116 a6 hu
   let p18:=fun hu=>k194 hu p15
   let p19:=fun hu=>k154 hu a0
   let p20:=fun hu=>k417 hu a5 p17 p18 p19
   let p21:=nn (fun hu=>k514 hu p8 p12 p16 p20 a6)
   let p22:=fun hu=>k51 hu p2
   let p23:=fun hu=>k532 a2 p0 p22 p16 p12 hu a3 a4 p14 a6 a7
   let p24:=nn (fun hu=>k33 p23 hu p17)
   k526 p21 p20 p24 a7
  have k549:c 53 = 1 → c 16 ≠ 2 → c 12 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k542 hu a2 a3 a4)
   let p1:=fun hu=>k208 p0 hu
   let p2:=fun hu=>k203 hu p0
   let p3:=fun hu=>k236 a2 hu
   let p4:=fun hu=>k21 hu a2
   let p5:=fun hu=>k480 a0 hu a4
   let p6:=fun hu=>k546 hu a1 p1 p2 p3 p4 a3 p5
   let p7:=fun hu=>k284 p0 hu
   let p8:=fun hu=>k548 hu a0 p6 a1 p7 p1 a2 a4
   let p9:=nn (fun hu=>k44 a3 hu p8)
   let p10:=fun hu=>k147 p9 hu
   let p11:=fun hu=>k183 a2 hu
   let p12:=nn (fun hu=>k85 hu p10 p11)
   let p13:=fun hu=>k370 hu p12
   let p14:=nn (fun hu=>k541 p6 a1 p9 hu a2 a4)
   let p15:=fun hu=>k219 hu p14
   let p16:=fun hu=>k167 a0 hu
   let p17:=nn (fun hu=>k101 hu p16 p5)
   let p18:=fun hu=>k361 hu p17
   let p19:=fun hu=>k124 hu p9
   let p20:=nn (fun hu=>k14 p18 p19 hu)
   let p21:=fun hu=>k195 hu p20
   let p22:=nn (fun hu=>k4 hu p15 p21)
   let p23:=fun hu=>k184 hu p22
   let p24:=fun hu=>k153 hu p9
   let p25:=nn (fun hu=>k2 p23 p24 hu)
   let p26:=fun hu=>k162 p25 hu
   let p27:=nn (fun hu=>k9 p13 hu p26)
   let p28:=fun hu=>k251 p27 hu
   let p29:=nn (fun hu=>k30 hu p28 a1)
   let p30:=fun hu=>k291 hu p29
   let p31:=fun hu=>k150 hu p14
   let p32:=fun hu=>k325 p25 hu
   let p33:=nn (fun hu=>k54 hu p31 p32)
   let p34:=fun hu=>k253 hu p33
   let p35:=fun hu=>k365 p27 hu
   let p36:=nn (fun hu=>k41 p34 p35 hu)
   let p37:=fun hu=>k369 hu p36
   k17 p30 p6 p37
  have k550:c 1 = 2 → c 5 ≠ 0 → c 28 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=nn (fun hu=>k9 a1 hu p0)
   let p2:=fun hu=>k251 p1 hu
   let p3:=nn (fun hu=>k30 hu p2 a4)
   let p4:=fun hu=>k291 hu p3
   let p5:=fun hu=>k325 a0 hu
   let p6:=nn (fun hu=>k54 hu a2 p5)
   let p7:=fun hu=>k253 hu p6
   let p8:=fun hu=>k365 p1 hu
   let p9:=nn (fun hu=>k41 p7 p8 hu)
   let p10:=fun hu=>k369 hu p9
   k17 p4 a3 p10
  have k551:c 21 = 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 19 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k124 hu a0
   let p1:=fun hu=>k153 hu a0
   let p2:=fun hu=>k147 a0 hu
   let p3:=fun hu=>k183 a4 hu
   let p4:=nn (fun hu=>k85 hu p2 p3)
   let p5:=fun hu=>k370 hu p4
   let p6:=nn (fun hu=>k541 a1 a2 a0 hu a4 a5)
   let p7:=fun hu=>k150 hu p6
   let p8:=fun hu=>k550 hu p5 p7 a1 a2
   let p9:=nn (fun hu=>k2 hu p1 p8)
   let p10:=fun hu=>k184 p9 hu
   let p11:=fun hu=>k219 hu p6
   let p12:=nn (fun hu=>k4 p10 p11 hu)
   let p13:=fun hu=>k195 p12 hu
   let p14:=nn (fun hu=>k14 hu p0 p13)
   let p15:=fun hu=>k361 p14 hu
   let p16:=fun hu=>k308 p12 hu
   let p17:=nn (fun hu=>k37 a3 hu p16)
   let p18:=fun hu=>k263 p17 hu
   let p19:=fun hu=>k512 hu a5
   k101 p15 p18 p19
  have k552:c 19 = 1 → c 17 = 0 → c 32 ≠ 0 → c 9 ≠ 2 → c 53 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 51 ≠ 0 → c 19 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k170 hu a0
   let p1:=fun hu=>k512 hu a10
   let p2:=fun hu=>k544 hu p0 a8 p1
   let p3:=nn (fun hu=>k99 p2 a4 hu)
   let p4:=fun hu=>k300 hu p3
   let p5:=fun hu=>k263 a0 hu
   let p6:=nn (fun hu=>k101 hu p5 p1)
   let p7:=fun hu=>k176 hu p6
   let p8:=fun hu=>k361 hu p6
   let p9:=nn (fun hu=>k14 p8 hu a3)
   let p10:=fun hu=>k173 p9 hu
   let p11:=nn (fun hu=>k514 hu p4 p7 p10 a2 a9)
   let p12:=fun hu=>k276 p11 hu
   let p13:=nn (fun hu=>k476 a1 a7 a6 a5 hu p12 p10 a3)
   let p14:=fun hu=>k196 p11 hu
   let p15:=nn (fun hu=>k73 p14 a10 hu)
   k106 p13 p15
  have k553:c 45 = 1 → c 1 ≠ 2 → c 9 ≠ 2 → c 53 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 51 ≠ 0 → c 45 ≠ 0 → c 19 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k240 hu a0
   let p1:=fun hu=>k116 a9 hu
   let p2:=nn (fun hu=>k33 hu p0 p1)
   let p3:=fun hu=>k219 hu a0
   let p4:=fun hu=>k417 hu a7 p1 p3 a1
   let p5:=fun hu=>k552 hu p2 p4 a2 a3 a4 a5 a6 a8 a9 a10
   let p6:=nn (fun hu=>k37 a8 p5 hu)
   let p7:=fun hu=>k308 hu p6
   let p8:=nn (fun hu=>k4 hu p3 p7)
   let p9:=fun hu=>k193 p8 hu
   let p10:=nn (fun hu=>k14 p9 hu a2)
   let p11:=fun hu=>k362 p10 hu
   let p12:=fun hu=>k512 hu a10
   let p13:=nn (fun hu=>k101 hu p11 p12)
   let p14:=fun hu=>k166 hu p13
   let p15:=nn (fun hu=>k99 p14 a3 hu)
   let p16:=fun hu=>k300 hu p15
   let p17:=fun hu=>k176 hu p13
   let p18:=fun hu=>k173 p10 hu
   let p19:=nn (fun hu=>k514 hu p16 p17 p18 p4 a9)
   let p20:=fun hu=>k276 p19 hu
   let p21:=nn (fun hu=>k476 p2 a6 a5 a4 hu p20 p18 a2)
   let p22:=fun hu=>k196 p19 hu
   let p23:=nn (fun hu=>k73 p22 a10 hu)
   k106 p21 p23
  have k554:c 9 = 1 → c 1 ≠ 2 → c 9 ≠ 2 → c 53 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 51 ≠ 0 → c 45 ≠ 0 → c 12 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=fun hu=>k512 hu a9
   let p2:=nn (fun hu=>k101 hu p0 p1)
   let p3:=fun hu=>k166 hu p2
   let p4:=nn (fun hu=>k99 p3 a3 hu)
   let p5:=fun hu=>k300 hu p4
   let p6:=fun hu=>k176 hu p2
   let p7:=fun hu=>k173 a0 hu
   let p8:=fun hu=>k116 a8 hu
   let p9:=fun hu=>k194 hu a0
   let p10:=fun hu=>k417 hu a7 p8 p9 a1
   let p11:=nn (fun hu=>k514 hu p5 p6 p7 p10 a8)
   let p12:=fun hu=>k526 p11 p10 hu a9
   let p13:=nn (fun hu=>k33 hu p12 p8)
   let p14:=fun hu=>k276 p11 hu
   let p15:=nn (fun hu=>k476 p13 a6 a5 a4 hu p14 p7 a2)
   let p16:=fun hu=>k196 p11 hu
   let p17:=nn (fun hu=>k73 p16 a9 hu)
   k106 p15 p17
  have k555:c 16 ≠ 2 → c 12 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k542 hu a1 a2 a3)
   let p1:=fun hu=>k208 p0 hu
   let p2:=fun hu=>k203 hu p0
   let p3:=fun hu=>k236 a1 hu
   let p4:=fun hu=>k21 hu a1
   let p5:=fun hu=>k512 hu a3
   let p6:=fun hu=>k546 hu a0 p1 p2 p3 p4 a2 p5
   let p7:=fun hu=>k551 hu p6 a0 p2 a1 a3
   let p8:=nn (fun hu=>k44 a2 p7 hu)
   let p9:=fun hu=>k154 hu p8
   let p10:=fun hu=>k125 hu p8
   let p11:=fun hu=>k549 hu a0 a1 a2 a3
   let p12:=fun hu=>k284 p0 hu
   let p13:=fun hu=>k554 hu p9 p10 p11 p6 a0 p12 p1 a1 a3
   let p14:=nn (fun hu=>k14 hu p13 p10)
   let p15:=fun hu=>k361 p14 hu
   let p16:=nn (fun hu=>k101 p15 hu p5)
   let p17:=fun hu=>k263 hu p16
   let p18:=nn (fun hu=>k37 p2 p17 hu)
   let p19:=fun hu=>k171 hu p18
   let p20:=fun hu=>k193 hu p14
   let p21:=fun hu=>k553 hu p9 p10 p11 p6 a0 p12 p1 p2 a1 a3
   let p22:=nn (fun hu=>k81 p1 p21 hu)
   let p23:=fun hu=>k220 hu p22
   let p24:=nn (fun hu=>k4 p20 hu p23)
   let p25:=fun hu=>k185 hu p24
   let p26:=fun hu=>k536 p9 p10 hu p6 p19 a0 p25 p21 p17 a1 p5
   let p27:=fun hu=>k151 hu p22
   let p28:=nn (fun hu=>k500 p9 hu p25 p6 a0 p27)
   let p29:=nn (fun hu=>k525 p28 hu p19 a0 p9 p10 p17 a1 p5)
   k522 p16 p26 p29 p10 a1 a3
  have k556:c 2 = 1 → c 11 ≠ 1 → c 26 ≠ 2 → c 19 ≠ 0 → c 34 ≠ 2 → c 21 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k544 hu a1 a3 a6
   let p1:=fun hu=>k380 hu
   let p2:=fun hu=>k384 hu
   let p3:=fun hu=>k307 a0 hu
   let p4:=nn (fun hu=>k37 a3 p3 hu)
   let p5:=fun hu=>k171 hu p4
   let p6:=nn (fun hu=>k18 hu a1 p5)
   let p7:=fun hu=>k108 p6 hu
   let p8:=nn (fun hu=>k50 p7 hu a2)
   let p9:=fun hu=>k321 hu p8
   let p10:=nn (fun hu=>k8 p2 p9 hu)
   let p11:=fun hu=>k187 p10 hu
   let p12:=nn (fun hu=>k66 hu p1 p11)
   let p13:=fun hu=>k107 hu p12
   let p14:=fun hu=>k216 hu p8
   let p15:=nn (fun hu=>k12 p13 p14 hu)
   let p16:=fun hu=>k157 p15 hu
   let p17:=nn (fun hu=>k99 p0 hu p16)
   let p18:=fun hu=>k194 a0 hu
   let p19:=fun hu=>k388 hu
   let p20:=fun hu=>k159 p15 hu
   let p21:=nn (fun hu=>k36 hu p19 p20)
   let p22:=fun hu=>k296 p21 hu
   let p23:=nn (fun hu=>k543 p17 hu p18 p22 a6)
   let p24:=fun hu=>k172 hu p23
   let p25:=fun hu=>k545 hu p17 p22 a4 a6
   let p26:=nn (fun hu=>k44 a5 p25 hu)
   let p27:=fun hu=>k125 hu p26
   k14 p24 p18 p27
  have k557:c 7 = 0 → c 26 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k384 hu
   let p1:=fun hu=>k215 a0 hu
   let p2:=nn (fun hu=>k50 p1 hu a1)
   let p3:=fun hu=>k321 hu p2
   let p4:=fun hu=>k107 a0 hu
   let p5:=fun hu=>k380 hu
   let p6:=nn (fun hu=>k66 p4 p5 hu)
   let p7:=fun hu=>k187 hu p6
   k8 p0 p3 p7
  have k558:c 7 = 2 → c 21 = 1 → c 53 ≠ 0 → c 34 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=nn (fun hu=>k99 a2 hu p0)
   let p2:=fun hu=>k329 a1 hu
   let p3:=nn (fun hu=>k67 hu p2 a3)
   let p4:=fun hu=>k287 p3 hu
   let p5:=fun hu=>k124 hu a1
   let p6:=fun hu=>k388 hu
   let p7:=fun hu=>k159 a0 hu
   let p8:=nn (fun hu=>k36 hu p6 p7)
   let p9:=fun hu=>k296 p8 hu
   k543 p1 p4 p5 p9 a4
  have k559:c 7 = 1 → c 53 ≠ 0 → c 11 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k216 a0 hu
   let p1:=nn (fun hu=>k50 hu p0 a3)
   let p2:=fun hu=>k108 hu p1
   let p3:=fun hu=>k156 a0 hu
   let p4:=nn (fun hu=>k99 a1 p3 hu)
   let p5:=fun hu=>k225 hu p4
   k18 p2 a2 p5
  have k560:c 12 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k555 hu a0 a1 a2)
   let p1:=fun hu=>k349 p0 hu
   let p2:=fun hu=>k557 hu p1
   let p3:=nn (fun hu=>k542 hu a0 a1 a2)
   let p4:=fun hu=>k284 p3 hu
   let p5:=fun hu=>k272 p0 hu
   let p6:=nn (fun hu=>k95 p4 hu p5)
   let p7:=fun hu=>k274 hu p6
   let p8:=fun hu=>k203 hu p3
   let p9:=fun hu=>k512 hu a2
   let p10:=fun hu=>k544 hu p7 p8 p9
   let p11:=fun hu=>k559 hu p10 p7 p1
   let p12:=nn (fun hu=>k12 p2 p11 hu)
   let p13:=fun hu=>k236 a0 hu
   let p14:=fun hu=>k558 p12 hu p10 p13 p9
   let p15:=nn (fun hu=>k44 a1 p14 hu)
   let p16:=fun hu=>k154 hu p15
   let p17:=fun hu=>k199 hu p6
   let p18:=fun hu=>k183 a0 hu
   let p19:=nn (fun hu=>k85 hu p17 p18)
   let p20:=fun hu=>k370 hu p19
   let p21:=fun hu=>k252 hu p0
   let p22:=nn (fun hu=>k9 p20 hu p21)
   let p23:=fun hu=>k365 p22 hu
   let p24:=fun hu=>k399 hu p16 p23 p20
   let p25:=fun hu=>k21 hu a0
   let p26:=fun hu=>k31 hu p0
   let p27:=fun hu=>k556 hu p7 p1 p8 p13 a1 p9
   let p28:=nn (fun hu=>k419 p19 p20 p25 p13 p26 hu p27 p16 a1 p5)
   let p29:=fun hu=>k208 p3 hu
   k398 p24 p13 p16 p28 p29 p25 p27
  have k561:c 34 ≠ 2 → c 46 ≠ 1 → c 16 = 2 → c 53 ≠ 0 → c 19 ≠ 0 → c 7 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k512 hu a7
   let p2:=fun hu=>k558 a5 hu a3 a0 p1
   let p3:=nn (fun hu=>k44 a6 p2 hu)
   let p4:=fun hu=>k148 p3 hu
   let p5:=nn (fun hu=>k85 hu a1 p4)
   let p6:=fun hu=>k370 hu p5
   let p7:=fun hu=>k414 hu a1 a0 a6
   let p8:=fun hu=>k31 hu a2
   let p9:=fun hu=>k157 a5 hu
   let p10:=nn (fun hu=>k99 a3 hu p9)
   let p11:=fun hu=>k224 hu p10
   let p12:=fun hu=>k217 a5 hu
   let p13:=fun hu=>k556 hu p11 p12 a4 a0 a6 p1
   let p14:=fun hu=>k154 hu p3
   let p15:=fun hu=>k272 a2 hu
   let p16:=nn (fun hu=>k419 p5 p6 p7 a0 p8 hu p13 p14 a6 p15)
   let p17:=fun hu=>k282 p16 hu
   let p18:=nn (fun hu=>k61 p0 p17 hu)
   let p19:=fun hu=>k252 hu a2
   let p20:=nn (fun hu=>k9 p6 hu p19)
   let p21:=fun hu=>k365 p20 hu
   let p22:=fun hu=>k399 hu p14 p21 p6
   let p23:=nn (fun hu=>k398 p22 a0 p14 p16 hu p7 p13)
   let p24:=fun hu=>k208 hu p23
   let p25:=fun hu=>k82 p23 hu
   let p26:=fun hu=>k440 p18 hu a0 p24 p6 p25 a6 p15
   let p27:=fun hu=>k239 hu p23
   let p28:=fun hu=>k560 hu a6 a7
   let p29:=fun hu=>k446 a0 p27 p28 a1 hu p24 p22 a6
   k41 p26 p21 p29
  have k562:c 2 = 1 → c 17 ≠ 0 → c 41 ≠ 1 → c 19 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k307 a0 hu
   let p1:=nn (fun hu=>k37 a3 p0 hu)
   let p2:=fun hu=>k205 p1 hu
   let p3:=nn (fun hu=>k76 hu a2 p2)
   let p4:=fun hu=>k111 hu p3
   let p5:=nn (fun hu=>k19 p4 hu a4)
   let p6:=fun hu=>k115 p5 hu
   let p7:=fun hu=>k208 p3 hu
   let p8:=fun hu=>k219 a0 hu
   let p9:=nn (fun hu=>k81 p7 p8 hu)
   let p10:=fun hu=>k241 hu p9
   k33 a1 p6 p10
  have k563:c 17 = 2 → c 28 ≠ 2 → c 45 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k258 a0 hu
   let p1:=nn (fun hu=>k62 hu a3 p0)
   let p2:=fun hu=>k315 hu p1
   let p3:=fun hu=>k241 a0 hu
   let p4:=nn (fun hu=>k81 a2 hu p3)
   let p5:=fun hu=>k150 hu p4
   k54 p2 p5 a1
  have k564:c 51 = 1 → c 16 = 2 → c 53 ≠ 0 → c 19 ≠ 0 → c 7 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k157 a4 hu
   let p1:=nn (fun hu=>k99 a2 hu p0)
   let p2:=fun hu=>k199 hu a0
   let p3:=nn (fun hu=>k561 hu p2 a1 a2 a3 a4 a5 a6)
   let p4:=fun hu=>k330 hu p3
   let p5:=nn (fun hu=>k44 a5 hu p4)
   let p6:=fun hu=>k124 hu p5
   let p7:=fun hu=>k388 hu
   let p8:=fun hu=>k159 a4 hu
   let p9:=nn (fun hu=>k36 hu p7 p8)
   let p10:=fun hu=>k296 p9 hu
   let p11:=fun hu=>k512 hu a6
   let p12:=nn (fun hu=>k543 p1 hu p6 p10 p11)
   let p13:=fun hu=>k72 p12 hu
   let p14:=fun hu=>k299 hu p1
   let p15:=nn (fun hu=>k97 p10 p14 hu)
   let p16:=fun hu=>k357 hu p15
   let p17:=fun hu=>k481 hu p10 p16
   let p18:=fun hu=>k421 hu p13 p17 p16
   let p19:=fun hu=>k68 hu p3
   let p20:=fun hu=>k487 hu p18 p13 p19
   let p21:=fun hu=>k192 hu p3
   let p22:=nn (fun hu=>k23 hu p20 p21)
   let p23:=fun hu=>k279 p22 hu
   let p24:=fun hu=>k285 hu a0
   let p25:=fun hu=>k560 hu a5 a6
   let p26:=fun hu=>k562 hu p23 p24 a3 p25
   let p27:=fun hu=>k167 p1 hu
   let p28:=nn (fun hu=>k101 hu p27 p11)
   let p29:=fun hu=>k361 hu p28
   let p30:=nn (fun hu=>k14 p29 p6 hu)
   let p31:=fun hu=>k195 hu p30
   let p32:=nn (fun hu=>k4 hu p26 p31)
   let p33:=fun hu=>k184 hu p32
   let p34:=fun hu=>k153 hu p5
   let p35:=nn (fun hu=>k2 p33 p34 hu)
   let p36:=fun hu=>k325 p35 hu
   let p37:=fun hu=>k218 p32 hu
   let p38:=fun hu=>k460 hu p23 p20 p18 p17 a6
   let p39:=fun hu=>k563 hu p36 p37 p38
   let p40:=nn (fun hu=>k33 p23 hu p39)
   let p41:=fun hu=>k115 hu p40
   let p42:=nn (fun hu=>k19 hu p41 p25)
   let p43:=fun hu=>k111 p42 hu
   let p44:=fun hu=>k240 p40 hu
   let p45:=nn (fun hu=>k81 p37 p44 hu)
   let p46:=fun hu=>k210 hu p45
   k76 p43 p24 p46
  have k565:c 1 ≠ 0 → c 17 ≠ 0 → c 45 = 1 → c 16 = 2 → c 53 ≠ 0 → c 19 ≠ 0 → c 7 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k157 a6 hu
   let p1:=nn (fun hu=>k99 a4 hu p0)
   let p2:=fun hu=>k167 p1 hu
   let p3:=fun hu=>k512 hu a8
   let p4:=nn (fun hu=>k101 hu p2 p3)
   let p5:=fun hu=>k176 hu p4
   let p6:=fun hu=>k388 hu
   let p7:=fun hu=>k159 a6 hu
   let p8:=nn (fun hu=>k36 hu p6 p7)
   let p9:=fun hu=>k296 p8 hu
   let p10:=fun hu=>k299 hu p1
   let p11:=nn (fun hu=>k97 p9 p10 hu)
   let p12:=fun hu=>k357 hu p11
   let p13:=nn (fun hu=>k91 p5 hu p12)
   let p14:=fun hu=>k260 hu p13
   let p15:=fun hu=>k481 hu p9 p12
   let p16:=fun hu=>k421 hu p14 p15 p12
   let p17:=fun hu=>k219 hu a2
   let p18:=fun hu=>k564 hu a3 a4 a5 a6 a7 a8
   let p19:=fun hu=>k272 a3 hu
   let p20:=nn (fun hu=>k95 hu p18 p19)
   let p21:=fun hu=>k198 hu p20
   let p22:=fun hu=>k273 hu p20
   let p23:=fun hu=>k224 hu p1
   let p24:=nn (fun hu=>k18 p22 p23 hu)
   let p25:=fun hu=>k171 p24 hu
   let p26:=fun hu=>k456 hu p16 p17 p14 a0 p21 p19 p15 p25 a8
   let p27:=nn (fun hu=>k457 a1 a2 hu p26 p16 a0 p21 p19 p15 p12 a8)
   let p28:=nn (fun hu=>k487 p27 p16 p14 hu)
   let p29:=fun hu=>k234 hu p28
   let p30:=nn (fun hu=>k561 p26 hu a3 a4 a5 a6 a7 a8)
   let p31:=fun hu=>k182 hu p30
   let p32:=fun hu=>k560 hu a7 a8
   k19 p29 p31 p32
  have k566:c 1 = 0 → c 16 = 2 → c 53 ≠ 0 → c 19 ≠ 0 → c 7 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k184 a0 hu
   let p1:=fun hu=>k564 hu a1 a2 a3 a4 a5 a6
   let p2:=fun hu=>k272 a1 hu
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k273 hu p3
   let p5:=fun hu=>k157 a4 hu
   let p6:=nn (fun hu=>k99 a2 hu p5)
   let p7:=fun hu=>k224 hu p6
   let p8:=nn (fun hu=>k18 p4 p7 hu)
   let p9:=fun hu=>k171 p8 hu
   let p10:=nn (fun hu=>k37 a3 hu p9)
   let p11:=fun hu=>k307 hu p10
   let p12:=fun hu=>k167 p6 hu
   let p13:=fun hu=>k512 hu a6
   let p14:=nn (fun hu=>k101 hu p12 p13)
   let p15:=fun hu=>k361 hu p14
   let p16:=fun hu=>k160 a0 hu
   let p17:=fun hu=>k32 hu a1
   let p18:=fun hu=>k410 hu p16 p17 p2
   let p19:=nn (fun hu=>k561 hu p18 a1 a2 a3 a4 a5 a6)
   let p20:=fun hu=>k330 hu p19
   let p21:=nn (fun hu=>k44 a5 hu p20)
   let p22:=fun hu=>k124 hu p21
   let p23:=nn (fun hu=>k14 p15 p22 hu)
   let p24:=fun hu=>k195 hu p23
   k4 p0 p11 p24
  have k567:c 16 = 2 → c 53 ≠ 0 → c 19 ≠ 0 → c 7 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k566 hu a0 a1 a2 a3 a4 a5
   let p1:=fun hu=>k157 a3 hu
   let p2:=nn (fun hu=>k99 a1 hu p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k512 hu a5
   let p5:=nn (fun hu=>k101 hu p3 p4)
   let p6:=fun hu=>k176 hu p5
   let p7:=fun hu=>k388 hu
   let p8:=fun hu=>k159 a3 hu
   let p9:=nn (fun hu=>k36 hu p7 p8)
   let p10:=fun hu=>k296 p9 hu
   let p11:=fun hu=>k299 hu p2
   let p12:=nn (fun hu=>k97 p10 p11 hu)
   let p13:=fun hu=>k357 hu p12
   let p14:=nn (fun hu=>k91 p6 hu p13)
   let p15:=fun hu=>k260 hu p14
   let p16:=fun hu=>k481 hu p10 p13
   let p17:=fun hu=>k421 hu p15 p16 p13
   let p18:=fun hu=>k564 hu a0 a1 a2 a3 a4 a5
   let p19:=fun hu=>k272 a0 hu
   let p20:=nn (fun hu=>k95 hu p18 p19)
   let p21:=fun hu=>k273 hu p20
   let p22:=fun hu=>k224 hu p2
   let p23:=nn (fun hu=>k18 p21 p22 hu)
   let p24:=fun hu=>k171 p23 hu
   let p25:=nn (fun hu=>k37 a2 hu p24)
   let p26:=fun hu=>k307 hu p25
   let p27:=fun hu=>k198 hu p20
   let p28:=fun hu=>k456 hu p17 p26 p15 p0 p27 p19 p16 p24 a5
   let p29:=nn (fun hu=>k561 p28 hu a0 a1 a2 a3 a4 a5)
   let p30:=fun hu=>k182 hu p29
   let p31:=fun hu=>k560 hu a4 a5
   let p32:=nn (fun hu=>k19 hu p30 p31)
   let p33:=fun hu=>k114 p32 hu
   let p34:=fun hu=>k565 p0 p33 hu a0 a1 a2 a3 a4 a5
   let p35:=fun hu=>k284 hu p20
   let p36:=fun hu=>k407 hu p35 p26 p24
   let p37:=nn (fun hu=>k81 hu p34 p36)
   let p38:=fun hu=>k443 p33 p30 hu p28 p16 p13 a5
   let p39:=fun hu=>k234 p32 hu
   let p40:=fun hu=>k487 hu p17 p15 p39
   let p41:=nn (fun hu=>k454 p37 p38 hu p40 p17 p26 p0 p27 p19 p16 a5)
   k460 p41 p33 p40 p17 p16 a5
  have k568:c 51 ≠ 2 → c 1 ≠ 0 → c 13 ≠ 1 → c 14 ≠ 2 → c 51 ≠ 1 → c 46 ≠ 0 → c 2 ≠ 1 → c 17 ≠ 0 → c 45 ≠ 1 → c 30 ≠ 2 → c 24 ≠ 0 → c 11 ≠ 1 → c 12 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=fun hu=>k460 hu a7 a2 a9 a10 a13
   let p1:=fun hu=>k454 hu a3 p0 a2 a9 a6 a1 a5 a0 a10 a13
   let p2:=nn (fun hu=>k95 hu a4 a0)
   let p3:=fun hu=>k284 hu p2
   let p4:=fun hu=>k273 hu p2
   let p5:=nn (fun hu=>k18 p4 a11 hu)
   let p6:=fun hu=>k171 p5 hu
   let p7:=fun hu=>k407 hu p3 a6 p6
   k81 p1 a8 p7
  have k569:c 51 = 2 → c 46 ≠ 0 → c 9 = 1 → c 1 ≠ 2 → c 2 ≠ 1 → c 45 ≠ 1 → c 16 ≠ 2 → c 11 ≠ 1 → c 26 ≠ 2 → c 12 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k477 a0 a1 a9 hu)
   let p1:=fun hu=>k204 hu p0
   let p2:=nn (fun hu=>k517 a2 hu p1 a10)
   let p3:=fun hu=>k218 p2 hu
   let p4:=fun hu=>k96 hu a0
   let p5:=nn (fun hu=>k547 a8 a7 hu a6 p4)
   let p6:=fun hu=>k533 p5 hu a6 a3
   let p7:=fun hu=>k392 hu p6 a3 a4
   k81 p3 a5 p7
  have k570:c 46 = 1 → c 9 = 1 → c 1 ≠ 2 → c 34 ≠ 2 → c 2 ≠ 1 → c 17 ≠ 0 → c 45 ≠ 1 → c 16 ≠ 2 → c 37 ≠ 1 → c 24 ≠ 0 → c 49 ≠ 2 → c 11 ≠ 1 → c 26 ≠ 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
   let p0:=fun hu=>k182 hu a0
   let p1:=fun hu=>k443 a5 p0 hu a3 a9 a10 a14
   let p2:=fun hu=>k421 hu a8 a9 a10
   let p3:=fun hu=>k560 hu a13 a14
   let p4:=nn (fun hu=>k19 hu p0 p3)
   let p5:=fun hu=>k234 p4 hu
   let p6:=fun hu=>k487 hu p2 a8 p5
   let p7:=fun hu=>k371 hu a0
   let p8:=fun hu=>k199 a0 hu
   let p9:=fun hu=>k86 hu a0
   let p10:=fun hu=>k512 hu a14
   let p11:=fun hu=>k569 hu p9 a1 a2 a4 a6 a7 a11 a12 p3 p10
   let p12:=nn (fun hu=>k95 hu p8 p11)
   let p13:=fun hu=>k270 hu p12
   let p14:=nn (fun hu=>k30 p13 hu a7)
   let p15:=fun hu=>k292 hu p14
   let p16:=nn (fun hu=>k568 p11 hu p6 p1 p8 p9 a4 a5 a6 p2 a9 a11 p3 a14)
   let p17:=fun hu=>k323 p16 hu
   let p18:=fun hu=>k392 hu p17 a2 a4
   k507 a2 p1 a5 a6 p6 p2 p7 p15 p18 a9 a14
  have k571:c 34 ≠ 2 → c 2 ≠ 1 → c 17 ≠ 0 → c 45 ≠ 1 → c 53 ≠ 0 → c 19 ≠ 0 → c 7 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k217 a6 hu
   let p2:=fun hu=>k157 a6 hu
   let p3:=nn (fun hu=>k99 a4 hu p2)
   let p4:=fun hu=>k224 hu p3
   let p5:=fun hu=>k567 hu a4 a5 a6 a7 a8
   let p6:=fun hu=>k167 p3 hu
   let p7:=fun hu=>k512 hu a8
   let p8:=nn (fun hu=>k101 hu p6 p7)
   let p9:=fun hu=>k361 hu p8
   let p10:=fun hu=>k558 a6 hu a4 a0 p7
   let p11:=nn (fun hu=>k44 a7 p10 hu)
   let p12:=fun hu=>k125 hu p11
   let p13:=nn (fun hu=>k14 p9 hu p12)
   let p14:=fun hu=>k154 hu p11
   let p15:=fun hu=>k173 p13 hu
   let p16:=fun hu=>k388 hu
   let p17:=fun hu=>k159 a6 hu
   let p18:=nn (fun hu=>k36 hu p16 p17)
   let p19:=fun hu=>k296 p18 hu
   let p20:=fun hu=>k299 hu p3
   let p21:=nn (fun hu=>k97 p19 p20 hu)
   let p22:=fun hu=>k357 hu p21
   let p23:=fun hu=>k481 hu p19 p22
   let p24:=fun hu=>k570 hu p13 p14 a0 a1 a2 a3 p5 p15 p23 p22 p4 p1 a7 a8
   let p25:=fun hu=>k148 p11 hu
   let p26:=nn (fun hu=>k85 hu p24 p25)
   let p27:=fun hu=>k198 p26 hu
   let p28:=nn (fun hu=>k547 p1 p4 hu p5 p27)
   let p29:=fun hu=>k282 p28 hu
   let p30:=nn (fun hu=>k61 p0 p29 hu)
   let p31:=fun hu=>k368 p28 hu
   let p32:=fun hu=>k560 hu a7 a8
   let p33:=fun hu=>k181 hu p26
   let p34:=nn (fun hu=>k546 p28 p5 hu a5 a0 p33 a7 p7)
   let p35:=fun hu=>k208 hu p34
   let p36:=fun hu=>k370 hu p26
   let p37:=fun hu=>k399 hu p14 p31 p36
   let p38:=fun hu=>k446 a0 a2 p32 p24 hu p35 p37 a7
   let p39:=nn (fun hu=>k41 hu p31 p38)
   let p40:=fun hu=>k137 hu p39
   let p41:=nn (fun hu=>k19 p33 hu p32)
   let p42:=fun hu=>k115 p41 hu
   let p43:=nn (fun hu=>k33 a2 p42 hu)
   let p44:=nn (fun hu=>k413 p43 hu p24 a0 a7)
   let p45:=fun hu=>k121 p44 hu
   let p46:=fun hu=>k281 hu p43
   k434 p30 a2 p40 p45 p46
  have k572:c 2 ≠ 1 → c 17 ≠ 0 → c 45 ≠ 1 → c 53 ≠ 0 → c 19 ≠ 0 → c 7 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k157 a5 hu
   let p1:=nn (fun hu=>k99 a3 hu p0)
   let p2:=fun hu=>k167 p1 hu
   let p3:=fun hu=>k512 hu a7
   let p4:=nn (fun hu=>k101 hu p2 p3)
   let p5:=fun hu=>k361 hu p4
   let p6:=nn (fun hu=>k571 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p7:=fun hu=>k330 hu p6
   let p8:=nn (fun hu=>k44 a6 hu p7)
   let p9:=fun hu=>k124 hu p8
   let p10:=nn (fun hu=>k14 p5 p9 hu)
   let p11:=fun hu=>k195 hu p10
   let p12:=nn (fun hu=>k4 hu a0 p11)
   let p13:=fun hu=>k218 p12 hu
   let p14:=nn (fun hu=>k81 p13 a2 hu)
   let p15:=fun hu=>k241 hu p14
   let p16:=nn (fun hu=>k33 a1 hu p15)
   let p17:=fun hu=>k115 hu p16
   let p18:=fun hu=>k560 hu a6 a7
   let p19:=nn (fun hu=>k19 hu p17 p18)
   let p20:=fun hu=>k181 p19 hu
   let p21:=fun hu=>k147 p8 hu
   let p22:=nn (fun hu=>k85 p20 p21 hu)
   let p23:=fun hu=>k200 p22 hu
   let p24:=fun hu=>k184 hu p12
   let p25:=fun hu=>k388 hu
   let p26:=fun hu=>k159 a5 hu
   let p27:=nn (fun hu=>k36 hu p25 p26)
   let p28:=fun hu=>k296 p27 hu
   let p29:=nn (fun hu=>k543 p1 hu p9 p28 p3)
   let p30:=fun hu=>k72 p29 hu
   let p31:=fun hu=>k299 hu p1
   let p32:=nn (fun hu=>k97 p28 p31 hu)
   let p33:=fun hu=>k357 hu p32
   let p34:=fun hu=>k481 hu p28 p33
   let p35:=fun hu=>k421 hu p30 p34 p33
   let p36:=fun hu=>k68 hu p6
   let p37:=fun hu=>k487 hu p35 p30 p36
   let p38:=fun hu=>k141 hu p29
   let p39:=nn (fun hu=>k58 p38 hu p35)
   let p40:=nn (fun hu=>k408 p39 hu p34 a7)
   let p41:=fun hu=>k192 hu p6
   let p42:=nn (fun hu=>k23 hu p37 p41)
   let p43:=fun hu=>k338 p42 hu
   let p44:=nn (fun hu=>k422 p40 hu p43)
   let p45:=fun hu=>k379 hu p44
   let p46:=fun hu=>k111 p19 hu
   let p47:=fun hu=>k210 hu p14
   let p48:=nn (fun hu=>k76 p46 hu p47)
   let p49:=fun hu=>k285 p48 hu
   let p50:=fun hu=>k224 hu p1
   k568 p23 p24 p37 p45 p49 p20 a0 a1 a2 p35 p34 p50 p18 a7
  have k573:c 17 ≠ 0 → c 45 ≠ 1 → c 53 ≠ 0 → c 19 ≠ 0 → c 7 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k572 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k560 hu a5 a6
   let p2:=nn (fun hu=>k562 p0 a0 hu a3 p1)
   let p3:=fun hu=>k112 hu p2
   let p4:=nn (fun hu=>k19 hu p3 p1)
   let p5:=fun hu=>k181 p4 hu
   let p6:=fun hu=>k157 a4 hu
   let p7:=nn (fun hu=>k99 a2 hu p6)
   let p8:=fun hu=>k224 hu p7
   let p9:=fun hu=>k217 a4 hu
   let p10:=fun hu=>k512 hu a6
   let p11:=nn (fun hu=>k556 p0 p8 p9 a3 hu a5 p10)
   let p12:=fun hu=>k330 hu p11
   let p13:=nn (fun hu=>k44 a5 hu p12)
   let p14:=fun hu=>k147 p13 hu
   let p15:=nn (fun hu=>k85 p5 p14 hu)
   let p16:=fun hu=>k307 p0 hu
   let p17:=nn (fun hu=>k37 a3 p16 hu)
   let p18:=fun hu=>k171 hu p17
   let p19:=nn (fun hu=>k18 hu p8 p18)
   let p20:=fun hu=>k273 p19 hu
   let p21:=fun hu=>k285 p2 hu
   let p22:=nn (fun hu=>k95 p20 p21 hu)
   k200 p15 p22
  have k574:c 45 ≠ 1 → c 53 ≠ 0 → c 19 ≠ 0 → c 7 = 2 → c 21 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k573 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k279 hu p0
   let p2:=fun hu=>k157 a3 hu
   let p3:=nn (fun hu=>k99 a1 hu p2)
   let p4:=fun hu=>k167 p3 hu
   let p5:=fun hu=>k512 hu a5
   let p6:=nn (fun hu=>k101 hu p4 p5)
   let p7:=fun hu=>k176 hu p6
   let p8:=fun hu=>k388 hu
   let p9:=fun hu=>k159 a3 hu
   let p10:=nn (fun hu=>k36 hu p8 p9)
   let p11:=fun hu=>k296 p10 hu
   let p12:=fun hu=>k299 hu p3
   let p13:=nn (fun hu=>k97 p11 p12 hu)
   let p14:=fun hu=>k357 hu p13
   let p15:=nn (fun hu=>k91 p7 hu p14)
   let p16:=fun hu=>k260 hu p15
   let p17:=fun hu=>k481 hu p11 p14
   let p18:=fun hu=>k421 hu p16 p17 p14
   let p19:=fun hu=>k217 a3 hu
   let p20:=fun hu=>k224 hu p3
   let p21:=fun hu=>k567 hu a1 a2 a3 a4 a5
   let p22:=fun hu=>k560 hu a4 a5
   let p23:=nn (fun hu=>k436 p0 p22 hu a0)
   let p24:=fun hu=>k284 p23 hu
   let p25:=nn (fun hu=>k547 p19 p20 hu p21 p24)
   let p26:=fun hu=>k239 p0 hu
   let p27:=fun hu=>k114 hu p0
   let p28:=nn (fun hu=>k546 p25 p21 p26 a2 hu p27 a4 p5)
   let p29:=fun hu=>k68 hu p28
   let p30:=fun hu=>k487 hu p18 p16 p29
   let p31:=fun hu=>k192 hu p28
   k23 p1 p30 p31
  have k575:c 34 = 2 → c 30 ≠ 2 → c 37 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k68 hu a0
   let p1:=fun hu=>k487 hu a1 a2 p0
   let p2:=fun hu=>k192 hu a0
   k23 a3 p1 p2
  have k576:c 7 = 2 → c 19 ≠ 0 → c 11 ≠ 1 → c 21 ≠ 0 → c 17 = 0 → c 45 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k217 a0 hu
   let p1:=fun hu=>k512 hu a6
   let p2:=fun hu=>k544 hu a2 a1 p1
   let p3:=fun hu=>k567 hu p2 a1 a0 a3 a6
   let p4:=fun hu=>k157 a0 hu
   let p5:=nn (fun hu=>k99 p2 hu p4)
   let p6:=fun hu=>k167 p5 hu
   let p7:=nn (fun hu=>k101 hu p6 p1)
   let p8:=fun hu=>k176 hu p7
   let p9:=fun hu=>k388 hu
   let p10:=fun hu=>k159 a0 hu
   let p11:=nn (fun hu=>k36 hu p9 p10)
   let p12:=fun hu=>k296 p11 hu
   let p13:=fun hu=>k299 hu p5
   let p14:=nn (fun hu=>k97 p12 p13 hu)
   let p15:=fun hu=>k357 hu p14
   let p16:=nn (fun hu=>k91 p8 hu p15)
   let p17:=fun hu=>k260 hu p16
   let p18:=fun hu=>k481 hu p12 p15
   let p19:=fun hu=>k421 hu p17 p18 p15
   let p20:=fun hu=>k279 hu a4
   let p21:=fun hu=>k575 hu p19 p17 p20
   let p22:=fun hu=>k114 hu a4
   let p23:=fun hu=>k546 hu p3 a5 a1 p21 p22 a3 p1
   let p24:=nn (fun hu=>k547 p0 a2 p23 p3 hu)
   let p25:=fun hu=>k198 hu p24
   let p26:=fun hu=>k560 hu a3 a6
   let p27:=nn (fun hu=>k19 p22 hu p26)
   let p28:=fun hu=>k182 p27 hu
   let p29:=fun hu=>k545 hu p5 p12 p21 p1
   let p30:=nn (fun hu=>k44 a3 p29 hu)
   let p31:=fun hu=>k148 p30 hu
   k85 p25 p28 p31
  have k577:c 52 = 2 → c 7 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k297 hu a0
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k158 hu p2
   let p4:=fun hu=>k300 a0 hu
   let p5:=nn (fun hu=>k99 a2 hu p4)
   let p6:=fun hu=>k156 hu p5
   k12 p3 p6 a1
  have k578:c 54 = 1 → c 9 ≠ 2 → c 19 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k362 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a1)
   let p2:=fun hu=>k193 hu p1
   let p3:=fun hu=>k263 hu a0
   let p4:=nn (fun hu=>k37 a2 p3 hu)
   let p5:=fun hu=>k308 hu p4
   k4 p2 a3 p5
  have k579:c 30 = 1 → c 27 ≠ 2 → c 17 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k382 hu
   let p2:=fun hu=>k279 hu a2
   let p3:=fun hu=>k256 a2 hu
   let p4:=nn (fun hu=>k474 a0 hu p2 p3 a1)
   let p5:=fun hu=>k301 p4 hu
   let p6:=nn (fun hu=>k61 p1 p5 hu)
   let p7:=fun hu=>k165 hu p6
   let p8:=nn (fun hu=>k13 hu p0 p7)
   let p9:=fun hu=>k378 p4 hu
   let p10:=fun hu=>k118 hu a0
   let p11:=nn (fun hu=>k53 hu p10 a1)
   let p12:=fun hu=>k248 hu p11
   let p13:=fun hu=>k386 hu
   let p14:=nn (fun hu=>k49 p12 p13 hu)
   let p15:=fun hu=>k310 p14 hu
   let p16:=nn (fun hu=>k75 hu p9 p15)
   k337 p8 p16
  have k580:c 51 = 1 → c 16 ≠ 0 → c 7 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k271 hu a0
   let p1:=nn (fun hu=>k30 a1 p0 hu)
   let p2:=fun hu=>k349 p1 hu
   let p3:=fun hu=>k557 hu p2
   let p4:=fun hu=>k274 hu a0
   let p5:=fun hu=>k559 hu a3 p4 p2
   k12 p3 p5 a2
  have k581:c 51 = 0 → c 7 ≠ 2 → c 53 ≠ 0 → c 41 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k273 hu a0
   let p1:=fun hu=>k284 hu a0
   let p2:=nn (fun hu=>k76 p1 a3 hu)
   let p3:=fun hu=>k205 hu p2
   let p4:=nn (fun hu=>k37 a4 hu p3)
   let p5:=fun hu=>k170 hu p4
   let p6:=nn (fun hu=>k18 p0 p5 hu)
   let p7:=fun hu=>k110 p6 hu
   let p8:=fun hu=>k557 hu p7
   let p9:=fun hu=>k559 hu a2 p5 p7
   k12 p8 p9 a1
  have k582:c 7 = 2 → c 52 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k159 a0 hu
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k296 p2 hu
   let p4:=fun hu=>k157 a0 hu
   let p5:=nn (fun hu=>k99 a2 hu p4)
   let p6:=fun hu=>k299 hu p5
   k97 p3 p6 a1
  have k583:c 26 = 1 → c 7 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k52 a0 hu
   let p1:=fun hu=>k557 hu p0
   let p2:=fun hu=>k216 hu a0
   k12 p1 p2 a1
  have k584:c 45 = 1 → c 12 ≠ 2 → c 2 ≠ 2 → c 21 ≠ 2 → c 5 ≠ 0 → c 51 ≠ 0 → c 41 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k219 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a2)
   let p2:=fun hu=>k184 hu p1
   let p3:=fun hu=>k150 hu a0
   let p4:=fun hu=>k478 hu a1 p3 a6 a5 a8 a7
   let p5:=nn (fun hu=>k44 p4 hu a3)
   let p6:=fun hu=>k153 hu p5
   let p7:=fun hu=>k550 hu a4 p3 a7 a8
   k2 p2 p6 p7
  have k585:c 45 ≠ 1 → c 21 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → c 46 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k538 a2 a5 a6 a3 hu a0)
   let p1:=fun hu=>k153 p0 hu
   let p2:=nn (fun hu=>k44 hu p1 a1)
   let p3:=fun hu=>k537 hu a2 a5 a6 a0
   let p4:=nn (fun hu=>k9 a3 p3 hu)
   let p5:=fun hu=>k372 p4 hu
   let p6:=nn (fun hu=>k85 hu a4 p5)
   k146 p2 p6
  have k586:c 9 = 2 → c 17 = 0 → c 5 ≠ 0 → c 46 ≠ 1 → c 51 ≠ 0 → c 41 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k125 a0 hu
   let p1:=nn (fun hu=>k585 hu p0 a1 a2 a3 a6 a7)
   let p2:=fun hu=>k195 hu a0
   let p3:=nn (fun hu=>k584 p1 hu p2 p0 a2 a4 a5 a6 a7)
   let p4:=fun hu=>k183 p3 hu
   let p5:=nn (fun hu=>k85 hu a3 p4)
   let p6:=fun hu=>k146 hu p5
   let p7:=fun hu=>k219 hu p1
   let p8:=nn (fun hu=>k4 hu p7 p2)
   let p9:=fun hu=>k184 hu p8
   let p10:=fun hu=>k150 hu p1
   let p11:=fun hu=>k550 hu a2 p10 a6 a7
   let p12:=nn (fun hu=>k2 p9 hu p11)
   let p13:=fun hu=>k153 p12 hu
   k44 p6 p13 p0
  have k587:c 30 = 0 → c 37 ≠ 1 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k141 a0 hu
   let p1:=nn (fun hu=>k71 p0 a1 hu)
   let p2:=fun hu=>k276 hu a0
   let p3:=fun hu=>k513 hu p2 a3
   let p4:=nn (fun hu=>k91 a2 p3 hu)
   k261 p1 p4
  have k588:c 47 = 1 → c 48 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k212 hu a0
   let p1:=fun hu=>k226 hu a0
   let p2:=fun hu=>k335 a0 hu
   let p3:=nn (fun hu=>k90 hu p2 a1)
   let p4:=fun hu=>k353 hu p3
   let p5:=nn (fun hu=>k79 p4 a2 hu)
   let p6:=fun hu=>k376 hu p5
   let p7:=nn (fun hu=>k57 hu p1 p6)
   let p8:=fun hu=>k268 p7 hu
   let p9:=fun hu=>k387 hu
   let p10:=nn (fun hu=>k94 p8 p9 hu)
   let p11:=fun hu=>k312 hu p10
   let p12:=nn (fun hu=>k74 hu p0 p11)
   let p13:=fun hu=>k344 p12 hu
   let p14:=fun hu=>k134 hu p3
   let p15:=fun hu=>k295 hu p10
   let p16:=nn (fun hu=>k47 p14 hu p15)
   let p17:=fun hu=>k332 p16 hu
   let p18:=fun hu=>k133 hu p5
   let p19:=nn (fun hu=>k78 hu p17 p18)
   let p20:=fun hu=>k318 hu p19
   let p21:=fun hu=>k314 hu p10
   let p22:=nn (fun hu=>k11 p20 hu p21)
   let p23:=fun hu=>k129 p22 hu
   let p24:=fun hu=>k201 hu p19
   let p25:=fun hu=>k385 hu
   let p26:=nn (fun hu=>k70 p24 p25 hu)
   let p27:=fun hu=>k164 p26 hu
   k103 p13 p23 p27
  have k589:c 50 = 0 → c 15 ≠ 1 → c 35 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=fun hu=>k391 hu
   let p2:=nn (fun hu=>k104 p0 hu p1)
   let p3:=fun hu=>k206 hu p2
   let p4:=fun hu=>k126 hu a0
   let p5:=nn (fun hu=>k29 p4 a1 hu)
   let p6:=fun hu=>k343 p5 hu
   k69 a2 p3 p6
  have k590:c 36 = 2 → c 55 ≠ 1 → c 42 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k164 a0 hu
   let p1:=nn (fun hu=>k103 hu a1 p0)
   let p2:=fun hu=>k128 hu p1
   let p3:=fun hu=>k202 a0 hu
   let p4:=nn (fun hu=>k78 a2 hu p3)
   let p5:=fun hu=>k319 hu p4
   k11 p2 p5 a3
  have k591:c 47 = 0 → c 48 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k237 hu a0
   let p1:=fun hu=>k385 hu
   let p2:=fun hu=>k211 hu a0
   let p3:=fun hu=>k334 a0 hu
   let p4:=nn (fun hu=>k90 p3 hu a1)
   let p5:=fun hu=>k229 hu p4
   let p6:=fun hu=>k589 hu p5 p0
   let p7:=fun hu=>k387 hu
   let p8:=nn (fun hu=>k94 p6 p7 hu)
   let p9:=fun hu=>k312 hu p8
   let p10:=nn (fun hu=>k74 p2 hu p9)
   let p11:=fun hu=>k345 p10 hu
   let p12:=fun hu=>k135 hu p4
   let p13:=fun hu=>k295 hu p8
   let p14:=nn (fun hu=>k47 hu p12 p13)
   let p15:=fun hu=>k331 p14 hu
   let p16:=fun hu=>k314 hu p8
   let p17:=fun hu=>k590 hu p11 p15 p16
   let p18:=nn (fun hu=>k70 hu p1 p17)
   let p19:=fun hu=>k179 p18 hu
   let p20:=fun hu=>k391 hu
   let p21:=nn (fun hu=>k104 p19 hu p20)
   let p22:=fun hu=>k206 hu p21
   let p23:=fun hu=>k163 p18 hu
   let p24:=nn (fun hu=>k103 p23 p11 hu)
   let p25:=fun hu=>k244 hu p24
   k69 p0 p22 p25
  have k592:c 36 = 0 → c 50 = 2 → c 48 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k201 a0 hu
   let p1:=fun hu=>k179 a0 hu
   let p2:=fun hu=>k267 a1 hu
   let p3:=nn (fun hu=>k104 p1 hu p2)
   let p4:=fun hu=>k206 hu p3
   let p5:=fun hu=>k591 hu a2
   let p6:=fun hu=>k588 hu a2 a3
   let p7:=nn (fun hu=>k89 p5 p6 hu)
   let p8:=fun hu=>k238 hu p7
   let p9:=nn (fun hu=>k69 hu p4 p8)
   let p10:=fun hu=>k341 hu p9
   let p11:=fun hu=>k127 hu a1
   let p12:=nn (fun hu=>k29 p10 hu p11)
   let p13:=fun hu=>k229 p12 hu
   let p14:=nn (fun hu=>k90 hu p13 a2)
   let p15:=fun hu=>k134 hu p14
   let p16:=fun hu=>k295 hu a1
   let p17:=nn (fun hu=>k47 p15 hu p16)
   let p18:=fun hu=>k332 p17 hu
   let p19:=fun hu=>k353 hu p14
   let p20:=nn (fun hu=>k79 p19 a3 hu)
   let p21:=fun hu=>k133 hu p20
   k78 p0 p18 p21
  have k593:c 55 ≠ 1 → c 36 = 2 → c 6 ≠ 2 → c 22 ≠ 2 → c 15 ≠ 2 → c 35 ≠ 2 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k164 a1 hu
   let p1:=nn (fun hu=>k103 hu a0 p0)
   let p2:=fun hu=>k242 hu p1
   let p3:=nn (fun hu=>k69 p2 hu a5)
   let p4:=fun hu=>k342 hu p3
   let p5:=nn (fun hu=>k29 hu p4 a4)
   let p6:=nn (fun hu=>k590 a1 a0 hu a2)
   let p7:=fun hu=>k331 hu p6
   let p8:=nn (fun hu=>k47 p7 hu a3)
   let p9:=fun hu=>k135 p8 hu
   let p10:=nn (fun hu=>k90 hu p9 a6)
   k228 p5 p10
  have k594:c 50 = 2 → c 48 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k592 hu a0 a1 a2
   let p1:=fun hu=>k385 hu
   let p2:=nn (fun hu=>k70 p0 p1 hu)
   let p3:=fun hu=>k314 hu a0
   let p4:=fun hu=>k295 hu a0
   let p5:=fun hu=>k127 hu a0
   let p6:=fun hu=>k591 hu a1
   let p7:=fun hu=>k588 hu a1 a2
   let p8:=nn (fun hu=>k89 p6 p7 hu)
   let p9:=fun hu=>k238 hu p8
   let p10:=nn (fun hu=>k593 hu p2 p3 p4 p5 p9 a1)
   let p11:=fun hu=>k129 hu p10
   let p12:=nn (fun hu=>k11 hu p11 p3)
   let p13:=fun hu=>k318 p12 hu
   let p14:=fun hu=>k202 p2 hu
   let p15:=nn (fun hu=>k78 p13 hu p14)
   let p16:=fun hu=>k332 hu p15
   let p17:=nn (fun hu=>k47 hu p16 p4)
   let p18:=fun hu=>k243 hu p10
   let p19:=nn (fun hu=>k69 hu p18 p9)
   let p20:=fun hu=>k341 hu p19
   let p21:=nn (fun hu=>k29 p20 hu p5)
   let p22:=fun hu=>k229 p21 hu
   let p23:=nn (fun hu=>k90 hu p22 a1)
   k134 p17 p23
  have k595:c 48 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k385 hu
   let p1:=fun hu=>k387 hu
   let p2:=fun hu=>k594 hu a0 a1
   let p3:=nn (fun hu=>k94 hu p1 p2)
   let p4:=fun hu=>k266 p3 hu
   let p5:=fun hu=>k391 hu
   let p6:=nn (fun hu=>k104 p4 hu p5)
   let p7:=fun hu=>k206 hu p6
   let p8:=fun hu=>k591 hu a0
   let p9:=fun hu=>k588 hu a0 a1
   let p10:=nn (fun hu=>k89 p8 p9 hu)
   let p11:=fun hu=>k238 hu p10
   let p12:=nn (fun hu=>k69 hu p7 p11)
   let p13:=fun hu=>k242 p12 hu
   let p14:=fun hu=>k311 hu p3
   let p15:=fun hu=>k213 hu p10
   let p16:=nn (fun hu=>k74 p14 hu p15)
   let p17:=fun hu=>k345 p16 hu
   let p18:=nn (fun hu=>k103 p13 p17 hu)
   let p19:=fun hu=>k164 hu p18
   let p20:=nn (fun hu=>k70 hu p0 p19)
   let p21:=fun hu=>k201 p20 hu
   let p22:=fun hu=>k313 hu p3
   let p23:=fun hu=>k130 hu p18
   let p24:=nn (fun hu=>k11 p22 hu p23)
   let p25:=fun hu=>k319 p24 hu
   let p26:=nn (fun hu=>k78 p21 p25 hu)
   let p27:=fun hu=>k133 p26 hu
   let p28:=nn (fun hu=>k79 hu a1 p27)
   let p29:=fun hu=>k353 p28 hu
   let p30:=fun hu=>k294 hu p3
   let p31:=fun hu=>k333 hu p26
   let p32:=nn (fun hu=>k47 p30 hu p31)
   let p33:=fun hu=>k135 p32 hu
   k90 p29 p33 a0
  have k596:c 50 = 0 → c 43 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=fun hu=>k391 hu
   let p2:=nn (fun hu=>k104 p0 hu p1)
   let p3:=fun hu=>k206 hu p2
   let p4:=fun hu=>k385 hu
   let p5:=nn (fun hu=>k595 hu a1)
   let p6:=fun hu=>k354 hu p5
   let p7:=nn (fun hu=>k79 hu a1 p6)
   let p8:=fun hu=>k131 hu p7
   let p9:=fun hu=>k294 hu a0
   let p10:=fun hu=>k136 hu p5
   let p11:=nn (fun hu=>k47 p9 hu p10)
   let p12:=fun hu=>k332 p11 hu
   let p13:=nn (fun hu=>k78 p8 p12 hu)
   let p14:=fun hu=>k202 hu p13
   let p15:=nn (fun hu=>k70 hu p4 p14)
   let p16:=fun hu=>k163 p15 hu
   let p17:=fun hu=>k313 hu a0
   let p18:=fun hu=>k320 hu p13
   let p19:=nn (fun hu=>k11 p17 hu p18)
   let p20:=fun hu=>k129 p19 hu
   let p21:=nn (fun hu=>k103 p16 p20 hu)
   let p22:=fun hu=>k244 hu p21
   let p23:=nn (fun hu=>k69 hu p3 p22)
   let p24:=fun hu=>k237 p23 hu
   let p25:=fun hu=>k311 hu a0
   let p26:=fun hu=>k346 hu p21
   let p27:=nn (fun hu=>k74 p25 hu p26)
   let p28:=fun hu=>k212 p27 hu
   let p29:=fun hu=>k336 hu p5
   k89 p24 p28 p29
  have k597:c 43 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k595 hu a0)
   let p1:=fun hu=>k354 hu p0
   let p2:=nn (fun hu=>k79 hu a0 p1)
   let p3:=fun hu=>k374 hu p2
   let p4:=fun hu=>k596 hu a0
   let p5:=fun hu=>k387 hu
   let p6:=nn (fun hu=>k94 p4 p5 hu)
   let p7:=fun hu=>k269 hu p6
   let p8:=nn (fun hu=>k57 p3 hu p7)
   let p9:=fun hu=>k226 p8 hu
   let p10:=fun hu=>k336 hu p0
   let p11:=nn (fun hu=>k89 hu p9 p10)
   let p12:=fun hu=>k237 hu p11
   let p13:=fun hu=>k385 hu
   let p14:=fun hu=>k211 hu p11
   let p15:=fun hu=>k312 hu p6
   let p16:=nn (fun hu=>k74 p14 hu p15)
   let p17:=fun hu=>k345 p16 hu
   let p18:=fun hu=>k131 hu p2
   let p19:=fun hu=>k314 hu p6
   let p20:=fun hu=>k590 hu p17 p18 p19
   let p21:=nn (fun hu=>k70 hu p13 p20)
   let p22:=fun hu=>k179 p21 hu
   let p23:=fun hu=>k391 hu
   let p24:=nn (fun hu=>k104 p22 hu p23)
   let p25:=fun hu=>k206 hu p24
   let p26:=fun hu=>k163 p21 hu
   let p27:=nn (fun hu=>k103 p26 p17 hu)
   let p28:=fun hu=>k244 hu p27
   k69 p12 p25 p28
  have k598:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k360 a0 hu
   k597 p0
  have k599:c 17 = 0 → c 5 ≠ 0 → c 46 ≠ 1 → c 51 ≠ 0 → c 41 ≠ 1 → c 54 = 0 → c 10 ≠ 1 → c 16 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k598 hu
   let p1:=fun hu=>k361 hu a5
   let p2:=fun hu=>k586 hu a0 a1 a2 a3 a4 a6 a7
   let p3:=nn (fun hu=>k14 p1 hu p2)
   let p4:=fun hu=>k173 p3 hu
   let p5:=fun hu=>k176 hu a5
   let p6:=fun hu=>k587 hu p4 p5 a8
   let p7:=nn (fun hu=>k476 a0 a3 a7 a6 hu p6 p4 p2)
   let p8:=fun hu=>k106 p7 hu
   let p9:=nn (fun hu=>k73 hu p0 p8)
   let p10:=fun hu=>k196 hu p9
   let p11:=fun hu=>k119 p7 hu
   let p12:=nn (fun hu=>k58 p6 hu p11)
   let p13:=fun hu=>k277 hu p12
   let p14:=nn (fun hu=>k48 p10 p13 hu)
   let p15:=fun hu=>k513 hu p10 a8
   let p16:=nn (fun hu=>k91 p5 p15 hu)
   k352 p14 p16
  have k600:c 27 = 2 → c 30 ≠ 0 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k598 hu
   let p1:=fun hu=>k106 a0 hu
   let p2:=nn (fun hu=>k73 hu p0 p1)
   let p3:=fun hu=>k196 hu p2
   let p4:=fun hu=>k119 a0 hu
   let p5:=nn (fun hu=>k58 a1 hu p4)
   let p6:=fun hu=>k277 hu p5
   let p7:=nn (fun hu=>k48 p3 p6 hu)
   let p8:=fun hu=>k513 hu p3 a3
   let p9:=nn (fun hu=>k91 a2 p8 hu)
   k352 p7 p9
  have k601:c 45 = 1 → c 34 ≠ 0 → c 37 ≠ 1 → c 9 ≠ 2 → c 17 ≠ 0 → c 46 ≠ 1 → c 51 ≠ 0 → c 41 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k240 hu a0
   let p1:=nn (fun hu=>k33 a4 p0 hu)
   let p2:=fun hu=>k116 hu p1
   let p3:=fun hu=>k150 hu a0
   let p4:=fun hu=>k478 hu p2 p3 a7 a6 a9 a8
   let p5:=fun hu=>k394 hu a2 p4 a3
   let p6:=nn (fun hu=>k413 p1 hu a5 p5 p4)
   let p7:=nn (fun hu=>k67 a1 hu p5)
   k191 p6 p7
  have k602:c 21 ≠ 0 → c 34 ≠ 0 → c 37 ≠ 1 → c 9 ≠ 2 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k394 hu a2 a0 a3
   let p1:=fun hu=>k414 hu a4 p0 a0
   let p2:=nn (fun hu=>k67 a1 hu p0)
   let p3:=fun hu=>k235 hu p2
   let p4:=fun hu=>k598 hu
   let p5:=fun hu=>k560 hu a0 p4
   k19 p1 p3 p5
  have k603:c 34 ≠ 0 → c 9 = 1 → c 9 ≠ 2 → c 17 ≠ 0 → c 5 ≠ 0 → c 46 ≠ 1 → c 51 ≠ 0 → c 41 ≠ 1 → c 54 ≠ 2 → c 10 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k173 a1 hu
   let p1:=nn (fun hu=>k602 hu a0 p0 a2 a5)
   let p2:=fun hu=>k601 hu a0 p0 a2 a3 a5 a6 a7 a9 a10
   let p3:=fun hu=>k194 hu a1
   let p4:=nn (fun hu=>k464 p1 a4 a5 a3 p2 p3 hu)
   let p5:=fun hu=>k205 p4 hu
   let p6:=nn (fun hu=>k76 hu a7 p5)
   let p7:=fun hu=>k111 hu p6
   let p8:=fun hu=>k146 p1 hu
   let p9:=nn (fun hu=>k85 p8 a5 hu)
   let p10:=fun hu=>k183 hu p9
   let p11:=nn (fun hu=>k19 p7 hu p10)
   let p12:=nn (fun hu=>k478 p1 p10 hu a7 a6 a10 a9)
   let p13:=fun hu=>k56 p12 hu
   let p14:=fun hu=>k208 p6 hu
   let p15:=fun hu=>k316 p12 hu
   let p16:=fun hu=>k563 hu p13 p14 p15
   let p17:=nn (fun hu=>k33 a3 hu p16)
   k115 p11 p17
  have k604:c 9 ≠ 2 → c 14 ≠ 1 → c 5 ≠ 0 → c 51 ≠ 0 → c 41 ≠ 1 → c 51 ≠ 2 → c 54 = 0 → c 10 ≠ 1 → c 16 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k361 hu a6
   let p1:=nn (fun hu=>k14 p0 hu a0)
   let p2:=nn (fun hu=>k95 a3 hu a5)
   let p3:=fun hu=>k199 hu p2
   let p4:=fun hu=>k599 hu a2 p3 a3 a4 a6 a7 a8 a9
   let p5:=fun hu=>k102 a6 hu
   let p6:=nn (fun hu=>k603 hu p1 a0 p4 a2 p3 a3 a4 p5 a7 a8)
   let p7:=fun hu=>k234 hu p6
   let p8:=fun hu=>k328 hu p6
   let p9:=fun hu=>k194 hu p1
   let p10:=fun hu=>k396 hu p8 p9 a0
   let p11:=fun hu=>k173 p1 hu
   let p12:=fun hu=>k176 hu a6
   let p13:=fun hu=>k587 hu p11 p12 a9
   let p14:=fun hu=>k600 hu p13 p12 a9
   let p15:=nn (fun hu=>k465 hu p7 p10 a1 p3 a5 p4 p9 p14 p13)
   let p16:=fun hu=>k68 p6 hu
   let p17:=fun hu=>k190 hu p6
   let p18:=fun hu=>k473 hu p16 p17 p11
   let p19:=nn (fun hu=>k58 p13 hu p18)
   let p20:=fun hu=>k121 hu p19
   k413 p15 p20 p3 p16 p8
  have k605:c 12 ≠ 2 → c 2 ≠ 2 → c 21 ≠ 2 → c 17 ≠ 0 → c 5 ≠ 0 → c 51 ≠ 0 → c 41 ≠ 1 → c 19 ≠ 0 → c 10 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k562 hu a3 a6 a7 a0
   let p1:=nn (fun hu=>k4 hu p0 a1)
   let p2:=fun hu=>k218 p1 hu
   let p3:=fun hu=>k584 hu a0 a1 a2 a4 a5 a6 a8 a9
   let p4:=nn (fun hu=>k81 p2 p3 hu)
   let p5:=fun hu=>k210 hu p4
   let p6:=nn (fun hu=>k76 hu a6 p5)
   let p7:=fun hu=>k111 hu p6
   let p8:=fun hu=>k241 hu p4
   let p9:=nn (fun hu=>k33 a3 hu p8)
   let p10:=fun hu=>k115 hu p9
   k19 p7 p10 a0
  have k606:c 41 ≠ 1 → c 51 ≠ 2 → c 54 = 0 → c 16 ≠ 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k262 hu a2
   let p2:=fun hu=>k581 hu a5 a4 a0 p1
   let p3:=nn (fun hu=>k95 p2 hu a1)
   let p4:=nn (fun hu=>k580 p3 hu a5 a4)
   let p5:=fun hu=>k291 hu p4
   let p6:=fun hu=>k583 hu a5
   let p7:=fun hu=>k485 hu p6 a3
   let p8:=nn (fun hu=>k17 p5 p7 hu)
   let p9:=fun hu=>k283 p8 hu
   let p10:=nn (fun hu=>k61 p0 hu p9)
   let p11:=fun hu=>k301 hu p10
   let p12:=fun hu=>k250 hu p4
   let p13:=fun hu=>k577 hu a5 a4
   let p14:=nn (fun hu=>k604 hu p11 p12 p2 a0 a1 a2 p7 a3 p13)
   let p15:=fun hu=>k195 hu p14
   let p16:=fun hu=>k125 p14 hu
   let p17:=fun hu=>k199 hu p3
   let p18:=fun hu=>k599 hu p12 p17 p2 a0 a2 p7 a3 p13
   let p19:=nn (fun hu=>k605 hu p15 p16 p18 p12 p2 a0 p1 p7 a3)
   let p20:=fun hu=>k598 hu
   let p21:=nn (fun hu=>k560 p19 hu p20)
   let p22:=fun hu=>k183 p19 hu
   let p23:=nn (fun hu=>k85 hu p17 p22)
   k146 p21 p23
  have k607:c 32 ≠ 0 → c 17 = 1 → c 14 ≠ 1 → c 34 ≠ 0 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k598 hu
   let p1:=fun hu=>k526 hu a0 a1 p0
   let p2:=fun hu=>k513 hu p1 a5
   let p3:=nn (fun hu=>k91 a4 p2 hu)
   let p4:=fun hu=>k352 hu p3
   let p5:=nn (fun hu=>k48 p1 hu p4)
   let p6:=fun hu=>k277 p5 hu
   let p7:=fun hu=>k257 a1 hu
   let p8:=nn (fun hu=>k62 a0 p7 hu)
   let p9:=fun hu=>k305 hu p8
   let p10:=nn (fun hu=>k26 hu a2 p9)
   let p11:=fun hu=>k377 p10 hu
   let p12:=nn (fun hu=>k449 a1 p11 a0 p6 hu)
   let p13:=fun hu=>k122 p12 hu
   let p14:=nn (fun hu=>k58 hu p6 p13)
   let p15:=fun hu=>k192 p12 hu
   let p16:=nn (fun hu=>k67 a3 hu p15)
   let p17:=fun hu=>k288 p16 hu
   k587 p14 p17 a4 a5
  have k608:c 17 ≠ 2 → c 28 ≠ 1 → c 14 ≠ 1 → c 34 ≠ 0 → c 1 ≠ 0 → c 17 ≠ 0 → c 2 ≠ 2 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k33 a5 hu a0)
   let p1:=nn (fun hu=>k607 hu p0 a2 a3 a7 a8)
   let p2:=fun hu=>k315 hu p1
   let p3:=nn (fun hu=>k54 p2 a1 hu)
   let p4:=fun hu=>k257 p0 hu
   let p5:=nn (fun hu=>k416 p3 hu p4 a0)
   let p6:=fun hu=>k218 hu p5
   let p7:=fun hu=>k325 hu p3
   let p8:=nn (fun hu=>k2 a4 hu p7)
   let p9:=fun hu=>k185 p8 hu
   k4 p6 p9 a6
  have k609:c 28 ≠ 1 → c 14 ≠ 1 → c 34 ≠ 0 → c 1 ≠ 0 → c 17 ≠ 0 → c 2 ≠ 2 → c 45 ≠ 1 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k608 hu a0 a1 a2 a3 a4 a5 a7 a8)
   let p1:=fun hu=>k241 p0 hu
   let p2:=nn (fun hu=>k81 hu a6 p1)
   let p3:=fun hu=>k218 hu p2
   let p4:=nn (fun hu=>k4 p3 hu a5)
   let p5:=fun hu=>k185 hu p4
   let p6:=fun hu=>k149 hu p2
   let p7:=nn (fun hu=>k54 p6 a0 hu)
   let p8:=fun hu=>k325 hu p7
   k2 a3 p5 p8
  have k610:c 14 ≠ 1 → c 34 ≠ 0 → c 20 ≠ 0 → c 1 ≠ 0 → c 17 ≠ 0 → c 2 ≠ 2 → c 45 ≠ 1 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k609 hu a0 a1 a3 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k254 hu p0
   let p2:=nn (fun hu=>k41 a2 p1 hu)
   let p3:=fun hu=>k139 hu p2
   let p4:=nn (fun hu=>k26 hu a0 p3)
   let p5:=fun hu=>k303 p4 hu
   let p6:=fun hu=>k607 p5 hu a0 a1 a7 a8
   let p7:=nn (fun hu=>k33 a4 p6 hu)
   let p8:=fun hu=>k316 p0 hu
   let p9:=nn (fun hu=>k62 p5 p8 hu)
   k258 p7 p9
  have k611:c 32 ≠ 0 → c 17 = 1 → c 40 ≠ 0 → c 34 ≠ 0 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k598 hu
   let p1:=fun hu=>k526 hu a0 a1 p0
   let p2:=fun hu=>k513 hu p1 a5
   let p3:=nn (fun hu=>k91 a4 p2 hu)
   let p4:=fun hu=>k352 hu p3
   let p5:=nn (fun hu=>k48 p1 hu p4)
   let p6:=fun hu=>k277 p5 hu
   let p7:=fun hu=>k382 hu
   let p8:=nn (fun hu=>k607 a0 a1 hu a3 a4 a5)
   let p9:=fun hu=>k301 p8 hu
   let p10:=nn (fun hu=>k61 p7 p9 hu)
   let p11:=fun hu=>k34 hu a1
   let p12:=fun hu=>k27 hu p8
   let p13:=nn (fun hu=>k434 p10 p11 p12 p6 hu)
   let p14:=fun hu=>k122 p13 hu
   let p15:=nn (fun hu=>k58 hu p6 p14)
   let p16:=fun hu=>k192 p13 hu
   let p17:=nn (fun hu=>k67 a3 hu p16)
   let p18:=fun hu=>k288 p17 hu
   k587 p15 p18 a4 a5
  have k612:c 32 = 0 → c 27 ≠ 0 → c 44 ≠ 2 → c 31 = 2 → c 34 ≠ 0 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k80 p0 hu a2)
   let p2:=fun hu=>k246 hu p1
   let p3:=nn (fun hu=>k53 a1 p2 hu)
   let p4:=nn (fun hu=>k600 p3 hu a5 a6)
   let p5:=nn (fun hu=>k587 p4 hu a5 a6)
   let p6:=fun hu=>k288 hu p5
   let p7:=fun hu=>k59 p4 hu
   let p8:=nn (fun hu=>k401 a0 p7 hu a3)
   let p9:=fun hu=>k192 p8 hu
   k67 a4 p6 p9
  have k613:c 34 ≠ 0 → c 20 ≠ 0 → c 52 ≠ 2 → c 1 ≠ 0 → c 17 ≠ 0 → c 2 ≠ 2 → c 45 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k381 hu
   let p2:=fun hu=>k382 hu
   let p3:=nn (fun hu=>k610 hu a0 a1 a3 a4 a5 a6 a7 a2)
   let p4:=fun hu=>k301 p3 hu
   let p5:=nn (fun hu=>k61 p2 p4 hu)
   let p6:=fun hu=>k165 hu p5
   let p7:=nn (fun hu=>k13 hu p1 p6)
   let p8:=fun hu=>k337 p7 hu
   let p9:=fun hu=>k378 p3 hu
   let p10:=nn (fun hu=>k75 p8 p9 hu)
   let p11:=fun hu=>k310 hu p10
   let p12:=nn (fun hu=>k49 hu p0 p11)
   let p13:=fun hu=>k248 p12 hu
   let p14:=fun hu=>k189 p10 hu
   let p15:=fun hu=>k612 hu p13 p14 p5 a0 a7 a2
   let p16:=fun hu=>k611 p15 hu p8 a0 a7 a2
   let p17:=fun hu=>k304 p3 hu
   let p18:=nn (fun hu=>k62 p15 p17 hu)
   let p19:=fun hu=>k258 hu p18
   k33 a4 p16 p19
  have k614:c 46 ≠ 1 → c 16 = 1 → c 2 ≠ 2 → c 45 ≠ 1 → c 12 ≠ 1 → c 41 ≠ 0 → c 51 ≠ 2 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k439 hu a0 a5 a6
   let p1:=nn (fun hu=>k19 hu a4 p0)
   let p2:=fun hu=>k234 p1 hu
   let p3:=nn (fun hu=>k430 a1 hu a0 a6)
   let p4:=fun hu=>k364 p3 hu
   let p5:=fun hu=>k160 hu p3
   let p6:=fun hu=>k114 p1 hu
   k613 p2 p4 a8 p5 p6 a2 a3 a7
  have k615:c 17 ≠ 0 → c 21 = 0 → c 5 ≠ 1 → c 2 ≠ 2 → c 45 ≠ 1 → c 49 ≠ 0 → c 10 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k152 hu a1
   let p1:=fun hu=>k328 a1 hu
   let p2:=nn (fun hu=>k613 p1 hu a7 p0 a0 a3 a4 a5)
   let p3:=fun hu=>k364 hu p2
   let p4:=nn (fun hu=>k9 p3 a2 hu)
   let p5:=fun hu=>k162 hu p4
   let p6:=nn (fun hu=>k2 p0 hu p5)
   let p7:=fun hu=>k324 p6 hu
   let p8:=fun hu=>k382 hu
   let p9:=fun hu=>k367 hu p2
   let p10:=nn (fun hu=>k17 p9 a6 hu)
   let p11:=fun hu=>k283 p10 hu
   let p12:=nn (fun hu=>k61 p8 hu p11)
   let p13:=fun hu=>k301 hu p12
   k609 p7 p13 p1 p0 a0 a3 a4 a5 a7
  have k616:c 21 = 0 → c 5 ≠ 1 → c 2 ≠ 2 → c 45 ≠ 1 → c 41 ≠ 0 → c 49 ≠ 0 → c 10 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k328 a0 hu
   let p1:=nn (fun hu=>k615 hu a0 a1 a2 a3 a5 a6 a7)
   let p2:=nn (fun hu=>k436 p1 hu a4 a3)
   let p3:=fun hu=>k236 p2 hu
   let p4:=nn (fun hu=>k67 p0 hu p3)
   let p5:=fun hu=>k288 p4 hu
   let p6:=fun hu=>k587 hu p5 a5 a7
   let p7:=fun hu=>k279 hu p1
   let p8:=fun hu=>k473 hu p3 p7 p5
   let p9:=nn (fun hu=>k58 p6 hu p8)
   let p10:=fun hu=>k600 hu p6 a5 a7
   k579 p9 p10 p1
  have k617:c 51 ≠ 2 → c 54 = 0 → c 16 ≠ 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k361 hu a1
   let p1:=nn (fun hu=>k606 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k285 p1 hu
   let p3:=nn (fun hu=>k95 hu p2 a0)
   let p4:=fun hu=>k270 hu p3
   let p5:=nn (fun hu=>k30 p4 hu a2)
   let p6:=fun hu=>k251 hu p5
   let p7:=fun hu=>k262 hu a1
   let p8:=fun hu=>k204 hu p1
   let p9:=nn (fun hu=>k37 p7 p8 hu)
   let p10:=fun hu=>k308 hu p9
   let p11:=fun hu=>k209 p1 hu
   let p12:=fun hu=>k77 hu p1
   let p13:=fun hu=>k176 hu a1
   let p14:=fun hu=>k583 hu a4
   let p15:=fun hu=>k485 hu p14 a2
   let p16:=fun hu=>k577 hu a4 a3
   let p17:=fun hu=>k616 hu p6 p10 p11 p12 p13 p15 p16
   let p18:=fun hu=>k112 hu p1
   let p19:=nn (fun hu=>k614 hu p5 p10 p11 p18 p12 a0 p13 p16)
   let p20:=fun hu=>k147 hu p19
   let p21:=nn (fun hu=>k44 p17 p20 hu)
   let p22:=fun hu=>k125 hu p21
   let p23:=nn (fun hu=>k14 p0 hu p22)
   let p24:=fun hu=>k102 a1 hu
   let p25:=nn (fun hu=>k517 p23 hu p8 p24)
   let p26:=fun hu=>k218 p25 hu
   let p27:=nn (fun hu=>k81 p26 p11 hu)
   let p28:=fun hu=>k598 hu
   let p29:=fun hu=>k560 hu p17 p28
   let p30:=nn (fun hu=>k19 hu p18 p29)
   let p31:=fun hu=>k234 p30 hu
   let p32:=fun hu=>k184 hu p25
   let p33:=fun hu=>k114 p30 hu
   let p34:=nn (fun hu=>k613 p31 hu p16 p32 p33 p10 p11 p13)
   let p35:=fun hu=>k253 p34 hu
   let p36:=fun hu=>k154 hu p21
   let p37:=fun hu=>k194 hu p23
   k392 p27 p35 p36 p37
  have k618:c 21 = 2 → c 19 ≠ 1 → c 45 ≠ 1 → c 2 ≠ 2 → c 17 ≠ 0 → c 34 ≠ 0 → c 54 = 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k361 hu a6
   let p1:=fun hu=>k125 hu a0
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k102 a6 hu
   let p4:=nn (fun hu=>k517 p2 hu a1 p3)
   let p5:=fun hu=>k218 p4 hu
   let p6:=nn (fun hu=>k81 p5 a2 hu)
   let p7:=fun hu=>k184 hu p4
   let p8:=fun hu=>k176 hu a6
   let p9:=nn (fun hu=>k613 a5 hu a7 p7 a4 a3 a2 p8)
   let p10:=fun hu=>k253 p9 hu
   let p11:=fun hu=>k154 hu a0
   let p12:=fun hu=>k194 hu p2
   k392 p6 p10 p11 p12
  have k619:c 21 ≠ 0 → c 12 ≠ 1 → c 21 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k44 a0 hu a2)
   let p1:=fun hu=>k147 p0 hu
   let p2:=nn (fun hu=>k85 hu p1 a3)
   let p3:=fun hu=>k181 hu p2
   let p4:=fun hu=>k598 hu
   let p5:=fun hu=>k560 hu a0 p4
   k19 p3 a1 p5
  have k620:c 21 = 0 → c 45 ≠ 1 → c 2 ≠ 2 → c 17 ≠ 0 → c 46 ≠ 2 → c 49 ≠ 0 → c 10 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k615 a3 a0 hu a2 a1 a5 a6 a7)
   let p1:=fun hu=>k146 a0 hu
   let p2:=nn (fun hu=>k85 p1 hu a4)
   k371 p0 p2
  have k621:c 21 ≠ 2 → c 21 ≠ 0 → c 2 ≠ 2 → c 17 ≠ 0 → c 46 ≠ 2 → c 51 ≠ 0 → c 19 ≠ 0 → c 10 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k619 a1 hu a0 a4)
   let p1:=fun hu=>k22 p0 hu
   let p2:=nn (fun hu=>k44 a1 hu a0)
   let p3:=fun hu=>k147 p2 hu
   let p4:=nn (fun hu=>k85 hu p3 a4)
   let p5:=fun hu=>k370 hu p4
   let p6:=fun hu=>k112 p0 hu
   k605 p1 a2 a0 a3 p5 a5 p6 a6 a7 a8
  have k622:c 45 ≠ 1 → c 2 ≠ 2 → c 17 ≠ 0 → c 34 ≠ 0 → c 46 ≠ 2 → c 51 ≠ 0 → c 54 = 0 → c 10 ≠ 1 → c 16 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k176 hu a6
   let p1:=fun hu=>k620 hu a0 a1 a2 a4 p0 a7 a9
   let p2:=fun hu=>k361 hu a6
   let p3:=fun hu=>k262 hu a6
   let p4:=nn (fun hu=>k621 hu p1 a1 a2 a4 a5 p3 a7 a8)
   let p5:=fun hu=>k125 hu p4
   let p6:=nn (fun hu=>k14 p2 hu p5)
   let p7:=fun hu=>k173 p6 hu
   let p8:=fun hu=>k598 hu
   let p9:=fun hu=>k560 hu p1 p8
   let p10:=nn (fun hu=>k618 p4 hu a0 a1 a2 a3 a6 a9)
   let p11:=fun hu=>k204 p10 hu
   let p12:=fun hu=>k479 hu p9 p11 a5
   k602 p1 a3 p7 p5 p12
  have k623:c 2 ≠ 2 → c 17 ≠ 0 → c 34 ≠ 0 → c 41 ≠ 2 → c 46 ≠ 2 → c 51 ≠ 0 → c 54 = 0 → c 10 ≠ 1 → c 16 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k361 hu a6
   let p1:=nn (fun hu=>k622 hu a0 a1 a2 a4 a5 a6 a7 a8 a9)
   let p2:=fun hu=>k240 hu p1
   let p3:=nn (fun hu=>k33 a1 p2 hu)
   let p4:=fun hu=>k116 hu p3
   let p5:=fun hu=>k150 hu p1
   let p6:=fun hu=>k209 hu p1
   let p7:=fun hu=>k478 hu p4 p5 p6 a5 a8 a7
   let p8:=fun hu=>k262 hu a6
   let p9:=nn (fun hu=>k621 hu p7 a0 a1 a4 a5 p8 a7 a8)
   let p10:=fun hu=>k125 hu p9
   let p11:=fun hu=>k166 hu a6
   let p12:=fun hu=>k582 hu a9 p11
   let p13:=nn (fun hu=>k617 hu a6 a8 p11 p12)
   let p14:=nn (fun hu=>k477 p13 hu p4 p6)
   let p15:=fun hu=>k370 hu p14
   let p16:=fun hu=>k479 hu p4 p6 a5
   let p17:=fun hu=>k102 a6 hu
   let p18:=fun hu=>k603 a2 hu p10 a1 p15 p16 a5 p6 p17 a7 a8
   k14 p0 p18 p10
  have k624:c 17 ≠ 0 → c 34 ≠ 0 → c 41 ≠ 2 → c 46 ≠ 2 → c 51 ≠ 0 → c 54 = 0 → c 10 ≠ 1 → c 16 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k166 hu a5
   let p1:=fun hu=>k582 hu a8 p0
   let p2:=nn (fun hu=>k617 hu a5 a7 p0 p1)
   let p3:=fun hu=>k262 hu a5
   let p4:=nn (fun hu=>k623 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p5:=fun hu=>k308 p4 hu
   let p6:=nn (fun hu=>k37 p3 hu p5)
   let p7:=fun hu=>k204 p6 hu
   let p8:=nn (fun hu=>k76 hu p7 a2)
   let p9:=fun hu=>k208 p8 hu
   let p10:=fun hu=>k220 p4 hu
   let p11:=nn (fun hu=>k81 p9 hu p10)
   let p12:=fun hu=>k361 hu a5
   let p13:=fun hu=>k195 p4 hu
   let p14:=nn (fun hu=>k14 p12 hu p13)
   let p15:=fun hu=>k173 p14 hu
   let p16:=nn (fun hu=>k601 p11 a1 p15 p13 a0 hu a4 p7 a6 a7)
   let p17:=fun hu=>k86 hu p16
   let p18:=fun hu=>k240 hu p11
   let p19:=nn (fun hu=>k33 a0 p18 hu)
   let p20:=fun hu=>k116 hu p19
   k477 p2 p17 p20 p7
  have k625:c 12 ≠ 2 → c 41 ≠ 1 → c 17 = 0 → c 51 = 2 → c 54 = 0 → c 10 ≠ 1 → c 16 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k96 hu a3
   let p1:=fun hu=>k479 hu a0 a1 p0
   let p2:=nn (fun hu=>k599 a2 hu p1 p0 a1 a4 a5 a6 a7)
   let p3:=nn (fun hu=>k477 a3 hu a0 a1)
   k370 p2 p3
  have k626:c 34 ≠ 2 → c 17 = 0 → c 34 ≠ 0 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k67 a2 hu a0)
   let p1:=fun hu=>k288 p0 hu
   let p2:=fun hu=>k587 hu p1 a3 a4
   let p3:=fun hu=>k279 hu a1
   let p4:=fun hu=>k473 hu a0 p3 p1
   let p5:=nn (fun hu=>k58 p2 hu p4)
   let p6:=fun hu=>k600 hu p2 a3 a4
   k579 p5 p6 a1
  have k627:c 34 ≠ 0 → c 51 = 2 → c 54 = 0 → c 10 ≠ 1 → c 16 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k286 hu a1
   let p1:=fun hu=>k200 hu a1
   let p2:=fun hu=>k96 hu a1
   let p3:=nn (fun hu=>k624 hu a0 p0 p1 p2 a2 a3 a4 a5)
   let p4:=fun hu=>k114 hu p3
   let p5:=fun hu=>k176 hu a2
   let p6:=nn (fun hu=>k626 hu p3 a0 p5 a5)
   let p7:=fun hu=>k236 hu p6
   let p8:=nn (fun hu=>k19 p4 hu p7)
   let p9:=nn (fun hu=>k625 p7 hu p3 a1 a2 a3 a4 a5)
   k112 p8 p9
  have k628:c 37 ≠ 1 → c 30 ≠ 1 → c 13 ≠ 0 → c 34 ≠ 2 → c 49 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k587 hu a0 a4 a5
   let p1:=fun hu=>k473 hu a3 a2 a0
   k58 p0 a1 p1
  have k629:c 54 = 0 → c 16 ≠ 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k617 hu a0 a1 a2 a3)
   let p1:=fun hu=>k583 hu a3
   let p2:=fun hu=>k485 hu p1 a1
   let p3:=fun hu=>k577 hu a3 a2
   let p4:=nn (fun hu=>k627 hu p0 a0 p2 a1 p3)
   let p5:=fun hu=>k234 hu p4
   let p6:=fun hu=>k328 hu p4
   let p7:=fun hu=>k598 hu
   let p8:=fun hu=>k560 hu p6 p7
   let p9:=nn (fun hu=>k19 p5 hu p8)
   let p10:=fun hu=>k112 p9 hu
   let p11:=fun hu=>k286 hu p0
   let p12:=nn (fun hu=>k76 hu p10 p11)
   let p13:=fun hu=>k208 p12 hu
   let p14:=fun hu=>k625 p8 p10 hu p0 a0 p2 a1 p3
   let p15:=fun hu=>k115 p9 hu
   let p16:=nn (fun hu=>k33 p14 p15 hu)
   let p17:=fun hu=>k241 p16 hu
   let p18:=nn (fun hu=>k81 p13 hu p17)
   let p19:=fun hu=>k361 hu a0
   let p20:=fun hu=>k182 p9 hu
   let p21:=fun hu=>k68 p4 hu
   let p22:=nn (fun hu=>k413 p16 hu p20 p21 p6)
   let p23:=fun hu=>k121 p22 hu
   let p24:=fun hu=>k190 hu p4
   let p25:=fun hu=>k176 hu a0
   let p26:=nn (fun hu=>k628 hu p23 p24 p21 p25 p3)
   let p27:=fun hu=>k173 hu p26
   let p28:=nn (fun hu=>k14 p19 p27 hu)
   let p29:=fun hu=>k195 hu p28
   let p30:=fun hu=>k125 p28 hu
   let p31:=nn (fun hu=>k477 p0 hu p8 p10)
   let p32:=fun hu=>k370 hu p31
   let p33:=fun hu=>k96 hu p0
   k584 p18 p8 p29 p30 p32 p33 p10 p2 a1
  have k630:c 54 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k512 a0 hu)
   k598 p0
  have k631:c 19 ≠ 0 → c 46 ≠ 2 → c 17 ≠ 0 → c 34 = 0 → c 54 = 1 → c 10 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k328 hu a3
   let p1:=fun hu=>k598 hu
   let p2:=fun hu=>k560 hu p0 p1
   let p3:=fun hu=>k263 hu a4
   let p4:=nn (fun hu=>k37 a0 p3 hu)
   let p5:=fun hu=>k308 hu p4
   let p6:=fun hu=>k234 hu a3
   let p7:=nn (fun hu=>k19 p6 hu p2)
   let p8:=fun hu=>k112 p7 hu
   let p9:=fun hu=>k562 hu a2 p8 a0 p2
   let p10:=nn (fun hu=>k578 a4 hu a0 p9)
   let p11:=fun hu=>k125 p10 hu
   let p12:=fun hu=>k182 p7 hu
   let p13:=nn (fun hu=>k85 hu p12 a1)
   let p14:=fun hu=>k370 hu p13
   let p15:=fun hu=>k198 p13 hu
   k605 p2 p5 p11 a2 p14 p15 p8 a0 a5 a6
  have k632:c 46 ≠ 2 → c 17 ≠ 0 → c 34 = 0 → c 54 = 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k234 hu a2
   let p1:=fun hu=>k328 hu a2
   let p2:=fun hu=>k598 hu
   let p3:=fun hu=>k560 hu p1 p2
   let p4:=nn (fun hu=>k19 p0 hu p3)
   let p5:=fun hu=>k182 p4 hu
   let p6:=nn (fun hu=>k85 hu p5 a0)
   let p7:=fun hu=>k198 p6 hu
   let p8:=nn (fun hu=>k631 hu a0 a1 a2 a3 a4 a5)
   let p9:=fun hu=>k169 hu p8
   let p10:=nn (fun hu=>k18 p9 hu a6)
   let p11:=fun hu=>k274 p10 hu
   let p12:=fun hu=>k203 p8 hu
   let p13:=fun hu=>k112 p4 hu
   let p14:=nn (fun hu=>k76 p12 p13 hu)
   let p15:=fun hu=>k286 p14 hu
   k95 p7 p11 p15
  have k633:c 51 ≠ 0 → c 17 ≠ 0 → c 34 = 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k328 hu a2
   let p1:=fun hu=>k598 hu
   let p2:=fun hu=>k560 hu p0 p1
   let p3:=fun hu=>k349 hu a3
   let p4:=fun hu=>k629 hu p3 a4 a5
   let p5:=fun hu=>k630 hu
   let p6:=nn (fun hu=>k101 p4 hu p5)
   let p7:=fun hu=>k52 hu a3
   let p8:=fun hu=>k485 hu p7 p3
   let p9:=fun hu=>k110 hu a3
   let p10:=nn (fun hu=>k632 hu a1 a2 p6 p8 p3 p9)
   let p11:=fun hu=>k148 hu p10
   let p12:=fun hu=>k200 p10 hu
   let p13:=nn (fun hu=>k95 a0 hu p12)
   let p14:=nn (fun hu=>k580 p13 hu a5 a4)
   let p15:=fun hu=>k250 hu p14
   let p16:=fun hu=>k234 hu a2
   let p17:=nn (fun hu=>k19 p16 hu p2)
   let p18:=fun hu=>k112 p17 hu
   let p19:=fun hu=>k274 hu p13
   let p20:=nn (fun hu=>k18 hu p19 p9)
   let p21:=fun hu=>k169 p20 hu
   let p22:=nn (fun hu=>k605 p2 hu p11 a1 p15 a0 p18 p21 p8 p3)
   let p23:=fun hu=>k562 hu a1 p18 p21 p2
   let p24:=nn (fun hu=>k578 p6 hu p21 p23)
   k195 p22 p24
  have k634:c 17 ≠ 0 → c 13 ≠ 2 → c 30 ≠ 1 → c 34 = 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k633 hu a0 a3 a4 a5 a6)
   let p1:=fun hu=>k270 hu p0
   let p2:=fun hu=>k349 hu a4
   let p3:=nn (fun hu=>k30 p1 hu p2)
   let p4:=fun hu=>k629 hu p2 a5 a6
   let p5:=fun hu=>k630 hu
   let p6:=nn (fun hu=>k101 p4 hu p5)
   let p7:=fun hu=>k52 hu a4
   let p8:=fun hu=>k485 hu p7 p2
   let p9:=fun hu=>k110 hu a4
   let p10:=nn (fun hu=>k632 hu a0 a3 p6 p8 p2 p9)
   let p11:=fun hu=>k88 hu p10
   let p12:=fun hu=>k96 p0 hu
   let p13:=nn (fun hu=>k430 p3 hu p11 p12)
   let p14:=fun hu=>k364 p13 hu
   let p15:=fun hu=>k190 hu a3
   let p16:=nn (fun hu=>k23 p15 hu a1)
   let p17:=fun hu=>k280 p16 hu
   let p18:=nn (fun hu=>k33 a0 p17 hu)
   let p19:=fun hu=>k241 p18 hu
   let p20:=fun hu=>k234 hu a3
   let p21:=fun hu=>k328 hu a3
   let p22:=fun hu=>k598 hu
   let p23:=fun hu=>k560 hu p21 p22
   let p24:=nn (fun hu=>k19 p20 hu p23)
   let p25:=fun hu=>k112 p24 hu
   let p26:=nn (fun hu=>k581 p0 a6 a5 p25 hu)
   let p27:=fun hu=>k306 hu p26
   let p28:=fun hu=>k160 hu p13
   let p29:=fun hu=>k148 hu p10
   let p30:=nn (fun hu=>k44 p21 hu p29)
   let p31:=fun hu=>k153 hu p30
   let p32:=nn (fun hu=>k2 p28 p31 hu)
   let p33:=fun hu=>k186 p32 hu
   let p34:=nn (fun hu=>k4 p27 hu p33)
   let p35:=fun hu=>k219 p34 hu
   let p36:=nn (fun hu=>k81 hu p35 p19)
   let p37:=fun hu=>k149 hu p36
   let p38:=fun hu=>k432 hu p19 p37 a2 a1
   let p39:=nn (fun hu=>k41 p14 hu p38)
   let p40:=fun hu=>k325 p32 hu
   let p41:=nn (fun hu=>k54 p37 hu p40)
   k254 p39 p41
  have k635:c 51 = 0 → c 17 = 0 → c 34 = 0 → c 16 ≠ 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k328 hu a2
   let p1:=fun hu=>k198 hu a0
   let p2:=fun hu=>k114 hu a1
   let p3:=fun hu=>k598 hu
   let p4:=fun hu=>k560 hu p0 p3
   let p5:=nn (fun hu=>k19 p2 hu p4)
   let p6:=fun hu=>k182 p5 hu
   let p7:=nn (fun hu=>k85 p1 p6 hu)
   let p8:=fun hu=>k148 hu p7
   let p9:=nn (fun hu=>k44 p0 hu p8)
   let p10:=fun hu=>k270 hu a0
   let p11:=nn (fun hu=>k30 p10 hu a3)
   let p12:=fun hu=>k284 hu a0
   let p13:=nn (fun hu=>k436 a1 p4 p12 hu)
   let p14:=fun hu=>k84 p13 hu
   let p15:=fun hu=>k96 a0 hu
   let p16:=fun hu=>k112 p5 hu
   let p17:=nn (fun hu=>k581 a0 a5 a4 p16 hu)
   let p18:=fun hu=>k306 hu p17
   let p19:=fun hu=>k219 hu p13
   let p20:=nn (fun hu=>k4 p18 p19 hu)
   let p21:=fun hu=>k195 p20 hu
   k508 p9 p11 p0 p4 p14 p12 p15 p21
  have k636:c 19 = 0 → c 51 ≠ 0 → c 41 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k169 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a3)
   let p2:=fun hu=>k274 p1 hu
   let p3:=fun hu=>k203 a0 hu
   let p4:=nn (fun hu=>k76 p3 a2 hu)
   let p5:=fun hu=>k286 p4 hu
   k95 a1 p2 p5
  have k637:c 5 ≠ 0 → c 19 ≠ 0 → c 51 ≠ 0 → c 17 = 0 → c 12 = 1 → c 54 = 1 → c 10 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k182 a4 hu
   let p1:=fun hu=>k112 a4 hu
   let p2:=fun hu=>k586 hu a3 a0 p0 a2 p1 a6 a7
   let p3:=nn (fun hu=>k578 a5 p2 a1 hu)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k219 p3 hu
   k538 a3 a6 a7 a0 p4 p5
  have k638:c 17 = 0 → c 34 = 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k349 hu a2
   let p1:=fun hu=>k635 hu a0 a1 p0 a3 a4
   let p2:=fun hu=>k114 hu a0
   let p3:=fun hu=>k328 hu a1
   let p4:=fun hu=>k598 hu
   let p5:=fun hu=>k560 hu p3 p4
   let p6:=nn (fun hu=>k19 p2 hu p5)
   let p7:=fun hu=>k112 p6 hu
   let p8:=fun hu=>k110 hu a2
   let p9:=fun hu=>k636 hu p1 p7 p8
   let p10:=fun hu=>k629 hu p0 a3 a4
   let p11:=fun hu=>k630 hu
   let p12:=nn (fun hu=>k101 p10 hu p11)
   let p13:=fun hu=>k52 hu a2
   let p14:=fun hu=>k485 hu p13 p0
   let p15:=nn (fun hu=>k637 hu p9 p1 a0 p6 p12 p14 p0)
   let p16:=fun hu=>k250 p15 hu
   let p17:=fun hu=>k580 hu p16 a4 a3
   let p18:=fun hu=>k370 p15 hu
   let p19:=fun hu=>k477 hu p18 p5 p7
   k95 p1 p17 p19
  have k639:c 34 = 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k638 hu a0 a1 a2 a3
   let p1:=fun hu=>k234 hu a0
   let p2:=fun hu=>k328 hu a0
   let p3:=fun hu=>k598 hu
   let p4:=fun hu=>k560 hu p2 p3
   let p5:=nn (fun hu=>k19 p1 hu p4)
   let p6:=fun hu=>k115 p5 hu
   let p7:=nn (fun hu=>k33 p0 p6 hu)
   let p8:=fun hu=>k349 hu a1
   let p9:=fun hu=>k629 hu p8 a2 a3
   let p10:=fun hu=>k630 hu
   let p11:=nn (fun hu=>k101 p9 hu p10)
   let p12:=fun hu=>k52 hu a1
   let p13:=fun hu=>k485 hu p12 p8
   let p14:=fun hu=>k110 hu a1
   let p15:=nn (fun hu=>k632 hu p0 a0 p11 p13 p8 p14)
   let p16:=fun hu=>k88 hu p15
   let p17:=fun hu=>k68 a0 hu
   let p18:=nn (fun hu=>k413 p7 hu p16 p17 p2)
   let p19:=fun hu=>k281 hu p7
   let p20:=nn (fun hu=>k634 p0 p19 hu a0 a1 a2 a3)
   k121 p18 p20
  have k640:c 51 = 0 → c 37 = 0 → c 12 = 1 → c 17 ≠ 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k112 a2 hu
   let p1:=nn (fun hu=>k581 a0 a6 a5 p0 hu)
   let p2:=fun hu=>k306 hu p1
   let p3:=fun hu=>k172 hu a1
   let p4:=fun hu=>k349 hu a4
   let p5:=fun hu=>k629 hu p4 a5 a6
   let p6:=fun hu=>k630 hu
   let p7:=nn (fun hu=>k101 p5 hu p6)
   let p8:=fun hu=>k362 hu p7
   let p9:=nn (fun hu=>k14 p3 p8 hu)
   let p10:=fun hu=>k195 hu p9
   let p11:=nn (fun hu=>k4 p2 hu p10)
   let p12:=fun hu=>k287 hu a1
   let p13:=fun hu=>k270 hu a0
   let p14:=nn (fun hu=>k30 p13 hu p4)
   let p15:=fun hu=>k182 a2 hu
   let p16:=fun hu=>k96 a0 hu
   let p17:=nn (fun hu=>k430 p14 hu p15 p16)
   let p18:=fun hu=>k364 p17 hu
   let p19:=fun hu=>k577 hu a6 a5
   let p20:=fun hu=>k160 hu p17
   let p21:=fun hu=>k259 a1 hu
   let p22:=nn (fun hu=>k613 p12 p18 p19 p20 a3 p10 hu p21)
   k219 p11 p22
  have k641:c 37 = 0 → c 12 = 1 → c 17 ≠ 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k640 hu a0 a1 a2 a3 a4 a5
   let p1:=fun hu=>k22 a1 hu
   let p2:=fun hu=>k172 hu a0
   let p3:=fun hu=>k349 hu a3
   let p4:=fun hu=>k629 hu p3 a4 a5
   let p5:=fun hu=>k630 hu
   let p6:=nn (fun hu=>k101 p4 hu p5)
   let p7:=fun hu=>k362 hu p6
   let p8:=nn (fun hu=>k14 p2 p7 hu)
   let p9:=fun hu=>k195 hu p8
   let p10:=fun hu=>k287 hu a0
   let p11:=fun hu=>k235 a1 hu
   let p12:=nn (fun hu=>k67 p10 p11 hu)
   let p13:=fun hu=>k330 hu p12
   let p14:=fun hu=>k112 a1 hu
   let p15:=fun hu=>k110 hu a3
   let p16:=fun hu=>k636 hu p0 p14 p15
   let p17:=fun hu=>k52 hu a3
   let p18:=fun hu=>k485 hu p17 p3
   let p19:=nn (fun hu=>k605 p1 p9 p13 a2 hu p0 p14 p16 p18 p3)
   let p20:=fun hu=>k250 p19 hu
   let p21:=fun hu=>k580 hu p20 a5 a4
   let p22:=fun hu=>k370 p19 hu
   let p23:=fun hu=>k477 hu p22 p1 p14
   k95 p0 p21 p23
  have k642:c 51 ≠ 0 → c 12 = 1 → c 17 ≠ 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k22 a1 hu
   let p1:=fun hu=>k349 hu a3
   let p2:=fun hu=>k629 hu p1 a4 a5
   let p3:=fun hu=>k630 hu
   let p4:=nn (fun hu=>k101 p2 hu p3)
   let p5:=fun hu=>k112 a1 hu
   let p6:=fun hu=>k110 hu a3
   let p7:=fun hu=>k636 hu a0 p5 p6
   let p8:=fun hu=>k562 hu a2 p5 p7 p0
   let p9:=nn (fun hu=>k578 p4 hu p7 p8)
   let p10:=fun hu=>k195 hu p9
   let p11:=fun hu=>k639 hu a3 a4 a5
   let p12:=fun hu=>k235 a1 hu
   let p13:=nn (fun hu=>k67 p11 p12 hu)
   let p14:=fun hu=>k330 hu p13
   let p15:=fun hu=>k52 hu a3
   let p16:=fun hu=>k485 hu p15 p1
   let p17:=nn (fun hu=>k605 p0 p10 p14 a2 hu a0 p5 p7 p16 p1)
   let p18:=fun hu=>k250 p17 hu
   let p19:=fun hu=>k580 hu p18 a5 a4
   let p20:=fun hu=>k370 p17 hu
   let p21:=fun hu=>k477 hu p20 p0 p5
   k95 a0 p19 p21
  have k643:c 2 = 1 → c 20 ≠ 0 → c 1 ≠ 0 → c 30 ≠ 1 → c 13 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k219 a0 hu
   let p1:=nn (fun hu=>k81 hu p0 a5)
   let p2:=fun hu=>k149 hu p1
   let p3:=fun hu=>k432 hu a5 p2 a3 a4
   let p4:=nn (fun hu=>k41 a1 hu p3)
   let p5:=fun hu=>k185 hu a0
   let p6:=nn (fun hu=>k2 a2 p5 hu)
   let p7:=fun hu=>k325 p6 hu
   let p8:=nn (fun hu=>k54 p2 hu p7)
   k254 p4 p8
  have k644:c 12 = 1 → c 17 ≠ 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k349 hu a2
   let p1:=fun hu=>k629 hu p0 a3 a4
   let p2:=fun hu=>k630 hu
   let p3:=nn (fun hu=>k101 p1 hu p2)
   let p4:=fun hu=>k362 hu p3
   let p5:=nn (fun hu=>k642 hu a0 a1 a2 a3 a4)
   let p6:=fun hu=>k112 a0 hu
   let p7:=nn (fun hu=>k581 p5 a4 a3 p6 hu)
   let p8:=fun hu=>k306 hu p7
   let p9:=fun hu=>k270 hu p5
   let p10:=nn (fun hu=>k30 p9 hu p0)
   let p11:=fun hu=>k182 a0 hu
   let p12:=fun hu=>k96 p5 hu
   let p13:=nn (fun hu=>k430 p10 hu p11 p12)
   let p14:=fun hu=>k364 p13 hu
   let p15:=fun hu=>k160 hu p13
   let p16:=fun hu=>k641 hu a0 a1 a2 a3 a4
   let p17:=fun hu=>k639 hu a2 a3 a4
   let p18:=fun hu=>k235 a0 hu
   let p19:=nn (fun hu=>k67 p17 p18 hu)
   let p20:=fun hu=>k289 p19 hu
   let p21:=nn (fun hu=>k71 p16 hu p20)
   let p22:=fun hu=>k142 hu p21
   let p23:=fun hu=>k192 hu p19
   let p24:=fun hu=>k115 a0 hu
   let p25:=nn (fun hu=>k33 a1 p24 hu)
   let p26:=fun hu=>k241 p25 hu
   let p27:=fun hu=>k643 hu p14 p15 p22 p23 p26
   let p28:=nn (fun hu=>k4 p8 p27 hu)
   let p29:=fun hu=>k195 p28 hu
   let p30:=nn (fun hu=>k14 hu p4 p29)
   let p31:=fun hu=>k123 p30 hu
   let p32:=fun hu=>k186 hu p28
   let p33:=nn (fun hu=>k2 p15 hu p32)
   let p34:=fun hu=>k153 p33 hu
   let p35:=fun hu=>k330 hu p19
   k44 p31 p34 p35
  have k645:c 2 = 2 → c 5 = 0 → c 12 ≠ 1 → c 34 ≠ 0 → c 9 ≠ 1 → c 49 ≠ 1 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=nn (fun hu=>k14 hu a4 p0)
   let p2:=fun hu=>k123 p1 hu
   let p3:=fun hu=>k598 hu
   let p4:=fun hu=>k560 hu p2 p3
   let p5:=nn (fun hu=>k19 hu a2 p4)
   let p6:=fun hu=>k114 p5 hu
   let p7:=fun hu=>k220 a0 hu
   let p8:=fun hu=>k160 hu a1
   let p9:=fun hu=>k186 hu a0
   let p10:=nn (fun hu=>k2 p8 hu p9)
   let p11:=fun hu=>k324 p10 hu
   let p12:=fun hu=>k10 a1 hu
   let p13:=fun hu=>k153 p10 hu
   let p14:=nn (fun hu=>k44 p2 p13 hu)
   let p15:=fun hu=>k330 p14 hu
   let p16:=nn (fun hu=>k67 a3 hu p15)
   let p17:=fun hu=>k191 hu p16
   let p18:=fun hu=>k172 p1 hu
   let p19:=fun hu=>k288 p16 hu
   let p20:=nn (fun hu=>k71 p18 p19 hu)
   let p21:=fun hu=>k143 hu p20
   let p22:=fun hu=>k518 hu a5 p18 p17 p15
   let p23:=nn (fun hu=>k488 hu p7 p11 p9 p12 a6 p17 p21 p22 p3)
   let p24:=fun hu=>k370 a1 hu
   let p25:=fun hu=>k261 p20 hu
   let p26:=nn (fun hu=>k457 p6 p23 p17 p15 p21 p8 p24 hu p22 p25 p3)
   let p27:=fun hu=>k209 hu p23
   k477 p26 p24 p4 p27
  have k646:c 1 = 1 → c 37 ≠ 1 → c 5 = 0 → c 17 ≠ 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k639 hu a4 a5 a6
   let p1:=fun hu=>k364 a2 hu
   let p2:=fun hu=>k577 hu a6 a5
   let p3:=fun hu=>k3 hu a0
   let p4:=fun hu=>k644 hu a3 a4 a5 a6
   let p5:=fun hu=>k349 hu a4
   let p6:=fun hu=>k629 hu p5 a5 a6
   let p7:=fun hu=>k630 hu
   let p8:=nn (fun hu=>k101 p6 hu p7)
   let p9:=fun hu=>k362 hu p8
   let p10:=fun hu=>k177 hu p8
   let p11:=fun hu=>k52 hu a4
   let p12:=fun hu=>k485 hu p11 p5
   let p13:=fun hu=>k645 hu a2 p4 p0 p9 p10 p12
   let p14:=fun hu=>k185 a0 hu
   let p15:=nn (fun hu=>k4 hu p14 p13)
   let p16:=fun hu=>k306 p15 hu
   let p17:=nn (fun hu=>k578 p8 hu p16 p14)
   let p18:=fun hu=>k174 p17 hu
   let p19:=nn (fun hu=>k71 hu a1 p18)
   let p20:=fun hu=>k259 p19 hu
   let p21:=nn (fun hu=>k613 p0 p1 p2 p3 a3 p13 hu p20)
   let p22:=fun hu=>k209 hu p21
   let p23:=fun hu=>k581 hu a6 a5 p22 p16
   let p24:=fun hu=>k250 a2 hu
   let p25:=fun hu=>k580 hu p24 a6 a5
   let p26:=nn (fun hu=>k95 p23 p25 hu)
   let p27:=fun hu=>k370 a2 hu
   let p28:=fun hu=>k240 hu p21
   let p29:=nn (fun hu=>k33 a3 p28 hu)
   let p30:=fun hu=>k116 hu p29
   k477 p26 p27 p30 p22
  have k647:c 45 = 1 → c 41 ≠ 1 → c 2 ≠ 2 → c 51 ≠ 1 → c 46 ≠ 0 → c 17 ≠ 0 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k219 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a2)
   let p2:=fun hu=>k306 p1 hu
   let p3:=fun hu=>k581 hu a7 a6 a1 p2
   let p4:=fun hu=>k240 hu a0
   let p5:=nn (fun hu=>k33 a5 p4 hu)
   let p6:=fun hu=>k116 hu p5
   let p7:=fun hu=>k477 hu a4 p6 a1
   k95 p3 a3 p7
  have k648:c 37 = 2 → c 21 ≠ 2 → c 34 ≠ 0 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k14 hu a3 p0)
   let p2:=fun hu=>k123 p1 hu
   let p3:=fun hu=>k289 hu a0
   let p4:=nn (fun hu=>k67 a2 hu p3)
   let p5:=fun hu=>k329 hu p4
   k44 p2 p5 a1
  have k649:c 45 = 1 → c 2 ≠ 2 → c 51 ≠ 1 → c 46 ≠ 0 → c 17 ≠ 0 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k209 hu a0
   k647 a0 p0 a1 a2 a3 a4 a5 a6
  have k650:c 37 ≠ 1 → c 5 = 0 → c 17 ≠ 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k639 hu a3 a4 a5
   let p1:=fun hu=>k364 a1 hu
   let p2:=fun hu=>k577 hu a5 a4
   let p3:=fun hu=>k160 hu a1
   let p4:=fun hu=>k646 hu a0 a1 a2 a3 a4 a5
   let p5:=nn (fun hu=>k2 p3 p4 hu)
   let p6:=fun hu=>k186 p5 hu
   let p7:=fun hu=>k250 a1 hu
   let p8:=fun hu=>k580 hu p7 a5 a4
   let p9:=fun hu=>k370 a1 hu
   let p10:=fun hu=>k649 hu p6 p8 p9 a2 a4 a5
   let p11:=fun hu=>k154 p5 hu
   let p12:=fun hu=>k349 hu a3
   let p13:=fun hu=>k629 hu p12 a4 a5
   let p14:=fun hu=>k630 hu
   let p15:=nn (fun hu=>k101 p13 hu p14)
   let p16:=fun hu=>k362 hu p15
   let p17:=fun hu=>k648 hu p11 p0 p16
   let p18:=nn (fun hu=>k71 hu a0 p17)
   let p19:=fun hu=>k259 p18 hu
   k613 p0 p1 p2 p3 a2 p6 p10 p19
  have k651:c 45 = 2 → c 13 ≠ 2 → c 30 ≠ 1 → c 20 ≠ 0 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k241 hu a0
   let p1:=nn (fun hu=>k33 a4 hu p0)
   let p2:=fun hu=>k280 hu p1
   let p3:=nn (fun hu=>k23 hu p2 a1)
   let p4:=fun hu=>k120 p3 hu
   let p5:=nn (fun hu=>k58 p4 a2 hu)
   let p6:=fun hu=>k119 hu p5
   let p7:=nn (fun hu=>k469 hu p1 p4 p6)
   let p8:=fun hu=>k315 hu p7
   let p9:=fun hu=>k151 hu a0
   let p10:=nn (fun hu=>k54 p8 hu p9)
   let p11:=fun hu=>k254 hu p10
   let p12:=nn (fun hu=>k431 p7 hu a2 a1)
   let p13:=fun hu=>k139 p12 hu
   k41 a3 p11 p13
  have k652:c 5 = 0 → c 17 ≠ 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k644 hu a1 a2 a3 a4
   let p1:=fun hu=>k639 hu a2 a3 a4
   let p2:=nn (fun hu=>k650 hu a0 a1 a2 a3 a4)
   let p3:=fun hu=>k173 hu p2
   let p4:=fun hu=>k349 hu a2
   let p5:=fun hu=>k629 hu p4 a3 a4
   let p6:=fun hu=>k630 hu
   let p7:=nn (fun hu=>k101 p5 hu p6)
   let p8:=fun hu=>k177 hu p7
   let p9:=fun hu=>k52 hu a2
   let p10:=fun hu=>k485 hu p9 p4
   let p11:=fun hu=>k645 hu a0 p0 p1 p3 p8 p10
   let p12:=fun hu=>k250 a0 hu
   let p13:=fun hu=>k580 hu p12 a4 a3
   let p14:=fun hu=>k370 a0 hu
   let p15:=fun hu=>k649 hu p11 p13 p14 a1 a3 a4
   let p16:=fun hu=>k288 hu p2
   let p17:=nn (fun hu=>k67 p1 p16 hu)
   let p18:=fun hu=>k192 hu p17
   let p19:=fun hu=>k142 hu p2
   let p20:=fun hu=>k364 a0 hu
   let p21:=fun hu=>k651 hu p18 p19 p20 a1
   let p22:=nn (fun hu=>k81 hu p15 p21)
   let p23:=fun hu=>k218 hu p22
   let p24:=fun hu=>k160 hu a0
   let p25:=fun hu=>k643 hu p20 p24 p19 p18 p21
   k4 p23 p25 p11
  have k653:c 45 = 1 → c 46 ≠ 0 → c 41 ≠ 0 → c 21 ≠ 2 → c 12 ≠ 2 → c 5 ≠ 0 → c 9 ≠ 1 → c 19 ≠ 1 → c 16 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k209 hu a0
   let p1:=nn (fun hu=>k76 a2 p0 hu)
   let p2:=fun hu=>k205 hu p1
   let p3:=nn (fun hu=>k37 hu a7 p2)
   let p4:=fun hu=>k306 hu p3
   let p5:=fun hu=>k219 hu a0
   let p6:=nn (fun hu=>k4 p4 p5 hu)
   let p7:=fun hu=>k195 p6 hu
   let p8:=nn (fun hu=>k14 hu a6 p7)
   let p9:=fun hu=>k123 p8 hu
   let p10:=nn (fun hu=>k636 p3 hu p0 a9)
   let p11:=fun hu=>k270 hu p10
   let p12:=nn (fun hu=>k30 p11 hu a8)
   let p13:=fun hu=>k84 a0 hu
   let p14:=fun hu=>k477 hu a1 a4 p0
   let p15:=fun hu=>k508 hu p12 p9 a4 p13 a2 p14 p7
   k44 p9 p15 a3
  have k654:c 2 = 2 → c 21 ≠ 2 → c 5 ≠ 0 → c 12 ≠ 1 → c 54 = 1 → c 16 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k362 hu a4
   let p1:=fun hu=>k195 a0 hu
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k123 p2 hu
   let p4:=nn (fun hu=>k619 p3 a3 a1 hu)
   let p5:=fun hu=>k88 hu p4
   let p6:=fun hu=>k200 p4 hu
   let p7:=fun hu=>k430 hu a2 p5 p6
   let p8:=nn (fun hu=>k30 hu p7 a5)
   let p9:=fun hu=>k6 hu a0
   let p10:=nn (fun hu=>k578 a4 p1 hu p9)
   let p11:=fun hu=>k169 hu p10
   let p12:=nn (fun hu=>k18 p11 hu a6)
   let p13:=fun hu=>k274 p12 hu
   let p14:=nn (fun hu=>k95 hu p13 p6)
   k270 p8 p14
  have k655:c 21 ≠ 0 → c 2 ≠ 2 → c 21 ≠ 2 → c 12 ≠ 2 → c 5 ≠ 0 → c 12 ≠ 1 → c 17 ≠ 0 → c 10 ≠ 1 → c 16 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k44 a0 hu a2)
   let p1:=fun hu=>k147 p0 hu
   let p2:=nn (fun hu=>k619 a0 a5 a2 hu)
   let p3:=fun hu=>k200 p2 hu
   let p4:=fun hu=>k430 hu a4 p1 p3
   let p5:=nn (fun hu=>k30 hu p4 a8)
   let p6:=fun hu=>k270 p5 hu
   let p7:=nn (fun hu=>k95 p6 hu p3)
   let p8:=fun hu=>k285 hu p7
   let p9:=nn (fun hu=>k605 a3 a1 a2 a6 a4 p6 p8 hu a7 a8)
   k636 p9 p6 p8 a9
  have k656:c 5 = 1 → c 2 ≠ 2 → c 46 ≠ 0 → c 21 ≠ 2 → c 12 ≠ 2 → c 5 ≠ 0 → c 17 ≠ 0 → c 10 ≠ 1 → c 16 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k30 hu p0 a8)
   let p2:=fun hu=>k270 p1 hu
   let p3:=fun hu=>k371 a0 hu
   let p4:=nn (fun hu=>k85 a2 p3 hu)
   let p5:=fun hu=>k200 p4 hu
   let p6:=nn (fun hu=>k95 p2 hu p5)
   let p7:=fun hu=>k285 hu p6
   let p8:=nn (fun hu=>k605 a4 a1 a3 a6 a5 p2 p7 hu a7 a8)
   k636 p8 p2 p7 a9
  have k657:c 37 = 1 → c 5 ≠ 0 → c 12 ≠ 1 → c 17 ≠ 0 → c 34 ≠ 0 → c 54 = 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k288 hu a0
   let p1:=nn (fun hu=>k67 a4 p0 hu)
   let p2:=fun hu=>k330 hu p1
   let p3:=fun hu=>k654 hu p2 a1 a2 a5 a7 a8
   let p4:=fun hu=>k236 hu p1
   let p5:=nn (fun hu=>k655 hu p3 p2 p4 a1 a2 a3 a6 a7 a8)
   let p6:=fun hu=>k152 hu p5
   let p7:=fun hu=>k146 p5 hu
   let p8:=fun hu=>k656 hu p3 p7 p2 p4 a1 a3 a6 a7 a8
   let p9:=nn (fun hu=>k9 a1 p8 hu)
   let p10:=fun hu=>k162 hu p9
   let p11:=nn (fun hu=>k2 p6 hu p10)
   let p12:=fun hu=>k185 p11 hu
   let p13:=nn (fun hu=>k4 hu p12 p3)
   let p14:=fun hu=>k218 p13 hu
   let p15:=nn (fun hu=>k19 hu a2 p4)
   let p16:=fun hu=>k111 p15 hu
   let p17:=fun hu=>k173 hu a0
   let p18:=fun hu=>k263 hu a5
   let p19:=fun hu=>k653 hu p7 p16 p2 p4 a1 p17 p18 a7 a8
   let p20:=nn (fun hu=>k81 p14 p19 hu)
   let p21:=fun hu=>k192 hu p1
   let p22:=fun hu=>k142 hu a0
   let p23:=nn (fun hu=>k651 p20 p21 p22 hu a3)
   let p24:=nn (fun hu=>k392 p20 hu p10 p12)
   let p25:=nn (fun hu=>k399 p24 p10 hu a1)
   k42 p23 p25
  have k658:c 34 = 2 → c 37 ≠ 1 → c 5 ≠ 0 → c 12 ≠ 1 → c 17 ≠ 0 → c 54 = 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 11 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k330 hu a0
   let p1:=fun hu=>k654 hu p0 a2 a3 a5 a7 a8
   let p2:=fun hu=>k236 hu a0
   let p3:=nn (fun hu=>k655 hu p1 p0 p2 a2 a3 a4 a6 a7 a8)
   let p4:=fun hu=>k146 p3 hu
   let p5:=fun hu=>k656 hu p1 p4 p0 p2 a2 a4 a6 a7 a8
   let p6:=nn (fun hu=>k19 hu a3 p2)
   let p7:=fun hu=>k111 p6 hu
   let p8:=fun hu=>k362 hu a5
   let p9:=fun hu=>k263 hu a5
   let p10:=fun hu=>k653 hu p4 p7 p0 p2 a2 p8 p9 a7 a8
   let p11:=fun hu=>k289 a0 hu
   let p12:=nn (fun hu=>k71 hu a1 p11)
   let p13:=fun hu=>k259 p12 hu
   k615 a4 p3 p5 p1 p10 p13 a6 a9
  have k659:c 12 ≠ 2 → c 49 ≠ 0 → c 21 = 0 → c 21 ≠ 2 → c 2 ≠ 2 → c 5 ≠ 0 → c 12 ≠ 1 → c 17 ≠ 0 → c 9 ≠ 1 → c 19 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 11 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=fun hu=>k146 a2 hu
   let p1:=fun hu=>k656 hu a4 p0 a3 a0 a5 a7 a10 a11 a12
   let p2:=nn (fun hu=>k19 hu a6 a0)
   let p3:=fun hu=>k111 p2 hu
   let p4:=fun hu=>k653 hu p0 p3 a3 a0 a5 a8 a9 a11 a12
   k615 a7 a2 p1 a4 p4 a1 a10 a13
  have k660:c 49 ≠ 0 → c 21 = 0 → c 52 ≠ 2 → c 21 ≠ 2 → c 2 ≠ 2 → c 5 ≠ 0 → c 12 ≠ 1 → c 17 ≠ 0 → c 9 ≠ 1 → c 19 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=nn (fun hu=>k659 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a2)
   let p1:=fun hu=>k116 p0 hu
   let p2:=nn (fun hu=>k33 a7 hu p1)
   let p3:=fun hu=>k183 p0 hu
   let p4:=nn (fun hu=>k620 a1 hu a4 a7 p3 a0 a10 a2)
   k240 p2 p4
  have k661:c 21 ≠ 2 → c 2 ≠ 2 → c 21 ≠ 1 → c 37 ≠ 1 → c 5 ≠ 0 → c 12 ≠ 1 → c 17 ≠ 0 → c 34 ≠ 0 → c 9 ≠ 1 → c 19 ≠ 1 → c 10 ≠ 1 → c 16 ≠ 2 → c 11 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=fun hu=>k648 hu a0 a7 a8
   let p1:=nn (fun hu=>k71 hu a3 p0)
   let p2:=nn (fun hu=>k44 hu a2 a0)
   let p3:=nn (fun hu=>k660 hu p2 a13 a0 a1 a4 a5 a6 a8 a9 a10 a11 a12)
   k259 p1 p3
  have k662:c 2 ≠ 2 → c 17 ≠ 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k639 hu a2 a3 a4
   let p1:=fun hu=>k652 hu a1 a2 a3 a4
   let p2:=fun hu=>k644 hu a1 a2 a3 a4
   let p3:=fun hu=>k349 hu a2
   let p4:=fun hu=>k629 hu p3 a3 a4
   let p5:=fun hu=>k630 hu
   let p6:=nn (fun hu=>k101 p4 hu p5)
   let p7:=fun hu=>k52 hu a2
   let p8:=fun hu=>k485 hu p7 p3
   let p9:=fun hu=>k110 hu a2
   let p10:=fun hu=>k657 hu p1 p2 a1 p0 p6 p8 p3 p9
   let p11:=fun hu=>k577 hu a4 a3
   let p12:=fun hu=>k658 hu p10 p1 p2 a1 p6 p8 p3 p9 p11
   let p13:=nn (fun hu=>k67 p0 hu p12)
   let p14:=fun hu=>k329 hu p13
   let p15:=fun hu=>k362 hu p6
   let p16:=fun hu=>k263 hu p6
   let p17:=nn (fun hu=>k661 hu a0 p14 p10 p1 p2 a1 p0 p15 p16 p8 p3 p9 p11)
   let p18:=fun hu=>k154 hu p17
   let p19:=fun hu=>k125 hu p17
   let p20:=nn (fun hu=>k14 hu p15 p19)
   let p21:=fun hu=>k193 hu p20
   let p22:=nn (fun hu=>k4 p21 hu a0)
   let p23:=fun hu=>k185 hu p22
   let p24:=fun hu=>k191 hu p13
   let p25:=fun hu=>k177 hu p6
   let p26:=fun hu=>k172 p20 hu
   let p27:=fun hu=>k518 hu p25 p26 p24 p12
   let p28:=nn (fun hu=>k71 p26 p10 hu)
   let p29:=fun hu=>k261 p28 hu
   let p30:=fun hu=>k598 hu
   let p31:=fun hu=>k442 p24 a1 hu p12 p27 p29 p30
   let p32:=fun hu=>k46 hu p17
   let p33:=nn (fun hu=>k602 p32 p0 p10 p19 hu)
   let p34:=fun hu=>k199 p33 hu
   let p35:=fun hu=>k86 hu p33
   let p36:=fun hu=>k649 hu a0 p34 p35 a1 a3 a4
   let p37:=fun hu=>k143 hu p28
   let p38:=fun hu=>k371 hu p33
   let p39:=nn (fun hu=>k507 p18 p31 a1 p36 p24 p37 p38 p8 hu p27 p30)
   let p40:=fun hu=>k151 hu p39
   let p41:=nn (fun hu=>k500 p18 hu p23 p8 p3 p40)
   let p42:=fun hu=>k367 hu p41
   let p43:=fun hu=>k382 hu
   let p44:=fun hu=>k460 hu a1 p24 p37 p27 p30
   let p45:=fun hu=>k540 hu p44 p8 p3 p1 p23
   let p46:=nn (fun hu=>k26 p45 hu p31)
   let p47:=fun hu=>k301 p46 hu
   let p48:=nn (fun hu=>k61 p43 p47 hu)
   let p49:=fun hu=>k283 hu p48
   k17 p42 p8 p49
  have k663:c 17 ≠ 0 → c 26 = 2 → c 53 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k349 hu a1
   let p1:=fun hu=>k629 hu p0 a2 a3
   let p2:=fun hu=>k630 hu
   let p3:=nn (fun hu=>k101 p1 hu p2)
   let p4:=fun hu=>k362 hu p3
   let p5:=nn (fun hu=>k662 hu a0 a1 a2 a3)
   let p6:=fun hu=>k195 p5 hu
   let p7:=nn (fun hu=>k14 hu p4 p6)
   let p8:=fun hu=>k172 p7 hu
   let p9:=fun hu=>k652 hu a0 a1 a2 a3
   let p10:=fun hu=>k644 hu a0 a1 a2 a3
   let p11:=fun hu=>k639 hu a1 a2 a3
   let p12:=fun hu=>k52 hu a1
   let p13:=fun hu=>k485 hu p12 p0
   let p14:=fun hu=>k110 hu a1
   let p15:=fun hu=>k657 hu p9 p10 a0 p11 p3 p13 p0 p14
   let p16:=nn (fun hu=>k71 p8 p15 hu)
   let p17:=fun hu=>k143 hu p16
   let p18:=fun hu=>k577 hu a3 a2
   let p19:=fun hu=>k658 hu p15 p9 p10 a0 p3 p13 p0 p14 p18
   let p20:=nn (fun hu=>k67 p11 hu p19)
   let p21:=fun hu=>k191 hu p20
   let p22:=fun hu=>k177 hu p3
   let p23:=fun hu=>k518 hu p22 p8 p21 p19
   let p24:=fun hu=>k598 hu
   let p25:=fun hu=>k460 hu a0 p21 p17 p23 p24
   let p26:=nn (fun hu=>k654 p5 hu p9 p10 p3 p0 p14)
   let p27:=fun hu=>k46 hu p26
   let p28:=nn (fun hu=>k602 p27 p11 p15 p6 hu)
   let p29:=fun hu=>k371 hu p28
   let p30:=fun hu=>k220 p5 hu
   let p31:=fun hu=>k186 hu p5
   let p32:=fun hu=>k428 hu p17 p21 p29 p30 p13 p31 p23 p24
   let p33:=nn (fun hu=>k33 a0 p32 hu)
   let p34:=fun hu=>k261 p16 hu
   let p35:=fun hu=>k442 p21 a0 hu p19 p23 p34 p24
   let p36:=nn (fun hu=>k507 p31 p35 a0 hu p21 p17 p29 p13 p30 p23 p24)
   let p37:=fun hu=>k82 hu p36
   let p38:=nn (fun hu=>k563 p33 hu p37 p25)
   let p39:=fun hu=>k55 hu p38
   let p40:=fun hu=>k424 hu p17 p21 p25 p39 p23 p24
   let p41:=nn (fun hu=>k9 p9 p29 hu)
   let p42:=fun hu=>k366 p41 hu
   let p43:=nn (fun hu=>k41 hu p40 p42)
   let p44:=fun hu=>k367 hu p43
   let p45:=nn (fun hu=>k17 p44 p13 hu)
   let p46:=fun hu=>k382 hu
   let p47:=fun hu=>k258 p33 hu
   let p48:=nn (fun hu=>k62 hu p25 p47)
   let p49:=fun hu=>k303 hu p48
   let p50:=nn (fun hu=>k26 p49 hu p35)
   let p51:=fun hu=>k301 p50 hu
   let p52:=nn (fun hu=>k61 p46 p51 hu)
   k283 p45 p52
  have k664:c 2 = 2 → c 5 ≠ 0 → c 45 ≠ 0 → c 12 ≠ 0 → c 54 = 1 → c 16 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=fun hu=>k6 hu a0
   let p2:=nn (fun hu=>k578 a4 p0 hu p1)
   let p3:=fun hu=>k220 a0 hu
   let p4:=nn (fun hu=>k81 a2 hu p3)
   let p5:=fun hu=>k209 hu p4
   let p6:=nn (fun hu=>k636 p2 hu p5 a6)
   let p7:=fun hu=>k270 hu p6
   let p8:=fun hu=>k362 hu a4
   let p9:=nn (fun hu=>k14 hu p8 p0)
   let p10:=fun hu=>k123 p9 hu
   let p11:=fun hu=>k598 hu
   let p12:=fun hu=>k560 hu p10 p11
   let p13:=nn (fun hu=>k19 a3 hu p12)
   let p14:=fun hu=>k182 p13 hu
   let p15:=fun hu=>k96 p6 hu
   let p16:=fun hu=>k430 hu a1 p14 p15
   k30 p7 p16 a5
  have k665:c 3 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k7 a0 hu a1)
   k383 p0
  have k666:c 8 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k13 a0 hu a1)
   k381 p0
  have k667:c 18 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k36 a0 hu a1)
   k388 p0
  have k668:c 25 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k49 a0 hu a1)
   k386 p0
  have k669:c 31 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k61 hu a0 a1)
   k382 p0
  have k670:c 38 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k73 a0 hu a1)
   let p1:=fun hu=>k360 p0 hu
   k597 p1
  have k671:c 54 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k101 a0 a1 hu)
   let p1:=nn (fun hu=>k512 p0 hu)
   k598 p1
  have k672:c 30 = 1 → c 27 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k408 a0 a1 a2 hu)
   k598 p0
  have k673:c 20 = 1 → c 28 ≠ 0 → c 13 ≠ 1 → c 24 ≠ 0 → c 32 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k424 a0 a5 a2 a4 a1 a3 hu)
   k598 p0
  have k674:c 17 = 1 → c 30 ≠ 2 → c 10 ≠ 1 → c 5 ≠ 1 → c 24 ≠ 0 → c 13 ≠ 1 → c 45 ≠ 2 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k428 a0 a1 a5 a3 a6 a2 a7 a4 hu)
   k598 p0
  have k675:c 14 = 2 → c 49 ≠ 2 → c 24 ≠ 0 → c 17 ≠ 0 → c 34 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k442 a5 a3 a0 a4 a2 a1 hu)
   k598 p0
  have k676:c 14 = 2 → c 49 ≠ 2 → c 24 ≠ 0 → c 34 ≠ 2 → c 17 ≠ 0 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k443 a4 a5 a0 a3 a2 a1 hu)
   k598 p0
  have k677:c 24 ≠ 0 → c 20 = 0 → c 26 ≠ 2 → c 49 ≠ 2 → c 51 ≠ 2 → c 41 ≠ 0 → c 28 ≠ 0 → c 45 ≠ 1 → c 21 ≠ 0 → c 34 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k444 a1 a9 a5 a6 a10 a7 a8 a4 a2 a0 a3 hu)
   k598 p0
  have k678:c 45 = 0 → c 51 ≠ 2 → c 32 ≠ 1 → c 30 ≠ 2 → c 46 ≠ 0 → c 14 ≠ 2 → c 1 ≠ 0 → c 13 ≠ 1 → c 2 ≠ 1 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k454 a0 a5 a2 a7 a3 a8 a6 a4 a1 a9 hu)
   k598 p0
  have k679:c 30 ≠ 2 → c 1 ≠ 0 → c 46 ≠ 0 → c 51 ≠ 2 → c 37 ≠ 1 → c 19 ≠ 2 → c 24 ≠ 0 → c 34 = 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k456 a7 a0 a8 a4 a1 a2 a3 a6 a5 hu)
   k598 p0
  have k680:c 1 ≠ 0 → c 30 ≠ 2 → c 49 ≠ 2 → c 34 ≠ 2 → c 17 ≠ 0 → c 24 ≠ 0 → c 51 ≠ 2 → c 13 ≠ 1 → c 46 ≠ 0 → c 45 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k457 a4 a9 a7 a3 a1 a0 a8 a6 a5 a2 hu)
   k598 p0
  have k681:c 1 ≠ 0 → c 13 ≠ 1 → c 30 ≠ 2 → c 34 ≠ 2 → c 24 ≠ 0 → c 46 ≠ 0 → c 49 ≠ 2 → c 45 = 1 → c 51 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k458 a7 a9 a1 a3 a2 a0 a5 a8 a4 a6 hu)
   k598 p0
  have k682:c 32 = 1 → c 30 ≠ 2 → c 13 ≠ 1 → c 17 ≠ 0 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k460 a0 a3 a2 a1 a4 hu)
   k598 p0
  have k683:c 28 ≠ 1 → c 45 ≠ 1 → c 24 ≠ 0 → c 45 ≠ 2 → c 13 ≠ 1 → c 10 ≠ 1 → c 1 ≠ 2 → c 30 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k488 a1 a3 a0 a6 a8 a5 a4 a7 a2 hu)
   k598 p0
  have k684:c 14 ≠ 2 → c 45 ≠ 1 → c 24 ≠ 0 → c 30 ≠ 2 → c 17 ≠ 0 → c 5 ≠ 1 → c 13 ≠ 1 → c 45 ≠ 2 → c 1 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k507 a8 a0 a4 a1 a6 a3 a5 a9 a7 a2 hu)
   k598 p0
  have k685:c 28 ≠ 2 → c 12 = 2 → c 41 ≠ 0 → c 9 ≠ 2 → c 1 = 1 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k515 a4 a0 a5 a3 a2 a1 hu)
   k598 p0
  have k686:c 9 = 1 → c 19 ≠ 1 → c 2 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k517 a0 a2 a1 hu)
   k630 p0
  have k687:c 24 = 0 → c 17 = 1 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k526 a0 a2 a1 hu)
   k598 p0
  have k688:c 53 = 1 → c 52 ≠ 0 → c 9 ≠ 1 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k543 a0 a3 a2 a1 hu)
   k630 p0
  have k689:c 53 = 0 → c 11 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k544 a0 a1 a2 hu)
   k630 p0
  have k690:c 10 = 1 → c 34 ≠ 2 → c 16 ≠ 2 → c 19 ≠ 0 → c 12 ≠ 0 → c 45 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k546 a0 a2 a5 a3 a1 a4 a6 hu)
   k630 p0
  have k691:c 2 = 1 → c 34 ≠ 2 → c 26 ≠ 2 → c 19 ≠ 0 → c 11 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k556 a0 a4 a2 a3 a1 a5 hu)
   k630 p0
  have k692:c 21 = 1 → c 34 ≠ 2 → c 7 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k558 a2 a0 a3 a1 hu)
   k630 p0
  have k693:c 21 ≠ 0 → c 12 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k560 a1 a0 hu)
   k598 p0
  have k694:c 16 = 2 → c 7 = 2 → c 19 ≠ 0 → c 53 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k567 a0 a3 a2 a1 a4 hu)
   k598 p0
  have k695:c 11 ≠ 1 → c 14 ≠ 2 → c 13 ≠ 1 → c 1 ≠ 0 → c 51 ≠ 2 → c 46 ≠ 0 → c 2 ≠ 1 → c 51 ≠ 1 → c 45 ≠ 1 → c 17 ≠ 0 → c 24 ≠ 0 → c 30 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=nn (fun hu=>k568 a4 a3 a2 a1 a7 a5 a6 a9 a8 a11 a10 a0 a12 hu)
   k598 p0
  have k696:c 1 ≠ 2 → c 11 ≠ 1 → c 9 = 1 → c 46 ≠ 0 → c 2 ≠ 1 → c 51 = 2 → c 16 ≠ 2 → c 45 ≠ 1 → c 26 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k569 a5 a3 a2 a0 a4 a7 a6 a1 a8 a9 hu)
   k630 p0
  have k697:c 45 ≠ 1 → c 19 ≠ 0 → c 53 ≠ 0 → c 7 = 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k574 a0 a2 a1 a3 a4 hu)
   k598 p0
  have k698:c 7 = 2 → c 11 ≠ 1 → c 19 ≠ 0 → c 21 ≠ 0 → c 17 = 0 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k576 a0 a2 a1 a3 a4 a5 hu)
   k598 p0
  have k699:c 45 = 1 → c 9 ≠ 1 → c 21 ≠ 0 → c 26 = 2 → c 2 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k219 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a4)
   let p2:=fun hu=>k184 hu p1
   let p3:=fun hu=>k150 hu a0
   let p4:=fun hu=>k52 hu a3
   let p5:=fun hu=>k349 hu a3
   let p6:=fun hu=>k485 hu p4 p5
   let p7:=fun hu=>k550 hu a5 p3 p6 p5
   let p8:=nn (fun hu=>k2 p2 hu p7)
   let p9:=fun hu=>k153 p8 hu
   let p10:=fun hu=>k193 p1 hu
   let p11:=nn (fun hu=>k14 p10 a1 hu)
   let p12:=fun hu=>k125 p11 hu
   k44 a2 p9 p12
  have k700:c 9 ≠ 1 → c 21 ≠ 0 → c 12 = 1 → c 26 = 2 → c 2 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k52 hu a3
   let p1:=fun hu=>k349 hu a3
   let p2:=fun hu=>k485 hu p0 p1
   let p3:=fun hu=>k699 hu a0 a1 a3 a4 a6
   let p4:=nn (fun hu=>k538 a5 p2 p1 a6 hu p3)
   let p5:=fun hu=>k185 p4 hu
   let p6:=nn (fun hu=>k4 hu p5 a4)
   let p7:=fun hu=>k182 a2 hu
   let p8:=nn (fun hu=>k585 p3 hu a5 a6 p7 p2 p1)
   let p9:=fun hu=>k125 hu p8
   let p10:=nn (fun hu=>k14 hu a0 p9)
   k193 p6 p10
  have k701:c 21 ≠ 0 → c 12 = 1 → c 26 = 2 → c 2 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k700 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k173 p0 hu
   let p2:=fun hu=>k16 p0 hu
   let p3:=fun hu=>k182 a1 hu
   let p4:=nn (fun hu=>k602 a0 hu p1 p2 p3)
   let p5:=fun hu=>k217 hu a2
   let p6:=nn (fun hu=>k639 p4 a2 hu p5)
   let p7:=fun hu=>k362 p0 hu
   let p8:=nn (fun hu=>k671 hu p7)
   k166 p6 p8
  have k702:c 12 = 1 → c 26 = 2 → c 2 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k701 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k152 hu p0
   let p2:=fun hu=>k46 p0 hu
   let p3:=fun hu=>k182 a0 hu
   let p4:=fun hu=>k52 hu a1
   let p5:=fun hu=>k349 hu a1
   let p6:=fun hu=>k485 hu p4 p5
   let p7:=nn (fun hu=>k585 hu p2 a3 a4 p3 p6 p5)
   let p8:=fun hu=>k150 hu p7
   let p9:=fun hu=>k550 hu a4 p8 p6 p5
   let p10:=nn (fun hu=>k2 p1 hu p9)
   let p11:=fun hu=>k146 p0 hu
   let p12:=nn (fun hu=>k85 p11 p3 hu)
   let p13:=fun hu=>k372 hu p12
   let p14:=nn (fun hu=>k9 a4 hu p13)
   k161 p10 p14
  have k703:c 49 ≠ 0 → c 34 ≠ 0 → c 34 ≠ 2 → c 7 ≠ 2 → c 17 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k626 a2 a4 a1 a0 hu)
   let p1:=nn (fun hu=>k577 p0 a3 hu)
   let p2:=fun hu=>k166 p1 hu
   let p3:=fun hu=>k357 hu p0
   let p4:=nn (fun hu=>k91 a0 hu p3)
   let p5:=fun hu=>k177 p4 hu
   k671 p2 p5
  have k704:c 26 = 2 → c 2 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k114 hu a2
   let p1:=fun hu=>k702 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k19 p0 p1 hu)
   let p3:=nn (fun hu=>k693 hu p2)
   let p4:=fun hu=>k328 p3 hu
   let p5:=fun hu=>k236 p2 hu
   let p6:=fun hu=>k217 hu a0
   let p7:=nn (fun hu=>k703 hu p4 p5 p6 a2)
   let p8:=fun hu=>k259 hu p7
   let p9:=nn (fun hu=>k67 p4 hu p5)
   let p10:=fun hu=>k288 p9 hu
   let p11:=nn (fun hu=>k71 p8 p10 hu)
   let p12:=fun hu=>k46 p3 hu
   let p13:=fun hu=>k176 p7 hu
   let p14:=nn (fun hu=>k671 p13 hu)
   let p15:=fun hu=>k362 hu p14
   k648 p11 p12 p4 p15
  have k705:c 54 = 1 → c 12 = 2 → c 17 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k693 hu a1)
   let p1:=fun hu=>k328 p0 hu
   let p2:=fun hu=>k236 a1 hu
   let p3:=nn (fun hu=>k67 p1 hu p2)
   let p4:=fun hu=>k288 p3 hu
   let p5:=fun hu=>k46 p0 hu
   let p6:=fun hu=>k362 hu a0
   let p7:=fun hu=>k648 hu p5 p1 p6
   let p8:=nn (fun hu=>k71 hu p4 p7)
   let p9:=fun hu=>k259 p8 hu
   let p10:=fun hu=>k177 hu a0
   let p11:=nn (fun hu=>k91 p9 p10 hu)
   let p12:=nn (fun hu=>k626 p2 a2 p1 p9 hu)
   k357 p11 p12
  have k706:c 51 = 0 → c 11 ≠ 1 → c 24 ≠ 0 → c 49 ≠ 2 → c 2 ≠ 1 → c 30 ≠ 2 → c 13 ≠ 1 → c 1 ≠ 0 → c 46 ≠ 0 → c 34 ≠ 2 → c 12 ≠ 1 → c 17 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k239 a11 hu
   let p1:=fun hu=>k96 a0 hu
   let p2:=fun hu=>k681 a7 a6 a5 a9 a2 a8 a3 hu p1 a10
   let p3:=nn (fun hu=>k81 p0 p2 hu)
   let p4:=fun hu=>k284 hu a0
   let p5:=fun hu=>k273 hu a0
   let p6:=nn (fun hu=>k18 p5 a1 hu)
   let p7:=fun hu=>k171 p6 hu
   k407 p3 p4 a4 p7
  have k707:c 12 = 2 → c 26 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=nn (fun hu=>k693 hu a0)
   let p2:=fun hu=>k146 p1 hu
   let p3:=fun hu=>k183 a0 hu
   let p4:=nn (fun hu=>k85 p2 hu p3)
   let p5:=fun hu=>k371 hu p4
   let p6:=nn (fun hu=>k9 a3 p5 hu)
   let p7:=fun hu=>k162 hu p6
   let p8:=fun hu=>k705 hu a0 a2
   let p9:=nn (fun hu=>k671 hu p8)
   let p10:=fun hu=>k166 hu p9
   let p11:=fun hu=>k176 hu p9
   let p12:=fun hu=>k328 p1 hu
   let p13:=nn (fun hu=>k703 p11 p12 p0 hu a2)
   let p14:=fun hu=>k157 p13 hu
   let p15:=nn (fun hu=>k99 p10 hu p14)
   let p16:=fun hu=>k224 hu p15
   let p17:=fun hu=>k252 p6 hu
   let p18:=nn (fun hu=>k626 p0 a2 p12 p11 hu)
   let p19:=fun hu=>k98 hu p18
   let p20:=fun hu=>k357 hu p18
   let p21:=fun hu=>k481 hu p19 p20
   let p22:=fun hu=>k152 hu p1
   let p23:=nn (fun hu=>k2 p22 hu p7)
   let p24:=fun hu=>k185 p23 hu
   let p25:=fun hu=>k279 hu a2
   let p26:=nn (fun hu=>k67 p12 hu p0)
   let p27:=fun hu=>k288 p26 hu
   let p28:=fun hu=>k473 hu p0 p25 p27
   let p29:=fun hu=>k191 hu p26
   let p30:=fun hu=>k22 hu a0
   let p31:=fun hu=>k706 hu p16 p21 p20 p24 p28 p29 p22 p2 p0 p30 a2
   let p32:=nn (fun hu=>k547 a1 p16 hu p17 p31)
   let p33:=fun hu=>k239 a2 hu
   let p34:=fun hu=>k21 hu a0
   let p35:=nn (fun hu=>k398 hu p0 p7 p32 p33 p34 p24)
   let p36:=fun hu=>k368 p32 hu
   k399 p35 p7 p36 a3
  have k708:c 46 ≠ 0 → c 9 ≠ 2 → c 34 ≠ 2 → c 12 ≠ 2 → c 26 ≠ 2 → c 2 ≠ 2 → c 17 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k114 hu a6
   let p1:=nn (fun hu=>k19 p0 hu a3)
   let p2:=fun hu=>k235 p1 hu
   let p3:=nn (fun hu=>k67 hu p2 a2)
   let p4:=fun hu=>k328 hu p3
   let p5:=fun hu=>k182 p1 hu
   let p6:=nn (fun hu=>k85 a0 p5 hu)
   let p7:=fun hu=>k148 hu p6
   let p8:=nn (fun hu=>k44 p4 hu p7)
   let p9:=fun hu=>k124 hu p8
   let p10:=nn (fun hu=>k14 hu p9 a1)
   let p11:=fun hu=>k193 hu p10
   let p12:=nn (fun hu=>k4 p11 hu a5)
   let p13:=fun hu=>k219 p12 hu
   let p14:=nn (fun hu=>k436 a6 a3 hu p13)
   let p15:=fun hu=>k203 hu p14
   let p16:=nn (fun hu=>k691 p12 a2 a4 p15 hu p4)
   let p17:=fun hu=>k284 p14 hu
   let p18:=fun hu=>k112 p1 hu
   let p19:=fun hu=>k477 hu a0 a3 p18
   let p20:=nn (fun hu=>k95 p17 hu p19)
   k274 p16 p20
  have k709:c 2 = 1 → c 52 ≠ 0 → c 51 ≠ 0 → c 34 ≠ 2 → c 26 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k707 hu a4 a5 a6
   let p1:=fun hu=>k219 a0 hu
   let p2:=nn (fun hu=>k436 a5 p0 hu p1)
   let p3:=fun hu=>k203 hu p2
   let p4:=fun hu=>k114 hu a5
   let p5:=nn (fun hu=>k19 p4 hu p0)
   let p6:=fun hu=>k235 p5 hu
   let p7:=nn (fun hu=>k67 hu p6 a3)
   let p8:=fun hu=>k328 hu p7
   let p9:=nn (fun hu=>k691 a0 a3 a4 p3 hu p8)
   let p10:=fun hu=>k109 p9 hu
   let p11:=fun hu=>k274 p9 hu
   let p12:=nn (fun hu=>k95 a2 p11 hu)
   let p13:=fun hu=>k272 hu p12
   let p14:=fun hu=>k485 hu p10 p13
   let p15:=fun hu=>k185 hu a0
   k538 a5 p14 p13 a6 p15 p1
  have k710:c 52 = 2 → c 9 ≠ 2 → c 34 ≠ 2 → c 2 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k98 hu a0
   let p1:=fun hu=>k704 hu a3 a4 a5
   let p2:=fun hu=>k707 hu p1 a4 a5
   let p3:=nn (fun hu=>k708 hu a1 a2 p2 p1 a3 a4)
   let p4:=fun hu=>k198 p3 hu
   let p5:=fun hu=>k709 hu p0 p4 a2 p1 a4 a5
   let p6:=nn (fun hu=>k4 hu p5 a3)
   let p7:=fun hu=>k306 p6 hu
   let p8:=fun hu=>k578 hu a1 p7 p5
   let p9:=nn (fun hu=>k671 hu p8)
   let p10:=fun hu=>k166 hu p9
   let p11:=nn (fun hu=>k577 a0 hu p10)
   let p12:=fun hu=>k146 hu p3
   let p13:=fun hu=>k239 a4 hu
   let p14:=nn (fun hu=>k698 p11 hu p7 p12 a4 p13)
   let p15:=fun hu=>k300 a0 hu
   let p16:=nn (fun hu=>k99 p10 hu p15)
   k224 p14 p16
  have k711:c 2 ≠ 1 → c 52 ≠ 2 → c 9 ≠ 2 → c 21 ≠ 0 → c 2 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k4 hu a0 a4)
   let p1:=fun hu=>k184 hu p0
   let p2:=fun hu=>k396 hu a3 a0 a2
   let p3:=nn (fun hu=>k2 p1 hu p2)
   let p4:=fun hu=>k161 p3 hu
   let p5:=nn (fun hu=>k9 a5 p4 hu)
   let p6:=fun hu=>k306 p0 hu
   let p7:=fun hu=>k578 hu a2 p6 a0
   let p8:=nn (fun hu=>k671 hu p7)
   let p9:=fun hu=>k166 hu p8
   let p10:=fun hu=>k582 hu a1 p9
   let p11:=nn (fun hu=>k629 p8 hu p9 p10)
   k252 p5 p11
  have k712:c 37 = 2 → c 34 ≠ 2 → c 2 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k174 hu a0
   let p1:=fun hu=>k710 hu p0 a1 a2 a3 a4
   let p2:=fun hu=>k704 hu a2 a3 a4
   let p3:=fun hu=>k707 hu p2 a3 a4
   let p4:=nn (fun hu=>k708 hu p0 a1 p3 p2 a2 a3)
   let p5:=fun hu=>k146 hu p4
   let p6:=nn (fun hu=>k711 hu p1 p0 p5 a2 a4)
   let p7:=fun hu=>k198 p4 hu
   let p8:=nn (fun hu=>k709 p6 hu p7 a1 p2 a3 a4)
   let p9:=fun hu=>k355 hu p8
   let p10:=fun hu=>k261 a0 hu
   let p11:=nn (fun hu=>k91 p9 hu p10)
   let p12:=fun hu=>k194 p6 hu
   let p13:=nn (fun hu=>k14 hu p12 p0)
   let p14:=fun hu=>k361 p13 hu
   let p15:=nn (fun hu=>k671 p14 hu)
   k177 p11 p15
  have k713:c 2 = 1 → c 34 ≠ 2 → c 26 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k707 hu a2 a3 a4
   let p1:=fun hu=>k219 a0 hu
   let p2:=nn (fun hu=>k436 a3 p0 hu p1)
   let p3:=fun hu=>k203 hu p2
   let p4:=fun hu=>k114 hu a3
   let p5:=nn (fun hu=>k19 p4 hu p0)
   let p6:=fun hu=>k235 p5 hu
   let p7:=nn (fun hu=>k67 hu p6 a1)
   let p8:=fun hu=>k328 hu p7
   let p9:=nn (fun hu=>k691 a0 a1 a2 p3 hu p8)
   let p10:=fun hu=>k109 p9 hu
   let p11:=fun hu=>k284 p2 hu
   let p12:=fun hu=>k274 p9 hu
   let p13:=nn (fun hu=>k95 p11 p12 hu)
   let p14:=fun hu=>k272 hu p13
   let p15:=fun hu=>k485 hu p10 p14
   let p16:=fun hu=>k185 hu a0
   k538 a3 p15 p14 a4 p16 p1
  have k714:c 16 ≠ 2 → c 51 ≠ 0 → c 9 = 2 → c 19 ≠ 0 → c 34 ≠ 2 → c 12 = 1 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k182 a5 hu
   let p1:=fun hu=>k112 a5 hu
   let p2:=nn (fun hu=>k586 a2 a6 a7 p0 a1 p1 hu a0)
   let p3:=fun hu=>k20 hu a5
   let p4:=fun hu=>k239 a6 hu
   let p5:=nn (fun hu=>k690 p2 a4 a0 a3 p3 p4 hu)
   let p6:=fun hu=>k235 a5 hu
   let p7:=nn (fun hu=>k67 hu p6 a4)
   k328 p5 p7
  have k715:c 51 ≠ 0 → c 9 = 2 → c 19 ≠ 0 → c 34 ≠ 2 → c 12 = 1 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k195 hu a1
   let p1:=fun hu=>k704 hu p0 a5 a6
   let p2:=fun hu=>k557 hu p1
   let p3:=fun hu=>k235 a4 hu
   let p4:=nn (fun hu=>k67 hu p3 a3)
   let p5:=fun hu=>k328 hu p4
   let p6:=fun hu=>k125 a1 hu
   let p7:=nn (fun hu=>k44 p5 hu p6)
   let p8:=nn (fun hu=>k714 hu a0 a1 a2 a3 a4 a5 a6)
   let p9:=fun hu=>k272 p8 hu
   let p10:=nn (fun hu=>k95 a0 hu p9)
   let p11:=fun hu=>k274 hu p10
   let p12:=fun hu=>k689 hu p11 a2
   let p13:=fun hu=>k692 p7 a3 hu p12
   let p14:=nn (fun hu=>k12 p2 hu p13)
   k559 p14 p12 p11 p1
  have k716:c 34 ≠ 2 → c 2 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k704 hu a1 a2 a3
   let p1:=fun hu=>k557 hu p0
   let p2:=fun hu=>k114 hu a2
   let p3:=fun hu=>k707 hu p0 a2 a3
   let p4:=nn (fun hu=>k19 p2 hu p3)
   let p5:=fun hu=>k235 p4 hu
   let p6:=nn (fun hu=>k67 hu p5 a0)
   let p7:=fun hu=>k328 hu p6
   let p8:=fun hu=>k713 hu a0 p0 a2 a3
   let p9:=nn (fun hu=>k4 hu p8 a1)
   let p10:=fun hu=>k193 p9 hu
   let p11:=fun hu=>k287 p6 hu
   let p12:=fun hu=>k712 hu a0 a1 a2 a3
   let p13:=nn (fun hu=>k71 p11 hu p12)
   let p14:=fun hu=>k173 hu p13
   let p15:=nn (fun hu=>k14 p10 p14 hu)
   let p16:=fun hu=>k125 p15 hu
   let p17:=nn (fun hu=>k44 p7 hu p16)
   let p18:=fun hu=>k306 p9 hu
   let p19:=nn (fun hu=>k715 hu p15 p18 a0 p4 a2 a3)
   let p20:=fun hu=>k284 hu p19
   let p21:=fun hu=>k112 p4 hu
   let p22:=nn (fun hu=>k76 p20 p21 hu)
   let p23:=fun hu=>k205 hu p22
   let p24:=nn (fun hu=>k37 p18 hu p23)
   let p25:=fun hu=>k170 hu p24
   let p26:=fun hu=>k689 hu p25 p18
   let p27:=fun hu=>k692 p17 a0 hu p26
   let p28:=nn (fun hu=>k12 p1 hu p27)
   k559 p28 p26 p25 p0
  have k717:c 51 = 0 → c 21 ≠ 0 → c 12 ≠ 2 → c 2 ≠ 2 → c 17 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k284 hu a0
   let p1:=nn (fun hu=>k436 a4 a2 p0 hu)
   let p2:=fun hu=>k219 hu p1
   let p3:=nn (fun hu=>k4 hu p2 a3)
   let p4:=fun hu=>k306 p3 hu
   let p5:=fun hu=>k114 hu a4
   let p6:=nn (fun hu=>k19 p5 hu a2)
   let p7:=fun hu=>k112 p6 hu
   let p8:=nn (fun hu=>k76 p0 p7 hu)
   let p9:=fun hu=>k205 hu p8
   let p10:=nn (fun hu=>k37 p4 hu p9)
   let p11:=fun hu=>k170 hu p10
   let p12:=fun hu=>k239 a4 hu
   let p13:=fun hu=>k698 hu p11 p4 a1 a4 p12
   let p14:=fun hu=>k689 hu p11 p4
   k581 a0 p13 p14 p7 p4
  have k718:c 11 ≠ 1 → c 19 ≠ 0 → c 21 ≠ 0 → c 26 ≠ 2 → c 17 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k557 hu a3
   let p1:=fun hu=>k239 a4 hu
   let p2:=fun hu=>k698 hu a0 a1 a2 a4 p1
   let p3:=nn (fun hu=>k12 p0 hu p2)
   let p4:=fun hu=>k689 hu a0 a1
   k559 p3 p4 a0 a3
  have k719:c 11 = 1 → c 51 ≠ 0 → c 2 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k704 hu a2 a3 a4
   let p1:=fun hu=>k707 hu p0 a3 a4
   let p2:=nn (fun hu=>k716 hu a2 a3 a4)
   let p3:=fun hu=>k330 hu p2
   let p4:=fun hu=>k114 hu a3
   let p5:=nn (fun hu=>k19 p4 hu p1)
   let p6:=fun hu=>k112 p5 hu
   let p7:=fun hu=>k109 a0 hu
   let p8:=fun hu=>k274 a0 hu
   let p9:=nn (fun hu=>k95 a1 p8 hu)
   let p10:=fun hu=>k272 hu p9
   let p11:=fun hu=>k485 hu p7 p10
   let p12:=fun hu=>k584 hu p1 a2 p3 a4 a1 p6 p11 p10
   let p13:=fun hu=>k182 p5 hu
   k585 p12 p3 a3 a4 p13 p11 p10
  have k720:c 19 = 0 → c 12 ≠ 2 → c 2 ≠ 2 → c 17 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 hu a0
   let p1:=nn (fun hu=>k4 p0 hu a2)
   let p2:=fun hu=>k203 a0 hu
   let p3:=nn (fun hu=>k436 a3 a1 p2 hu)
   k219 p1 p3
  have k721:c 11 = 1 → c 2 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k719 a0 hu a1 a2 a3)
   let p1:=fun hu=>k284 hu p0
   let p2:=fun hu=>k114 hu a2
   let p3:=fun hu=>k704 hu a1 a2 a3
   let p4:=fun hu=>k707 hu p3 a2 a3
   let p5:=nn (fun hu=>k19 p2 hu p4)
   let p6:=fun hu=>k112 p5 hu
   let p7:=fun hu=>k720 hu p4 a1 a2
   let p8:=fun hu=>k170 a0 hu
   let p9:=nn (fun hu=>k37 p7 p8 hu)
   let p10:=fun hu=>k205 p9 hu
   k76 p1 p6 p10
  have k722:c 2 ≠ 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k279 hu a1
   let p1:=nn (fun hu=>k716 hu a0 a1 a2)
   let p2:=fun hu=>k192 hu p1
   let p3:=nn (fun hu=>k23 p0 hu p2)
   let p4:=fun hu=>k721 hu a0 a1 a2
   let p5:=fun hu=>k704 hu a0 a1 a2
   let p6:=fun hu=>k707 hu p5 a1 a2
   let p7:=fun hu=>k720 hu p6 a0 a1
   let p8:=fun hu=>k689 hu p4 p7
   let p9:=fun hu=>k557 hu p5
   let p10:=fun hu=>k559 hu p8 p4 p5
   let p11:=nn (fun hu=>k12 p9 p10 hu)
   let p12:=fun hu=>k157 p11 hu
   let p13:=nn (fun hu=>k99 p8 hu p12)
   let p14:=fun hu=>k167 p13 hu
   let p15:=nn (fun hu=>k671 hu p14)
   let p16:=fun hu=>k176 hu p15
   let p17:=nn (fun hu=>k582 p11 hu p8)
   let p18:=fun hu=>k357 hu p17
   let p19:=nn (fun hu=>k91 p16 hu p18)
   let p20:=fun hu=>k260 hu p19
   let p21:=fun hu=>k98 hu p17
   let p22:=fun hu=>k481 hu p21 p18
   let p23:=fun hu=>k421 hu p20 p22 p18
   let p24:=fun hu=>k68 hu p1
   k487 p3 p23 p20 p24
  have k723:c 26 ≠ 2 → c 19 ≠ 0 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k722 hu a2 a3)
   let p1:=fun hu=>k308 p0 hu
   let p2:=nn (fun hu=>k37 a1 hu p1)
   let p3:=fun hu=>k170 hu p2
   let p4:=nn (fun hu=>k718 p3 a1 hu a0 a2)
   let p5:=fun hu=>k152 hu p4
   let p6:=fun hu=>k186 hu p0
   let p7:=nn (fun hu=>k2 p5 hu p6)
   let p8:=fun hu=>k161 p7 hu
   let p9:=fun hu=>k146 p4 hu
   let p10:=fun hu=>k114 hu a2
   let p11:=fun hu=>k707 hu a0 a2 a3
   let p12:=nn (fun hu=>k19 p10 hu p11)
   let p13:=fun hu=>k182 p12 hu
   let p14:=nn (fun hu=>k85 p9 p13 hu)
   let p15:=fun hu=>k372 hu p14
   k9 a3 p8 p15
  have k724:c 19 ≠ 0 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k722 hu a1 a2)
   let p1:=fun hu=>k195 p0 hu
   let p2:=fun hu=>k6 hu p0
   let p3:=fun hu=>k578 hu p1 a0 p2
   let p4:=nn (fun hu=>k671 hu p3)
   let p5:=nn (fun hu=>k723 hu a0 a1 a2)
   let p6:=fun hu=>k349 hu p5
   let p7:=fun hu=>k166 hu p4
   let p8:=fun hu=>k217 hu p5
   k629 p4 p6 p7 p8
  have k725:c 26 = 2 → c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k724 hu a1 a2)
   let p1:=fun hu=>k262 p0 hu
   let p2:=nn (fun hu=>k722 hu a1 a2)
   let p3:=fun hu=>k239 a1 hu
   let p4:=fun hu=>k114 hu a1
   let p5:=fun hu=>k349 hu a0
   let p6:=fun hu=>k110 hu a0
   let p7:=fun hu=>k664 p2 a2 p3 p4 hu p5 p6
   k671 p1 p7
  have k726:c 16 ≠ 2 → c 26 ≠ 2 → c 16 ≠ 1 → c 21 ≠ 0 → c 9 ≠ 2 → c 1 ≠ 2 → c 2 ≠ 1 → c 45 ≠ 0 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k30 hu a2 a0)
   let p1:=nn (fun hu=>k418 p0 hu a1)
   let p2:=fun hu=>k533 p1 hu a0 a5
   let p3:=nn (fun hu=>k398 p2 hu a5 p1 a7 a8 a6)
   k402 p3 p1 a6 a5 a3 a4
  have k727:c 17 = 0 → c 5 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k722 hu a0 a1)
   let p1:=fun hu=>k186 hu p0
   let p2:=fun hu=>k725 hu a0 a1
   let p3:=fun hu=>k114 hu a0
   let p4:=nn (fun hu=>k724 hu a0 a1)
   let p5:=fun hu=>k262 p4 hu
   let p6:=nn (fun hu=>k671 p5 hu)
   let p7:=fun hu=>k705 p6 hu a0
   let p8:=nn (fun hu=>k19 p3 hu p7)
   let p9:=fun hu=>k182 p8 hu
   let p10:=fun hu=>k203 p4 hu
   let p11:=fun hu=>k112 p8 hu
   let p12:=nn (fun hu=>k76 p10 p11 hu)
   let p13:=fun hu=>k286 p12 hu
   let p14:=fun hu=>k430 hu a1 p9 p13
   let p15:=fun hu=>k38 p4 hu
   let p16:=fun hu=>k5 hu p0
   let p17:=fun hu=>k686 hu p15 p16
   let p18:=fun hu=>k195 p0 hu
   let p19:=nn (fun hu=>k14 hu p17 p18)
   let p20:=fun hu=>k123 p19 hu
   let p21:=fun hu=>k6 hu p0
   let p22:=fun hu=>k239 a0 hu
   let p23:=nn (fun hu=>k726 hu p2 p14 p20 p18 p1 p21 p22 p3)
   let p24:=fun hu=>k252 hu p23
   let p25:=nn (fun hu=>k9 a1 hu p24)
   let p26:=fun hu=>k365 p25 hu
   let p27:=fun hu=>k399 hu p1 p26 a1
   let p28:=fun hu=>k220 p0 hu
   let p29:=nn (fun hu=>k81 p22 hu p28)
   let p30:=fun hu=>k150 hu p29
   let p31:=nn (fun hu=>k54 p27 p30 hu)
   let p32:=fun hu=>k256 a0 hu
   let p33:=fun hu=>k395 p31 p32 hu
   let p34:=fun hu=>k255 hu p31
   k437 p33 p14 p34 a1 p2
  have k728:c 45 ≠ 0 → c 21 ≠ 0 → c 28 ≠ 0 → c 45 ≠ 2 → c 9 ≠ 2 → c 1 ≠ 2 → c 2 ≠ 1 → c 12 ≠ 0 → c 16 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k81 a0 hu a3)
   let p1:=fun hu=>k150 hu p0
   let p2:=nn (fun hu=>k54 a2 p1 hu)
   let p3:=fun hu=>k255 hu p2
   let p4:=nn (fun hu=>k437 hu a8 p3 a10 a9)
   let p5:=nn (fun hu=>k398 a2 hu a5 p4 a0 a7 a6)
   k402 p5 p4 a6 a5 a1 a4
  have k729:c 2 = 2 → c 12 ≠ 0 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k252 hu a2
   let p1:=nn (fun hu=>k9 a4 hu p0)
   let p2:=fun hu=>k365 p1 hu
   let p3:=fun hu=>k161 hu p1
   let p4:=fun hu=>k186 hu a0
   let p5:=nn (fun hu=>k2 hu p3 p4)
   let p6:=fun hu=>k152 p5 hu
   let p7:=fun hu=>k693 p6 hu
   let p8:=fun hu=>k399 hu p4 p2 a4
   let p9:=fun hu=>k220 a0 hu
   let p10:=fun hu=>k195 a0 hu
   let p11:=fun hu=>k6 hu a0
   let p12:=fun hu=>k32 hu a2
   let p13:=nn (fun hu=>k728 hu p6 p8 p9 p10 p4 p11 a1 p12 a3 a4)
   let p14:=fun hu=>k208 hu p13
   let p15:=fun hu=>k272 a2 hu
   let p16:=fun hu=>k410 hu a4 p12 p15
   let p17:=fun hu=>k82 p13 hu
   let p18:=fun hu=>k451 hu p7 p14 p16 p17 p6 p10
   let p19:=nn (fun hu=>k41 hu p2 p18)
   let p20:=fun hu=>k367 hu p19
   let p21:=nn (fun hu=>k435 hu p20 p12 a3)
   let p22:=fun hu=>k438 hu p18 p14 a4 p17 p6 p15 a3 p10
   let p23:=fun hu=>k440 hu p19 p22 p14 a4 p17 p6 p15
   let p24:=nn (fun hu=>k669 hu p23)
   k282 p21 p24
  have k730:c 9 ≠ 2 → c 9 ≠ 1 → c 41 ≠ 0 → c 45 ≠ 1 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k32 hu a4
   let p1:=fun hu=>k272 a4 hu
   let p2:=fun hu=>k410 hu a6 p0 p1
   let p3:=fun hu=>k439 hu p2 a2 p1
   let p4:=nn (fun hu=>k14 hu a1 a0)
   let p5:=fun hu=>k123 p4 hu
   let p6:=fun hu=>k451 hu p3 a2 p2 a3 p5 a0
   let p7:=nn (fun hu=>k437 hu p0 p6 a6 a5)
   let p8:=fun hu=>k282 p7 hu
   let p9:=fun hu=>k252 hu a4
   let p10:=nn (fun hu=>k9 a6 hu p9)
   let p11:=fun hu=>k365 p10 hu
   let p12:=nn (fun hu=>k41 hu p11 p6)
   let p13:=fun hu=>k438 hu p6 a2 a6 a3 p5 p1 a5 a0
   let p14:=fun hu=>k440 hu p12 p13 a2 a6 a3 p5 p1
   k669 p8 p14
  have k731:c 20 = 0 → c 31 = 2 → c 21 ≠ 0 → c 37 ≠ 2 → c 49 ≠ 1 → c 13 ≠ 2 → c 32 ≠ 2 → c 41 ≠ 0 → c 45 ≠ 1 → c 51 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k727 hu a10
   let p1:=fun hu=>k137 hu a0
   let p2:=nn (fun hu=>k434 a1 p0 p1 hu a5)
   let p3:=fun hu=>k142 p2 hu
   let p4:=nn (fun hu=>k71 hu p3 a3)
   let p5:=fun hu=>k259 p4 hu
   let p6:=nn (fun hu=>k91 p5 a4 hu)
   let p7:=fun hu=>k302 hu a1
   let p8:=nn (fun hu=>k26 p1 hu p7)
   let p9:=fun hu=>k304 p8 hu
   let p10:=nn (fun hu=>k62 hu p9 a6)
   let p11:=fun hu=>k165 hu a1
   let p12:=nn (fun hu=>k666 hu p11)
   let p13:=fun hu=>k337 p12 hu
   let p14:=fun hu=>k378 p8 hu
   let p15:=nn (fun hu=>k75 p13 p14 hu)
   let p16:=fun hu=>k310 hu p15
   let p17:=nn (fun hu=>k668 hu p16)
   let p18:=fun hu=>k248 p17 hu
   let p19:=fun hu=>k189 p15 hu
   let p20:=nn (fun hu=>k440 a1 a0 hu a7 a10 a8 a2 a9)
   let p21:=fun hu=>k68 hu p20
   let p22:=nn (fun hu=>k612 p10 p18 p19 a1 p21 p5 hu)
   k357 p6 p22
  have k732:c 31 = 2 → c 21 ≠ 0 → c 37 ≠ 2 → c 49 ≠ 1 → c 13 ≠ 2 → c 32 ≠ 2 → c 41 ≠ 0 → c 28 ≠ 0 → c 45 ≠ 2 → c 45 ≠ 1 → c 16 = 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k272 a10 hu
   let p1:=fun hu=>k731 hu a0 a1 a2 a3 a4 a5 a6 a9 p0 a11
   let p2:=fun hu=>k252 hu a10
   let p3:=nn (fun hu=>k9 a11 hu p2)
   let p4:=fun hu=>k365 p3 hu
   let p5:=nn (fun hu=>k41 p1 p4 hu)
   let p6:=nn (fun hu=>k432 p5 a8 a7 hu a4)
   let p7:=fun hu=>k118 hu p6
   let p8:=fun hu=>k59 hu p6
   let p9:=fun hu=>k142 p6 hu
   let p10:=nn (fun hu=>k71 hu p9 a2)
   let p11:=fun hu=>k259 p10 hu
   let p12:=nn (fun hu=>k91 p11 a3 hu)
   let p13:=fun hu=>k357 p12 hu
   let p14:=fun hu=>k600 hu p8 p11 p13
   let p15:=nn (fun hu=>k53 hu p7 p14)
   let p16:=fun hu=>k248 hu p15
   let p17:=fun hu=>k165 hu a0
   let p18:=nn (fun hu=>k666 hu p17)
   let p19:=fun hu=>k337 p18 hu
   let p20:=fun hu=>k255 p5 hu
   let p21:=nn (fun hu=>k54 a7 hu p20)
   let p22:=fun hu=>k316 p21 hu
   let p23:=nn (fun hu=>k62 hu p22 a5)
   let p24:=fun hu=>k303 hu p23
   let p25:=fun hu=>k302 hu a0
   let p26:=nn (fun hu=>k26 p24 hu p25)
   let p27:=fun hu=>k378 p26 hu
   let p28:=nn (fun hu=>k75 p19 p27 hu)
   let p29:=fun hu=>k310 hu p28
   k668 p16 p29
  have k733:c 31 = 1 → c 32 ≠ 2 → c 28 ≠ 0 → c 16 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k301 hu a0
   let p1:=fun hu=>k282 hu a0
   let p2:=nn (fun hu=>k437 p1 a3 hu a5 a4)
   let p3:=fun hu=>k139 hu p2
   let p4:=nn (fun hu=>k26 hu p0 p3)
   let p5:=fun hu=>k303 p4 hu
   let p6:=fun hu=>k255 p2 hu
   let p7:=nn (fun hu=>k54 a2 hu p6)
   let p8:=fun hu=>k316 p7 hu
   k62 p5 p8 a1
  have k734:c 45 = 0 → c 12 ≠ 0 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k149 hu a0
   let p1:=fun hu=>k239 hu a0
   let p2:=fun hu=>k32 hu a2
   let p3:=fun hu=>k272 a2 hu
   let p4:=fun hu=>k410 hu a4 p2 p3
   let p5:=fun hu=>k208 hu a0
   let p6:=fun hu=>k439 hu p4 p5 p3
   let p7:=nn (fun hu=>k19 a1 hu p6)
   let p8:=fun hu=>k115 p7 hu
   let p9:=nn (fun hu=>k33 p1 p8 hu)
   let p10:=fun hu=>k258 p9 hu
   let p11:=fun hu=>k733 hu p10 p0 p2 a3 a4
   let p12:=nn (fun hu=>k669 p11 hu)
   let p13:=fun hu=>k218 hu a0
   let p14:=fun hu=>k729 hu a1 a2 a3 a4
   let p15:=nn (fun hu=>k4 p13 hu p14)
   let p16:=fun hu=>k194 p15 hu
   let p17:=fun hu=>k82 a0 hu
   let p18:=nn (fun hu=>k730 hu p16 p5 p17 a2 a3 a4)
   let p19:=fun hu=>k174 p18 hu
   let p20:=fun hu=>k112 p7 hu
   let p21:=nn (fun hu=>k562 p15 p1 p20 hu p6)
   let p22:=fun hu=>k262 p21 hu
   let p23:=nn (fun hu=>k671 p22 hu)
   let p24:=fun hu=>k177 hu p23
   let p25:=fun hu=>k281 hu p9
   let p26:=fun hu=>k83 a0 hu
   let p27:=nn (fun hu=>k732 p12 hu p19 p24 p25 p10 p5 p0 p26 p17 a2 a4)
   let p28:=fun hu=>k152 hu p27
   let p29:=fun hu=>k252 hu a2
   let p30:=nn (fun hu=>k9 a4 hu p29)
   let p31:=fun hu=>k161 hu p30
   let p32:=nn (fun hu=>k2 p28 p31 hu)
   let p33:=fun hu=>k325 p32 hu
   let p34:=nn (fun hu=>k54 p0 hu p33)
   let p35:=fun hu=>k316 p34 hu
   let p36:=nn (fun hu=>k62 hu p35 p10)
   let p37:=fun hu=>k165 hu p12
   let p38:=nn (fun hu=>k666 hu p37)
   let p39:=fun hu=>k337 p38 hu
   let p40:=fun hu=>k303 hu p36
   let p41:=fun hu=>k302 hu p12
   let p42:=nn (fun hu=>k26 p40 hu p41)
   let p43:=fun hu=>k378 p42 hu
   let p44:=nn (fun hu=>k75 p39 p43 hu)
   let p45:=fun hu=>k310 hu p44
   let p46:=nn (fun hu=>k668 hu p45)
   let p47:=fun hu=>k248 p46 hu
   let p48:=fun hu=>k189 p44 hu
   let p49:=fun hu=>k328 p27 hu
   let p50:=nn (fun hu=>k401 p36 hu p25 p12)
   let p51:=fun hu=>k142 p50 hu
   let p52:=nn (fun hu=>k71 hu p51 p19)
   let p53:=fun hu=>k259 p52 hu
   let p54:=nn (fun hu=>k91 p53 p24 hu)
   let p55:=fun hu=>k357 p54 hu
   k612 p36 p47 p48 p12 p49 p53 p55
  have k735:c 17 = 2 → c 32 ≠ 1 → c 45 ≠ 0 → c 2 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k563 a0 hu a2 a1)
   let p1:=fun hu=>k325 hu p0
   let p2:=nn (fun hu=>k2 hu a4 p1)
   let p3:=fun hu=>k241 a0 hu
   let p4:=nn (fun hu=>k81 a2 hu p3)
   let p5:=fun hu=>k219 hu p4
   let p6:=nn (fun hu=>k4 hu p5 a3)
   k184 p2 p6
  have k736:c 12 = 2 → c 46 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k693 hu a0)
   let p1:=fun hu=>k183 a0 hu
   let p2:=nn (fun hu=>k85 hu a1 p1)
   k146 p0 p2
  have k737:c 51 = 1 → c 9 ≠ 1 → c 34 ≠ 0 → c 19 ≠ 0 → c 32 = 1 → c 16 ≠ 0 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k274 hu a0
   let p1:=fun hu=>k689 hu p0 a3
   let p2:=nn (fun hu=>k580 a0 a5 hu p1)
   let p3:=fun hu=>k157 p2 hu
   let p4:=nn (fun hu=>k99 p1 hu p3)
   let p5:=nn (fun hu=>k582 p2 hu p1)
   let p6:=fun hu=>k98 hu p5
   let p7:=nn (fun hu=>k688 p4 p6 a1 hu)
   let p8:=fun hu=>k72 p7 hu
   let p9:=fun hu=>k357 hu p5
   let p10:=fun hu=>k481 hu p6 p9
   let p11:=fun hu=>k421 hu p8 p10 p9
   let p12:=fun hu=>k487 hu p11 p8 a2
   k682 a4 p11 p12 a6 p10
  have k738:c 9 ≠ 1 → c 34 = 2 → c 34 ≠ 0 → c 46 ≠ 0 → c 45 = 1 → c 32 = 1 → c 41 ≠ 1 → c 2 ≠ 2 → c 16 = 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k219 hu a4
   let p1:=nn (fun hu=>k4 hu p0 a7)
   let p2:=fun hu=>k306 p1 hu
   let p3:=fun hu=>k31 hu a8
   let p4:=fun hu=>k737 hu a0 a2 p2 a5 p3 a9
   let p5:=fun hu=>k272 a8 hu
   let p6:=nn (fun hu=>k95 hu p4 p5)
   let p7:=fun hu=>k284 hu p6
   let p8:=nn (fun hu=>k76 p7 a6 hu)
   let p9:=fun hu=>k205 hu p8
   let p10:=nn (fun hu=>k37 p2 hu p9)
   let p11:=fun hu=>k170 hu p10
   let p12:=fun hu=>k689 hu p11 p2
   let p13:=fun hu=>k273 hu p6
   let p14:=nn (fun hu=>k18 p13 p11 hu)
   let p15:=fun hu=>k225 p14 hu
   let p16:=nn (fun hu=>k99 p12 hu p15)
   let p17:=nn (fun hu=>k581 p6 hu p12 a6 p2)
   let p18:=nn (fun hu=>k582 p17 hu p12)
   let p19:=fun hu=>k98 hu p18
   let p20:=nn (fun hu=>k688 p16 p19 a0 hu)
   let p21:=fun hu=>k72 p20 hu
   let p22:=fun hu=>k357 hu p18
   let p23:=fun hu=>k481 hu p19 p22
   let p24:=fun hu=>k421 hu p21 p23 p22
   let p25:=fun hu=>k184 hu p1
   k679 p24 p25 a3 p5 p21 p9 p23 a1 p0
  have k739:c 52 = 2 → c 37 ≠ 1 → c 34 ≠ 0 → c 32 = 1 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k98 hu a0
   let p1:=fun hu=>k357 hu a0
   let p2:=fun hu=>k481 hu p0 p1
   let p3:=fun hu=>k421 hu a1 p2 p1
   let p4:=fun hu=>k487 hu p3 a1 a2
   k682 a3 p3 p4 a4 p2
  have k740:c 21 = 0 → c 45 = 1 → c 32 = 1 → c 34 ≠ 1 → c 41 ≠ 1 → c 2 ≠ 2 → c 16 = 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k349 a6 hu
   let p1:=fun hu=>k557 hu p0
   let p2:=fun hu=>k328 a0 hu
   let p3:=nn (fun hu=>k67 p2 a3 hu)
   let p4:=fun hu=>k146 a0 hu
   let p5:=nn (fun hu=>k738 hu p3 p2 p4 a1 a2 a4 a5 a6 a7)
   let p6:=fun hu=>k173 p5 hu
   let p7:=fun hu=>k739 hu p6 p2 a2 a7
   let p8:=fun hu=>k362 p5 hu
   let p9:=nn (fun hu=>k671 hu p8)
   let p10:=fun hu=>k166 hu p9
   let p11:=fun hu=>k582 hu p7 p10
   let p12:=nn (fun hu=>k12 p1 hu p11)
   let p13:=nn (fun hu=>k649 a1 a5 hu p4 a7 p10 p11)
   let p14:=fun hu=>k274 hu p13
   k559 p12 p10 p14 p0
  have k741:c 34 ≠ 0 → c 9 ≠ 1 → c 45 = 1 → c 32 = 1 → c 34 ≠ 1 → c 41 ≠ 1 → c 2 ≠ 2 → c 16 = 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k67 a0 a4 hu)
   let p1:=nn (fun hu=>k738 a1 p0 a0 hu a2 a3 a5 a6 a7 a8)
   let p2:=fun hu=>k198 p1 hu
   let p3:=fun hu=>k219 hu a2
   let p4:=nn (fun hu=>k4 hu p3 a6)
   let p5:=fun hu=>k306 p4 hu
   let p6:=fun hu=>k31 hu a7
   let p7:=fun hu=>k737 hu a1 a0 p5 a3 p6 a8
   let p8:=fun hu=>k272 a7 hu
   k95 p2 p7 p8
  have k742:c 51 ≠ 1 → c 34 ≠ 2 → c 21 = 1 → c 45 = 1 → c 41 ≠ 1 → c 2 ≠ 2 → c 51 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k95 hu a0 a6)
   let p1:=fun hu=>k219 hu a3
   let p2:=nn (fun hu=>k4 hu p1 a5)
   let p3:=fun hu=>k306 p2 hu
   let p4:=fun hu=>k284 hu p0
   let p5:=nn (fun hu=>k76 p4 a4 hu)
   let p6:=fun hu=>k205 hu p5
   let p7:=nn (fun hu=>k37 p3 hu p6)
   let p8:=fun hu=>k170 hu p7
   let p9:=fun hu=>k689 hu p8 p3
   let p10:=fun hu=>k692 a2 a1 hu p9
   k581 p0 p10 p9 a4 p3
  have k743:c 12 ≠ 0 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k557 hu a2
   let p1:=fun hu=>k734 hu a0 a1 a2 a3
   let p2:=fun hu=>k727 hu a3
   let p3:=fun hu=>k32 hu a1
   let p4:=fun hu=>k272 a1 hu
   let p5:=fun hu=>k410 hu a3 p3 p4
   let p6:=fun hu=>k736 hu p5
   let p7:=nn (fun hu=>k19 a0 hu p6)
   let p8:=fun hu=>k115 p7 hu
   let p9:=nn (fun hu=>k33 p2 p8 hu)
   let p10:=fun hu=>k241 p9 hu
   let p11:=nn (fun hu=>k81 p1 hu p10)
   let p12:=fun hu=>k729 hu a0 a1 a2 a3
   let p13:=fun hu=>k252 hu a1
   let p14:=nn (fun hu=>k9 a3 hu p13)
   let p15:=fun hu=>k161 hu p14
   let p16:=nn (fun hu=>k735 p9 hu p1 p12 p15)
   let p17:=fun hu=>k235 p7 hu
   let p18:=fun hu=>k112 p7 hu
   let p19:=fun hu=>k740 hu p11 p16 p17 p18 p12 a1 p2
   let p20:=fun hu=>k219 hu p11
   let p21:=nn (fun hu=>k4 hu p20 p12)
   let p22:=fun hu=>k184 hu p21
   let p23:=nn (fun hu=>k2 p22 p15 hu)
   let p24:=fun hu=>k154 p23 hu
   let p25:=nn (fun hu=>k44 p19 hu p24)
   let p26:=nn (fun hu=>k396 p23 p19 p20 hu)
   let p27:=fun hu=>k16 hu p26
   let p28:=nn (fun hu=>k741 hu p27 p11 p16 p17 p18 p12 a1 p2)
   let p29:=fun hu=>k68 p28 hu
   let p30:=nn (fun hu=>k742 hu p29 p25 p11 p18 p12 p4 p2)
   let p31:=fun hu=>k274 hu p30
   let p32:=fun hu=>k306 p21 hu
   let p33:=fun hu=>k689 hu p31 p32
   let p34:=fun hu=>k692 p25 p29 hu p33
   let p35:=nn (fun hu=>k12 p0 hu p34)
   k559 p35 p33 p31 a2
  have k744:c 51 = 1 → c 2 ≠ 2 → c 45 ≠ 0 → c 34 ≠ 0 → c 41 ≠ 0 → c 1 ≠ 1 → c 16 ≠ 0 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k274 hu a0
   let p1:=fun hu=>k285 hu a0
   let p2:=nn (fun hu=>k76 a4 p1 hu)
   let p3:=fun hu=>k210 p2 hu
   let p4:=nn (fun hu=>k81 a2 hu p3)
   let p5:=fun hu=>k219 hu p4
   let p6:=nn (fun hu=>k4 hu p5 a1)
   let p7:=fun hu=>k306 p6 hu
   let p8:=fun hu=>k689 hu p0 p7
   let p9:=nn (fun hu=>k580 a0 a6 hu p8)
   let p10:=nn (fun hu=>k582 p9 hu p8)
   let p11:=fun hu=>k240 hu p4
   let p12:=nn (fun hu=>k33 a7 p11 hu)
   let p13:=nn (fun hu=>k735 p12 hu a2 a1 a5)
   let p14:=nn (fun hu=>k737 a0 hu a3 p7 p13 a6 a7)
   let p15:=fun hu=>k173 p14 hu
   k739 p10 p15 a3 p13 a7
  have k745:c 45 = 1 → c 2 ≠ 2 → c 45 ≠ 0 → c 34 ≠ 0 → c 46 ≠ 0 → c 41 ≠ 0 → c 1 ≠ 1 → c 16 = 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k31 hu a7
   let p1:=fun hu=>k744 hu a1 a2 a3 a5 a6 p0 a8
   let p2:=fun hu=>k272 a7 hu
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k219 hu a0
   let p5:=nn (fun hu=>k4 hu p4 a1)
   let p6:=fun hu=>k306 p5 hu
   let p7:=fun hu=>k209 hu a0
   let p8:=nn (fun hu=>k76 a5 p7 hu)
   let p9:=fun hu=>k205 hu p8
   let p10:=nn (fun hu=>k37 p6 hu p9)
   let p11:=fun hu=>k170 hu p10
   let p12:=fun hu=>k689 hu p11 p6
   let p13:=nn (fun hu=>k581 p3 hu p12 p7 p6)
   let p14:=nn (fun hu=>k694 a7 p13 p6 p12 hu)
   let p15:=fun hu=>k240 hu a0
   let p16:=nn (fun hu=>k33 a8 p15 hu)
   let p17:=nn (fun hu=>k735 p16 hu a2 a1 a6)
   let p18:=nn (fun hu=>k740 p14 a0 p17 hu p7 a1 a7 a8)
   let p19:=nn (fun hu=>k582 p13 hu p12)
   let p20:=nn (fun hu=>k739 p19 hu a3 p17 a8)
   k288 p18 p20
  have k746:c 37 = 1 → c 45 = 2 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k743 hu a2 a3 a4)
   let p1:=fun hu=>k234 p0 hu
   let p2:=fun hu=>k288 hu a0
   let p3:=nn (fun hu=>k67 p1 p2 hu)
   let p4:=fun hu=>k192 hu p3
   let p5:=fun hu=>k142 hu a0
   let p6:=fun hu=>k727 hu a4
   let p7:=nn (fun hu=>k651 a1 p4 p5 hu p6)
   let p8:=fun hu=>k367 hu p7
   let p9:=fun hu=>k32 hu a2
   let p10:=nn (fun hu=>k435 hu p8 p9 a3)
   let p11:=fun hu=>k137 hu p7
   let p12:=fun hu=>k434 hu p6 p11 p5 p4
   let p13:=nn (fun hu=>k669 hu p12)
   k282 p10 p13
  have k747:c 20 = 0 → c 32 = 0 → c 52 ≠ 2 → c 49 ≠ 0 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k64 a1 hu
   let p1:=fun hu=>k253 a0 hu
   let p2:=fun hu=>k32 hu a4
   let p3:=fun hu=>k733 hu p0 p1 p2 a5 a6
   let p4:=nn (fun hu=>k669 p3 hu)
   let p5:=fun hu=>k165 hu p4
   let p6:=nn (fun hu=>k666 hu p5)
   let p7:=fun hu=>k337 p6 hu
   let p8:=fun hu=>k137 hu a0
   let p9:=fun hu=>k302 hu p4
   let p10:=nn (fun hu=>k26 p8 hu p9)
   let p11:=fun hu=>k378 p10 hu
   let p12:=nn (fun hu=>k75 p7 p11 hu)
   let p13:=fun hu=>k310 hu p12
   let p14:=nn (fun hu=>k668 hu p13)
   let p15:=fun hu=>k189 p12 hu
   let p16:=nn (fun hu=>k743 hu a4 a5 a6)
   let p17:=fun hu=>k234 p16 hu
   let p18:=nn (fun hu=>k612 a1 hu p15 p4 p17 a3 a2)
   k248 p14 p18
  have k748:c 54 = 1 → c 45 = 2 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k727 hu a4
   let p1:=fun hu=>k241 hu a1
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k746 hu a1 a2 a3 a4
   let p4:=fun hu=>k362 hu a0
   let p5:=nn (fun hu=>k743 hu a2 a3 a4)
   let p6:=fun hu=>k111 p5 hu
   let p7:=fun hu=>k84 hu a1
   let p8:=nn (fun hu=>k730 hu p4 p6 p7 a2 a3 a4)
   let p9:=fun hu=>k174 p8 hu
   let p10:=nn (fun hu=>k71 hu p3 p9)
   let p11:=fun hu=>k141 hu p10
   let p12:=fun hu=>k259 p10 hu
   let p13:=fun hu=>k177 hu a0
   let p14:=nn (fun hu=>k91 p12 p13 hu)
   let p15:=fun hu=>k357 p14 hu
   let p16:=fun hu=>k600 hu p11 p12 p15
   let p17:=nn (fun hu=>k469 hu p2 p11 p16)
   let p18:=fun hu=>k32 hu a2
   let p19:=fun hu=>k272 a2 hu
   let p20:=fun hu=>k410 hu a4 p18 p19
   let p21:=fun hu=>k234 p5 hu
   let p22:=fun hu=>k747 hu p17 p15 p12 a2 a3 a4
   let p23:=fun hu=>k220 hu a1
   let p24:=nn (fun hu=>k613 p21 p22 p15 hu p0 p23 p7 p12)
   let p25:=fun hu=>k152 p24 hu
   let p26:=nn (fun hu=>k414 p5 p20 hu p25)
   let p27:=fun hu=>k192 hu p26
   let p28:=fun hu=>k64 p17 hu
   let p29:=fun hu=>k315 hu p17
   let p30:=fun hu=>k733 hu p28 p29 p18 a3 a4
   let p31:=nn (fun hu=>k669 p30 hu)
   let p32:=nn (fun hu=>k401 p17 hu p27 p31)
   let p33:=fun hu=>k118 hu p32
   let p34:=nn (fun hu=>k53 hu p33 p16)
   let p35:=fun hu=>k248 hu p34
   let p36:=fun hu=>k165 hu p31
   let p37:=nn (fun hu=>k666 hu p36)
   let p38:=fun hu=>k337 p37 hu
   let p39:=fun hu=>k303 hu p17
   let p40:=fun hu=>k252 hu a2
   let p41:=nn (fun hu=>k9 a4 hu p40)
   let p42:=fun hu=>k365 p41 hu
   let p43:=nn (fun hu=>k41 p22 p42 hu)
   let p44:=fun hu=>k139 hu p43
   let p45:=nn (fun hu=>k26 p39 hu p44)
   let p46:=fun hu=>k378 p45 hu
   let p47:=nn (fun hu=>k75 p38 p46 hu)
   let p48:=fun hu=>k310 hu p47
   k668 p35 p48
  have k749:c 52 ≠ 2 → c 45 = 2 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k727 hu a4
   let p1:=fun hu=>k241 hu a1
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k746 hu a1 a2 a3 a4
   let p4:=fun hu=>k748 hu a1 a2 a3 a4
   let p5:=nn (fun hu=>k671 hu p4)
   let p6:=fun hu=>k176 hu p5
   let p7:=fun hu=>k587 hu p3 p6 a0
   let p8:=fun hu=>k600 hu p7 p6 a0
   let p9:=nn (fun hu=>k469 hu p2 p7 p8)
   let p10:=nn (fun hu=>k743 hu a2 a3 a4)
   let p11:=fun hu=>k32 hu a2
   let p12:=fun hu=>k272 a2 hu
   let p13:=fun hu=>k410 hu a4 p11 p12
   let p14:=fun hu=>k234 p10 hu
   let p15:=fun hu=>k747 hu p9 a0 p6 a2 a3 a4
   let p16:=fun hu=>k220 hu a1
   let p17:=fun hu=>k84 hu a1
   let p18:=nn (fun hu=>k613 p14 p15 a0 hu p0 p16 p17 p6)
   let p19:=fun hu=>k152 p18 hu
   let p20:=nn (fun hu=>k414 p10 p13 hu p19)
   let p21:=fun hu=>k192 hu p20
   let p22:=fun hu=>k64 p9 hu
   let p23:=fun hu=>k315 hu p9
   let p24:=fun hu=>k733 hu p22 p23 p11 a3 a4
   let p25:=nn (fun hu=>k669 p24 hu)
   let p26:=nn (fun hu=>k401 p9 hu p21 p25)
   let p27:=fun hu=>k118 hu p26
   let p28:=nn (fun hu=>k53 hu p27 p8)
   let p29:=fun hu=>k248 hu p28
   let p30:=fun hu=>k165 hu p25
   let p31:=nn (fun hu=>k666 hu p30)
   let p32:=fun hu=>k337 p31 hu
   let p33:=fun hu=>k303 hu p9
   let p34:=fun hu=>k252 hu a2
   let p35:=nn (fun hu=>k9 a4 hu p34)
   let p36:=fun hu=>k365 p35 hu
   let p37:=nn (fun hu=>k41 p15 p36 hu)
   let p38:=fun hu=>k139 hu p37
   let p39:=nn (fun hu=>k26 p33 hu p38)
   let p40:=fun hu=>k378 p39 hu
   let p41:=nn (fun hu=>k75 p32 p40 hu)
   let p42:=fun hu=>k310 hu p41
   k668 p29 p42
  have k750:c 2 ≠ 2 → c 45 ≠ 0 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k743 hu a2 a3 a4)
   let p1:=fun hu=>k234 p0 hu
   let p2:=fun hu=>k111 p0 hu
   let p3:=fun hu=>k252 hu a2
   let p4:=nn (fun hu=>k9 a4 hu p3)
   let p5:=fun hu=>k161 hu p4
   let p6:=fun hu=>k31 hu a2
   let p7:=fun hu=>k727 hu a4
   let p8:=fun hu=>k744 hu a0 a1 p1 p2 p5 p6 p7
   let p9:=fun hu=>k272 a2 hu
   let p10:=nn (fun hu=>k95 hu p8 p9)
   let p11:=fun hu=>k273 hu p10
   let p12:=fun hu=>k181 p0 hu
   let p13:=fun hu=>k745 hu a0 a1 p1 p12 p2 p5 a2 p7
   let p14:=nn (fun hu=>k81 a1 p13 hu)
   let p15:=fun hu=>k748 hu p14 a2 a3 a4
   let p16:=nn (fun hu=>k671 hu p15)
   let p17:=fun hu=>k166 hu p16
   let p18:=nn (fun hu=>k749 hu p14 a2 a3 a4)
   let p19:=fun hu=>k300 p18 hu
   let p20:=nn (fun hu=>k99 p17 hu p19)
   let p21:=fun hu=>k224 hu p20
   let p22:=fun hu=>k262 hu p16
   let p23:=fun hu=>k210 hu p14
   let p24:=nn (fun hu=>k76 p2 hu p23)
   let p25:=fun hu=>k204 hu p24
   let p26:=nn (fun hu=>k37 p22 p25 hu)
   let p27:=fun hu=>k171 hu p26
   k18 p11 p21 p27
  have k751:c 45 ≠ 0 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k743 hu a1 a2 a3)
   let p1:=fun hu=>k32 hu a1
   let p2:=fun hu=>k272 a1 hu
   let p3:=fun hu=>k410 hu a3 p1 p2
   let p4:=fun hu=>k252 hu a1
   let p5:=nn (fun hu=>k9 a3 hu p4)
   let p6:=fun hu=>k161 hu p5
   let p7:=nn (fun hu=>k750 hu a0 a1 a2 a3)
   let p8:=fun hu=>k186 hu p7
   let p9:=nn (fun hu=>k2 hu p6 p8)
   let p10:=fun hu=>k152 p9 hu
   let p11:=nn (fun hu=>k414 p0 p3 hu p10)
   let p12:=fun hu=>k6 hu p7
   let p13:=fun hu=>k195 p7 hu
   let p14:=fun hu=>k402 p11 hu p12 p8 p10 p13
   let p15:=fun hu=>k365 p5 hu
   let p16:=fun hu=>k399 hu p8 p15 a3
   let p17:=fun hu=>k220 p7 hu
   let p18:=nn (fun hu=>k81 a0 hu p17)
   let p19:=fun hu=>k150 hu p18
   let p20:=nn (fun hu=>k54 p16 p19 hu)
   let p21:=fun hu=>k255 hu p20
   k437 p14 p1 p21 a3 a2
  have k752:c 2 = 2 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=nn (fun hu=>k743 hu a1 a2 a3)
   let p2:=fun hu=>k111 p1 hu
   let p3:=nn (fun hu=>k751 hu a1 a2 a3)
   let p4:=fun hu=>k82 p3 hu
   let p5:=nn (fun hu=>k730 p0 hu p2 p4 a1 a2 a3)
   let p6:=fun hu=>k32 hu a1
   let p7:=fun hu=>k272 a1 hu
   let p8:=fun hu=>k410 hu a3 p6 p7
   let p9:=fun hu=>k727 hu a3
   let p10:=fun hu=>k6 hu a0
   let p11:=fun hu=>k308 a0 hu
   let p12:=fun hu=>k464 hu a3 p8 p9 p4 p10 p11
   let p13:=fun hu=>k234 p1 hu
   let p14:=nn (fun hu=>k602 p12 p13 hu p0 p8)
   k173 p5 p14
  have k753:c 30 ≠ 1 → c 13 ≠ 2 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k32 hu a2
   let p1:=nn (fun hu=>k751 hu a2 a3 a4)
   let p2:=fun hu=>k83 p1 hu
   let p3:=fun hu=>k149 hu p1
   let p4:=fun hu=>k432 hu p2 p3 a0 a1
   let p5:=nn (fun hu=>k437 hu p0 p4 a4 a3)
   let p6:=fun hu=>k282 p5 hu
   let p7:=fun hu=>k727 hu a4
   let p8:=fun hu=>k252 hu a2
   let p9:=nn (fun hu=>k9 a4 hu p8)
   let p10:=fun hu=>k365 p9 hu
   let p11:=nn (fun hu=>k41 hu p10 p4)
   let p12:=fun hu=>k137 hu p11
   let p13:=fun hu=>k434 hu p7 p12 a0 a1
   k669 p6 p13
  have k754:c 20 ≠ 2 → c 49 ≠ 1 → c 21 ≠ 0 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k727 hu a5
   let p1:=fun hu=>k252 hu a3
   let p2:=nn (fun hu=>k9 a5 hu p1)
   let p3:=fun hu=>k365 p2 hu
   let p4:=nn (fun hu=>k41 hu p3 a0)
   let p5:=fun hu=>k32 hu a3
   let p6:=nn (fun hu=>k437 hu p5 a0 a5 a4)
   let p7:=fun hu=>k282 p6 hu
   let p8:=nn (fun hu=>k669 p7 hu)
   let p9:=nn (fun hu=>k743 hu a3 a4 a5)
   let p10:=fun hu=>k272 a3 hu
   let p11:=fun hu=>k410 hu a5 p5 p10
   let p12:=nn (fun hu=>k414 p9 p11 hu a2)
   let p13:=fun hu=>k111 p9 hu
   let p14:=nn (fun hu=>k751 hu a3 a4 a5)
   let p15:=fun hu=>k82 p14 hu
   let p16:=nn (fun hu=>k438 p12 a0 p13 a5 p15 a2 p10 a4 hu)
   let p17:=fun hu=>k174 p16 hu
   let p18:=fun hu=>k192 hu p12
   let p19:=nn (fun hu=>k731 p4 p8 a2 p17 a1 p18 hu p13 p15 p10 a5)
   let p20:=fun hu=>k258 hu p19
   let p21:=nn (fun hu=>k33 p0 hu p20)
   let p22:=fun hu=>k64 hu p19
   let p23:=fun hu=>k687 hu p21 p22
   let p24:=fun hu=>k137 hu p4
   let p25:=nn (fun hu=>k434 p8 p0 p24 hu p18)
   let p26:=fun hu=>k277 hu p25
   let p27:=nn (fun hu=>k48 p23 p26 hu)
   let p28:=fun hu=>k142 p25 hu
   let p29:=nn (fun hu=>k71 hu p28 p17)
   let p30:=fun hu=>k259 p29 hu
   let p31:=nn (fun hu=>k91 p30 a1 hu)
   k352 p27 p31
  have k755:c 32 = 2 → c 27 ≠ 2 → c 30 ≠ 0 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k64 hu a0
   let p1:=fun hu=>k469 p0 hu a2 a1
   let p2:=fun hu=>k258 hu a0
   k33 a3 p1 p2
  have k756:c 49 ≠ 1 → c 21 ≠ 0 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k754 hu a0 a1 a2 a3 a4)
   let p1:=nn (fun hu=>k751 hu a2 a3 a4)
   let p2:=fun hu=>k83 p1 hu
   let p3:=fun hu=>k149 hu p1
   let p4:=nn (fun hu=>k743 hu a2 a3 a4)
   let p5:=fun hu=>k32 hu a2
   let p6:=fun hu=>k272 a2 hu
   let p7:=fun hu=>k410 hu a4 p5 p6
   let p8:=nn (fun hu=>k414 p4 p7 hu a1)
   let p9:=fun hu=>k192 hu p8
   let p10:=nn (fun hu=>k432 p0 p2 p3 hu p9)
   let p11:=fun hu=>k59 hu p10
   let p12:=fun hu=>k142 p10 hu
   let p13:=fun hu=>k727 hu a4
   let p14:=fun hu=>k82 p1 hu
   let p15:=nn (fun hu=>k450 p8 p0 p13 p14 a1 hu)
   let p16:=fun hu=>k174 p15 hu
   let p17:=nn (fun hu=>k71 hu p12 p16)
   let p18:=fun hu=>k259 p17 hu
   let p19:=nn (fun hu=>k91 p18 a0 hu)
   let p20:=fun hu=>k357 p19 hu
   let p21:=fun hu=>k600 hu p11 p18 p20
   let p22:=fun hu=>k755 hu p21 p11 p13
   let p23:=fun hu=>k733 hu p22 p3 p5 a3 a4
   let p24:=fun hu=>k111 p4 hu
   let p25:=fun hu=>k732 hu a1 p16 a0 p9 p22 p24 p3 p2 p14 a2 a4
   k669 p23 p25
  have k757:c 21 ≠ 0 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k751 hu a1 a2 a3)
   let p1:=fun hu=>k149 hu p0
   let p2:=nn (fun hu=>k743 hu a1 a2 a3)
   let p3:=fun hu=>k32 hu a1
   let p4:=fun hu=>k272 a1 hu
   let p5:=fun hu=>k410 hu a3 p3 p4
   let p6:=nn (fun hu=>k414 p2 p5 hu a0)
   let p7:=fun hu=>k192 hu p6
   let p8:=nn (fun hu=>k753 hu p7 a1 a2 a3)
   let p9:=fun hu=>k59 hu p8
   let p10:=nn (fun hu=>k756 hu a0 a1 a2 a3)
   let p11:=fun hu=>k92 hu p10
   let p12:=fun hu=>k177 p10 hu
   let p13:=nn (fun hu=>k671 hu p12)
   let p14:=fun hu=>k262 hu p13
   let p15:=fun hu=>k166 hu p13
   let p16:=fun hu=>k694 a1 hu p14 p15 a0
   let p17:=fun hu=>k577 hu p16 p15
   let p18:=fun hu=>k600 hu p9 p11 p17
   let p19:=fun hu=>k727 hu a3
   let p20:=fun hu=>k755 hu p18 p9 p19
   let p21:=fun hu=>k733 hu p20 p1 p3 a2 a3
   let p22:=nn (fun hu=>k669 p21 hu)
   let p23:=fun hu=>k165 hu p22
   let p24:=nn (fun hu=>k666 hu p23)
   let p25:=fun hu=>k337 p24 hu
   let p26:=fun hu=>k118 hu p8
   let p27:=nn (fun hu=>k53 hu p26 p18)
   let p28:=fun hu=>k248 hu p27
   let p29:=nn (fun hu=>k668 p28 hu)
   let p30:=fun hu=>k310 p29 hu
   let p31:=nn (fun hu=>k75 p25 hu p30)
   let p32:=fun hu=>k378 hu p31
   let p33:=fun hu=>k302 hu p22
   let p34:=nn (fun hu=>k26 hu p32 p33)
   let p35:=fun hu=>k303 p34 hu
   let p36:=nn (fun hu=>k62 p35 hu p20)
   let p37:=fun hu=>k316 hu p36
   let p38:=fun hu=>k137 p34 hu
   let p39:=fun hu=>k252 hu a1
   let p40:=nn (fun hu=>k9 a3 hu p39)
   let p41:=fun hu=>k365 p40 hu
   let p42:=nn (fun hu=>k41 p38 p41 hu)
   let p43:=fun hu=>k255 p42 hu
   k54 p1 p37 p43
  have k758:c 52 ≠ 2 → c 30 = 1 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k743 hu a2 a3 a4)
   let p1:=fun hu=>k234 p0 hu
   let p2:=nn (fun hu=>k757 hu a2 a3 a4)
   let p3:=fun hu=>k152 hu p2
   let p4:=fun hu=>k727 hu a4
   let p5:=fun hu=>k752 hu a2 a3 a4
   let p6:=nn (fun hu=>k751 hu a2 a3 a4)
   let p7:=fun hu=>k82 p6 hu
   let p8:=fun hu=>k142 a1 hu
   let p9:=fun hu=>k46 p2 hu
   let p10:=fun hu=>k218 hu p6
   let p11:=nn (fun hu=>k4 p10 hu p5)
   let p12:=fun hu=>k194 p11 hu
   let p13:=fun hu=>k648 hu p9 p1 p12
   let p14:=nn (fun hu=>k71 hu p8 p13)
   let p15:=fun hu=>k259 p14 hu
   let p16:=nn (fun hu=>k613 p1 hu a0 p3 p4 p5 p7 p15)
   let p17:=fun hu=>k747 p16 hu a0 p15 a2 a3 a4
   let p18:=fun hu=>k149 hu p6
   let p19:=fun hu=>k252 hu a2
   let p20:=nn (fun hu=>k9 a4 hu p19)
   let p21:=fun hu=>k161 hu p20
   let p22:=nn (fun hu=>k2 p3 p21 hu)
   let p23:=fun hu=>k325 p22 hu
   let p24:=nn (fun hu=>k54 p18 hu p23)
   let p25:=fun hu=>k316 p24 hu
   let p26:=fun hu=>k59 hu a1
   let p27:=fun hu=>k600 hu p26 p15 a0
   let p28:=fun hu=>k755 hu p27 p26 p4
   k62 p17 p25 p28
  have k759:c 30 = 1 → c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=nn (fun hu=>k757 hu a1 a2 a3)
   let p2:=fun hu=>k46 p1 hu
   let p3:=nn (fun hu=>k743 hu a1 a2 a3)
   let p4:=fun hu=>k234 p3 hu
   let p5:=nn (fun hu=>k751 hu a1 a2 a3)
   let p6:=fun hu=>k218 hu p5
   let p7:=fun hu=>k752 hu a1 a2 a3
   let p8:=nn (fun hu=>k4 p6 hu p7)
   let p9:=fun hu=>k194 p8 hu
   let p10:=fun hu=>k648 hu p2 p4 p9
   let p11:=nn (fun hu=>k71 hu p0 p10)
   let p12:=fun hu=>k259 p11 hu
   let p13:=nn (fun hu=>k758 hu a0 a1 a2 a3)
   let p14:=fun hu=>k357 hu p13
   let p15:=nn (fun hu=>k91 p12 hu p14)
   let p16:=fun hu=>k177 p15 hu
   let p17:=nn (fun hu=>k671 hu p16)
   let p18:=fun hu=>k166 hu p17
   let p19:=fun hu=>k300 p13 hu
   let p20:=nn (fun hu=>k99 p18 hu p19)
   let p21:=fun hu=>k224 hu p20
   let p22:=fun hu=>k262 hu p17
   let p23:=fun hu=>k307 p8 hu
   let p24:=nn (fun hu=>k37 p22 p23 hu)
   let p25:=fun hu=>k171 hu p24
   let p26:=nn (fun hu=>k18 hu p21 p25)
   let p27:=fun hu=>k727 hu a3
   let p28:=fun hu=>k32 hu a1
   let p29:=fun hu=>k272 a1 hu
   let p30:=fun hu=>k410 hu a3 p28 p29
   let p31:=fun hu=>k736 hu p30
   let p32:=nn (fun hu=>k562 p8 p27 hu p22 p31)
   let p33:=fun hu=>k285 p32 hu
   let p34:=nn (fun hu=>k95 hu p33 p29)
   k273 p26 p34
  have k760:c 16 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k759 hu a0 a1 a2
   let p1:=nn (fun hu=>k753 p0 hu a0 a1 a2)
   let p2:=fun hu=>k122 p1 hu
   let p3:=nn (fun hu=>k58 hu p0 p2)
   let p4:=fun hu=>k141 p3 hu
   let p5:=nn (fun hu=>k743 hu a0 a1 a2)
   let p6:=fun hu=>k234 p5 hu
   let p7:=fun hu=>k192 p1 hu
   let p8:=nn (fun hu=>k67 p6 hu p7)
   let p9:=fun hu=>k288 p8 hu
   let p10:=nn (fun hu=>k757 hu a0 a1 a2)
   let p11:=fun hu=>k46 p10 hu
   let p12:=nn (fun hu=>k751 hu a0 a1 a2)
   let p13:=fun hu=>k218 hu p12
   let p14:=fun hu=>k752 hu a0 a1 a2
   let p15:=nn (fun hu=>k4 p13 hu p14)
   let p16:=fun hu=>k194 p15 hu
   let p17:=fun hu=>k648 hu p11 p6 p16
   k71 p4 p9 p17
  have k761:c 34 = 0 → c 12 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k234 hu a0
   let p1:=fun hu=>k328 hu a0
   let p2:=fun hu=>k693 p1 hu
   k19 p0 a1 p2
  have k762:c 51 ≠ 2 → c 1 = 1 → c 2 ≠ 1 → c 12 = 2 → c 14 ≠ 2 → c 9 ≠ 2 → c 24 ≠ 0 → c 32 ≠ 1 → c 17 ≠ 2 → c 30 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k736 a3 hu)
   let p1:=fun hu=>k86 hu p0
   let p2:=fun hu=>k3 hu a1
   let p3:=fun hu=>k678 hu a0 a7 a9 p1 a4 p2 a10 a2 a6
   let p4:=fun hu=>k416 hu p3 a7 a8
   let p5:=fun hu=>k199 p0 hu
   let p6:=nn (fun hu=>k95 hu p5 a0)
   let p7:=fun hu=>k284 hu p6
   let p8:=fun hu=>k273 hu p6
   k685 p4 a3 p7 a5 a1 p8
  have k763:c 12 ≠ 0 → c 30 = 0 → c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k141 a1 hu
   let p1:=fun hu=>k727 hu a4
   let p2:=fun hu=>k281 a2 hu
   let p3:=nn (fun hu=>k33 p1 hu p2)
   let p4:=fun hu=>k115 hu p3
   let p5:=fun hu=>k761 hu p4
   let p6:=fun hu=>k192 a2 hu
   let p7:=nn (fun hu=>k67 p5 hu p6)
   let p8:=fun hu=>k288 p7 hu
   let p9:=nn (fun hu=>k71 p0 p8 hu)
   let p10:=nn (fun hu=>k19 a0 p4 hu)
   let p11:=nn (fun hu=>k693 hu p10)
   let p12:=fun hu=>k46 p11 hu
   let p13:=nn (fun hu=>k648 p9 p12 p5 hu)
   let p14:=nn (fun hu=>k736 p10 hu)
   let p15:=fun hu=>k261 p9 hu
   let p16:=fun hu=>k276 hu a1
   let p17:=fun hu=>k25 hu a2
   let p18:=fun hu=>k675 hu p15 p16 p1 p6 p17
   let p19:=fun hu=>k362 p13 hu
   let p20:=nn (fun hu=>k671 hu p19)
   let p21:=fun hu=>k166 hu p20
   let p22:=fun hu=>k760 hu a3 a4
   let p23:=nn (fun hu=>k629 p20 p22 p21 hu)
   let p24:=fun hu=>k157 p23 hu
   let p25:=nn (fun hu=>k99 p21 hu p24)
   let p26:=fun hu=>k224 hu p25
   let p27:=fun hu=>k152 hu p11
   let p28:=fun hu=>k371 hu p14
   let p29:=nn (fun hu=>k9 a4 p28 hu)
   let p30:=fun hu=>k162 hu p29
   let p31:=nn (fun hu=>k2 p27 hu p30)
   let p32:=fun hu=>k194 hu p13
   let p33:=fun hu=>k174 hu p9
   let p34:=fun hu=>k257 p3 hu
   let p35:=fun hu=>k60 a1 hu
   let p36:=nn (fun hu=>k762 hu p31 p32 p10 p18 p33 p16 p34 p2 p35 p17)
   let p37:=fun hu=>k96 hu p36
   let p38:=nn (fun hu=>k547 a3 p26 hu p22 p37)
   let p39:=fun hu=>k368 p38 hu
   let p40:=nn (fun hu=>k393 p14 p18 p39 hu a0 a4 p32)
   let p41:=fun hu=>k218 hu p40
   let p42:=nn (fun hu=>k686 p13 hu p41)
   let p43:=fun hu=>k208 hu p40
   let p44:=fun hu=>k113 p10 hu
   let p45:=nn (fun hu=>k76 p43 hu p44)
   k204 p42 p45
  have k764:c 9 = 1 → c 1 ≠ 2 → c 51 = 2 → c 2 ≠ 1 → c 12 = 0 → c 45 ≠ 1 → c 16 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=nn (fun hu=>k671 hu p0)
   let p2:=fun hu=>k166 hu p1
   let p3:=nn (fun hu=>k629 p1 a6 p2 hu)
   let p4:=fun hu=>k181 a4 hu
   let p5:=fun hu=>k21 a4 hu
   let p6:=nn (fun hu=>k696 a1 hu a0 p4 a3 a2 a6 a5 a7 p5)
   let p7:=fun hu=>k224 p6 hu
   let p8:=nn (fun hu=>k99 p2 p7 hu)
   k157 p3 p8
  have k765:c 51 = 2 → c 2 ≠ 1 → c 30 = 0 → c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k727 hu a5
   let p1:=fun hu=>k281 a3 hu
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k60 a2 hu
   let p4:=nn (fun hu=>k763 hu a2 a3 a4 a5)
   let p5:=fun hu=>k181 p4 hu
   let p6:=fun hu=>k200 hu a0
   let p7:=nn (fun hu=>k85 p5 hu p6)
   let p8:=fun hu=>k371 hu p7
   let p9:=nn (fun hu=>k9 a5 p8 hu)
   let p10:=fun hu=>k162 hu p9
   let p11:=fun hu=>k240 p2 hu
   let p12:=fun hu=>k272 hu a0
   let p13:=fun hu=>k764 hu p10 a0 a1 p4 p11 p12 a4
   let p14:=fun hu=>k141 a2 hu
   let p15:=fun hu=>k234 p4 hu
   let p16:=fun hu=>k192 a3 hu
   let p17:=nn (fun hu=>k67 p15 hu p16)
   let p18:=fun hu=>k288 p17 hu
   let p19:=nn (fun hu=>k71 p14 p18 hu)
   let p20:=fun hu=>k174 hu p19
   let p21:=nn (fun hu=>k14 hu p13 p20)
   let p22:=fun hu=>k361 p21 hu
   let p23:=nn (fun hu=>k671 p22 hu)
   let p24:=fun hu=>k167 hu p23
   let p25:=fun hu=>k528 hu p24 a0
   let p26:=fun hu=>k276 hu a2
   let p27:=fun hu=>k25 hu a3
   let p28:=fun hu=>k193 hu p21
   let p29:=nn (fun hu=>k4 p28 a1 hu)
   let p30:=fun hu=>k220 p29 hu
   k674 p2 p3 p25 p8 p26 p27 p30 p10
  have k766:c 9 ≠ 1 → c 51 ≠ 2 → c 2 ≠ 1 → c 12 = 0 → c 37 = 2 → c 24 ≠ 0 → c 13 = 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k114 a3 hu
   let p1:=fun hu=>k281 a6 hu
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k122 a6 hu
   let p4:=fun hu=>k192 a6 hu
   let p5:=fun hu=>k234 a3 hu
   let p6:=nn (fun hu=>k648 a4 hu p5 a0)
   let p7:=fun hu=>k46 hu p6
   let p8:=nn (fun hu=>k414 a3 hu p4 p7)
   let p9:=fun hu=>k371 hu p8
   let p10:=fun hu=>k25 hu a6
   let p11:=fun hu=>k174 hu a4
   let p12:=nn (fun hu=>k14 hu a0 p11)
   let p13:=fun hu=>k193 hu p12
   let p14:=nn (fun hu=>k4 p13 a2 hu)
   let p15:=fun hu=>k220 p14 hu
   let p16:=fun hu=>k154 hu p6
   let p17:=nn (fun hu=>k674 p2 p3 hu p9 a5 p10 p15 p16)
   let p18:=nn (fun hu=>k410 p8 a7 hu a1)
   k292 p17 p18
  have k767:c 2 ≠ 1 → c 30 = 0 → c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k763 hu a1 a2 a3 a4)
   let p1:=fun hu=>k111 p0 hu
   let p2:=fun hu=>k765 hu a0 a1 a2 a3 a4
   let p3:=fun hu=>k727 hu a4
   let p4:=fun hu=>k281 a2 hu
   let p5:=nn (fun hu=>k33 p3 hu p4)
   let p6:=fun hu=>k257 p5 hu
   let p7:=fun hu=>k60 a1 hu
   let p8:=fun hu=>k181 p0 hu
   let p9:=fun hu=>k141 a1 hu
   let p10:=fun hu=>k234 p0 hu
   let p11:=fun hu=>k192 a2 hu
   let p12:=nn (fun hu=>k67 p10 hu p11)
   let p13:=fun hu=>k288 p12 hu
   let p14:=nn (fun hu=>k71 p9 p13 hu)
   let p15:=fun hu=>k261 p14 hu
   let p16:=fun hu=>k276 hu a1
   let p17:=fun hu=>k25 hu a2
   let p18:=fun hu=>k675 hu p15 p16 p3 p11 p17
   let p19:=fun hu=>k240 p5 hu
   let p20:=nn (fun hu=>k766 hu p2 a0 p0 p14 p16 a2 a4)
   let p21:=fun hu=>k362 p20 hu
   let p22:=nn (fun hu=>k671 hu p21)
   let p23:=fun hu=>k262 hu p22
   let p24:=fun hu=>k166 hu p22
   let p25:=fun hu=>k760 hu a3 a4
   let p26:=nn (fun hu=>k629 p22 p25 p24 hu)
   let p27:=nn (fun hu=>k697 p19 p23 p24 p26 hu)
   let p28:=fun hu=>k152 hu p27
   let p29:=fun hu=>k678 hu p2 p6 p7 p8 p18 p28 p17 a0 p16
   let p30:=nn (fun hu=>k81 p29 p19 hu)
   let p31:=fun hu=>k210 hu p30
   let p32:=nn (fun hu=>k76 p1 hu p31)
   let p33:=fun hu=>k157 p26 hu
   let p34:=nn (fun hu=>k99 p24 hu p33)
   let p35:=fun hu=>k224 hu p34
   let p36:=fun hu=>k21 p0 hu
   let p37:=nn (fun hu=>k695 p35 p18 p17 p28 p2 p8 a0 hu p19 p3 p16 p7 p36)
   k285 p32 p37
  have k768:c 30 = 0 → c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k767 hu a0 a1 a2 a3)
   let p1:=fun hu=>k185 hu p0
   let p2:=fun hu=>k141 a0 hu
   let p3:=nn (fun hu=>k763 hu a0 a1 a2 a3)
   let p4:=fun hu=>k234 p3 hu
   let p5:=fun hu=>k192 a1 hu
   let p6:=nn (fun hu=>k67 p4 hu p5)
   let p7:=fun hu=>k288 p6 hu
   let p8:=nn (fun hu=>k71 p2 p7 hu)
   let p9:=fun hu=>k194 p0 hu
   let p10:=nn (fun hu=>k648 p8 hu p4 p9)
   let p11:=fun hu=>k154 hu p10
   let p12:=nn (fun hu=>k2 hu p1 p11)
   let p13:=fun hu=>k323 p12 hu
   let p14:=fun hu=>k25 hu a1
   let p15:=fun hu=>k276 hu a0
   let p16:=fun hu=>k727 hu a3
   let p17:=fun hu=>k281 a1 hu
   let p18:=nn (fun hu=>k33 p16 hu p17)
   let p19:=fun hu=>k257 p18 hu
   let p20:=fun hu=>k60 a0 hu
   let p21:=fun hu=>k673 hu p13 p14 p15 p19 p20
   let p22:=fun hu=>k46 hu p10
   let p23:=nn (fun hu=>k414 p3 hu p5 p22)
   let p24:=fun hu=>k371 hu p23
   let p25:=fun hu=>k427 hu p13 p24 p11
   let p26:=nn (fun hu=>k41 hu p21 p25)
   let p27:=fun hu=>k367 hu p26
   let p28:=fun hu=>k174 hu p8
   let p29:=nn (fun hu=>k14 hu p9 p28)
   let p30:=fun hu=>k361 p29 hu
   let p31:=nn (fun hu=>k671 p30 hu)
   let p32:=fun hu=>k167 hu p31
   let p33:=fun hu=>k261 p8 hu
   let p34:=fun hu=>k111 p3 hu
   let p35:=fun hu=>k219 p0 hu
   let p36:=nn (fun hu=>k677 p15 p26 a2 p33 hu p34 p13 p35 p22 p5 a3)
   let p37:=fun hu=>k528 hu p32 p36
   let p38:=nn (fun hu=>k17 p27 p37 hu)
   let p39:=fun hu=>k137 hu p26
   let p40:=fun hu=>k675 hu p33 p15 p16 p5 p14
   let p41:=nn (fun hu=>k26 p39 hu p40)
   let p42:=fun hu=>k301 p41 hu
   let p43:=nn (fun hu=>k669 p42 hu)
   k283 p38 p43
  have k769:c 51 = 2 → c 2 = 1 → c 46 ≠ 0 → c 13 = 2 → c 16 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k185 hu a1
   let p1:=fun hu=>k200 hu a0
   let p2:=nn (fun hu=>k85 a2 hu p1)
   let p3:=fun hu=>k371 hu p2
   let p4:=nn (fun hu=>k9 a5 p3 hu)
   let p5:=fun hu=>k162 hu p4
   let p6:=nn (fun hu=>k2 hu p0 p5)
   let p7:=fun hu=>k323 p6 hu
   let p8:=fun hu=>k25 hu a3
   let p9:=fun hu=>k194 a1 hu
   let p10:=fun hu=>k152 p6 hu
   let p11:=fun hu=>k727 hu a5
   let p12:=fun hu=>k281 a3 hu
   let p13:=nn (fun hu=>k33 p11 hu p12)
   let p14:=fun hu=>k115 hu p13
   let p15:=nn (fun hu=>k619 p10 p14 hu p1)
   let p16:=fun hu=>k125 hu p15
   let p17:=nn (fun hu=>k14 hu p9 p16)
   let p18:=fun hu=>k361 p17 hu
   let p19:=nn (fun hu=>k671 p18 hu)
   let p20:=fun hu=>k177 hu p19
   let p21:=fun hu=>k172 p17 hu
   let p22:=fun hu=>k192 a3 hu
   let p23:=fun hu=>k518 hu p20 p21 p8 p22
   let p24:=fun hu=>k257 p13 hu
   let p25:=fun hu=>k122 a3 hu
   let p26:=fun hu=>k673 hu p7 p8 p23 p24 p25
   let p27:=fun hu=>k366 p4 hu
   let p28:=nn (fun hu=>k41 hu p26 p27)
   let p29:=fun hu=>k367 hu p28
   let p30:=fun hu=>k167 hu p19
   let p31:=fun hu=>k528 hu p30 a0
   let p32:=nn (fun hu=>k17 p29 p31 hu)
   let p33:=fun hu=>k540 hu p24 p31 a4 a5 p0
   let p34:=fun hu=>k761 hu p14
   let p35:=nn (fun hu=>k67 p34 hu p22)
   let p36:=fun hu=>k288 p35 hu
   let p37:=nn (fun hu=>k71 p21 p36 hu)
   let p38:=fun hu=>k261 p37 hu
   let p39:=fun hu=>k675 hu p38 p23 p11 p22 p8
   let p40:=nn (fun hu=>k26 p33 hu p39)
   let p41:=fun hu=>k301 p40 hu
   let p42:=nn (fun hu=>k669 p41 hu)
   k283 p32 p42
  have k770:c 21 = 2 → c 24 ≠ 0 → c 2 = 1 → c 12 = 0 → c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k185 hu a2
   let p1:=fun hu=>k154 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k323 p2 hu
   let p4:=fun hu=>k25 hu a4
   let p5:=fun hu=>k122 a4 hu
   let p6:=fun hu=>k114 a3 hu
   let p7:=fun hu=>k682 hu p5 p4 p6 a1
   let p8:=fun hu=>k673 hu p3 p4 a1 p7 p5
   let p9:=fun hu=>k192 a4 hu
   let p10:=fun hu=>k46 hu a0
   let p11:=nn (fun hu=>k414 a3 hu p9 p10)
   let p12:=fun hu=>k371 hu p11
   let p13:=fun hu=>k427 hu p3 p12 p1
   let p14:=nn (fun hu=>k41 hu p8 p13)
   let p15:=fun hu=>k194 a2 hu
   let p16:=fun hu=>k125 hu a0
   let p17:=nn (fun hu=>k14 hu p15 p16)
   let p18:=fun hu=>k172 p17 hu
   let p19:=fun hu=>k768 hu a4 a5 a6
   let p20:=nn (fun hu=>k58 p19 hu p5)
   let p21:=fun hu=>k142 p20 hu
   let p22:=nn (fun hu=>k71 p18 p21 hu)
   let p23:=fun hu=>k261 p22 hu
   let p24:=fun hu=>k181 a3 hu
   let p25:=fun hu=>k111 a3 hu
   let p26:=fun hu=>k219 a2 hu
   let p27:=fun hu=>k730 p16 p15 p25 p26 hu a5 a6
   let p28:=fun hu=>k769 hu a2 p24 a4 p27 a6
   k677 a1 p14 a5 p23 p28 p25 p3 p26 p10 p9 a6
  have k771:c 24 ≠ 0 → c 2 = 1 → c 12 = 0 → c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k234 a2 hu
   let p1:=fun hu=>k192 a3 hu
   let p2:=nn (fun hu=>k67 p0 hu p1)
   let p3:=fun hu=>k329 hu p2
   let p4:=fun hu=>k770 hu a0 a1 a2 a3 a4 a5
   let p5:=nn (fun hu=>k44 hu p3 p4)
   let p6:=fun hu=>k152 hu p5
   let p7:=fun hu=>k185 hu a1
   let p8:=nn (fun hu=>k2 p6 p7 hu)
   let p9:=fun hu=>k162 p8 hu
   let p10:=nn (fun hu=>k9 a5 hu p9)
   let p11:=fun hu=>k251 p10 hu
   let p12:=fun hu=>k760 hu a4 a5
   let p13:=nn (fun hu=>k30 hu p11 p12)
   let p14:=fun hu=>k270 p13 hu
   let p15:=fun hu=>k114 a2 hu
   let p16:=fun hu=>k768 hu a3 a4 a5
   let p17:=fun hu=>k122 a3 hu
   let p18:=nn (fun hu=>k58 p16 hu p17)
   let p19:=fun hu=>k142 p18 hu
   let p20:=fun hu=>k194 a1 hu
   let p21:=fun hu=>k648 hu p4 p0 p20
   let p22:=nn (fun hu=>k71 hu p19 p21)
   let p23:=fun hu=>k259 p22 hu
   let p24:=fun hu=>k277 hu p18
   let p25:=nn (fun hu=>k48 a0 p24 hu)
   let p26:=fun hu=>k352 p25 hu
   let p27:=nn (fun hu=>k91 p23 hu p26)
   let p28:=fun hu=>k177 p27 hu
   let p29:=nn (fun hu=>k671 hu p28)
   let p30:=fun hu=>k262 hu p29
   let p31:=fun hu=>k21 a2 hu
   let p32:=nn (fun hu=>k562 a1 p15 hu p30 p31)
   let p33:=fun hu=>k285 p32 hu
   let p34:=fun hu=>k181 a2 hu
   let p35:=fun hu=>k769 hu a1 p34 a3 p12 a5
   k95 p14 p33 p35
  have k772:c 2 = 1 → c 12 = 0 → c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k771 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k114 a1 hu
   let p2:=fun hu=>k281 a2 hu
   let p3:=nn (fun hu=>k33 p1 hu p2)
   let p4:=nn (fun hu=>k687 p0 p3 hu)
   let p5:=fun hu=>k231 p4 hu
   let p6:=fun hu=>k340 a2 hu
   let p7:=nn (fun hu=>k80 p5 hu p6)
   let p8:=fun hu=>k188 hu p7
   let p9:=fun hu=>k768 hu a2 a3 a4
   let p10:=fun hu=>k122 a2 hu
   let p11:=nn (fun hu=>k58 p9 hu p10)
   let p12:=fun hu=>k118 hu p11
   let p13:=fun hu=>k196 p0 hu
   let p14:=nn (fun hu=>k670 p13 hu)
   let p15:=fun hu=>k106 hu p14
   let p16:=nn (fun hu=>k53 hu p12 p15)
   let p17:=fun hu=>k248 hu p16
   let p18:=nn (fun hu=>k668 p17 hu)
   let p19:=fun hu=>k310 p18 hu
   let p20:=nn (fun hu=>k75 hu p8 p19)
   let p21:=fun hu=>k337 hu p20
   let p22:=nn (fun hu=>k666 p21 hu)
   let p23:=fun hu=>k165 p22 hu
   let p24:=nn (fun hu=>k669 hu p23)
   let p25:=fun hu=>k64 p4 hu
   let p26:=fun hu=>k315 hu p4
   let p27:=nn (fun hu=>k733 p24 p25 p26 hu a3 a4)
   let p28:=fun hu=>k251 hu p27
   let p29:=fun hu=>k6 a0 hu
   let p30:=fun hu=>k219 a0 hu
   let p31:=fun hu=>k350 p0 hu
   let p32:=fun hu=>k282 hu p24
   let p33:=fun hu=>k326 hu p0
   let p34:=nn (fun hu=>k665 p33 hu)
   let p35:=fun hu=>k222 p34 hu
   let p36:=fun hu=>k615 p1 hu p28 p29 p30 p31 p32 p35
   let p37:=fun hu=>k234 a1 hu
   let p38:=fun hu=>k192 a2 hu
   let p39:=nn (fun hu=>k67 p37 hu p38)
   let p40:=fun hu=>k329 hu p39
   let p41:=nn (fun hu=>k44 p36 p40 hu)
   let p42:=fun hu=>k307 a0 hu
   let p43:=fun hu=>k618 p41 p42 p30 p29 p1 p37 hu p35
   let p44:=nn (fun hu=>k671 p43 hu)
   let p45:=fun hu=>k177 hu p44
   let p46:=fun hu=>k194 a0 hu
   let p47:=fun hu=>k125 hu p41
   let p48:=nn (fun hu=>k14 hu p46 p47)
   let p49:=fun hu=>k172 p48 hu
   let p50:=fun hu=>k25 hu a2
   k518 p0 p45 p49 p50 p38
  have k773:c 24 = 0 → c 9 ≠ 1 → c 2 ≠ 1 → c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k727 hu a5
   let p1:=fun hu=>k281 a3 hu
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k276 a0 hu
   let p4:=fun hu=>k196 a0 hu
   let p5:=nn (fun hu=>k670 p4 hu)
   let p6:=fun hu=>k106 hu p5
   let p7:=nn (fun hu=>k469 hu p2 p3 p6)
   let p8:=fun hu=>k231 p7 hu
   let p9:=fun hu=>k340 a3 hu
   let p10:=nn (fun hu=>k80 p8 hu p9)
   let p11:=fun hu=>k188 hu p10
   let p12:=fun hu=>k122 a3 hu
   let p13:=nn (fun hu=>k58 p3 hu p12)
   let p14:=fun hu=>k118 hu p13
   let p15:=nn (fun hu=>k53 hu p14 p6)
   let p16:=fun hu=>k248 hu p15
   let p17:=nn (fun hu=>k668 p16 hu)
   let p18:=fun hu=>k310 p17 hu
   let p19:=nn (fun hu=>k75 hu p11 p18)
   let p20:=fun hu=>k337 hu p19
   let p21:=nn (fun hu=>k666 p20 hu)
   let p22:=fun hu=>k165 p21 hu
   let p23:=nn (fun hu=>k669 hu p22)
   let p24:=fun hu=>k755 hu p6 p3 p0
   let p25:=fun hu=>k315 hu p7
   let p26:=nn (fun hu=>k733 p23 p24 p25 hu a4 a5)
   let p27:=fun hu=>k251 hu p26
   let p28:=nn (fun hu=>k9 a5 p27 hu)
   let p29:=fun hu=>k162 hu p28
   let p30:=nn (fun hu=>k417 p7 hu p1 a2 p29)
   let p31:=fun hu=>k218 hu p30
   let p32:=nn (fun hu=>k4 p31 a2 hu)
   let p33:=fun hu=>k195 p32 hu
   let p34:=nn (fun hu=>k14 hu a1 p33)
   let p35:=fun hu=>k172 p34 hu
   let p36:=fun hu=>k25 hu a3
   let p37:=fun hu=>k192 a3 hu
   let p38:=nn (fun hu=>k518 a0 hu p35 p36 p37)
   let p39:=fun hu=>k361 p34 hu
   let p40:=nn (fun hu=>k671 p39 hu)
   k177 p38 p40
  have k774:c 54 = 1 → c 5 ≠ 1 → c 49 ≠ 2 → c 24 ≠ 0 → c 9 ≠ 1 → c 2 ≠ 1 → c 12 = 0 → c 13 = 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k114 a6 hu
   let p1:=fun hu=>k281 a7 hu
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k122 a7 hu
   let p4:=fun hu=>k167 hu a0
   let p5:=fun hu=>k177 hu a0
   let p6:=nn (fun hu=>k91 hu p5 a2)
   let p7:=fun hu=>k259 hu p6
   let p8:=fun hu=>k234 a6 hu
   let p9:=fun hu=>k192 a7 hu
   let p10:=nn (fun hu=>k67 p8 hu p9)
   let p11:=fun hu=>k288 p10 hu
   let p12:=nn (fun hu=>k71 p7 p11 hu)
   let p13:=nn (fun hu=>k766 a4 hu a5 a6 p12 a3 a7 a8)
   let p14:=fun hu=>k528 hu p4 p13
   let p15:=fun hu=>k25 hu a7
   let p16:=fun hu=>k111 a6 hu
   let p17:=fun hu=>k174 hu p12
   let p18:=nn (fun hu=>k578 a0 p17 hu a5)
   let p19:=fun hu=>k39 p18 hu
   let p20:=fun hu=>k407 hu p16 a5 p19
   let p21:=nn (fun hu=>k9 a8 a1 hu)
   let p22:=fun hu=>k162 hu p21
   k674 p2 p3 p14 a1 a3 p15 p20 p22
  have k775:c 5 ≠ 1 → c 9 ≠ 1 → c 12 = 0 → c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k772 hu a2 a3 a4 a5
   let p1:=fun hu=>k773 hu a1 p0 a3 a4 a5
   let p2:=fun hu=>k768 hu a3 a4 a5
   let p3:=fun hu=>k122 a3 hu
   let p4:=nn (fun hu=>k58 p2 hu p3)
   let p5:=fun hu=>k277 hu p4
   let p6:=nn (fun hu=>k48 p1 p5 hu)
   let p7:=fun hu=>k352 p6 hu
   let p8:=fun hu=>k774 hu a0 p7 p1 a1 p0 a2 a3 a5
   let p9:=nn (fun hu=>k671 hu p8)
   let p10:=fun hu=>k166 hu p9
   let p11:=nn (fun hu=>k9 a5 a0 hu)
   let p12:=fun hu=>k252 p11 hu
   let p13:=nn (fun hu=>k629 p9 p12 p10 hu)
   let p14:=fun hu=>k157 p13 hu
   let p15:=nn (fun hu=>k99 p10 hu p14)
   let p16:=fun hu=>k224 hu p15
   let p17:=fun hu=>k114 a2 hu
   let p18:=fun hu=>k281 a3 hu
   let p19:=nn (fun hu=>k33 p17 hu p18)
   let p20:=fun hu=>k240 p19 hu
   let p21:=fun hu=>k262 hu p9
   let p22:=nn (fun hu=>k697 p20 p21 p10 p13 hu)
   let p23:=fun hu=>k152 hu p22
   let p24:=fun hu=>k162 hu p11
   let p25:=nn (fun hu=>k2 p23 hu p24)
   let p26:=fun hu=>k324 p25 hu
   let p27:=fun hu=>k361 hu p9
   let p28:=nn (fun hu=>k14 p27 a1 hu)
   let p29:=fun hu=>k195 hu p28
   let p30:=nn (fun hu=>k4 hu p0 p29)
   let p31:=fun hu=>k218 p30 hu
   let p32:=fun hu=>k257 p19 hu
   let p33:=fun hu=>k416 hu p31 p32 p18
   let p34:=nn (fun hu=>k54 hu p26 p33)
   let p35:=fun hu=>k533 hu p34 p12 p24
   let p36:=fun hu=>k192 a3 hu
   let p37:=fun hu=>k25 hu a3
   let p38:=fun hu=>k675 hu p7 p1 p17 p36 p37
   let p39:=fun hu=>k181 a2 hu
   let p40:=fun hu=>k372 p11 hu
   let p41:=nn (fun hu=>k85 p39 hu p40)
   let p42:=fun hu=>k199 p41 hu
   let p43:=fun hu=>k21 a2 hu
   let p44:=nn (fun hu=>k695 p16 p38 p37 p23 hu p39 p0 p42 p20 p17 p1 p3 p43)
   let p45:=fun hu=>k96 hu p44
   k547 a4 p16 p35 p12 p45
  have k776:c 5 = 1 → c 2 ≠ 1 → c 12 = 0 → c 13 = 2 → c 16 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k111 a2 hu
   let p1:=fun hu=>k251 a0 hu
   let p2:=nn (fun hu=>k30 hu p1 a4)
   let p3:=fun hu=>k270 p2 hu
   let p4:=fun hu=>k181 a2 hu
   let p5:=fun hu=>k371 a0 hu
   let p6:=nn (fun hu=>k85 p4 p5 hu)
   let p7:=fun hu=>k200 p6 hu
   let p8:=nn (fun hu=>k95 p3 hu p7)
   let p9:=fun hu=>k285 hu p8
   let p10:=fun hu=>k192 a3 hu
   let p11:=nn (fun hu=>k414 a2 p5 p10 hu)
   let p12:=fun hu=>k152 hu p11
   let p13:=fun hu=>k114 a2 hu
   let p14:=fun hu=>k281 a3 hu
   let p15:=nn (fun hu=>k33 p13 hu p14)
   let p16:=fun hu=>k240 p15 hu
   let p17:=nn (fun hu=>k462 p6 p12 a5 p13 p16 a1 hu)
   let p18:=fun hu=>k205 p17 hu
   k76 p0 p9 p18
  have k777:c 12 = 0 → c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k772 hu a0 a1 a2 a3
   let p1:=fun hu=>k760 hu a2 a3
   let p2:=fun hu=>k776 hu p0 a0 a1 p1 a3
   let p3:=nn (fun hu=>k775 p2 hu a0 a1 a2 a3)
   let p4:=fun hu=>k362 p3 hu
   let p5:=nn (fun hu=>k671 hu p4)
   let p6:=fun hu=>k166 hu p5
   let p7:=nn (fun hu=>k629 p5 p1 p6 hu)
   let p8:=fun hu=>k157 p7 hu
   let p9:=nn (fun hu=>k99 p6 hu p8)
   let p10:=fun hu=>k224 hu p9
   let p11:=nn (fun hu=>k582 p7 hu p6)
   let p12:=fun hu=>k357 hu p11
   let p13:=fun hu=>k98 hu p11
   let p14:=fun hu=>k481 hu p13 p12
   let p15:=fun hu=>k114 a0 hu
   let p16:=fun hu=>k192 a1 hu
   let p17:=fun hu=>k25 hu a1
   let p18:=fun hu=>k675 hu p12 p14 p15 p16 p17
   let p19:=fun hu=>k281 a1 hu
   let p20:=nn (fun hu=>k33 p15 hu p19)
   let p21:=fun hu=>k240 p20 hu
   let p22:=fun hu=>k262 hu p5
   let p23:=nn (fun hu=>k697 p21 p22 p6 p7 hu)
   let p24:=fun hu=>k152 hu p23
   let p25:=nn (fun hu=>k9 a3 p2 hu)
   let p26:=fun hu=>k162 hu p25
   let p27:=fun hu=>k764 p3 p26 hu p0 a0 p21 p1 a2
   let p28:=fun hu=>k181 a0 hu
   let p29:=fun hu=>k372 p25 hu
   let p30:=nn (fun hu=>k85 p28 hu p29)
   let p31:=fun hu=>k199 p30 hu
   let p32:=fun hu=>k122 a1 hu
   let p33:=fun hu=>k21 a0 hu
   k695 p10 p18 p17 p24 p27 p28 p0 p31 p21 p15 p14 p32 p33
  have k778:c 9 = 1 → c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k777 hu a1 a2 a3
   let p1:=fun hu=>k727 hu a3
   let p2:=fun hu=>k281 a1 hu
   let p3:=nn (fun hu=>k33 p1 hu p2)
   let p4:=fun hu=>k115 hu p3
   let p5:=nn (fun hu=>k19 p0 p4 hu)
   let p6:=nn (fun hu=>k736 p5 hu)
   let p7:=fun hu=>k362 a0 hu
   let p8:=nn (fun hu=>k671 hu p7)
   let p9:=fun hu=>k760 hu a2 a3
   let p10:=fun hu=>k166 hu p8
   let p11:=nn (fun hu=>k629 p8 p9 p10 hu)
   let p12:=nn (fun hu=>k582 p11 hu p10)
   let p13:=fun hu=>k357 hu p12
   let p14:=fun hu=>k98 hu p12
   let p15:=fun hu=>k481 hu p14 p13
   let p16:=fun hu=>k192 a1 hu
   let p17:=fun hu=>k25 hu a1
   let p18:=fun hu=>k675 hu p13 p15 p1 p16 p17
   let p19:=fun hu=>k157 p11 hu
   let p20:=nn (fun hu=>k99 p10 hu p19)
   let p21:=fun hu=>k224 hu p20
   let p22:=fun hu=>k240 p3 hu
   let p23:=fun hu=>k262 hu p8
   let p24:=nn (fun hu=>k697 p22 p23 p10 p11 hu)
   let p25:=fun hu=>k152 hu p24
   let p26:=fun hu=>k371 hu p6
   let p27:=nn (fun hu=>k9 a3 p26 hu)
   let p28:=fun hu=>k162 hu p27
   let p29:=nn (fun hu=>k2 p25 hu p28)
   let p30:=fun hu=>k194 hu a0
   let p31:=fun hu=>k16 a0 hu
   let p32:=fun hu=>k257 p3 hu
   let p33:=fun hu=>k122 a1 hu
   let p34:=nn (fun hu=>k762 hu p29 p30 p5 p18 p31 p15 p32 p2 p33 p17)
   let p35:=fun hu=>k96 hu p34
   let p36:=nn (fun hu=>k547 a2 p21 hu p9 p35)
   let p37:=fun hu=>k368 p36 hu
   let p38:=nn (fun hu=>k393 p6 p18 p37 hu p0 a3 p30)
   let p39:=fun hu=>k218 hu p38
   let p40:=nn (fun hu=>k686 a0 hu p39)
   let p41:=fun hu=>k208 hu p38
   let p42:=fun hu=>k113 p5 hu
   let p43:=nn (fun hu=>k76 p41 hu p42)
   k204 p40 p43
  have k779:c 13 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k777 hu a0 a1 a2
   let p1:=fun hu=>k727 hu a2
   let p2:=fun hu=>k281 a0 hu
   let p3:=nn (fun hu=>k33 p1 hu p2)
   let p4:=fun hu=>k115 hu p3
   let p5:=nn (fun hu=>k19 p0 p4 hu)
   let p6:=nn (fun hu=>k693 hu p5)
   let p7:=fun hu=>k152 hu p6
   let p8:=nn (fun hu=>k736 p5 hu)
   let p9:=fun hu=>k371 hu p8
   let p10:=nn (fun hu=>k9 a2 p9 hu)
   let p11:=fun hu=>k162 hu p10
   let p12:=nn (fun hu=>k2 p7 hu p11)
   let p13:=fun hu=>k185 p12 hu
   let p14:=fun hu=>k123 hu p6
   let p15:=fun hu=>k778 hu a0 a1 a2
   let p16:=nn (fun hu=>k14 p14 p15 hu)
   let p17:=fun hu=>k195 hu p16
   let p18:=nn (fun hu=>k4 hu p13 p17)
   let p19:=fun hu=>k218 p18 hu
   let p20:=fun hu=>k240 p3 hu
   let p21:=nn (fun hu=>k81 p19 p20 hu)
   let p22:=fun hu=>k768 hu a0 a1 a2
   let p23:=fun hu=>k122 a0 hu
   let p24:=nn (fun hu=>k58 p22 hu p23)
   let p25:=fun hu=>k142 p24 hu
   let p26:=fun hu=>k46 p6 hu
   let p27:=fun hu=>k761 hu p4
   let p28:=fun hu=>k648 hu p26 p27 p15
   let p29:=nn (fun hu=>k71 hu p25 p28)
   let p30:=fun hu=>k259 p29 hu
   let p31:=fun hu=>k773 hu p15 p13 a0 a1 a2
   let p32:=fun hu=>k277 hu p24
   let p33:=nn (fun hu=>k48 p31 p32 hu)
   let p34:=fun hu=>k352 p33 hu
   let p35:=nn (fun hu=>k91 p30 hu p34)
   let p36:=fun hu=>k177 p35 hu
   let p37:=nn (fun hu=>k671 hu p36)
   let p38:=fun hu=>k166 hu p37
   let p39:=fun hu=>k417 hu p19 p2 p13 p11
   let p40:=nn (fun hu=>k514 p31 hu p30 p25 p39 p5)
   let p41:=fun hu=>k300 p40 hu
   let p42:=nn (fun hu=>k99 p38 hu p41)
   let p43:=fun hu=>k224 hu p42
   let p44:=fun hu=>k324 p12 hu
   let p45:=fun hu=>k257 p3 hu
   let p46:=fun hu=>k416 hu p19 p45 p2
   let p47:=nn (fun hu=>k54 hu p44 p46)
   let p48:=fun hu=>k760 hu a1 a2
   let p49:=fun hu=>k533 hu p47 p48 p11
   let p50:=nn (fun hu=>k547 a1 p43 p49 p48 hu)
   let p51:=fun hu=>k284 hu p50
   let p52:=fun hu=>k531 hu p49 p48
   let p53:=nn (fun hu=>k50 hu p52 a1)
   let p54:=fun hu=>k108 hu p53
   let p55:=nn (fun hu=>k18 p54 p43 hu)
   let p56:=fun hu=>k171 p55 hu
   k407 p21 p51 p13 p56
  have k780:c 46 = 1 → c 9 ≠ 1 → c 2 ≠ 1 → c 12 ≠ 0 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k182 hu a0
   let p1:=nn (fun hu=>k19 a3 p0 hu)
   let p2:=nn (fun hu=>k693 hu p1)
   let p3:=fun hu=>k123 hu p2
   let p4:=nn (fun hu=>k14 p3 a1 hu)
   let p5:=fun hu=>k195 hu p4
   let p6:=nn (fun hu=>k4 hu a2 p5)
   let p7:=fun hu=>k218 p6 hu
   let p8:=fun hu=>k727 hu a5
   let p9:=fun hu=>k116 p1 hu
   let p10:=nn (fun hu=>k33 p8 hu p9)
   let p11:=fun hu=>k240 p10 hu
   let p12:=nn (fun hu=>k81 p7 p11 hu)
   let p13:=fun hu=>k761 hu p0
   let p14:=fun hu=>k236 p1 hu
   let p15:=nn (fun hu=>k67 p13 hu p14)
   let p16:=fun hu=>k288 p15 hu
   let p17:=fun hu=>k46 p2 hu
   let p18:=fun hu=>k648 hu p17 p13 a1
   let p19:=nn (fun hu=>k71 hu p16 p18)
   let p20:=fun hu=>k259 p19 hu
   let p21:=fun hu=>k371 hu a0
   let p22:=nn (fun hu=>k9 a5 p21 hu)
   let p23:=fun hu=>k162 hu p22
   let p24:=fun hu=>k417 hu p7 p9 a2 p23
   let p25:=fun hu=>k191 hu p15
   let p26:=fun hu=>k779 hu a4 a5
   let p27:=nn (fun hu=>k23 hu p25 p26)
   let p28:=fun hu=>k120 p27 hu
   let p29:=nn (fun hu=>k469 p24 p10 p28 hu)
   let p30:=nn (fun hu=>k600 p29 p28 p20 hu)
   let p31:=fun hu=>k357 hu p30
   let p32:=nn (fun hu=>k91 p20 hu p31)
   let p33:=fun hu=>k177 p32 hu
   let p34:=nn (fun hu=>k671 hu p33)
   let p35:=fun hu=>k166 hu p34
   let p36:=fun hu=>k300 p30 hu
   let p37:=nn (fun hu=>k99 p35 hu p36)
   let p38:=fun hu=>k224 hu p37
   let p39:=fun hu=>k152 hu p2
   let p40:=nn (fun hu=>k2 p39 hu p23)
   let p41:=fun hu=>k324 p40 hu
   let p42:=fun hu=>k257 p10 hu
   let p43:=fun hu=>k416 hu p7 p42 p9
   let p44:=nn (fun hu=>k54 hu p41 p43)
   let p45:=fun hu=>k760 hu a4 a5
   let p46:=fun hu=>k533 hu p44 p45 p23
   let p47:=nn (fun hu=>k547 a4 p38 p46 p45 hu)
   let p48:=fun hu=>k284 hu p47
   let p49:=fun hu=>k531 hu p46 p45
   let p50:=nn (fun hu=>k50 hu p49 a4)
   let p51:=fun hu=>k108 hu p50
   let p52:=nn (fun hu=>k18 p51 p38 hu)
   let p53:=fun hu=>k171 p52 hu
   k407 p12 p48 a2 p53
  have k781:c 54 = 0 → c 21 ≠ 0 → c 34 ≠ 2 → c 9 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k361 hu a0
   let p1:=nn (fun hu=>k14 p0 a3 hu)
   let p2:=fun hu=>k166 hu a0
   let p3:=nn (fun hu=>k629 a0 a4 p2 hu)
   let p4:=fun hu=>k692 hu a2 p3 p2
   let p5:=nn (fun hu=>k44 a1 p4 hu)
   k125 p1 p5
  have k782:c 53 = 2 → c 54 = 1 → c 34 = 0 → c 46 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k157 hu a0
   let p1:=fun hu=>k583 hu p0
   let p2:=nn (fun hu=>k50 hu p1 a4)
   let p3:=fun hu=>k347 hu p2
   let p4:=fun hu=>k760 hu a4 a5
   let p5:=nn (fun hu=>k30 p3 hu p4)
   let p6:=fun hu=>k727 hu a5
   let p7:=fun hu=>k485 hu p1 p4
   let p8:=fun hu=>k225 hu a0
   let p9:=nn (fun hu=>k632 hu p6 a2 a1 p7 p4 p8)
   let p10:=fun hu=>k200 p9 hu
   k430 p5 a5 a3 p10
  have k783:c 26 ≠ 1 → c 54 = 1 → c 34 = 0 → c 46 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k50 hu a0 a4)
   let p1:=fun hu=>k347 hu p0
   let p2:=fun hu=>k760 hu a4 a5
   let p3:=nn (fun hu=>k30 p1 hu p2)
   let p4:=nn (fun hu=>k430 p3 a5 a3 hu)
   let p5:=fun hu=>k328 hu a2
   let p6:=fun hu=>k693 p5 hu
   let p7:=nn (fun hu=>k761 a2 hu)
   let p8:=fun hu=>k112 p7 hu
   let p9:=nn (fun hu=>k477 p4 hu p6 p8)
   let p10:=fun hu=>k87 p9 hu
   let p11:=fun hu=>k727 hu a5
   let p12:=fun hu=>k292 hu p3
   let p13:=fun hu=>k275 hu p4
   k632 p10 p11 a2 a1 p12 p2 p13
  have k784:c 34 ≠ 2 → c 34 ≠ 1 → c 46 ≠ 1 → c 9 ≠ 1 → c 2 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k67 hu a1 a0)
   let p1:=fun hu=>k328 hu p0
   let p2:=fun hu=>k760 hu a5 a6
   let p3:=fun hu=>k781 hu p1 a0 a3 p2
   let p4:=nn (fun hu=>k671 p3 hu)
   let p5:=fun hu=>k167 hu p4
   let p6:=fun hu=>k782 hu p4 p0 a2 a5 a6
   let p7:=nn (fun hu=>k99 hu p5 p6)
   let p8:=nn (fun hu=>k783 hu p4 p0 a2 a5 a6)
   let p9:=fun hu=>k109 hu p8
   let p10:=nn (fun hu=>k689 p7 p9 hu)
   let p11:=fun hu=>k306 hu p10
   let p12:=nn (fun hu=>k4 p11 a4 hu)
   let p13:=fun hu=>k186 hu p12
   let p14:=nn (fun hu=>k531 p8 hu p2)
   let p15:=fun hu=>k368 p14 hu
   let p16:=fun hu=>k399 hu p13 p15 a6
   let p17:=fun hu=>k190 hu p0
   let p18:=fun hu=>k779 hu a5 a6
   let p19:=nn (fun hu=>k23 p17 hu p18)
   let p20:=fun hu=>k121 p19 hu
   let p21:=fun hu=>k282 p14 hu
   let p22:=nn (fun hu=>k669 p21 hu)
   let p23:=fun hu=>k401 hu p20 p18 p22
   let p24:=fun hu=>k395 hu p23 p14
   let p25:=fun hu=>k528 p14 p5 hu
   k406 p16 p23 p24 a0 p14 a4 p13 p1 p25
  have k785:c 10 = 1 → c 53 ≠ 1 → c 34 = 2 → c 9 ≠ 1 → c 2 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k485 a0 hu a5)
   let p1:=nn (fun hu=>k583 p0 hu)
   let p2:=fun hu=>k157 p1 hu
   let p3:=nn (fun hu=>k99 hu a1 p2)
   let p4:=fun hu=>k109 hu p0
   let p5:=nn (fun hu=>k689 p3 p4 hu)
   let p6:=fun hu=>k306 hu p5
   let p7:=nn (fun hu=>k4 p6 a4 hu)
   let p8:=fun hu=>k195 p7 hu
   let p9:=nn (fun hu=>k14 hu a3 p8)
   let p10:=fun hu=>k186 hu p7
   let p11:=nn (fun hu=>k402 a2 a0 a4 p10 hu p8)
   k123 p9 p11
  have k786:c 54 = 1 → c 34 = 2 → c 41 ≠ 1 → c 46 ≠ 1 → c 9 ≠ 1 → c 2 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k236 hu a1
   let p1:=fun hu=>k167 hu a0
   let p2:=fun hu=>k760 hu a6 a7
   let p3:=fun hu=>k785 hu p1 a1 a4 a5 p2
   let p4:=fun hu=>k418 hu p3 a6
   let p5:=nn (fun hu=>k30 p4 hu p2)
   let p6:=nn (fun hu=>k430 p5 a7 a3 hu)
   let p7:=fun hu=>k96 hu p6
   let p8:=fun hu=>k275 hu p6
   let p9:=fun hu=>k636 hu p7 a2 p8
   let p10:=fun hu=>k263 hu a0
   let p11:=nn (fun hu=>k37 p9 p10 hu)
   let p12:=fun hu=>k308 hu p11
   let p13:=fun hu=>k330 hu a1
   let p14:=fun hu=>k727 hu a7
   k605 p0 p12 p13 p14 a7 p7 a2 p9 p3 p2
  have k787:c 9 ≠ 1 → c 2 ≠ 1 → c 12 ≠ 0 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k727 hu a4
   let p1:=fun hu=>k780 hu a0 a1 a2 a3 a4
   let p2:=fun hu=>k736 hu p1
   let p3:=nn (fun hu=>k19 a2 hu p2)
   let p4:=fun hu=>k115 p3 hu
   let p5:=nn (fun hu=>k33 p0 p4 hu)
   let p6:=fun hu=>k235 p3 hu
   let p7:=nn (fun hu=>k784 hu p6 p1 a0 a1 a3 a4)
   let p8:=fun hu=>k112 p3 hu
   let p9:=fun hu=>k786 hu p7 p8 p1 a0 a1 a3 a4
   let p10:=nn (fun hu=>k671 hu p9)
   let p11:=fun hu=>k166 hu p10
   let p12:=fun hu=>k760 hu a3 a4
   let p13:=nn (fun hu=>k629 p10 p12 p11 hu)
   let p14:=fun hu=>k157 p13 hu
   let p15:=nn (fun hu=>k99 p11 hu p14)
   let p16:=nn (fun hu=>k582 p13 hu p11)
   let p17:=fun hu=>k98 hu p16
   let p18:=nn (fun hu=>k688 p15 p17 a0 hu)
   let p19:=fun hu=>k72 p18 hu
   let p20:=fun hu=>k357 hu p16
   let p21:=fun hu=>k481 hu p17 p20
   let p22:=fun hu=>k421 hu p19 p21 p20
   let p23:=fun hu=>k68 hu p7
   let p24:=fun hu=>k487 hu p22 p19 p23
   let p25:=fun hu=>k682 hu p22 p24 p0 p21
   let p26:=fun hu=>k361 hu p10
   let p27:=nn (fun hu=>k14 p26 a0 hu)
   let p28:=fun hu=>k195 hu p27
   let p29:=nn (fun hu=>k4 hu a1 p28)
   let p30:=fun hu=>k218 p29 hu
   let p31:=nn (fun hu=>k735 p5 p25 p30 p28 hu)
   let p32:=fun hu=>k153 p31 hu
   let p33:=fun hu=>k330 hu p7
   let p34:=nn (fun hu=>k44 hu p32 p33)
   let p35:=fun hu=>k146 p34 hu
   let p36:=fun hu=>k161 p31 hu
   let p37:=nn (fun hu=>k9 a4 p36 hu)
   let p38:=fun hu=>k372 p37 hu
   k85 p35 p1 p38
  have k788:c 34 = 2 → c 52 = 2 → c 9 = 1 → c 2 ≠ 1 → c 12 ≠ 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k727 hu a5
   let p1:=fun hu=>k236 hu a0
   let p2:=nn (fun hu=>k19 a4 hu p1)
   let p3:=fun hu=>k115 p2 hu
   let p4:=nn (fun hu=>k33 p0 p3 hu)
   let p5:=fun hu=>k173 a2 hu
   let p6:=fun hu=>k68 hu a0
   let p7:=fun hu=>k739 a1 p5 p6 hu p0
   let p8:=fun hu=>k112 p2 hu
   let p9:=fun hu=>k98 hu a1
   let p10:=fun hu=>k357 hu a1
   let p11:=fun hu=>k481 hu p9 p10
   let p12:=fun hu=>k421 hu p5 p11 p10
   let p13:=fun hu=>k16 a2 hu
   let p14:=nn (fun hu=>k394 a0 p5 hu p13)
   let p15:=fun hu=>k152 hu p14
   let p16:=fun hu=>k146 p14 hu
   let p17:=fun hu=>k477 hu p16 p1 p8
   let p18:=nn (fun hu=>k679 p12 p15 p16 p17 p5 hu p11 a0 a3)
   let p19:=fun hu=>k205 p18 hu
   let p20:=nn (fun hu=>k76 hu p8 p19)
   let p21:=fun hu=>k208 p20 hu
   let p22:=fun hu=>k308 hu p18
   let p23:=fun hu=>k182 p2 hu
   let p24:=nn (fun hu=>k85 p16 p23 hu)
   let p25:=fun hu=>k372 hu p24
   let p26:=nn (fun hu=>k9 a5 hu p25)
   let p27:=fun hu=>k161 hu p26
   k735 p4 p7 p21 p22 p27
  have k789:c 46 ≠ 1 → c 34 ≠ 2 → c 7 = 2 → c 19 ≠ 0 → c 53 ≠ 0 → c 21 ≠ 1 → c 12 ≠ 0 → c 16 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k157 a2 hu
   let p1:=nn (fun hu=>k99 a4 hu p0)
   let p2:=fun hu=>k224 hu p1
   let p3:=fun hu=>k736 hu a0
   let p4:=nn (fun hu=>k19 a6 hu p3)
   let p5:=fun hu=>k235 p4 hu
   let p6:=nn (fun hu=>k67 hu p5 a1)
   let p7:=fun hu=>k328 hu p6
   let p8:=nn (fun hu=>k697 hu a3 a4 a2 p7)
   let p9:=fun hu=>k82 hu p8
   let p10:=fun hu=>k690 hu a1 a7 a3 a6 p9 p7
   let p11:=nn (fun hu=>k44 p7 a5 hu)
   let p12:=fun hu=>k148 p11 hu
   let p13:=nn (fun hu=>k85 hu a0 p12)
   let p14:=fun hu=>k198 p13 hu
   k547 a8 p2 p10 a7 p14
  have k790:c 2 ≠ 1 → c 12 ≠ 0 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k787 hu a0 a1 a2 a3)
   let p1:=fun hu=>k362 p0 hu
   let p2:=nn (fun hu=>k671 hu p1)
   let p3:=fun hu=>k760 hu a2 a3
   let p4:=fun hu=>k166 hu p2
   let p5:=nn (fun hu=>k629 p2 p3 p4 hu)
   let p6:=nn (fun hu=>k582 p5 hu p4)
   let p7:=fun hu=>k788 hu p6 p0 a0 a1 a3
   let p8:=fun hu=>k262 hu p2
   let p9:=fun hu=>k124 p0 hu
   let p10:=nn (fun hu=>k789 hu p7 p5 p8 p4 p9 a1 p3 a2)
   let p11:=fun hu=>k357 hu p6
   let p12:=fun hu=>k98 hu p6
   let p13:=fun hu=>k481 hu p12 p11
   let p14:=fun hu=>k727 hu a3
   let p15:=fun hu=>k182 hu p10
   let p16:=fun hu=>k676 hu p11 p13 p7 p14 p15
   let p17:=fun hu=>k157 p5 hu
   let p18:=nn (fun hu=>k99 p4 hu p17)
   let p19:=fun hu=>k224 hu p18
   let p20:=nn (fun hu=>k19 a1 p15 hu)
   let p21:=nn (fun hu=>k693 hu p20)
   let p22:=fun hu=>k152 hu p21
   let p23:=fun hu=>k371 hu p10
   let p24:=nn (fun hu=>k9 a3 p23 hu)
   let p25:=fun hu=>k162 hu p24
   let p26:=nn (fun hu=>k2 p22 hu p25)
   let p27:=fun hu=>k16 p0 hu
   let p28:=fun hu=>k173 p0 hu
   let p29:=fun hu=>k421 hu p28 p13 p11
   let p30:=fun hu=>k761 hu p15
   let p31:=nn (fun hu=>k67 p30 hu p7)
   let p32:=fun hu=>k191 hu p31
   let p33:=fun hu=>k682 hu p29 p32 p14 p13
   let p34:=fun hu=>k116 p20 hu
   let p35:=nn (fun hu=>k762 hu p26 a0 p20 p16 p27 p13 p33 p34 p29 p32)
   let p36:=fun hu=>k96 hu p35
   let p37:=nn (fun hu=>k547 a2 p19 hu p3 p36)
   let p38:=fun hu=>k368 p37 hu
   let p39:=nn (fun hu=>k393 p10 p16 p38 hu a1 a3 a0)
   let p40:=fun hu=>k218 hu p39
   let p41:=nn (fun hu=>k686 p0 hu p40)
   let p42:=fun hu=>k208 hu p39
   let p43:=fun hu=>k113 p20 hu
   let p44:=nn (fun hu=>k76 p42 hu p43)
   k204 p41 p44
  have k791:c 46 = 1 → c 1 ≠ 1 → c 12 ≠ 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k371 hu a0
   let p1:=nn (fun hu=>k9 a3 p0 hu)
   let p2:=fun hu=>k162 hu p1
   let p3:=nn (fun hu=>k2 hu a1 p2)
   let p4:=fun hu=>k182 hu a0
   let p5:=nn (fun hu=>k19 a2 p4 hu)
   let p6:=nn (fun hu=>k693 hu p5)
   k152 p3 p6
  have k792:c 34 ≠ 2 → c 12 ≠ 0 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k727 hu a3
   let p1:=nn (fun hu=>k790 hu a1 a2 a3)
   let p2:=fun hu=>k185 hu p1
   let p3:=fun hu=>k791 hu p2 a1 a3
   let p4:=fun hu=>k736 hu p3
   let p5:=nn (fun hu=>k19 a1 hu p4)
   let p6:=fun hu=>k115 p5 hu
   let p7:=nn (fun hu=>k33 p0 p6 hu)
   let p8:=fun hu=>k258 p7 hu
   let p9:=fun hu=>k219 p1 hu
   let p10:=fun hu=>k241 p7 hu
   let p11:=nn (fun hu=>k81 hu p9 p10)
   let p12:=fun hu=>k149 hu p11
   let p13:=fun hu=>k112 p5 hu
   let p14:=nn (fun hu=>k562 p1 p0 p13 hu p4)
   let p15:=fun hu=>k262 p14 hu
   let p16:=nn (fun hu=>k671 p15 hu)
   let p17:=fun hu=>k235 p5 hu
   let p18:=nn (fun hu=>k67 hu p17 a0)
   let p19:=nn (fun hu=>k783 hu p16 p18 p3 a2 a3)
   let p20:=fun hu=>k348 hu p19
   let p21:=fun hu=>k733 hu p8 p12 p20 a2 a3
   let p22:=nn (fun hu=>k669 p21 hu)
   let p23:=fun hu=>k328 hu p18
   let p24:=nn (fun hu=>k413 p7 hu p3 a0 p23)
   let p25:=fun hu=>k121 p24 hu
   let p26:=fun hu=>k779 hu a2 a3
   let p27:=fun hu=>k432 hu p10 p12 p25 p26
   let p28:=nn (fun hu=>k437 hu p20 p27 a3 a2)
   let p29:=fun hu=>k368 p28 hu
   let p30:=nn (fun hu=>k41 hu p29 p27)
   let p31:=fun hu=>k137 hu p30
   k434 p22 p0 p31 p25 p26
  have k793:c 20 = 2 → c 40 ≠ 0 → c 37 ≠ 2 → c 14 ≠ 2 → c 28 ≠ 0 → c 49 ≠ 1 → c 32 ≠ 2 → c 45 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k432 a0 a7 a4 hu a8)
   let p1:=fun hu=>k118 hu p0
   let p2:=fun hu=>k59 hu p0
   let p3:=fun hu=>k142 p0 hu
   let p4:=nn (fun hu=>k71 hu p3 a2)
   let p5:=fun hu=>k259 p4 hu
   let p6:=nn (fun hu=>k91 p5 a5 hu)
   let p7:=fun hu=>k357 p6 hu
   let p8:=fun hu=>k600 hu p2 p5 p7
   let p9:=nn (fun hu=>k53 hu p1 p8)
   let p10:=fun hu=>k248 hu p9
   let p11:=fun hu=>k255 a0 hu
   let p12:=nn (fun hu=>k54 a4 hu p11)
   let p13:=fun hu=>k316 p12 hu
   let p14:=nn (fun hu=>k62 hu p13 a6)
   let p15:=fun hu=>k303 hu p14
   let p16:=nn (fun hu=>k26 p15 hu a3)
   let p17:=fun hu=>k378 p16 hu
   let p18:=nn (fun hu=>k75 a1 p17 hu)
   let p19:=fun hu=>k310 hu p18
   k668 p10 p19
  have k794:c 12 ≠ 0 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k790 hu a0 a1 a2)
   let p1:=fun hu=>k185 hu p0
   let p2:=fun hu=>k791 hu p1 a0 a2
   let p3:=fun hu=>k727 hu a2
   let p4:=nn (fun hu=>k792 hu a0 a1 a2)
   let p5:=fun hu=>k236 hu p4
   let p6:=nn (fun hu=>k19 a0 hu p5)
   let p7:=fun hu=>k112 p6 hu
   let p8:=nn (fun hu=>k562 p0 p3 p7 hu p5)
   let p9:=fun hu=>k203 p8 hu
   let p10:=nn (fun hu=>k76 p9 p7 hu)
   let p11:=fun hu=>k286 p10 hu
   let p12:=fun hu=>k430 hu a2 p2 p11
   let p13:=fun hu=>k760 hu a1 a2
   let p14:=nn (fun hu=>k30 hu p12 p13)
   let p15:=nn (fun hu=>k418 p14 hu a1)
   let p16:=fun hu=>k368 p15 hu
   let p17:=fun hu=>k115 p6 hu
   let p18:=nn (fun hu=>k33 p3 p17 hu)
   let p19:=fun hu=>k258 p18 hu
   let p20:=fun hu=>k219 p0 hu
   let p21:=fun hu=>k241 p18 hu
   let p22:=nn (fun hu=>k81 hu p20 p21)
   let p23:=fun hu=>k149 hu p22
   let p24:=fun hu=>k733 hu p19 p23 p12 a1 a2
   let p25:=nn (fun hu=>k669 p24 hu)
   let p26:=fun hu=>k165 hu p25
   let p27:=nn (fun hu=>k666 hu p26)
   let p28:=fun hu=>k337 p27 hu
   let p29:=fun hu=>k289 p4 hu
   let p30:=fun hu=>k302 hu p25
   let p31:=fun hu=>k262 p8 hu
   let p32:=nn (fun hu=>k671 p31 hu)
   let p33:=fun hu=>k177 hu p32
   let p34:=fun hu=>k779 hu a1 a2
   let p35:=fun hu=>k793 hu p28 p29 p30 p23 p33 p19 p21 p34
   let p36:=nn (fun hu=>k41 hu p16 p35)
   let p37:=fun hu=>k137 hu p36
   let p38:=nn (fun hu=>k26 p37 hu p30)
   let p39:=fun hu=>k304 p38 hu
   let p40:=nn (fun hu=>k62 hu p39 p19)
   let p41:=fun hu=>k378 p38 hu
   let p42:=nn (fun hu=>k75 p28 p41 hu)
   let p43:=fun hu=>k310 hu p42
   let p44:=nn (fun hu=>k668 hu p43)
   let p45:=fun hu=>k248 p44 hu
   let p46:=fun hu=>k189 p42 hu
   let p47:=fun hu=>k68 hu p4
   let p48:=nn (fun hu=>k434 p25 p3 p37 hu p34)
   let p49:=fun hu=>k142 p48 hu
   let p50:=nn (fun hu=>k71 hu p49 p29)
   let p51:=fun hu=>k259 p50 hu
   let p52:=nn (fun hu=>k91 p51 p33 hu)
   let p53:=fun hu=>k357 p52 hu
   k612 p40 p45 p46 p25 p47 p51 p53
  have k795:c 31 = 2 → c 14 ≠ 0 → c 49 ≠ 1 → c 37 ≠ 2 → c 13 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k165 hu a0
   let p1:=nn (fun hu=>k666 hu p0)
   let p2:=fun hu=>k337 p1 hu
   let p3:=fun hu=>k302 hu a0
   let p4:=nn (fun hu=>k26 a1 hu p3)
   let p5:=fun hu=>k378 p4 hu
   let p6:=nn (fun hu=>k75 p2 p5 hu)
   let p7:=fun hu=>k310 hu p6
   let p8:=nn (fun hu=>k668 hu p7)
   let p9:=fun hu=>k248 p8 hu
   let p10:=nn (fun hu=>k434 a0 a5 a1 hu a4)
   let p11:=fun hu=>k118 hu p10
   let p12:=fun hu=>k59 hu p10
   let p13:=fun hu=>k142 p10 hu
   let p14:=nn (fun hu=>k71 hu p13 a3)
   let p15:=fun hu=>k259 p14 hu
   let p16:=nn (fun hu=>k91 p15 a2 hu)
   let p17:=fun hu=>k357 p16 hu
   let p18:=fun hu=>k600 hu p12 p15 p17
   k53 p9 p11 p18
  have k796:c 20 = 0 → c 54 = 1 → c 34 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k794 hu a3 a4)
   let p1:=fun hu=>k20 p0 hu
   let p2:=fun hu=>k330 hu a2
   let p3:=fun hu=>k137 hu a0
   let p4:=fun hu=>k177 hu a1
   let p5:=fun hu=>k289 a2 hu
   let p6:=fun hu=>k192 hu a2
   let p7:=fun hu=>k727 hu a4
   let p8:=fun hu=>k795 hu p3 p4 p5 p6 p7
   let p9:=nn (fun hu=>k669 hu p8)
   let p10:=fun hu=>k282 hu p9
   let p11:=fun hu=>k367 hu a0
   let p12:=nn (fun hu=>k435 p10 p11 hu a3)
   let p13:=fun hu=>k251 hu p12
   let p14:=nn (fun hu=>k9 a4 p13 hu)
   let p15:=fun hu=>k372 p14 hu
   let p16:=nn (fun hu=>k619 hu p1 p2 p15)
   let p17:=fun hu=>k152 hu p16
   let p18:=fun hu=>k162 hu p14
   let p19:=nn (fun hu=>k2 p17 hu p18)
   let p20:=fun hu=>k185 p19 hu
   let p21:=fun hu=>k123 hu p16
   let p22:=fun hu=>k362 hu a1
   let p23:=nn (fun hu=>k14 p21 p22 hu)
   let p24:=fun hu=>k195 hu p23
   let p25:=nn (fun hu=>k4 hu p20 p24)
   let p26:=fun hu=>k218 p25 hu
   let p27:=fun hu=>k253 a0 hu
   let p28:=fun hu=>k392 hu p27 p18 p20
   let p29:=nn (fun hu=>k81 p26 hu p28)
   let p30:=fun hu=>k181 p0 hu
   let p31:=fun hu=>k111 p0 hu
   let p32:=fun hu=>k236 hu a2
   let p33:=fun hu=>k263 hu a1
   let p34:=fun hu=>k760 hu a3 a4
   let p35:=fun hu=>k306 p25 hu
   let p36:=nn (fun hu=>k37 p35 p33 hu)
   let p37:=fun hu=>k171 hu p36
   k653 p29 p30 p31 p2 p32 a4 p22 p33 p34 p37
  have k797:c 20 = 2 → c 54 = 1 → c 34 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k727 hu a4
   let p1:=fun hu=>k366 hu a0
   let p2:=nn (fun hu=>k9 a4 hu p1)
   let p3:=fun hu=>k251 p2 hu
   let p4:=fun hu=>k760 hu a3 a4
   let p5:=nn (fun hu=>k30 hu p3 p4)
   let p6:=nn (fun hu=>k418 p5 hu a3)
   let p7:=fun hu=>k282 p6 hu
   let p8:=nn (fun hu=>k669 p7 hu)
   let p9:=fun hu=>k177 hu a1
   let p10:=fun hu=>k289 a2 hu
   let p11:=fun hu=>k192 hu a2
   let p12:=nn (fun hu=>k795 p8 hu p9 p10 p11 p0)
   let p13:=fun hu=>k377 p12 hu
   let p14:=fun hu=>k139 hu a0
   let p15:=fun hu=>k167 hu a1
   let p16:=fun hu=>k362 hu a1
   let p17:=nn (fun hu=>k785 p6 p15 a2 p16 hu p4)
   let p18:=fun hu=>k219 p17 hu
   let p19:=nn (fun hu=>k794 hu a3 a4)
   let p20:=fun hu=>k111 p19 hu
   let p21:=fun hu=>k270 p5 hu
   let p22:=fun hu=>k181 p19 hu
   let p23:=fun hu=>k371 p2 hu
   let p24:=nn (fun hu=>k85 p22 p23 hu)
   let p25:=fun hu=>k200 p24 hu
   let p26:=nn (fun hu=>k95 p21 hu p25)
   let p27:=fun hu=>k285 hu p26
   let p28:=nn (fun hu=>k76 p20 p27 hu)
   let p29:=fun hu=>k210 p28 hu
   let p30:=nn (fun hu=>k81 hu p18 p29)
   let p31:=fun hu=>k149 hu p30
   let p32:=nn (fun hu=>k793 a0 p13 p10 p14 p31 p9 hu p29 p11)
   let p33:=fun hu=>k258 hu p32
   let p34:=nn (fun hu=>k33 p0 hu p33)
   let p35:=fun hu=>k303 p12 hu
   let p36:=fun hu=>k687 hu p34 p35
   let p37:=nn (fun hu=>k432 a0 p29 p31 hu p11)
   let p38:=fun hu=>k277 hu p37
   let p39:=nn (fun hu=>k48 p36 p38 hu)
   let p40:=fun hu=>k142 p37 hu
   let p41:=nn (fun hu=>k71 hu p40 p10)
   let p42:=fun hu=>k259 p41 hu
   let p43:=nn (fun hu=>k91 p42 p9 hu)
   k352 p39 p43
  have k798:c 54 = 1 → c 34 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k794 hu a2 a3)
   let p1:=fun hu=>k20 p0 hu
   let p2:=fun hu=>k727 hu a3
   let p3:=fun hu=>k68 hu a1
   let p4:=fun hu=>k796 hu a0 a1 a2 a3
   let p5:=fun hu=>k797 hu a0 a1 a2 a3
   let p6:=nn (fun hu=>k41 p4 hu p5)
   let p7:=fun hu=>k368 hu p6
   let p8:=fun hu=>k760 hu a2 a3
   let p9:=fun hu=>k330 hu a1
   let p10:=fun hu=>k365 hu p6
   let p11:=nn (fun hu=>k9 a3 p10 hu)
   let p12:=fun hu=>k372 p11 hu
   let p13:=nn (fun hu=>k619 hu p1 p9 p12)
   let p14:=fun hu=>k152 hu p13
   let p15:=fun hu=>k254 p6 hu
   let p16:=fun hu=>k550 hu a3 p15 p7 p8
   let p17:=nn (fun hu=>k2 p14 hu p16)
   let p18:=fun hu=>k185 p17 hu
   let p19:=fun hu=>k123 hu p13
   let p20:=fun hu=>k362 hu a0
   let p21:=nn (fun hu=>k14 p19 p20 hu)
   let p22:=fun hu=>k195 hu p21
   let p23:=nn (fun hu=>k4 hu p18 p22)
   let p24:=fun hu=>k306 p23 hu
   let p25:=fun hu=>k263 hu a0
   let p26:=nn (fun hu=>k37 p24 p25 hu)
   let p27:=fun hu=>k171 hu p26
   let p28:=fun hu=>k657 hu a3 p1 p2 p3 a0 p7 p8 p27
   let p29:=fun hu=>k289 a1 hu
   let p30:=nn (fun hu=>k71 hu p28 p29)
   let p31:=fun hu=>k259 p30 hu
   let p32:=fun hu=>k177 hu a0
   let p33:=nn (fun hu=>k658 a1 p28 a3 p1 p2 a0 p7 p8 p27 hu)
   let p34:=fun hu=>k357 hu p33
   k91 p31 p32 p34
  have k799:c 20 ≠ 2 → c 20 ≠ 0 → c 34 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k798 hu a2 a3 a4
   let p1:=nn (fun hu=>k671 hu p0)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k760 hu a3 a4
   let p4:=fun hu=>k166 hu p1
   let p5:=nn (fun hu=>k629 p1 p3 p4 hu)
   let p6:=nn (fun hu=>k582 p5 hu p4)
   let p7:=fun hu=>k357 hu p6
   let p8:=nn (fun hu=>k91 p2 hu p7)
   let p9:=fun hu=>k260 hu p8
   let p10:=fun hu=>k98 hu p6
   let p11:=fun hu=>k481 hu p10 p7
   let p12:=fun hu=>k421 hu p9 p11 p7
   let p13:=nn (fun hu=>k794 hu a3 a4)
   let p14:=fun hu=>k20 p13 hu
   let p15:=fun hu=>k330 hu a2
   let p16:=nn (fun hu=>k41 a1 hu a0)
   let p17:=fun hu=>k365 hu p16
   let p18:=nn (fun hu=>k9 a4 p17 hu)
   let p19:=fun hu=>k372 p18 hu
   let p20:=nn (fun hu=>k619 hu p14 p15 p19)
   let p21:=fun hu=>k152 hu p20
   let p22:=fun hu=>k181 p13 hu
   let p23:=fun hu=>k157 p5 hu
   let p24:=nn (fun hu=>k99 p4 hu p23)
   let p25:=fun hu=>k224 hu p24
   let p26:=fun hu=>k368 hu p16
   let p27:=nn (fun hu=>k547 a3 p25 p26 p3 hu)
   let p28:=fun hu=>k96 p27 hu
   let p29:=nn (fun hu=>k437 p26 hu a0 a4 a3)
   let p30:=fun hu=>k348 p29 hu
   let p31:=nn (fun hu=>k50 hu p30 a3)
   let p32:=fun hu=>k108 hu p31
   let p33:=nn (fun hu=>k18 p32 p25 hu)
   let p34:=fun hu=>k171 p33 hu
   let p35:=fun hu=>k162 hu p18
   let p36:=nn (fun hu=>k2 p21 hu p35)
   let p37:=fun hu=>k185 p36 hu
   k679 p12 p21 p22 p28 p9 p34 p11 a2 p37
  have k800:c 19 ≠ 2 → c 2 ≠ 1 → c 34 = 2 → c 24 ≠ 0 → c 51 ≠ 2 → c 30 ≠ 2 → c 37 ≠ 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k679 a5 hu a7 a4 a6 a0 a3 a2 a1)
   let p1:=fun hu=>k184 p0 hu
   let p2:=nn (fun hu=>k4 p1 a1 hu)
   let p3:=fun hu=>k152 p0 hu
   let p4:=nn (fun hu=>k394 a2 a6 p3 hu)
   k195 p2 p4
  have k801:c 5 = 1 → c 30 ≠ 2 → c 37 ≠ 1 → c 24 ≠ 0 → c 19 ≠ 0 → c 34 = 2 → c 46 ≠ 0 → c 41 ≠ 0 → c 12 ≠ 2 → c 16 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k30 hu p0 a9)
   let p2:=fun hu=>k270 p1 hu
   let p3:=fun hu=>k371 a0 hu
   let p4:=nn (fun hu=>k85 a6 p3 hu)
   let p5:=fun hu=>k200 p4 hu
   let p6:=nn (fun hu=>k95 p2 hu p5)
   let p7:=fun hu=>k285 hu p6
   let p8:=fun hu=>k562 hu a10 p7 a4 a8
   let p9:=nn (fun hu=>k800 hu p8 a5 a3 p5 a1 a2 a6)
   let p10:=nn (fun hu=>k76 a7 p7 hu)
   k205 p9 p10
  have k802:c 34 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k794 hu a1 a2)
   let p1:=fun hu=>k181 p0 hu
   let p2:=fun hu=>k798 hu a0 a1 a2
   let p3:=nn (fun hu=>k671 hu p2)
   let p4:=fun hu=>k176 hu p3
   let p5:=fun hu=>k760 hu a1 a2
   let p6:=fun hu=>k166 hu p3
   let p7:=nn (fun hu=>k629 p3 p5 p6 hu)
   let p8:=nn (fun hu=>k582 p7 hu p6)
   let p9:=fun hu=>k357 hu p8
   let p10:=nn (fun hu=>k91 p4 hu p9)
   let p11:=fun hu=>k260 hu p10
   let p12:=fun hu=>k98 hu p8
   let p13:=fun hu=>k481 hu p12 p9
   let p14:=fun hu=>k421 hu p11 p13 p9
   let p15:=fun hu=>k262 hu p3
   let p16:=fun hu=>k111 p0 hu
   let p17:=fun hu=>k236 hu a0
   let p18:=fun hu=>k727 hu a2
   let p19:=fun hu=>k801 hu p14 p11 p13 p15 a0 p1 p16 p17 p5 p18
   let p20:=nn (fun hu=>k9 a2 p19 hu)
   let p21:=fun hu=>k372 p20 hu
   let p22:=nn (fun hu=>k85 p1 hu p21)
   let p23:=fun hu=>k366 p20 hu
   let p24:=nn (fun hu=>k799 p23 hu a0 a1 a2)
   let p25:=fun hu=>k367 hu p24
   let p26:=fun hu=>k137 hu p24
   let p27:=nn (fun hu=>k575 a0 p14 p11 hu)
   let p28:=fun hu=>k120 p27 hu
   let p29:=nn (fun hu=>k58 p28 hu p14)
   let p30:=nn (fun hu=>k672 p29 hu p13)
   let p31:=fun hu=>k338 p27 hu
   let p32:=nn (fun hu=>k422 p30 hu p31)
   let p33:=fun hu=>k379 hu p32
   let p34:=nn (fun hu=>k26 p26 hu p33)
   let p35:=fun hu=>k301 p34 hu
   let p36:=nn (fun hu=>k669 p35 hu)
   let p37:=fun hu=>k283 hu p36
   let p38:=nn (fun hu=>k17 p25 hu p37)
   let p39:=fun hu=>k292 p38 hu
   let p40:=nn (fun hu=>k410 p22 a2 p39 hu)
   let p41:=nn (fun hu=>k477 p40 p1 p17 hu)
   let p42:=fun hu=>k209 p41 hu
   let p43:=fun hu=>k253 p24 hu
   let p44:=fun hu=>k162 hu p20
   let p45:=fun hu=>k20 p0 hu
   let p46:=fun hu=>k330 hu a0
   let p47:=nn (fun hu=>k619 hu p45 p46 p21)
   let p48:=fun hu=>k152 hu p47
   let p49:=nn (fun hu=>k2 p48 hu p44)
   let p50:=fun hu=>k185 p49 hu
   let p51:=fun hu=>k392 hu p43 p44 p50
   let p52:=nn (fun hu=>k81 hu p42 p51)
   let p53:=fun hu=>k218 hu p52
   let p54:=fun hu=>k361 hu p3
   let p55:=fun hu=>k157 p7 hu
   let p56:=nn (fun hu=>k99 p6 hu p55)
   let p57:=fun hu=>k224 hu p56
   let p58:=fun hu=>k696 p44 p57 hu p1 p50 p40 p5 p42 a1 p17
   let p59:=nn (fun hu=>k14 p54 p58 hu)
   let p60:=fun hu=>k195 hu p59
   k4 p53 p50 p60
  have k803:c 49 = 1 → c 24 ≠ 0 → c 1 ≠ 2 → c 45 ≠ 1 → c 19 ≠ 1 → c 51 ≠ 0 → c 2 ≠ 1 → c 16 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k177 a0 hu
   let p1:=nn (fun hu=>k671 hu p0)
   let p2:=fun hu=>k166 hu p1
   let p3:=nn (fun hu=>k513 a0 a1 hu)
   let p4:=fun hu=>k300 p3 hu
   let p5:=nn (fun hu=>k99 p2 hu p4)
   let p6:=fun hu=>k224 hu p5
   let p7:=nn (fun hu=>k547 a8 p6 hu a7 a5)
   let p8:=fun hu=>k533 p7 hu a7 a2
   let p9:=fun hu=>k262 hu p1
   let p10:=nn (fun hu=>k577 p3 hu p2)
   let p11:=nn (fun hu=>k697 a3 p9 p2 p10 hu)
   let p12:=fun hu=>k152 hu p11
   let p13:=nn (fun hu=>k2 p12 hu a2)
   let p14:=fun hu=>k324 p13 hu
   let p15:=nn (fun hu=>k54 p8 p14 hu)
   let p16:=nn (fun hu=>k37 p9 a4 hu)
   let p17:=fun hu=>k308 hu p16
   let p18:=nn (fun hu=>k4 hu a6 p17)
   let p19:=fun hu=>k218 p18 hu
   let p20:=nn (fun hu=>k81 p19 a3 hu)
   k151 p15 p20
  have k804:c 30 ≠ 2 → c 49 ≠ 1 → c 24 ≠ 0 → c 9 ≠ 1 → c 1 ≠ 2 → c 5 ≠ 1 → c 45 ≠ 1 → c 51 = 2 → c 2 ≠ 1 → c 44 ≠ 0 → c 30 ≠ 0 → c 37 ≠ 1 → c 13 ≠ 1 → c 12 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
   let p0:=nn (fun hu=>k58 a10 hu a0)
   let p1:=nn (fun hu=>k672 p0 hu a2)
   let p2:=nn (fun hu=>k422 p1 hu a9)
   let p3:=fun hu=>k379 hu p2
   let p4:=fun hu=>k277 hu p0
   let p5:=nn (fun hu=>k48 a2 p4 hu)
   let p6:=fun hu=>k327 hu p5
   let p7:=nn (fun hu=>k665 hu p6)
   let p8:=fun hu=>k221 p7 hu
   let p9:=fun hu=>k352 p5 hu
   let p10:=nn (fun hu=>k91 hu a1 p9)
   let p11:=fun hu=>k259 hu p10
   let p12:=fun hu=>k688 hu p8 a3 p11
   let p13:=fun hu=>k528 hu p12 a7
   let p14:=nn (fun hu=>k684 p3 a6 a2 a0 a14 a5 a12 hu a4 p13)
   let p15:=fun hu=>k176 p10 hu
   let p16:=nn (fun hu=>k671 p15 hu)
   let p17:=nn (fun hu=>k71 p11 a11 hu)
   let p18:=fun hu=>k174 hu p17
   let p19:=nn (fun hu=>k578 p16 p18 hu a8)
   let p20:=fun hu=>k96 hu a7
   let p21:=fun hu=>k275 hu a7
   let p22:=nn (fun hu=>k636 p19 p20 hu p21)
   let p23:=fun hu=>k77 hu p22
   let p24:=fun hu=>k39 p19 hu
   k407 p14 p23 a8 p24
  have k805:c 24 ≠ 0 → c 51 = 2 → c 2 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k794 hu a3 a4)
   let p1:=fun hu=>k20 p0 hu
   let p2:=fun hu=>k234 p0 hu
   let p3:=fun hu=>k802 hu a3 a4
   let p4:=nn (fun hu=>k67 p2 hu p3)
   let p5:=fun hu=>k288 p4 hu
   let p6:=fun hu=>k181 p0 hu
   let p7:=fun hu=>k200 hu a1
   let p8:=nn (fun hu=>k85 p6 hu p7)
   let p9:=fun hu=>k371 hu p8
   let p10:=nn (fun hu=>k9 a4 p9 hu)
   let p11:=fun hu=>k162 hu p10
   let p12:=fun hu=>k21 p0 hu
   let p13:=nn (fun hu=>k477 a1 p6 p12 hu)
   let p14:=fun hu=>k209 p13 hu
   let p15:=fun hu=>k204 hu p13
   let p16:=fun hu=>k96 hu a1
   let p17:=fun hu=>k272 hu a1
   let p18:=fun hu=>k803 hu a0 p11 p14 p15 p16 a2 p17 a3
   let p19:=fun hu=>k764 hu p11 a1 a2 p0 p14 p17 a3
   let p20:=fun hu=>k191 hu p4
   let p21:=fun hu=>k779 hu a3 a4
   let p22:=nn (fun hu=>k23 hu p20 p21)
   let p23:=fun hu=>k338 p22 hu
   let p24:=fun hu=>k120 p22 hu
   let p25:=fun hu=>k727 hu a4
   let p26:=nn (fun hu=>k804 hu p18 a0 p19 p11 p9 p14 a1 a2 p23 p24 p5 p20 p12 p25)
   let p27:=fun hu=>k143 p26 hu
   let p28:=nn (fun hu=>k71 hu p5 p27)
   let p29:=fun hu=>k172 hu p28
   let p30:=nn (fun hu=>k14 p29 p19 hu)
   let p31:=fun hu=>k125 p30 hu
   let p32:=nn (fun hu=>k619 hu p1 p31 p7)
   let p33:=fun hu=>k195 hu p30
   let p34:=nn (fun hu=>k421 p26 p5 a0 hu)
   let p35:=fun hu=>k93 hu p34
   let p36:=fun hu=>k357 p34 hu
   let p37:=nn (fun hu=>k620 p32 p14 p33 p25 p7 p35 hu p36)
   let p38:=fun hu=>k282 p37 hu
   let p39:=nn (fun hu=>k669 p38 hu)
   let p40:=nn (fun hu=>k795 p39 hu p18 p27 p21 p25)
   let p41:=fun hu=>k152 hu p32
   let p42:=nn (fun hu=>k613 p2 hu p36 p41 p25 p33 p14 p35)
   k137 p40 p42
  have k806:c 9 = 2 → c 51 = 2 → c 2 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k195 hu a0
   let p1:=nn (fun hu=>k4 hu a2 p0)
   let p2:=fun hu=>k218 p1 hu
   let p3:=nn (fun hu=>k794 hu a3 a4)
   let p4:=fun hu=>k181 p3 hu
   let p5:=fun hu=>k21 p3 hu
   let p6:=nn (fun hu=>k477 a1 p4 p5 hu)
   let p7:=fun hu=>k209 p6 hu
   let p8:=nn (fun hu=>k81 p2 p7 hu)
   let p9:=fun hu=>k234 p3 hu
   let p10:=nn (fun hu=>k805 hu a1 a2 a3 a4)
   let p11:=fun hu=>k326 hu p10
   let p12:=nn (fun hu=>k665 p11 hu)
   let p13:=fun hu=>k222 p12 hu
   let p14:=fun hu=>k184 hu p1
   let p15:=fun hu=>k727 hu a4
   let p16:=fun hu=>k350 p10 hu
   let p17:=nn (fun hu=>k613 p9 hu p13 p14 p15 p0 p7 p16)
   let p18:=fun hu=>k253 p17 hu
   let p19:=fun hu=>k200 hu a1
   let p20:=nn (fun hu=>k85 p4 hu p19)
   let p21:=fun hu=>k371 hu p20
   let p22:=nn (fun hu=>k9 a4 p21 hu)
   let p23:=fun hu=>k162 hu p22
   k392 p8 p18 p23 a2
  have k807:c 51 = 2 → c 2 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k805 hu a0 a1 a2 a3)
   let p1:=nn (fun hu=>k794 hu a2 a3)
   let p2:=fun hu=>k181 p1 hu
   let p3:=fun hu=>k200 hu a0
   let p4:=nn (fun hu=>k85 p2 hu p3)
   let p5:=fun hu=>k371 hu p4
   let p6:=nn (fun hu=>k9 a3 p5 hu)
   let p7:=fun hu=>k162 hu p6
   let p8:=fun hu=>k21 p1 hu
   let p9:=nn (fun hu=>k477 a0 p2 p8 hu)
   let p10:=fun hu=>k209 p9 hu
   let p11:=fun hu=>k272 hu a0
   let p12:=fun hu=>k764 hu p7 a0 a1 p1 p10 p11 a2
   let p13:=fun hu=>k806 hu a0 a1 a2 a3
   let p14:=nn (fun hu=>k14 hu p12 p13)
   let p15:=fun hu=>k172 p14 hu
   let p16:=fun hu=>k234 p1 hu
   let p17:=fun hu=>k802 hu a2 a3
   let p18:=nn (fun hu=>k67 p16 hu p17)
   let p19:=fun hu=>k191 hu p18
   let p20:=nn (fun hu=>k518 p0 hu p15 p19 p17)
   let p21:=fun hu=>k361 p14 hu
   let p22:=nn (fun hu=>k671 p21 hu)
   k177 p20 p22
  have k808:c 9 = 0 → c 1 ≠ 2 → c 45 ≠ 1 → c 2 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k172 a0 hu
   let p1:=nn (fun hu=>k794 hu a4 a5)
   let p2:=fun hu=>k234 p1 hu
   let p3:=fun hu=>k802 hu a4 a5
   let p4:=nn (fun hu=>k67 p2 hu p3)
   let p5:=fun hu=>k288 p4 hu
   let p6:=nn (fun hu=>k71 p0 p5 hu)
   let p7:=fun hu=>k261 p6 hu
   let p8:=fun hu=>k361 a0 hu
   let p9:=nn (fun hu=>k671 p8 hu)
   let p10:=fun hu=>k177 hu p9
   let p11:=fun hu=>k191 hu p4
   let p12:=fun hu=>k518 hu p10 p0 p11 p3
   let p13:=fun hu=>k727 hu a5
   let p14:=fun hu=>k675 hu p7 p12 p13 p3 p11
   let p15:=fun hu=>k143 hu p6
   let p16:=fun hu=>k123 a0 hu
   let p17:=nn (fun hu=>k414 p1 hu p3 p16)
   let p18:=fun hu=>k371 hu p17
   let p19:=fun hu=>k193 hu a0
   let p20:=nn (fun hu=>k4 p19 a3 hu)
   let p21:=fun hu=>k220 p20 hu
   let p22:=fun hu=>k807 hu a3 a4 a5
   let p23:=nn (fun hu=>k410 p17 a5 hu p22)
   let p24:=fun hu=>k292 hu p23
   k684 p14 a2 p12 p15 p13 p18 p11 p21 a1 p24
  have k809:c 54 = 0 → c 1 ≠ 2 → c 45 ≠ 1 → c 2 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k794 hu a4 a5)
   let p1:=fun hu=>k181 p0 hu
   let p2:=fun hu=>k262 hu a0
   let p3:=fun hu=>k166 hu a0
   let p4:=fun hu=>k760 hu a4 a5
   let p5:=nn (fun hu=>k629 a0 p4 p3 hu)
   let p6:=nn (fun hu=>k697 a2 p2 p3 p5 hu)
   let p7:=fun hu=>k152 hu p6
   let p8:=nn (fun hu=>k2 p7 hu a1)
   let p9:=fun hu=>k161 p8 hu
   let p10:=nn (fun hu=>k9 a5 p9 hu)
   let p11:=fun hu=>k372 p10 hu
   let p12:=nn (fun hu=>k85 p1 hu p11)
   let p13:=fun hu=>k157 p5 hu
   let p14:=nn (fun hu=>k99 p3 hu p13)
   let p15:=fun hu=>k224 hu p14
   let p16:=nn (fun hu=>k582 p5 hu p3)
   let p17:=fun hu=>k357 hu p16
   let p18:=fun hu=>k98 hu p16
   let p19:=fun hu=>k481 hu p18 p17
   let p20:=fun hu=>k727 hu a5
   let p21:=fun hu=>k802 hu a4 a5
   let p22:=fun hu=>k234 p0 hu
   let p23:=nn (fun hu=>k67 p22 hu p21)
   let p24:=fun hu=>k191 hu p23
   let p25:=fun hu=>k675 hu p17 p19 p20 p21 p24
   let p26:=fun hu=>k807 hu a3 a4 a5
   let p27:=fun hu=>k288 p23 hu
   let p28:=fun hu=>k421 hu p27 p19 p17
   let p29:=fun hu=>k21 p0 hu
   let p30:=nn (fun hu=>k695 p15 p25 p24 p7 p26 p1 a3 hu a2 p20 p19 p28 p29)
   k199 p12 p30
  have k810:c 1 ≠ 2 → c 45 ≠ 1 → c 2 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k727 hu a4
   let p1:=nn (fun hu=>k794 hu a3 a4)
   let p2:=fun hu=>k234 p1 hu
   let p3:=fun hu=>k802 hu a3 a4
   let p4:=nn (fun hu=>k67 p2 hu p3)
   let p5:=fun hu=>k329 hu p4
   let p6:=fun hu=>k808 hu a0 a1 a2 a3 a4
   let p7:=fun hu=>k809 hu a0 a1 a2 a3 a4
   let p8:=nn (fun hu=>k671 p7 hu)
   let p9:=fun hu=>k362 hu p8
   let p10:=nn (fun hu=>k14 p6 p9 hu)
   let p11:=fun hu=>k125 p10 hu
   let p12:=nn (fun hu=>k44 hu p5 p11)
   let p13:=fun hu=>k152 hu p12
   let p14:=nn (fun hu=>k2 p13 hu a0)
   let p15:=fun hu=>k161 p14 hu
   let p16:=fun hu=>k195 hu p10
   let p17:=fun hu=>k288 p4 hu
   let p18:=fun hu=>k174 p10 hu
   let p19:=nn (fun hu=>k71 hu p17 p18)
   let p20:=fun hu=>k259 p19 hu
   let p21:=nn (fun hu=>k4 hu a2 p16)
   let p22:=fun hu=>k218 p21 hu
   let p23:=nn (fun hu=>k81 p22 a1 hu)
   let p24:=nn (fun hu=>k392 p23 hu a0 a2)
   let p25:=fun hu=>k760 hu a3 a4
   let p26:=fun hu=>k533 hu p24 p25 a0
   let p27:=fun hu=>k177 hu p8
   let p28:=nn (fun hu=>k91 p20 p27 hu)
   let p29:=fun hu=>k357 p28 hu
   k615 p0 p12 p15 p16 a1 p20 p26 p29
  have k811:c 45 ≠ 1 → c 2 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k794 hu a2 a3)
   let p1:=fun hu=>k111 p0 hu
   let p2:=nn (fun hu=>k810 hu a0 a1 a2 a3)
   let p3:=fun hu=>k162 p2 hu
   let p4:=nn (fun hu=>k9 a3 hu p3)
   let p5:=fun hu=>k371 p4 hu
   let p6:=fun hu=>k802 hu a2 a3
   let p7:=nn (fun hu=>k414 p0 p5 p6 hu)
   let p8:=fun hu=>k727 hu a3
   let p9:=nn (fun hu=>k464 p7 a3 p5 p8 a0 a1 hu)
   let p10:=fun hu=>k205 p9 hu
   let p11:=nn (fun hu=>k76 p1 hu p10)
   let p12:=fun hu=>k251 p4 hu
   let p13:=fun hu=>k760 hu a2 a3
   let p14:=nn (fun hu=>k30 hu p12 p13)
   let p15:=fun hu=>k270 p14 hu
   let p16:=fun hu=>k807 hu a1 a2 a3
   let p17:=nn (fun hu=>k95 p15 hu p16)
   k285 p11 p17
  have k812:c 19 ≠ 0 → c 52 ≠ 2 → c 19 ≠ 2 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k37 a0 hu a2)
   let p1:=fun hu=>k263 p0 hu
   let p2:=nn (fun hu=>k671 hu p1)
   let p3:=fun hu=>k170 hu p0
   let p4:=fun hu=>k689 hu p3 a0
   let p5:=fun hu=>k582 hu a1 p4
   k629 p2 a3 p4 p5
  have k813:c 19 = 0 → c 2 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k38 a0 hu
   let p1:=fun hu=>k306 hu a0
   let p2:=fun hu=>k686 hu p0 p1
   let p3:=nn (fun hu=>k4 p1 a1 hu)
   let p4:=fun hu=>k195 p3 hu
   let p5:=nn (fun hu=>k14 hu p2 p4)
   let p6:=fun hu=>k172 p5 hu
   let p7:=nn (fun hu=>k794 hu a2 a3)
   let p8:=fun hu=>k234 p7 hu
   let p9:=fun hu=>k802 hu a2 a3
   let p10:=nn (fun hu=>k67 p8 hu p9)
   let p11:=fun hu=>k288 p10 hu
   let p12:=nn (fun hu=>k71 p6 p11 hu)
   let p13:=fun hu=>k143 hu p12
   let p14:=fun hu=>k191 hu p10
   let p15:=fun hu=>k727 hu a3
   let p16:=fun hu=>k262 a0 hu
   let p17:=nn (fun hu=>k671 p16 hu)
   let p18:=fun hu=>k177 hu p17
   let p19:=fun hu=>k518 hu p18 p6 p14 p9
   let p20:=fun hu=>k682 hu p13 p14 p15 p19
   let p21:=nn (fun hu=>k811 hu a1 a2 a3)
   let p22:=fun hu=>k240 hu p21
   let p23:=nn (fun hu=>k33 p15 p22 hu)
   let p24:=fun hu=>k258 p23 hu
   let p25:=nn (fun hu=>k62 hu p20 p24)
   let p26:=fun hu=>k315 hu p25
   let p27:=fun hu=>k673 hu p26 p14 p19 p20 p13
   let p28:=fun hu=>k123 p5 hu
   let p29:=nn (fun hu=>k413 p23 p14 hu p9 p28)
   let p30:=fun hu=>k371 hu p29
   let p31:=nn (fun hu=>k9 a3 p30 hu)
   let p32:=fun hu=>k366 p31 hu
   let p33:=nn (fun hu=>k41 hu p27 p32)
   let p34:=fun hu=>k367 hu p33
   let p35:=fun hu=>k807 hu a1 a2 a3
   let p36:=nn (fun hu=>k410 p29 a3 hu p35)
   let p37:=fun hu=>k292 hu p36
   let p38:=nn (fun hu=>k17 p34 p37 hu)
   let p39:=fun hu=>k303 hu p25
   let p40:=fun hu=>k261 p12 hu
   let p41:=fun hu=>k675 hu p40 p19 p15 p9 p14
   let p42:=nn (fun hu=>k26 p39 hu p41)
   let p43:=fun hu=>k301 p42 hu
   let p44:=nn (fun hu=>k669 p43 hu)
   k283 p38 p44
  have k814:c 2 ≠ 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k813 hu a0 a1 a2
   let p1:=nn (fun hu=>k794 hu a1 a2)
   let p2:=fun hu=>k111 p1 hu
   let p3:=nn (fun hu=>k811 hu a0 a1 a2)
   let p4:=fun hu=>k209 hu p3
   let p5:=nn (fun hu=>k76 p2 p4 hu)
   let p6:=fun hu=>k205 hu p5
   let p7:=fun hu=>k760 hu a1 a2
   let p8:=nn (fun hu=>k812 p0 hu p6 p7)
   let p9:=fun hu=>k234 p1 hu
   let p10:=fun hu=>k802 hu a1 a2
   let p11:=nn (fun hu=>k67 p9 hu p10)
   let p12:=fun hu=>k288 p11 hu
   let p13:=fun hu=>k727 hu a2
   let p14:=fun hu=>k739 p8 p12 p9 hu p13
   let p15:=fun hu=>k240 hu p3
   let p16:=nn (fun hu=>k33 p13 p15 hu)
   let p17:=fun hu=>k258 p16 hu
   let p18:=nn (fun hu=>k62 hu p14 p17)
   let p19:=fun hu=>k315 hu p18
   let p20:=fun hu=>k191 hu p11
   let p21:=fun hu=>k98 hu p8
   let p22:=fun hu=>k357 hu p8
   let p23:=fun hu=>k481 hu p21 p22
   let p24:=fun hu=>k421 hu p12 p23 p22
   let p25:=fun hu=>k673 hu p19 p20 p23 p14 p24
   let p26:=fun hu=>k82 hu p3
   let p27:=nn (fun hu=>k563 p16 hu p26 p14)
   let p28:=fun hu=>k255 hu p27
   let p29:=nn (fun hu=>k41 hu p25 p28)
   let p30:=fun hu=>k367 hu p29
   let p31:=fun hu=>k303 hu p18
   let p32:=fun hu=>k675 hu p22 p23 p13 p10 p20
   let p33:=nn (fun hu=>k26 p31 hu p32)
   let p34:=fun hu=>k301 p33 hu
   let p35:=nn (fun hu=>k669 p34 hu)
   let p36:=fun hu=>k283 hu p35
   let p37:=nn (fun hu=>k17 p30 hu p36)
   let p38:=fun hu=>k807 hu a0 a1 a2
   let p39:=fun hu=>k181 p1 hu
   let p40:=nn (fun hu=>k680 hu p24 p22 p10 p13 p23 p38 p20 p39 p3)
   let p41:=fun hu=>k152 p40 hu
   let p42:=nn (fun hu=>k413 p16 p20 hu p10 p41)
   let p43:=nn (fun hu=>k410 p42 a2 hu p38)
   k292 p37 p43
  have k815:c 10 ≠ 1 → c 52 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k418 hu a0 a2
   let p1:=fun hu=>k760 hu a2 a3
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k251 hu p2
   let p4:=nn (fun hu=>k9 a3 p3 hu)
   let p5:=fun hu=>k162 hu p4
   let p6:=nn (fun hu=>k814 hu a2 a3)
   let p7:=fun hu=>k185 hu p6
   let p8:=fun hu=>k357 hu a1
   let p9:=fun hu=>k98 hu a1
   let p10:=fun hu=>k481 hu p9 p8
   let p11:=fun hu=>k802 hu a2 a3
   let p12:=fun hu=>k727 hu a3
   let p13:=nn (fun hu=>k794 hu a2 a3)
   let p14:=fun hu=>k20 p13 hu
   let p15:=fun hu=>k676 hu p8 p10 p11 p12 p14
   let p16:=fun hu=>k219 p6 hu
   let p17:=fun hu=>k234 p13 hu
   let p18:=nn (fun hu=>k67 p17 hu p11)
   let p19:=fun hu=>k288 p18 hu
   let p20:=fun hu=>k421 hu p19 p10 p8
   let p21:=fun hu=>k191 hu p18
   let p22:=nn (fun hu=>k684 p15 p16 p10 p20 p12 p3 p21 hu p5 a0)
   let p23:=fun hu=>k151 hu p22
   let p24:=nn (fun hu=>k500 p5 hu p7 a0 p1 p23)
   let p25:=fun hu=>k367 hu p24
   let p26:=nn (fun hu=>k17 p25 a0 hu)
   let p27:=fun hu=>k682 hu p20 p21 p12 p10
   let p28:=fun hu=>k540 hu p27 a0 p1 a3 p7
   let p29:=nn (fun hu=>k26 p28 hu p15)
   let p30:=fun hu=>k301 p29 hu
   let p31:=nn (fun hu=>k669 p30 hu)
   k283 p26 p31
  have k816:c 19 ≠ 0 → c 10 = 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k794 hu a2 a3)
   let p1:=fun hu=>k181 p0 hu
   let p2:=fun hu=>k292 a1 hu
   let p3:=fun hu=>k760 hu a2 a3
   let p4:=nn (fun hu=>k30 hu p2 p3)
   let p5:=fun hu=>k270 p4 hu
   let p6:=nn (fun hu=>k814 hu a2 a3)
   let p7:=fun hu=>k727 hu a3
   let p8:=fun hu=>k21 p0 hu
   let p9:=nn (fun hu=>k562 p6 p7 hu a0 p8)
   let p10:=fun hu=>k285 p9 hu
   let p11:=nn (fun hu=>k95 p5 p10 hu)
   let p12:=fun hu=>k200 hu p11
   let p13:=nn (fun hu=>k85 p1 hu p12)
   let p14:=fun hu=>k371 hu p13
   let p15:=fun hu=>k802 hu a2 a3
   let p16:=nn (fun hu=>k485 a1 hu p3)
   let p17:=fun hu=>k109 hu p16
   let p18:=nn (fun hu=>k691 p6 p15 a2 a0 p17 hu)
   let p19:=fun hu=>k152 hu p18
   let p20:=fun hu=>k185 hu p6
   let p21:=nn (fun hu=>k2 p19 p20 hu)
   let p22:=fun hu=>k162 p21 hu
   k9 a3 p14 p22
  have k817:c 52 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k815 hu a0 a1 a2)
   let p1:=nn (fun hu=>k816 hu p0 a1 a2)
   let p2:=fun hu=>k262 p1 hu
   let p3:=nn (fun hu=>k671 p2 hu)
   let p4:=fun hu=>k177 hu p3
   let p5:=fun hu=>k357 hu a0
   let p6:=nn (fun hu=>k91 hu p4 p5)
   let p7:=fun hu=>k259 hu p6
   let p8:=nn (fun hu=>k794 hu a1 a2)
   let p9:=fun hu=>k234 p8 hu
   let p10:=fun hu=>k802 hu a1 a2
   let p11:=nn (fun hu=>k67 p9 hu p10)
   let p12:=fun hu=>k288 p11 hu
   let p13:=nn (fun hu=>k71 p7 p12 hu)
   let p14:=fun hu=>k292 p0 hu
   let p15:=fun hu=>k760 hu a1 a2
   let p16:=nn (fun hu=>k30 hu p14 p15)
   let p17:=fun hu=>k270 p16 hu
   let p18:=fun hu=>k167 hu p3
   let p19:=fun hu=>k528 p0 p18 hu
   let p20:=nn (fun hu=>k95 p17 hu p19)
   let p21:=fun hu=>k199 hu p20
   let p22:=nn (fun hu=>k414 p8 p21 p10 hu)
   let p23:=fun hu=>k46 p22 hu
   let p24:=nn (fun hu=>k814 hu a1 a2)
   let p25:=fun hu=>k194 p24 hu
   k648 p13 p23 p9 p25
  have k818:c 10 = 1 → c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k794 hu a1 a2)
   let p1:=fun hu=>k234 p0 hu
   let p2:=fun hu=>k282 a0 hu
   let p3:=nn (fun hu=>k669 p2 hu)
   let p4:=nn (fun hu=>k816 hu a0 a1 a2)
   let p5:=fun hu=>k262 p4 hu
   let p6:=nn (fun hu=>k671 p5 hu)
   let p7:=fun hu=>k177 hu p6
   let p8:=fun hu=>k292 a0 hu
   let p9:=fun hu=>k760 hu a1 a2
   let p10:=nn (fun hu=>k30 hu p8 p9)
   let p11:=fun hu=>k270 p10 hu
   let p12:=fun hu=>k167 hu p6
   let p13:=fun hu=>k528 a0 p12 hu
   let p14:=nn (fun hu=>k95 p11 hu p13)
   let p15:=fun hu=>k199 hu p14
   let p16:=fun hu=>k802 hu a1 a2
   let p17:=nn (fun hu=>k414 p0 p15 p16 hu)
   let p18:=fun hu=>k46 p17 hu
   let p19:=nn (fun hu=>k814 hu a1 a2)
   let p20:=fun hu=>k194 p19 hu
   let p21:=fun hu=>k648 hu p18 p1 p20
   let p22:=fun hu=>k779 hu a1 a2
   let p23:=fun hu=>k727 hu a2
   let p24:=nn (fun hu=>k795 p3 hu p7 p21 p22 p23)
   let p25:=fun hu=>k137 p24 hu
   let p26:=fun hu=>k817 hu a1 a2
   let p27:=fun hu=>k152 hu p17
   let p28:=fun hu=>k6 p19 hu
   let p29:=fun hu=>k219 p19 hu
   let p30:=nn (fun hu=>k67 p1 hu p16)
   let p31:=fun hu=>k288 p30 hu
   let p32:=nn (fun hu=>k71 hu p31 p21)
   let p33:=fun hu=>k259 p32 hu
   k613 p1 p25 p26 p27 p23 p28 p29 p33
  have k819:c 26 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k818 hu a0 a1
   let p1:=fun hu=>k418 hu p0 a0
   let p2:=fun hu=>k760 hu a0 a1
   let p3:=nn (fun hu=>k30 p1 hu p2)
   let p4:=fun hu=>k251 hu p3
   let p5:=nn (fun hu=>k9 a1 p4 hu)
   let p6:=fun hu=>k162 hu p5
   let p7:=nn (fun hu=>k814 hu a0 a1)
   let p8:=fun hu=>k185 hu p7
   let p9:=fun hu=>k194 p7 hu
   let p10:=nn (fun hu=>k2 hu p8 p6)
   let p11:=fun hu=>k152 p10 hu
   let p12:=nn (fun hu=>k794 hu a0 a1)
   let p13:=fun hu=>k20 p12 hu
   let p14:=fun hu=>k372 p5 hu
   let p15:=nn (fun hu=>k619 p11 p13 hu p14)
   let p16:=fun hu=>k125 hu p15
   let p17:=nn (fun hu=>k14 hu p9 p16)
   let p18:=fun hu=>k172 p17 hu
   let p19:=fun hu=>k234 p12 hu
   let p20:=fun hu=>k802 hu a0 a1
   let p21:=nn (fun hu=>k67 p19 hu p20)
   let p22:=fun hu=>k288 p21 hu
   let p23:=nn (fun hu=>k71 p18 p22 hu)
   let p24:=fun hu=>k261 p23 hu
   let p25:=fun hu=>k781 hu p11 p20 p9 p2
   let p26:=nn (fun hu=>k671 p25 hu)
   let p27:=fun hu=>k177 hu p26
   let p28:=fun hu=>k191 hu p21
   let p29:=fun hu=>k518 hu p27 p18 p28 p20
   let p30:=fun hu=>k727 hu a1
   let p31:=fun hu=>k675 hu p24 p29 p30 p20 p28
   let p32:=fun hu=>k219 p7 hu
   let p33:=fun hu=>k143 hu p23
   let p34:=nn (fun hu=>k684 p31 p32 p29 p33 p30 p4 p28 hu p6 p0)
   let p35:=fun hu=>k151 hu p34
   let p36:=nn (fun hu=>k500 p6 hu p8 p0 p2 p35)
   let p37:=fun hu=>k367 hu p36
   let p38:=nn (fun hu=>k17 p37 p0 hu)
   let p39:=fun hu=>k682 hu p33 p28 p30 p29
   let p40:=fun hu=>k540 hu p39 p0 p2 a1 p8
   let p41:=nn (fun hu=>k26 p40 hu p31)
   let p42:=fun hu=>k301 p41 hu
   let p43:=nn (fun hu=>k669 p42 hu)
   k283 p38 p43
  have k820:c 1 = 0 → c 14 ≠ 2 → c 30 ≠ 2 → c 24 ≠ 0 → c 13 ≠ 1 → c 20 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k323 a0 hu
   let p1:=fun hu=>k727 hu a6
   let p2:=fun hu=>k682 hu a2 a4 p1 a3
   let p3:=fun hu=>k673 hu p0 a4 a3 p2 a2
   let p4:=nn (fun hu=>k41 hu p3 a5)
   let p5:=fun hu=>k367 hu p4
   let p6:=nn (fun hu=>k819 hu a6)
   let p7:=fun hu=>k52 hu p6
   let p8:=fun hu=>k349 hu p6
   let p9:=fun hu=>k485 hu p7 p8
   let p10:=nn (fun hu=>k17 p5 p9 hu)
   let p11:=fun hu=>k3 a0 hu
   let p12:=fun hu=>k540 hu p2 p9 p8 a6 p11
   let p13:=nn (fun hu=>k26 p12 hu a1)
   let p14:=fun hu=>k301 p13 hu
   let p15:=nn (fun hu=>k669 p14 hu)
   k283 p10 p15
  have k821:c 5 ≠ 1 → c 34 ≠ 2 → c 21 ≠ 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k727 hu a3
   let p1:=nn (fun hu=>k819 hu a3)
   let p2:=fun hu=>k217 hu p1
   let p3:=nn (fun hu=>k663 p0 p1 hu p2)
   let p4:=fun hu=>k166 p3 hu
   let p5:=nn (fun hu=>k671 p4 hu)
   let p6:=fun hu=>k362 hu p5
   let p7:=nn (fun hu=>k9 a3 a0 hu)
   let p8:=fun hu=>k372 p7 hu
   let p9:=fun hu=>k52 hu p1
   let p10:=fun hu=>k252 p7 hu
   let p11:=fun hu=>k485 hu p9 p10
   let p12:=fun hu=>k110 hu p1
   let p13:=fun hu=>k632 p8 p0 hu p5 p11 p10 p12
   let p14:=nn (fun hu=>k67 p13 hu a1)
   let p15:=fun hu=>k235 hu p14
   let p16:=nn (fun hu=>k619 a2 p15 hu p8)
   let p17:=fun hu=>k125 hu p16
   let p18:=nn (fun hu=>k14 hu p6 p17)
   let p19:=fun hu=>k172 p18 hu
   let p20:=fun hu=>k288 p14 hu
   let p21:=nn (fun hu=>k71 p19 p20 hu)
   let p22:=fun hu=>k261 p21 hu
   let p23:=fun hu=>k177 hu p5
   let p24:=fun hu=>k191 hu p14
   let p25:=fun hu=>k518 hu p23 p19 p24 a1
   let p26:=fun hu=>k675 hu p22 p25 p0 a1 p24
   let p27:=fun hu=>k143 hu p21
   let p28:=fun hu=>k366 p7 hu
   let p29:=fun hu=>k820 hu p26 p27 p25 p24 p28 a3
   let p30:=fun hu=>k693 a2 hu
   let p31:=nn (fun hu=>k19 hu p15 p30)
   let p32:=fun hu=>k181 p31 hu
   let p33:=fun hu=>k162 hu p7
   let p34:=nn (fun hu=>k2 p29 hu p33)
   let p35:=fun hu=>k324 p34 hu
   let p36:=fun hu=>k193 hu p18
   let p37:=fun hu=>k185 p34 hu
   let p38:=nn (fun hu=>k4 p36 p37 hu)
   let p39:=fun hu=>k220 p38 hu
   let p40:=nn (fun hu=>k683 p35 hu p25 p39 p24 p11 p33 p27 a0)
   let p41:=fun hu=>k209 hu p40
   let p42:=fun hu=>k477 hu p32 p30 p41
   k680 p29 p27 p22 a1 p0 p25 p42 p24 p32 p40
  have k822:c 34 ≠ 2 → c 21 ≠ 0 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k821 hu a0 a1 a2)
   let p1:=fun hu=>k251 p0 hu
   let p2:=nn (fun hu=>k819 hu a2)
   let p3:=fun hu=>k349 hu p2
   let p4:=nn (fun hu=>k30 hu p1 p3)
   let p5:=fun hu=>k270 p4 hu
   let p6:=fun hu=>k371 p0 hu
   let p7:=fun hu=>k414 hu p6 a0 a1
   let p8:=fun hu=>k693 a1 hu
   let p9:=nn (fun hu=>k19 p7 hu p8)
   let p10:=fun hu=>k112 p9 hu
   let p11:=fun hu=>k110 hu p2
   let p12:=fun hu=>k636 hu p5 p10 p11
   let p13:=fun hu=>k727 hu a2
   let p14:=fun hu=>k235 p9 hu
   let p15:=nn (fun hu=>k67 hu p14 a0)
   let p16:=fun hu=>k217 hu p2
   let p17:=nn (fun hu=>k663 p13 p2 hu p16)
   let p18:=fun hu=>k166 p17 hu
   let p19:=nn (fun hu=>k671 p18 hu)
   let p20:=fun hu=>k52 hu p2
   let p21:=fun hu=>k485 hu p20 p3
   let p22:=nn (fun hu=>k631 p12 hu p13 p15 p19 p21 p3)
   let p23:=nn (fun hu=>k689 p17 hu p12)
   let p24:=fun hu=>k274 p23 hu
   let p25:=nn (fun hu=>k95 p5 p24 hu)
   k200 p22 p25
  have k823:c 51 ≠ 0 → c 41 ≠ 1 → c 21 ≠ 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k693 a2 hu
   let p1:=nn (fun hu=>k822 hu a2 a3)
   let p2:=fun hu=>k330 hu p1
   let p3:=fun hu=>k727 hu a3
   let p4:=nn (fun hu=>k819 hu a3)
   let p5:=fun hu=>k110 hu p4
   let p6:=fun hu=>k636 hu a0 a1 p5
   let p7:=fun hu=>k52 hu p4
   let p8:=fun hu=>k349 hu p4
   let p9:=fun hu=>k485 hu p7 p8
   let p10:=nn (fun hu=>k605 p0 hu p2 p3 a3 a0 a1 p6 p9 p8)
   let p11:=fun hu=>k217 hu p4
   let p12:=nn (fun hu=>k663 p3 p4 hu p11)
   let p13:=nn (fun hu=>k689 p12 hu p6)
   let p14:=fun hu=>k170 p13 hu
   let p15:=nn (fun hu=>k37 p6 p14 hu)
   k308 p10 p15
  have k824:c 51 = 0 → c 46 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k270 hu a0
   let p1:=fun hu=>k96 a0 hu
   let p2:=fun hu=>k430 hu a2 a1 p1
   let p3:=nn (fun hu=>k30 p0 p2 hu)
   let p4:=nn (fun hu=>k819 hu a2)
   k349 p3 p4
  have k825:c 21 ≠ 0 → c 5 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k822 hu a0 a1)
   let p1:=fun hu=>k330 hu p0
   let p2:=nn (fun hu=>k44 a0 hu p1)
   let p3:=fun hu=>k147 p2 hu
   let p4:=fun hu=>k824 hu p3 a1
   let p5:=nn (fun hu=>k823 p4 hu a0 a1)
   let p6:=fun hu=>k112 hu p5
   let p7:=fun hu=>k727 hu a1
   let p8:=nn (fun hu=>k819 hu a1)
   let p9:=fun hu=>k217 hu p8
   let p10:=nn (fun hu=>k663 p7 p8 hu p9)
   let p11:=fun hu=>k223 hu p10
   let p12:=fun hu=>k110 hu p8
   let p13:=nn (fun hu=>k18 p11 hu p12)
   let p14:=fun hu=>k274 p13 hu
   let p15:=nn (fun hu=>k95 p4 p14 hu)
   let p16:=fun hu=>k200 hu p15
   k619 a0 p6 p1 p16
  have k826:c 12 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k727 hu a1
   let p1:=fun hu=>k761 hu a0
   let p2:=nn (fun hu=>k819 hu a1)
   let p3:=fun hu=>k217 hu p2
   let p4:=nn (fun hu=>k663 p0 p2 hu p3)
   let p5:=fun hu=>k166 p4 hu
   let p6:=nn (fun hu=>k671 p5 hu)
   let p7:=fun hu=>k52 hu p2
   let p8:=fun hu=>k349 hu p2
   let p9:=fun hu=>k485 hu p7 p8
   let p10:=fun hu=>k110 hu p2
   let p11:=fun hu=>k657 hu a1 a0 p0 p1 p6 p9 p8 p10
   let p12:=nn (fun hu=>k825 hu a1)
   let p13:=fun hu=>k46 p12 hu
   let p14:=fun hu=>k362 hu p6
   let p15:=fun hu=>k648 hu p13 p1 p14
   let p16:=nn (fun hu=>k71 hu p11 p15)
   let p17:=fun hu=>k259 p16 hu
   let p18:=fun hu=>k177 hu p6
   let p19:=fun hu=>k654 hu p13 a1 a0 p6 p8 p10
   let p20:=fun hu=>k45 p12 hu
   let p21:=fun hu=>k223 hu p4
   let p22:=nn (fun hu=>k18 p21 hu p10)
   let p23:=fun hu=>k170 p22 hu
   let p24:=nn (fun hu=>k661 p13 p19 p20 p11 a1 a0 p0 p1 p14 p23 p9 p8 p10 hu)
   let p25:=fun hu=>k357 hu p24
   k91 p17 p18 p25
  have k827:c 5 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k727 hu a0
   let p1:=nn (fun hu=>k819 hu a0)
   let p2:=fun hu=>k217 hu p1
   let p3:=nn (fun hu=>k663 p0 p1 hu p2)
   let p4:=nn (fun hu=>k826 hu a0)
   let p5:=fun hu=>k182 p4 hu
   let p6:=fun hu=>k824 hu p5 a0
   let p7:=nn (fun hu=>k825 hu a0)
   let p8:=fun hu=>k146 p7 hu
   let p9:=fun hu=>k22 p4 hu
   let p10:=fun hu=>k112 p4 hu
   let p11:=fun hu=>k477 hu p8 p9 p10
   let p12:=nn (fun hu=>k95 p6 hu p11)
   let p13:=fun hu=>k274 hu p12
   let p14:=fun hu=>k110 hu p1
   let p15:=fun hu=>k636 hu p6 p10 p14
   k689 p3 p13 p15
  have k828:c 5 = 1 → False :=fun a0=>
   let p0:=fun hu=>k10 hu a0
   k827 p0
  have k829:c 1 = 0 → False :=fun a0=>
   let p0:=fun hu=>k152 a0 hu
   let p1:=fun hu=>k160 a0 hu
   k825 p0 p1
  have k830:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k250 hu a0
   k827 p0
  have k831:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k364 hu a0
   k827 p0
  have k832:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k146 hu a0
   let p1:=fun hu=>k370 hu a0
   k825 p0 p1
  have k833:c 19 ≠ 1 → c 17 ≠ 0 → c 41 = 2 → c 34 = 2 → c 21 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k205 hu a2
   let p1:=nn (fun hu=>k37 hu a0 p0)
   let p2:=fun hu=>k306 hu p1
   let p3:=fun hu=>k123 hu a4
   let p4:=fun hu=>k686 hu a0 p2
   let p5:=nn (fun hu=>k14 p3 p4 hu)
   let p6:=fun hu=>k195 hu p5
   let p7:=nn (fun hu=>k4 p2 hu p6)
   let p8:=fun hu=>k831 hu
   let p9:=fun hu=>k152 hu a4
   let p10:=fun hu=>k192 hu a3
   let p11:=fun hu=>k210 a2 hu
   let p12:=nn (fun hu=>k643 p7 p8 p9 hu p10 p11)
   let p13:=fun hu=>k142 p12 hu
   let p14:=fun hu=>k289 a3 hu
   let p15:=nn (fun hu=>k71 hu p13 p14)
   let p16:=fun hu=>k259 p15 hu
   let p17:=fun hu=>k262 p1 hu
   let p18:=nn (fun hu=>k671 p17 hu)
   let p19:=fun hu=>k177 hu p18
   let p20:=nn (fun hu=>k91 p16 p19 hu)
   let p21:=fun hu=>k68 hu a3
   let p22:=fun hu=>k219 p7 hu
   let p23:=nn (fun hu=>k613 p21 p8 hu p9 a1 p6 p22 p16)
   k357 p20 p23
  have k834:c 19 = 1 → c 19 ≠ 2 → c 16 ≠ 2 → c 34 = 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k307 hu a0
   let p1:=fun hu=>k38 hu a0
   let p2:=nn (fun hu=>k812 p1 hu a1 a2)
   let p3:=fun hu=>k98 hu p2
   let p4:=fun hu=>k357 hu p2
   let p5:=fun hu=>k481 hu p3 p4
   let p6:=fun hu=>k263 a0 hu
   let p7:=nn (fun hu=>k671 hu p6)
   let p8:=fun hu=>k176 hu p7
   let p9:=nn (fun hu=>k91 p8 hu p4)
   let p10:=fun hu=>k260 hu p9
   let p11:=fun hu=>k421 hu p10 p5 p4
   let p12:=fun hu=>k832 hu
   k800 a1 p0 a3 p5 a4 p11 p10 p12
  have k835:c 16 ≠ 2 → c 12 = 1 → c 21 = 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k830 hu
   let p1:=nn (fun hu=>k30 p0 hu a0)
   let p2:=fun hu=>k271 p1 hu
   let p3:=fun hu=>k146 a2 hu
   let p4:=fun hu=>k22 a1 hu
   let p5:=fun hu=>k112 a1 hu
   let p6:=fun hu=>k477 hu p3 p4 p5
   let p7:=nn (fun hu=>k95 hu p2 p6)
   let p8:=fun hu=>k284 hu p7
   let p9:=nn (fun hu=>k76 p8 p5 hu)
   let p10:=fun hu=>k205 hu p9
   let p11:=fun hu=>k328 a2 hu
   let p12:=fun hu=>k235 a1 hu
   let p13:=nn (fun hu=>k67 p11 p12 hu)
   let p14:=fun hu=>k834 hu p10 a0 p13 p6
   let p15:=nn (fun hu=>k37 hu p14 p10)
   let p16:=fun hu=>k123 hu a2
   let p17:=fun hu=>k306 hu p15
   let p18:=fun hu=>k686 hu p14 p17
   let p19:=nn (fun hu=>k14 p16 p18 hu)
   let p20:=fun hu=>k195 hu p19
   let p21:=nn (fun hu=>k833 p14 hu p9 p13 a2)
   k720 p15 p4 p20 p21
  have k836:c 19 = 0 → c 19 ≠ 1 → c 17 = 0 → c 9 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k720 a0 a4 hu a2)
   let p1:=fun hu=>k306 hu a0
   let p2:=fun hu=>k686 hu a1 p1
   let p3:=nn (fun hu=>k14 a3 p2 hu)
   k195 p0 p3
  have k837:c 19 ≠ 1 → c 17 = 0 → c 34 = 2 → c 41 ≠ 1 → c 9 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k279 hu a1
   let p1:=fun hu=>k192 hu a2
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k236 hu a2
   let p4:=fun hu=>k836 hu a0 a1 a4 p3
   let p5:=nn (fun hu=>k37 p4 a0 hu)
   let p6:=fun hu=>k205 p5 hu
   let p7:=nn (fun hu=>k76 hu a3 p6)
   let p8:=fun hu=>k284 p7 hu
   let p9:=fun hu=>k832 hu
   let p10:=nn (fun hu=>k85 p9 a5 hu)
   let p11:=fun hu=>k200 p10 hu
   let p12:=nn (fun hu=>k95 p8 hu p11)
   let p13:=fun hu=>k274 hu p12
   let p14:=fun hu=>k689 hu p13 p4
   let p15:=fun hu=>k830 hu
   let p16:=nn (fun hu=>k580 p12 p15 hu p14)
   let p17:=fun hu=>k157 p16 hu
   let p18:=nn (fun hu=>k99 p14 hu p17)
   let p19:=fun hu=>k167 p18 hu
   let p20:=nn (fun hu=>k671 hu p19)
   let p21:=fun hu=>k176 hu p20
   let p22:=nn (fun hu=>k582 p16 hu p14)
   let p23:=fun hu=>k357 hu p22
   let p24:=nn (fun hu=>k91 p21 hu p23)
   let p25:=fun hu=>k260 hu p24
   let p26:=fun hu=>k98 hu p22
   let p27:=fun hu=>k481 hu p26 p23
   let p28:=fun hu=>k421 hu p25 p27 p23
   let p29:=fun hu=>k68 hu a2
   k487 p2 p28 p25 p29
  have k838:c 19 = 1 → c 26 ≠ 2 → c 34 = 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k40 a0 hu
   let p1:=fun hu=>k307 hu a0
   let p2:=fun hu=>k557 hu a1
   let p3:=fun hu=>k170 hu a0
   let p4:=fun hu=>k38 hu a0
   let p5:=fun hu=>k689 hu p3 p4
   let p6:=fun hu=>k559 hu p5 p3 a1
   let p7:=nn (fun hu=>k12 p2 p6 hu)
   let p8:=nn (fun hu=>k582 p7 hu p5)
   let p9:=fun hu=>k98 hu p8
   let p10:=fun hu=>k357 hu p8
   let p11:=fun hu=>k481 hu p9 p10
   let p12:=fun hu=>k263 a0 hu
   let p13:=nn (fun hu=>k671 hu p12)
   let p14:=fun hu=>k176 hu p13
   let p15:=nn (fun hu=>k91 p14 hu p10)
   let p16:=fun hu=>k260 hu p15
   let p17:=fun hu=>k421 hu p16 p11 p10
   let p18:=fun hu=>k832 hu
   k800 p0 p1 a2 p11 a3 p17 p16 p18
  have k839:c 12 = 1 → c 21 = 0 → c 46 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k831 hu
   let p1:=nn (fun hu=>k835 hu a0 a1 a2)
   let p2:=fun hu=>k349 p1 hu
   let p3:=fun hu=>k328 a1 hu
   let p4:=fun hu=>k235 a0 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k146 a1 hu
   let p7:=fun hu=>k22 a0 hu
   let p8:=fun hu=>k112 a0 hu
   let p9:=fun hu=>k477 hu p6 p7 p8
   let p10:=fun hu=>k838 hu p2 p5 p9
   let p11:=fun hu=>k123 hu a1
   let p12:=fun hu=>k837 p10 hu p5 p8 p11 a2
   let p13:=fun hu=>k115 a0 hu
   let p14:=nn (fun hu=>k33 p12 p13 hu)
   let p15:=fun hu=>k833 p10 p12 hu p5 a1
   let p16:=nn (fun hu=>k76 hu p8 p15)
   let p17:=fun hu=>k208 p16 hu
   let p18:=fun hu=>k241 p14 hu
   let p19:=nn (fun hu=>k81 p17 hu p18)
   let p20:=fun hu=>k203 hu p16
   let p21:=nn (fun hu=>k37 p20 p10 hu)
   let p22:=fun hu=>k308 hu p21
   let p23:=fun hu=>k740 a1 p19 hu p4 p8 p22 p1 p12
   let p24:=nn (fun hu=>k563 p14 hu p17 p23)
   let p25:=fun hu=>k255 hu p24
   let p26:=nn (fun hu=>k41 p0 hu p25)
   let p27:=fun hu=>k258 p14 hu
   let p28:=nn (fun hu=>k62 hu p23 p27)
   let p29:=fun hu=>k315 hu p28
   let p30:=fun hu=>k284 p16 hu
   let p31:=nn (fun hu=>k95 p30 hu p9)
   let p32:=fun hu=>k274 hu p31
   let p33:=fun hu=>k689 hu p32 p20
   let p34:=fun hu=>k830 hu
   let p35:=nn (fun hu=>k580 p31 p34 hu p33)
   let p36:=fun hu=>k157 p35 hu
   let p37:=nn (fun hu=>k99 p33 hu p36)
   let p38:=fun hu=>k167 p37 hu
   let p39:=nn (fun hu=>k671 hu p38)
   let p40:=fun hu=>k176 hu p39
   let p41:=nn (fun hu=>k582 p35 hu p33)
   let p42:=fun hu=>k357 hu p41
   let p43:=nn (fun hu=>k91 p40 hu p42)
   let p44:=fun hu=>k260 hu p43
   let p45:=fun hu=>k98 hu p41
   let p46:=fun hu=>k481 hu p45 p42
   let p47:=fun hu=>k421 hu p44 p46 p42
   let p48:=fun hu=>k487 hu p47 p44 p3
   k673 p26 p29 p48 p46 p23 p47
  have k840:c 54 = 0 → c 53 ≠ 1 → c 45 ≠ 1 → c 2 ≠ 2 → c 17 ≠ 0 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k831 hu
   let p1:=fun hu=>k166 hu a0
   let p2:=nn (fun hu=>k99 p1 a1 hu)
   let p3:=fun hu=>k300 hu p2
   let p4:=fun hu=>k829 hu
   let p5:=fun hu=>k176 hu a0
   k613 a5 p0 p3 p4 a4 a3 a2 p5
  have k841:c 30 ≠ 1 → c 13 ≠ 2 → c 45 ≠ 1 → c 2 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k831 hu
   let p1:=fun hu=>k651 hu a1 a0 p0 a4
   let p2:=nn (fun hu=>k81 hu a2 p1)
   let p3:=fun hu=>k218 hu p2
   let p4:=fun hu=>k829 hu
   let p5:=fun hu=>k643 hu p0 p4 a0 a1 p1
   k4 p3 p5 a3
  have k842:c 49 ≠ 0 → c 49 ≠ 1 → c 45 ≠ 1 → c 2 ≠ 2 → c 17 ≠ 0 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k831 hu
   let p1:=nn (fun hu=>k91 a0 a1 hu)
   let p2:=fun hu=>k357 p1 hu
   let p3:=fun hu=>k829 hu
   k613 a5 p0 p2 p3 a4 a3 a2 a0
  have k843:c 19 = 2 → c 17 ≠ 0 → c 41 ≠ 0 → c 34 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=nn (fun hu=>k76 a2 hu p0)
   let p2:=fun hu=>k285 p1 hu
   let p3:=fun hu=>k200 a4 hu
   let p4:=nn (fun hu=>k95 hu p2 p3)
   let p5:=fun hu=>k273 hu p4
   let p6:=fun hu=>k171 hu a0
   let p7:=nn (fun hu=>k18 p5 hu p6)
   let p8:=fun hu=>k224 p7 hu
   let p9:=fun hu=>k209 p1 hu
   let p10:=fun hu=>k308 hu a0
   let p11:=fun hu=>k840 hu p8 p9 p10 a1 a3
   let p12:=nn (fun hu=>k671 p11 hu)
   let p13:=fun hu=>k177 hu p12
   let p14:=nn (fun hu=>k842 hu p13 p9 p10 a1 a3)
   let p15:=fun hu=>k259 hu p14
   let p16:=fun hu=>k148 hu a4
   let p17:=fun hu=>k362 hu p12
   let p18:=fun hu=>k648 hu p16 a3 p17
   let p19:=nn (fun hu=>k71 p15 hu p18)
   let p20:=fun hu=>k142 hu p19
   let p21:=nn (fun hu=>k841 p20 hu p9 p10 a1)
   let p22:=fun hu=>k288 hu p19
   let p23:=nn (fun hu=>k67 a3 p22 hu)
   k192 p21 p23
  have k844:c 19 ≠ 1 → c 19 ≠ 2 → c 17 ≠ 0 → c 34 ≠ 0 → c 9 ≠ 0 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k37 hu a0 a1)
   let p1:=fun hu=>k262 p0 hu
   let p2:=nn (fun hu=>k671 p1 hu)
   let p3:=fun hu=>k177 hu p2
   let p4:=fun hu=>k306 hu p0
   let p5:=fun hu=>k686 hu a0 p4
   let p6:=nn (fun hu=>k14 a4 p5 hu)
   let p7:=fun hu=>k195 hu p6
   let p8:=nn (fun hu=>k4 p4 hu p7)
   let p9:=fun hu=>k219 p8 hu
   let p10:=nn (fun hu=>k842 hu p3 p9 p7 a2 a3)
   let p11:=fun hu=>k259 hu p10
   let p12:=fun hu=>k174 p6 hu
   let p13:=nn (fun hu=>k71 p11 hu p12)
   let p14:=fun hu=>k142 hu p13
   let p15:=nn (fun hu=>k841 p14 hu p9 p7 a2)
   let p16:=fun hu=>k288 hu p13
   let p17:=nn (fun hu=>k67 a3 p16 hu)
   k192 p15 p17
  have k845:c 7 ≠ 2 → c 45 = 1 → c 2 ≠ 2 → c 53 ≠ 0 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k830 hu
   let p1:=fun hu=>k580 hu p0 a0 a3
   let p2:=fun hu=>k832 hu
   k649 a1 a2 p1 p2 a4 a3 a0
  have k846:c 2 ≠ 2 → c 45 ≠ 2 → c 19 = 1 → c 17 ≠ 0 → c 34 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k829 hu
   let p1:=fun hu=>k307 hu a2
   let p2:=nn (fun hu=>k4 hu p1 a0)
   let p3:=fun hu=>k218 p2 hu
   let p4:=nn (fun hu=>k81 p3 hu a1)
   let p5:=fun hu=>k170 hu a2
   let p6:=fun hu=>k38 hu a2
   let p7:=fun hu=>k689 hu p5 p6
   let p8:=nn (fun hu=>k845 hu p4 a0 p7 a3)
   let p9:=nn (fun hu=>k582 p8 hu p7)
   let p10:=fun hu=>k357 hu p9
   let p11:=fun hu=>k217 p8 hu
   let p12:=fun hu=>k838 a2 p11 hu a5
   let p13:=fun hu=>k98 hu p9
   let p14:=fun hu=>k481 hu p13 p10
   let p15:=nn (fun hu=>k67 a4 hu p12)
   let p16:=fun hu=>k191 hu p15
   let p17:=fun hu=>k832 hu
   let p18:=nn (fun hu=>k680 p0 hu p10 p12 a3 p14 a5 p16 p17 p4)
   let p19:=fun hu=>k288 p15 hu
   k421 p18 p19 p14 p10
  have k847:c 7 = 2 → c 45 = 1 → c 37 ≠ 1 → c 19 = 1 → c 17 ≠ 0 → c 34 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k170 hu a3
   let p1:=fun hu=>k38 hu a3
   let p2:=fun hu=>k689 hu p0 p1
   let p3:=nn (fun hu=>k582 a0 hu p2)
   let p4:=fun hu=>k739 p3 a2 a5 hu a4
   let p5:=fun hu=>k240 hu a1
   let p6:=nn (fun hu=>k33 a4 p5 hu)
   let p7:=fun hu=>k258 p6 hu
   let p8:=nn (fun hu=>k62 hu p4 p7)
   let p9:=fun hu=>k303 hu p8
   let p10:=fun hu=>k357 hu p3
   let p11:=fun hu=>k159 a0 hu
   let p12:=nn (fun hu=>k667 hu p11)
   let p13:=fun hu=>k296 p12 hu
   let p14:=fun hu=>k481 hu p13 p10
   let p15:=fun hu=>k217 a0 hu
   let p16:=fun hu=>k838 a3 p15 hu a6
   let p17:=nn (fun hu=>k67 a5 hu p16)
   let p18:=fun hu=>k191 hu p17
   let p19:=fun hu=>k675 hu p10 p14 a4 p16 p18
   let p20:=nn (fun hu=>k26 p9 hu p19)
   let p21:=fun hu=>k831 hu
   let p22:=fun hu=>k315 hu p8
   let p23:=fun hu=>k828 hu
   let p24:=fun hu=>k84 a1 hu
   let p25:=nn (fun hu=>k846 hu p24 a3 a4 a5 a6)
   let p26:=fun hu=>k186 hu p25
   let p27:=fun hu=>k427 hu p22 p23 p26
   let p28:=nn (fun hu=>k41 p21 hu p27)
   k138 p20 p28
  have k848:c 7 ≠ 2 → c 19 = 1 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k170 hu a1
   let p1:=fun hu=>k38 hu a1
   let p2:=fun hu=>k689 hu p0 p1
   let p3:=fun hu=>k204 a1 hu
   let p4:=fun hu=>k581 hu a0 p2 p3 p1
   let p5:=fun hu=>k830 hu
   let p6:=fun hu=>k580 hu p5 a0 p2
   k95 p4 p6 a2
  have k849:c 21 = 0 → c 46 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k839 hu a0 a1
   let p1:=fun hu=>k736 hu a1
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k114 p2 hu
   let p4:=fun hu=>k111 p2 hu
   let p5:=fun hu=>k328 a0 hu
   let p6:=fun hu=>k146 a0 hu
   let p7:=nn (fun hu=>k85 p6 a1 hu)
   let p8:=fun hu=>k843 hu p3 p4 p5 p7
   let p9:=fun hu=>k123 hu a0
   let p10:=fun hu=>k46 a0 hu
   let p11:=nn (fun hu=>k844 hu p8 p3 p5 p9 p10)
   let p12:=fun hu=>k200 p7 hu
   let p13:=nn (fun hu=>k848 hu p11 p12)
   let p14:=fun hu=>k217 p13 hu
   let p15:=fun hu=>k838 p11 p14 hu p12
   let p16:=nn (fun hu=>k67 p5 hu p15)
   let p17:=fun hu=>k288 p16 hu
   let p18:=fun hu=>k847 p13 hu p17 p11 p3 p5 p12
   let p19:=fun hu=>k307 hu p11
   let p20:=fun hu=>k407 hu p4 p19 p8
   let p21:=nn (fun hu=>k81 hu p18 p20)
   let p22:=fun hu=>k170 hu p11
   let p23:=fun hu=>k38 hu p11
   let p24:=fun hu=>k689 hu p22 p23
   let p25:=nn (fun hu=>k582 p13 hu p24)
   let p26:=fun hu=>k739 p25 p17 p5 hu p3
   let p27:=fun hu=>k357 hu p25
   let p28:=fun hu=>k159 p13 hu
   let p29:=nn (fun hu=>k667 hu p28)
   let p30:=fun hu=>k296 p29 hu
   let p31:=fun hu=>k481 hu p30 p27
   let p32:=fun hu=>k191 hu p16
   let p33:=fun hu=>k675 hu p27 p31 p3 p15 p32
   let p34:=fun hu=>k152 hu a0
   let p35:=nn (fun hu=>k678 p21 p12 p26 hu p6 p33 p34 p32 p19 p31)
   k421 p35 p17 p31 p27
  have k850:c 34 ≠ 0 → c 49 ≠ 1 → c 45 ≠ 1 → c 17 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k829 hu
   let p1:=fun hu=>k849 hu a4
   let p2:=fun hu=>k832 hu
   let p3:=nn (fun hu=>k85 p2 a4 hu)
   let p4:=fun hu=>k148 hu p3
   let p5:=nn (fun hu=>k44 p1 hu p4)
   let p6:=fun hu=>k153 hu p5
   let p7:=nn (fun hu=>k2 p0 p6 hu)
   let p8:=fun hu=>k186 p7 hu
   let p9:=nn (fun hu=>k842 hu a1 a2 p8 a3 a0)
   let p10:=fun hu=>k259 hu p9
   let p11:=fun hu=>k329 p5 hu
   let p12:=nn (fun hu=>k67 a0 p11 hu)
   let p13:=fun hu=>k192 hu p12
   let p14:=nn (fun hu=>k841 hu p13 a2 p8 a3)
   let p15:=fun hu=>k142 p14 hu
   let p16:=fun hu=>k124 hu p5
   let p17:=fun hu=>k648 hu p4 a0 p16
   k71 p10 p15 p17
  have k851:c 34 = 0 → c 45 ≠ 1 → c 17 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k761 a0 hu)
   let p1:=fun hu=>k115 p0 hu
   let p2:=nn (fun hu=>k33 a2 p1 hu)
   let p3:=fun hu=>k68 a0 hu
   let p4:=fun hu=>k328 hu a0
   let p5:=nn (fun hu=>k413 p2 hu a3 p3 p4)
   let p6:=fun hu=>k121 p5 hu
   let p7:=fun hu=>k281 hu p2
   let p8:=fun hu=>k829 hu
   let p9:=fun hu=>k832 hu
   let p10:=nn (fun hu=>k85 p9 a3 hu)
   let p11:=fun hu=>k148 hu p10
   let p12:=nn (fun hu=>k44 p4 hu p11)
   let p13:=fun hu=>k153 hu p12
   let p14:=nn (fun hu=>k2 p8 p13 hu)
   let p15:=fun hu=>k186 p14 hu
   k841 p6 p7 a1 p15 a2
  have k852:c 45 ≠ 1 → c 17 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k851 hu a0 a1 a2
   let p1:=fun hu=>k831 hu
   let p2:=fun hu=>k829 hu
   let p3:=fun hu=>k849 hu a2
   let p4:=fun hu=>k832 hu
   let p5:=nn (fun hu=>k85 p4 a2 hu)
   let p6:=fun hu=>k148 hu p5
   let p7:=nn (fun hu=>k44 p3 hu p6)
   let p8:=fun hu=>k153 hu p7
   let p9:=nn (fun hu=>k2 p2 p8 hu)
   let p10:=fun hu=>k186 p9 hu
   let p11:=nn (fun hu=>k850 p0 hu a0 a1 a2)
   let p12:=fun hu=>k92 hu p11
   let p13:=nn (fun hu=>k613 p0 p1 hu p2 a1 p10 a0 p12)
   let p14:=fun hu=>k177 p11 hu
   let p15:=nn (fun hu=>k671 hu p14)
   let p16:=fun hu=>k262 hu p15
   let p17:=fun hu=>k166 hu p15
   let p18:=fun hu=>k697 a0 p16 p17 hu p3
   k577 p13 p18 p17
  have k853:c 34 ≠ 0 → c 17 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k829 hu
   let p1:=fun hu=>k849 hu a2
   let p2:=fun hu=>k832 hu
   let p3:=nn (fun hu=>k85 p2 a2 hu)
   let p4:=fun hu=>k148 hu p3
   let p5:=nn (fun hu=>k44 p1 hu p4)
   let p6:=fun hu=>k153 hu p5
   let p7:=nn (fun hu=>k2 p0 p6 hu)
   let p8:=fun hu=>k186 p7 hu
   let p9:=nn (fun hu=>k852 hu a1 a2)
   let p10:=fun hu=>k84 p9 hu
   let p11:=fun hu=>k200 p3 hu
   let p12:=fun hu=>k846 p8 p10 hu a1 a0 p11
   let p13:=fun hu=>k219 hu p9
   let p14:=nn (fun hu=>k396 p7 p1 p13 hu)
   let p15:=fun hu=>k15 hu p14
   let p16:=nn (fun hu=>k844 p12 hu a1 a0 p15 p4)
   let p17:=fun hu=>k830 hu
   let p18:=fun hu=>k124 hu p5
   let p19:=fun hu=>k329 p5 hu
   let p20:=nn (fun hu=>k67 a0 p19 hu)
   let p21:=fun hu=>k240 hu p9
   let p22:=nn (fun hu=>k33 a1 p21 hu)
   let p23:=fun hu=>k325 p7 hu
   let p24:=fun hu=>k82 hu p9
   let p25:=nn (fun hu=>k563 p22 p23 p24 hu)
   let p26:=fun hu=>k209 hu p9
   let p27:=fun hu=>k738 p18 p20 a0 p2 p9 p25 p26 p8 hu a1
   let p28:=nn (fun hu=>k30 p17 hu p27)
   let p29:=fun hu=>k271 p28 hu
   let p30:=nn (fun hu=>k95 hu p29 p11)
   let p31:=fun hu=>k284 hu p30
   k843 p16 a1 p31 a0 p3
  have k854:c 17 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k849 hu a1
   let p1:=fun hu=>k832 hu
   let p2:=nn (fun hu=>k85 p1 a1 hu)
   let p3:=fun hu=>k148 hu p2
   let p4:=nn (fun hu=>k44 p0 hu p3)
   let p5:=nn (fun hu=>k853 hu a0 a1)
   let p6:=fun hu=>k68 p5 hu
   let p7:=nn (fun hu=>k852 hu a0 a1)
   let p8:=fun hu=>k209 hu p7
   let p9:=fun hu=>k829 hu
   let p10:=fun hu=>k153 hu p4
   let p11:=nn (fun hu=>k2 p9 p10 hu)
   let p12:=fun hu=>k186 p11 hu
   let p13:=fun hu=>k200 p2 hu
   let p14:=nn (fun hu=>k742 hu p6 p4 p7 p8 p12 p13 a0)
   let p15:=fun hu=>k274 hu p14
   let p16:=fun hu=>k219 hu p7
   let p17:=nn (fun hu=>k4 hu p16 p12)
   let p18:=fun hu=>k306 p17 hu
   let p19:=fun hu=>k689 hu p15 p18
   let p20:=fun hu=>k692 p4 p6 hu p19
   k845 p20 p7 p12 p19 a0
  have k855:c 46 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k830 hu
   let p1:=fun hu=>k849 hu a0
   let p2:=fun hu=>k736 hu a0
   let p3:=fun hu=>k829 hu
   let p4:=fun hu=>k832 hu
   let p5:=nn (fun hu=>k85 p4 a0 hu)
   let p6:=fun hu=>k148 hu p5
   let p7:=nn (fun hu=>k44 p1 hu p6)
   let p8:=fun hu=>k153 hu p7
   let p9:=nn (fun hu=>k2 p3 p8 hu)
   let p10:=fun hu=>k186 p9 hu
   let p11:=nn (fun hu=>k854 hu a0)
   let p12:=fun hu=>k717 hu p1 p2 p10 p11
   let p13:=fun hu=>k200 p5 hu
   let p14:=nn (fun hu=>k95 p12 hu p13)
   let p15:=fun hu=>k271 hu p14
   let p16:=nn (fun hu=>k30 p0 p15 hu)
   let p17:=fun hu=>k274 hu p14
   let p18:=fun hu=>k720 hu p2 p10 p11
   let p19:=nn (fun hu=>k718 p17 p18 p1 hu p11)
   k349 p16 p19
  have k856:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k88 hu a0
   k855 p0
  have k857:c 21 = 1 → False :=fun a0=>
   let p0:=fun hu=>k147 a0 hu
   k855 p0
  have k858:c 12 = 1 → False :=fun a0=>
   let p0:=fun hu=>k182 a0 hu
   k855 p0
  have k859:c 51 = 1 → False :=fun a0=>
   let p0:=fun hu=>k199 hu a0
   k855 p0
  have k860:c 34 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k761 a0 hu)
   k858 p0
  have k861:c 51 = 0 → c 17 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k273 hu a0
   let p1:=fun hu=>k114 hu a1
   let p2:=fun hu=>k858 hu
   let p3:=nn (fun hu=>k19 p1 p2 hu)
   let p4:=fun hu=>k705 hu p3 a1
   let p5:=nn (fun hu=>k671 hu p4)
   let p6:=fun hu=>k262 hu p5
   let p7:=fun hu=>k284 hu a0
   let p8:=fun hu=>k113 p3 hu
   let p9:=nn (fun hu=>k76 p7 hu p8)
   let p10:=fun hu=>k204 hu p9
   let p11:=nn (fun hu=>k37 p6 p10 hu)
   let p12:=fun hu=>k171 hu p11
   let p13:=nn (fun hu=>k18 p0 hu p12)
   let p14:=fun hu=>k166 hu p5
   let p15:=fun hu=>k176 hu p5
   let p16:=fun hu=>k860 hu
   let p17:=fun hu=>k236 p3 hu
   let p18:=nn (fun hu=>k703 p15 p16 p17 hu a1)
   let p19:=fun hu=>k157 p18 hu
   let p20:=nn (fun hu=>k99 p14 hu p19)
   k224 p13 p20
  have k862:c 17 = 0 → False :=fun a0=>
   let p0:=fun hu=>k114 hu a0
   let p1:=fun hu=>k858 hu
   let p2:=nn (fun hu=>k19 p0 p1 hu)
   let p3:=fun hu=>k705 hu p2 a0
   let p4:=nn (fun hu=>k671 hu p3)
   let p5:=fun hu=>k861 hu a0
   let p6:=fun hu=>k859 hu
   let p7:=nn (fun hu=>k95 p5 p6 hu)
   let p8:=fun hu=>k272 hu p7
   let p9:=fun hu=>k166 hu p4
   let p10:=nn (fun hu=>k629 p4 p8 p9 hu)
   let p11:=fun hu=>k217 p10 hu
   let p12:=fun hu=>k830 hu
   let p13:=nn (fun hu=>k30 p12 hu p8)
   let p14:=fun hu=>k292 hu p13
   let p15:=nn (fun hu=>k547 p11 hu p14 p8 p5)
   let p16:=fun hu=>k157 p10 hu
   let p17:=nn (fun hu=>k99 p9 hu p16)
   k224 p15 p17
  have k863:c 2 = 1 → c 37 ≠ 1 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k860 hu
   let p1:=fun hu=>k831 hu
   let p2:=fun hu=>k829 hu
   let p3:=fun hu=>k862 hu
   let p4:=fun hu=>k6 a0 hu
   let p5:=fun hu=>k219 a0 hu
   let p6:=fun hu=>k185 hu a0
   let p7:=nn (fun hu=>k2 p2 p6 hu)
   let p8:=fun hu=>k154 p7 hu
   let p9:=fun hu=>k194 a0 hu
   let p10:=fun hu=>k648 hu p8 p0 p9
   let p11:=nn (fun hu=>k71 hu a1 p10)
   let p12:=fun hu=>k259 p11 hu
   let p13:=nn (fun hu=>k613 p0 p1 hu p2 p3 p4 p5 p12)
   let p14:=nn (fun hu=>k842 p12 hu p5 p4 p3 p0)
   let p15:=fun hu=>k177 p14 hu
   let p16:=nn (fun hu=>k671 hu p15)
   let p17:=nn (fun hu=>k840 p16 hu p5 p4 p3 p0)
   let p18:=fun hu=>k100 hu p17
   let p19:=nn (fun hu=>k577 p13 hu p18)
   let p20:=fun hu=>k224 hu p17
   let p21:=fun hu=>k830 hu
   let p22:=fun hu=>k272 hu a2
   let p23:=nn (fun hu=>k30 p21 hu p22)
   let p24:=fun hu=>k292 hu p23
   let p25:=fun hu=>k96 hu a2
   let p26:=nn (fun hu=>k547 hu p20 p24 p22 p25)
   k217 p19 p26
  have k864:c 11 ≠ 1 → c 51 = 2 → c 19 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k862 hu
   let p1:=fun hu=>k830 hu
   let p2:=fun hu=>k272 hu a1
   let p3:=nn (fun hu=>k30 p1 hu p2)
   let p4:=fun hu=>k292 hu p3
   let p5:=fun hu=>k96 hu a1
   let p6:=nn (fun hu=>k547 hu a0 p4 p2 p5)
   let p7:=fun hu=>k689 hu a0 a2
   let p8:=nn (fun hu=>k663 p0 p6 p7 hu)
   k217 p8 p6
  have k865:c 53 ≠ 0 → c 37 ≠ 1 → c 51 = 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k860 hu
   let p1:=fun hu=>k831 hu
   let p2:=nn (fun hu=>k864 hu a2 a3)
   let p3:=fun hu=>k224 p2 hu
   let p4:=nn (fun hu=>k99 a0 p3 hu)
   let p5:=fun hu=>k300 hu p4
   let p6:=fun hu=>k829 hu
   let p7:=fun hu=>k862 hu
   let p8:=fun hu=>k170 p2 hu
   let p9:=nn (fun hu=>k37 a3 p8 hu)
   let p10:=fun hu=>k308 hu p9
   let p11:=fun hu=>k157 hu p4
   let p12:=fun hu=>k845 p11 hu p10 a0 p7
   let p13:=nn (fun hu=>k613 p0 p1 p5 p6 p7 p10 p12 hu)
   let p14:=fun hu=>k259 hu p13
   let p15:=fun hu=>k286 hu a2
   let p16:=fun hu=>k200 hu a2
   let p17:=fun hu=>k96 hu a2
   let p18:=fun hu=>k830 hu
   let p19:=fun hu=>k272 hu a2
   let p20:=nn (fun hu=>k30 p18 hu p19)
   let p21:=fun hu=>k292 hu p20
   let p22:=fun hu=>k624 p7 p0 p15 p16 p17 hu p21 p19 p5
   let p23:=nn (fun hu=>k671 p22 hu)
   let p24:=fun hu=>k863 hu a1 a2
   let p25:=nn (fun hu=>k578 p23 hu a3 p24)
   let p26:=fun hu=>k174 p25 hu
   k71 p14 a1 p26
  have k866:c 45 = 1 → c 51 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k859 hu
   let p1:=nn (fun hu=>k95 a1 p0 hu)
   let p2:=fun hu=>k832 hu
   let p3:=fun hu=>k862 hu
   let p4:=fun hu=>k240 hu a0
   let p5:=nn (fun hu=>k33 p3 p4 hu)
   let p6:=fun hu=>k116 hu p5
   let p7:=fun hu=>k209 hu a0
   k477 p1 p2 p6 p7
  have k867:c 12 = 2 → c 37 ≠ 0 → c 9 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k22 hu a0
   let p1:=fun hu=>k761 hu p0
   let p2:=fun hu=>k236 a0 hu
   let p3:=nn (fun hu=>k67 p1 hu p2)
   let p4:=fun hu=>k288 p3 hu
   let p5:=nn (fun hu=>k693 hu a0)
   let p6:=fun hu=>k46 p5 hu
   let p7:=fun hu=>k648 hu p6 p1 a2
   k71 a1 p4 p7
  have k868:c 37 ≠ 1 → c 51 = 2 → c 19 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k865 hu a0 a1 a2)
   let p1:=fun hu=>k166 p0 hu
   let p2:=nn (fun hu=>k671 p1 hu)
   let p3:=fun hu=>k177 hu p2
   let p4:=fun hu=>k96 hu a1
   let p5:=fun hu=>k866 hu p4
   let p6:=nn (fun hu=>k864 hu a1 a2)
   let p7:=fun hu=>k170 p6 hu
   let p8:=nn (fun hu=>k37 a2 p7 hu)
   let p9:=fun hu=>k308 hu p8
   let p10:=fun hu=>k862 hu
   let p11:=fun hu=>k860 hu
   let p12:=nn (fun hu=>k842 hu p3 p5 p9 p10 p11)
   let p13:=fun hu=>k259 hu p12
   let p14:=fun hu=>k863 hu a0 a1
   let p15:=nn (fun hu=>k578 p2 hu a2 p14)
   let p16:=fun hu=>k174 p15 hu
   k71 p13 a0 p16
  have k869:c 51 = 2 → c 19 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k868 hu a0 a1)
   let p1:=fun hu=>k142 hu p0
   let p2:=fun hu=>k96 hu a0
   let p3:=fun hu=>k866 hu p2
   let p4:=nn (fun hu=>k827 hu)
   let p5:=fun hu=>k858 hu
   let p6:=fun hu=>k860 hu
   let p7:=fun hu=>k173 hu p0
   let p8:=fun hu=>k260 p0 hu
   let p9:=fun hu=>k830 hu
   let p10:=fun hu=>k272 hu a0
   let p11:=nn (fun hu=>k30 p9 hu p10)
   let p12:=fun hu=>k292 hu p11
   let p13:=fun hu=>k645 hu p4 p5 p6 p7 p8 p12
   let p14:=fun hu=>k862 hu
   let p15:=nn (fun hu=>k841 p1 hu p3 p13 p14)
   let p16:=fun hu=>k288 hu p0
   let p17:=nn (fun hu=>k67 p6 p16 hu)
   k192 p15 p17
  have k870:c 37 = 1 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k858 hu
   let p1:=fun hu=>k72 hu a0
   let p2:=fun hu=>k173 hu a0
   let p3:=fun hu=>k867 hu p1 p2
   let p4:=nn (fun hu=>k19 hu p0 p3)
   let p5:=fun hu=>k111 p4 hu
   let p6:=fun hu=>k142 hu a0
   let p7:=fun hu=>k860 hu
   let p8:=fun hu=>k288 hu a0
   let p9:=nn (fun hu=>k67 p7 p8 hu)
   let p10:=fun hu=>k192 hu p9
   let p11:=fun hu=>k330 hu p9
   let p12:=fun hu=>k856 hu
   let p13:=nn (fun hu=>k619 hu p0 p11 p12)
   let p14:=fun hu=>k123 hu p13
   let p15:=nn (fun hu=>k14 p14 p2 hu)
   let p16:=fun hu=>k195 hu p15
   let p17:=fun hu=>k862 hu
   let p18:=nn (fun hu=>k841 p6 p10 hu p16 p17)
   let p19:=fun hu=>k209 hu p18
   let p20:=fun hu=>k831 hu
   let p21:=fun hu=>k651 hu p10 p6 p20 p17
   let p22:=fun hu=>k846 p16 p21 hu p17 p7 a1
   let p23:=fun hu=>k833 p22 p17 hu p9 p13
   k76 p5 p19 p23
  have k871:c 45 = 1 → c 2 ≠ 2 → c 34 = 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k219 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a1)
   let p2:=fun hu=>k306 p1 hu
   let p3:=fun hu=>k84 a0 hu
   let p4:=fun hu=>k862 hu
   let p5:=fun hu=>k68 hu a2
   let p6:=fun hu=>k846 a1 p3 hu p4 p5 a3
   let p7:=nn (fun hu=>k37 p2 p6 hu)
   let p8:=fun hu=>k858 hu
   let p9:=fun hu=>k236 hu a2
   let p10:=nn (fun hu=>k19 hu p8 p9)
   let p11:=fun hu=>k111 p10 hu
   let p12:=fun hu=>k209 hu a0
   let p13:=nn (fun hu=>k76 p11 p12 hu)
   k205 p7 p13
  have k872:c 2 ≠ 2 → c 34 = 2 → c 19 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k859 hu
   let p1:=fun hu=>k869 hu a2
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k870 hu p1
   let p5:=fun hu=>k289 a1 hu
   let p6:=nn (fun hu=>k71 hu p4 p5)
   let p7:=fun hu=>k259 p6 hu
   let p8:=fun hu=>k871 hu a0 a1 p1
   let p9:=fun hu=>k862 hu
   let p10:=fun hu=>k68 hu a1
   let p11:=nn (fun hu=>k842 p7 hu p8 a0 p9 p10)
   let p12:=fun hu=>k177 p11 hu
   let p13:=nn (fun hu=>k671 hu p12)
   let p14:=nn (fun hu=>k840 p13 hu p8 a0 p9 p10)
   let p15:=fun hu=>k224 hu p14
   let p16:=nn (fun hu=>k18 p3 p15 hu)
   let p17:=fun hu=>k110 p16 hu
   let p18:=fun hu=>k838 hu p17 a1 p1
   let p19:=fun hu=>k171 p16 hu
   let p20:=fun hu=>k857 hu
   let p21:=fun hu=>k330 hu a1
   let p22:=nn (fun hu=>k44 hu p20 p21)
   let p23:=fun hu=>k123 hu p22
   k844 p18 p19 p9 p10 p23 p21
  have k873:c 34 = 2 → c 19 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k872 hu a0 a1)
   let p1:=fun hu=>k308 p0 hu
   let p2:=fun hu=>k862 hu
   let p3:=fun hu=>k68 hu a0
   let p4:=fun hu=>k857 hu
   let p5:=fun hu=>k330 hu a0
   let p6:=nn (fun hu=>k44 hu p4 p5)
   let p7:=fun hu=>k123 hu p6
   let p8:=nn (fun hu=>k844 hu p1 p2 p3 p7 p5)
   let p9:=fun hu=>k869 hu a1
   let p10:=nn (fun hu=>k848 hu p8 p9)
   let p11:=fun hu=>k217 p10 hu
   k838 p8 p11 a0 p9
  have k874:c 2 = 2 → c 19 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k859 hu
   let p1:=fun hu=>k869 hu a1
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k195 a0 hu
   let p4:=fun hu=>k6 hu a0
   let p5:=fun hu=>k578 hu p3 a1 p4
   let p6:=nn (fun hu=>k671 hu p5)
   let p7:=fun hu=>k166 hu p6
   let p8:=fun hu=>k308 a0 hu
   let p9:=nn (fun hu=>k37 a1 hu p8)
   let p10:=fun hu=>k204 p9 hu
   let p11:=nn (fun hu=>k581 p2 hu p7 p10 a1)
   let p12:=fun hu=>k870 hu p1
   let p13:=fun hu=>k862 hu
   let p14:=fun hu=>k860 hu
   let p15:=fun hu=>k847 p11 hu p12 p9 p13 p14 p1
   let p16:=fun hu=>k220 a0 hu
   let p17:=nn (fun hu=>k81 hu p15 p16)
   let p18:=nn (fun hu=>k582 p11 hu p7)
   let p19:=fun hu=>k739 p18 p12 p14 hu p13
   let p20:=fun hu=>k832 hu
   let p21:=fun hu=>k357 hu p18
   let p22:=fun hu=>k98 hu p18
   let p23:=fun hu=>k481 hu p22 p21
   let p24:=fun hu=>k873 hu a1
   let p25:=nn (fun hu=>k67 p14 hu p24)
   let p26:=fun hu=>k191 hu p25
   let p27:=fun hu=>k675 hu p21 p23 p13 p24 p26
   let p28:=fun hu=>k829 hu
   let p29:=nn (fun hu=>k678 p17 p1 p19 hu p20 p27 p28 p26 p4 p23)
   k421 p29 p12 p23 p21
  have k875:c 19 = 1 → c 19 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k874 hu a1
   let p1:=fun hu=>k859 hu
   let p2:=fun hu=>k869 hu a1
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k284 hu p3
   let p5:=fun hu=>k307 hu a0
   let p6:=fun hu=>k40 a0 hu
   let p7:=fun hu=>k407 hu p4 p5 p6
   let p8:=fun hu=>k862 hu
   let p9:=fun hu=>k860 hu
   k846 p0 p7 a0 p8 p9 p2
  have k876:c 19 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k829 hu
   let p1:=fun hu=>k859 hu
   let p2:=fun hu=>k869 hu a0
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k273 hu p3
   let p5:=fun hu=>k875 hu a0
   let p6:=nn (fun hu=>k37 a0 p5 hu)
   let p7:=fun hu=>k171 hu p6
   let p8:=nn (fun hu=>k18 p4 hu p7)
   let p9:=fun hu=>k224 p8 hu
   let p10:=fun hu=>k284 hu p3
   let p11:=fun hu=>k205 p6 hu
   let p12:=nn (fun hu=>k76 p10 hu p11)
   let p13:=fun hu=>k209 p12 hu
   let p14:=fun hu=>k874 hu a0
   let p15:=fun hu=>k862 hu
   let p16:=fun hu=>k860 hu
   let p17:=fun hu=>k840 hu p9 p13 p14 p15 p16
   let p18:=nn (fun hu=>k671 p17 hu)
   let p19:=fun hu=>k177 hu p18
   let p20:=nn (fun hu=>k842 hu p19 p13 p14 p15 p16)
   let p21:=fun hu=>k259 hu p20
   let p22:=fun hu=>k870 hu p2
   let p23:=nn (fun hu=>k71 p21 p22 hu)
   let p24:=fun hu=>k174 hu p23
   let p25:=nn (fun hu=>k578 p18 p24 a0 hu)
   let p26:=fun hu=>k185 hu p25
   let p27:=fun hu=>k362 hu p18
   let p28:=nn (fun hu=>k648 p23 hu p16 p27)
   let p29:=fun hu=>k154 hu p28
   k2 p0 p26 p29
  have k877:c 54 = 0 → False :=fun a0=>
   let p0:=fun hu=>k262 hu a0
   k876 p0
  have k878:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k306 a0 hu
   k876 p0
  have k879:c 9 = 1 → False :=fun a0=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=nn (fun hu=>k671 hu p0)
   k877 p1
  have k880:c 49 = 1 → False :=fun a0=>
   let p0:=fun hu=>k177 a0 hu
   let p1:=nn (fun hu=>k671 hu p0)
   k877 p1
  have k881:c 2 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k880 hu
   let p1:=fun hu=>k878 hu
   let p2:=nn (fun hu=>k4 p1 hu a0)
   let p3:=fun hu=>k219 p2 hu
   let p4:=fun hu=>k862 hu
   let p5:=fun hu=>k860 hu
   let p6:=nn (fun hu=>k842 hu p0 p3 a0 p4 p5)
   let p7:=fun hu=>k259 hu p6
   let p8:=fun hu=>k829 hu
   let p9:=fun hu=>k185 hu p2
   let p10:=nn (fun hu=>k2 p8 p9 hu)
   let p11:=fun hu=>k154 p10 hu
   let p12:=fun hu=>k879 hu
   let p13:=fun hu=>k648 hu p11 p5 p12
   k71 p7 a1 p13
  have k882:c 51 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k831 hu
   let p1:=fun hu=>k870 hu a0
   let p2:=nn (fun hu=>k881 hu p1)
   let p3:=nn (fun hu=>k827 hu)
   let p4:=fun hu=>k858 hu
   let p5:=fun hu=>k860 hu
   let p6:=fun hu=>k879 hu
   let p7:=fun hu=>k880 hu
   let p8:=nn (fun hu=>k645 p2 p3 p4 p5 p6 p7 hu)
   let p9:=fun hu=>k368 p8 hu
   let p10:=nn (fun hu=>k41 p0 p9 hu)
   let p11:=fun hu=>k828 hu
   let p12:=fun hu=>k186 hu p2
   let p13:=nn (fun hu=>k427 p10 hu p11 p12)
   let p14:=fun hu=>k829 hu
   let p15:=fun hu=>k195 p2 hu
   let p16:=nn (fun hu=>k14 hu p6 p15)
   let p17:=fun hu=>k172 p16 hu
   let p18:=nn (fun hu=>k71 p17 p1 hu)
   let p19:=fun hu=>k143 hu p18
   let p20:=fun hu=>k261 p18 hu
   let p21:=fun hu=>k123 p16 hu
   let p22:=fun hu=>k394 hu p1 p21 p15
   let p23:=fun hu=>k862 hu
   let p24:=nn (fun hu=>k67 p5 hu p22)
   let p25:=fun hu=>k191 hu p24
   let p26:=fun hu=>k518 hu p7 p17 p25 p22
   let p27:=fun hu=>k832 hu
   let p28:=fun hu=>k680 p14 p19 p20 p22 p23 p26 a0 p25 p27 hu
   let p29:=fun hu=>k220 p2 hu
   let p30:=nn (fun hu=>k81 hu p28 p29)
   k149 p13 p30
  have k883:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k272 a0 hu
   k882 p0
  have k884:c 10 = 1 → False :=fun a0=>
   let p0:=fun hu=>k830 hu
   let p1:=fun hu=>k292 a0 hu
   let p2:=fun hu=>k883 hu
   k30 p0 p1 p2
  have k885:c 2 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k827 hu)
   let p1:=fun hu=>k858 hu
   let p2:=fun hu=>k860 hu
   let p3:=fun hu=>k879 hu
   let p4:=fun hu=>k880 hu
   let p5:=fun hu=>k884 hu
   k645 a0 p0 p1 p2 p3 p4 p5
  have k886:c 2 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k878 hu
   let p1:=fun hu=>k885 hu
   k4 p0 a0 p1
  have k887:c 30 = 1 → False :=fun a0=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=nn (fun hu=>k881 hu p0)
   k885 p1
  have k888:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k288 a0 hu
   let p1:=nn (fun hu=>k881 hu p0)
   k885 p1
  have k889:c 13 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k886 hu)
   let p1:=fun hu=>k831 hu
   let p2:=fun hu=>k829 hu
   let p3:=fun hu=>k887 hu
   let p4:=nn (fun hu=>k643 p0 p1 p2 p3 a0 hu)
   let p5:=fun hu=>k862 hu
   k651 p4 a0 p3 p1 p5
  have k890:c 34 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k860 hu
   let p1:=fun hu=>k888 hu
   k67 p0 p1 a0
  have k891:False :=
   let p0:=nn (fun hu=>k889 hu)
   let p1:=nn (fun hu=>k890 hu)
   k192 p0 p1
  exact k891
