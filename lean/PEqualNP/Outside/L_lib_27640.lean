import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27640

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

end PEqualNP.Outside.L_lib_27640

open PEqualNP.Outside.L_lib_27640 in
theorem PEqualNP.Outside.L_lib_27640 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 4), (0, 40), (0, 52), (1, 13), (1, 14), (1, 28), (1, 29), (1, 35), (1, 37), (1, 39), (1, 41), (1, 42), (1, 48), (2, 5), (2, 11), (2, 19), (2, 36), (3, 6), (3, 34), (3, 46), (4, 31), (4, 34), (4, 43), (5, 34), (5, 43), (5, 53), (6, 20), (6, 25), (6, 50), (7, 8), (7, 13), (7, 29), (7, 47), (8, 23), (8, 32), (8, 41), (9, 14), (9, 26), (9, 38), (10, 12), (10, 18), (10, 39), (10, 48), (11, 40), (11, 45), (11, 53), (12, 24), (12, 35), (12, 42), (13, 24), (14, 30), (14, 44), (15, 21), (15, 22), (15, 27), (15, 33), (16, 20), (16, 21), (16, 33), (16, 50), (17, 26), (17, 38), (17, 46), (18, 35), (18, 37), (18, 49), (19, 30), (19, 43), (19, 44), (20, 26), (21, 26), (22, 26), (22, 28), (23, 29), (23, 37), (23, 49), (24, 39), (24, 47), (25, 26), (25, 46), (26, 32), (27, 28), (27, 45), (27, 51), (28, 44), (30, 36), (30, 38), (31, 40), (31, 45), (31, 51), (32, 47), (33, 45), (33, 53), (34, 50), (36, 40), (36, 52), (38, 52), (41, 49), (42, 47), (43, 51), (44, 51), (46, 52), (48, 49), (50, 53)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 1) (col0 14) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 4), (0, 40), (0, 52), (1, 13), (1, 14), (1, 28), (1, 29), (1, 35), (1, 37), (1, 39), (1, 41), (1, 42), (1, 48), (2, 5), (2, 11), (2, 19), (2, 36), (3, 6), (3, 34), (3, 46), (4, 31), (4, 34), (4, 43), (5, 34), (5, 43), (5, 53), (6, 20), (6, 25), (6, 50), (7, 8), (7, 13), (7, 29), (7, 47), (8, 23), (8, 32), (8, 41), (9, 14), (9, 26), (9, 38), (10, 12), (10, 18), (10, 39), (10, 48), (11, 40), (11, 45), (11, 53), (12, 24), (12, 35), (12, 42), (13, 24), (14, 30), (14, 44), (15, 21), (15, 22), (15, 27), (15, 33), (16, 20), (16, 21), (16, 33), (16, 50), (17, 26), (17, 38), (17, 46), (18, 35), (18, 37), (18, 49), (19, 30), (19, 43), (19, 44), (20, 26), (21, 26), (22, 26), (22, 28), (23, 29), (23, 37), (23, 49), (24, 39), (24, 47), (25, 26), (25, 46), (26, 32), (27, 28), (27, 45), (27, 51), (28, 44), (30, 36), (30, 38), (31, 40), (31, 45), (31, 51), (32, 47), (33, 45), (33, 53), (34, 50), (36, 40), (36, 52), (38, 52), (41, 49), (42, 47), (43, 51), (44, 51), (46, 52), (48, 49), (50, 53)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 1) (col0 14) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 1 = 0 := perm_left (col0 1) (col0 14)
  have cv0 : c 14 = 1 := perm_right (col0 1) (col0 14) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e104 := (peel h).1
  have k0 : c 1 ≠ 0 → False := fun h => h cu0
  have k1 : c 14 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k4 : c 0 = 1 → c 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 3 = 1 → c 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k8 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k13 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k14 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k15 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k18 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k19 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k20 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k21 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k22 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k23 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k24 : c 16 = 0 → c 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k25 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 16 = 1 → c 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k27 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k28 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k29 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k30 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k31 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k32 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k33 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k34 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k35 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k36 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k37 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k38 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k39 : c 26 = 0 → c 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k40 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k41 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k42 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k43 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k44 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k45 : c 31 = 0 → c 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k47 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k48 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k49 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k51 : c 34 = 0 → c 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k53 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k54 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k56 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k57 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k59 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k60 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k61 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k62 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k63 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k64 : c 43 = 0 → c 43 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k65 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k66 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k67 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k68 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k69 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k70 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k71 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k72 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k73 : c 50 = 0 → c 50 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k74 : c 50 = 1 → c 50 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k75 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k76 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k77 : c 52 = 1 → c 52 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k78 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k79 : c 0 = 0 → c 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k80 : c 0 = 1 → c 3 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k81 : c 0 = 2 → c 3 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k82 : c 0 = 0 → c 4 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k83 : c 0 = 1 → c 4 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k84 : c 0 = 2 → c 4 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k85 : c 0 = 0 → c 40 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k86 : c 0 = 1 → c 40 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k87 : c 0 = 2 → c 40 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k88 : c 0 = 0 → c 52 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k89 : c 0 = 1 → c 52 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k90 : c 0 = 2 → c 52 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k91 : c 1 = 0 → c 13 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k92 : c 1 = 0 → c 28 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k93 : c 1 = 0 → c 29 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k94 : c 1 = 0 → c 35 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k95 : c 1 = 0 → c 37 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k96 : c 1 = 0 → c 39 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k97 : c 1 = 0 → c 41 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k98 : c 1 = 0 → c 42 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k99 : c 1 = 0 → c 48 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k100 : c 2 = 0 → c 5 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k101 : c 2 = 1 → c 5 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k102 : c 2 = 2 → c 5 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k103 : c 2 = 0 → c 11 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k104 : c 2 = 1 → c 11 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k105 : c 2 = 2 → c 11 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k106 : c 2 = 0 → c 19 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k107 : c 2 = 1 → c 19 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k108 : c 2 = 2 → c 19 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k109 : c 2 = 0 → c 36 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k110 : c 2 = 1 → c 36 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k111 : c 2 = 2 → c 36 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k112 : c 3 = 0 → c 6 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k113 : c 3 = 1 → c 6 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k114 : c 3 = 2 → c 6 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k115 : c 3 = 0 → c 34 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k116 : c 3 = 1 → c 34 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k117 : c 3 = 2 → c 34 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k118 : c 3 = 0 → c 46 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k119 : c 3 = 1 → c 46 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k120 : c 3 = 2 → c 46 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k121 : c 4 = 0 → c 31 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k122 : c 4 = 1 → c 31 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k123 : c 4 = 2 → c 31 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k124 : c 4 = 0 → c 34 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k125 : c 4 = 1 → c 34 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k126 : c 4 = 2 → c 34 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k127 : c 4 = 0 → c 43 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k128 : c 4 = 1 → c 43 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k129 : c 4 = 2 → c 43 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k130 : c 5 = 0 → c 34 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k131 : c 5 = 1 → c 34 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k132 : c 5 = 2 → c 34 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k133 : c 5 = 0 → c 43 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k134 : c 5 = 1 → c 43 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k135 : c 5 = 2 → c 43 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k136 : c 5 = 0 → c 53 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k137 : c 5 = 1 → c 53 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k138 : c 5 = 2 → c 53 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k139 : c 6 = 0 → c 20 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k140 : c 6 = 1 → c 20 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k141 : c 6 = 2 → c 20 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k142 : c 6 = 0 → c 25 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k143 : c 6 = 1 → c 25 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k144 : c 6 = 2 → c 25 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k145 : c 6 = 0 → c 50 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k146 : c 6 = 1 → c 50 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k147 : c 6 = 2 → c 50 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k148 : c 7 = 0 → c 8 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k149 : c 7 = 1 → c 8 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k150 : c 7 = 2 → c 8 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k151 : c 7 = 1 → c 13 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k152 : c 7 = 2 → c 13 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k153 : c 7 = 1 → c 29 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k154 : c 7 = 2 → c 29 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k155 : c 7 = 0 → c 47 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k156 : c 7 = 1 → c 47 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k157 : c 7 = 2 → c 47 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k158 : c 8 = 0 → c 23 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k159 : c 8 = 1 → c 23 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k160 : c 8 = 2 → c 23 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k161 : c 8 = 1 → c 32 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k162 : c 8 = 2 → c 32 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k163 : c 8 = 1 → c 41 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k164 : c 8 = 2 → c 41 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k165 : c 9 = 1 → c 14 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k166 : c 9 = 2 → c 26 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k167 : c 9 = 0 → c 38 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k168 : c 10 = 0 → c 12 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k169 : c 10 = 1 → c 12 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k170 : c 10 = 2 → c 12 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k171 : c 10 = 0 → c 18 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k172 : c 10 = 1 → c 18 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k173 : c 10 = 2 → c 18 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k174 : c 10 = 1 → c 39 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k175 : c 10 = 2 → c 39 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k176 : c 10 = 1 → c 48 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k177 : c 10 = 2 → c 48 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k178 : c 11 = 0 → c 40 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k179 : c 11 = 1 → c 40 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k180 : c 11 = 2 → c 40 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k181 : c 11 = 0 → c 45 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k182 : c 11 = 1 → c 45 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k183 : c 11 = 2 → c 45 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k184 : c 11 = 0 → c 53 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k185 : c 11 = 1 → c 53 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k186 : c 11 = 2 → c 53 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k187 : c 12 = 0 → c 24 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k188 : c 12 = 1 → c 24 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k189 : c 12 = 2 → c 24 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k190 : c 12 = 1 → c 35 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k191 : c 12 = 2 → c 35 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k192 : c 12 = 1 → c 42 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k193 : c 12 = 2 → c 42 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k194 : c 13 = 1 → c 24 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k195 : c 13 = 2 → c 24 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k196 : c 14 = 1 → c 30 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k197 : c 14 = 1 → c 44 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k198 : c 15 = 0 → c 21 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k199 : c 15 = 1 → c 21 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k200 : c 15 = 2 → c 21 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k201 : c 15 = 0 → c 22 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k202 : c 15 = 1 → c 22 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k203 : c 15 = 2 → c 22 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k204 : c 15 = 0 → c 27 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k205 : c 15 = 1 → c 27 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k206 : c 15 = 2 → c 27 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k207 : c 15 = 0 → c 33 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k208 : c 15 = 1 → c 33 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k209 : c 15 = 2 → c 33 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k210 : c 16 = 0 → c 20 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k211 : c 16 = 1 → c 20 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k212 : c 16 = 2 → c 20 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k213 : c 16 = 0 → c 21 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k214 : c 16 = 1 → c 21 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k215 : c 16 = 2 → c 21 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k216 : c 16 = 0 → c 33 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k217 : c 16 = 1 → c 33 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k218 : c 16 = 2 → c 33 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k219 : c 16 = 0 → c 50 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k220 : c 16 = 1 → c 50 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k221 : c 16 = 2 → c 50 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k222 : c 17 = 1 → c 26 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k223 : c 17 = 2 → c 26 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k224 : c 17 = 0 → c 38 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k225 : c 17 = 1 → c 38 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k226 : c 17 = 2 → c 38 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k227 : c 17 = 0 → c 46 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k228 : c 17 = 2 → c 46 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k229 : c 18 = 1 → c 35 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k230 : c 18 = 2 → c 35 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k231 : c 18 = 1 → c 37 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k232 : c 18 = 2 → c 37 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k233 : c 18 = 0 → c 49 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k234 : c 18 = 1 → c 49 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k235 : c 18 = 2 → c 49 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k236 : c 19 = 0 → c 30 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k237 : c 19 = 2 → c 30 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k238 : c 19 = 0 → c 43 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k239 : c 19 = 1 → c 43 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k240 : c 19 = 2 → c 43 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k241 : c 19 = 0 → c 44 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k242 : c 19 = 2 → c 44 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k243 : c 20 = 1 → c 26 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k244 : c 20 = 2 → c 26 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k245 : c 21 = 1 → c 26 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k246 : c 21 = 2 → c 26 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k247 : c 22 = 1 → c 26 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k248 : c 22 = 2 → c 26 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k249 : c 22 = 1 → c 28 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k250 : c 22 = 2 → c 28 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k251 : c 23 = 1 → c 29 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k252 : c 23 = 2 → c 29 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k253 : c 23 = 1 → c 37 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k254 : c 23 = 2 → c 37 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k255 : c 23 = 0 → c 49 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k256 : c 23 = 1 → c 49 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k257 : c 23 = 2 → c 49 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k258 : c 24 = 1 → c 39 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k259 : c 24 = 2 → c 39 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k260 : c 24 = 0 → c 47 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k261 : c 24 = 1 → c 47 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k262 : c 24 = 2 → c 47 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k263 : c 25 = 1 → c 26 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k264 : c 25 = 2 → c 26 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k265 : c 25 = 0 → c 46 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k266 : c 25 = 1 → c 46 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k267 : c 25 = 2 → c 46 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k268 : c 26 = 0 → c 32 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k269 : c 27 = 1 → c 28 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k270 : c 27 = 2 → c 28 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k271 : c 27 = 0 → c 45 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k272 : c 27 = 1 → c 45 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k273 : c 27 = 2 → c 45 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k274 : c 27 = 0 → c 51 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k275 : c 27 = 1 → c 51 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k276 : c 27 = 2 → c 51 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k277 : c 28 = 2 → c 44 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k278 : c 30 = 0 → c 36 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k279 : c 30 = 2 → c 36 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k280 : c 30 = 0 → c 38 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k281 : c 30 = 2 → c 38 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k282 : c 31 = 0 → c 40 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k283 : c 31 = 1 → c 40 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k284 : c 31 = 2 → c 40 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k285 : c 31 = 0 → c 45 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k286 : c 31 = 1 → c 45 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k287 : c 31 = 2 → c 45 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k288 : c 31 = 0 → c 51 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k289 : c 31 = 1 → c 51 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k290 : c 31 = 2 → c 51 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k291 : c 32 = 1 → c 47 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k292 : c 32 = 2 → c 47 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k293 : c 33 = 0 → c 45 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k294 : c 33 = 1 → c 45 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k295 : c 33 = 2 → c 45 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k296 : c 33 = 0 → c 53 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k297 : c 33 = 1 → c 53 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k298 : c 33 = 2 → c 53 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k299 : c 34 = 0 → c 50 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k300 : c 34 = 1 → c 50 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k301 : c 34 = 2 → c 50 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k302 : c 36 = 0 → c 40 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k303 : c 36 = 1 → c 40 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k304 : c 36 = 2 → c 40 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k305 : c 36 = 0 → c 52 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k306 : c 36 = 1 → c 52 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k307 : c 36 = 2 → c 52 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k308 : c 38 = 1 → c 52 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k309 : c 38 = 2 → c 52 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k310 : c 41 = 1 → c 49 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k311 : c 41 = 2 → c 49 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k312 : c 42 = 1 → c 47 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k313 : c 42 = 2 → c 47 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k314 : c 43 = 0 → c 51 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k315 : c 43 = 1 → c 51 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k316 : c 43 = 2 → c 51 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k317 : c 44 = 0 → c 51 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k318 : c 44 = 2 → c 51 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k319 : c 46 = 0 → c 52 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k320 : c 46 = 1 → c 52 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k321 : c 46 = 2 → c 52 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k322 : c 48 = 1 → c 49 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k323 : c 48 = 2 → c 49 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k324 : c 50 = 0 → c 53 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k325 : c 50 = 1 → c 53 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k326 : c 50 = 2 → c 53 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k327:c 13 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k91 p0 a0
  have k328:c 28 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k92 p0 a0
  have k329:c 29 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k93 p0 a0
  have k330:c 35 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k94 p0 a0
  have k331:c 37 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k95 p0 a0
  have k332:c 39 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k96 p0 a0
  have k333:c 41 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k97 p0 a0
  have k334:c 42 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k98 p0 a0
  have k335:c 48 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k99 p0 a0
  have k336:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k165 a0 p0
  have k337:c 30 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k196 p0 a0
  have k338:c 44 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k197 p0 a0
  have k339:c 43 = 1 → c 19 ≠ 0 → c 36 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k337 hu
   let p1:=fun hu=>k239 hu a0
   let p2:=nn (fun hu=>k29 a1 p1 hu)
   let p3:=fun hu=>k237 p2 hu
   let p4:=nn (fun hu=>k43 hu p0 p3)
   let p5:=fun hu=>k278 p4 hu
   let p6:=fun hu=>k134 hu a0
   let p7:=nn (fun hu=>k9 hu p6 a3)
   let p8:=fun hu=>k100 hu p7
   let p9:=fun hu=>k108 hu p2
   let p10:=nn (fun hu=>k5 p8 hu p9)
   let p11:=fun hu=>k110 p10 hu
   k53 p5 p11 a2
  have k340:c 10 = 0 → c 12 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k171 a0 hu
   let p2:=nn (fun hu=>k28 p1 hu a2)
   let p3:=fun hu=>k229 p2 hu
   let p4:=fun hu=>k168 a0 hu
   let p5:=nn (fun hu=>k19 p4 a1 hu)
   let p6:=fun hu=>k191 p5 hu
   k52 p0 p3 p6
  have k341:c 47 = 2 → c 49 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k313 hu a0
   let p2:=nn (fun hu=>k62 p0 hu p1)
   let p3:=fun hu=>k192 hu p2
   let p4:=fun hu=>k235 hu a1
   let p5:=fun hu=>k340 hu p3 p4
   let p6:=fun hu=>k335 hu
   let p7:=fun hu=>k323 hu a1
   let p8:=nn (fun hu=>k70 p6 hu p7)
   let p9:=fun hu=>k176 hu p8
   let p10:=nn (fun hu=>k15 p5 p9 hu)
   let p11:=fun hu=>k170 p10 hu
   let p12:=nn (fun hu=>k19 hu p3 p11)
   let p13:=fun hu=>k187 p12 hu
   let p14:=fun hu=>k332 hu
   let p15:=fun hu=>k175 p10 hu
   let p16:=nn (fun hu=>k58 p14 hu p15)
   let p17:=fun hu=>k258 hu p16
   let p18:=fun hu=>k262 hu a0
   k35 p13 p17 p18
  have k342:c 7 = 2 → c 49 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k311 hu a1
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k163 hu p2
   let p4:=fun hu=>k150 a0 hu
   let p5:=nn (fun hu=>k13 hu p3 p4)
   let p6:=fun hu=>k329 hu
   let p7:=fun hu=>k154 a0 hu
   let p8:=nn (fun hu=>k42 p6 hu p7)
   let p9:=fun hu=>k251 hu p8
   let p10:=fun hu=>k257 hu a1
   let p11:=nn (fun hu=>k34 hu p9 p10)
   k158 p5 p11
  have k343:c 34 = 2 → c 3 ≠ 1 → c 4 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k117 hu a0
   let p1:=nn (fun hu=>k6 hu a1 p0)
   let p2:=fun hu=>k79 hu p1
   let p3:=fun hu=>k126 hu a0
   let p4:=nn (fun hu=>k8 a2 hu p3)
   let p5:=fun hu=>k83 hu p4
   k2 p2 p5 a3
  have k344:c 46 = 1 → c 26 ≠ 0 → c 50 = 1 → c 4 ≠ 0 → c 27 ≠ 2 → c 0 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k220 hu a2
   let p2:=fun hu=>k146 hu a2
   let p3:=fun hu=>k300 hu a2
   let p4:=fun hu=>k119 hu a0
   let p5:=fun hu=>k343 hu p4 a3 a5
   let p6:=nn (fun hu=>k50 hu p3 p5)
   let p7:=fun hu=>k115 hu p6
   let p8:=nn (fun hu=>k6 p7 p4 hu)
   let p9:=fun hu=>k114 p8 hu
   let p10:=nn (fun hu=>k11 hu p2 p9)
   let p11:=fun hu=>k139 p10 hu
   let p12:=fun hu=>k142 p10 hu
   let p13:=fun hu=>k266 hu a0
   let p14:=nn (fun hu=>k36 p12 p13 hu)
   let p15:=fun hu=>k264 p14 hu
   let p16:=nn (fun hu=>k38 a1 hu p15)
   let p17:=fun hu=>k243 hu p16
   let p18:=nn (fun hu=>k30 p11 p17 hu)
   let p19:=fun hu=>k212 hu p18
   let p20:=nn (fun hu=>k23 hu p1 p19)
   let p21:=fun hu=>k216 p20 hu
   let p22:=nn (fun hu=>k47 p21 hu a6)
   let p23:=fun hu=>k208 hu p22
   let p24:=fun hu=>k213 p20 hu
   let p25:=fun hu=>k245 hu p16
   let p26:=nn (fun hu=>k32 p24 p25 hu)
   let p27:=fun hu=>k200 hu p26
   let p28:=nn (fun hu=>k21 hu p23 p27)
   let p29:=fun hu=>k204 p28 hu
   let p30:=nn (fun hu=>k40 p29 hu a4)
   let p31:=fun hu=>k269 p30 hu
   let p32:=fun hu=>k201 p28 hu
   let p33:=fun hu=>k247 hu p16
   let p34:=nn (fun hu=>k33 p32 p33 hu)
   let p35:=fun hu=>k250 p34 hu
   k41 p0 p31 p35
  have k345:c 26 = 1 → c 21 ≠ 2 → c 20 ≠ 0 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k245 hu a0
   let p1:=nn (fun hu=>k32 hu p0 a1)
   let p2:=fun hu=>k213 hu p1
   let p3:=fun hu=>k243 hu a0
   let p4:=nn (fun hu=>k30 a2 p3 hu)
   let p5:=fun hu=>k212 hu p4
   k23 p2 a3 p5
  have k346:c 26 = 2 → c 17 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k336 hu
   let p1:=fun hu=>k166 hu a0
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k223 hu a0
   let p5:=nn (fun hu=>k27 a1 hu p4)
   let p6:=fun hu=>k225 p5 hu
   k56 p3 p6 a2
  have k347:c 15 = 0 → c 22 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k204 a0 hu
   let p2:=nn (fun hu=>k40 p1 hu a2)
   let p3:=fun hu=>k269 p2 hu
   let p4:=fun hu=>k201 a0 hu
   let p5:=nn (fun hu=>k33 p4 a1 hu)
   let p6:=fun hu=>k250 p5 hu
   k41 p0 p3 p6
  have k348:c 21 = 2 → c 15 ≠ 0 → c 16 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k215 hu a0
   let p1:=nn (fun hu=>k23 hu a2 p0)
   let p2:=fun hu=>k216 p1 hu
   let p3:=fun hu=>k200 hu a0
   let p4:=nn (fun hu=>k21 a1 hu p3)
   let p5:=fun hu=>k208 p4 hu
   k47 p2 p5 a3
  have k349:c 26 ≠ 0 → c 50 = 1 → c 4 ≠ 0 → c 27 ≠ 2 → c 52 = 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k146 hu a1
   let p1:=fun hu=>k90 hu a4
   let p2:=fun hu=>k344 hu a0 a1 a2 a3 p1 a5
   let p3:=fun hu=>k321 hu a4
   let p4:=nn (fun hu=>k68 hu p2 p3)
   let p5:=fun hu=>k265 hu p4
   let p6:=fun hu=>k227 hu p4
   let p7:=fun hu=>k309 hu a4
   let p8:=fun hu=>k346 hu p6 p7
   let p9:=nn (fun hu=>k38 a0 hu p8)
   let p10:=fun hu=>k263 hu p9
   let p11:=nn (fun hu=>k36 p5 p10 hu)
   let p12:=fun hu=>k144 hu p11
   let p13:=nn (fun hu=>k11 hu p0 p12)
   let p14:=fun hu=>k247 hu p9
   let p15:=fun hu=>k347 hu p14 a3
   let p16:=fun hu=>k220 hu a1
   let p17:=fun hu=>k348 hu p15 p16 a5
   let p18:=nn (fun hu=>k345 p9 p17 hu p16)
   k139 p13 p18
  have k350:c 7 = 0 → c 49 = 2 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k148 a0 hu
   let p1:=fun hu=>k333 hu
   let p2:=fun hu=>k311 hu a1
   let p3:=nn (fun hu=>k61 p1 hu p2)
   let p4:=fun hu=>k163 hu p3
   let p5:=nn (fun hu=>k13 p0 p4 hu)
   let p6:=fun hu=>k155 a0 hu
   let p7:=fun hu=>k341 hu a1
   let p8:=nn (fun hu=>k69 p6 hu p7)
   let p9:=fun hu=>k291 hu p8
   let p10:=nn (fun hu=>k46 a2 p9 hu)
   k162 p5 p10
  have k351:c 49 = 2 → c 32 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k350 hu a0 a1
   let p1:=fun hu=>k342 hu a0
   let p2:=nn (fun hu=>k12 p0 hu p1)
   let p3:=fun hu=>k156 p2 hu
   let p4:=fun hu=>k341 hu a0
   let p5:=nn (fun hu=>k69 hu p3 p4)
   let p6:=fun hu=>k260 hu p5
   let p7:=fun hu=>k327 hu
   let p8:=fun hu=>k151 p2 hu
   let p9:=nn (fun hu=>k20 p7 p8 hu)
   let p10:=fun hu=>k195 p9 hu
   let p11:=nn (fun hu=>k35 p6 hu p10)
   let p12:=fun hu=>k188 hu p11
   let p13:=fun hu=>k235 hu a0
   let p14:=fun hu=>k340 hu p12 p13
   let p15:=fun hu=>k335 hu
   let p16:=fun hu=>k323 hu a0
   let p17:=nn (fun hu=>k70 p15 hu p16)
   let p18:=fun hu=>k176 hu p17
   let p19:=nn (fun hu=>k15 p14 p18 hu)
   let p20:=fun hu=>k332 hu
   let p21:=fun hu=>k258 p11 hu
   let p22:=nn (fun hu=>k58 p20 p21 hu)
   k175 p19 p22
  have k352:c 49 = 1 → c 7 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k149 a1 hu
   let p1:=fun hu=>k333 hu
   let p2:=fun hu=>k310 hu a0
   let p3:=nn (fun hu=>k61 p1 p2 hu)
   let p4:=fun hu=>k164 hu p3
   let p5:=nn (fun hu=>k13 hu p0 p4)
   let p6:=fun hu=>k256 hu a0
   let p7:=fun hu=>k329 hu
   let p8:=fun hu=>k153 a1 hu
   let p9:=nn (fun hu=>k42 p7 p8 hu)
   let p10:=fun hu=>k252 hu p9
   let p11:=nn (fun hu=>k34 hu p6 p10)
   k158 p5 p11
  have k353:c 24 = 1 → c 10 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k188 hu a0
   let p1:=fun hu=>k340 hu p0 a2
   let p2:=nn (fun hu=>k15 p1 a1 hu)
   let p3:=fun hu=>k332 hu
   let p4:=fun hu=>k258 a0 hu
   let p5:=nn (fun hu=>k58 p3 p4 hu)
   k175 p2 p5
  have k354:c 7 = 1 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k352 hu a0
   let p2:=nn (fun hu=>k71 hu p1 a1)
   let p3:=fun hu=>k233 hu p2
   let p4:=fun hu=>k331 hu
   let p5:=fun hu=>k255 hu p2
   let p6:=fun hu=>k329 hu
   let p7:=fun hu=>k153 a0 hu
   let p8:=nn (fun hu=>k42 p6 p7 hu)
   let p9:=fun hu=>k252 hu p8
   let p10:=nn (fun hu=>k34 p5 hu p9)
   let p11:=fun hu=>k253 p10 hu
   let p12:=nn (fun hu=>k55 p4 p11 hu)
   let p13:=fun hu=>k232 hu p12
   let p14:=nn (fun hu=>k28 p3 hu p13)
   let p15:=fun hu=>k172 hu p14
   let p16:=fun hu=>k353 hu p15 p13
   let p17:=fun hu=>k327 hu
   let p18:=fun hu=>k151 a0 hu
   let p19:=nn (fun hu=>k20 p17 p18 hu)
   let p20:=fun hu=>k195 p19 hu
   let p21:=nn (fun hu=>k35 hu p16 p20)
   let p22:=fun hu=>k187 hu p21
   let p23:=fun hu=>k330 hu
   let p24:=fun hu=>k229 p14 hu
   let p25:=nn (fun hu=>k52 p23 p24 hu)
   let p26:=fun hu=>k191 hu p25
   let p27:=nn (fun hu=>k19 p22 hu p26)
   let p28:=fun hu=>k192 p27 hu
   let p29:=fun hu=>k260 p21 hu
   let p30:=fun hu=>k156 a0 hu
   let p31:=nn (fun hu=>k69 p29 p30 hu)
   let p32:=fun hu=>k313 hu p31
   k62 p0 p28 p32
  have k355:c 18 = 1 → c 23 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=nn (fun hu=>k71 hu p0 a2)
   let p2:=fun hu=>k255 hu p1
   let p3:=fun hu=>k331 hu
   let p4:=fun hu=>k231 a0 hu
   let p5:=nn (fun hu=>k55 p3 p4 hu)
   let p6:=fun hu=>k254 hu p5
   k34 p2 a1 p6
  have k356:c 12 = 1 → c 18 ≠ 2 → c 7 = 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k148 a2 hu
   let p2:=fun hu=>k155 a2 hu
   let p3:=fun hu=>k334 hu
   let p4:=fun hu=>k192 a0 hu
   let p5:=nn (fun hu=>k62 p3 p4 hu)
   let p6:=fun hu=>k313 p5 hu
   let p7:=nn (fun hu=>k69 p2 hu p6)
   let p8:=fun hu=>k291 hu p7
   let p9:=nn (fun hu=>k46 a3 p8 hu)
   let p10:=fun hu=>k162 hu p9
   let p11:=nn (fun hu=>k13 p1 hu p10)
   let p12:=fun hu=>k159 p11 hu
   let p13:=fun hu=>k351 hu a3
   let p14:=fun hu=>k355 hu p12 p13
   let p15:=nn (fun hu=>k28 hu p14 a1)
   let p16:=fun hu=>k233 p15 hu
   let p17:=nn (fun hu=>k71 p16 hu p13)
   let p18:=fun hu=>k322 hu p17
   let p19:=fun hu=>k171 hu p15
   let p20:=fun hu=>k169 hu a0
   let p21:=nn (fun hu=>k15 p19 p20 hu)
   let p22:=fun hu=>k177 p21 hu
   k70 p0 p18 p22
  have k357:c 49 = 1 → c 18 ≠ 2 → c 7 = 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k155 a2 hu
   let p1:=fun hu=>k148 a2 hu
   let p2:=fun hu=>k333 hu
   let p3:=fun hu=>k310 hu a0
   let p4:=nn (fun hu=>k61 p2 p3 hu)
   let p5:=fun hu=>k164 hu p4
   let p6:=nn (fun hu=>k13 p1 hu p5)
   let p7:=fun hu=>k161 p6 hu
   let p8:=nn (fun hu=>k46 a3 p7 hu)
   let p9:=fun hu=>k292 p8 hu
   let p10:=nn (fun hu=>k69 p0 hu p9)
   let p11:=fun hu=>k261 hu p10
   let p12:=fun hu=>k332 hu
   let p13:=fun hu=>k234 hu a0
   let p14:=nn (fun hu=>k28 hu p13 a1)
   let p15:=fun hu=>k171 hu p14
   let p16:=fun hu=>k335 hu
   let p17:=fun hu=>k322 hu a0
   let p18:=nn (fun hu=>k70 p16 p17 hu)
   let p19:=fun hu=>k177 hu p18
   let p20:=nn (fun hu=>k15 p15 hu p19)
   let p21:=fun hu=>k174 p20 hu
   let p22:=nn (fun hu=>k58 p12 p21 hu)
   let p23:=fun hu=>k259 hu p22
   let p24:=nn (fun hu=>k35 hu p11 p23)
   let p25:=fun hu=>k187 hu p24
   let p26:=fun hu=>k356 hu a1 a2 a3
   let p27:=fun hu=>k334 hu
   let p28:=fun hu=>k312 hu p10
   let p29:=nn (fun hu=>k62 p27 p28 hu)
   let p30:=fun hu=>k193 hu p29
   k19 p25 p26 p30
  have k358:c 18 ≠ 2 → c 7 = 0 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k155 a1 hu
   let p1:=fun hu=>k148 a1 hu
   let p2:=fun hu=>k357 hu a0 a1 a2
   let p3:=fun hu=>k351 hu a2
   let p4:=nn (fun hu=>k71 hu p2 p3)
   let p5:=fun hu=>k233 hu p4
   let p6:=nn (fun hu=>k28 p5 hu a0)
   let p7:=nn (fun hu=>k355 p6 hu p3)
   let p8:=fun hu=>k159 hu p7
   let p9:=nn (fun hu=>k13 p1 p8 hu)
   let p10:=fun hu=>k162 p9 hu
   let p11:=nn (fun hu=>k46 a2 hu p10)
   let p12:=fun hu=>k291 p11 hu
   let p13:=fun hu=>k356 hu a0 a1 a2
   let p14:=fun hu=>k340 hu p13 a0
   let p15:=fun hu=>k172 hu p6
   let p16:=nn (fun hu=>k15 p14 p15 hu)
   let p17:=fun hu=>k170 p16 hu
   let p18:=nn (fun hu=>k19 hu p13 p17)
   let p19:=fun hu=>k187 p18 hu
   let p20:=fun hu=>k353 hu p15 a0
   let p21:=nn (fun hu=>k35 p19 p20 hu)
   let p22:=fun hu=>k262 p21 hu
   k69 p0 p12 p22
  have k359:c 47 = 1 → c 18 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k330 hu
   let p2:=fun hu=>k230 a1 hu
   let p3:=nn (fun hu=>k52 p1 hu p2)
   let p4:=fun hu=>k190 hu p3
   let p5:=fun hu=>k334 hu
   let p6:=fun hu=>k312 hu a0
   let p7:=nn (fun hu=>k62 p5 p6 hu)
   let p8:=fun hu=>k193 hu p7
   let p9:=nn (fun hu=>k19 hu p4 p8)
   let p10:=fun hu=>k168 hu p9
   let p11:=fun hu=>k173 hu a1
   let p12:=nn (fun hu=>k15 p10 hu p11)
   let p13:=fun hu=>k174 p12 hu
   let p14:=fun hu=>k187 p9 hu
   let p15:=fun hu=>k261 hu a0
   let p16:=nn (fun hu=>k35 p14 p15 hu)
   let p17:=fun hu=>k259 p16 hu
   k58 p0 p13 p17
  have k360:c 7 = 0 → c 32 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k331 hu
   let p1:=nn (fun hu=>k358 hu a0 a1)
   let p2:=fun hu=>k232 p1 hu
   let p3:=nn (fun hu=>k55 p0 hu p2)
   let p4:=fun hu=>k253 hu p3
   let p5:=fun hu=>k148 a0 hu
   let p6:=fun hu=>k155 a0 hu
   let p7:=fun hu=>k359 hu p1
   let p8:=nn (fun hu=>k69 p6 p7 hu)
   let p9:=fun hu=>k292 hu p8
   let p10:=nn (fun hu=>k46 a1 hu p9)
   let p11:=fun hu=>k161 hu p10
   let p12:=nn (fun hu=>k13 p5 p11 hu)
   let p13:=fun hu=>k160 p12 hu
   let p14:=nn (fun hu=>k34 hu p4 p13)
   let p15:=fun hu=>k255 p14 hu
   let p16:=fun hu=>k333 hu
   let p17:=fun hu=>k164 p12 hu
   let p18:=nn (fun hu=>k61 p16 hu p17)
   let p19:=fun hu=>k310 p18 hu
   let p20:=fun hu=>k351 hu a1
   k71 p15 p19 p20
  have k361:c 18 = 2 → c 7 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k230 a0 hu
   let p2:=nn (fun hu=>k52 p0 hu p1)
   let p3:=fun hu=>k190 hu p2
   let p4:=fun hu=>k359 hu a0
   let p5:=fun hu=>k157 a1 hu
   let p6:=nn (fun hu=>k69 hu p4 p5)
   let p7:=fun hu=>k260 hu p6
   let p8:=fun hu=>k327 hu
   let p9:=fun hu=>k152 a1 hu
   let p10:=nn (fun hu=>k20 p8 hu p9)
   let p11:=fun hu=>k194 p10 hu
   let p12:=nn (fun hu=>k35 p7 p11 hu)
   let p13:=fun hu=>k189 hu p12
   let p14:=nn (fun hu=>k19 hu p3 p13)
   let p15:=fun hu=>k168 hu p14
   let p16:=fun hu=>k332 hu
   let p17:=fun hu=>k259 p12 hu
   let p18:=nn (fun hu=>k58 p16 hu p17)
   let p19:=fun hu=>k174 hu p18
   let p20:=fun hu=>k173 hu a0
   k15 p15 p19 p20
  have k362:c 32 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k327 hu
   let p2:=fun hu=>k360 hu a0
   let p3:=fun hu=>k351 hu a0
   let p4:=fun hu=>k354 hu p3
   let p5:=nn (fun hu=>k12 p2 p4 hu)
   let p6:=fun hu=>k152 p5 hu
   let p7:=nn (fun hu=>k20 p1 hu p6)
   let p8:=fun hu=>k194 p7 hu
   let p9:=fun hu=>k332 hu
   let p10:=fun hu=>k329 hu
   let p11:=fun hu=>k154 p5 hu
   let p12:=nn (fun hu=>k42 p10 hu p11)
   let p13:=fun hu=>k251 hu p12
   let p14:=fun hu=>k355 hu p13 p3
   let p15:=fun hu=>k361 hu p5
   let p16:=nn (fun hu=>k28 hu p14 p15)
   let p17:=fun hu=>k171 hu p16
   let p18:=fun hu=>k335 hu
   let p19:=fun hu=>k233 p16 hu
   let p20:=nn (fun hu=>k71 p19 hu p3)
   let p21:=fun hu=>k322 hu p20
   let p22:=nn (fun hu=>k70 p18 p21 hu)
   let p23:=fun hu=>k177 hu p22
   let p24:=nn (fun hu=>k15 p17 hu p23)
   let p25:=fun hu=>k174 p24 hu
   let p26:=nn (fun hu=>k58 p9 p25 hu)
   let p27:=fun hu=>k259 hu p26
   let p28:=nn (fun hu=>k35 hu p8 p27)
   let p29:=fun hu=>k260 p28 hu
   let p30:=fun hu=>k157 p5 hu
   let p31:=nn (fun hu=>k69 p29 hu p30)
   let p32:=fun hu=>k312 hu p31
   let p33:=fun hu=>k187 hu p28
   let p34:=fun hu=>k169 p24 hu
   let p35:=nn (fun hu=>k19 p33 p34 hu)
   let p36:=fun hu=>k193 p35 hu
   k62 p0 p32 p36
  have k363:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k268 a0 hu
   k362 p0
  have k364:c 51 = 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k338 hu
   let p2:=fun hu=>k318 hu a0
   let p3:=nn (fun hu=>k65 hu p1 p2)
   let p4:=fun hu=>k241 hu p3
   let p5:=fun hu=>k307 hu a1
   let p6:=fun hu=>k138 hu a2
   let p7:=fun hu=>k339 hu p4 p5 p6
   let p8:=fun hu=>k316 hu a0
   let p9:=nn (fun hu=>k63 hu p7 p8)
   let p10:=fun hu=>k127 hu p9
   let p11:=fun hu=>k276 hu a0
   let p12:=fun hu=>k298 hu a2
   let p13:=fun hu=>k349 p0 hu p10 p11 a1 p12
   let p14:=fun hu=>k326 hu a2
   let p15:=nn (fun hu=>k72 hu p13 p14)
   let p16:=fun hu=>k299 hu p15
   let p17:=fun hu=>k133 hu p9
   let p18:=nn (fun hu=>k9 p17 hu p6)
   let p19:=fun hu=>k131 p18 hu
   let p20:=nn (fun hu=>k50 p16 p19 hu)
   let p21:=fun hu=>k90 hu a1
   let p22:=nn (fun hu=>k343 p20 hu p10 p21)
   let p23:=fun hu=>k119 p22 hu
   let p24:=fun hu=>k321 hu a1
   let p25:=nn (fun hu=>k68 hu p23 p24)
   let p26:=fun hu=>k265 hu p25
   let p27:=fun hu=>k145 hu p15
   let p28:=fun hu=>k113 p22 hu
   let p29:=nn (fun hu=>k11 p27 p28 hu)
   let p30:=fun hu=>k144 p29 hu
   let p31:=nn (fun hu=>k36 p26 hu p30)
   let p32:=fun hu=>k227 hu p25
   let p33:=fun hu=>k309 hu a1
   let p34:=fun hu=>k346 hu p32 p33
   let p35:=nn (fun hu=>k38 p0 hu p34)
   k263 p31 p35
  have k365:c 43 = 0 → c 3 ≠ 1 → c 34 ≠ 0 → c 0 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k133 hu a0
   let p1:=nn (fun hu=>k9 p0 hu a4)
   let p2:=fun hu=>k127 hu a0
   let p3:=fun hu=>k343 hu a1 p2 a3
   let p4:=nn (fun hu=>k50 a2 hu p3)
   k131 p1 p4
  have k366:c 43 = 1 → c 27 ≠ 2 → c 51 ≠ 2 → c 36 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k315 a0 hu
   let p2:=nn (fun hu=>k75 hu p1 a2)
   let p3:=fun hu=>k274 hu p2
   let p4:=nn (fun hu=>k40 p3 hu a1)
   let p5:=fun hu=>k269 p4 hu
   let p6:=nn (fun hu=>k339 a0 hu a3 a4)
   let p7:=fun hu=>k241 p6 hu
   let p8:=fun hu=>k338 hu
   let p9:=nn (fun hu=>k65 p7 p8 hu)
   let p10:=fun hu=>k277 hu p9
   k41 p0 p5 p10
  have k367:c 4 ≠ 0 → c 4 ≠ 2 → c 3 ≠ 1 → c 34 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k8 a0 hu a1)
   let p1:=fun hu=>k125 p0 hu
   let p2:=fun hu=>k343 hu a2 a0 a4
   k50 a3 p1 p2
  have k368:c 27 = 0 → c 40 ≠ 1 → c 31 ≠ 0 → c 51 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=nn (fun hu=>k75 p0 hu a3)
   let p2:=fun hu=>k289 hu p1
   let p3:=nn (fun hu=>k44 a2 p2 hu)
   let p4:=fun hu=>k284 p3 hu
   let p5:=nn (fun hu=>k59 hu a1 p4)
   let p6:=fun hu=>k178 hu p5
   let p7:=fun hu=>k271 a0 hu
   let p8:=fun hu=>k287 p3 hu
   let p9:=nn (fun hu=>k66 p7 hu p8)
   let p10:=fun hu=>k182 hu p9
   k16 p6 p10 a4
  have k369:c 27 = 1 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a1)
   let p2:=fun hu=>k317 hu p1
   let p3:=fun hu=>k338 hu
   let p4:=fun hu=>k328 hu
   let p5:=fun hu=>k269 a0 hu
   let p6:=nn (fun hu=>k41 p4 p5 hu)
   let p7:=fun hu=>k277 p6 hu
   k65 p2 p3 p7
  have k370:c 4 = 0 → c 27 = 0 → c 51 ≠ 2 → c 0 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k82 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a3)
   let p2:=fun hu=>k121 a0 hu
   let p3:=nn (fun hu=>k368 a1 hu p2 a2 a4)
   k86 p1 p3
  have k371:c 3 ≠ 1 → c 34 ≠ 0 → c 4 ≠ 0 → c 43 ≠ 1 → c 0 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k367 a2 hu a0 a1 a4)
   let p1:=fun hu=>k365 hu a0 a1 a4 a5
   let p2:=nn (fun hu=>k63 p1 a3 hu)
   k129 p0 p2
  have k372:c 27 ≠ 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k364 hu a1 a2
   let p2:=fun hu=>k369 hu p1
   let p3:=nn (fun hu=>k40 hu p2 a0)
   let p4:=fun hu=>k90 hu a1
   let p5:=fun hu=>k186 hu a2
   let p6:=fun hu=>k370 hu p3 p1 p4 p5
   let p7:=fun hu=>k298 hu a2
   let p8:=fun hu=>k349 p0 hu p6 a0 a1 p7
   let p9:=fun hu=>k326 hu a2
   let p10:=nn (fun hu=>k72 hu p8 p9)
   let p11:=fun hu=>k299 hu p10
   let p12:=fun hu=>k307 hu a1
   let p13:=fun hu=>k138 hu a2
   let p14:=fun hu=>k366 hu a0 p1 p12 p13
   let p15:=nn (fun hu=>k371 hu p11 p6 p14 p4 p13)
   let p16:=fun hu=>k119 p15 hu
   let p17:=fun hu=>k321 hu a1
   let p18:=nn (fun hu=>k68 hu p16 p17)
   let p19:=fun hu=>k265 hu p18
   let p20:=fun hu=>k145 hu p10
   let p21:=fun hu=>k113 p15 hu
   let p22:=nn (fun hu=>k11 p20 p21 hu)
   let p23:=fun hu=>k144 p22 hu
   let p24:=nn (fun hu=>k36 p19 hu p23)
   let p25:=fun hu=>k227 hu p18
   let p26:=fun hu=>k309 hu a1
   let p27:=fun hu=>k346 hu p25 p26
   let p28:=nn (fun hu=>k38 p0 hu p27)
   k263 p24 p28
  have k373:c 3 = 1 → c 4 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k119 a0 hu
   let p3:=fun hu=>k321 hu a2
   let p4:=nn (fun hu=>k68 hu p2 p3)
   let p5:=fun hu=>k227 hu p4
   let p6:=fun hu=>k309 hu a2
   let p7:=fun hu=>k346 hu p5 p6
   let p8:=nn (fun hu=>k38 p1 hu p7)
   let p9:=fun hu=>k113 a0 hu
   let p10:=fun hu=>k265 hu p4
   let p11:=fun hu=>k263 hu p8
   let p12:=nn (fun hu=>k36 p10 p11 hu)
   let p13:=fun hu=>k144 hu p12
   let p14:=nn (fun hu=>k11 hu p9 p13)
   let p15:=fun hu=>k139 p14 hu
   let p16:=fun hu=>k145 p14 hu
   let p17:=fun hu=>k326 hu a3
   let p18:=nn (fun hu=>k72 p16 hu p17)
   let p19:=fun hu=>k220 hu p18
   let p20:=nn (fun hu=>k345 p8 hu p15 p19)
   let p21:=fun hu=>k298 hu a3
   let p22:=nn (fun hu=>k348 p20 hu p19 p21)
   let p23:=fun hu=>k207 p22 hu
   let p24:=nn (fun hu=>k47 p23 hu p21)
   let p25:=fun hu=>k294 p24 hu
   let p26:=nn (fun hu=>k372 hu a2 a3)
   let p27:=fun hu=>k273 p26 hu
   let p28:=nn (fun hu=>k66 hu p25 p27)
   let p29:=fun hu=>k285 hu p28
   let p30:=fun hu=>k80 hu a0
   let p31:=fun hu=>k90 hu a2
   let p32:=nn (fun hu=>k2 hu p30 p31)
   let p33:=fun hu=>k85 p32 hu
   let p34:=fun hu=>k181 hu p28
   let p35:=fun hu=>k186 hu a3
   let p36:=nn (fun hu=>k16 p34 hu p35)
   let p37:=fun hu=>k179 p36 hu
   let p38:=nn (fun hu=>k59 p33 p37 hu)
   let p39:=fun hu=>k284 hu p38
   let p40:=nn (fun hu=>k44 p29 hu p39)
   let p41:=fun hu=>k122 hu p40
   let p42:=nn (fun hu=>k8 a1 p41 hu)
   let p43:=fun hu=>k126 p42 hu
   let p44:=nn (fun hu=>k50 hu p0 p43)
   let p45:=fun hu=>k130 hu p44
   let p46:=fun hu=>k289 p40 hu
   let p47:=fun hu=>k364 hu a2 a3
   let p48:=nn (fun hu=>k75 hu p46 p47)
   let p49:=fun hu=>k314 hu p48
   let p50:=fun hu=>k129 p42 hu
   let p51:=nn (fun hu=>k63 p49 hu p50)
   let p52:=fun hu=>k134 hu p51
   let p53:=fun hu=>k138 hu a3
   k9 p45 p52 p53
  have k374:c 31 = 1 → c 43 ≠ 1 → c 4 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a3)
   let p2:=fun hu=>k314 hu p1
   let p3:=fun hu=>k122 hu a0
   let p4:=nn (fun hu=>k8 a2 p3 hu)
   let p5:=fun hu=>k129 p4 hu
   k63 p2 a1 p5
  have k375:c 45 = 0 → c 31 ≠ 1 → c 4 ≠ 0 → c 0 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k181 hu a0
   let p1:=nn (fun hu=>k16 p0 hu a4)
   let p2:=fun hu=>k179 p1 hu
   let p3:=fun hu=>k285 hu a0
   let p4:=nn (fun hu=>k44 p3 a1 hu)
   let p5:=fun hu=>k284 p4 hu
   let p6:=nn (fun hu=>k59 hu p2 p5)
   let p7:=fun hu=>k85 hu p6
   let p8:=fun hu=>k123 hu p4
   let p9:=nn (fun hu=>k8 a2 hu p8)
   let p10:=fun hu=>k83 hu p9
   k2 p7 p10 a3
  have k376:c 34 = 0 → c 4 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k130 hu a0
   let p2:=fun hu=>k138 hu a3
   let p3:=nn (fun hu=>k9 p1 hu p2)
   let p4:=fun hu=>k134 p3 hu
   let p5:=fun hu=>k364 hu a2 a3
   let p6:=fun hu=>k374 hu p4 a1 p5
   let p7:=fun hu=>k90 hu a2
   let p8:=fun hu=>k186 hu a3
   let p9:=fun hu=>k375 hu p6 a1 p7 p8
   let p10:=nn (fun hu=>k372 hu a2 a3)
   let p11:=fun hu=>k273 p10 hu
   let p12:=nn (fun hu=>k66 p9 hu p11)
   let p13:=fun hu=>k294 hu p12
   let p14:=fun hu=>k298 hu a3
   let p15:=nn (fun hu=>k47 hu p13 p14)
   let p16:=fun hu=>k207 hu p15
   let p17:=fun hu=>k299 a0 hu
   let p18:=fun hu=>k326 hu a3
   let p19:=nn (fun hu=>k72 p17 hu p18)
   let p20:=fun hu=>k220 hu p19
   let p21:=fun hu=>k348 hu p16 p20 p14
   let p22:=fun hu=>k146 hu p19
   let p23:=fun hu=>k115 hu a0
   let p24:=fun hu=>k373 hu a1 a2 a3
   let p25:=nn (fun hu=>k6 p23 p24 hu)
   let p26:=fun hu=>k114 p25 hu
   let p27:=nn (fun hu=>k11 hu p22 p26)
   let p28:=fun hu=>k139 p27 hu
   let p29:=fun hu=>k345 hu p21 p28 p20
   let p30:=nn (fun hu=>k38 p0 p29 hu)
   let p31:=fun hu=>k309 hu a2
   let p32:=nn (fun hu=>k346 p30 hu p31)
   let p33:=fun hu=>k227 p32 hu
   let p34:=fun hu=>k142 p27 hu
   let p35:=fun hu=>k264 hu p30
   let p36:=nn (fun hu=>k36 p34 hu p35)
   let p37:=fun hu=>k266 p36 hu
   let p38:=fun hu=>k321 hu a2
   k68 p33 p37 p38
  have k377:c 4 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k373 hu a0 a1 a2
   let p2:=fun hu=>k376 hu a0 a1 a2
   let p3:=fun hu=>k90 hu a1
   let p4:=fun hu=>k138 hu a2
   let p5:=nn (fun hu=>k371 p1 p2 a0 hu p3 p4)
   let p6:=fun hu=>k315 p5 hu
   let p7:=fun hu=>k364 hu a1 a2
   let p8:=nn (fun hu=>k75 hu p6 p7)
   let p9:=fun hu=>k288 hu p8
   let p10:=nn (fun hu=>k367 a0 hu p1 p2 p3)
   let p11:=fun hu=>k123 p10 hu
   let p12:=nn (fun hu=>k44 p9 hu p11)
   let p13:=fun hu=>k286 p12 hu
   let p14:=nn (fun hu=>k372 hu a1 a2)
   let p15:=fun hu=>k273 p14 hu
   let p16:=nn (fun hu=>k66 hu p13 p15)
   let p17:=fun hu=>k293 hu p16
   let p18:=fun hu=>k298 hu a2
   let p19:=nn (fun hu=>k47 p17 hu p18)
   let p20:=fun hu=>k208 hu p19
   let p21:=fun hu=>k206 hu p14
   let p22:=nn (fun hu=>k21 hu p20 p21)
   let p23:=fun hu=>k198 p22 hu
   let p24:=fun hu=>k343 hu p1 a0 p3
   let p25:=nn (fun hu=>k50 p2 hu p24)
   let p26:=fun hu=>k300 p25 hu
   let p27:=fun hu=>k326 hu a2
   let p28:=nn (fun hu=>k72 hu p26 p27)
   let p29:=fun hu=>k219 hu p28
   let p30:=fun hu=>k217 hu p19
   let p31:=nn (fun hu=>k23 p29 p30 hu)
   let p32:=fun hu=>k215 p31 hu
   let p33:=nn (fun hu=>k32 p23 hu p32)
   let p34:=fun hu=>k245 p33 hu
   let p35:=fun hu=>k201 p22 hu
   let p36:=fun hu=>k328 hu
   let p37:=fun hu=>k270 p14 hu
   let p38:=nn (fun hu=>k41 p36 hu p37)
   let p39:=fun hu=>k249 hu p38
   let p40:=nn (fun hu=>k33 p35 p39 hu)
   let p41:=fun hu=>k248 p40 hu
   k38 p0 p34 p41
  have k378:c 33 = 1 → c 3 ≠ 1 → c 34 ≠ 0 → c 22 ≠ 1 → c 15 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k217 hu a0
   let p1:=fun hu=>k208 hu a0
   let p2:=nn (fun hu=>k21 hu p1 a4)
   let p3:=fun hu=>k198 p2 hu
   let p4:=fun hu=>k363 hu
   let p5:=fun hu=>k201 p2 hu
   let p6:=nn (fun hu=>k33 p5 a3 hu)
   let p7:=fun hu=>k248 p6 hu
   let p8:=nn (fun hu=>k38 p4 hu p7)
   let p9:=fun hu=>k245 hu p8
   let p10:=nn (fun hu=>k32 p3 p9 hu)
   let p11:=fun hu=>k215 hu p10
   let p12:=nn (fun hu=>k23 hu p0 p11)
   let p13:=fun hu=>k219 p12 hu
   let p14:=nn (fun hu=>k72 p13 hu a5)
   let p15:=fun hu=>k146 hu p14
   let p16:=fun hu=>k210 p12 hu
   let p17:=fun hu=>k243 hu p8
   let p18:=nn (fun hu=>k30 p16 p17 hu)
   let p19:=fun hu=>k141 hu p18
   let p20:=nn (fun hu=>k11 hu p15 p19)
   let p21:=fun hu=>k112 hu p20
   let p22:=fun hu=>k300 hu p14
   let p23:=nn (fun hu=>k50 a2 p22 hu)
   let p24:=fun hu=>k117 hu p23
   k6 p21 a1 p24
  have k379:c 52 = 2 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k377 hu a0 a1)
   let p1:=fun hu=>k82 hu p0
   let p2:=fun hu=>k90 hu a0
   let p3:=nn (fun hu=>k2 p1 hu p2)
   let p4:=fun hu=>k80 p3 hu
   let p5:=fun hu=>k124 p0 hu
   let p6:=fun hu=>k328 hu
   let p7:=nn (fun hu=>k372 hu a0 a1)
   let p8:=fun hu=>k270 p7 hu
   let p9:=nn (fun hu=>k41 p6 hu p8)
   let p10:=fun hu=>k249 hu p9
   let p11:=fun hu=>k206 hu p7
   let p12:=fun hu=>k326 hu a1
   let p13:=fun hu=>k378 hu p4 p5 p10 p11 p12
   let p14:=fun hu=>k298 hu a1
   let p15:=nn (fun hu=>k47 hu p13 p14)
   let p16:=fun hu=>k293 p15 hu
   let p17:=fun hu=>k273 p7 hu
   let p18:=nn (fun hu=>k66 p16 hu p17)
   let p19:=fun hu=>k182 hu p18
   let p20:=fun hu=>k186 hu a1
   let p21:=nn (fun hu=>k16 hu p19 p20)
   let p22:=fun hu=>k178 p21 hu
   let p23:=fun hu=>k86 p3 hu
   let p24:=fun hu=>k121 p0 hu
   let p25:=fun hu=>k286 hu p18
   let p26:=nn (fun hu=>k44 p24 p25 hu)
   let p27:=fun hu=>k284 p26 hu
   k59 p22 p23 p27
  have k380:c 45 = 1 → c 40 ≠ 1 → c 31 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k182 hu a0
   let p1:=nn (fun hu=>k16 hu p0 a3)
   let p2:=fun hu=>k178 p1 hu
   let p3:=fun hu=>k286 hu a0
   let p4:=nn (fun hu=>k44 a2 p3 hu)
   let p5:=fun hu=>k284 p4 hu
   k59 p2 a1 p5
  have k381:c 0 = 1 → c 27 ≠ 1 → c 45 ≠ 0 → c 4 = 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k86 a0 hu
   let p1:=fun hu=>k127 a3 hu
   let p2:=fun hu=>k121 a3 hu
   let p3:=fun hu=>k186 hu a4
   let p4:=fun hu=>k380 hu p0 p2 p3
   let p5:=nn (fun hu=>k66 a2 p4 hu)
   let p6:=fun hu=>k273 hu p5
   let p7:=nn (fun hu=>k40 hu a1 p6)
   let p8:=nn (fun hu=>k368 p7 p0 p2 hu p3)
   let p9:=fun hu=>k316 hu p8
   let p10:=nn (fun hu=>k63 p1 hu p9)
   let p11:=fun hu=>k338 hu
   let p12:=fun hu=>k318 hu p8
   let p13:=nn (fun hu=>k65 hu p11 p12)
   let p14:=fun hu=>k241 hu p13
   let p15:=fun hu=>k138 hu a4
   let p16:=nn (fun hu=>k339 p10 p14 hu p15)
   let p17:=fun hu=>k304 p16 hu
   let p18:=nn (fun hu=>k59 hu p0 p17)
   let p19:=fun hu=>k178 hu p18
   let p20:=fun hu=>k134 hu p10
   let p21:=nn (fun hu=>k9 hu p20 p15)
   let p22:=fun hu=>k100 hu p21
   let p23:=fun hu=>k239 hu p10
   let p24:=nn (fun hu=>k29 p14 p23 hu)
   let p25:=fun hu=>k108 hu p24
   let p26:=nn (fun hu=>k5 p22 hu p25)
   let p27:=fun hu=>k104 p26 hu
   k16 p19 p27 p3
  have k382:c 45 = 2 → c 40 ≠ 2 → c 27 ≠ 1 → c 4 = 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k127 a3 hu
   let p1:=fun hu=>k273 hu a0
   let p2:=nn (fun hu=>k40 hu a2 p1)
   let p3:=fun hu=>k121 a3 hu
   let p4:=fun hu=>k287 hu a0
   let p5:=nn (fun hu=>k44 p3 hu p4)
   let p6:=fun hu=>k283 p5 hu
   let p7:=fun hu=>k183 hu a0
   let p8:=nn (fun hu=>k368 p2 p6 p3 hu p7)
   let p9:=fun hu=>k316 hu p8
   let p10:=nn (fun hu=>k63 p0 hu p9)
   let p11:=fun hu=>k134 hu p10
   let p12:=fun hu=>k138 hu a4
   let p13:=nn (fun hu=>k9 hu p11 p12)
   let p14:=fun hu=>k100 hu p13
   let p15:=nn (fun hu=>k59 hu p6 a1)
   let p16:=fun hu=>k178 hu p15
   let p17:=nn (fun hu=>k16 p16 hu p7)
   let p18:=fun hu=>k104 hu p17
   let p19:=fun hu=>k338 hu
   let p20:=fun hu=>k318 hu p8
   let p21:=nn (fun hu=>k65 hu p19 p20)
   let p22:=fun hu=>k241 hu p21
   let p23:=fun hu=>k239 hu p10
   let p24:=nn (fun hu=>k29 p22 p23 hu)
   let p25:=fun hu=>k108 hu p24
   k5 p14 p18 p25
  have k383:c 36 = 2 → c 19 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k337 hu
   let p1:=fun hu=>k279 hu a0
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k236 hu p2
   let p4:=fun hu=>k111 hu a0
   let p5:=nn (fun hu=>k5 a2 hu p4)
   let p6:=fun hu=>k107 p5 hu
   k29 p3 p6 a1
  have k384:c 36 = 0 → c 46 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k305 a0 hu
   let p1:=nn (fun hu=>k76 p0 hu a2)
   let p2:=fun hu=>k308 hu p1
   let p3:=fun hu=>k278 hu a0
   let p4:=fun hu=>k337 hu
   let p5:=nn (fun hu=>k43 p3 p4 hu)
   let p6:=fun hu=>k281 p5 hu
   let p7:=nn (fun hu=>k56 hu p2 p6)
   let p8:=fun hu=>k224 hu p7
   let p9:=fun hu=>k320 hu p1
   let p10:=nn (fun hu=>k68 a1 p9 hu)
   let p11:=fun hu=>k228 hu p10
   let p12:=nn (fun hu=>k27 p8 hu p11)
   let p13:=fun hu=>k363 hu
   let p14:=fun hu=>k346 hu p8 p6
   let p15:=nn (fun hu=>k38 p13 hu p14)
   k222 p12 p15
  have k385:c 27 ≠ 1 → c 45 ≠ 0 → c 3 ≠ 1 → c 4 = 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k338 hu
   let p1:=fun hu=>k82 hu a3
   let p2:=fun hu=>k381 hu a0 a1 a3 a4
   let p3:=nn (fun hu=>k2 p1 p2 hu)
   let p4:=fun hu=>k81 p3 hu
   let p5:=nn (fun hu=>k6 hu a2 p4)
   let p6:=fun hu=>k118 p5 hu
   let p7:=fun hu=>k379 hu a4
   let p8:=fun hu=>k384 hu p6 p7
   let p9:=fun hu=>k87 p3 hu
   let p10:=fun hu=>k382 hu p9 a0 a3 a4
   let p11:=nn (fun hu=>k66 a1 hu p10)
   let p12:=fun hu=>k121 a3 hu
   let p13:=fun hu=>k186 hu a4
   let p14:=nn (fun hu=>k380 p11 hu p12 p13)
   let p15:=fun hu=>k303 hu p14
   let p16:=nn (fun hu=>k53 p8 p15 hu)
   let p17:=fun hu=>k182 hu p11
   let p18:=nn (fun hu=>k16 hu p17 p13)
   let p19:=fun hu=>k103 hu p18
   let p20:=nn (fun hu=>k383 p16 hu p19)
   let p21:=fun hu=>k242 p20 hu
   let p22:=nn (fun hu=>k65 hu p0 p21)
   let p23:=fun hu=>k317 p22 hu
   let p24:=fun hu=>k127 a3 hu
   let p25:=fun hu=>k240 p20 hu
   let p26:=nn (fun hu=>k63 p24 hu p25)
   let p27:=fun hu=>k315 p26 hu
   let p28:=fun hu=>k286 hu p11
   let p29:=nn (fun hu=>k44 p12 p28 hu)
   let p30:=fun hu=>k290 p29 hu
   k75 p23 p27 p30
  have k386:c 51 = 2 → c 4 = 0 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k121 a1 hu
   let p1:=fun hu=>k290 hu a0
   let p2:=nn (fun hu=>k44 p0 hu p1)
   let p3:=fun hu=>k283 p2 hu
   let p4:=fun hu=>k127 a1 hu
   let p5:=fun hu=>k316 hu a0
   let p6:=nn (fun hu=>k63 p4 hu p5)
   let p7:=fun hu=>k338 hu
   let p8:=fun hu=>k318 hu a0
   let p9:=nn (fun hu=>k65 hu p7 p8)
   let p10:=fun hu=>k241 hu p9
   let p11:=fun hu=>k138 hu a2
   let p12:=nn (fun hu=>k339 p6 p10 hu p11)
   let p13:=fun hu=>k304 p12 hu
   let p14:=nn (fun hu=>k59 hu p3 p13)
   let p15:=fun hu=>k178 hu p14
   let p16:=fun hu=>k134 hu p6
   let p17:=nn (fun hu=>k9 hu p16 p11)
   let p18:=fun hu=>k100 hu p17
   let p19:=fun hu=>k239 hu p6
   let p20:=nn (fun hu=>k29 p10 p19 hu)
   let p21:=fun hu=>k108 hu p20
   let p22:=nn (fun hu=>k5 p18 hu p21)
   let p23:=fun hu=>k104 p22 hu
   let p24:=fun hu=>k186 hu a2
   k16 p15 p23 p24
  have k387:c 3 ≠ 1 → c 4 = 0 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k386 hu a1 a2
   let p1:=fun hu=>k369 hu p0
   let p2:=nn (fun hu=>k385 p1 hu a0 a1 a2)
   let p3:=fun hu=>k293 hu p2
   let p4:=fun hu=>k298 hu a2
   let p5:=nn (fun hu=>k47 p3 hu p4)
   let p6:=fun hu=>k124 a1 hu
   let p7:=fun hu=>k271 hu p2
   let p8:=nn (fun hu=>k40 p7 p1 hu)
   let p9:=fun hu=>k206 hu p8
   let p10:=fun hu=>k326 hu a2
   let p11:=nn (fun hu=>k378 p5 a0 p6 hu p9 p10)
   let p12:=fun hu=>k328 hu
   let p13:=fun hu=>k270 p8 hu
   let p14:=nn (fun hu=>k41 p12 hu p13)
   k249 p11 p14
  have k388:c 45 = 0 → c 4 = 0 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k387 hu a1 a2)
   let p1:=fun hu=>k119 p0 hu
   let p2:=fun hu=>k113 p0 hu
   let p3:=fun hu=>k293 hu a0
   let p4:=fun hu=>k298 hu a2
   let p5:=nn (fun hu=>k47 p3 hu p4)
   let p6:=fun hu=>k217 hu p5
   let p7:=fun hu=>k208 hu p5
   let p8:=fun hu=>k271 hu a0
   let p9:=fun hu=>k386 hu a1 a2
   let p10:=fun hu=>k369 hu p9
   let p11:=nn (fun hu=>k40 p8 p10 hu)
   let p12:=fun hu=>k206 hu p11
   let p13:=nn (fun hu=>k21 hu p7 p12)
   let p14:=fun hu=>k198 p13 hu
   let p15:=fun hu=>k363 hu
   let p16:=fun hu=>k201 p13 hu
   let p17:=fun hu=>k328 hu
   let p18:=fun hu=>k270 p11 hu
   let p19:=nn (fun hu=>k41 p17 hu p18)
   let p20:=fun hu=>k249 hu p19
   let p21:=nn (fun hu=>k33 p16 p20 hu)
   let p22:=fun hu=>k248 p21 hu
   let p23:=nn (fun hu=>k38 p15 hu p22)
   let p24:=fun hu=>k245 hu p23
   let p25:=nn (fun hu=>k32 p14 p24 hu)
   let p26:=fun hu=>k215 hu p25
   let p27:=nn (fun hu=>k23 hu p6 p26)
   let p28:=fun hu=>k210 p27 hu
   let p29:=fun hu=>k243 hu p23
   let p30:=nn (fun hu=>k30 p28 p29 hu)
   let p31:=fun hu=>k141 hu p30
   let p32:=nn (fun hu=>k11 hu p2 p31)
   let p33:=fun hu=>k142 p32 hu
   let p34:=fun hu=>k263 hu p23
   let p35:=nn (fun hu=>k36 p33 p34 hu)
   let p36:=fun hu=>k267 p35 hu
   let p37:=nn (fun hu=>k68 hu p1 p36)
   let p38:=fun hu=>k319 p37 hu
   let p39:=fun hu=>k379 hu a2
   let p40:=nn (fun hu=>k76 p38 hu p39)
   let p41:=fun hu=>k308 hu p40
   let p42:=fun hu=>k227 hu p37
   let p43:=fun hu=>k222 hu p23
   let p44:=nn (fun hu=>k27 p42 p43 hu)
   let p45:=fun hu=>k226 p44 hu
   let p46:=nn (fun hu=>k56 hu p41 p45)
   let p47:=fun hu=>k280 hu p46
   let p48:=fun hu=>k337 hu
   let p49:=fun hu=>k181 hu a0
   let p50:=fun hu=>k186 hu a2
   let p51:=nn (fun hu=>k16 p49 hu p50)
   let p52:=fun hu=>k179 p51 hu
   let p53:=fun hu=>k82 hu a1
   let p54:=fun hu=>k80 hu p0
   let p55:=nn (fun hu=>k2 p53 p54 hu)
   let p56:=fun hu=>k87 p55 hu
   let p57:=nn (fun hu=>k59 hu p52 p56)
   let p58:=fun hu=>k302 hu p57
   let p59:=fun hu=>k306 hu p40
   let p60:=nn (fun hu=>k53 p58 p59 hu)
   let p61:=fun hu=>k279 hu p60
   k43 p47 p48 p61
  have k389:c 19 = 2 → c 51 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k338 hu
   let p1:=fun hu=>k242 a0 hu
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k317 p2 hu
   let p4:=fun hu=>k240 a0 hu
   let p5:=nn (fun hu=>k63 a2 hu p4)
   let p6:=fun hu=>k315 p5 hu
   k75 p3 p6 a1
  have k390:c 4 = 0 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k388 hu a0 a1
   let p2:=fun hu=>k82 hu a0
   let p3:=nn (fun hu=>k387 hu a0 a1)
   let p4:=fun hu=>k80 hu p3
   let p5:=nn (fun hu=>k2 p2 p4 hu)
   let p6:=fun hu=>k87 p5 hu
   let p7:=fun hu=>k386 hu a0 a1
   let p8:=fun hu=>k369 hu p7
   let p9:=fun hu=>k382 hu p6 p8 a0 a1
   let p10:=nn (fun hu=>k66 p1 hu p9)
   let p11:=fun hu=>k121 a0 hu
   let p12:=fun hu=>k186 hu a1
   let p13:=nn (fun hu=>k380 p10 hu p11 p12)
   let p14:=fun hu=>k303 hu p13
   let p15:=fun hu=>k127 a0 hu
   let p16:=fun hu=>k389 hu p7 p15
   let p17:=fun hu=>k182 hu p10
   let p18:=nn (fun hu=>k16 hu p17 p12)
   let p19:=fun hu=>k103 hu p18
   let p20:=fun hu=>k383 hu p16 p19
   let p21:=nn (fun hu=>k53 hu p14 p20)
   let p22:=fun hu=>k379 hu a1
   let p23:=nn (fun hu=>k384 p21 hu p22)
   let p24:=fun hu=>k227 hu p23
   let p25:=fun hu=>k278 hu p21
   let p26:=fun hu=>k337 hu
   let p27:=nn (fun hu=>k43 p25 p26 hu)
   let p28:=fun hu=>k281 p27 hu
   let p29:=fun hu=>k346 hu p24 p28
   let p30:=nn (fun hu=>k38 p0 hu p29)
   let p31:=fun hu=>k113 p3 hu
   let p32:=fun hu=>k265 hu p23
   let p33:=fun hu=>k263 hu p30
   let p34:=nn (fun hu=>k36 p32 p33 hu)
   let p35:=fun hu=>k144 hu p34
   let p36:=nn (fun hu=>k11 hu p31 p35)
   let p37:=fun hu=>k139 p36 hu
   let p38:=fun hu=>k145 p36 hu
   let p39:=fun hu=>k326 hu a1
   let p40:=nn (fun hu=>k72 p38 hu p39)
   let p41:=fun hu=>k220 hu p40
   let p42:=nn (fun hu=>k345 p30 hu p37 p41)
   let p43:=fun hu=>k294 hu p10
   let p44:=fun hu=>k298 hu a1
   let p45:=nn (fun hu=>k47 hu p43 p44)
   let p46:=fun hu=>k207 hu p45
   k348 p42 p46 p41 p44
  have k391:c 6 = 1 → c 3 ≠ 0 → c 31 ≠ 1 → c 51 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k390 hu a4
   let p1:=fun hu=>k113 hu a0
   let p2:=fun hu=>k146 a0 hu
   let p3:=fun hu=>k326 hu a4
   let p4:=nn (fun hu=>k72 hu p2 p3)
   let p5:=fun hu=>k299 hu p4
   let p6:=nn (fun hu=>k6 a1 p1 hu)
   let p7:=fun hu=>k81 hu p6
   let p8:=nn (fun hu=>k367 p0 hu p1 p5 p7)
   let p9:=fun hu=>k123 p8 hu
   let p10:=nn (fun hu=>k44 hu a2 p9)
   let p11:=fun hu=>k138 hu a4
   let p12:=nn (fun hu=>k371 p1 p5 p0 hu p7 p11)
   let p13:=fun hu=>k315 p12 hu
   let p14:=nn (fun hu=>k75 hu p13 a3)
   k288 p10 p14
  have k392:c 40 = 1 → c 16 ≠ 0 → c 51 ≠ 2 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k303 hu a0
   let p1:=nn (fun hu=>k53 hu p0 a3)
   let p2:=fun hu=>k379 hu a4
   let p3:=nn (fun hu=>k384 p1 hu p2)
   let p4:=fun hu=>k118 hu p3
   let p5:=fun hu=>k283 hu a0
   let p6:=fun hu=>k391 hu p4 p5 a2 a4
   let p7:=fun hu=>k265 hu p3
   let p8:=fun hu=>k363 hu
   let p9:=fun hu=>k227 hu p3
   let p10:=fun hu=>k278 hu p1
   let p11:=fun hu=>k337 hu
   let p12:=nn (fun hu=>k43 p10 p11 hu)
   let p13:=fun hu=>k281 p12 hu
   let p14:=fun hu=>k346 hu p9 p13
   let p15:=nn (fun hu=>k38 p8 hu p14)
   let p16:=fun hu=>k263 hu p15
   let p17:=nn (fun hu=>k36 p7 p16 hu)
   let p18:=fun hu=>k144 hu p17
   let p19:=nn (fun hu=>k11 hu p6 p18)
   let p20:=fun hu=>k145 p19 hu
   let p21:=fun hu=>k326 hu a4
   let p22:=nn (fun hu=>k72 p20 hu p21)
   let p23:=fun hu=>k220 hu p22
   let p24:=fun hu=>k139 p19 hu
   let p25:=fun hu=>k243 hu p15
   let p26:=nn (fun hu=>k30 p24 p25 hu)
   let p27:=fun hu=>k212 hu p26
   k23 a1 p23 p27
  have k393:c 6 = 0 → c 20 ≠ 1 → c 16 ≠ 0 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k145 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a3)
   let p2:=fun hu=>k220 hu p1
   let p3:=fun hu=>k139 a0 hu
   let p4:=nn (fun hu=>k30 p3 a1 hu)
   let p5:=fun hu=>k212 hu p4
   k23 a2 p2 p5
  have k394:c 31 = 1 → c 45 ≠ 0 → c 51 ≠ 2 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k283 a0 hu
   let p1:=fun hu=>k45 hu a0
   let p2:=fun hu=>k186 hu a4
   let p3:=fun hu=>k368 hu p0 p1 a2 p2
   let p4:=fun hu=>k369 hu a2
   let p5:=nn (fun hu=>k40 p3 p4 hu)
   let p6:=fun hu=>k286 a0 hu
   let p7:=nn (fun hu=>k66 a1 p6 hu)
   k273 p5 p7
  have k395:c 0 = 0 → c 16 ≠ 0 → c 31 ≠ 1 → c 51 ≠ 2 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k88 a0 hu
   let p2:=fun hu=>k379 hu a5
   let p3:=nn (fun hu=>k76 p1 hu p2)
   let p4:=fun hu=>k306 hu p3
   let p5:=nn (fun hu=>k53 hu p4 a4)
   let p6:=nn (fun hu=>k384 p5 hu p2)
   let p7:=fun hu=>k227 hu p6
   let p8:=fun hu=>k278 hu p5
   let p9:=fun hu=>k337 hu
   let p10:=nn (fun hu=>k43 p8 p9 hu)
   let p11:=fun hu=>k281 p10 hu
   let p12:=fun hu=>k346 hu p7 p11
   let p13:=nn (fun hu=>k38 p0 hu p12)
   let p14:=fun hu=>k243 hu p13
   let p15:=fun hu=>k326 hu a5
   let p16:=fun hu=>k393 hu p14 a1 p15
   let p17:=fun hu=>k79 a0 hu
   let p18:=fun hu=>k391 hu p17 a2 a3 a5
   let p19:=nn (fun hu=>k11 p16 p18 hu)
   let p20:=fun hu=>k265 hu p6
   let p21:=fun hu=>k263 hu p13
   let p22:=nn (fun hu=>k36 p20 p21 hu)
   k144 p19 p22
  have k396:c 31 ≠ 0 → c 40 ≠ 1 → c 31 ≠ 1 → c 45 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu a1 a0 a4
   let p1:=nn (fun hu=>k44 a0 a2 hu)
   let p2:=fun hu=>k287 p1 hu
   k66 a3 p0 p2
  have k397:c 16 ≠ 0 → c 45 ≠ 0 → c 43 ≠ 0 → c 51 ≠ 2 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k390 hu a5
   let p1:=fun hu=>k394 hu a1 a3 a4 a5
   let p2:=fun hu=>k395 hu a0 p1 a3 a4 a5
   let p3:=fun hu=>k392 hu a0 a3 a4 a5
   let p4:=fun hu=>k186 hu a5
   let p5:=nn (fun hu=>k396 hu p3 p1 a1 p4)
   let p6:=fun hu=>k282 p5 hu
   let p7:=nn (fun hu=>k59 p6 p3 hu)
   let p8:=fun hu=>k87 hu p7
   let p9:=nn (fun hu=>k2 p2 hu p8)
   let p10:=fun hu=>k83 p9 hu
   let p11:=fun hu=>k288 p5 hu
   let p12:=nn (fun hu=>k75 p11 hu a3)
   let p13:=fun hu=>k315 hu p12
   let p14:=nn (fun hu=>k63 a2 p13 hu)
   let p15:=fun hu=>k129 hu p14
   k8 p0 p10 p15
  have k398:c 52 = 1 → c 38 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 hu a0
   let p1:=nn (fun hu=>k53 hu p0 a2)
   let p2:=fun hu=>k278 hu p1
   let p3:=fun hu=>k337 hu
   let p4:=fun hu=>k308 hu a0
   let p5:=nn (fun hu=>k56 a1 p4 hu)
   let p6:=fun hu=>k281 hu p5
   k43 p2 p3 p6
  have k399:c 45 ≠ 0 → c 43 ≠ 0 → c 51 ≠ 2 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k394 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k397 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k216 p1 hu
   let p3:=fun hu=>k298 hu a4
   let p4:=nn (fun hu=>k47 p2 hu p3)
   let p5:=fun hu=>k294 p4 hu
   let p6:=nn (fun hu=>k66 a0 p5 hu)
   let p7:=fun hu=>k287 hu p6
   let p8:=nn (fun hu=>k44 hu p0 p7)
   let p9:=fun hu=>k282 p8 hu
   let p10:=fun hu=>k336 hu
   let p11:=fun hu=>k363 hu
   let p12:=fun hu=>k213 p1 hu
   let p13:=fun hu=>k369 hu a2
   let p14:=fun hu=>k273 hu p6
   let p15:=nn (fun hu=>k40 hu p13 p14)
   let p16:=fun hu=>k204 hu p15
   let p17:=fun hu=>k24 p1 hu
   let p18:=fun hu=>k348 hu p16 p17 p3
   let p19:=nn (fun hu=>k32 p12 hu p18)
   let p20:=fun hu=>k245 p19 hu
   let p21:=nn (fun hu=>k38 p11 p20 hu)
   let p22:=fun hu=>k166 hu p21
   let p23:=nn (fun hu=>k14 hu p10 p22)
   let p24:=fun hu=>k167 p23 hu
   let p25:=fun hu=>k398 hu p24 a3
   let p26:=fun hu=>k379 hu a4
   let p27:=nn (fun hu=>k76 hu p25 p26)
   let p28:=fun hu=>k305 hu p27
   let p29:=nn (fun hu=>k53 p28 hu a3)
   let p30:=fun hu=>k303 p29 hu
   let p31:=fun hu=>k88 hu p27
   let p32:=fun hu=>k390 hu a4
   let p33:=fun hu=>k138 hu a4
   let p34:=fun hu=>k366 hu p14 a2 a3 p33
   let p35:=nn (fun hu=>k63 a1 p34 hu)
   let p36:=fun hu=>k129 hu p35
   let p37:=nn (fun hu=>k8 p32 hu p36)
   let p38:=fun hu=>k83 hu p37
   let p39:=nn (fun hu=>k2 p31 p38 hu)
   let p40:=fun hu=>k87 p39 hu
   k59 p9 p30 p40
  have k400:c 3 ≠ 1 → c 45 = 0 → c 51 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 hu a1
   let p1:=fun hu=>k298 hu a3
   let p2:=nn (fun hu=>k47 p0 hu p1)
   let p3:=fun hu=>k328 hu
   let p4:=fun hu=>k271 hu a1
   let p5:=fun hu=>k369 hu a2
   let p6:=nn (fun hu=>k40 p4 p5 hu)
   let p7:=fun hu=>k270 p6 hu
   let p8:=nn (fun hu=>k41 p3 hu p7)
   let p9:=fun hu=>k249 hu p8
   let p10:=fun hu=>k206 hu p6
   let p11:=fun hu=>k326 hu a3
   let p12:=nn (fun hu=>k378 p2 a0 hu p9 p10 p11)
   let p13:=fun hu=>k130 hu p12
   let p14:=fun hu=>k138 hu a3
   let p15:=nn (fun hu=>k9 p13 hu p14)
   let p16:=fun hu=>k134 p15 hu
   let p17:=fun hu=>k390 hu a3
   let p18:=fun hu=>k374 hu p16 p17 a2
   let p19:=fun hu=>k115 hu p12
   let p20:=nn (fun hu=>k6 p19 a0 hu)
   let p21:=fun hu=>k81 hu p20
   let p22:=fun hu=>k186 hu a3
   k375 a1 p18 p17 p21 p22
  have k401:c 45 = 0 → c 51 ≠ 2 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k390 hu a3
   let p1:=nn (fun hu=>k400 hu a0 a1 a3)
   let p2:=fun hu=>k119 p1 hu
   let p3:=fun hu=>k113 p1 hu
   let p4:=fun hu=>k293 hu a0
   let p5:=fun hu=>k298 hu a3
   let p6:=nn (fun hu=>k47 p4 hu p5)
   let p7:=fun hu=>k217 hu p6
   let p8:=fun hu=>k208 hu p6
   let p9:=fun hu=>k271 hu a0
   let p10:=fun hu=>k369 hu a1
   let p11:=nn (fun hu=>k40 p9 p10 hu)
   let p12:=fun hu=>k206 hu p11
   let p13:=nn (fun hu=>k21 hu p8 p12)
   let p14:=fun hu=>k198 p13 hu
   let p15:=fun hu=>k363 hu
   let p16:=fun hu=>k201 p13 hu
   let p17:=fun hu=>k328 hu
   let p18:=fun hu=>k270 p11 hu
   let p19:=nn (fun hu=>k41 p17 hu p18)
   let p20:=fun hu=>k249 hu p19
   let p21:=nn (fun hu=>k33 p16 p20 hu)
   let p22:=fun hu=>k248 p21 hu
   let p23:=nn (fun hu=>k38 p15 hu p22)
   let p24:=fun hu=>k245 hu p23
   let p25:=nn (fun hu=>k32 p14 p24 hu)
   let p26:=fun hu=>k215 hu p25
   let p27:=nn (fun hu=>k23 hu p7 p26)
   let p28:=fun hu=>k210 p27 hu
   let p29:=fun hu=>k243 hu p23
   let p30:=nn (fun hu=>k30 p28 p29 hu)
   let p31:=fun hu=>k141 hu p30
   let p32:=nn (fun hu=>k11 hu p3 p31)
   let p33:=fun hu=>k142 p32 hu
   let p34:=fun hu=>k263 hu p23
   let p35:=nn (fun hu=>k36 p33 p34 hu)
   let p36:=fun hu=>k267 p35 hu
   let p37:=nn (fun hu=>k68 hu p2 p36)
   let p38:=fun hu=>k319 p37 hu
   let p39:=fun hu=>k379 hu a3
   let p40:=nn (fun hu=>k76 p38 hu p39)
   let p41:=fun hu=>k306 hu p40
   let p42:=nn (fun hu=>k53 hu p41 a2)
   let p43:=fun hu=>k302 p42 hu
   let p44:=fun hu=>k181 hu a0
   let p45:=fun hu=>k186 hu a3
   let p46:=nn (fun hu=>k16 p44 hu p45)
   let p47:=fun hu=>k179 p46 hu
   let p48:=nn (fun hu=>k59 p43 p47 hu)
   let p49:=fun hu=>k87 hu p48
   let p50:=nn (fun hu=>k375 a0 hu p0 p49 p45)
   let p51:=nn (fun hu=>k374 p50 hu p0 a1)
   let p52:=fun hu=>k134 hu p51
   let p53:=fun hu=>k138 hu a3
   let p54:=nn (fun hu=>k9 hu p52 p53)
   let p55:=fun hu=>k116 p1 hu
   let p56:=fun hu=>k122 hu p50
   let p57:=nn (fun hu=>k8 p0 p56 hu)
   let p58:=fun hu=>k126 p57 hu
   let p59:=nn (fun hu=>k50 hu p55 p58)
   k130 p54 p59
  have k402:c 0 = 0 → c 33 = 1 → c 51 ≠ 2 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k401 hu a2 a3 a4
   let p1:=fun hu=>k294 a1 hu
   let p2:=nn (fun hu=>k66 p0 p1 hu)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k138 hu a4
   let p5:=fun hu=>k366 hu p3 a2 a3 p4
   let p6:=fun hu=>k82 a0 hu
   let p7:=fun hu=>k374 hu p5 p6 a2
   let p8:=nn (fun hu=>k395 a0 hu p7 a2 a3 a4)
   let p9:=fun hu=>k213 p8 hu
   let p10:=fun hu=>k369 hu a2
   let p11:=nn (fun hu=>k40 hu p10 p3)
   let p12:=fun hu=>k204 hu p11
   let p13:=fun hu=>k217 hu a1
   let p14:=fun hu=>k49 a1 hu
   let p15:=fun hu=>k348 hu p12 p13 p14
   let p16:=nn (fun hu=>k32 p9 hu p15)
   let p17:=fun hu=>k363 hu
   let p18:=fun hu=>k88 a0 hu
   let p19:=fun hu=>k379 hu a4
   let p20:=nn (fun hu=>k76 p18 hu p19)
   let p21:=nn (fun hu=>k398 p20 hu a3)
   let p22:=fun hu=>k224 hu p21
   let p23:=fun hu=>k57 p21 hu
   let p24:=fun hu=>k346 hu p22 p23
   let p25:=nn (fun hu=>k38 p17 hu p24)
   k245 p16 p25
  have k403:c 33 = 1 → c 0 ≠ 2 → c 51 ≠ 2 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k402 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k2 p0 hu a1)
   let p2:=fun hu=>k89 p1 hu
   let p3:=fun hu=>k379 hu a4
   let p4:=nn (fun hu=>k76 hu p2 p3)
   let p5:=fun hu=>k319 hu p4
   let p6:=fun hu=>k363 hu
   let p7:=fun hu=>k80 p1 hu
   let p8:=fun hu=>k390 hu a4
   let p9:=fun hu=>k401 hu a2 a3 a4
   let p10:=fun hu=>k294 a0 hu
   let p11:=nn (fun hu=>k66 p9 p10 hu)
   let p12:=fun hu=>k273 hu p11
   let p13:=fun hu=>k138 hu a4
   let p14:=fun hu=>k366 hu p12 a2 a3 p13
   let p15:=nn (fun hu=>k371 p7 hu p8 p14 a1 p13)
   let p16:=fun hu=>k299 p15 hu
   let p17:=fun hu=>k326 hu a4
   let p18:=nn (fun hu=>k72 p16 hu p17)
   let p19:=fun hu=>k49 a0 hu
   let p20:=fun hu=>k344 hu p6 p18 p8 p12 a1 p19
   let p21:=fun hu=>k115 hu p15
   let p22:=nn (fun hu=>k6 p21 p7 hu)
   let p23:=fun hu=>k120 p22 hu
   k68 p5 p20 p23
  have k404:c 0 ≠ 2 → c 51 ≠ 2 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k401 hu a1 a2 a3
   let p1:=nn (fun hu=>k399 p0 hu a1 a2 a3)
   let p2:=fun hu=>k403 hu a0 a1 a2 a3
   let p3:=fun hu=>k298 hu a3
   let p4:=nn (fun hu=>k47 hu p2 p3)
   let p5:=fun hu=>k216 hu p4
   let p6:=fun hu=>k394 hu p0 a1 a2 a3
   let p7:=fun hu=>k395 hu p5 p6 a1 a2 a3
   let p8:=nn (fun hu=>k2 p7 hu a0)
   let p9:=fun hu=>k80 p8 hu
   let p10:=fun hu=>k138 hu a3
   let p11:=nn (fun hu=>k365 p1 p9 hu a0 p10)
   let p12:=fun hu=>k115 hu p11
   let p13:=fun hu=>k391 hu p12 p6 a1 a3
   let p14:=nn (fun hu=>k6 p12 p9 hu)
   let p15:=fun hu=>k114 p14 hu
   let p16:=nn (fun hu=>k11 hu p13 p15)
   let p17:=fun hu=>k142 p16 hu
   let p18:=fun hu=>k89 p8 hu
   let p19:=fun hu=>k379 hu a3
   let p20:=nn (fun hu=>k76 hu p18 p19)
   let p21:=fun hu=>k319 hu p20
   let p22:=fun hu=>k120 p14 hu
   let p23:=nn (fun hu=>k68 p21 hu p22)
   let p24:=fun hu=>k266 hu p23
   let p25:=nn (fun hu=>k36 p17 p24 hu)
   let p26:=fun hu=>k363 hu
   let p27:=fun hu=>k207 hu p4
   let p28:=fun hu=>k299 p11 hu
   let p29:=fun hu=>k326 hu a3
   let p30:=nn (fun hu=>k72 p28 hu p29)
   let p31:=fun hu=>k220 hu p30
   let p32:=fun hu=>k348 hu p27 p31 p3
   let p33:=fun hu=>k139 p16 hu
   let p34:=fun hu=>k345 hu p32 p33 p31
   let p35:=nn (fun hu=>k38 p26 p34 hu)
   k264 p25 p35
  have k405:c 40 ≠ 1 → c 40 ≠ 2 → c 31 ≠ 1 → c 45 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k59 hu a0 a1)
   let p1:=fun hu=>k282 hu p0
   k396 p1 a0 a2 a3 a4
  have k406:c 51 ≠ 2 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu
   let p1:=nn (fun hu=>k404 hu a0 a1 a2)
   let p2:=fun hu=>k87 p1 hu
   let p3:=fun hu=>k401 hu a0 a1 a2
   let p4:=fun hu=>k394 hu p3 a0 a1 a2
   let p5:=fun hu=>k186 hu a2
   let p6:=nn (fun hu=>k405 hu p2 p4 p3 p5)
   let p7:=fun hu=>k303 hu p6
   let p8:=nn (fun hu=>k53 hu p7 a1)
   let p9:=fun hu=>k379 hu a2
   let p10:=nn (fun hu=>k384 p8 hu p9)
   let p11:=fun hu=>k227 hu p10
   let p12:=fun hu=>k278 hu p8
   let p13:=fun hu=>k337 hu
   let p14:=nn (fun hu=>k43 p12 p13 hu)
   let p15:=fun hu=>k281 p14 hu
   let p16:=fun hu=>k346 hu p11 p15
   let p17:=nn (fun hu=>k38 p0 hu p16)
   let p18:=nn (fun hu=>k392 p6 hu a0 a1 a2)
   let p19:=fun hu=>k210 p18 hu
   let p20:=fun hu=>k24 p18 hu
   let p21:=nn (fun hu=>k345 p17 hu p19 p20)
   let p22:=fun hu=>k247 hu p17
   let p23:=fun hu=>k216 p18 hu
   let p24:=fun hu=>k298 hu a2
   let p25:=nn (fun hu=>k47 p23 hu p24)
   let p26:=fun hu=>k294 p25 hu
   let p27:=nn (fun hu=>k66 p3 p26 hu)
   let p28:=fun hu=>k273 hu p27
   let p29:=fun hu=>k347 hu p22 p28
   k348 p21 p29 p20 p24
  have k407:c 0 = 2 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k87 a0 hu
   let p2:=fun hu=>k390 hu a2
   let p3:=fun hu=>k84 a0 hu
   let p4:=nn (fun hu=>k8 p2 hu p3)
   let p5:=fun hu=>k122 p4 hu
   let p6:=nn (fun hu=>k406 hu a1 a2)
   let p7:=fun hu=>k290 hu p6
   let p8:=nn (fun hu=>k44 hu p5 p7)
   let p9:=fun hu=>k285 p8 hu
   let p10:=fun hu=>k186 hu a2
   let p11:=nn (fun hu=>k405 hu p1 p5 p9 p10)
   let p12:=fun hu=>k303 hu p11
   let p13:=nn (fun hu=>k53 hu p12 a1)
   let p14:=fun hu=>k90 a0 hu
   let p15:=nn (fun hu=>k384 p13 hu p14)
   let p16:=fun hu=>k227 hu p15
   let p17:=fun hu=>k278 hu p13
   let p18:=fun hu=>k337 hu
   let p19:=nn (fun hu=>k43 p17 p18 hu)
   let p20:=fun hu=>k281 p19 hu
   let p21:=fun hu=>k346 hu p16 p20
   let p22:=nn (fun hu=>k38 p0 hu p21)
   let p23:=fun hu=>k118 hu p15
   let p24:=fun hu=>k81 a0 hu
   let p25:=nn (fun hu=>k6 p23 hu p24)
   let p26:=fun hu=>k113 p25 hu
   let p27:=fun hu=>k265 hu p15
   let p28:=fun hu=>k263 hu p22
   let p29:=nn (fun hu=>k36 p27 p28 hu)
   let p30:=fun hu=>k144 hu p29
   let p31:=nn (fun hu=>k11 hu p26 p30)
   let p32:=fun hu=>k139 p31 hu
   let p33:=fun hu=>k243 hu p22
   let p34:=fun hu=>k326 hu a2
   let p35:=nn (fun hu=>k393 p31 p33 hu p34)
   let p36:=fun hu=>k24 p35 hu
   let p37:=nn (fun hu=>k345 p22 hu p32 p36)
   let p38:=fun hu=>k247 hu p22
   let p39:=fun hu=>k276 hu p6
   let p40:=fun hu=>k347 hu p38 p39
   let p41:=fun hu=>k298 hu a2
   k348 p37 p40 p36 p41
  have k408:c 26 = 1 → c 16 = 0 → c 27 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 a1 hu
   let p1:=fun hu=>k24 a1 hu
   let p2:=nn (fun hu=>k345 a0 hu p0 p1)
   let p3:=fun hu=>k247 hu a0
   let p4:=fun hu=>k347 hu p3 a2
   k348 p2 p4 p1 a3
  have k409:c 16 = 0 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k336 hu
   let p1:=fun hu=>k363 hu
   let p2:=nn (fun hu=>k406 hu a1 a2)
   let p3:=fun hu=>k276 hu p2
   let p4:=fun hu=>k298 hu a2
   let p5:=fun hu=>k408 hu a0 p3 p4
   let p6:=nn (fun hu=>k38 p1 p5 hu)
   let p7:=fun hu=>k166 hu p6
   let p8:=nn (fun hu=>k14 hu p0 p7)
   let p9:=fun hu=>k167 p8 hu
   let p10:=fun hu=>k398 hu p9 a1
   let p11:=fun hu=>k379 hu a2
   let p12:=nn (fun hu=>k76 hu p10 p11)
   let p13:=fun hu=>k88 hu p12
   let p14:=fun hu=>k407 hu a1 a2
   let p15:=nn (fun hu=>k2 p13 hu p14)
   let p16:=fun hu=>k80 p15 hu
   let p17:=fun hu=>k319 hu p12
   let p18:=fun hu=>k219 a0 hu
   let p19:=fun hu=>k326 hu a2
   let p20:=nn (fun hu=>k72 p18 hu p19)
   let p21:=fun hu=>k390 hu a2
   let p22:=fun hu=>k344 hu p1 p20 p21 p3 p14 p4
   let p23:=nn (fun hu=>k68 p17 p22 hu)
   let p24:=fun hu=>k120 hu p23
   let p25:=nn (fun hu=>k6 hu p16 p24)
   let p26:=fun hu=>k338 hu
   let p27:=fun hu=>k318 hu p2
   let p28:=nn (fun hu=>k65 hu p26 p27)
   let p29:=fun hu=>k241 hu p28
   let p30:=fun hu=>k138 hu a2
   let p31:=fun hu=>k339 hu p29 a1 p30
   let p32:=fun hu=>k316 hu p2
   let p33:=nn (fun hu=>k63 hu p31 p32)
   let p34:=nn (fun hu=>k365 p33 p16 hu p14 p30)
   k115 p25 p34
  have k410:c 52 = 0 → c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k319 hu a0
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k88 hu a0
   let p3:=fun hu=>k407 hu a1 a2
   let p4:=nn (fun hu=>k2 p2 hu p3)
   let p5:=fun hu=>k80 p4 hu
   let p6:=fun hu=>k390 hu a2
   let p7:=fun hu=>k338 hu
   let p8:=nn (fun hu=>k406 hu a1 a2)
   let p9:=fun hu=>k318 hu p8
   let p10:=nn (fun hu=>k65 hu p7 p9)
   let p11:=fun hu=>k241 hu p10
   let p12:=fun hu=>k138 hu a2
   let p13:=fun hu=>k339 hu p11 a1 p12
   let p14:=nn (fun hu=>k371 p5 hu p6 p13 p3 p12)
   let p15:=fun hu=>k299 p14 hu
   let p16:=fun hu=>k326 hu a2
   let p17:=nn (fun hu=>k72 p15 hu p16)
   let p18:=fun hu=>k276 hu p8
   let p19:=fun hu=>k298 hu a2
   let p20:=fun hu=>k344 hu p1 p17 p6 p18 p3 p19
   let p21:=fun hu=>k115 hu p14
   let p22:=nn (fun hu=>k6 p21 p5 hu)
   let p23:=fun hu=>k120 p22 hu
   k68 p0 p20 p23
  have k411:c 36 ≠ 2 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k338 hu
   let p1:=nn (fun hu=>k406 hu a0 a1)
   let p2:=fun hu=>k318 hu p1
   let p3:=nn (fun hu=>k65 hu p0 p2)
   let p4:=fun hu=>k241 hu p3
   let p5:=fun hu=>k138 hu a1
   let p6:=fun hu=>k339 hu p4 a0 p5
   let p7:=fun hu=>k316 hu p1
   let p8:=nn (fun hu=>k63 hu p6 p7)
   let p9:=fun hu=>k363 hu
   let p10:=fun hu=>k410 hu a0 a1
   let p11:=fun hu=>k379 hu a1
   let p12:=nn (fun hu=>k76 p10 hu p11)
   let p13:=nn (fun hu=>k398 p12 hu a0)
   let p14:=fun hu=>k224 hu p13
   let p15:=fun hu=>k57 p13 hu
   let p16:=fun hu=>k346 hu p14 p15
   let p17:=nn (fun hu=>k38 p9 hu p16)
   let p18:=fun hu=>k243 hu p17
   let p19:=fun hu=>k409 hu a0 a1
   let p20:=fun hu=>k326 hu a1
   let p21:=fun hu=>k393 hu p18 p19 p20
   let p22:=fun hu=>k306 hu p12
   let p23:=nn (fun hu=>k53 hu p22 a0)
   let p24:=nn (fun hu=>k384 p23 hu p11)
   let p25:=fun hu=>k265 hu p24
   let p26:=fun hu=>k263 hu p17
   let p27:=nn (fun hu=>k36 p25 p26 hu)
   let p28:=fun hu=>k144 hu p27
   let p29:=nn (fun hu=>k11 p21 hu p28)
   let p30:=fun hu=>k113 hu p29
   let p31:=fun hu=>k407 hu a0 a1
   let p32:=nn (fun hu=>k365 p8 p30 hu p31 p5)
   let p33:=fun hu=>k146 p29 hu
   let p34:=nn (fun hu=>k72 hu p33 p20)
   k299 p32 p34
  have k412:c 46 = 0 → c 0 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k319 a0 hu
   let p1:=fun hu=>k379 hu a2
   let p2:=nn (fun hu=>k76 p0 hu p1)
   let p3:=fun hu=>k89 hu p2
   let p4:=nn (fun hu=>k2 hu p3 a1)
   let p5:=fun hu=>k85 p4 hu
   let p6:=nn (fun hu=>k411 hu a2)
   let p7:=fun hu=>k304 p6 hu
   let p8:=nn (fun hu=>k59 p5 hu p7)
   let p9:=fun hu=>k179 hu p8
   let p10:=fun hu=>k186 hu a2
   let p11:=nn (fun hu=>k16 hu p9 p10)
   let p12:=fun hu=>k103 hu p11
   let p13:=fun hu=>k111 hu p6
   let p14:=nn (fun hu=>k5 p12 hu p13)
   let p15:=fun hu=>k101 p14 hu
   let p16:=fun hu=>k138 hu a2
   let p17:=nn (fun hu=>k9 hu p15 p16)
   let p18:=fun hu=>k130 p17 hu
   let p19:=fun hu=>k390 hu a2
   let p20:=fun hu=>k133 p17 hu
   let p21:=nn (fun hu=>k383 p6 hu p12)
   let p22:=fun hu=>k240 p21 hu
   let p23:=nn (fun hu=>k63 p20 hu p22)
   let p24:=fun hu=>k128 hu p23
   let p25:=nn (fun hu=>k8 p19 p24 hu)
   let p26:=fun hu=>k126 p25 hu
   let p27:=nn (fun hu=>k50 p18 hu p26)
   let p28:=fun hu=>k300 p27 hu
   let p29:=fun hu=>k326 hu a2
   let p30:=nn (fun hu=>k72 hu p28 p29)
   let p31:=fun hu=>k145 hu p30
   let p32:=fun hu=>k265 hu a0
   let p33:=fun hu=>k363 hu
   let p34:=fun hu=>k227 hu a0
   let p35:=fun hu=>k337 hu
   let p36:=fun hu=>k279 hu p6
   let p37:=nn (fun hu=>k43 hu p35 p36)
   let p38:=fun hu=>k280 p37 hu
   let p39:=fun hu=>k308 hu p2
   let p40:=nn (fun hu=>k56 p38 p39 hu)
   let p41:=fun hu=>k226 hu p40
   let p42:=nn (fun hu=>k27 p34 hu p41)
   let p43:=fun hu=>k222 p42 hu
   let p44:=nn (fun hu=>k38 p33 p43 hu)
   let p45:=fun hu=>k264 hu p44
   let p46:=nn (fun hu=>k36 p32 hu p45)
   let p47:=fun hu=>k143 hu p46
   let p48:=fun hu=>k118 hu a0
   let p49:=fun hu=>k116 hu p27
   let p50:=nn (fun hu=>k6 p48 p49 hu)
   let p51:=fun hu=>k114 p50 hu
   k11 p31 p47 p51
  have k413:c 52 = 1 → c 3 ≠ 1 → c 46 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k89 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a3)
   let p2:=fun hu=>k79 p1 hu
   let p3:=fun hu=>k320 hu a0
   let p4:=nn (fun hu=>k68 a2 p3 hu)
   let p5:=fun hu=>k120 hu p4
   k6 p2 a1 p5
  have k414:c 3 ≠ 1 → c 0 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k412 hu a1 a2
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k390 hu a2
   let p3:=fun hu=>k413 hu a0 p0 a1
   let p4:=fun hu=>k379 hu a2
   let p5:=nn (fun hu=>k76 hu p3 p4)
   let p6:=fun hu=>k88 hu p5
   let p7:=nn (fun hu=>k2 p6 hu a1)
   let p8:=fun hu=>k86 p7 hu
   let p9:=nn (fun hu=>k411 hu a2)
   let p10:=fun hu=>k304 p9 hu
   let p11:=nn (fun hu=>k59 hu p8 p10)
   let p12:=fun hu=>k178 hu p11
   let p13:=fun hu=>k186 hu a2
   let p14:=nn (fun hu=>k16 p12 hu p13)
   let p15:=fun hu=>k104 hu p14
   let p16:=fun hu=>k111 hu p9
   let p17:=nn (fun hu=>k5 hu p15 p16)
   let p18:=fun hu=>k100 p17 hu
   let p19:=fun hu=>k138 hu a2
   let p20:=nn (fun hu=>k9 p18 hu p19)
   let p21:=fun hu=>k134 p20 hu
   let p22:=nn (fun hu=>k371 a0 hu p2 p21 a1 p19)
   let p23:=fun hu=>k299 p22 hu
   let p24:=fun hu=>k326 hu a2
   let p25:=nn (fun hu=>k72 p23 hu p24)
   let p26:=fun hu=>k282 hu p11
   let p27:=fun hu=>k83 p7 hu
   let p28:=nn (fun hu=>k8 p2 p27 hu)
   let p29:=fun hu=>k123 p28 hu
   let p30:=nn (fun hu=>k44 p26 hu p29)
   let p31:=nn (fun hu=>k374 p30 p21 p2 hu)
   let p32:=fun hu=>k276 hu p31
   let p33:=fun hu=>k298 hu a2
   let p34:=fun hu=>k344 hu p1 p25 p2 p32 a1 p33
   let p35:=fun hu=>k115 hu p22
   let p36:=nn (fun hu=>k6 p35 a0 hu)
   let p37:=fun hu=>k120 p36 hu
   k68 p0 p34 p37
  have k415:c 0 ≠ 2 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k390 hu a1
   let p1:=nn (fun hu=>k414 hu a0 a1)
   let p2:=fun hu=>k80 hu p1
   let p3:=nn (fun hu=>k2 hu p2 a0)
   let p4:=fun hu=>k85 p3 hu
   let p5:=nn (fun hu=>k411 hu a1)
   let p6:=fun hu=>k304 p5 hu
   let p7:=nn (fun hu=>k59 p4 hu p6)
   let p8:=fun hu=>k179 hu p7
   let p9:=fun hu=>k186 hu a1
   let p10:=nn (fun hu=>k16 hu p8 p9)
   let p11:=fun hu=>k103 hu p10
   let p12:=fun hu=>k111 hu p5
   let p13:=nn (fun hu=>k5 p11 hu p12)
   let p14:=fun hu=>k101 p13 hu
   let p15:=fun hu=>k138 hu a1
   let p16:=nn (fun hu=>k9 hu p14 p15)
   let p17:=fun hu=>k133 p16 hu
   let p18:=nn (fun hu=>k383 p5 hu p11)
   let p19:=fun hu=>k240 p18 hu
   let p20:=nn (fun hu=>k63 p17 hu p19)
   let p21:=fun hu=>k128 hu p20
   let p22:=fun hu=>k130 p16 hu
   let p23:=fun hu=>k116 p1 hu
   let p24:=nn (fun hu=>k50 p22 p23 hu)
   let p25:=fun hu=>k126 hu p24
   k8 p0 p21 p25
  have k416:c 2 ≠ 0 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k411 hu a1)
   let p1:=fun hu=>k111 hu p0
   let p2:=nn (fun hu=>k5 a0 hu p1)
   let p3:=fun hu=>k101 p2 hu
   let p4:=fun hu=>k138 hu a1
   let p5:=nn (fun hu=>k9 hu p3 p4)
   let p6:=fun hu=>k390 hu a1
   let p7:=nn (fun hu=>k415 hu a1)
   let p8:=fun hu=>k84 p7 hu
   let p9:=nn (fun hu=>k8 p6 hu p8)
   let p10:=fun hu=>k128 p9 hu
   let p11:=nn (fun hu=>k383 p0 hu a0)
   let p12:=fun hu=>k240 p11 hu
   let p13:=nn (fun hu=>k63 hu p10 p12)
   k133 p5 p13
  have k417:c 46 = 0 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k416 hu a1)
   let p1:=fun hu=>k103 p0 hu
   let p2:=fun hu=>k186 hu a1
   let p3:=nn (fun hu=>k16 p1 hu p2)
   let p4:=fun hu=>k179 p3 hu
   let p5:=nn (fun hu=>k415 hu a1)
   let p6:=fun hu=>k87 p5 hu
   let p7:=fun hu=>k390 hu a1
   let p8:=fun hu=>k84 p5 hu
   let p9:=nn (fun hu=>k8 p7 hu p8)
   let p10:=fun hu=>k122 p9 hu
   let p11:=nn (fun hu=>k405 p4 p6 p10 hu p2)
   let p12:=fun hu=>k293 hu p11
   let p13:=fun hu=>k298 hu a1
   let p14:=nn (fun hu=>k47 p12 hu p13)
   let p15:=fun hu=>k208 hu p14
   let p16:=fun hu=>k271 hu p11
   let p17:=nn (fun hu=>k59 hu p4 p6)
   let p18:=fun hu=>k282 hu p17
   let p19:=nn (fun hu=>k44 p18 p10 hu)
   let p20:=fun hu=>k290 p19 hu
   let p21:=fun hu=>k369 hu p20
   let p22:=nn (fun hu=>k40 p16 p21 hu)
   let p23:=fun hu=>k206 hu p22
   let p24:=nn (fun hu=>k21 hu p15 p23)
   let p25:=fun hu=>k201 p24 hu
   let p26:=fun hu=>k328 hu
   let p27:=fun hu=>k270 p22 hu
   let p28:=nn (fun hu=>k41 p26 hu p27)
   let p29:=fun hu=>k249 hu p28
   let p30:=fun hu=>k363 hu
   let p31:=fun hu=>k227 hu a0
   let p32:=fun hu=>k337 hu
   let p33:=nn (fun hu=>k411 hu a1)
   let p34:=fun hu=>k279 hu p33
   let p35:=nn (fun hu=>k43 hu p32 p34)
   let p36:=fun hu=>k280 p35 hu
   let p37:=fun hu=>k319 a0 hu
   let p38:=fun hu=>k379 hu a1
   let p39:=nn (fun hu=>k76 p37 hu p38)
   let p40:=fun hu=>k308 hu p39
   let p41:=nn (fun hu=>k56 p36 p40 hu)
   let p42:=fun hu=>k226 hu p41
   let p43:=nn (fun hu=>k27 p31 hu p42)
   let p44:=fun hu=>k222 p43 hu
   let p45:=nn (fun hu=>k38 p30 p44 hu)
   let p46:=fun hu=>k248 hu p45
   k33 p25 p29 p46
  have k418:c 53 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k416 hu a0)
   let p1:=fun hu=>k103 p0 hu
   let p2:=fun hu=>k186 hu a0
   let p3:=nn (fun hu=>k16 p1 hu p2)
   let p4:=fun hu=>k179 p3 hu
   let p5:=nn (fun hu=>k415 hu a0)
   let p6:=fun hu=>k87 p5 hu
   let p7:=fun hu=>k390 hu a0
   let p8:=fun hu=>k84 p5 hu
   let p9:=nn (fun hu=>k8 p7 hu p8)
   let p10:=fun hu=>k122 p9 hu
   let p11:=nn (fun hu=>k405 p4 p6 p10 hu p2)
   let p12:=fun hu=>k293 hu p11
   let p13:=fun hu=>k298 hu a0
   let p14:=nn (fun hu=>k47 p12 hu p13)
   let p15:=fun hu=>k217 hu p14
   let p16:=fun hu=>k208 hu p14
   let p17:=fun hu=>k271 hu p11
   let p18:=nn (fun hu=>k59 hu p4 p6)
   let p19:=fun hu=>k282 hu p18
   let p20:=nn (fun hu=>k44 p19 p10 hu)
   let p21:=fun hu=>k290 p20 hu
   let p22:=fun hu=>k369 hu p21
   let p23:=nn (fun hu=>k40 p17 p22 hu)
   let p24:=fun hu=>k206 hu p23
   let p25:=nn (fun hu=>k21 hu p16 p24)
   let p26:=fun hu=>k198 p25 hu
   let p27:=fun hu=>k363 hu
   let p28:=fun hu=>k201 p25 hu
   let p29:=fun hu=>k328 hu
   let p30:=fun hu=>k270 p23 hu
   let p31:=nn (fun hu=>k41 p29 hu p30)
   let p32:=fun hu=>k249 hu p31
   let p33:=nn (fun hu=>k33 p28 p32 hu)
   let p34:=fun hu=>k248 p33 hu
   let p35:=nn (fun hu=>k38 p27 hu p34)
   let p36:=fun hu=>k245 hu p35
   let p37:=nn (fun hu=>k32 p26 p36 hu)
   let p38:=fun hu=>k215 hu p37
   let p39:=nn (fun hu=>k23 hu p15 p38)
   let p40:=fun hu=>k210 p39 hu
   let p41:=fun hu=>k243 hu p35
   let p42:=fun hu=>k263 hu p35
   let p43:=fun hu=>k417 hu a0
   let p44:=nn (fun hu=>k400 hu p11 p21 a0)
   let p45:=fun hu=>k119 p44 hu
   let p46:=nn (fun hu=>k68 p43 p45 hu)
   let p47:=fun hu=>k267 hu p46
   let p48:=nn (fun hu=>k36 hu p42 p47)
   let p49:=fun hu=>k142 hu p48
   let p50:=fun hu=>k113 p44 hu
   let p51:=nn (fun hu=>k11 p49 p50 hu)
   let p52:=fun hu=>k141 p51 hu
   k30 p40 p41 p52
  have k419:c 15 = 1 → c 16 ≠ 1 → c 33 ≠ 0 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=nn (fun hu=>k32 hu p0 a3)
   let p2:=fun hu=>k213 hu p1
   let p3:=fun hu=>k208 a0 hu
   let p4:=nn (fun hu=>k47 a2 p3 hu)
   let p5:=fun hu=>k218 hu p4
   k23 p2 a1 p5
  have k420:c 15 = 0 → c 27 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k201 a0 hu
   let p2:=nn (fun hu=>k33 p1 hu a2)
   let p3:=fun hu=>k249 p2 hu
   let p4:=fun hu=>k204 a0 hu
   let p5:=nn (fun hu=>k40 p4 a1 hu)
   let p6:=fun hu=>k270 p5 hu
   k41 p0 p3 p6
  have k421:c 31 = 2 → c 15 ≠ 1 → c 33 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=fun hu=>k369 hu p0
   let p2:=fun hu=>k420 hu p1 a3
   let p3:=nn (fun hu=>k21 p2 a1 hu)
   let p4:=fun hu=>k206 p3 hu
   let p5:=nn (fun hu=>k40 hu p1 p4)
   let p6:=fun hu=>k271 p5 hu
   let p7:=fun hu=>k209 p3 hu
   let p8:=nn (fun hu=>k47 a2 hu p7)
   let p9:=fun hu=>k294 p8 hu
   let p10:=fun hu=>k287 a0 hu
   k66 p6 p9 p10
  have k422:c 15 ≠ 1 → c 31 ≠ 1 → c 33 ≠ 0 → c 11 ≠ 0 → c 22 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k421 hu a0 a2 a4
   let p1:=nn (fun hu=>k44 hu a1 p0)
   let p2:=fun hu=>k285 p1 hu
   let p3:=fun hu=>k282 p1 hu
   let p4:=nn (fun hu=>k59 p3 hu a5)
   let p5:=fun hu=>k179 hu p4
   let p6:=nn (fun hu=>k16 a3 p5 hu)
   let p7:=fun hu=>k183 p6 hu
   let p8:=nn (fun hu=>k66 p2 hu p7)
   let p9:=fun hu=>k272 hu p8
   let p10:=fun hu=>k420 hu p9 a4
   let p11:=nn (fun hu=>k21 p10 a0 hu)
   let p12:=fun hu=>k294 hu p8
   let p13:=nn (fun hu=>k47 a2 p12 hu)
   k209 p11 p13
  have k423:c 16 = 1 → c 5 = 1 → c 20 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k131 a1 hu
   let p1:=fun hu=>k137 a1 hu
   let p2:=fun hu=>k418 hu
   let p3:=nn (fun hu=>k78 hu p1 p2)
   let p4:=fun hu=>k324 hu p3
   let p5:=fun hu=>k220 a0 hu
   let p6:=nn (fun hu=>k72 p4 p5 hu)
   let p7:=fun hu=>k301 hu p6
   let p8:=nn (fun hu=>k50 hu p0 p7)
   let p9:=fun hu=>k115 hu p8
   let p10:=fun hu=>k211 a0 hu
   let p11:=nn (fun hu=>k30 hu p10 a2)
   let p12:=fun hu=>k139 hu p11
   let p13:=fun hu=>k147 hu p6
   let p14:=nn (fun hu=>k11 p12 hu p13)
   let p15:=fun hu=>k113 hu p14
   k6 p9 p15 a3
  have k424:c 5 = 1 → c 43 ≠ 1 → c 26 = 2 → c 40 ≠ 2 → c 2 ≠ 2 → c 3 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k244 hu a2
   let p1:=fun hu=>k423 hu a0 p0 a5
   let p2:=fun hu=>k137 a0 hu
   let p3:=fun hu=>k418 hu
   let p4:=nn (fun hu=>k78 hu p2 p3)
   let p5:=fun hu=>k296 hu p4
   let p6:=fun hu=>k246 hu a2
   let p7:=fun hu=>k419 hu p1 p5 p6
   let p8:=fun hu=>k101 hu a0
   let p9:=nn (fun hu=>k5 hu p8 a4)
   let p10:=fun hu=>k103 p9 hu
   let p11:=fun hu=>k248 hu a2
   let p12:=nn (fun hu=>k422 p7 hu p5 p10 p11 a3)
   let p13:=fun hu=>k289 p12 hu
   let p14:=fun hu=>k122 hu p12
   let p15:=fun hu=>k283 p12 hu
   let p16:=nn (fun hu=>k59 hu p15 a3)
   let p17:=fun hu=>k85 hu p16
   let p18:=nn (fun hu=>k2 p17 a6 hu)
   let p19:=fun hu=>k84 p18 hu
   let p20:=nn (fun hu=>k8 hu p14 p19)
   let p21:=fun hu=>k127 p20 hu
   let p22:=nn (fun hu=>k63 p21 a1 hu)
   let p23:=fun hu=>k316 p22 hu
   let p24:=nn (fun hu=>k75 hu p13 p23)
   let p25:=fun hu=>k274 hu p24
   let p26:=fun hu=>k369 hu p23
   let p27:=fun hu=>k420 hu p26 p11
   let p28:=nn (fun hu=>k21 p27 p7 hu)
   let p29:=fun hu=>k206 p28 hu
   k40 p25 p26 p29
  have k425:c 43 ≠ 1 → c 5 ≠ 2 → c 26 = 2 → c 3 ≠ 2 → c 36 = 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k304 a4 hu
   let p1:=fun hu=>k111 hu a4
   let p2:=fun hu=>k424 hu a0 a2 p0 p1 a3 a5
   let p3:=nn (fun hu=>k9 hu p2 a1)
   let p4:=fun hu=>k100 hu p3
   let p5:=nn (fun hu=>k383 a4 hu p4)
   let p6:=fun hu=>k133 p3 hu
   let p7:=nn (fun hu=>k63 p6 a0 hu)
   k240 p5 p7
  have k426:c 16 = 0 → c 5 = 0 → c 20 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=nn (fun hu=>k30 p0 hu a2)
   let p2:=fun hu=>k140 hu p1
   let p3:=fun hu=>k219 a0 hu
   let p4:=fun hu=>k136 a1 hu
   let p5:=fun hu=>k100 hu a1
   let p6:=fun hu=>k416 p5 hu
   let p7:=nn (fun hu=>k78 p4 hu p6)
   let p8:=fun hu=>k325 hu p7
   let p9:=nn (fun hu=>k72 p3 p8 hu)
   let p10:=fun hu=>k147 hu p9
   let p11:=nn (fun hu=>k11 hu p2 p10)
   let p12:=fun hu=>k112 hu p11
   let p13:=fun hu=>k130 a1 hu
   let p14:=fun hu=>k301 hu p9
   let p15:=nn (fun hu=>k50 p13 hu p14)
   let p16:=fun hu=>k116 hu p15
   k6 p12 p16 a3
  have k427:c 31 = 1 → c 45 ≠ 0 → c 11 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k283 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a3)
   let p2:=fun hu=>k178 hu p1
   let p3:=fun hu=>k286 a0 hu
   let p4:=nn (fun hu=>k66 a1 p3 hu)
   let p5:=fun hu=>k183 hu p4
   k16 p2 a2 p5
  have k428:c 4 = 2 → c 34 ≠ 0 → c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k84 hu a0
   let p1:=nn (fun hu=>k413 a2 hu a3 p0)
   let p2:=fun hu=>k126 a0 hu
   let p3:=nn (fun hu=>k50 a1 hu p2)
   k116 p1 p3
  have k429:c 5 ≠ 2 → c 26 = 2 → c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k320 hu a2
   let p1:=nn (fun hu=>k68 a3 p0 hu)
   let p2:=fun hu=>k120 hu p1
   let p3:=fun hu=>k77 a2 hu
   let p4:=fun hu=>k384 hu a3 p3
   let p5:=fun hu=>k306 hu a2
   let p6:=nn (fun hu=>k53 p4 p5 hu)
   let p7:=fun hu=>k89 hu a2
   let p8:=nn (fun hu=>k425 hu a0 a1 p2 p6 p7)
   let p9:=fun hu=>k128 hu p8
   let p10:=fun hu=>k134 hu p8
   let p11:=nn (fun hu=>k9 hu p10 a0)
   let p12:=fun hu=>k130 p11 hu
   let p13:=fun hu=>k428 hu p12 a2 a3
   let p14:=nn (fun hu=>k8 hu p9 p13)
   let p15:=fun hu=>k121 p14 hu
   let p16:=fun hu=>k337 hu
   let p17:=fun hu=>k279 hu p6
   let p18:=nn (fun hu=>k43 hu p16 p17)
   let p19:=fun hu=>k236 hu p18
   let p20:=fun hu=>k239 hu p8
   let p21:=nn (fun hu=>k29 p19 p20 hu)
   let p22:=fun hu=>k64 hu p8
   let p23:=nn (fun hu=>k389 p21 hu p22)
   let p24:=fun hu=>k290 hu p23
   let p25:=nn (fun hu=>k44 p15 hu p24)
   let p26:=fun hu=>k100 hu p11
   let p27:=fun hu=>k111 hu p6
   let p28:=nn (fun hu=>k5 p26 hu p27)
   let p29:=fun hu=>k104 p28 hu
   let p30:=fun hu=>k304 p6 hu
   let p31:=nn (fun hu=>k427 p25 hu p29 p30)
   let p32:=fun hu=>k271 hu p31
   let p33:=fun hu=>k276 hu p23
   let p34:=nn (fun hu=>k40 p32 hu p33)
   let p35:=fun hu=>k205 hu p34
   let p36:=fun hu=>k293 hu p31
   let p37:=fun hu=>k136 p11 hu
   let p38:=fun hu=>k418 hu
   let p39:=nn (fun hu=>k78 p37 hu p38)
   let p40:=fun hu=>k297 hu p39
   let p41:=nn (fun hu=>k47 p36 p40 hu)
   let p42:=fun hu=>k209 hu p41
   let p43:=nn (fun hu=>k21 hu p35 p42)
   let p44:=fun hu=>k198 p43 hu
   let p45:=fun hu=>k244 hu a1
   let p46:=fun hu=>k426 hu p11 p45 p2
   let p47:=fun hu=>k218 hu p41
   let p48:=nn (fun hu=>k23 p46 hu p47)
   let p49:=fun hu=>k214 p48 hu
   let p50:=fun hu=>k246 hu a1
   k32 p44 p49 p50
  have k430:c 16 = 1 → c 15 ≠ 1 → c 33 ≠ 0 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 a0 hu
   let p1:=nn (fun hu=>k32 hu p0 a3)
   let p2:=fun hu=>k198 hu p1
   let p3:=fun hu=>k217 a0 hu
   let p4:=nn (fun hu=>k47 a2 p3 hu)
   let p5:=fun hu=>k209 hu p4
   k21 p2 a1 p5
  have k431:c 50 = 2 → c 16 ≠ 1 → c 6 ≠ 0 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k221 hu a0
   let p1:=nn (fun hu=>k23 hu a1 p0)
   let p2:=fun hu=>k210 p1 hu
   let p3:=fun hu=>k147 hu a0
   let p4:=nn (fun hu=>k11 a2 hu p3)
   let p5:=fun hu=>k140 p4 hu
   k30 p2 p5 a3
  have k432:c 16 ≠ 1 → c 33 ≠ 0 → c 6 ≠ 0 → c 50 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k431 hu a0 a2 a4
   let p1:=nn (fun hu=>k72 hu a3 p0)
   let p2:=fun hu=>k324 p1 hu
   let p3:=fun hu=>k418 hu
   let p4:=nn (fun hu=>k78 p2 hu p3)
   let p5:=fun hu=>k297 hu p4
   let p6:=fun hu=>k219 hu p1
   let p7:=nn (fun hu=>k23 p6 a0 hu)
   let p8:=fun hu=>k218 p7 hu
   k47 a1 p5 p8
  have k433:c 33 ≠ 0 → c 45 ≠ 1 → c 27 ≠ 2 → c 6 ≠ 0 → c 50 ≠ 1 → c 26 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k244 hu a5
   let p1:=nn (fun hu=>k432 hu a0 a3 a4 p0)
   let p2:=fun hu=>k246 hu a5
   let p3:=nn (fun hu=>k430 p1 hu a0 p2)
   let p4:=fun hu=>k205 p3 hu
   let p5:=nn (fun hu=>k40 hu p4 a2)
   let p6:=fun hu=>k217 p1 hu
   let p7:=nn (fun hu=>k47 a0 p6 hu)
   let p8:=fun hu=>k295 p7 hu
   let p9:=nn (fun hu=>k66 hu a1 p8)
   k271 p5 p9
  have k434:c 34 ≠ 0 → c 26 = 2 → c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k429 hu a1 a2 a3)
   let p1:=fun hu=>k132 p0 hu
   let p2:=nn (fun hu=>k50 a0 hu p1)
   let p3:=fun hu=>k125 hu p2
   let p4:=fun hu=>k428 hu a0 a2 a3
   let p5:=nn (fun hu=>k8 hu p3 p4)
   let p6:=fun hu=>k121 p5 hu
   let p7:=fun hu=>k337 hu
   let p8:=fun hu=>k77 a2 hu
   let p9:=fun hu=>k384 hu a3 p8
   let p10:=fun hu=>k306 hu a2
   let p11:=nn (fun hu=>k53 p9 p10 hu)
   let p12:=fun hu=>k279 hu p11
   let p13:=nn (fun hu=>k43 hu p7 p12)
   let p14:=fun hu=>k236 hu p13
   let p15:=fun hu=>k127 p5 hu
   let p16:=fun hu=>k135 p0 hu
   let p17:=nn (fun hu=>k63 p15 hu p16)
   let p18:=fun hu=>k239 hu p17
   let p19:=nn (fun hu=>k29 p14 p18 hu)
   let p20:=nn (fun hu=>k389 p19 hu p15)
   let p21:=fun hu=>k290 hu p20
   let p22:=nn (fun hu=>k44 p6 hu p21)
   let p23:=fun hu=>k286 p22 hu
   let p24:=fun hu=>k276 hu p20
   let p25:=fun hu=>k116 hu p2
   let p26:=fun hu=>k320 hu a2
   let p27:=nn (fun hu=>k68 a3 p26 hu)
   let p28:=fun hu=>k120 hu p27
   let p29:=nn (fun hu=>k6 hu p25 p28)
   let p30:=fun hu=>k112 p29 hu
   let p31:=fun hu=>k300 p2 hu
   let p32:=nn (fun hu=>k433 hu p23 p24 p30 p31 a1)
   let p33:=fun hu=>k293 p32 hu
   let p34:=fun hu=>k304 p11 hu
   let p35:=nn (fun hu=>k427 p22 p33 hu p34)
   let p36:=fun hu=>k296 p32 hu
   let p37:=fun hu=>k418 hu
   let p38:=nn (fun hu=>k78 p36 hu p37)
   k185 p35 p38
  have k435:c 33 = 0 → c 6 ≠ 1 → c 50 ≠ 0 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k296 a0 hu
   let p1:=fun hu=>k418 hu
   let p2:=nn (fun hu=>k78 p0 hu p1)
   let p3:=fun hu=>k325 hu p2
   let p4:=nn (fun hu=>k72 a2 p3 hu)
   let p5:=fun hu=>k147 hu p4
   let p6:=nn (fun hu=>k11 hu a1 p5)
   let p7:=fun hu=>k139 p6 hu
   let p8:=fun hu=>k216 hu a0
   let p9:=fun hu=>k221 hu p4
   let p10:=nn (fun hu=>k23 p8 hu p9)
   let p11:=fun hu=>k211 p10 hu
   k30 p7 p11 a3
  have k436:c 31 = 1 → c 4 ≠ 0 → c 40 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k283 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a2)
   let p2:=fun hu=>k85 hu p1
   let p3:=fun hu=>k122 hu a0
   let p4:=nn (fun hu=>k8 a1 p3 hu)
   let p5:=fun hu=>k84 hu p4
   k2 p2 a3 p5
  have k437:c 31 ≠ 1 → c 15 ≠ 1 → c 40 ≠ 2 → c 33 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k422 a1 a0 a3 hu a4 a2)
   let p1:=fun hu=>k184 p0 hu
   let p2:=fun hu=>k418 hu
   let p3:=nn (fun hu=>k78 p1 hu p2)
   let p4:=fun hu=>k297 hu p3
   let p5:=nn (fun hu=>k47 a3 p4 hu)
   let p6:=fun hu=>k209 hu p5
   let p7:=nn (fun hu=>k21 hu a1 p6)
   let p8:=fun hu=>k181 p0 hu
   let p9:=fun hu=>k295 p5 hu
   let p10:=nn (fun hu=>k66 p8 hu p9)
   let p11:=fun hu=>k272 hu p10
   k420 p7 p11 a4
  have k438:c 26 = 2 → c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k434 hu a0 a1 a2)
   let p1:=fun hu=>k124 hu p0
   let p2:=fun hu=>k77 a1 hu
   let p3:=fun hu=>k384 hu a2 p2
   let p4:=fun hu=>k306 hu a1
   let p5:=nn (fun hu=>k53 p3 p4 hu)
   let p6:=fun hu=>k304 p5 hu
   let p7:=fun hu=>k89 hu a1
   let p8:=fun hu=>k436 hu p1 p6 p7
   let p9:=fun hu=>k115 hu p0
   let p10:=fun hu=>k320 hu a1
   let p11:=nn (fun hu=>k68 a2 p10 hu)
   let p12:=fun hu=>k120 hu p11
   let p13:=nn (fun hu=>k6 p9 hu p12)
   let p14:=fun hu=>k113 p13 hu
   let p15:=fun hu=>k299 p0 hu
   let p16:=fun hu=>k244 hu a0
   let p17:=fun hu=>k435 hu p14 p15 p16
   let p18:=fun hu=>k248 hu a0
   let p19:=nn (fun hu=>k437 p8 hu p6 p17 p18)
   let p20:=fun hu=>k246 hu a0
   let p21:=nn (fun hu=>k419 p19 hu p17 p20)
   let p22:=fun hu=>k211 p21 hu
   let p23:=nn (fun hu=>k30 hu p22 p16)
   let p24:=fun hu=>k139 hu p23
   let p25:=fun hu=>k220 p21 hu
   let p26:=nn (fun hu=>k72 p15 p25 hu)
   let p27:=fun hu=>k147 hu p26
   k11 p24 p14 p27
  have k439:c 50 = 2 → c 4 ≠ 0 → c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k438 hu a2 a3
   let p2:=nn (fun hu=>k38 p0 hu p1)
   let p3:=fun hu=>k263 hu p2
   let p4:=fun hu=>k320 hu a2
   let p5:=nn (fun hu=>k68 a3 p4 hu)
   let p6:=fun hu=>k267 hu p5
   let p7:=nn (fun hu=>k36 hu p3 p6)
   let p8:=fun hu=>k142 hu p7
   let p9:=fun hu=>k147 hu a0
   let p10:=nn (fun hu=>k11 p8 hu p9)
   let p11:=fun hu=>k113 hu p10
   let p12:=nn (fun hu=>k413 a2 p11 a3 hu)
   let p13:=fun hu=>k84 p12 hu
   let p14:=nn (fun hu=>k8 a1 hu p13)
   let p15:=fun hu=>k120 hu p5
   let p16:=nn (fun hu=>k6 hu p11 p15)
   let p17:=fun hu=>k115 p16 hu
   let p18:=fun hu=>k301 hu a0
   let p19:=nn (fun hu=>k50 p17 hu p18)
   k125 p14 p19
  have k440:c 20 ≠ 2 → c 16 ≠ 2 → c 4 ≠ 0 → c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k77 a3 hu
   let p1:=fun hu=>k384 hu a4 p0
   let p2:=fun hu=>k306 hu a3
   let p3:=nn (fun hu=>k53 p1 p2 hu)
   let p4:=fun hu=>k363 hu
   let p5:=fun hu=>k438 hu a3 a4
   let p6:=nn (fun hu=>k38 p4 hu p5)
   let p7:=fun hu=>k243 hu p6
   let p8:=nn (fun hu=>k30 hu p7 a0)
   let p9:=fun hu=>k210 hu p8
   let p10:=nn (fun hu=>k23 p9 hu a1)
   let p11:=fun hu=>k320 hu a3
   let p12:=nn (fun hu=>k68 a4 p11 hu)
   let p13:=fun hu=>k120 hu p12
   let p14:=fun hu=>k423 p10 hu a0 p13
   let p15:=fun hu=>k220 p10 hu
   let p16:=fun hu=>k439 hu a2 a3 a4
   let p17:=nn (fun hu=>k72 hu p15 p16)
   let p18:=fun hu=>k299 hu p17
   let p19:=fun hu=>k428 hu p18 a3 a4
   let p20:=nn (fun hu=>k8 a2 hu p19)
   let p21:=fun hu=>k125 p20 hu
   let p22:=nn (fun hu=>k50 p18 p21 hu)
   let p23:=fun hu=>k132 hu p22
   let p24:=nn (fun hu=>k9 hu p14 p23)
   let p25:=fun hu=>k100 hu p24
   let p26:=nn (fun hu=>k383 p3 hu p25)
   let p27:=fun hu=>k133 p24 hu
   let p28:=fun hu=>k128 p20 hu
   let p29:=nn (fun hu=>k63 p27 p28 hu)
   k240 p26 p29
  have k441:c 6 = 1 → c 4 ≠ 0 → c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k77 a2 hu
   let p1:=fun hu=>k384 hu a3 p0
   let p2:=fun hu=>k306 hu a2
   let p3:=nn (fun hu=>k53 p1 p2 hu)
   let p4:=fun hu=>k146 a0 hu
   let p5:=fun hu=>k439 hu a1 a2 a3
   let p6:=nn (fun hu=>k72 hu p4 p5)
   let p7:=fun hu=>k324 p6 hu
   let p8:=fun hu=>k418 hu
   let p9:=nn (fun hu=>k78 p7 hu p8)
   let p10:=fun hu=>k137 hu p9
   let p11:=fun hu=>k299 hu p6
   let p12:=fun hu=>k113 hu a0
   let p13:=nn (fun hu=>k413 a2 p12 a3 hu)
   let p14:=fun hu=>k84 p13 hu
   let p15:=nn (fun hu=>k8 a1 hu p14)
   let p16:=fun hu=>k125 p15 hu
   let p17:=nn (fun hu=>k50 p11 p16 hu)
   let p18:=fun hu=>k132 hu p17
   let p19:=nn (fun hu=>k9 hu p10 p18)
   let p20:=fun hu=>k100 hu p19
   let p21:=nn (fun hu=>k383 p3 hu p20)
   let p22:=fun hu=>k133 p19 hu
   let p23:=fun hu=>k128 p15 hu
   let p24:=nn (fun hu=>k63 p22 p23 hu)
   k240 p21 p24
  have k442:c 16 = 2 → c 31 ≠ 1 → c 33 ≠ 0 → c 21 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k215 a0 hu
   let p1:=nn (fun hu=>k32 hu a3 p0)
   let p2:=fun hu=>k198 hu p1
   let p3:=fun hu=>k26 hu a0
   let p4:=fun hu=>k419 hu p3 a2 p0
   let p5:=nn (fun hu=>k437 a1 p4 a4 a2 hu)
   let p6:=fun hu=>k203 hu p5
   k21 p2 p4 p6
  have k443:c 4 ≠ 0 → c 16 ≠ 2 → c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k441 hu a0 a2 a3
   let p1:=nn (fun hu=>k440 hu a1 a0 a2 a3)
   let p2:=fun hu=>k141 hu p1
   let p3:=nn (fun hu=>k11 hu p0 p2)
   let p4:=fun hu=>k363 hu
   let p5:=fun hu=>k438 hu a2 a3
   let p6:=nn (fun hu=>k38 p4 hu p5)
   let p7:=fun hu=>k263 hu p6
   let p8:=fun hu=>k320 hu a2
   let p9:=nn (fun hu=>k68 a3 p8 hu)
   let p10:=fun hu=>k267 hu p9
   let p11:=nn (fun hu=>k36 hu p7 p10)
   k142 p3 p11
  have k444:c 31 ≠ 1 → c 33 ≠ 0 → c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k77 a2 hu
   let p1:=fun hu=>k384 hu a3 p0
   let p2:=fun hu=>k306 hu a2
   let p3:=nn (fun hu=>k53 p1 p2 hu)
   let p4:=fun hu=>k363 hu
   let p5:=fun hu=>k438 hu a2 a3
   let p6:=nn (fun hu=>k38 p4 hu p5)
   let p7:=fun hu=>k245 hu p6
   let p8:=fun hu=>k304 p3 hu
   let p9:=fun hu=>k442 hu a0 a1 p7 p8
   let p10:=nn (fun hu=>k443 hu p9 a2 a3)
   let p11:=fun hu=>k121 p10 hu
   let p12:=nn (fun hu=>k44 p11 a0 hu)
   let p13:=fun hu=>k290 p12 hu
   let p14:=fun hu=>k127 p10 hu
   let p15:=fun hu=>k389 hu p13 p14
   let p16:=nn (fun hu=>k383 p3 p15 hu)
   let p17:=fun hu=>k100 p16 hu
   let p18:=fun hu=>k337 hu
   let p19:=fun hu=>k279 hu p3
   let p20:=nn (fun hu=>k43 hu p18 p19)
   let p21:=fun hu=>k236 hu p20
   let p22:=nn (fun hu=>k29 p21 hu p15)
   let p23:=fun hu=>k239 p22 hu
   let p24:=nn (fun hu=>k63 p14 p23 hu)
   let p25:=fun hu=>k135 hu p24
   let p26:=nn (fun hu=>k9 p17 hu p25)
   let p27:=fun hu=>k137 p26 hu
   let p28:=fun hu=>k418 hu
   let p29:=nn (fun hu=>k78 hu p27 p28)
   let p30:=fun hu=>k324 hu p29
   let p31:=fun hu=>k124 p10 hu
   let p32:=fun hu=>k131 p26 hu
   let p33:=nn (fun hu=>k50 p31 p32 hu)
   let p34:=fun hu=>k301 p33 hu
   let p35:=nn (fun hu=>k72 p30 hu p34)
   let p36:=fun hu=>k220 hu p35
   let p37:=nn (fun hu=>k23 hu p36 p9)
   let p38:=fun hu=>k210 p37 hu
   let p39:=fun hu=>k243 hu p6
   let p40:=fun hu=>k263 hu p6
   let p41:=fun hu=>k320 hu a2
   let p42:=nn (fun hu=>k68 a3 p41 hu)
   let p43:=fun hu=>k267 hu p42
   let p44:=nn (fun hu=>k36 hu p40 p43)
   let p45:=fun hu=>k142 hu p44
   let p46:=fun hu=>k146 hu p35
   let p47:=nn (fun hu=>k11 p45 p46 hu)
   let p48:=fun hu=>k141 p47 hu
   k30 p38 p39 p48
  have k445:c 27 ≠ 2 → c 27 ≠ 0 → c 15 ≠ 2 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 hu a3 a0
   let p1:=nn (fun hu=>k40 a1 hu a0)
   let p2:=fun hu=>k205 hu p1
   k21 p0 p2 a2
  have k446:c 16 = 1 → c 20 ≠ 2 → c 43 ≠ 0 → c 45 ≠ 1 → c 33 ≠ 0 → c 22 ≠ 1 → c 3 ≠ 2 → c 36 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k217 a0 hu
   let p1:=nn (fun hu=>k47 a4 p0 hu)
   let p2:=fun hu=>k295 p1 hu
   let p3:=nn (fun hu=>k66 hu a3 p2)
   let p4:=fun hu=>k271 hu p3
   let p5:=fun hu=>k209 hu p1
   let p6:=nn (fun hu=>k445 hu p4 p5 a5)
   let p7:=fun hu=>k276 p6 hu
   let p8:=fun hu=>k389 hu p7 a2
   let p9:=nn (fun hu=>k383 a7 p8 hu)
   let p10:=fun hu=>k100 p9 hu
   let p11:=fun hu=>k423 a0 hu a1 a6
   let p12:=fun hu=>k337 hu
   let p13:=fun hu=>k279 hu a7
   let p14:=nn (fun hu=>k43 hu p12 p13)
   let p15:=fun hu=>k236 hu p14
   let p16:=nn (fun hu=>k29 p15 hu p8)
   let p17:=fun hu=>k239 p16 hu
   let p18:=nn (fun hu=>k63 a2 p17 hu)
   let p19:=fun hu=>k135 hu p18
   k9 p10 p11 p19
  have k447:c 20 ≠ 2 → c 43 ≠ 0 → c 34 ≠ 0 → c 51 ≠ 1 → c 45 ≠ 1 → c 33 ≠ 0 → c 6 ≠ 0 → c 22 ≠ 1 → c 21 ≠ 1 → c 20 ≠ 1 → c 3 ≠ 2 → c 36 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k30 hu a9 a0)
   let p1:=fun hu=>k210 hu p0
   let p2:=fun hu=>k446 hu a0 a1 a4 a5 a7 a10 a11
   let p3:=nn (fun hu=>k23 p1 p2 hu)
   let p4:=fun hu=>k218 p3 hu
   let p5:=nn (fun hu=>k47 a5 hu p4)
   let p6:=fun hu=>k297 p5 hu
   let p7:=fun hu=>k418 hu
   let p8:=nn (fun hu=>k78 hu p6 p7)
   let p9:=fun hu=>k136 hu p8
   let p10:=nn (fun hu=>k432 p2 a5 a6 hu a0)
   let p11:=fun hu=>k300 hu p10
   let p12:=nn (fun hu=>k50 a2 p11 hu)
   let p13:=fun hu=>k132 hu p12
   let p14:=nn (fun hu=>k9 p9 hu p13)
   let p15:=fun hu=>k134 p14 hu
   let p16:=nn (fun hu=>k63 a1 p15 hu)
   let p17:=fun hu=>k316 p16 hu
   let p18:=fun hu=>k369 hu p17
   let p19:=fun hu=>k215 p3 hu
   let p20:=nn (fun hu=>k32 hu a8 p19)
   let p21:=fun hu=>k198 hu p20
   let p22:=fun hu=>k419 hu p2 a5 p19
   let p23:=nn (fun hu=>k21 p21 p22 hu)
   let p24:=fun hu=>k206 p23 hu
   let p25:=nn (fun hu=>k40 hu p18 p24)
   let p26:=nn (fun hu=>k75 hu a3 p17)
   k274 p25 p26
  have k448:c 5 = 1 → c 50 ≠ 1 → c 34 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=fun hu=>k418 hu
   let p2:=nn (fun hu=>k78 hu p0 p1)
   let p3:=fun hu=>k324 hu p2
   let p4:=fun hu=>k131 a0 hu
   let p5:=nn (fun hu=>k50 a2 p4 hu)
   let p6:=fun hu=>k301 p5 hu
   k72 p3 a1 p6
  have k449:c 15 ≠ 2 → c 27 ≠ 2 → c 45 ≠ 1 → c 33 ≠ 0 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k347 hu a4 a1
   let p1:=nn (fun hu=>k21 p0 hu a0)
   let p2:=fun hu=>k208 p1 hu
   let p3:=nn (fun hu=>k47 a3 p2 hu)
   let p4:=nn (fun hu=>k445 a1 hu a0 a4)
   let p5:=fun hu=>k271 p4 hu
   let p6:=nn (fun hu=>k66 p5 a2 hu)
   k295 p3 p6
  have k450:c 15 = 2 → c 20 ≠ 0 → c 33 ≠ 0 → c 26 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 a0 hu
   let p1:=nn (fun hu=>k345 a3 p0 a1 hu)
   let p2:=fun hu=>k22 hu a0
   k430 p1 p2 a2 p0
  have k451:c 33 ≠ 0 → c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k77 a1 hu
   let p1:=fun hu=>k384 hu a2 p0
   let p2:=fun hu=>k306 hu a1
   let p3:=nn (fun hu=>k53 p1 p2 hu)
   let p4:=nn (fun hu=>k444 hu a0 a1 a2)
   let p5:=fun hu=>k304 p3 hu
   let p6:=fun hu=>k89 hu a1
   let p7:=nn (fun hu=>k436 p4 hu p5 p6)
   let p8:=fun hu=>k127 p7 hu
   let p9:=fun hu=>k124 p7 hu
   let p10:=fun hu=>k289 p4 hu
   let p11:=fun hu=>k286 p4 hu
   let p12:=fun hu=>k363 hu
   let p13:=fun hu=>k438 hu a1 a2
   let p14:=nn (fun hu=>k38 p12 hu p13)
   let p15:=fun hu=>k263 hu p14
   let p16:=fun hu=>k320 hu a1
   let p17:=nn (fun hu=>k68 a2 p16 hu)
   let p18:=fun hu=>k267 hu p17
   let p19:=nn (fun hu=>k36 hu p15 p18)
   let p20:=fun hu=>k142 hu p19
   let p21:=fun hu=>k247 hu p14
   let p22:=fun hu=>k245 hu p14
   let p23:=fun hu=>k243 hu p14
   let p24:=fun hu=>k120 hu p17
   let p25:=nn (fun hu=>k447 hu p8 p9 p10 p11 a0 p20 p21 p22 p23 p24 p3)
   let p26:=fun hu=>k31 hu p25
   let p27:=fun hu=>k450 hu p26 a0 p14
   let p28:=nn (fun hu=>k449 p27 hu p11 a0 p21)
   let p29:=fun hu=>k276 p28 hu
   let p30:=fun hu=>k389 hu p29 p8
   let p31:=nn (fun hu=>k383 p3 p30 hu)
   let p32:=fun hu=>k100 p31 hu
   let p33:=fun hu=>k141 hu p25
   let p34:=nn (fun hu=>k11 p20 hu p33)
   let p35:=fun hu=>k146 p34 hu
   let p36:=fun hu=>k448 hu p35 p9
   let p37:=fun hu=>k337 hu
   let p38:=fun hu=>k279 hu p3
   let p39:=nn (fun hu=>k43 hu p37 p38)
   let p40:=fun hu=>k236 hu p39
   let p41:=nn (fun hu=>k29 p40 hu p30)
   let p42:=fun hu=>k239 p41 hu
   let p43:=nn (fun hu=>k63 p8 p42 hu)
   let p44:=fun hu=>k135 hu p43
   k9 p32 p36 p44
  have k452:c 43 ≠ 0 → c 51 ≠ 2 → c 5 ≠ 1 → c 36 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k389 hu a1 a0
   let p1:=nn (fun hu=>k383 a3 p0 hu)
   let p2:=fun hu=>k100 p1 hu
   let p3:=nn (fun hu=>k9 p2 a2 hu)
   let p4:=fun hu=>k337 hu
   let p5:=fun hu=>k279 hu a3
   let p6:=nn (fun hu=>k43 hu p4 p5)
   let p7:=fun hu=>k236 hu p6
   let p8:=nn (fun hu=>k29 p7 hu p0)
   let p9:=fun hu=>k239 p8 hu
   let p10:=nn (fun hu=>k63 a0 p9 hu)
   k135 p3 p10
  have k453:c 43 = 0 → c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k451 hu a1 a2)
   let p1:=fun hu=>k127 hu a0
   let p2:=fun hu=>k441 hu p1 a1 a2
   let p3:=nn (fun hu=>k443 p1 hu a1 a2)
   let p4:=fun hu=>k212 p3 hu
   let p5:=nn (fun hu=>k435 p0 p2 hu p4)
   let p6:=fun hu=>k299 hu p5
   let p7:=fun hu=>k428 hu p6 a1 a2
   let p8:=nn (fun hu=>k8 p1 hu p7)
   let p9:=fun hu=>k125 p8 hu
   let p10:=fun hu=>k133 hu a0
   let p11:=fun hu=>k296 p0 hu
   let p12:=fun hu=>k418 hu
   let p13:=nn (fun hu=>k78 p11 hu p12)
   let p14:=fun hu=>k137 hu p13
   let p15:=nn (fun hu=>k9 p10 p14 hu)
   let p16:=fun hu=>k132 p15 hu
   k50 p6 p9 p16
  have k454:c 52 = 1 → c 46 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k451 hu a0 a1)
   let p1:=fun hu=>k293 p0 hu
   let p2:=fun hu=>k296 p0 hu
   let p3:=fun hu=>k418 hu
   let p4:=nn (fun hu=>k78 p2 hu p3)
   let p5:=fun hu=>k185 hu p4
   let p6:=fun hu=>k77 a0 hu
   let p7:=fun hu=>k384 hu a1 p6
   let p8:=fun hu=>k306 hu a0
   let p9:=nn (fun hu=>k53 p7 p8 hu)
   let p10:=fun hu=>k304 p9 hu
   let p11:=fun hu=>k427 hu p1 p5 p10
   let p12:=fun hu=>k453 hu a0 a1
   let p13:=fun hu=>k137 hu p4
   let p14:=nn (fun hu=>k452 p12 hu p13 p9)
   let p15:=fun hu=>k290 hu p14
   let p16:=nn (fun hu=>k44 hu p11 p15)
   let p17:=fun hu=>k121 hu p16
   let p18:=fun hu=>k316 hu p14
   let p19:=nn (fun hu=>k63 p12 hu p18)
   let p20:=fun hu=>k128 hu p19
   let p21:=nn (fun hu=>k8 p17 p20 hu)
   let p22:=fun hu=>k325 hu p4
   let p23:=fun hu=>k439 hu p17 a0 a1
   let p24:=nn (fun hu=>k72 hu p22 p23)
   let p25:=fun hu=>k299 hu p24
   k428 p21 p25 a0 a1
  have k455:c 53 = 1 → c 50 ≠ 1 → c 25 ≠ 1 → c 31 = 1 → c 40 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k185 hu a0
   let p1:=nn (fun hu=>k427 a3 hu p0 a4)
   let p2:=fun hu=>k271 hu p1
   let p3:=nn (fun hu=>k40 p2 hu a5)
   let p4:=fun hu=>k205 hu p3
   let p5:=fun hu=>k293 hu p1
   let p6:=fun hu=>k363 hu
   let p7:=fun hu=>k297 hu a0
   let p8:=nn (fun hu=>k47 p5 p7 hu)
   let p9:=fun hu=>k209 hu p8
   let p10:=nn (fun hu=>k445 a5 p2 p9 hu)
   let p11:=fun hu=>k247 p10 hu
   let p12:=nn (fun hu=>k38 p6 p11 hu)
   let p13:=fun hu=>k246 hu p12
   let p14:=fun hu=>k430 hu p4 p5 p13
   let p15:=fun hu=>k244 hu p12
   let p16:=nn (fun hu=>k432 p14 p5 hu a1 p15)
   let p17:=fun hu=>k264 hu p12
   let p18:=nn (fun hu=>k36 hu a2 p17)
   k142 p16 p18
  have k456:c 26 = 2 → c 33 ≠ 0 → c 50 ≠ 1 → c 25 ≠ 1 → c 45 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k433 a1 a4 a5 hu a2 a0)
   let p1:=fun hu=>k264 hu a0
   let p2:=nn (fun hu=>k36 hu a3 p1)
   k142 p0 p2
  have k457:c 50 ≠ 1 → c 25 ≠ 1 → c 50 ≠ 0 → c 31 = 1 → c 40 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k72 a2 a0 hu)
   let p1:=fun hu=>k286 a3 hu
   let p2:=fun hu=>k455 hu a0 a1 a3 a4 a5
   let p3:=fun hu=>k326 p0 hu
   let p4:=nn (fun hu=>k78 hu p2 p3)
   let p5:=fun hu=>k296 hu p4
   let p6:=fun hu=>k363 hu
   let p7:=fun hu=>k456 hu p5 a0 a1 p1 a5
   let p8:=nn (fun hu=>k38 p6 hu p7)
   let p9:=fun hu=>k247 hu p8
   let p10:=nn (fun hu=>k449 hu a5 p1 p5 p9)
   let p11:=fun hu=>k22 hu p10
   let p12:=fun hu=>k200 p10 hu
   let p13:=fun hu=>k430 hu p11 p5 p12
   let p14:=nn (fun hu=>k450 p10 hu p5 p8)
   let p15:=fun hu=>k139 hu p14
   let p16:=fun hu=>k31 p14 hu
   k431 p0 p13 p15 p16
  have k458:c 34 = 0 → c 31 = 1 → c 3 ≠ 1 → c 0 ≠ 2 → c 40 ≠ 2 → c 4 ≠ 0 → c 27 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k115 hu a0
   let p2:=nn (fun hu=>k6 p1 a2 hu)
   let p3:=fun hu=>k120 p2 hu
   let p4:=nn (fun hu=>k68 a7 hu p3)
   let p5:=fun hu=>k266 hu p4
   let p6:=fun hu=>k299 a0 hu
   let p7:=nn (fun hu=>k457 hu p5 p6 a1 a4 a6)
   let p8:=nn (fun hu=>k344 p4 p0 p7 a5 a6 a3 hu)
   let p9:=fun hu=>k209 hu p8
   let p10:=fun hu=>k286 a1 hu
   let p11:=fun hu=>k48 hu p8
   let p12:=nn (fun hu=>k449 p9 a6 p10 p11 hu)
   let p13:=fun hu=>k247 p12 hu
   let p14:=fun hu=>k146 hu p7
   let p15:=fun hu=>k114 p2 hu
   let p16:=nn (fun hu=>k11 hu p14 p15)
   let p17:=fun hu=>k142 p16 hu
   let p18:=nn (fun hu=>k36 p17 p5 hu)
   let p19:=fun hu=>k264 p18 hu
   k38 p0 p13 p19
  have k459:c 26 = 2 → c 33 ≠ 0 → c 50 ≠ 1 → c 45 ≠ 1 → c 3 ≠ 1 → c 27 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k433 a1 a3 a5 hu a2 a0)
   let p1:=fun hu=>k112 hu p0
   let p2:=nn (fun hu=>k6 p1 a4 hu)
   let p3:=nn (fun hu=>k456 a0 a1 a2 hu a3 a5)
   let p4:=fun hu=>k266 p3 hu
   let p5:=nn (fun hu=>k68 a6 p4 hu)
   k120 p2 p5
  have k460:c 25 ≠ 1 → c 50 ≠ 1 → c 27 ≠ 2 → c 31 = 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k457 a1 a0 hu a3 a4 a2)
   let p1:=fun hu=>k455 hu a1 a0 a3 a4 a2
   let p2:=fun hu=>k418 hu
   let p3:=nn (fun hu=>k78 hu p1 p2)
   k324 p0 p3
  have k461:c 4 = 2 → c 36 = 2 → c 4 ≠ 0 → c 51 = 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k454 hu a4
   let p1:=fun hu=>k307 a1 hu
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k88 hu p2
   let p4:=fun hu=>k84 hu a0
   let p5:=nn (fun hu=>k2 p3 hu p4)
   let p6:=fun hu=>k86 p5 hu
   let p7:=fun hu=>k304 a1 hu
   let p8:=nn (fun hu=>k59 hu p6 p7)
   let p9:=fun hu=>k282 hu p8
   let p10:=fun hu=>k123 a0 hu
   let p11:=nn (fun hu=>k44 p9 hu p10)
   let p12:=fun hu=>k363 hu
   let p13:=fun hu=>k80 p5 hu
   let p14:=fun hu=>k276 hu a3
   let p15:=fun hu=>k458 hu p11 p13 p4 p7 a2 p14 a4
   let p16:=fun hu=>k126 a0 hu
   let p17:=nn (fun hu=>k50 p15 hu p16)
   let p18:=fun hu=>k300 p17 hu
   let p19:=nn (fun hu=>k460 hu p18 p14 p11 p7)
   let p20:=fun hu=>k263 p19 hu
   let p21:=nn (fun hu=>k38 p12 p20 hu)
   let p22:=fun hu=>k286 p11 hu
   let p23:=nn (fun hu=>k459 p21 hu p18 p22 p13 p14 a4)
   let p24:=fun hu=>k293 p23 hu
   let p25:=nn (fun hu=>k427 p11 p24 hu p7)
   let p26:=fun hu=>k296 p23 hu
   let p27:=fun hu=>k415 p4 hu
   let p28:=nn (fun hu=>k78 p26 hu p27)
   k185 p25 p28
  have k462:c 6 = 0 → c 25 ≠ 2 → c 6 ≠ 1 → c 50 ≠ 0 → c 31 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k142 a0 hu
   let p2:=nn (fun hu=>k36 p1 hu a1)
   let p3:=fun hu=>k263 p2 hu
   let p4:=nn (fun hu=>k38 p0 p3 hu)
   let p5:=fun hu=>k244 hu p4
   let p6:=fun hu=>k435 hu a2 a3 p5
   let p7:=fun hu=>k248 hu p4
   let p8:=nn (fun hu=>k437 a4 hu a5 p6 p7)
   let p9:=fun hu=>k139 a0 hu
   let p10:=nn (fun hu=>k30 p9 hu p5)
   let p11:=fun hu=>k211 hu p10
   let p12:=fun hu=>k246 hu p4
   k419 p8 p11 p6 p12
  have k463:c 36 = 2 → c 5 ≠ 1 → c 4 ≠ 0 → c 51 = 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k461 hu a0 a2 a3 a4
   let p2:=nn (fun hu=>k8 a2 hu p1)
   let p3:=fun hu=>k125 p2 hu
   let p4:=fun hu=>k128 p2 hu
   let p5:=fun hu=>k316 hu a3
   let p6:=nn (fun hu=>k63 hu p4 p5)
   let p7:=fun hu=>k133 hu p6
   let p8:=nn (fun hu=>k9 p7 a1 hu)
   let p9:=fun hu=>k132 p8 hu
   let p10:=nn (fun hu=>k50 hu p3 p9)
   let p11:=fun hu=>k299 p10 hu
   let p12:=fun hu=>k115 hu p10
   let p13:=fun hu=>k454 hu a4
   let p14:=fun hu=>k307 a0 hu
   let p15:=nn (fun hu=>k76 hu p13 p14)
   let p16:=fun hu=>k88 hu p15
   let p17:=fun hu=>k83 hu p2
   let p18:=nn (fun hu=>k2 p16 p17 hu)
   let p19:=fun hu=>k81 p18 hu
   let p20:=nn (fun hu=>k6 p12 hu p19)
   let p21:=fun hu=>k119 p20 hu
   let p22:=nn (fun hu=>k68 a4 p21 hu)
   let p23:=fun hu=>k267 hu p22
   let p24:=fun hu=>k113 p20 hu
   let p25:=fun hu=>k122 p2 hu
   let p26:=fun hu=>k304 a0 hu
   let p27:=fun hu=>k462 hu p23 p24 p11 p25 p26
   let p28:=nn (fun hu=>k11 p27 p24 hu)
   let p29:=fun hu=>k147 p28 hu
   let p30:=nn (fun hu=>k72 p11 hu p29)
   let p31:=fun hu=>k220 hu p30
   let p32:=fun hu=>k141 p28 hu
   let p33:=fun hu=>k435 hu p24 p11 p32
   let p34:=fun hu=>k290 hu a3
   let p35:=nn (fun hu=>k44 hu p25 p34)
   let p36:=fun hu=>k285 p35 hu
   let p37:=fun hu=>k325 p30 hu
   let p38:=fun hu=>k418 hu
   let p39:=nn (fun hu=>k78 hu p37 p38)
   let p40:=fun hu=>k184 hu p39
   let p41:=fun hu=>k282 p35 hu
   let p42:=nn (fun hu=>k59 p41 hu p26)
   let p43:=fun hu=>k179 hu p42
   let p44:=nn (fun hu=>k16 p40 p43 hu)
   let p45:=fun hu=>k183 p44 hu
   let p46:=nn (fun hu=>k66 p36 hu p45)
   let p47:=fun hu=>k294 hu p46
   let p48:=nn (fun hu=>k47 p33 p47 hu)
   let p49:=fun hu=>k218 hu p48
   let p50:=nn (fun hu=>k23 hu p31 p49)
   let p51:=fun hu=>k210 p50 hu
   let p52:=nn (fun hu=>k30 p51 hu p32)
   let p53:=fun hu=>k243 p52 hu
   let p54:=fun hu=>k272 hu p46
   let p55:=fun hu=>k276 hu a3
   let p56:=nn (fun hu=>k40 hu p54 p55)
   let p57:=fun hu=>k204 hu p56
   let p58:=fun hu=>k209 hu p48
   let p59:=nn (fun hu=>k21 p57 hu p58)
   let p60:=nn (fun hu=>k419 p59 p31 p33 hu)
   let p61:=fun hu=>k246 p60 hu
   k38 p0 p53 p61
  have k464:c 36 = 0 → c 5 ≠ 1 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k338 hu
   let p1:=fun hu=>k318 hu a2
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k241 hu p2
   let p4:=fun hu=>k278 hu a0
   let p5:=fun hu=>k337 hu
   let p6:=nn (fun hu=>k43 p4 p5 hu)
   let p7:=fun hu=>k237 hu p6
   let p8:=nn (fun hu=>k29 p3 hu p7)
   let p9:=fun hu=>k239 p8 hu
   let p10:=fun hu=>k316 hu a2
   let p11:=nn (fun hu=>k63 hu p9 p10)
   let p12:=fun hu=>k133 hu p11
   let p13:=fun hu=>k109 hu a0
   let p14:=fun hu=>k107 hu p8
   let p15:=nn (fun hu=>k5 p13 p14 hu)
   let p16:=fun hu=>k102 p15 hu
   k9 p12 a1 p16
  have k465:c 26 = 1 → c 33 ≠ 0 → c 33 ≠ 2 → c 45 ≠ 1 → c 34 ≠ 2 → c 0 ≠ 2 → c 4 ≠ 0 → c 27 ≠ 2 → c 52 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k39 hu a0
   let p1:=nn (fun hu=>k47 a1 hu a2)
   let p2:=fun hu=>k217 hu p1
   let p3:=fun hu=>k247 hu a0
   let p4:=nn (fun hu=>k449 hu a7 a3 a1 p3)
   let p5:=nn (fun hu=>k450 p4 hu a1 a0)
   let p6:=fun hu=>k139 hu p5
   let p7:=fun hu=>k31 p5 hu
   let p8:=nn (fun hu=>k432 p2 a1 p6 hu p7)
   let p9:=fun hu=>k349 p0 p8 a6 a7 hu a2
   let p10:=nn (fun hu=>k76 hu a8 p9)
   let p11:=fun hu=>k88 hu p10
   let p12:=nn (fun hu=>k2 p11 hu a5)
   let p13:=fun hu=>k300 hu p8
   let p14:=nn (fun hu=>k50 hu p13 a4)
   let p15:=fun hu=>k115 hu p14
   let p16:=fun hu=>k146 hu p8
   let p17:=nn (fun hu=>k11 p6 p16 hu)
   let p18:=fun hu=>k114 hu p17
   let p19:=nn (fun hu=>k6 p15 hu p18)
   k80 p12 p19
  have k466:c 3 = 1 → c 0 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k80 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a1)
   let p2:=fun hu=>k88 p1 hu
   let p3:=fun hu=>k454 hu a2
   let p4:=fun hu=>k119 a0 hu
   let p5:=nn (fun hu=>k68 a2 p4 hu)
   let p6:=fun hu=>k321 p5 hu
   k76 p2 p3 p6
  have k467:c 5 = 2 → c 11 ≠ 2 → c 0 ≠ 2 → c 45 ≠ 0 → c 2 ≠ 1 → c 4 ≠ 0 → c 27 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k102 hu a0
   let p2:=nn (fun hu=>k5 hu a4 p1)
   let p3:=fun hu=>k103 p2 hu
   let p4:=nn (fun hu=>k16 p3 hu a1)
   let p5:=fun hu=>k185 p4 hu
   let p6:=fun hu=>k138 a0 hu
   let p7:=nn (fun hu=>k78 hu p5 p6)
   let p8:=fun hu=>k296 hu p7
   let p9:=fun hu=>k182 p4 hu
   let p10:=nn (fun hu=>k66 a3 p9 hu)
   let p11:=fun hu=>k295 hu p10
   let p12:=fun hu=>k132 a0 hu
   let p13:=fun hu=>k454 hu a7
   let p14:=fun hu=>k465 hu p8 p11 p9 p12 a2 a5 a6 p13
   let p15:=nn (fun hu=>k38 p0 p14 hu)
   let p16:=fun hu=>k466 hu a2 a7
   let p17:=nn (fun hu=>k459 p15 p8 hu p9 p16 a6 a7)
   let p18:=fun hu=>k300 hu p17
   let p19:=nn (fun hu=>k50 hu p18 p12)
   let p20:=fun hu=>k115 hu p19
   let p21:=fun hu=>k344 hu p0 p17 a5 a6 a2 p11
   let p22:=nn (fun hu=>k68 a7 p21 hu)
   let p23:=fun hu=>k120 hu p22
   k6 p20 p16 p23
  have k468:c 5 ≠ 2 → c 36 ≠ 2 → c 5 ≠ 1 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k9 hu a2 a0)
   let p1:=fun hu=>k133 p0 hu
   let p2:=fun hu=>k316 hu a3
   let p3:=nn (fun hu=>k63 p1 hu p2)
   let p4:=fun hu=>k338 hu
   let p5:=fun hu=>k318 hu a3
   let p6:=nn (fun hu=>k65 hu p4 p5)
   let p7:=fun hu=>k241 hu p6
   k339 p3 p7 a1 a0
  have k469:c 45 ≠ 0 → c 0 ≠ 2 → c 5 ≠ 1 → c 4 ≠ 0 → c 51 = 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k463 hu a2 a3 a4 a5
   let p1:=nn (fun hu=>k468 hu p0 a2 a4)
   let p2:=fun hu=>k464 hu a2 a4
   let p3:=nn (fun hu=>k53 p2 hu p0)
   let p4:=fun hu=>k110 hu p3
   let p5:=fun hu=>k276 hu a4
   let p6:=nn (fun hu=>k467 p1 hu a1 a0 p4 a3 p5 a5)
   let p7:=fun hu=>k18 hu p6
   let p8:=fun hu=>k180 p6 hu
   let p9:=fun hu=>k427 hu a0 p7 p8
   let p10:=fun hu=>k290 hu a4
   let p11:=nn (fun hu=>k44 hu p9 p10)
   let p12:=fun hu=>k303 p3 hu
   let p13:=nn (fun hu=>k59 hu p12 p8)
   k282 p11 p13
  have k470:c 26 = 2 → c 33 ≠ 0 → c 45 ≠ 1 → c 3 ≠ 1 → c 34 ≠ 2 → c 27 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k459 a0 a1 hu a2 a3 a5 a6)
   let p1:=fun hu=>k146 hu p0
   let p2:=fun hu=>k300 hu p0
   let p3:=nn (fun hu=>k50 hu p2 a4)
   let p4:=fun hu=>k115 hu p3
   let p5:=nn (fun hu=>k6 p4 a3 hu)
   let p6:=fun hu=>k114 p5 hu
   let p7:=nn (fun hu=>k11 hu p1 p6)
   let p8:=fun hu=>k142 p7 hu
   let p9:=fun hu=>k120 p5 hu
   let p10:=nn (fun hu=>k68 a6 hu p9)
   let p11:=fun hu=>k266 hu p10
   let p12:=fun hu=>k264 hu a0
   k36 p8 p11 p12
  have k471:c 0 ≠ 2 → c 5 ≠ 1 → c 4 ≠ 0 → c 51 = 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k276 hu a3
   let p1:=nn (fun hu=>k469 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k271 hu p1
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k293 hu p1
   let p5:=fun hu=>k67 p1 hu
   let p6:=fun hu=>k466 hu a0 a4
   let p7:=fun hu=>k463 hu a1 a2 a3 a4
   let p8:=nn (fun hu=>k468 hu p7 a1 a3)
   let p9:=fun hu=>k132 p8 hu
   let p10:=fun hu=>k470 hu p4 p5 p6 p9 p0 a4
   let p11:=nn (fun hu=>k38 p3 hu p10)
   let p12:=fun hu=>k247 hu p11
   let p13:=nn (fun hu=>k445 p0 p2 hu p12)
   let p14:=fun hu=>k454 hu a4
   let p15:=nn (fun hu=>k465 p11 p4 hu p5 p9 a0 a2 p0 p14)
   k209 p13 p15
  have k472:c 5 ≠ 1 → c 4 ≠ 0 → c 51 = 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k471 hu a0 a1 a2 a3)
   let p1:=fun hu=>k87 p0 hu
   let p2:=fun hu=>k4 hu p0
   let p3:=fun hu=>k436 hu a1 p1 p2
   let p4:=fun hu=>k290 hu a2
   let p5:=nn (fun hu=>k44 hu p3 p4)
   let p6:=fun hu=>k464 hu a0 a2
   let p7:=fun hu=>k463 hu a0 a1 a2 a3
   let p8:=nn (fun hu=>k53 p6 hu p7)
   let p9:=fun hu=>k303 p8 hu
   let p10:=nn (fun hu=>k59 hu p9 p1)
   k282 p5 p10
  have k473:c 3 = 0 → c 16 ≠ 2 → c 20 ≠ 1 → c 5 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k115 a0 hu
   let p1:=nn (fun hu=>k448 a3 hu p0)
   let p2:=fun hu=>k220 hu p1
   let p3:=nn (fun hu=>k23 hu p2 a1)
   let p4:=fun hu=>k210 p3 hu
   let p5:=fun hu=>k112 a0 hu
   let p6:=fun hu=>k146 hu p1
   let p7:=nn (fun hu=>k11 p5 p6 hu)
   let p8:=fun hu=>k141 p7 hu
   k30 p4 a2 p8
  have k474:c 4 ≠ 0 → c 51 = 2 → c 0 = 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k472 hu a0 a1 a3)
   let p1:=fun hu=>k87 a2 hu
   let p2:=fun hu=>k4 hu a2
   let p3:=fun hu=>k436 hu a0 p1 p2
   let p4:=fun hu=>k137 p0 hu
   let p5:=fun hu=>k418 hu
   let p6:=nn (fun hu=>k78 hu p4 p5)
   let p7:=fun hu=>k296 hu p6
   let p8:=fun hu=>k363 hu
   let p9:=fun hu=>k84 a2 hu
   let p10:=nn (fun hu=>k8 a0 hu p9)
   let p11:=fun hu=>k128 p10 hu
   let p12:=fun hu=>k184 hu p6
   let p13:=fun hu=>k290 hu a1
   let p14:=nn (fun hu=>k44 hu p3 p13)
   let p15:=fun hu=>k282 p14 hu
   let p16:=nn (fun hu=>k59 p15 hu p1)
   let p17:=fun hu=>k179 hu p16
   let p18:=nn (fun hu=>k16 p12 p17 hu)
   let p19:=fun hu=>k105 hu p18
   let p20:=fun hu=>k81 a2 hu
   let p21:=fun hu=>k424 p0 p11 hu p1 p19 p20 p2
   let p22:=nn (fun hu=>k38 p8 hu p21)
   let p23:=fun hu=>k245 hu p22
   let p24:=fun hu=>k442 hu p3 p7 p23 p1
   let p25:=fun hu=>k243 hu p22
   let p26:=fun hu=>k473 hu p24 p25 p0
   let p27:=nn (fun hu=>k6 p26 hu p20)
   let p28:=fun hu=>k119 p27 hu
   let p29:=nn (fun hu=>k68 a3 p28 hu)
   let p30:=fun hu=>k267 hu p29
   let p31:=fun hu=>k113 p27 hu
   let p32:=fun hu=>k324 hu p6
   let p33:=fun hu=>k462 hu p30 p31 p32 p3 p1
   let p34:=nn (fun hu=>k11 p33 p31 hu)
   let p35:=fun hu=>k141 p34 hu
   let p36:=fun hu=>k423 hu p0 p35 p20
   let p37:=nn (fun hu=>k23 hu p36 p24)
   let p38:=nn (fun hu=>k30 hu p25 p35)
   k210 p37 p38
  have k475:c 34 = 2 → c 2 ≠ 2 → c 5 ≠ 1 → c 31 = 1 → c 27 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k132 hu a0
   let p2:=nn (fun hu=>k9 hu a2 p1)
   let p3:=fun hu=>k136 p2 hu
   let p4:=fun hu=>k418 hu
   let p5:=nn (fun hu=>k78 p3 hu p4)
   let p6:=fun hu=>k325 hu p5
   let p7:=nn (fun hu=>k455 p5 p6 hu a3 a5 a4)
   let p8:=fun hu=>k263 p7 hu
   let p9:=fun hu=>k100 hu p2
   let p10:=nn (fun hu=>k5 p9 hu a1)
   let p11:=fun hu=>k104 p10 hu
   let p12:=nn (fun hu=>k427 a3 hu p11 a5)
   let p13:=fun hu=>k293 hu p12
   let p14:=fun hu=>k286 a3 hu
   let p15:=fun hu=>k301 a0 hu
   let p16:=nn (fun hu=>k72 hu p6 p15)
   let p17:=fun hu=>k145 hu p16
   let p18:=fun hu=>k433 p13 p14 a4 p17 p6 hu
   k38 p0 p8 p18
  have k476:c 51 = 2 → c 0 = 2 → c 46 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k474 hu a0 a1 a2)
   let p1:=fun hu=>k121 p0 hu
   let p2:=fun hu=>k290 hu a0
   let p3:=nn (fun hu=>k44 p1 hu p2)
   let p4:=fun hu=>k286 p3 hu
   let p5:=fun hu=>k276 hu a0
   let p6:=fun hu=>k124 p0 hu
   let p7:=fun hu=>k338 hu
   let p8:=fun hu=>k318 hu a0
   let p9:=nn (fun hu=>k65 hu p7 p8)
   let p10:=fun hu=>k241 hu p9
   let p11:=fun hu=>k127 p0 hu
   let p12:=fun hu=>k316 hu a0
   let p13:=nn (fun hu=>k63 p11 hu p12)
   let p14:=fun hu=>k239 hu p13
   let p15:=nn (fun hu=>k29 p10 p14 hu)
   let p16:=fun hu=>k108 hu p15
   let p17:=fun hu=>k134 hu p13
   let p18:=fun hu=>k87 a1 hu
   let p19:=fun hu=>k475 hu p16 p17 p3 p5 p18
   let p20:=nn (fun hu=>k50 p6 hu p19)
   let p21:=fun hu=>k116 hu p20
   let p22:=fun hu=>k81 a1 hu
   let p23:=nn (fun hu=>k6 hu p21 p22)
   let p24:=fun hu=>k112 p23 hu
   let p25:=fun hu=>k300 p20 hu
   let p26:=fun hu=>k363 hu
   let p27:=nn (fun hu=>k460 hu p25 p5 p3 p18)
   let p28:=fun hu=>k263 p27 hu
   let p29:=nn (fun hu=>k38 p26 p28 hu)
   let p30:=nn (fun hu=>k433 hu p4 p5 p24 p25 p29)
   let p31:=fun hu=>k293 p30 hu
   let p32:=nn (fun hu=>k427 p3 p31 hu p18)
   let p33:=fun hu=>k296 p30 hu
   let p34:=fun hu=>k418 hu
   let p35:=nn (fun hu=>k78 p33 hu p34)
   k185 p32 p35
  have k477:c 2 = 2 → c 11 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=nn (fun hu=>k9 hu a2 p0)
   let p2:=fun hu=>k136 p1 hu
   let p3:=fun hu=>k105 a0 hu
   let p4:=nn (fun hu=>k16 a1 hu p3)
   let p5:=fun hu=>k185 p4 hu
   let p6:=fun hu=>k111 a0 hu
   let p7:=fun hu=>k411 p6 hu
   k78 p2 p5 p7
  have k478:c 31 = 1 → c 40 ≠ 2 → c 5 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a3)
   let p2:=fun hu=>k314 hu p1
   let p3:=fun hu=>k283 a0 hu
   let p4:=nn (fun hu=>k59 hu p3 a1)
   let p5:=fun hu=>k302 hu p4
   let p6:=fun hu=>k452 p2 a3 a2 hu
   let p7:=nn (fun hu=>k53 p5 hu p6)
   let p8:=fun hu=>k110 hu p7
   let p9:=fun hu=>k178 hu p4
   let p10:=fun hu=>k477 hu p9 a2
   let p11:=nn (fun hu=>k5 hu p8 p10)
   let p12:=fun hu=>k106 p11 hu
   let p13:=fun hu=>k389 hu a3 p2
   let p14:=nn (fun hu=>k29 p12 hu p13)
   let p15:=fun hu=>k239 p14 hu
   let p16:=fun hu=>k100 p11 hu
   let p17:=nn (fun hu=>k9 p16 a2 hu)
   let p18:=fun hu=>k135 p17 hu
   k63 p2 p15 p18
  have k479:c 26 = 2 → c 16 ≠ 1 → c 33 ≠ 0 → c 31 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k246 hu a0
   let p1:=fun hu=>k419 hu a1 a2 p0
   let p2:=fun hu=>k248 hu a0
   k437 a3 p1 a4 a2 p2
  have k480:c 6 = 2 → c 6 ≠ 1 → c 50 ≠ 0 → c 31 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k72 a2 hu p0)
   let p2:=fun hu=>k220 hu p1
   let p3:=fun hu=>k141 a0 hu
   let p4:=fun hu=>k435 hu a1 a2 p3
   let p5:=fun hu=>k363 hu
   let p6:=fun hu=>k479 hu p2 p4 a3 a4
   let p7:=nn (fun hu=>k38 p5 hu p6)
   let p8:=fun hu=>k245 hu p7
   let p9:=fun hu=>k442 hu a3 p4 p8 a4
   let p10:=nn (fun hu=>k23 hu p2 p9)
   let p11:=fun hu=>k243 hu p7
   let p12:=nn (fun hu=>k30 hu p11 p3)
   k210 p10 p12
  have k481:c 4 = 1 → c 0 ≠ 0 → c 36 ≠ 0 → c 34 ≠ 2 → c 31 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k125 a0 hu
   let p1:=nn (fun hu=>k50 hu p0 a3)
   let p2:=fun hu=>k115 hu p1
   let p3:=fun hu=>k83 hu a0
   let p4:=nn (fun hu=>k2 a1 p3 hu)
   let p5:=fun hu=>k81 p4 hu
   let p6:=nn (fun hu=>k6 p2 hu p5)
   let p7:=fun hu=>k119 p6 hu
   let p8:=fun hu=>k113 p6 hu
   let p9:=fun hu=>k299 p1 hu
   let p10:=fun hu=>k480 hu p8 p9 a4 a5
   let p11:=nn (fun hu=>k11 hu p8 p10)
   let p12:=nn (fun hu=>k462 p11 hu p8 p9 a4 a5)
   let p13:=fun hu=>k267 p12 hu
   let p14:=nn (fun hu=>k68 hu p7 p13)
   let p15:=fun hu=>k319 p14 hu
   let p16:=fun hu=>k90 p4 hu
   let p17:=nn (fun hu=>k76 p15 hu p16)
   let p18:=fun hu=>k308 hu p17
   let p19:=fun hu=>k227 hu p14
   let p20:=fun hu=>k363 hu
   let p21:=fun hu=>k264 p12 hu
   let p22:=nn (fun hu=>k38 p20 hu p21)
   let p23:=fun hu=>k222 hu p22
   let p24:=nn (fun hu=>k27 p19 p23 hu)
   let p25:=fun hu=>k226 p24 hu
   let p26:=nn (fun hu=>k56 hu p18 p25)
   let p27:=fun hu=>k280 hu p26
   let p28:=fun hu=>k337 hu
   let p29:=fun hu=>k306 hu p17
   let p30:=nn (fun hu=>k53 a2 p29 hu)
   let p31:=fun hu=>k279 hu p30
   k43 p27 p28 p31
  have k482:c 43 ≠ 0 → c 19 ≠ 0 → c 43 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k63 a0 hu a2)
   let p1:=fun hu=>k239 hu p0
   let p2:=fun hu=>k389 hu a3 a0
   k29 a1 p1 p2
  have k483:c 34 = 1 → c 3 ≠ 0 → c 17 ≠ 1 → c 4 ≠ 0 → c 36 ≠ 0 → c 31 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k125 hu a0
   let p1:=nn (fun hu=>k8 a3 p0 hu)
   let p2:=fun hu=>k123 p1 hu
   let p3:=nn (fun hu=>k44 hu a5 p2)
   let p4:=fun hu=>k282 p3 hu
   let p5:=nn (fun hu=>k59 p4 hu a6)
   let p6:=fun hu=>k86 hu p5
   let p7:=fun hu=>k116 hu a0
   let p8:=nn (fun hu=>k6 a1 p7 hu)
   let p9:=fun hu=>k81 hu p8
   let p10:=nn (fun hu=>k2 hu p6 p9)
   let p11:=fun hu=>k88 p10 hu
   let p12:=fun hu=>k303 hu p5
   let p13:=nn (fun hu=>k53 a4 p12 hu)
   let p14:=fun hu=>k307 p13 hu
   let p15:=nn (fun hu=>k76 p11 hu p14)
   let p16:=nn (fun hu=>k413 p15 p7 hu p9)
   let p17:=fun hu=>k227 hu p16
   let p18:=fun hu=>k337 hu
   let p19:=fun hu=>k279 hu p13
   let p20:=nn (fun hu=>k43 hu p18 p19)
   let p21:=fun hu=>k280 p20 hu
   let p22:=fun hu=>k308 hu p15
   let p23:=nn (fun hu=>k56 p21 p22 hu)
   let p24:=fun hu=>k226 hu p23
   k27 p17 a2 p24
  have k484:c 40 = 1 → c 0 ≠ 2 → c 17 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k86 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a1)
   let p2:=fun hu=>k88 p1 hu
   let p3:=fun hu=>k303 hu a0
   let p4:=nn (fun hu=>k53 a3 p3 hu)
   let p5:=fun hu=>k307 p4 hu
   let p6:=nn (fun hu=>k76 p2 hu p5)
   let p7:=nn (fun hu=>k454 p6 hu)
   let p8:=fun hu=>k227 hu p7
   let p9:=fun hu=>k337 hu
   let p10:=fun hu=>k279 hu p4
   let p11:=nn (fun hu=>k43 hu p9 p10)
   let p12:=fun hu=>k280 p11 hu
   let p13:=fun hu=>k308 hu p6
   let p14:=nn (fun hu=>k56 p12 p13 hu)
   let p15:=fun hu=>k226 hu p14
   k27 p8 a2 p15
  have k485:c 40 = 0 → c 4 ≠ 0 → c 36 ≠ 0 → c 34 ≠ 2 → c 31 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k85 hu a0
   let p1:=fun hu=>k481 hu p0 a2 a3 a4 a5
   let p2:=nn (fun hu=>k8 a1 p1 hu)
   let p3:=fun hu=>k282 hu a0
   let p4:=nn (fun hu=>k44 p3 a4 hu)
   k123 p2 p4
  have k486:c 0 = 2 → c 4 ≠ 0 → c 36 ≠ 0 → c 34 ≠ 2 → c 31 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k3 hu a0
   let p1:=fun hu=>k481 hu p0 a2 a3 a4 a5
   let p2:=fun hu=>k84 a0 hu
   k8 a1 p1 p2
  have k487:c 50 ≠ 0 → c 6 ≠ 1 → c 40 ≠ 2 → c 25 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k462 hu a3 a1 a0 a4 a2
   let p1:=fun hu=>k480 hu a1 a0 a4 a2
   k11 p0 a1 p1
  have k488:c 4 ≠ 0 → c 36 ≠ 0 → c 40 ≠ 2 → c 34 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k485 hu a0 a1 a3 a4 a2
   let p1:=nn (fun hu=>k59 p0 hu a2)
   let p2:=fun hu=>k86 hu p1
   let p3:=fun hu=>k486 hu a0 a1 a3 a4 a2
   let p4:=nn (fun hu=>k2 hu p2 p3)
   let p5:=fun hu=>k79 p4 hu
   let p6:=fun hu=>k88 p4 hu
   let p7:=fun hu=>k303 hu p1
   let p8:=nn (fun hu=>k53 a1 p7 hu)
   let p9:=fun hu=>k307 p8 hu
   let p10:=nn (fun hu=>k76 p6 hu p9)
   let p11:=nn (fun hu=>k454 p10 hu)
   let p12:=fun hu=>k265 hu p11
   let p13:=fun hu=>k363 hu
   let p14:=nn (fun hu=>k484 p1 p3 hu a1)
   let p15:=fun hu=>k222 p14 hu
   let p16:=nn (fun hu=>k38 p13 p15 hu)
   let p17:=fun hu=>k264 hu p16
   let p18:=nn (fun hu=>k36 p12 hu p17)
   let p19:=fun hu=>k143 hu p18
   let p20:=nn (fun hu=>k487 hu p19 a2 p17 a4)
   let p21:=fun hu=>k299 hu p20
   let p22:=nn (fun hu=>k50 p21 hu a3)
   let p23:=fun hu=>k116 hu p22
   let p24:=fun hu=>k145 hu p20
   let p25:=nn (fun hu=>k11 p24 p19 hu)
   let p26:=fun hu=>k114 hu p25
   k6 p5 p23 p26
  have k489:c 2 = 0 → c 5 = 2 → c 31 ≠ 1 → c 40 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=fun hu=>k132 a1 hu
   let p2:=nn (fun hu=>k488 hu p0 a3 p1 a2)
   let p3:=fun hu=>k106 a0 hu
   let p4:=fun hu=>k135 a1 hu
   let p5:=nn (fun hu=>k482 hu p3 p4 a4)
   k127 p2 p5
  have k490:c 36 ≠ 0 → c 36 ≠ 1 → c 34 ≠ 2 → c 40 ≠ 2 → c 5 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k478 hu a3 a4 a5
   let p1:=nn (fun hu=>k488 hu a0 a3 a2 p0)
   let p2:=nn (fun hu=>k53 a0 a1 hu)
   let p3:=nn (fun hu=>k452 hu a5 a4 p2)
   k127 p1 p3
  have k491:c 5 = 2 → c 2 ≠ 2 → c 40 ≠ 2 → c 5 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k478 hu a2 a3 a4
   let p1:=fun hu=>k489 hu a0 p0 a2 a4
   let p2:=nn (fun hu=>k5 p1 hu a1)
   let p3:=fun hu=>k107 p2 hu
   let p4:=fun hu=>k110 p2 hu
   let p5:=fun hu=>k132 a0 hu
   let p6:=nn (fun hu=>k490 hu p4 p5 a2 a3 a4)
   let p7:=fun hu=>k278 hu p6
   let p8:=fun hu=>k337 hu
   let p9:=nn (fun hu=>k43 p7 p8 hu)
   let p10:=fun hu=>k237 hu p9
   let p11:=nn (fun hu=>k29 hu p3 p10)
   let p12:=fun hu=>k238 p11 hu
   let p13:=fun hu=>k135 a0 hu
   let p14:=nn (fun hu=>k63 p12 hu p13)
   let p15:=fun hu=>k128 hu p14
   let p16:=fun hu=>k315 p14 hu
   let p17:=nn (fun hu=>k75 hu p16 a4)
   let p18:=fun hu=>k288 hu p17
   let p19:=nn (fun hu=>k44 p18 p0 hu)
   let p20:=fun hu=>k123 hu p19
   let p21:=nn (fun hu=>k8 hu p15 p20)
   let p22:=fun hu=>k124 p21 hu
   let p23:=nn (fun hu=>k50 p22 hu p5)
   let p24:=fun hu=>k116 hu p23
   let p25:=fun hu=>k82 hu p21
   let p26:=fun hu=>k302 p6 hu
   let p27:=nn (fun hu=>k59 p26 hu a2)
   let p28:=fun hu=>k86 hu p27
   let p29:=nn (fun hu=>k2 p25 p28 hu)
   let p30:=fun hu=>k81 p29 hu
   let p31:=nn (fun hu=>k6 hu p24 p30)
   let p32:=fun hu=>k90 p29 hu
   let p33:=nn (fun hu=>k384 p6 hu p32)
   k118 p31 p33
  have k492:c 4 = 0 → c 0 ≠ 1 → c 36 = 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k82 hu a0
   let p1:=nn (fun hu=>k2 p0 a1 hu)
   let p2:=fun hu=>k90 p1 hu
   let p3:=nn (fun hu=>k384 a2 hu p2)
   let p4:=fun hu=>k118 hu p3
   let p5:=fun hu=>k81 p1 hu
   let p6:=nn (fun hu=>k6 p4 hu p5)
   let p7:=fun hu=>k113 p6 hu
   let p8:=fun hu=>k265 hu p3
   let p9:=fun hu=>k363 hu
   let p10:=fun hu=>k227 hu p3
   let p11:=fun hu=>k278 hu a2
   let p12:=fun hu=>k337 hu
   let p13:=nn (fun hu=>k43 p11 p12 hu)
   let p14:=fun hu=>k281 p13 hu
   let p15:=fun hu=>k346 hu p10 p14
   let p16:=nn (fun hu=>k38 p9 hu p15)
   let p17:=fun hu=>k263 hu p16
   let p18:=nn (fun hu=>k36 p8 p17 hu)
   let p19:=fun hu=>k144 hu p18
   let p20:=nn (fun hu=>k11 hu p7 p19)
   let p21:=fun hu=>k145 p20 hu
   let p22:=fun hu=>k124 a0 hu
   let p23:=fun hu=>k116 p6 hu
   let p24:=nn (fun hu=>k50 p22 p23 hu)
   let p25:=fun hu=>k301 p24 hu
   let p26:=nn (fun hu=>k72 p21 hu p25)
   let p27:=fun hu=>k132 hu p24
   let p28:=nn (fun hu=>k9 hu a3 p27)
   let p29:=fun hu=>k136 p28 hu
   let p30:=fun hu=>k390 a0 hu
   let p31:=nn (fun hu=>k78 p29 hu p30)
   k325 p26 p31
  have k493:c 46 = 0 → c 6 ≠ 0 → c 3 ≠ 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a2)
   let p2:=fun hu=>k113 p1 hu
   let p3:=nn (fun hu=>k11 a1 p2 hu)
   let p4:=fun hu=>k265 hu a0
   let p5:=fun hu=>k363 hu
   let p6:=fun hu=>k227 hu a0
   let p7:=fun hu=>k346 hu p6 a3
   let p8:=nn (fun hu=>k38 p5 hu p7)
   let p9:=fun hu=>k263 hu p8
   let p10:=nn (fun hu=>k36 p4 p9 hu)
   k144 p3 p10
  have k494:c 34 = 2 → c 4 ≠ 0 → c 36 = 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k132 hu a0
   let p1:=nn (fun hu=>k9 hu a3 p0)
   let p2:=fun hu=>k136 p1 hu
   let p3:=fun hu=>k54 a2 hu
   let p4:=fun hu=>k411 p3 hu
   let p5:=nn (fun hu=>k78 p2 hu p4)
   let p6:=fun hu=>k325 hu p5
   let p7:=fun hu=>k301 a0 hu
   let p8:=nn (fun hu=>k72 hu p6 p7)
   let p9:=fun hu=>k145 hu p8
   let p10:=fun hu=>k117 hu a0
   let p11:=fun hu=>k278 hu a2
   let p12:=fun hu=>k337 hu
   let p13:=nn (fun hu=>k43 p11 p12 hu)
   let p14:=fun hu=>k281 p13 hu
   let p15:=fun hu=>k493 hu p9 p10 p14
   let p16:=nn (fun hu=>k384 a2 p15 hu)
   let p17:=fun hu=>k90 hu p16
   let p18:=nn (fun hu=>k343 a0 hu a1 p17)
   k466 p18 p17 p15
  have k495:c 5 = 2 → c 40 ≠ 2 → c 5 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k102 hu a0
   k491 a0 p0 a1 a2 a3
  have k496:c 46 ≠ 0 → c 4 ≠ 0 → c 36 = 0 → c 34 ≠ 0 → c 5 ≠ 2 → c 31 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k384 a2 a0 hu)
   let p1:=fun hu=>k90 hu p0
   let p2:=fun hu=>k466 hu p1 a0
   let p3:=nn (fun hu=>k367 a1 hu p2 a3 p1)
   let p4:=fun hu=>k123 p3 hu
   let p5:=nn (fun hu=>k44 hu a5 p4)
   let p6:=nn (fun hu=>k371 p2 a3 a1 hu p1 a4)
   let p7:=fun hu=>k315 p6 hu
   let p8:=nn (fun hu=>k75 hu p7 a6)
   k288 p5 p8
  have k497:c 36 = 0 → c 40 ≠ 2 → c 5 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k478 hu a1 a2 a3
   let p1:=fun hu=>k302 a0 hu
   let p2:=nn (fun hu=>k59 p1 hu a1)
   let p3:=fun hu=>k86 hu p2
   let p4:=fun hu=>k492 hu p3 a0 a2
   let p5:=fun hu=>k495 hu a1 a2 a3
   let p6:=nn (fun hu=>k9 hu a2 p5)
   let p7:=fun hu=>k130 p6 hu
   let p8:=fun hu=>k494 hu p4 a0 a2
   let p9:=nn (fun hu=>k50 p7 hu p8)
   let p10:=fun hu=>k125 hu p9
   let p11:=nn (fun hu=>k8 p4 p10 hu)
   let p12:=fun hu=>k123 p11 hu
   let p13:=nn (fun hu=>k44 hu p0 p12)
   let p14:=fun hu=>k288 p13 hu
   let p15:=fun hu=>k116 hu p9
   let p16:=nn (fun hu=>k496 hu p4 a0 p7 p5 p0 a3)
   let p17:=fun hu=>k118 hu p16
   let p18:=nn (fun hu=>k6 p17 p15 hu)
   let p19:=fun hu=>k81 hu p18
   let p20:=nn (fun hu=>k371 p15 p7 p4 hu p19 p5)
   let p21:=fun hu=>k315 p20 hu
   k75 p14 p21 a3
  have k498:c 40 ≠ 2 → c 5 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k495 hu a0 a1 a2
   let p1:=nn (fun hu=>k9 hu a1 p0)
   let p2:=fun hu=>k100 hu p1
   let p3:=fun hu=>k497 hu a0 a1 a2
   let p4:=fun hu=>k133 p1 hu
   let p5:=fun hu=>k452 p4 a2 a1 hu
   let p6:=nn (fun hu=>k53 p3 hu p5)
   let p7:=fun hu=>k110 hu p6
   let p8:=nn (fun hu=>k5 p2 p7 hu)
   let p9:=fun hu=>k303 p6 hu
   let p10:=nn (fun hu=>k59 hu p9 a0)
   let p11:=fun hu=>k178 hu p10
   k477 p8 p11 a1
  have k499:c 43 = 1 → c 45 ≠ 0 → c 5 ≠ 2 → c 40 = 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k60 hu a3
   let p1:=fun hu=>k315 a0 hu
   let p2:=nn (fun hu=>k75 hu p1 a4)
   let p3:=fun hu=>k288 hu p2
   let p4:=fun hu=>k180 hu a3
   let p5:=fun hu=>k380 hu p0 p3 p4
   let p6:=fun hu=>k304 hu a3
   let p7:=nn (fun hu=>k366 a0 hu a4 p6 a2)
   let p8:=fun hu=>k273 p7 hu
   k66 a1 p5 p8
  have k500:c 4 = 0 → c 45 ≠ 0 → c 40 = 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k60 hu a2
   let p1:=fun hu=>k121 a0 hu
   let p2:=fun hu=>k180 hu a2
   let p3:=fun hu=>k368 hu p0 p1 a3 p2
   let p4:=fun hu=>k369 hu a3
   let p5:=nn (fun hu=>k40 p3 p4 hu)
   let p6:=fun hu=>k380 hu p0 p1 p2
   let p7:=nn (fun hu=>k66 a1 p6 hu)
   k273 p5 p7
  have k501:c 5 ≠ 2 → c 5 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k9 hu a1 a0)
   let p1:=fun hu=>k136 p0 hu
   let p2:=fun hu=>k100 hu p0
   let p3:=fun hu=>k416 p2 hu
   let p4:=nn (fun hu=>k78 p1 hu p3)
   let p5:=fun hu=>k185 hu p4
   let p6:=nn (fun hu=>k498 hu a1 a2)
   let p7:=fun hu=>k180 hu p6
   let p8:=nn (fun hu=>k16 hu p5 p7)
   let p9:=fun hu=>k181 p8 hu
   let p10:=fun hu=>k500 hu p9 p6 a2
   let p11:=fun hu=>k133 p0 hu
   let p12:=fun hu=>k499 hu p9 a0 p6 a2
   let p13:=nn (fun hu=>k63 p11 p12 hu)
   let p14:=fun hu=>k129 hu p13
   let p15:=fun hu=>k130 p0 hu
   let p16:=fun hu=>k87 hu p6
   let p17:=nn (fun hu=>k367 p10 p14 hu p15 p16)
   let p18:=nn (fun hu=>k466 p17 p16 hu)
   let p19:=fun hu=>k325 hu p4
   let p20:=fun hu=>k116 p17 hu
   let p21:=nn (fun hu=>k50 p15 p20 hu)
   let p22:=fun hu=>k301 p21 hu
   let p23:=nn (fun hu=>k72 hu p19 p22)
   let p24:=fun hu=>k145 hu p23
   let p25:=fun hu=>k7 p17 hu
   let p26:=nn (fun hu=>k493 p18 p24 p25 hu)
   let p27:=fun hu=>k319 p18 hu
   let p28:=fun hu=>k494 p21 p10 hu a1
   let p29:=fun hu=>k452 p11 a2 a1 hu
   let p30:=nn (fun hu=>k53 p28 hu p29)
   let p31:=fun hu=>k306 p30 hu
   let p32:=nn (fun hu=>k76 p27 p31 hu)
   k309 p26 p32
  have k502:c 11 = 0 → c 5 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k103 hu a0
   let p1:=nn (fun hu=>k501 hu a1 a2)
   let p2:=fun hu=>k102 hu p1
   let p3:=nn (fun hu=>k5 p0 hu p2)
   let p4:=fun hu=>k107 p3 hu
   let p5:=fun hu=>k110 p3 hu
   let p6:=nn (fun hu=>k498 hu a1 a2)
   let p7:=fun hu=>k304 hu p6
   let p8:=nn (fun hu=>k53 hu p5 p7)
   let p9:=fun hu=>k278 hu p8
   let p10:=fun hu=>k337 hu
   let p11:=nn (fun hu=>k43 p9 p10 hu)
   let p12:=fun hu=>k237 hu p11
   let p13:=nn (fun hu=>k29 hu p4 p12)
   let p14:=fun hu=>k238 p13 hu
   let p15:=fun hu=>k135 p1 hu
   let p16:=nn (fun hu=>k63 p14 hu p15)
   let p17:=fun hu=>k315 p16 hu
   let p18:=nn (fun hu=>k75 hu p17 a2)
   let p19:=fun hu=>k274 hu p18
   let p20:=fun hu=>k369 hu a2
   let p21:=nn (fun hu=>k40 p19 p20 hu)
   let p22:=fun hu=>k181 a0 hu
   let p23:=fun hu=>k60 hu p6
   let p24:=fun hu=>k288 hu p18
   let p25:=fun hu=>k17 a0 hu
   let p26:=fun hu=>k380 hu p23 p24 p25
   let p27:=nn (fun hu=>k66 p22 p26 hu)
   k273 p21 p27
  have k503:c 5 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k502 hu a0 a1
   let p2:=nn (fun hu=>k498 hu a0 a1)
   let p3:=fun hu=>k180 hu p2
   let p4:=nn (fun hu=>k16 p1 hu p3)
   let p5:=fun hu=>k185 p4 hu
   let p6:=fun hu=>k418 hu
   let p7:=nn (fun hu=>k78 hu p5 p6)
   let p8:=fun hu=>k296 hu p7
   let p9:=fun hu=>k104 hu p4
   let p10:=nn (fun hu=>k501 hu a0 a1)
   let p11:=fun hu=>k102 hu p10
   let p12:=nn (fun hu=>k5 hu p9 p11)
   let p13:=fun hu=>k106 p12 hu
   let p14:=fun hu=>k135 p10 hu
   let p15:=nn (fun hu=>k482 hu p13 p14 a1)
   let p16:=fun hu=>k64 p15 hu
   let p17:=fun hu=>k127 hu p15
   let p18:=fun hu=>k374 hu p16 p17 a1
   let p19:=fun hu=>k87 hu p2
   let p20:=fun hu=>k375 hu p18 p17 p19 p3
   let p21:=fun hu=>k182 p4 hu
   let p22:=nn (fun hu=>k66 p20 p21 hu)
   let p23:=fun hu=>k295 hu p22
   let p24:=fun hu=>k132 p10 hu
   let p25:=fun hu=>k273 hu p22
   let p26:=fun hu=>k109 p12 hu
   let p27:=fun hu=>k304 hu p2
   let p28:=nn (fun hu=>k53 p26 hu p27)
   let p29:=fun hu=>k306 p28 hu
   let p30:=fun hu=>k465 hu p8 p23 p21 p24 p19 p17 p25 p29
   let p31:=nn (fun hu=>k38 p0 p30 hu)
   let p32:=nn (fun hu=>k467 p10 p3 p19 p20 p9 p17 p25 hu)
   let p33:=fun hu=>k227 hu p32
   let p34:=nn (fun hu=>k346 p31 p33 hu)
   let p35:=fun hu=>k319 p32 hu
   let p36:=nn (fun hu=>k76 p35 p29 hu)
   k309 p34 p36
  have k504:c 46 = 0 → c 26 = 2 → c 52 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k227 hu a0
   let p1:=nn (fun hu=>k346 a1 p0 hu)
   let p2:=fun hu=>k319 a0 hu
   let p3:=nn (fun hu=>k76 p2 a2 hu)
   k309 p1 p3
  have k505:c 34 ≠ 2 → c 52 ≠ 1 → c 33 ≠ 0 → c 45 ≠ 1 → c 0 ≠ 2 → c 27 ≠ 2 → c 33 ≠ 2 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k465 hu a2 a6 a3 a0 a4 a7 a5 a1
   let p2:=nn (fun hu=>k38 p0 p1 hu)
   let p3:=fun hu=>k504 hu p2 a1
   let p4:=fun hu=>k466 hu a4 p3
   k470 p2 a2 a3 p4 a0 a5 p3
  have k506:c 52 ≠ 1 → c 0 ≠ 2 → c 4 ≠ 0 → c 33 ≠ 2 → c 27 ≠ 2 → c 45 ≠ 1 → c 5 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k137 a6 hu
   let p1:=fun hu=>k415 a1 hu
   let p2:=nn (fun hu=>k78 hu p0 p1)
   let p3:=fun hu=>k296 hu p2
   let p4:=nn (fun hu=>k505 hu a0 p3 a5 a1 a4 a3 a2)
   let p5:=nn (fun hu=>k343 p4 hu a2 a1)
   let p6:=nn (fun hu=>k466 p5 a1 hu)
   let p7:=fun hu=>k319 p6 hu
   let p8:=fun hu=>k363 hu
   let p9:=fun hu=>k51 hu p4
   let p10:=nn (fun hu=>k448 a6 hu p9)
   let p11:=fun hu=>k349 p8 p10 a2 a4 hu a3
   k76 p7 a0 p11
  have k507:c 45 ≠ 0 → c 11 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu
   let p1:=nn (fun hu=>k503 hu a2)
   let p2:=fun hu=>k137 p1 hu
   let p3:=fun hu=>k418 hu
   let p4:=nn (fun hu=>k78 hu p2 p3)
   let p5:=fun hu=>k184 hu p4
   let p6:=nn (fun hu=>k16 p5 hu a1)
   let p7:=fun hu=>k179 p6 hu
   let p8:=fun hu=>k369 hu a2
   let p9:=fun hu=>k182 p6 hu
   let p10:=nn (fun hu=>k66 a0 p9 hu)
   let p11:=fun hu=>k273 hu p10
   let p12:=nn (fun hu=>k40 hu p8 p11)
   let p13:=nn (fun hu=>k368 p12 p7 hu a2 a1)
   let p14:=fun hu=>k45 p13 hu
   let p15:=nn (fun hu=>k405 p7 hu p14 a0 a1)
   let p16:=fun hu=>k87 hu p15
   let p17:=fun hu=>k121 hu p13
   let p18:=fun hu=>k295 hu p10
   let p19:=nn (fun hu=>k506 hu p16 p17 p18 p11 p9 p1)
   let p20:=fun hu=>k304 hu p15
   let p21:=nn (fun hu=>k398 p19 hu p20)
   let p22:=fun hu=>k224 hu p21
   let p23:=fun hu=>k57 p21 hu
   let p24:=fun hu=>k346 hu p22 p23
   let p25:=nn (fun hu=>k38 p0 hu p24)
   let p26:=fun hu=>k204 hu p12
   let p27:=fun hu=>k296 hu p4
   let p28:=nn (fun hu=>k47 p27 hu p18)
   let p29:=fun hu=>k217 hu p28
   let p30:=fun hu=>k348 hu p26 p29 p18
   let p31:=nn (fun hu=>k345 p25 p30 hu p29)
   let p32:=fun hu=>k139 hu p31
   let p33:=nn (fun hu=>k454 p19 hu)
   let p34:=fun hu=>k265 hu p33
   let p35:=fun hu=>k263 hu p25
   let p36:=nn (fun hu=>k36 p34 p35 hu)
   let p37:=fun hu=>k144 hu p36
   let p38:=nn (fun hu=>k11 p32 hu p37)
   let p39:=fun hu=>k31 p31 hu
   let p40:=nn (fun hu=>k432 p29 p27 p32 hu p39)
   k146 p38 p40
  have k508:c 40 = 2 → c 0 ≠ 1 → c 31 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k284 hu a0
   let p1:=nn (fun hu=>k44 a2 hu p0)
   let p2:=nn (fun hu=>k503 hu a3)
   let p3:=fun hu=>k134 p2 hu
   let p4:=fun hu=>k87 hu a0
   let p5:=nn (fun hu=>k2 hu a1 p4)
   let p6:=fun hu=>k82 p5 hu
   k374 p1 p3 p6 a3
  have k509:c 52 = 1 → c 17 ≠ 0 → c 11 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k363 hu
   let p1:=nn (fun hu=>k503 hu a3)
   let p2:=fun hu=>k134 p1 hu
   let p3:=fun hu=>k89 hu a0
   let p4:=nn (fun hu=>k507 hu a2 a3)
   let p5:=fun hu=>k285 hu p4
   let p6:=fun hu=>k508 hu p3 p5 a3
   let p7:=fun hu=>k181 hu p4
   let p8:=nn (fun hu=>k16 p7 hu a2)
   let p9:=fun hu=>k179 p8 hu
   let p10:=nn (fun hu=>k59 hu p9 p6)
   let p11:=fun hu=>k302 hu p10
   let p12:=fun hu=>k306 hu a0
   let p13:=nn (fun hu=>k53 p11 p12 hu)
   let p14:=fun hu=>k111 hu p13
   let p15:=fun hu=>k85 hu p10
   let p16:=nn (fun hu=>k2 p15 p3 hu)
   let p17:=fun hu=>k81 p16 hu
   let p18:=fun hu=>k424 p1 p2 hu p6 p14 p17 p3
   let p19:=nn (fun hu=>k38 p0 hu p18)
   let p20:=fun hu=>k222 hu p19
   let p21:=nn (fun hu=>k27 a1 p20 hu)
   let p22:=fun hu=>k337 hu
   let p23:=fun hu=>k279 hu p13
   let p24:=nn (fun hu=>k43 hu p22 p23)
   let p25:=fun hu=>k280 p24 hu
   let p26:=fun hu=>k308 hu a0
   let p27:=nn (fun hu=>k56 p25 p26 hu)
   k226 p21 p27
  have k510:c 4 ≠ 0 → c 0 ≠ 2 → c 11 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k507 hu a2 a3)
   let p1:=nn (fun hu=>k503 hu a3)
   let p2:=fun hu=>k134 p1 hu
   let p3:=fun hu=>k374 hu p2 a0 a3
   k375 p0 p3 a0 a1 a2
  have k511:c 46 = 0 → c 11 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k118 hu a0
   let p1:=fun hu=>k319 a0 hu
   let p2:=fun hu=>k227 hu a0
   let p3:=fun hu=>k509 hu p2 a1 a2
   let p4:=nn (fun hu=>k76 p1 p3 hu)
   let p5:=fun hu=>k90 hu p4
   let p6:=nn (fun hu=>k510 hu p5 a1 a2)
   let p7:=fun hu=>k82 hu p6
   let p8:=nn (fun hu=>k2 p7 hu p5)
   let p9:=fun hu=>k80 p8 hu
   let p10:=fun hu=>k124 p6 hu
   let p11:=nn (fun hu=>k503 hu a2)
   let p12:=fun hu=>k131 p11 hu
   let p13:=nn (fun hu=>k50 p10 p12 hu)
   let p14:=fun hu=>k117 hu p13
   k6 p0 p9 p14
  have k512:c 0 ≠ 2 → c 11 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k369 hu a2
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k511 hu a1 a2
   let p3:=fun hu=>k466 hu a0 p2
   let p4:=nn (fun hu=>k510 hu a0 a1 a2)
   let p5:=fun hu=>k124 p4 hu
   let p6:=nn (fun hu=>k503 hu a2)
   let p7:=fun hu=>k131 p6 hu
   let p8:=nn (fun hu=>k50 p5 p7 hu)
   let p9:=fun hu=>k117 hu p8
   let p10:=nn (fun hu=>k6 hu p3 p9)
   let p11:=nn (fun hu=>k507 hu a1 a2)
   let p12:=fun hu=>k293 hu p11
   let p13:=fun hu=>k328 hu
   let p14:=fun hu=>k271 hu p11
   let p15:=nn (fun hu=>k40 p14 p0 hu)
   let p16:=fun hu=>k270 p15 hu
   let p17:=nn (fun hu=>k41 p13 hu p16)
   let p18:=fun hu=>k249 hu p17
   let p19:=fun hu=>k206 hu p15
   let p20:=nn (fun hu=>k448 p6 hu p5)
   let p21:=fun hu=>k74 p20 hu
   let p22:=fun hu=>k378 hu p3 p5 p18 p19 p21
   let p23:=nn (fun hu=>k47 p12 p22 hu)
   let p24:=fun hu=>k218 hu p23
   let p25:=nn (fun hu=>k473 p10 p24 hu p6)
   let p26:=fun hu=>k243 p25 hu
   let p27:=nn (fun hu=>k38 p1 p26 hu)
   let p28:=fun hu=>k248 hu p27
   let p29:=fun hu=>k420 hu p0 p28
   let p30:=fun hu=>k220 hu p20
   let p31:=fun hu=>k246 hu p27
   let p32:=fun hu=>k419 hu p30 p12 p31
   k21 p29 p32 p19
  have k513:c 26 = 2 → c 16 ≠ 1 → c 15 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k369 hu a3
   let p1:=fun hu=>k248 hu a0
   let p2:=fun hu=>k420 hu p0 p1
   let p3:=nn (fun hu=>k21 p2 hu a2)
   let p4:=fun hu=>k246 hu a0
   let p5:=nn (fun hu=>k419 p3 a1 hu p4)
   let p6:=nn (fun hu=>k503 hu a3)
   let p7:=fun hu=>k137 p6 hu
   let p8:=fun hu=>k418 hu
   let p9:=nn (fun hu=>k78 hu p7 p8)
   k296 p5 p9
  have k514:c 16 ≠ 2 → c 25 ≠ 1 → c 20 ≠ 1 → c 16 ≠ 1 → c 6 ≠ 1 → c 3 ≠ 2 → c 46 ≠ 0 → c 5 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k23 hu a3 a0)
   let p1:=fun hu=>k210 p0 hu
   let p2:=nn (fun hu=>k30 p1 a2 hu)
   let p3:=fun hu=>k141 hu p2
   let p4:=nn (fun hu=>k11 hu a4 p3)
   let p5:=fun hu=>k142 p4 hu
   let p6:=fun hu=>k473 hu a0 a2 a7
   let p7:=nn (fun hu=>k6 p6 hu a5)
   let p8:=fun hu=>k119 p7 hu
   let p9:=nn (fun hu=>k68 a6 p8 hu)
   let p10:=fun hu=>k267 hu p9
   k36 p5 a1 p10
  have k515:c 50 = 1 → c 11 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k507 hu a1 a2)
   let p2:=fun hu=>k293 hu p1
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k271 hu p1
   let p5:=fun hu=>k369 hu a2
   let p6:=nn (fun hu=>k40 p4 p5 hu)
   let p7:=fun hu=>k206 hu p6
   let p8:=fun hu=>k513 hu p0 p7 a2
   let p9:=nn (fun hu=>k38 p3 hu p8)
   let p10:=fun hu=>k263 hu p9
   let p11:=fun hu=>k243 hu p9
   let p12:=fun hu=>k146 hu a0
   let p13:=nn (fun hu=>k512 hu a1 a2)
   let p14:=fun hu=>k81 p13 hu
   let p15:=fun hu=>k511 hu a1 a2
   let p16:=nn (fun hu=>k503 hu a2)
   let p17:=nn (fun hu=>k514 hu p10 p11 p0 p12 p14 p15 p16)
   let p18:=fun hu=>k215 p17 hu
   let p19:=fun hu=>k419 hu p0 p2 p18
   let p20:=nn (fun hu=>k21 hu p19 p7)
   let p21:=fun hu=>k245 hu p9
   let p22:=nn (fun hu=>k32 hu p21 p18)
   k198 p20 p22
  have k516:c 11 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k512 hu a0 a1)
   let p1:=nn (fun hu=>k503 hu a1)
   let p2:=fun hu=>k515 hu a0 a1
   let p3:=nn (fun hu=>k448 p1 p2 hu)
   let p4:=fun hu=>k124 hu p3
   let p5:=fun hu=>k511 hu a0 a1
   let p6:=fun hu=>k90 p0 hu
   let p7:=fun hu=>k384 hu p5 p6
   let p8:=fun hu=>k51 p3 hu
   let p9:=fun hu=>k134 p1 hu
   let p10:=fun hu=>k374 hu p9 p4 a1
   let p11:=fun hu=>k87 p0 hu
   k486 p0 p4 p7 p8 p10 p11
  have k517:c 34 = 0 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k503 hu a1)
   let p1:=fun hu=>k101 hu p0
   let p2:=nn (fun hu=>k516 hu a1)
   let p3:=fun hu=>k105 hu p2
   let p4:=nn (fun hu=>k5 hu p1 p3)
   let p5:=fun hu=>k124 hu a0
   let p6:=fun hu=>k180 p2 hu
   let p7:=fun hu=>k51 a0 hu
   let p8:=fun hu=>k134 p0 hu
   let p9:=fun hu=>k374 hu p8 p5 a1
   let p10:=nn (fun hu=>k488 p5 hu p6 p7 p9)
   k109 p4 p10
  have k518:c 52 = 1 → c 38 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k308 hu a0
   let p1:=nn (fun hu=>k56 hu p0 a1)
   let p2:=fun hu=>k280 hu p1
   let p3:=fun hu=>k337 hu
   let p4:=fun hu=>k306 hu a0
   let p5:=nn (fun hu=>k53 a2 p4 hu)
   let p6:=fun hu=>k279 hu p5
   k43 p2 p3 p6
  have k519:c 4 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k517 hu a1
   let p1:=nn (fun hu=>k503 hu a1)
   let p2:=fun hu=>k131 p1 hu
   let p3:=nn (fun hu=>k50 p0 p2 hu)
   let p4:=fun hu=>k126 hu p3
   let p5:=nn (fun hu=>k8 a0 hu p4)
   let p6:=fun hu=>k83 hu p5
   let p7:=fun hu=>k134 p1 hu
   let p8:=fun hu=>k374 hu p7 a0 a1
   let p9:=fun hu=>k137 p1 hu
   let p10:=fun hu=>k418 hu
   let p11:=nn (fun hu=>k78 hu p9 p10)
   let p12:=fun hu=>k296 hu p11
   let p13:=fun hu=>k363 hu
   let p14:=nn (fun hu=>k448 p1 hu p0)
   let p15:=fun hu=>k220 hu p14
   let p16:=nn (fun hu=>k516 hu a1)
   let p17:=fun hu=>k180 p16 hu
   let p18:=fun hu=>k479 hu p15 p12 p8 p17
   let p19:=nn (fun hu=>k38 p13 hu p18)
   let p20:=fun hu=>k245 hu p19
   let p21:=fun hu=>k442 hu p8 p12 p20 p17
   let p22:=fun hu=>k73 hu p14
   let p23:=fun hu=>k146 hu p14
   let p24:=nn (fun hu=>k487 p22 p23 p17 hu p8)
   let p25:=fun hu=>k37 hu p24
   let p26:=fun hu=>k243 hu p19
   let p27:=fun hu=>k117 hu p3
   let p28:=nn (fun hu=>k514 p21 p25 p26 p15 p23 p27 hu p1)
   let p29:=fun hu=>k319 p28 hu
   let p30:=fun hu=>k227 hu p28
   let p31:=fun hu=>k222 hu p19
   let p32:=nn (fun hu=>k27 p30 p31 hu)
   let p33:=fun hu=>k226 p32 hu
   let p34:=fun hu=>k101 hu p1
   let p35:=fun hu=>k105 hu p16
   let p36:=nn (fun hu=>k5 hu p34 p35)
   let p37:=fun hu=>k109 p36 hu
   let p38:=fun hu=>k518 hu p33 p37
   let p39:=nn (fun hu=>k76 p29 p38 hu)
   let p40:=fun hu=>k90 hu p39
   let p41:=nn (fun hu=>k2 hu p6 p40)
   let p42:=fun hu=>k484 hu p40 p31 p37
   let p43:=nn (fun hu=>k59 hu p42 p17)
   k85 p41 p43
  have k520:c 3 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k517 hu a1
   let p1:=nn (fun hu=>k503 hu a1)
   let p2:=fun hu=>k131 p1 hu
   let p3:=nn (fun hu=>k50 p0 p2 hu)
   let p4:=fun hu=>k117 hu p3
   let p5:=nn (fun hu=>k6 hu a0 p4)
   let p6:=fun hu=>k363 hu
   let p7:=nn (fun hu=>k448 p1 hu p0)
   let p8:=fun hu=>k220 hu p7
   let p9:=fun hu=>k112 p5 hu
   let p10:=fun hu=>k146 hu p7
   let p11:=nn (fun hu=>k11 p9 p10 hu)
   let p12:=fun hu=>k73 hu p7
   let p13:=nn (fun hu=>k516 hu a1)
   let p14:=fun hu=>k180 p13 hu
   let p15:=nn (fun hu=>k480 p11 p10 p12 hu p14)
   let p16:=fun hu=>k18 hu p13
   let p17:=nn (fun hu=>k427 p15 hu p16 p14)
   let p18:=fun hu=>k271 hu p17
   let p19:=fun hu=>k369 hu a1
   let p20:=nn (fun hu=>k40 p18 p19 hu)
   let p21:=fun hu=>k206 hu p20
   let p22:=fun hu=>k513 hu p8 p21 a1
   let p23:=nn (fun hu=>k38 p6 hu p22)
   let p24:=fun hu=>k243 hu p23
   let p25:=nn (fun hu=>k473 p5 hu p24 p1)
   let p26:=fun hu=>k137 p1 hu
   let p27:=fun hu=>k418 hu
   let p28:=nn (fun hu=>k78 hu p26 p27)
   let p29:=fun hu=>k296 hu p28
   let p30:=fun hu=>k247 hu p23
   let p31:=fun hu=>k74 p7 hu
   let p32:=fun hu=>k378 hu a0 p0 p30 p21 p31
   let p33:=nn (fun hu=>k47 p29 p32 hu)
   k218 p25 p33
  have k521:c 21 ≠ 2 → c 15 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k503 hu a2)
   let p1:=fun hu=>k517 hu a2
   let p2:=nn (fun hu=>k448 p0 hu p1)
   let p3:=fun hu=>k220 hu p2
   let p4:=fun hu=>k137 p0 hu
   let p5:=fun hu=>k418 hu
   let p6:=nn (fun hu=>k78 hu p4 p5)
   let p7:=fun hu=>k296 hu p6
   let p8:=fun hu=>k419 hu p3 p7 a0
   let p9:=nn (fun hu=>k21 hu p8 a1)
   let p10:=fun hu=>k363 hu
   let p11:=fun hu=>k134 p0 hu
   let p12:=nn (fun hu=>k516 hu a2)
   let p13:=fun hu=>k180 p12 hu
   let p14:=fun hu=>k105 hu p12
   let p15:=nn (fun hu=>k520 hu a2)
   let p16:=fun hu=>k7 p15 hu
   let p17:=fun hu=>k80 hu p15
   let p18:=fun hu=>k424 p0 p11 hu p13 p14 p16 p17
   let p19:=nn (fun hu=>k38 p10 hu p18)
   let p20:=fun hu=>k245 hu p19
   let p21:=nn (fun hu=>k32 hu p20 a0)
   k198 p9 p21
  have k522:c 46 = 0 → c 51 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k319 a0 hu
   let p1:=nn (fun hu=>k519 hu a1)
   let p2:=fun hu=>k82 hu p1
   let p3:=nn (fun hu=>k520 hu a1)
   let p4:=fun hu=>k80 hu p3
   let p5:=nn (fun hu=>k2 p2 p4 hu)
   let p6:=fun hu=>k90 p5 hu
   let p7:=nn (fun hu=>k76 p0 hu p6)
   let p8:=fun hu=>k227 hu a0
   let p9:=fun hu=>k363 hu
   let p10:=nn (fun hu=>k503 hu a1)
   let p11:=fun hu=>k134 p10 hu
   let p12:=nn (fun hu=>k516 hu a1)
   let p13:=fun hu=>k180 p12 hu
   let p14:=fun hu=>k105 hu p12
   let p15:=fun hu=>k7 p3 hu
   let p16:=fun hu=>k424 p10 p11 hu p13 p14 p15 p4
   let p17:=nn (fun hu=>k38 p9 hu p16)
   let p18:=fun hu=>k222 hu p17
   let p19:=nn (fun hu=>k27 p8 p18 hu)
   let p20:=fun hu=>k226 p19 hu
   let p21:=fun hu=>k101 hu p10
   let p22:=nn (fun hu=>k5 hu p21 p14)
   let p23:=fun hu=>k109 p22 hu
   k518 p7 p20 p23
  have k523:c 51 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k503 hu a0)
   let p1:=fun hu=>k517 hu a0
   let p2:=nn (fun hu=>k448 p0 hu p1)
   let p3:=fun hu=>k73 hu p2
   let p4:=nn (fun hu=>k520 hu a0)
   let p5:=fun hu=>k113 p4 hu
   let p6:=nn (fun hu=>k516 hu a0)
   let p7:=fun hu=>k180 p6 hu
   let p8:=fun hu=>k522 hu a0
   let p9:=fun hu=>k119 p4 hu
   let p10:=nn (fun hu=>k68 p8 p9 hu)
   let p11:=fun hu=>k267 hu p10
   let p12:=nn (fun hu=>k487 p3 p5 p7 p11 hu)
   let p13:=fun hu=>k18 hu p6
   let p14:=nn (fun hu=>k427 p12 hu p13 p7)
   let p15:=fun hu=>k271 hu p14
   let p16:=fun hu=>k369 hu a0
   let p17:=fun hu=>k363 hu
   let p18:=fun hu=>k134 p0 hu
   let p19:=fun hu=>k105 hu p6
   let p20:=fun hu=>k7 p4 hu
   let p21:=fun hu=>k80 hu p4
   let p22:=fun hu=>k424 p0 p18 hu p7 p19 p20 p21
   let p23:=nn (fun hu=>k38 p17 hu p22)
   let p24:=fun hu=>k263 hu p23
   let p25:=fun hu=>k243 hu p23
   let p26:=fun hu=>k220 hu p2
   let p27:=nn (fun hu=>k514 hu p24 p25 p26 p5 p20 p8 p0)
   let p28:=fun hu=>k215 p27 hu
   let p29:=nn (fun hu=>k521 p28 hu a0)
   let p30:=fun hu=>k206 p29 hu
   k40 p15 p16 p30
  have k524:c 27 = 2 → False :=fun a0=>
   let p0:=fun hu=>k276 a0 hu
   k523 p0
  have k525:c 31 = 2 → False :=fun a0=>
   let p0:=fun hu=>k290 a0 hu
   k523 p0
  have k526:c 43 = 2 → False :=fun a0=>
   let p0:=fun hu=>k316 a0 hu
   k523 p0
  have k527:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k318 a0 hu
   k523 p0
  have k528:c 44 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k338 hu
   let p1:=fun hu=>k527 hu
   k65 a0 p0 p1
  have k529:c 19 = 0 → False :=fun a0=>
   let p0:=fun hu=>k241 a0 hu
   k528 p0
  have k530:c 52 ≠ 1 → c 52 ≠ 2 → c 5 = 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k137 a2 hu
   let p1:=fun hu=>k418 hu
   let p2:=nn (fun hu=>k78 hu p0 p1)
   let p3:=fun hu=>k296 hu p2
   let p4:=nn (fun hu=>k47 p3 hu a3)
   let p5:=nn (fun hu=>k523 hu)
   let p6:=nn (fun hu=>k76 hu a0 a1)
   let p7:=fun hu=>k319 hu p6
   let p8:=fun hu=>k476 p5 hu p7
   let p9:=fun hu=>k134 a2 hu
   let p10:=fun hu=>k526 hu
   let p11:=nn (fun hu=>k63 hu p9 p10)
   let p12:=fun hu=>k127 hu p11
   let p13:=fun hu=>k524 hu
   let p14:=nn (fun hu=>k506 a0 p8 p12 a3 p13 hu a2)
   k294 p4 p14
  have k531:c 40 ≠ 2 → c 6 = 2 → c 0 ≠ 1 → c 6 ≠ 1 → c 50 ≠ 0 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k436 hu a5 a0 a2
   k480 a1 a3 a4 p0 a0
  have k532:c 6 ≠ 0 → c 3 ≠ 2 → c 52 = 1 → c 6 ≠ 1 → c 50 ≠ 0 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k454 a2 hu)
   let p1:=nn (fun hu=>k493 p0 a0 a1 hu)
   let p2:=fun hu=>k57 hu p1
   let p3:=nn (fun hu=>k11 a0 a3 hu)
   let p4:=fun hu=>k89 hu a2
   let p5:=nn (fun hu=>k531 hu p3 p4 a3 a4 a5)
   let p6:=fun hu=>k304 hu p5
   k398 a2 p2 p6
  have k533:c 3 ≠ 2 → c 52 = 1 → c 6 ≠ 1 → c 50 ≠ 0 → c 43 ≠ 1 → c 5 ≠ 2 → c 21 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k526 hu
   let p2:=nn (fun hu=>k63 hu a4 p1)
   let p3:=fun hu=>k127 hu p2
   let p4:=nn (fun hu=>k532 hu a0 a1 a2 a3 p3)
   let p5:=fun hu=>k139 p4 hu
   let p6:=fun hu=>k345 hu a6 p5 a7
   let p7:=nn (fun hu=>k38 p0 p6 hu)
   let p8:=nn (fun hu=>k454 a1 hu)
   let p9:=fun hu=>k227 hu p8
   let p10:=nn (fun hu=>k346 p7 p9 hu)
   let p11:=fun hu=>k57 hu p10
   let p12:=fun hu=>k89 hu a1
   let p13:=fun hu=>k425 a4 a5 p7 a0 hu p12
   k398 a1 p11 p13
  have k534:c 5 = 1 → c 16 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k134 a0 hu
   let p1:=fun hu=>k526 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k127 hu p2
   let p4:=fun hu=>k363 hu
   let p5:=fun hu=>k137 a0 hu
   let p6:=fun hu=>k418 hu
   let p7:=nn (fun hu=>k78 hu p5 p6)
   let p8:=fun hu=>k324 hu p7
   let p9:=fun hu=>k221 a1 hu
   let p10:=nn (fun hu=>k72 p8 hu p9)
   let p11:=fun hu=>k524 hu
   let p12:=fun hu=>k218 a1 hu
   let p13:=fun hu=>k349 p4 p10 p3 p11 hu p12
   let p14:=nn (fun hu=>k530 hu p13 a0 p12)
   let p15:=fun hu=>k215 a1 hu
   let p16:=fun hu=>k146 hu p10
   let p17:=fun hu=>k10 a0 hu
   let p18:=nn (fun hu=>k533 hu p14 p16 p8 p0 p17 p15 a2)
   let p19:=fun hu=>k114 p18 hu
   let p20:=nn (fun hu=>k11 hu p16 p19)
   let p21:=fun hu=>k139 p20 hu
   let p22:=fun hu=>k345 hu p15 p21 a2
   let p23:=nn (fun hu=>k38 p4 p22 hu)
   let p24:=fun hu=>k7 hu p18
   let p25:=fun hu=>k81 hu p18
   let p26:=nn (fun hu=>k413 p14 p24 hu p25)
   let p27:=fun hu=>k227 hu p26
   let p28:=nn (fun hu=>k346 p23 p27 hu)
   let p29:=fun hu=>k57 hu p28
   let p30:=nn (fun hu=>k398 p14 p29 hu)
   let p31:=fun hu=>k304 p30 hu
   let p32:=fun hu=>k89 hu p14
   let p33:=fun hu=>k436 hu p3 p31 p32
   let p34:=fun hu=>k296 hu p7
   let p35:=fun hu=>k419 hu a2 p34 p15
   let p36:=fun hu=>k248 hu p23
   k437 p33 p35 p31 p34 p36
  have k535:c 4 ≠ 0 → c 52 = 1 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 hu a1
   let p1:=nn (fun hu=>k53 a2 p0 hu)
   let p2:=fun hu=>k304 p1 hu
   let p3:=fun hu=>k89 hu a1
   let p4:=fun hu=>k436 hu a0 p2 p3
   let p5:=nn (fun hu=>k488 a0 a2 p2 hu p4)
   let p6:=fun hu=>k126 hu p5
   let p7:=nn (fun hu=>k8 a0 hu p6)
   let p8:=fun hu=>k128 p7 hu
   let p9:=fun hu=>k132 hu p5
   let p10:=fun hu=>k363 hu
   let p11:=nn (fun hu=>k454 a1 hu)
   let p12:=fun hu=>k227 hu p11
   let p13:=nn (fun hu=>k518 a1 hu a2)
   let p14:=fun hu=>k226 hu p13
   let p15:=nn (fun hu=>k27 p12 hu p14)
   let p16:=fun hu=>k222 p15 hu
   let p17:=nn (fun hu=>k38 p10 p16 hu)
   let p18:=fun hu=>k117 hu p5
   k425 p8 p9 p17 p18 p1 p3
  have k536:c 52 = 1 → c 5 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k454 a0 hu)
   let p1:=fun hu=>k118 hu p0
   let p2:=nn (fun hu=>k503 a1 hu)
   let p3:=fun hu=>k464 hu a1 p2
   let p4:=nn (fun hu=>k535 hu a0 p3)
   let p5:=fun hu=>k82 hu p4
   let p6:=fun hu=>k89 hu a0
   let p7:=nn (fun hu=>k2 p5 p6 hu)
   let p8:=fun hu=>k81 p7 hu
   let p9:=nn (fun hu=>k6 p1 hu p8)
   let p10:=fun hu=>k124 p4 hu
   let p11:=fun hu=>k306 hu a0
   let p12:=nn (fun hu=>k53 p3 p11 hu)
   let p13:=fun hu=>k111 hu p12
   let p14:=fun hu=>k121 p4 hu
   let p15:=fun hu=>k525 hu
   let p16:=nn (fun hu=>k44 p14 hu p15)
   let p17:=fun hu=>k524 hu
   let p18:=fun hu=>k304 p12 hu
   let p19:=fun hu=>k475 hu p13 a1 p16 p17 p18
   let p20:=nn (fun hu=>k50 p10 hu p19)
   k116 p9 p20
  have k537:c 0 = 2 → c 52 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k523 hu)
   let p1:=fun hu=>k90 a0 hu
   let p2:=nn (fun hu=>k76 hu a1 p1)
   let p3:=fun hu=>k319 hu p2
   k476 p0 a0 p3
  have k538:c 46 = 0 → c 4 = 0 → c 52 ≠ 1 → c 36 ≠ 0 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k319 a0 hu
   let p1:=nn (fun hu=>k76 p0 a2 hu)
   let p2:=fun hu=>k307 hu p1
   let p3:=nn (fun hu=>k53 a3 hu p2)
   let p4:=fun hu=>k110 hu p3
   let p5:=fun hu=>k127 a1 hu
   let p6:=fun hu=>k526 hu
   let p7:=nn (fun hu=>k63 p5 hu p6)
   let p8:=fun hu=>k529 hu
   let p9:=nn (fun hu=>k339 p7 p8 p2 hu)
   let p10:=fun hu=>k102 hu p9
   let p11:=nn (fun hu=>k5 hu p4 p10)
   let p12:=fun hu=>k103 p11 hu
   let p13:=fun hu=>k363 hu
   let p14:=fun hu=>k504 a0 hu a2
   let p15:=nn (fun hu=>k38 p13 hu p14)
   let p16:=fun hu=>k263 hu p15
   let p17:=fun hu=>k124 a1 hu
   let p18:=fun hu=>k118 hu a0
   let p19:=fun hu=>k82 hu a1
   let p20:=fun hu=>k537 hu a2
   let p21:=nn (fun hu=>k2 p19 hu p20)
   let p22:=fun hu=>k80 p21 hu
   let p23:=nn (fun hu=>k6 p18 p22 hu)
   let p24:=fun hu=>k117 p23 hu
   let p25:=nn (fun hu=>k50 p17 hu p24)
   let p26:=fun hu=>k300 p25 hu
   let p27:=fun hu=>k524 hu
   let p28:=fun hu=>k121 a1 hu
   let p29:=fun hu=>k525 hu
   let p30:=nn (fun hu=>k44 p28 hu p29)
   let p31:=nn (fun hu=>k460 p16 p26 p27 p30 hu)
   let p32:=fun hu=>k180 hu p31
   let p33:=nn (fun hu=>k16 p12 hu p32)
   let p34:=nn (fun hu=>k72 hu p26 a4)
   let p35:=fun hu=>k324 p34 hu
   let p36:=fun hu=>k390 a1 hu
   let p37:=nn (fun hu=>k78 p35 hu p36)
   k185 p33 p37
  have k539:c 52 = 2 → c 4 = 0 → c 5 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k503 a2 hu)
   let p1:=fun hu=>k464 hu a2 p0
   let p2:=fun hu=>k307 hu a0
   let p3:=nn (fun hu=>k53 p1 hu p2)
   let p4:=fun hu=>k110 hu p3
   let p5:=fun hu=>k127 a1 hu
   let p6:=fun hu=>k526 hu
   let p7:=nn (fun hu=>k63 p5 hu p6)
   let p8:=fun hu=>k529 hu
   let p9:=nn (fun hu=>k339 p7 p8 p2 hu)
   let p10:=fun hu=>k102 hu p9
   let p11:=nn (fun hu=>k5 hu p4 p10)
   let p12:=fun hu=>k103 p11 hu
   let p13:=fun hu=>k77 hu a0
   let p14:=fun hu=>k538 hu a1 p13 p1 a3
   let p15:=fun hu=>k321 hu a0
   let p16:=nn (fun hu=>k68 p14 hu p15)
   let p17:=fun hu=>k266 hu p16
   let p18:=fun hu=>k124 a1 hu
   let p19:=fun hu=>k132 p9 hu
   let p20:=nn (fun hu=>k50 p18 hu p19)
   let p21:=fun hu=>k300 p20 hu
   let p22:=fun hu=>k524 hu
   let p23:=fun hu=>k121 a1 hu
   let p24:=fun hu=>k525 hu
   let p25:=nn (fun hu=>k44 p23 hu p24)
   let p26:=nn (fun hu=>k460 p17 p21 p22 p25 hu)
   let p27:=fun hu=>k180 hu p26
   let p28:=nn (fun hu=>k16 p12 hu p27)
   let p29:=nn (fun hu=>k72 hu p21 a3)
   let p30:=fun hu=>k324 p29 hu
   let p31:=fun hu=>k379 a0 hu
   let p32:=nn (fun hu=>k78 p30 hu p31)
   k185 p28 p32
  have k540:c 36 ≠ 2 → c 4 = 0 → c 16 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k534 hu a2 a3
   let p1:=fun hu=>k536 hu p0
   let p2:=fun hu=>k221 a2 hu
   let p3:=fun hu=>k539 hu a1 p0 p2
   let p4:=nn (fun hu=>k76 hu p1 p3)
   let p5:=fun hu=>k305 hu p4
   let p6:=nn (fun hu=>k53 p5 hu a0)
   let p7:=fun hu=>k110 hu p6
   let p8:=fun hu=>k127 a1 hu
   let p9:=fun hu=>k526 hu
   let p10:=nn (fun hu=>k63 p8 hu p9)
   let p11:=fun hu=>k529 hu
   let p12:=nn (fun hu=>k339 p10 p11 a0 hu)
   let p13:=fun hu=>k102 hu p12
   let p14:=nn (fun hu=>k5 hu p7 p13)
   let p15:=fun hu=>k103 p14 hu
   let p16:=fun hu=>k124 a1 hu
   let p17:=fun hu=>k132 p12 hu
   let p18:=nn (fun hu=>k50 p16 hu p17)
   let p19:=fun hu=>k300 p18 hu
   let p20:=nn (fun hu=>k72 hu p19 p2)
   let p21:=fun hu=>k324 p20 hu
   let p22:=fun hu=>k390 a1 hu
   let p23:=nn (fun hu=>k78 p21 hu p22)
   let p24:=fun hu=>k185 hu p23
   let p25:=nn (fun hu=>k16 p15 p24 hu)
   let p26:=fun hu=>k121 a1 hu
   let p27:=fun hu=>k525 hu
   let p28:=nn (fun hu=>k44 p26 hu p27)
   let p29:=fun hu=>k145 hu p20
   let p30:=fun hu=>k212 a2 hu
   let p31:=nn (fun hu=>k432 a3 hu p29 p19 p30)
   let p32:=fun hu=>k293 p31 hu
   let p33:=nn (fun hu=>k427 p28 p32 p24 hu)
   k180 p25 p33
  have k541:c 4 = 0 → c 16 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=fun hu=>k525 hu
   let p2:=nn (fun hu=>k44 p0 hu p1)
   let p3:=fun hu=>k124 a0 hu
   let p4:=nn (fun hu=>k540 hu a0 a1 a2)
   let p5:=fun hu=>k111 hu p4
   let p6:=fun hu=>k534 hu a1 a2
   let p7:=fun hu=>k524 hu
   let p8:=fun hu=>k304 p4 hu
   let p9:=fun hu=>k475 hu p5 p6 p2 p7 p8
   let p10:=nn (fun hu=>k50 p3 hu p9)
   let p11:=fun hu=>k300 p10 hu
   let p12:=fun hu=>k221 a1 hu
   let p13:=nn (fun hu=>k72 hu p11 p12)
   let p14:=fun hu=>k145 hu p13
   let p15:=fun hu=>k212 a1 hu
   let p16:=nn (fun hu=>k432 a2 hu p14 p11 p15)
   let p17:=fun hu=>k293 p16 hu
   let p18:=fun hu=>k324 p13 hu
   let p19:=fun hu=>k390 a0 hu
   let p20:=nn (fun hu=>k78 p18 hu p19)
   let p21:=fun hu=>k185 hu p20
   k427 p2 p17 p21 p8
  have k542:c 16 = 2 → c 16 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k541 hu a0 a1
   let p2:=fun hu=>k524 hu
   let p3:=fun hu=>k534 hu a0 a1
   let p4:=nn (fun hu=>k523 hu)
   let p5:=nn (fun hu=>k472 p3 p1 p4 hu)
   let p6:=fun hu=>k319 p5 hu
   let p7:=fun hu=>k536 hu p3
   let p8:=nn (fun hu=>k76 p6 p7 hu)
   let p9:=fun hu=>k218 a0 hu
   let p10:=fun hu=>k349 p0 hu p1 p2 p8 p9
   let p11:=fun hu=>k221 a0 hu
   let p12:=nn (fun hu=>k72 hu p10 p11)
   let p13:=fun hu=>k299 hu p12
   let p14:=fun hu=>k504 p5 hu p7
   let p15:=nn (fun hu=>k38 p0 hu p14)
   let p16:=fun hu=>k243 hu p15
   let p17:=fun hu=>k25 hu a0
   let p18:=fun hu=>k393 hu p16 p17 p11
   let p19:=fun hu=>k227 hu p5
   let p20:=fun hu=>k222 hu p15
   let p21:=nn (fun hu=>k27 p19 p20 hu)
   let p22:=fun hu=>k226 p21 hu
   let p23:=nn (fun hu=>k493 p5 p18 hu p22)
   let p24:=fun hu=>k117 p23 hu
   let p25:=nn (fun hu=>k50 p13 hu p24)
   let p26:=fun hu=>k118 hu p5
   let p27:=fun hu=>k464 hu p3 p4
   let p28:=fun hu=>k212 a0 hu
   let p29:=nn (fun hu=>k432 a1 hu p18 p10 p28)
   let p30:=fun hu=>k293 p29 hu
   let p31:=fun hu=>k296 p29 hu
   let p32:=fun hu=>k418 hu
   let p33:=nn (fun hu=>k78 p31 hu p32)
   let p34:=fun hu=>k185 hu p33
   let p35:=fun hu=>k307 hu p8
   let p36:=nn (fun hu=>k53 p27 hu p35)
   let p37:=fun hu=>k110 hu p36
   let p38:=nn (fun hu=>k468 hu p35 p3 p4)
   let p39:=fun hu=>k102 hu p38
   let p40:=nn (fun hu=>k5 hu p37 p39)
   let p41:=fun hu=>k103 p40 hu
   let p42:=nn (fun hu=>k16 p41 p34 hu)
   let p43:=fun hu=>k180 p42 hu
   let p44:=fun hu=>k427 hu p30 p34 p43
   k483 p25 p26 p20 p1 p27 p44 p43
  have k543:c 4 ≠ 0 → c 5 ≠ 1 → c 16 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k503 a1 hu)
   let p1:=fun hu=>k464 hu a1 p0
   let p2:=nn (fun hu=>k472 a1 a0 p0 hu)
   let p3:=fun hu=>k319 p2 hu
   let p4:=fun hu=>k536 hu a1
   let p5:=nn (fun hu=>k76 p3 p4 hu)
   let p6:=fun hu=>k307 hu p5
   let p7:=nn (fun hu=>k53 p1 hu p6)
   let p8:=fun hu=>k110 hu p7
   let p9:=nn (fun hu=>k468 hu p6 a1 p0)
   let p10:=fun hu=>k102 hu p9
   let p11:=nn (fun hu=>k5 hu p8 p10)
   let p12:=fun hu=>k103 p11 hu
   let p13:=fun hu=>k210 a2 hu
   let p14:=fun hu=>k216 a2 hu
   let p15:=fun hu=>k363 hu
   let p16:=fun hu=>k504 p2 hu p4
   let p17:=nn (fun hu=>k38 p15 hu p16)
   let p18:=fun hu=>k450 hu p13 p14 p17
   let p19:=fun hu=>k524 hu
   let p20:=fun hu=>k247 hu p17
   let p21:=nn (fun hu=>k449 p18 p19 hu p14 p20)
   let p22:=fun hu=>k182 hu p21
   let p23:=fun hu=>k132 p9 hu
   let p24:=fun hu=>k286 hu p21
   let p25:=nn (fun hu=>k488 a0 p1 hu p23 p24)
   let p26:=fun hu=>k180 hu p25
   k16 p12 p22 p26
  have k544:c 26 = 2 → c 34 ≠ 2 → c 45 ≠ 1 → c 3 ≠ 1 → c 52 ≠ 1 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k524 hu
   let p1:=fun hu=>k504 hu a0 a4
   k470 a0 a5 a2 a3 a1 p0 p1
  have k545:c 26 = 1 → c 45 ≠ 1 → c 16 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k210 a2 hu
   let p1:=fun hu=>k216 a2 hu
   let p2:=fun hu=>k450 hu p0 p1 a0
   let p3:=fun hu=>k524 hu
   let p4:=fun hu=>k247 hu a0
   k449 p2 p3 a1 p1 p4
  have k546:c 5 ≠ 1 → c 16 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k363 hu
   let p1:=nn (fun hu=>k543 hu a0 a1)
   let p2:=fun hu=>k121 p1 hu
   let p3:=fun hu=>k525 hu
   let p4:=nn (fun hu=>k44 p2 hu p3)
   let p5:=fun hu=>k286 p4 hu
   let p6:=fun hu=>k545 hu p5 a1
   let p7:=nn (fun hu=>k38 p0 p6 hu)
   let p8:=fun hu=>k244 hu p7
   let p9:=fun hu=>k82 hu p1
   let p10:=fun hu=>k536 hu a0
   let p11:=fun hu=>k537 hu p10
   let p12:=nn (fun hu=>k2 p9 hu p11)
   let p13:=fun hu=>k80 p12 hu
   let p14:=fun hu=>k216 a1 hu
   let p15:=nn (fun hu=>k544 p7 hu p5 p13 p10 p14)
   let p16:=fun hu=>k117 hu p15
   let p17:=fun hu=>k426 a1 hu p8 p16
   let p18:=fun hu=>k132 hu p15
   k9 p17 a0 p18
  have k547:c 52 ≠ 1 → c 26 = 2 → c 34 ≠ 2 → c 0 ≠ 2 → c 45 ≠ 1 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k544 a1 a2 a4 hu a0 a5)
   let p1:=fun hu=>k504 hu a1 a0
   k466 p0 a3 p1
  have k548:c 31 = 1 → c 16 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k546 hu a1)
   let p1:=fun hu=>k134 p0 hu
   let p2:=fun hu=>k526 hu
   let p3:=nn (fun hu=>k63 hu p1 p2)
   let p4:=fun hu=>k127 hu p3
   let p5:=fun hu=>k363 hu
   let p6:=fun hu=>k286 a0 hu
   let p7:=fun hu=>k545 hu p6 a1
   let p8:=nn (fun hu=>k38 p5 p7 hu)
   let p9:=fun hu=>k122 hu a0
   let p10:=nn (fun hu=>k8 p4 p9 hu)
   let p11:=fun hu=>k126 p10 hu
   let p12:=fun hu=>k84 hu p10
   let p13:=fun hu=>k216 a1 hu
   let p14:=nn (fun hu=>k547 hu p8 p11 p12 p6 p13)
   let p15:=nn (fun hu=>k535 p4 p14 hu)
   let p16:=fun hu=>k336 hu
   let p17:=fun hu=>k166 hu p8
   let p18:=nn (fun hu=>k14 hu p16 p17)
   let p19:=fun hu=>k167 p18 hu
   let p20:=nn (fun hu=>k398 p14 p19 hu)
   k54 p15 p20
  have k549:c 26 = 2 → c 16 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k336 hu
   let p1:=fun hu=>k166 hu a0
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k542 hu a1
   let p5:=nn (fun hu=>k23 hu a1 p4)
   let p6:=fun hu=>k548 hu p5
   let p7:=fun hu=>k216 p5 hu
   let p8:=fun hu=>k246 hu a0
   let p9:=fun hu=>k419 hu a1 p7 p8
   let p10:=fun hu=>k248 hu a0
   let p11:=nn (fun hu=>k437 p6 p9 hu p7 p10)
   let p12:=fun hu=>k304 hu p11
   let p13:=fun hu=>k398 hu p3 p12
   let p14:=fun hu=>k87 hu p11
   let p15:=fun hu=>k525 hu
   let p16:=nn (fun hu=>k44 hu p6 p15)
   let p17:=fun hu=>k121 hu p16
   let p18:=fun hu=>k524 hu
   let p19:=nn (fun hu=>k546 hu p5)
   let p20:=fun hu=>k137 p19 hu
   let p21:=fun hu=>k418 hu
   let p22:=nn (fun hu=>k78 hu p20 p21)
   let p23:=fun hu=>k184 hu p22
   let p24:=fun hu=>k180 hu p11
   let p25:=nn (fun hu=>k16 p23 hu p24)
   let p26:=fun hu=>k182 p25 hu
   let p27:=nn (fun hu=>k506 p13 p14 p17 hu p18 p26 p19)
   let p28:=fun hu=>k285 p16 hu
   let p29:=nn (fun hu=>k66 p28 p26 hu)
   k295 p27 p29
  have k550:c 16 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k23 hu a1 a0)
   let p1:=fun hu=>k548 hu p0
   let p2:=fun hu=>k525 hu
   let p3:=nn (fun hu=>k44 hu p1 p2)
   let p4:=fun hu=>k282 p3 hu
   let p5:=nn (fun hu=>k546 hu p0)
   let p6:=fun hu=>k137 p5 hu
   let p7:=fun hu=>k418 hu
   let p8:=nn (fun hu=>k78 hu p6 p7)
   let p9:=fun hu=>k184 hu p8
   let p10:=fun hu=>k363 hu
   let p11:=fun hu=>k549 hu a1
   let p12:=nn (fun hu=>k38 p10 hu p11)
   let p13:=nn (fun hu=>k545 p12 hu p0)
   let p14:=fun hu=>k182 hu p13
   let p15:=nn (fun hu=>k16 p9 p14 hu)
   let p16:=fun hu=>k180 p15 hu
   let p17:=nn (fun hu=>k59 p4 hu p16)
   let p18:=fun hu=>k222 hu p12
   let p19:=fun hu=>k101 hu p5
   let p20:=fun hu=>k105 hu p15
   let p21:=nn (fun hu=>k5 hu p19 p20)
   let p22:=fun hu=>k109 p21 hu
   let p23:=nn (fun hu=>k484 p17 hu p18 p22)
   let p24:=fun hu=>k121 hu p3
   let p25:=fun hu=>k535 p24 hu p22
   k537 p23 p25
  have k551:c 16 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k542 hu a0
   k550 p0 a0
  have k552:c 33 = 1 → False :=fun a0=>
   let p0:=fun hu=>k217 hu a0
   let p1:=fun hu=>k542 hu p0
   k550 p1 p0
  have k553:c 50 = 1 → False :=fun a0=>
   let p0:=fun hu=>k220 hu a0
   let p1:=fun hu=>k542 hu p0
   k550 p1 p0
  have k554:c 5 = 1 → c 11 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k101 hu a0
   let p1:=fun hu=>k137 a0 hu
   let p2:=fun hu=>k418 hu
   let p3:=nn (fun hu=>k78 hu p1 p2)
   let p4:=fun hu=>k184 hu p3
   let p5:=nn (fun hu=>k16 p4 a1 hu)
   let p6:=fun hu=>k105 hu p5
   let p7:=nn (fun hu=>k5 hu p0 p6)
   let p8:=fun hu=>k525 hu
   let p9:=nn (fun hu=>k44 hu a2 p8)
   let p10:=fun hu=>k121 hu p9
   let p11:=fun hu=>k180 p5 hu
   let p12:=fun hu=>k553 hu
   let p13:=nn (fun hu=>k448 a0 p12 hu)
   let p14:=fun hu=>k51 p13 hu
   let p15:=nn (fun hu=>k488 p10 hu p11 p14 a2)
   k109 p7 p15
  have k555:c 40 = 2 → c 5 ≠ 1 → c 11 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k180 hu a0
   let p1:=nn (fun hu=>k16 hu a2 p0)
   let p2:=fun hu=>k103 hu p1
   let p3:=nn (fun hu=>k503 a1 hu)
   let p4:=fun hu=>k464 hu a1 p3
   let p5:=fun hu=>k304 hu a0
   let p6:=nn (fun hu=>k53 p4 hu p5)
   let p7:=fun hu=>k110 hu p6
   let p8:=nn (fun hu=>k468 hu p5 a1 p3)
   let p9:=fun hu=>k102 hu p8
   k5 p2 p7 p9
  have k556:c 11 ≠ 1 → c 17 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k525 hu
   let p1:=nn (fun hu=>k44 hu a2 p0)
   let p2:=fun hu=>k282 p1 hu
   let p3:=fun hu=>k554 hu a0 a2
   let p4:=fun hu=>k555 hu p3 a0
   let p5:=nn (fun hu=>k59 p2 hu p4)
   let p6:=fun hu=>k121 hu p1
   let p7:=nn (fun hu=>k523 hu)
   let p8:=fun hu=>k464 hu p3 p7
   let p9:=fun hu=>k535 p6 hu p8
   let p10:=fun hu=>k537 hu p9
   k484 p5 p10 a1 p8
  have k557:c 11 = 1 → c 45 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=fun hu=>k418 hu
   let p2:=nn (fun hu=>k78 hu p0 p1)
   let p3:=fun hu=>k296 hu p2
   let p4:=fun hu=>k552 hu
   let p5:=fun hu=>k182 a0 hu
   let p6:=nn (fun hu=>k66 a1 p5 hu)
   let p7:=fun hu=>k295 hu p6
   k47 p3 p4 p7
  have k558:c 31 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k525 hu
   let p1:=nn (fun hu=>k44 hu a0 p0)
   let p2:=fun hu=>k285 p1 hu
   let p3:=fun hu=>k557 hu p2
   let p4:=fun hu=>k554 hu p3 a0
   let p5:=fun hu=>k121 hu p1
   let p6:=nn (fun hu=>k523 hu)
   let p7:=nn (fun hu=>k472 p4 p5 p6 hu)
   let p8:=fun hu=>k363 hu
   let p9:=nn (fun hu=>k556 p3 hu a0)
   let p10:=fun hu=>k222 p9 hu
   let p11:=nn (fun hu=>k38 p8 p10 hu)
   let p12:=fun hu=>k464 hu p4 p6
   let p13:=fun hu=>k535 p5 hu p12
   k504 p7 p11 p13
  have k559:c 45 = 1 → False :=fun a0=>
   let p0:=fun hu=>k286 hu a0
   k558 p0
  have k560:c 33 = 0 → c 11 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k558 hu)
   let p1:=fun hu=>k293 a0 hu
   let p2:=nn (fun hu=>k427 p0 p1 a1 hu)
   let p3:=fun hu=>k296 a0 hu
   let p4:=fun hu=>k418 hu
   let p5:=nn (fun hu=>k78 p3 hu p4)
   let p6:=fun hu=>k137 hu p5
   k555 p2 p6 a1
  have k561:c 15 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k551 hu)
   let p1:=fun hu=>k524 hu
   let p2:=fun hu=>k559 hu
   let p3:=nn (fun hu=>k449 a0 p1 p2 a1 hu)
   let p4:=fun hu=>k202 hu p3
   let p5:=nn (fun hu=>k430 p0 p4 a1 hu)
   let p6:=fun hu=>k363 hu
   let p7:=fun hu=>k247 p3 hu
   let p8:=nn (fun hu=>k38 p6 p7 hu)
   k246 p5 p8
  have k562:c 33 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k561 hu a0)
   let p1:=fun hu=>k552 hu
   let p2:=nn (fun hu=>k47 a0 p1 hu)
   k209 p0 p2
  have k563:c 53 = 0 → False :=fun a0=>
   let p0:=fun hu=>k296 hu a0
   k562 p0
  have k564:c 11 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k560 hu a0
   k562 p0
  have k565:False :=
   let p0:=nn (fun hu=>k564 hu)
   let p1:=fun hu=>k563 hu
   let p2:=fun hu=>k418 hu
   let p3:=nn (fun hu=>k78 p1 hu p2)
   k185 p0 p3
  exact k565
