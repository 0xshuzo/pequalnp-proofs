import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27584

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

end PEqualNP.Outside.L_lib_27584

open PEqualNP.Outside.L_lib_27584 in
theorem PEqualNP.Outside.L_lib_27584 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 16), (0, 26), (1, 10), (1, 19), (1, 34), (1, 43), (2, 16), (2, 22), (2, 26), (2, 37), (3, 5), (3, 23), (3, 35), (3, 45), (4, 9), (4, 30), (4, 42), (5, 7), (5, 32), (5, 38), (6, 8), (6, 18), (6, 26), (7, 12), (7, 28), (7, 36), (7, 45), (8, 13), (8, 17), (8, 25), (9, 22), (9, 26), (10, 26), (10, 29), (11, 18), (11, 26), (11, 46), (12, 26), (12, 46), (13, 21), (13, 39), (13, 41), (14, 20), (14, 21), (14, 31), (14, 47), (15, 20), (15, 23), (15, 31), (15, 35), (16, 24), (16, 39), (16, 42), (17, 18), (17, 39), (17, 42), (18, 33), (18, 40), (19, 26), (19, 41), (20, 26), (21, 27), (21, 43), (22, 30), (22, 38), (23, 32), (23, 34), (24, 26), (24, 27), (25, 26), (25, 41), (26, 35), (26, 40), (26, 45), (26, 47), (27, 28), (27, 39), (27, 47), (28, 30), (29, 32), (29, 34), (29, 40), (30, 33), (30, 36), (31, 34), (31, 43), (31, 44), (32, 37), (33, 42), (33, 46), (35, 46), (36, 38), (36, 46), (37, 38), (37, 40), (38, 44), (41, 43)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 2) (col0 26) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 16), (0, 26), (1, 10), (1, 19), (1, 34), (1, 43), (2, 16), (2, 22), (2, 26), (2, 37), (3, 5), (3, 23), (3, 35), (3, 45), (4, 9), (4, 30), (4, 42), (5, 7), (5, 32), (5, 38), (6, 8), (6, 18), (6, 26), (7, 12), (7, 28), (7, 36), (7, 45), (8, 13), (8, 17), (8, 25), (9, 22), (9, 26), (10, 26), (10, 29), (11, 18), (11, 26), (11, 46), (12, 26), (12, 46), (13, 21), (13, 39), (13, 41), (14, 20), (14, 21), (14, 31), (14, 47), (15, 20), (15, 23), (15, 31), (15, 35), (16, 24), (16, 39), (16, 42), (17, 18), (17, 39), (17, 42), (18, 33), (18, 40), (19, 26), (19, 41), (20, 26), (21, 27), (21, 43), (22, 30), (22, 38), (23, 32), (23, 34), (24, 26), (24, 27), (25, 26), (25, 41), (26, 35), (26, 40), (26, 45), (26, 47), (27, 28), (27, 39), (27, 47), (28, 30), (29, 32), (29, 34), (29, 40), (30, 33), (30, 36), (31, 34), (31, 43), (31, 44), (32, 37), (33, 42), (33, 46), (35, 46), (36, 38), (36, 46), (37, 38), (37, 40), (38, 44), (41, 43)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 2) (col0 26) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 2 = 0 := perm_left (col0 2) (col0 26)
  have cv0 : c 26 = 1 := perm_right (col0 2) (col0 26) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨e7, h⟩ := peel h
  have ⟨e8, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e97 := (peel h).1
  have k0 : c 2 ≠ 0 → False := fun h => h cu0
  have k1 : c 26 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k5 : c 3 = 0 → c 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k9 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k12 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k13 : c 8 = 0 → c 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k14 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k15 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k18 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k19 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k20 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k21 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k22 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k23 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k24 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k25 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k26 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k27 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k28 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k29 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k30 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k31 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k32 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k33 : c 23 = 0 → c 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k35 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k36 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k37 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k38 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k39 : c 29 = 0 → c 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k40 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k41 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k42 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k43 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k44 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k45 : c 32 = 1 → c 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k46 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k47 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k49 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k50 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k51 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k52 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k53 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k54 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k55 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k56 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k57 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k58 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k59 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k60 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k61 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k62 : c 0 = 0 → c 4 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k63 : c 0 = 2 → c 16 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k64 : c 0 = 1 → c 26 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k65 : c 1 = 0 → c 10 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k66 : c 1 = 2 → c 10 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k67 : c 1 = 0 → c 19 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k68 : c 1 = 2 → c 19 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k69 : c 1 = 0 → c 34 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k70 : c 1 = 1 → c 34 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k71 : c 1 = 2 → c 34 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k72 : c 1 = 0 → c 43 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k73 : c 1 = 1 → c 43 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k74 : c 1 = 2 → c 43 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k75 : c 2 = 0 → c 16 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k76 : c 2 = 0 → c 22 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k77 : c 2 = 0 → c 37 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k78 : c 3 = 0 → c 5 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k79 : c 3 = 1 → c 5 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k80 : c 3 = 2 → c 5 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k81 : c 3 = 0 → c 23 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k82 : c 3 = 1 → c 23 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k83 : c 3 = 2 → c 23 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k84 : c 3 = 0 → c 35 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k85 : c 3 = 2 → c 35 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k86 : c 3 = 0 → c 45 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k87 : c 3 = 2 → c 45 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k88 : c 4 = 0 → c 9 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k89 : c 4 = 1 → c 30 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k90 : c 4 = 2 → c 30 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k91 : c 4 = 1 → c 42 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k92 : c 4 = 2 → c 42 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k93 : c 5 = 0 → c 7 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k94 : c 5 = 1 → c 7 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k95 : c 5 = 2 → c 7 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k96 : c 5 = 0 → c 32 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k97 : c 5 = 1 → c 32 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k98 : c 5 = 2 → c 32 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k99 : c 5 = 0 → c 38 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k100 : c 5 = 1 → c 38 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k101 : c 5 = 2 → c 38 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k102 : c 6 = 0 → c 8 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k103 : c 6 = 2 → c 8 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k104 : c 6 = 0 → c 18 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k105 : c 6 = 2 → c 18 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k106 : c 6 = 1 → c 26 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k107 : c 7 = 0 → c 12 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k108 : c 7 = 2 → c 12 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k109 : c 7 = 0 → c 28 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k110 : c 7 = 2 → c 28 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k111 : c 7 = 0 → c 36 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k112 : c 7 = 1 → c 36 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k113 : c 7 = 2 → c 36 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k114 : c 7 = 0 → c 45 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k115 : c 7 = 2 → c 45 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k116 : c 8 = 0 → c 13 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k117 : c 8 = 1 → c 13 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k118 : c 8 = 2 → c 13 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k119 : c 8 = 0 → c 17 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k120 : c 8 = 1 → c 17 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k121 : c 8 = 2 → c 17 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k122 : c 8 = 0 → c 25 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k123 : c 8 = 2 → c 25 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k124 : c 9 = 2 → c 22 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k125 : c 9 = 1 → c 26 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k126 : c 10 = 1 → c 26 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k127 : c 10 = 0 → c 29 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k128 : c 10 = 2 → c 29 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k129 : c 11 = 0 → c 18 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k130 : c 11 = 2 → c 18 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k131 : c 11 = 1 → c 26 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k132 : c 11 = 0 → c 46 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k133 : c 11 = 2 → c 46 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k134 : c 12 = 1 → c 26 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k135 : c 12 = 0 → c 46 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k136 : c 12 = 2 → c 46 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k137 : c 13 = 0 → c 21 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k138 : c 13 = 1 → c 21 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k139 : c 13 = 2 → c 21 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k140 : c 13 = 0 → c 39 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k141 : c 13 = 1 → c 39 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k142 : c 13 = 2 → c 39 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k143 : c 13 = 0 → c 41 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k144 : c 13 = 1 → c 41 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k145 : c 13 = 2 → c 41 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k146 : c 14 = 0 → c 20 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k147 : c 14 = 2 → c 20 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k148 : c 14 = 0 → c 21 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k149 : c 14 = 1 → c 21 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k150 : c 14 = 2 → c 21 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k151 : c 14 = 0 → c 31 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k152 : c 14 = 1 → c 31 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k153 : c 14 = 2 → c 31 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k154 : c 14 = 0 → c 47 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k155 : c 14 = 2 → c 47 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k156 : c 15 = 0 → c 20 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k157 : c 15 = 2 → c 20 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k158 : c 15 = 0 → c 23 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k159 : c 15 = 1 → c 23 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k160 : c 15 = 2 → c 23 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k161 : c 15 = 0 → c 31 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k162 : c 15 = 1 → c 31 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k163 : c 15 = 2 → c 31 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k164 : c 15 = 0 → c 35 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k165 : c 15 = 2 → c 35 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k166 : c 16 = 2 → c 24 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k167 : c 16 = 1 → c 39 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k168 : c 16 = 2 → c 39 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k169 : c 16 = 1 → c 42 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k170 : c 16 = 2 → c 42 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k171 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k172 : c 17 = 1 → c 18 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k173 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k174 : c 17 = 0 → c 39 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k175 : c 17 = 1 → c 39 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k176 : c 17 = 2 → c 39 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k177 : c 17 = 0 → c 42 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k178 : c 17 = 1 → c 42 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k179 : c 17 = 2 → c 42 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k180 : c 18 = 0 → c 33 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k181 : c 18 = 1 → c 33 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k182 : c 18 = 2 → c 33 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k183 : c 18 = 0 → c 40 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k184 : c 19 = 1 → c 26 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k185 : c 19 = 0 → c 41 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k186 : c 19 = 2 → c 41 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k187 : c 20 = 1 → c 26 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k188 : c 21 = 0 → c 27 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k189 : c 21 = 1 → c 27 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k190 : c 21 = 2 → c 27 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k191 : c 21 = 0 → c 43 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k192 : c 21 = 1 → c 43 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k193 : c 21 = 2 → c 43 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k194 : c 22 = 1 → c 30 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k195 : c 22 = 2 → c 30 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k196 : c 22 = 1 → c 38 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k197 : c 22 = 2 → c 38 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k198 : c 23 = 0 → c 32 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k199 : c 23 = 1 → c 32 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k200 : c 23 = 2 → c 32 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k201 : c 23 = 0 → c 34 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k202 : c 23 = 1 → c 34 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k203 : c 23 = 2 → c 34 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k204 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k205 : c 24 = 0 → c 27 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k206 : c 25 = 1 → c 26 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k207 : c 25 = 0 → c 41 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k208 : c 25 = 2 → c 41 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k209 : c 26 = 1 → c 35 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k210 : c 26 = 1 → c 40 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k211 : c 26 = 1 → c 45 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k212 : c 26 = 1 → c 47 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k213 : c 27 = 0 → c 28 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k214 : c 27 = 1 → c 28 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k215 : c 27 = 2 → c 28 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k216 : c 27 = 0 → c 39 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k217 : c 27 = 1 → c 39 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k218 : c 27 = 2 → c 39 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k219 : c 27 = 0 → c 47 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k220 : c 27 = 2 → c 47 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k221 : c 28 = 0 → c 30 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k222 : c 28 = 1 → c 30 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k223 : c 28 = 2 → c 30 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k224 : c 29 = 0 → c 32 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k225 : c 29 = 1 → c 32 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k226 : c 29 = 2 → c 32 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k227 : c 29 = 0 → c 34 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k228 : c 29 = 1 → c 34 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k229 : c 29 = 2 → c 34 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k230 : c 29 = 0 → c 40 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k231 : c 29 = 2 → c 40 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k232 : c 30 = 0 → c 33 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k233 : c 30 = 1 → c 33 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k234 : c 30 = 2 → c 33 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k235 : c 30 = 0 → c 36 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k236 : c 30 = 1 → c 36 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k237 : c 30 = 2 → c 36 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k238 : c 31 = 0 → c 34 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k239 : c 31 = 1 → c 34 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k240 : c 31 = 2 → c 34 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k241 : c 31 = 0 → c 43 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k242 : c 31 = 1 → c 43 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k243 : c 31 = 2 → c 43 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k244 : c 31 = 0 → c 44 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k245 : c 31 = 2 → c 44 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k246 : c 32 = 1 → c 37 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k247 : c 32 = 2 → c 37 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k248 : c 33 = 0 → c 42 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k249 : c 33 = 1 → c 42 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k250 : c 33 = 2 → c 42 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k251 : c 33 = 0 → c 46 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k252 : c 33 = 1 → c 46 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k253 : c 33 = 2 → c 46 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k254 : c 35 = 0 → c 46 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k255 : c 35 = 2 → c 46 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k256 : c 36 = 0 → c 38 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k257 : c 36 = 1 → c 38 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k258 : c 36 = 2 → c 38 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k259 : c 36 = 0 → c 46 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k260 : c 36 = 1 → c 46 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k261 : c 36 = 2 → c 46 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k262 : c 37 = 1 → c 38 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k263 : c 37 = 2 → c 38 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k264 : c 37 = 2 → c 40 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k265 : c 38 = 1 → c 44 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k266 : c 38 = 2 → c 44 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k267 : c 41 = 0 → c 43 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k268 : c 41 = 1 → c 43 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k269 : c 41 = 2 → c 43 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k270:c 0 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k64 a0 p0
  have k271:c 16 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k75 p0 a0
  have k272:c 22 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k76 p0 a0
  have k273:c 37 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k77 p0 a0
  have k274:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k106 a0 p0
  have k275:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k125 a0 p0
  have k276:c 10 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k126 a0 p0
  have k277:c 11 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k131 a0 p0
  have k278:c 12 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k134 a0 p0
  have k279:c 19 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k184 a0 p0
  have k280:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k187 a0 p0
  have k281:c 24 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k204 a0 p0
  have k282:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k206 a0 p0
  have k283:c 35 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k209 p0 a0
  have k284:c 40 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k210 p0 a0
  have k285:c 45 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k211 p0 a0
  have k286:c 47 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k212 p0 a0
  have k287:c 34 = 2 → c 37 = 2 → c 23 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k264 a1 hu
   let p2:=nn (fun hu=>k54 hu p0 p1)
   let p3:=fun hu=>k230 hu p2
   let p4:=fun hu=>k229 hu a0
   let p5:=nn (fun hu=>k38 p3 hu p4)
   let p6:=fun hu=>k203 hu a0
   let p7:=nn (fun hu=>k32 hu a2 p6)
   let p8:=fun hu=>k198 p7 hu
   let p9:=fun hu=>k247 hu a1
   let p10:=nn (fun hu=>k44 p8 hu p9)
   k225 p5 p10
  have k288:c 43 = 2 → c 34 ≠ 2 → c 21 ≠ 1 → c 29 ≠ 0 → c 31 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k193 hu a0
   let p1:=nn (fun hu=>k30 hu a2 p0)
   let p2:=fun hu=>k148 hu p1
   let p3:=nn (fun hu=>k19 p2 hu a5)
   let p4:=fun hu=>k152 p3 hu
   let p5:=nn (fun hu=>k42 hu p4 a4)
   let p6:=fun hu=>k238 p5 hu
   let p7:=nn (fun hu=>k48 p6 hu a1)
   let p8:=fun hu=>k70 hu p7
   let p9:=fun hu=>k74 hu a0
   let p10:=nn (fun hu=>k3 hu p8 p9)
   let p11:=fun hu=>k65 p10 hu
   let p12:=fun hu=>k276 hu
   let p13:=fun hu=>k228 hu p7
   let p14:=nn (fun hu=>k38 a3 p13 hu)
   let p15:=fun hu=>k128 hu p14
   k15 p11 p12 p15
  have k289:c 41 = 2 → c 8 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k208 hu a0
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k122 hu p2
   let p4:=fun hu=>k145 hu a0
   let p5:=nn (fun hu=>k18 a2 hu p4)
   let p6:=fun hu=>k117 hu p5
   k12 p3 p6 a1
  have k290:c 41 = 0 → c 1 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=nn (fun hu=>k57 p0 hu a2)
   let p2:=fun hu=>k73 hu p1
   let p3:=fun hu=>k185 hu a0
   let p4:=fun hu=>k279 hu
   let p5:=nn (fun hu=>k28 p3 p4 hu)
   let p6:=fun hu=>k68 hu p5
   k3 a1 p2 p6
  have k291:c 41 = 1 → c 43 ≠ 2 → c 13 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=nn (fun hu=>k57 hu p0 a1)
   let p2:=fun hu=>k191 hu p1
   let p3:=fun hu=>k144 hu a0
   let p4:=nn (fun hu=>k18 a2 p3 hu)
   let p5:=fun hu=>k139 p4 hu
   k30 p2 a3 p5
  have k292:c 1 = 0 → c 29 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k69 a0 hu
   let p1:=nn (fun hu=>k48 p0 hu a2)
   let p2:=fun hu=>k228 hu p1
   let p3:=fun hu=>k65 a0 hu
   let p4:=fun hu=>k276 hu
   let p5:=nn (fun hu=>k15 p3 p4 hu)
   let p6:=fun hu=>k128 p5 hu
   k38 a1 p2 p6
  have k293:c 1 ≠ 0 → c 34 ≠ 2 → c 41 = 0 → c 23 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k185 hu a2
   let p1:=fun hu=>k279 hu
   let p2:=nn (fun hu=>k28 p0 p1 hu)
   let p3:=fun hu=>k68 hu p2
   let p4:=nn (fun hu=>k3 a0 hu p3)
   let p5:=fun hu=>k70 p4 hu
   let p6:=nn (fun hu=>k48 hu p5 a1)
   let p7:=fun hu=>k238 hu p6
   let p8:=nn (fun hu=>k290 a2 a0 hu)
   let p9:=fun hu=>k243 hu p8
   let p10:=nn (fun hu=>k42 p7 hu p9)
   let p11:=fun hu=>k162 hu p10
   let p12:=fun hu=>k201 hu p6
   let p13:=nn (fun hu=>k32 p12 a3 hu)
   let p14:=fun hu=>k160 hu p13
   k20 a4 p11 p14
  have k294:c 39 = 2 → c 17 ≠ 1 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k176 hu a0
   let p1:=nn (fun hu=>k24 hu a1 p0)
   let p2:=fun hu=>k119 hu p1
   let p3:=fun hu=>k143 hu a2
   let p4:=fun hu=>k142 hu a0
   let p5:=nn (fun hu=>k18 p3 hu p4)
   let p6:=fun hu=>k117 hu p5
   let p7:=fun hu=>k207 hu a2
   let p8:=fun hu=>k282 hu
   let p9:=nn (fun hu=>k35 p7 p8 hu)
   let p10:=fun hu=>k123 hu p9
   k12 p2 p6 p10
  have k295:c 42 = 1 → c 4 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k91 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a1)
   let p2:=fun hu=>k62 hu p1
   let p3:=fun hu=>k270 hu
   let p4:=fun hu=>k271 hu
   let p5:=fun hu=>k169 hu a0
   let p6:=nn (fun hu=>k23 p4 p5 hu)
   let p7:=fun hu=>k63 hu p6
   k2 p2 p3 p7
  have k296:c 18 = 2 → c 17 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k274 hu
   let p1:=fun hu=>k105 hu a0
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k102 p2 hu
   let p4:=fun hu=>k173 hu a0
   let p5:=nn (fun hu=>k24 a1 hu p4)
   let p6:=fun hu=>k120 hu p5
   k12 p3 p6 a2
  have k297:c 17 ≠ 0 → c 42 ≠ 1 → c 8 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k277 hu
   let p1:=fun hu=>k133 hu a3
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k129 p2 hu
   let p4:=fun hu=>k296 hu a0 a2
   let p5:=nn (fun hu=>k26 p3 hu p4)
   let p6:=fun hu=>k181 p5 hu
   let p7:=fun hu=>k253 hu a3
   let p8:=nn (fun hu=>k46 hu p6 p7)
   let p9:=fun hu=>k248 p8 hu
   let p10:=fun hu=>k172 hu p5
   let p11:=nn (fun hu=>k24 a0 p10 hu)
   let p12:=fun hu=>k179 p11 hu
   k56 p9 a1 p12
  have k298:c 31 = 1 → c 15 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k152 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a2)
   let p2:=fun hu=>k146 p1 hu
   let p3:=fun hu=>k280 hu
   let p4:=fun hu=>k162 hu a0
   let p5:=nn (fun hu=>k20 a1 p4 hu)
   let p6:=fun hu=>k157 p5 hu
   k29 p2 p3 p6
  have k299:c 30 = 2 → c 21 ≠ 0 → c 43 ≠ 1 → c 38 ≠ 0 → c 28 ≠ 1 → c 23 ≠ 1 → c 5 ≠ 1 → c 31 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k272 hu
   let p1:=fun hu=>k195 hu a0
   let p2:=nn (fun hu=>k31 p0 hu p1)
   let p3:=fun hu=>k196 p2 hu
   let p4:=nn (fun hu=>k52 a3 p3 hu)
   let p5:=fun hu=>k101 hu p4
   let p6:=nn (fun hu=>k7 hu a6 p5)
   let p7:=fun hu=>k96 p6 hu
   let p8:=fun hu=>k273 hu
   let p9:=fun hu=>k263 hu p4
   let p10:=nn (fun hu=>k51 p8 hu p9)
   let p11:=fun hu=>k246 hu p10
   let p12:=nn (fun hu=>k44 p7 p11 hu)
   let p13:=fun hu=>k200 hu p12
   let p14:=nn (fun hu=>k32 hu a5 p13)
   let p15:=fun hu=>k201 p14 hu
   let p16:=fun hu=>k223 hu a0
   let p17:=nn (fun hu=>k37 hu a4 p16)
   let p18:=fun hu=>k213 hu p17
   let p19:=nn (fun hu=>k36 p18 hu a8)
   let p20:=fun hu=>k189 hu p19
   let p21:=nn (fun hu=>k30 a1 p20 hu)
   let p22:=fun hu=>k193 p21 hu
   let p23:=nn (fun hu=>k57 hu a2 p22)
   let p24:=fun hu=>k241 hu p23
   let p25:=nn (fun hu=>k42 p24 a7 hu)
   let p26:=fun hu=>k240 p25 hu
   let p27:=nn (fun hu=>k48 p15 hu p26)
   let p28:=fun hu=>k228 hu p27
   let p29:=fun hu=>k226 hu p12
   let p30:=nn (fun hu=>k38 hu p28 p29)
   let p31:=fun hu=>k127 hu p30
   let p32:=fun hu=>k276 hu
   let p33:=fun hu=>k72 hu p23
   let p34:=fun hu=>k70 hu p27
   let p35:=nn (fun hu=>k3 p33 p34 hu)
   let p36:=fun hu=>k66 p35 hu
   k15 p31 p32 p36
  have k300:c 42 = 2 → c 39 ≠ 0 → c 41 = 1 → c 38 ≠ 0 → c 30 ≠ 0 → c 28 ≠ 1 → c 23 ≠ 1 → c 5 ≠ 1 → c 31 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k144 hu a2
   let p1:=fun hu=>k271 hu
   let p2:=fun hu=>k170 hu a0
   let p3:=nn (fun hu=>k23 p1 hu p2)
   let p4:=fun hu=>k167 p3 hu
   let p5:=nn (fun hu=>k53 a1 p4 hu)
   let p6:=fun hu=>k142 hu p5
   let p7:=nn (fun hu=>k18 hu p0 p6)
   let p8:=fun hu=>k137 p7 hu
   let p9:=fun hu=>k268 a2 hu
   let p10:=fun hu=>k299 hu p8 p9 a3 a5 a6 a7 a8 a9
   let p11:=nn (fun hu=>k40 a4 hu p10)
   let p12:=fun hu=>k89 hu p11
   let p13:=fun hu=>k92 hu a0
   let p14:=nn (fun hu=>k6 hu p12 p13)
   let p15:=fun hu=>k88 p14 hu
   let p16:=fun hu=>k275 hu
   let p17:=fun hu=>k272 hu
   let p18:=fun hu=>k194 hu p11
   let p19:=nn (fun hu=>k31 p17 p18 hu)
   let p20:=fun hu=>k124 hu p19
   k14 p15 p16 p20
  have k301:c 16 = 2 → c 39 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k166 a0 hu
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k205 p2 hu
   let p4:=fun hu=>k168 a0 hu
   let p5:=nn (fun hu=>k53 a1 hu p4)
   let p6:=fun hu=>k217 hu p5
   k36 p3 p6 a2
  have k302:c 39 ≠ 0 → c 41 = 1 → c 38 ≠ 0 → c 30 ≠ 0 → c 28 ≠ 1 → c 23 ≠ 1 → c 5 ≠ 1 → c 31 ≠ 1 → c 33 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k271 hu
   let p1:=fun hu=>k301 hu a0 a9
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k169 p2 hu
   let p4:=fun hu=>k300 hu a0 a1 a2 a3 a4 a5 a6 a7 a9
   let p5:=nn (fun hu=>k56 hu p3 p4)
   let p6:=fun hu=>k248 hu p5
   let p7:=nn (fun hu=>k46 p6 hu a8)
   let p8:=fun hu=>k233 hu p7
   let p9:=fun hu=>k144 hu a1
   let p10:=fun hu=>k167 p2 hu
   let p11:=nn (fun hu=>k53 a0 p10 hu)
   let p12:=fun hu=>k142 hu p11
   let p13:=nn (fun hu=>k18 hu p9 p12)
   let p14:=fun hu=>k137 p13 hu
   let p15:=fun hu=>k268 a1 hu
   let p16:=fun hu=>k299 hu p14 p15 a2 a4 a5 a6 a7 a9
   k40 a3 p8 p16
  have k303:c 41 = 1 → c 44 ≠ 2 → c 38 ≠ 0 → c 30 ≠ 0 → c 28 ≠ 1 → c 23 ≠ 1 → c 5 ≠ 1 → c 31 ≠ 1 → c 46 = 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k272 hu
   let p1:=fun hu=>k253 hu a8
   let p2:=nn (fun hu=>k302 hu a0 a2 a3 a4 a5 a6 a7 p1 a9)
   let p3:=fun hu=>k174 hu p2
   let p4:=fun hu=>k140 hu p2
   let p5:=fun hu=>k144 hu a0
   let p6:=nn (fun hu=>k18 p4 p5 hu)
   let p7:=fun hu=>k118 hu p6
   let p8:=nn (fun hu=>k297 p3 hu p7 a8)
   let p9:=nn (fun hu=>k295 p8 hu)
   let p10:=fun hu=>k90 p9 hu
   let p11:=nn (fun hu=>k40 a3 hu p10)
   let p12:=fun hu=>k194 hu p11
   let p13:=nn (fun hu=>k31 p0 p12 hu)
   let p14:=fun hu=>k216 hu p2
   let p15:=nn (fun hu=>k36 p14 hu a9)
   let p16:=fun hu=>k189 hu p15
   let p17:=nn (fun hu=>k291 a0 hu p4 p16)
   let p18:=fun hu=>k243 hu p17
   let p19:=nn (fun hu=>k42 hu a7 p18)
   let p20:=fun hu=>k244 p19 hu
   let p21:=nn (fun hu=>k58 p20 hu a1)
   let p22:=fun hu=>k265 hu p21
   let p23:=nn (fun hu=>k52 a2 p22 hu)
   k197 p13 p23
  have k304:c 30 = 1 → c 42 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k275 hu
   let p1:=fun hu=>k272 hu
   let p2:=fun hu=>k194 hu a0
   let p3:=nn (fun hu=>k31 p1 p2 hu)
   let p4:=fun hu=>k124 hu p3
   let p5:=nn (fun hu=>k14 hu p0 p4)
   let p6:=fun hu=>k88 hu p5
   let p7:=fun hu=>k89 hu a0
   let p8:=fun hu=>k233 a0 hu
   let p9:=nn (fun hu=>k46 hu p8 a2)
   let p10:=fun hu=>k248 p9 hu
   let p11:=nn (fun hu=>k56 p10 a1 hu)
   let p12:=fun hu=>k92 hu p11
   k6 p6 p7 p12
  have k305:c 34 = 2 → c 41 = 2 → c 31 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k186 hu a1
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k67 hu p2
   let p4:=fun hu=>k71 hu a0
   let p5:=nn (fun hu=>k3 p3 hu p4)
   let p6:=fun hu=>k240 hu a0
   let p7:=nn (fun hu=>k42 hu a2 p6)
   let p8:=fun hu=>k241 p7 hu
   let p9:=fun hu=>k269 a1 hu
   let p10:=nn (fun hu=>k57 p8 hu p9)
   k73 p5 p10
  have k306:c 31 = 0 → c 34 ≠ 2 → c 1 ≠ 0 → c 44 ≠ 2 → c 38 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k276 hu
   let p1:=fun hu=>k238 a0 hu
   let p2:=nn (fun hu=>k48 p1 hu a1)
   let p3:=fun hu=>k70 hu p2
   let p4:=nn (fun hu=>k3 a2 p3 hu)
   let p5:=fun hu=>k66 p4 hu
   let p6:=nn (fun hu=>k15 hu p0 p5)
   let p7:=fun hu=>k127 p6 hu
   let p8:=fun hu=>k228 hu p2
   let p9:=nn (fun hu=>k38 p7 p8 hu)
   let p10:=fun hu=>k244 a0 hu
   let p11:=nn (fun hu=>k58 p10 hu a3)
   let p12:=fun hu=>k265 hu p11
   let p13:=nn (fun hu=>k52 a4 p12 hu)
   let p14:=fun hu=>k101 hu p13
   let p15:=nn (fun hu=>k7 hu a5 p14)
   let p16:=fun hu=>k96 p15 hu
   let p17:=fun hu=>k273 hu
   let p18:=fun hu=>k263 hu p13
   let p19:=nn (fun hu=>k51 p17 hu p18)
   let p20:=fun hu=>k246 hu p19
   let p21:=nn (fun hu=>k44 p16 p20 hu)
   k226 p9 p21
  have k307:c 38 = 2 → c 32 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k101 hu a0
   let p1:=nn (fun hu=>k7 hu a2 p0)
   let p2:=fun hu=>k96 p1 hu
   let p3:=fun hu=>k273 hu
   let p4:=fun hu=>k263 hu a0
   let p5:=nn (fun hu=>k51 p3 hu p4)
   let p6:=fun hu=>k246 hu p5
   k44 p2 p6 a1
  have k308:c 42 = 1 → c 41 = 2 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k271 hu
   let p1:=fun hu=>k169 hu a0
   let p2:=nn (fun hu=>k23 p0 p1 hu)
   let p3:=nn (fun hu=>k301 p2 hu a2)
   let p4:=fun hu=>k140 hu p3
   let p5:=nn (fun hu=>k289 a1 hu p4)
   let p6:=fun hu=>k174 hu p3
   let p7:=fun hu=>k178 hu a0
   let p8:=nn (fun hu=>k24 p6 p7 hu)
   k121 p5 p8
  have k309:c 32 = 2 → c 23 ≠ 1 → c 1 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k32 hu a1 p0)
   let p2:=fun hu=>k201 p1 hu
   let p3:=nn (fun hu=>k48 p2 hu a3)
   let p4:=fun hu=>k228 hu p3
   let p5:=fun hu=>k226 hu a0
   let p6:=nn (fun hu=>k38 hu p4 p5)
   let p7:=fun hu=>k127 hu p6
   let p8:=fun hu=>k276 hu
   let p9:=fun hu=>k70 hu p3
   let p10:=nn (fun hu=>k3 a2 p9 hu)
   let p11:=fun hu=>k66 p10 hu
   k15 p7 p8 p11
  have k310:c 34 = 1 → c 29 ≠ 2 → c 1 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k228 hu a0
   let p1:=nn (fun hu=>k38 hu p0 a1)
   let p2:=fun hu=>k127 hu p1
   let p3:=fun hu=>k276 hu
   let p4:=fun hu=>k70 hu a0
   let p5:=nn (fun hu=>k3 a2 p4 hu)
   let p6:=fun hu=>k66 p5 hu
   k15 p2 p3 p6
  have k311:c 36 = 0 → c 38 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k272 hu
   let p1:=fun hu=>k256 a0 hu
   let p2:=nn (fun hu=>k52 p1 hu a1)
   let p3:=fun hu=>k196 hu p2
   let p4:=fun hu=>k235 hu a0
   let p5:=nn (fun hu=>k40 p4 a2 hu)
   let p6:=fun hu=>k195 hu p5
   k31 p0 p3 p6
  have k312:c 3 = 1 → c 1 ≠ 0 → c 30 ≠ 1 → c 34 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k82 a0 hu
   let p1:=fun hu=>k309 hu p0 a1 a3
   let p2:=fun hu=>k79 a0 hu
   let p3:=fun hu=>k307 hu p1 p2
   let p4:=fun hu=>k311 hu p3 a2
   let p5:=fun hu=>k261 hu a4
   let p6:=nn (fun hu=>k50 p4 hu p5)
   let p7:=fun hu=>k257 p6 hu
   let p8:=nn (fun hu=>k52 hu p7 p3)
   let p9:=fun hu=>k99 hu p8
   let p10:=fun hu=>k278 hu
   let p11:=fun hu=>k136 hu a4
   let p12:=nn (fun hu=>k17 hu p10 p11)
   let p13:=fun hu=>k107 hu p12
   let p14:=fun hu=>k112 hu p6
   let p15:=nn (fun hu=>k11 p13 p14 hu)
   let p16:=fun hu=>k95 hu p15
   k7 p9 p2 p16
  have k313:c 38 ≠ 2 → c 38 ≠ 0 → c 30 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a0 a2
   let p1:=nn (fun hu=>k52 a1 hu a0)
   let p2:=fun hu=>k257 hu p1
   k50 p0 p2 a3
  have k314:c 5 ≠ 1 → c 5 ≠ 2 → c 1 ≠ 0 → c 30 ≠ 1 → c 34 ≠ 2 → c 31 ≠ 1 → c 15 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k7 hu a0 a1)
   let p1:=fun hu=>k99 p0 hu
   let p2:=nn (fun hu=>k313 hu p1 a3 a7)
   let p3:=nn (fun hu=>k307 p2 hu a0)
   let p4:=nn (fun hu=>k309 p3 hu a2 a4)
   let p5:=fun hu=>k159 hu p4
   let p6:=fun hu=>k266 p2 hu
   let p7:=fun hu=>k306 hu a4 a2 p6 p1 a0
   let p8:=nn (fun hu=>k42 p7 a5 hu)
   let p9:=fun hu=>k163 hu p8
   k20 a6 p5 p9
  have k315:c 32 = 2 → c 41 = 2 → c 31 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k186 hu a1
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k67 hu p2
   let p4:=fun hu=>k305 hu a1 a2
   let p5:=nn (fun hu=>k309 a0 hu p3 p4)
   let p6:=fun hu=>k159 hu p5
   let p7:=nn (fun hu=>k20 a3 p6 hu)
   let p8:=fun hu=>k226 hu a0
   let p9:=fun hu=>k310 hu p8 p3
   let p10:=nn (fun hu=>k48 hu p9 p4)
   let p11:=fun hu=>k238 hu p10
   let p12:=nn (fun hu=>k42 p11 a2 hu)
   k163 p7 p12
  have k316:c 41 = 2 → c 31 ≠ 1 → c 46 = 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k255 hu a2
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k84 hu p2
   let p4:=fun hu=>k279 hu
   let p5:=fun hu=>k186 hu a0
   let p6:=nn (fun hu=>k28 hu p4 p5)
   let p7:=fun hu=>k67 hu p6
   let p8:=fun hu=>k308 hu a0 a3
   let p9:=fun hu=>k253 hu a2
   let p10:=fun hu=>k304 hu p8 p9
   let p11:=fun hu=>k305 hu a0 a1
   let p12:=fun hu=>k312 hu p7 p10 p11 a2
   let p13:=nn (fun hu=>k4 p3 p12 hu)
   let p14:=fun hu=>k80 p13 hu
   let p15:=fun hu=>k164 hu p2
   let p16:=fun hu=>k261 hu a2
   let p17:=nn (fun hu=>k314 hu p14 p7 p10 p11 a1 p15 p16)
   let p18:=fun hu=>k97 p17 hu
   let p19:=fun hu=>k315 hu a0 a1 p15
   let p20:=nn (fun hu=>k44 hu p18 p19)
   let p21:=fun hu=>k198 hu p20
   let p22:=fun hu=>k83 p13 hu
   let p23:=nn (fun hu=>k32 p21 hu p22)
   let p24:=fun hu=>k202 p23 hu
   let p25:=nn (fun hu=>k48 hu p24 p11)
   let p26:=fun hu=>k238 hu p25
   let p27:=fun hu=>k159 hu p23
   let p28:=nn (fun hu=>k20 p15 p27 hu)
   let p29:=fun hu=>k163 p28 hu
   k42 p26 a1 p29
  have k317:c 23 = 1 → c 34 ≠ 2 → c 31 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k202 a0 hu
   let p1:=nn (fun hu=>k48 hu p0 a1)
   let p2:=fun hu=>k238 hu p1
   let p3:=fun hu=>k159 hu a0
   let p4:=nn (fun hu=>k20 a3 p3 hu)
   let p5:=fun hu=>k163 p4 hu
   k42 p2 a2 p5
  have k318:c 31 = 0 → c 43 ≠ 1 → c 34 ≠ 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=nn (fun hu=>k48 p0 hu a2)
   let p2:=fun hu=>k70 hu p1
   let p3:=fun hu=>k241 a0 hu
   let p4:=nn (fun hu=>k57 p3 a1 hu)
   let p5:=fun hu=>k74 hu p4
   k3 a3 p2 p5
  have k319:c 30 ≠ 1 → c 34 ≠ 2 → c 1 ≠ 0 → c 32 ≠ 2 → c 31 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k255 hu a5
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k164 hu p2
   let p4:=fun hu=>k317 hu a1 a4 p3
   let p5:=fun hu=>k84 hu p2
   let p6:=fun hu=>k312 hu a2 a0 a1 a5
   let p7:=nn (fun hu=>k4 p5 p6 hu)
   let p8:=fun hu=>k83 p7 hu
   let p9:=nn (fun hu=>k32 hu p4 p8)
   let p10:=fun hu=>k198 p9 hu
   let p11:=fun hu=>k80 p7 hu
   let p12:=fun hu=>k261 hu a5
   let p13:=nn (fun hu=>k314 hu p11 a2 a0 a1 a4 p3 p12)
   let p14:=fun hu=>k97 p13 hu
   k44 p10 p14 a3
  have k320:c 34 ≠ 2 → c 1 ≠ 0 → c 32 ≠ 2 → c 31 ≠ 1 → c 46 = 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k255 hu a4
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k164 hu p2
   let p4:=fun hu=>k317 hu a0 a3 p3
   let p5:=fun hu=>k293 a1 a0 hu p4 p3
   let p6:=fun hu=>k316 hu a3 a4 a5
   let p7:=nn (fun hu=>k55 p5 hu p6)
   let p8:=fun hu=>k268 p7 hu
   let p9:=fun hu=>k318 hu p8 a0 a1
   let p10:=nn (fun hu=>k42 p9 a3 hu)
   let p11:=nn (fun hu=>k319 hu a0 a1 a2 a3 a4)
   let p12:=fun hu=>k236 p11 hu
   let p13:=fun hu=>k261 hu a4
   let p14:=nn (fun hu=>k50 hu p12 p13)
   let p15:=fun hu=>k256 p14 hu
   let p16:=fun hu=>k41 hu p11
   let p17:=fun hu=>k222 hu p11
   let p18:=fun hu=>k272 hu
   let p19:=fun hu=>k194 hu p11
   let p20:=nn (fun hu=>k31 p18 p19 hu)
   let p21:=fun hu=>k197 p20 hu
   let p22:=nn (fun hu=>k52 p15 hu p21)
   let p23:=fun hu=>k100 hu p22
   let p24:=nn (fun hu=>k303 p7 hu p15 p16 p17 p4 p23 a3 a4 a5)
   k245 p10 p24
  have k321:c 23 ≠ 1 → c 34 = 2 → c 32 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k203 hu a1
   let p1:=nn (fun hu=>k32 hu a0 p0)
   let p2:=fun hu=>k198 p1 hu
   let p3:=fun hu=>k273 hu
   let p4:=fun hu=>k287 a1 hu a0
   let p5:=nn (fun hu=>k51 p3 hu p4)
   let p6:=fun hu=>k246 hu p5
   k44 p2 p6 a2
  have k322:c 30 = 1 → c 38 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=nn (fun hu=>k50 hu p0 a2)
   let p2:=fun hu=>k256 p1 hu
   let p3:=fun hu=>k272 hu
   let p4:=fun hu=>k194 hu a0
   let p5:=nn (fun hu=>k31 p3 p4 hu)
   let p6:=fun hu=>k197 p5 hu
   k52 p2 a1 p6
  have k323:c 13 = 2 → c 42 ≠ 1 → c 39 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 hu a0
   let p1:=nn (fun hu=>k297 hu a1 p0 a3)
   let p2:=fun hu=>k142 a0 hu
   let p3:=nn (fun hu=>k53 hu a2 p2)
   k174 p1 p3
  have k324:c 1 ≠ 0 → c 32 ≠ 2 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k255 hu a2
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k164 hu p2
   let p4:=fun hu=>k155 hu a3
   let p5:=fun hu=>k298 hu p3 p4
   let p6:=fun hu=>k220 hu a3
   let p7:=nn (fun hu=>k320 hu a0 a1 p5 a2 p6)
   let p8:=fun hu=>k240 hu p7
   let p9:=nn (fun hu=>k42 hu p5 p8)
   let p10:=fun hu=>k151 hu p9
   let p11:=nn (fun hu=>k19 p10 hu p4)
   let p12:=fun hu=>k149 p11 hu
   let p13:=fun hu=>k241 p9 hu
   let p14:=fun hu=>k71 hu p7
   let p15:=nn (fun hu=>k3 a0 hu p14)
   let p16:=fun hu=>k73 p15 hu
   let p17:=nn (fun hu=>k57 p13 p16 hu)
   let p18:=fun hu=>k193 hu p17
   let p19:=nn (fun hu=>k30 hu p12 p18)
   let p20:=fun hu=>k137 hu p19
   let p21:=fun hu=>k188 p19 hu
   let p22:=nn (fun hu=>k36 p21 hu p6)
   let p23:=fun hu=>k214 p22 hu
   let p24:=fun hu=>k278 hu
   let p25:=fun hu=>k136 hu a2
   let p26:=nn (fun hu=>k17 hu p24 p25)
   let p27:=fun hu=>k107 hu p26
   let p28:=nn (fun hu=>k321 hu p7 a1)
   let p29:=fun hu=>k199 p28 hu
   let p30:=nn (fun hu=>k44 hu p29 a1)
   let p31:=fun hu=>k96 hu p30
   let p32:=fun hu=>k84 hu p2
   let p33:=fun hu=>k82 hu p28
   let p34:=nn (fun hu=>k4 p32 p33 hu)
   let p35:=fun hu=>k80 p34 hu
   let p36:=nn (fun hu=>k7 p31 hu p35)
   let p37:=fun hu=>k94 p36 hu
   let p38:=nn (fun hu=>k11 p27 p37 hu)
   let p39:=fun hu=>k110 p38 hu
   let p40:=nn (fun hu=>k37 hu p23 p39)
   let p41:=fun hu=>k221 p40 hu
   let p42:=fun hu=>k100 p36 hu
   let p43:=fun hu=>k261 hu a2
   let p44:=fun hu=>k322 hu p42 p43
   let p45:=nn (fun hu=>k40 p41 p44 hu)
   let p46:=fun hu=>k90 hu p45
   let p47:=fun hu=>k295 hu p46
   let p48:=fun hu=>k217 p22 hu
   let p49:=fun hu=>k323 hu p47 p48 a2
   let p50:=nn (fun hu=>k18 p20 hu p49)
   let p51:=fun hu=>k117 hu p50
   let p52:=fun hu=>k144 p50 hu
   let p53:=fun hu=>k316 hu p5 a2 p6
   let p54:=nn (fun hu=>k55 hu p52 p53)
   let p55:=fun hu=>k207 hu p54
   let p56:=fun hu=>k282 hu
   let p57:=nn (fun hu=>k35 p55 p56 hu)
   let p58:=fun hu=>k123 hu p57
   let p59:=nn (fun hu=>k12 hu p51 p58)
   let p60:=nn (fun hu=>k297 hu p47 p58 a2)
   k119 p59 p60
  have k325:c 17 = 0 → c 13 ≠ 0 → c 42 ≠ 1 → c 41 ≠ 2 → c 46 = 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=fun hu=>k271 hu
   let p2:=fun hu=>k301 hu p0 a5
   let p3:=nn (fun hu=>k23 p1 hu p2)
   let p4:=fun hu=>k167 p3 hu
   let p5:=nn (fun hu=>k53 p0 p4 hu)
   let p6:=fun hu=>k25 a0 hu
   let p7:=fun hu=>k294 p5 p6 hu
   let p8:=fun hu=>k323 hu a2 p4 a4
   let p9:=nn (fun hu=>k18 a1 hu p8)
   let p10:=fun hu=>k144 p9 hu
   k55 p7 p10 a3
  have k326:c 13 ≠ 0 → c 42 ≠ 1 → c 27 ≠ 2 → c 41 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k325 hu a0 a1 a3 a4 a2
   let p2:=nn (fun hu=>k297 p1 a1 hu a4)
   let p3:=fun hu=>k123 p2 hu
   let p4:=nn (fun hu=>k35 hu p0 p3)
   let p5:=fun hu=>k207 p4 hu
   let p6:=fun hu=>k118 p2 hu
   let p7:=nn (fun hu=>k18 a0 hu p6)
   let p8:=fun hu=>k144 p7 hu
   k55 p5 p8 a3
  have k327:c 13 = 0 → c 43 ≠ 0 → c 41 ≠ 2 → c 31 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k143 a0 hu
   let p1:=nn (fun hu=>k55 p0 hu a2)
   let p2:=fun hu=>k268 p1 hu
   let p3:=nn (fun hu=>k57 a1 p2 hu)
   let p4:=fun hu=>k243 hu p3
   let p5:=nn (fun hu=>k42 hu a3 p4)
   let p6:=fun hu=>k151 hu p5
   let p7:=fun hu=>k137 a0 hu
   let p8:=fun hu=>k193 hu p3
   let p9:=nn (fun hu=>k30 p7 hu p8)
   let p10:=fun hu=>k149 hu p9
   k19 p6 p10 a4
  have k328:c 32 ≠ 2 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k324 hu a0 a1 a2)
   let p1:=fun hu=>k284 hu
   let p2:=fun hu=>k273 hu
   let p3:=fun hu=>k72 p0 hu
   let p4:=fun hu=>k283 hu
   let p5:=fun hu=>k255 hu a1
   let p6:=nn (fun hu=>k49 hu p4 p5)
   let p7:=fun hu=>k164 hu p6
   let p8:=fun hu=>k155 hu a2
   let p9:=fun hu=>k298 hu p7 p8
   let p10:=fun hu=>k220 hu a2
   let p11:=fun hu=>k316 hu p9 a1 p10
   let p12:=fun hu=>k327 hu p3 p11 p9 p8
   let p13:=nn (fun hu=>k326 p12 hu p10 p11 a1)
   let p14:=fun hu=>k249 hu p13
   let p15:=fun hu=>k253 hu a1
   let p16:=nn (fun hu=>k46 hu p14 p15)
   let p17:=fun hu=>k232 hu p16
   let p18:=nn (fun hu=>k295 p13 hu)
   let p19:=fun hu=>k90 p18 hu
   let p20:=nn (fun hu=>k40 p17 hu p19)
   let p21:=fun hu=>k261 hu a1
   let p22:=nn (fun hu=>k322 p20 hu p21)
   let p23:=fun hu=>k262 hu p22
   let p24:=nn (fun hu=>k51 p2 p23 hu)
   let p25:=fun hu=>k264 p24 hu
   let p26:=nn (fun hu=>k54 hu p1 p25)
   let p27:=fun hu=>k230 hu p26
   let p28:=nn (fun hu=>k292 p0 p27 hu)
   let p29:=nn (fun hu=>k321 hu p28 a0)
   let p30:=fun hu=>k199 p29 hu
   let p31:=nn (fun hu=>k44 hu p30 a0)
   let p32:=fun hu=>k96 hu p31
   let p33:=fun hu=>k100 hu p22
   let p34:=fun hu=>k84 hu p6
   let p35:=fun hu=>k82 hu p29
   let p36:=nn (fun hu=>k4 p34 p35 hu)
   let p37:=fun hu=>k80 p36 hu
   k7 p32 p33 p37
  have k329:c 42 = 1 → c 30 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k249 hu a0
   let p1:=nn (fun hu=>k46 hu p0 a2)
   let p2:=fun hu=>k232 hu p1
   let p3:=nn (fun hu=>k295 a0 hu)
   let p4:=fun hu=>k90 p3 hu
   k40 p2 a1 p4
  have k330:c 46 = 2 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k328 hu a0 a1)
   let p1:=fun hu=>k273 hu
   let p2:=fun hu=>k247 p0 hu
   let p3:=nn (fun hu=>k51 p1 hu p2)
   let p4:=fun hu=>k262 p3 hu
   let p5:=fun hu=>k261 hu a0
   let p6:=fun hu=>k322 hu p4 p5
   let p7:=fun hu=>k253 hu a0
   let p8:=fun hu=>k329 hu p6 p7
   let p9:=fun hu=>k220 hu a1
   let p10:=fun hu=>k283 hu
   let p11:=fun hu=>k255 hu a0
   let p12:=nn (fun hu=>k49 hu p10 p11)
   let p13:=fun hu=>k164 hu p12
   let p14:=fun hu=>k155 hu a1
   let p15:=fun hu=>k298 hu p13 p14
   let p16:=fun hu=>k315 p0 hu p15 p13
   let p17:=nn (fun hu=>k326 hu p8 p9 p16 a0)
   let p18:=nn (fun hu=>k327 p17 hu p16 p15 p14)
   let p19:=fun hu=>k72 hu p18
   let p20:=fun hu=>k241 hu p18
   let p21:=nn (fun hu=>k42 p20 p15 hu)
   let p22:=fun hu=>k240 p21 hu
   let p23:=nn (fun hu=>k309 p0 hu p19 p22)
   k317 p23 p22 p15 p13
  have k331:c 18 = 0 → c 17 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k171 hu a0
   let p1:=nn (fun hu=>k24 p0 hu a1)
   let p2:=fun hu=>k120 hu p1
   let p3:=fun hu=>k104 hu a0
   let p4:=fun hu=>k274 hu
   let p5:=nn (fun hu=>k10 p3 p4 hu)
   let p6:=fun hu=>k103 p5 hu
   k12 a2 p2 p6
  have k332:c 36 = 0 → c 3 ≠ 2 → c 32 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k311 a0 hu a3)
   let p1:=nn (fun hu=>k307 p0 a2 hu)
   let p2:=fun hu=>k79 hu p1
   let p3:=nn (fun hu=>k4 hu p2 a1)
   let p4:=fun hu=>k86 p3 hu
   let p5:=fun hu=>k285 hu
   let p6:=fun hu=>k111 hu a0
   let p7:=fun hu=>k94 p1 hu
   let p8:=nn (fun hu=>k11 p6 p7 hu)
   let p9:=fun hu=>k115 p8 hu
   k59 p4 p5 p9
  have k333:c 46 = 0 → c 18 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k251 hu a0
   let p1:=nn (fun hu=>k46 p0 hu a2)
   let p2:=fun hu=>k181 hu p1
   let p3:=fun hu=>k132 hu a0
   let p4:=fun hu=>k277 hu
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k130 p5 hu
   k26 a1 p2 p6
  have k334:c 23 ≠ 1 → c 34 ≠ 2 → c 1 ≠ 0 → c 36 = 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k309 hu a0 a2 a1
   let p1:=nn (fun hu=>k332 a3 hu p0 a4)
   let p2:=fun hu=>k83 p1 hu
   let p3:=nn (fun hu=>k32 hu a0 p2)
   let p4:=fun hu=>k198 p3 hu
   let p5:=nn (fun hu=>k311 a3 hu a4)
   let p6:=nn (fun hu=>k307 p5 p0 hu)
   let p7:=fun hu=>k97 p6 hu
   k44 p4 p7 p0
  have k335:c 3 = 0 → c 5 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k78 a0 hu
   let p1:=nn (fun hu=>k7 p0 hu a1)
   let p2:=fun hu=>k94 p1 hu
   let p3:=fun hu=>k86 a0 hu
   let p4:=fun hu=>k285 hu
   let p5:=nn (fun hu=>k59 p3 p4 hu)
   let p6:=fun hu=>k115 hu p5
   k11 a2 p2 p6
  have k336:c 34 ≠ 2 → c 1 ≠ 0 → c 15 ≠ 0 → c 31 ≠ 1 → c 36 = 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k317 hu a0 a3 a2
   k334 p0 a0 a1 a4 a5
  have k337:c 34 = 2 → c 31 ≠ 1 → c 13 = 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k240 hu a0
   let p1:=nn (fun hu=>k42 hu a1 p0)
   let p2:=fun hu=>k305 a0 hu a1
   let p3:=nn (fun hu=>k327 a2 hu p2 a1 a3)
   k241 p1 p3
  have k338:c 1 = 0 → c 31 ≠ 1 → c 13 = 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k67 a0 hu
   let p1:=fun hu=>k279 hu
   let p2:=nn (fun hu=>k28 p0 p1 hu)
   let p3:=fun hu=>k72 a0 hu
   let p4:=nn (fun hu=>k327 a2 p3 hu a1 a3)
   k186 p2 p4
  have k339:c 31 ≠ 1 → c 36 = 0 → c 13 = 0 → c 30 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k311 a1 hu a3)
   let p1:=fun hu=>k101 hu p0
   let p2:=fun hu=>k111 hu a1
   let p3:=fun hu=>k335 hu p1 p2
   let p4:=fun hu=>k337 hu a0 a2 a4
   let p5:=fun hu=>k338 hu a0 a2 a4
   let p6:=nn (fun hu=>k334 hu p4 p5 a1 a3)
   let p7:=fun hu=>k82 hu p6
   let p8:=nn (fun hu=>k4 p3 p7 hu)
   let p9:=nn (fun hu=>k336 p4 p5 hu a0 a1 a3)
   let p10:=fun hu=>k164 p9 hu
   let p11:=fun hu=>k283 hu
   let p12:=nn (fun hu=>k49 p10 p11 hu)
   k85 p8 p12
  have k340:c 13 = 0 → c 33 ≠ 2 → c 36 ≠ 2 → c 30 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k140 a0 hu
   let p1:=fun hu=>k271 hu
   let p2:=fun hu=>k220 hu a4
   let p3:=fun hu=>k301 hu p0 p2
   let p4:=nn (fun hu=>k23 p1 hu p3)
   let p5:=fun hu=>k167 p4 hu
   let p6:=nn (fun hu=>k53 p0 p5 hu)
   let p7:=fun hu=>k176 hu p6
   let p8:=fun hu=>k116 hu a0
   let p9:=fun hu=>k331 hu p7 p8
   let p10:=fun hu=>k333 hu p9 a1
   let p11:=fun hu=>k330 hu a4
   let p12:=nn (fun hu=>k60 p10 hu p11)
   let p13:=fun hu=>k260 hu p12
   let p14:=nn (fun hu=>k50 hu p13 a2)
   let p15:=fun hu=>k155 hu a4
   let p16:=nn (fun hu=>k339 hu p14 a0 a3 p15)
   let p17:=nn (fun hu=>k298 p16 hu p15)
   let p18:=fun hu=>k158 p17 hu
   let p19:=nn (fun hu=>k311 p14 hu a3)
   let p20:=fun hu=>k101 hu p19
   let p21:=fun hu=>k111 hu p14
   let p22:=fun hu=>k335 hu p20 p21
   let p23:=fun hu=>k164 p17 hu
   let p24:=fun hu=>k283 hu
   let p25:=nn (fun hu=>k49 p23 p24 hu)
   let p26:=fun hu=>k85 hu p25
   let p27:=nn (fun hu=>k4 p22 hu p26)
   let p28:=fun hu=>k82 p27 hu
   let p29:=nn (fun hu=>k332 p14 p26 hu a3)
   let p30:=fun hu=>k200 hu p29
   k32 p18 p28 p30
  have k341:c 15 = 0 → c 36 = 0 → c 30 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k158 a0 hu
   let p1:=nn (fun hu=>k311 a1 hu a2)
   let p2:=fun hu=>k101 hu p1
   let p3:=fun hu=>k111 hu a1
   let p4:=fun hu=>k335 hu p2 p3
   let p5:=fun hu=>k164 a0 hu
   let p6:=fun hu=>k283 hu
   let p7:=nn (fun hu=>k49 p5 p6 hu)
   let p8:=fun hu=>k85 hu p7
   let p9:=nn (fun hu=>k4 p4 hu p8)
   let p10:=fun hu=>k82 p9 hu
   let p11:=nn (fun hu=>k332 a1 p8 hu a2)
   let p12:=fun hu=>k200 hu p11
   k32 p0 p10 p12
  have k342:c 13 = 1 → c 8 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k144 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a2)
   let p2:=fun hu=>k207 hu p1
   let p3:=fun hu=>k282 hu
   let p4:=fun hu=>k117 hu a0
   let p5:=nn (fun hu=>k12 a1 p4 hu)
   let p6:=fun hu=>k123 p5 hu
   k35 p2 p3 p6
  have k343:c 8 ≠ 0 → c 41 ≠ 2 → c 42 = 2 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k271 hu
   let p1:=fun hu=>k170 hu a2
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k342 hu a0 a1
   let p5:=nn (fun hu=>k18 a3 p4 hu)
   let p6:=fun hu=>k142 p5 hu
   let p7:=nn (fun hu=>k53 hu p3 p6)
   let p8:=fun hu=>k174 hu p7
   let p9:=fun hu=>k118 hu p5
   let p10:=nn (fun hu=>k12 a0 hu p9)
   let p11:=fun hu=>k120 p10 hu
   let p12:=fun hu=>k179 hu a2
   k24 p8 p11 p12
  have k344:c 8 = 0 → c 17 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k119 a0 hu
   let p1:=nn (fun hu=>k24 p0 hu a1)
   let p2:=fun hu=>k13 a0 hu
   let p3:=fun hu=>k296 hu p0 p2
   let p4:=nn (fun hu=>k26 a2 hu p3)
   k172 p1 p4
  have k345:c 36 = 0 → c 13 ≠ 0 → c 33 ≠ 2 → c 30 ≠ 1 → c 42 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k259 a0 hu
   let p1:=fun hu=>k330 hu a5
   let p2:=nn (fun hu=>k60 p0 hu p1)
   let p3:=fun hu=>k252 hu p2
   let p4:=nn (fun hu=>k46 hu p3 a2)
   let p5:=fun hu=>k248 p4 hu
   let p6:=nn (fun hu=>k56 p5 a4 hu)
   let p7:=fun hu=>k179 hu p6
   let p8:=fun hu=>k180 hu p4
   let p9:=fun hu=>k344 hu p7 p8
   let p10:=nn (fun hu=>k343 p9 hu p6 a1)
   let p11:=fun hu=>k341 hu a0 a3
   let p12:=fun hu=>k155 hu a5
   let p13:=fun hu=>k298 hu p11 p12
   let p14:=fun hu=>k305 hu p10 p13
   let p15:=fun hu=>k317 hu p14 p13 p11
   let p16:=nn (fun hu=>k334 p15 p14 hu a0 a3)
   let p17:=fun hu=>k279 hu
   let p18:=fun hu=>k186 hu p10
   let p19:=nn (fun hu=>k28 hu p17 p18)
   k67 p16 p19
  have k346:c 32 = 2 → c 23 ≠ 1 → c 5 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k32 hu a1 p0)
   let p2:=fun hu=>k81 hu p1
   let p3:=fun hu=>k98 hu a0
   let p4:=nn (fun hu=>k7 a2 hu p3)
   let p5:=fun hu=>k79 hu p4
   k4 p2 p5 a3
  have k347:c 39 ≠ 0 → c 39 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k271 hu
   let p1:=nn (fun hu=>k53 a0 hu a1)
   let p2:=fun hu=>k167 hu p1
   let p3:=fun hu=>k301 hu a0 a2
   k23 p0 p2 p3
  have k348:c 34 ≠ 2 → c 34 ≠ 1 → c 29 ≠ 0 → c 31 ≠ 1 → c 21 ≠ 1 → c 41 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k48 hu a1 a0)
   let p1:=fun hu=>k69 hu p0
   let p2:=fun hu=>k238 hu p0
   let p3:=nn (fun hu=>k42 p2 a3 hu)
   let p4:=fun hu=>k243 p3 hu
   let p5:=fun hu=>k290 hu p1 p4
   let p6:=fun hu=>k291 hu p4 a6 a4
   k55 p5 p6 a5
  have k349:c 32 ≠ 2 → c 31 ≠ 1 → c 21 ≠ 1 → c 32 ≠ 1 → c 41 ≠ 2 → c 29 ≠ 2 → c 15 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k44 hu a3 a0)
   let p1:=fun hu=>k224 hu p0
   let p2:=nn (fun hu=>k38 p1 hu a5)
   let p3:=fun hu=>k228 p2 hu
   let p4:=nn (fun hu=>k348 hu p3 p1 a1 a2 a4 a7)
   let p5:=fun hu=>k240 hu p4
   let p6:=nn (fun hu=>k42 hu a1 p5)
   let p7:=fun hu=>k161 hu p6
   let p8:=nn (fun hu=>k321 hu p4 a0)
   let p9:=fun hu=>k159 hu p8
   k20 p7 p9 a6
  have k350:c 31 ≠ 1 → c 21 ≠ 1 → c 32 ≠ 1 → c 41 ≠ 2 → c 5 ≠ 0 → c 29 ≠ 2 → c 15 ≠ 2 → c 3 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k349 hu a0 a1 a2 a3 a5 a6 a8)
   let p1:=nn (fun hu=>k346 p0 hu a4 a7)
   let p2:=fun hu=>k159 hu p1
   let p3:=nn (fun hu=>k20 hu p2 a6)
   let p4:=fun hu=>k161 p3 hu
   let p5:=nn (fun hu=>k42 p4 a0 hu)
   let p6:=fun hu=>k240 p5 hu
   let p7:=fun hu=>k202 p1 hu
   let p8:=nn (fun hu=>k348 p6 p7 hu a0 a1 a3 a8)
   let p9:=nn (fun hu=>k48 hu p7 p6)
   k227 p8 p9
  have k351:c 21 ≠ 1 → c 21 ≠ 0 → c 43 ≠ 1 → c 41 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k30 a1 a0 hu)
   let p1:=fun hu=>k193 p0 hu
   let p2:=fun hu=>k291 hu p1 a4 a0
   let p3:=nn (fun hu=>k55 hu p2 a3)
   let p4:=nn (fun hu=>k57 hu a2 p1)
   k267 p3 p4
  have k352:c 21 = 1 → c 13 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=nn (fun hu=>k36 hu p0 a2)
   let p2:=fun hu=>k216 p1 hu
   let p3:=fun hu=>k138 hu a0
   let p4:=nn (fun hu=>k18 a1 p3 hu)
   let p5:=fun hu=>k142 p4 hu
   k347 p2 p5 a2
  have k353:c 33 ≠ 2 → c 36 ≠ 2 → c 30 ≠ 1 → c 42 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k340 hu a0 a1 a2 a4
   let p1:=fun hu=>k220 hu a4
   let p2:=fun hu=>k352 hu p0 p1
   let p3:=fun hu=>k273 hu
   let p4:=fun hu=>k345 hu p0 a0 a2 a3 a4
   let p5:=nn (fun hu=>k50 p4 hu a1)
   let p6:=fun hu=>k260 p5 hu
   let p7:=fun hu=>k330 hu a4
   let p8:=nn (fun hu=>k60 hu p6 p7)
   let p9:=nn (fun hu=>k333 p8 hu a0)
   let p10:=fun hu=>k183 p9 hu
   let p11:=fun hu=>k284 hu
   let p12:=nn (fun hu=>k54 p10 p11 hu)
   let p13:=fun hu=>k264 hu p12
   let p14:=nn (fun hu=>k51 p3 hu p13)
   let p15:=fun hu=>k246 hu p14
   let p16:=fun hu=>k104 hu p9
   let p17:=fun hu=>k274 hu
   let p18:=nn (fun hu=>k10 p16 p17 hu)
   let p19:=fun hu=>k103 p18 hu
   let p20:=fun hu=>k289 hu p19 p0
   let p21:=fun hu=>k112 hu p5
   let p22:=fun hu=>k135 hu p8
   let p23:=fun hu=>k278 hu
   let p24:=nn (fun hu=>k17 p22 p23 hu)
   let p25:=fun hu=>k108 hu p24
   let p26:=nn (fun hu=>k11 hu p21 p25)
   let p27:=fun hu=>k93 hu p26
   let p28:=fun hu=>k231 hu p12
   let p29:=fun hu=>k254 hu p8
   let p30:=fun hu=>k283 hu
   let p31:=nn (fun hu=>k49 p29 p30 hu)
   let p32:=fun hu=>k165 hu p31
   let p33:=fun hu=>k85 hu p31
   let p34:=nn (fun hu=>k350 hu p2 p15 p20 p27 p28 p32 p33 p0)
   let p35:=fun hu=>k152 hu p34
   let p36:=fun hu=>k155 hu a4
   let p37:=nn (fun hu=>k19 hu p35 p36)
   let p38:=fun hu=>k242 p34 hu
   let p39:=nn (fun hu=>k351 p2 hu p38 p20 p0)
   k148 p37 p39
  have k354:c 29 = 0 → c 31 ≠ 1 → c 41 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 0 → c 5 ≠ 0 → c 15 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k273 hu
   let p1:=fun hu=>k39 a0 hu
   let p2:=nn (fun hu=>k350 a1 a3 hu a2 a5 p1 a6 a7 a4)
   let p3:=fun hu=>k246 p2 hu
   let p4:=fun hu=>k230 a0 hu
   let p5:=fun hu=>k284 hu
   let p6:=nn (fun hu=>k54 p4 p5 hu)
   let p7:=fun hu=>k264 hu p6
   k51 p0 p3 p7
  have k355:c 34 ≠ 2 → c 29 ≠ 0 → c 13 ≠ 0 → c 31 ≠ 1 → c 21 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k292 hu a1 a0
   let p1:=nn (fun hu=>k348 a0 hu a1 a3 a4 a5 a2)
   let p2:=fun hu=>k70 hu p1
   let p3:=nn (fun hu=>k3 p0 p2 hu)
   let p4:=fun hu=>k74 p3 hu
   let p5:=fun hu=>k290 hu p0 p4
   let p6:=fun hu=>k291 hu p4 a2 a4
   k55 p5 p6 a5
  have k356:c 31 ≠ 1 → c 41 ≠ 2 → c 3 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 0 → c 5 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k354 hu a0 a1 a3 a4 a5 a6 a2
   let p1:=nn (fun hu=>k355 hu p0 a4 a0 a3 a1)
   let p2:=fun hu=>k229 hu p1
   let p3:=nn (fun hu=>k38 p0 hu p2)
   let p4:=nn (fun hu=>k350 a0 a3 hu a1 a5 p2 a6 a2 a4)
   k225 p3 p4
  have k357:c 41 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 0 → c 5 ≠ 0 → c 15 ≠ 2 → c 3 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k356 hu a0 a5 a1 a2 a3 a4)
   let p1:=fun hu=>k152 hu p0
   let p2:=nn (fun hu=>k19 hu p1 a6)
   let p3:=fun hu=>k242 p0 hu
   let p4:=nn (fun hu=>k351 a1 hu p3 a0 a2)
   k148 p2 p4
  have k358:c 13 ≠ 0 → c 5 ≠ 0 → c 15 ≠ 2 → c 3 ≠ 2 → c 17 ≠ 0 → c 18 ≠ 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k220 hu a6
   let p1:=fun hu=>k352 hu a0 p0
   let p2:=fun hu=>k155 hu a6
   let p3:=nn (fun hu=>k357 hu p1 a0 a1 a2 a3 p2)
   let p4:=nn (fun hu=>k289 p3 hu a0)
   let p5:=fun hu=>k121 p4 hu
   let p6:=nn (fun hu=>k24 a4 hu p5)
   let p7:=fun hu=>k13 hu p4
   let p8:=fun hu=>k331 hu p5 p7
   let p9:=nn (fun hu=>k26 p8 hu a5)
   k172 p6 p9
  have k359:c 36 ≠ 2 → c 30 ≠ 1 → c 42 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k353 hu a0 a1 a2 a3)
   let p1:=fun hu=>k250 p0 hu
   let p2:=nn (fun hu=>k56 hu a2 p1)
   let p3:=fun hu=>k177 hu p2
   let p4:=fun hu=>k234 hu p0
   let p5:=nn (fun hu=>k40 hu a1 p4)
   let p6:=fun hu=>k235 p5 hu
   let p7:=nn (fun hu=>k50 p6 hu a0)
   let p8:=fun hu=>k112 hu p7
   let p9:=fun hu=>k260 p7 hu
   let p10:=fun hu=>k330 hu a3
   let p11:=nn (fun hu=>k60 hu p9 p10)
   let p12:=fun hu=>k135 hu p11
   let p13:=fun hu=>k278 hu
   let p14:=nn (fun hu=>k17 p12 p13 hu)
   let p15:=fun hu=>k108 hu p14
   let p16:=nn (fun hu=>k11 hu p8 p15)
   let p17:=fun hu=>k93 hu p16
   let p18:=fun hu=>k254 hu p11
   let p19:=fun hu=>k283 hu
   let p20:=nn (fun hu=>k49 p18 p19 hu)
   let p21:=fun hu=>k165 hu p20
   let p22:=fun hu=>k85 hu p20
   let p23:=fun hu=>k182 hu p0
   let p24:=nn (fun hu=>k358 hu p17 p21 p22 p3 p23 a3)
   let p25:=fun hu=>k140 p24 hu
   let p26:=fun hu=>k220 hu a3
   let p27:=nn (fun hu=>k347 p25 hu p26)
   let p28:=fun hu=>k176 hu p27
   let p29:=nn (fun hu=>k24 p3 hu p28)
   let p30:=fun hu=>k116 hu p24
   let p31:=fun hu=>k331 hu p28 p30
   let p32:=nn (fun hu=>k26 p31 hu p23)
   k172 p29 p32
  have k360:c 33 = 2 → c 18 ≠ 0 → c 17 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k250 a0 hu
   let p1:=nn (fun hu=>k56 hu a3 p0)
   let p2:=fun hu=>k177 hu p1
   let p3:=fun hu=>k182 hu a0
   let p4:=nn (fun hu=>k26 a1 hu p3)
   let p5:=fun hu=>k172 hu p4
   k24 p2 p5 a2
  have k361:c 13 = 0 → c 33 ≠ 0 → c 42 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k140 a0 hu
   let p1:=fun hu=>k220 hu a3
   let p2:=nn (fun hu=>k347 p0 hu p1)
   let p3:=fun hu=>k176 hu p2
   let p4:=fun hu=>k116 hu a0
   let p5:=fun hu=>k331 hu p3 p4
   let p6:=fun hu=>k360 hu p5 p3 a2
   let p7:=fun hu=>k333 hu p5 p6
   let p8:=nn (fun hu=>k46 a1 hu p6)
   let p9:=fun hu=>k252 p8 hu
   let p10:=fun hu=>k330 hu a3
   k60 p7 p9 p10
  have k362:c 33 ≠ 2 → c 13 ≠ 0 → c 33 ≠ 0 → c 38 ≠ 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k273 hu
   let p1:=nn (fun hu=>k46 a2 hu a0)
   let p2:=fun hu=>k252 p1 hu
   let p3:=fun hu=>k330 hu a4
   let p4:=nn (fun hu=>k60 hu p2 p3)
   let p5:=nn (fun hu=>k333 p4 hu a0)
   let p6:=fun hu=>k183 p5 hu
   let p7:=fun hu=>k284 hu
   let p8:=nn (fun hu=>k54 p6 p7 hu)
   let p9:=fun hu=>k264 hu p8
   let p10:=nn (fun hu=>k51 p0 hu p9)
   let p11:=fun hu=>k254 hu p4
   let p12:=fun hu=>k283 hu
   let p13:=nn (fun hu=>k49 p11 p12 hu)
   let p14:=fun hu=>k165 hu p13
   let p15:=fun hu=>k85 hu p13
   let p16:=fun hu=>k171 hu p5
   let p17:=fun hu=>k27 p5 hu
   let p18:=nn (fun hu=>k358 a1 hu p14 p15 p16 p17 a4)
   let p19:=fun hu=>k99 p18 hu
   let p20:=nn (fun hu=>k52 p19 hu a3)
   k262 p10 p20
  have k363:c 35 = 2 → c 5 ≠ 0 → c 17 ≠ 0 → c 18 ≠ 2 → c 13 ≠ 0 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k165 hu a0
   let p1:=fun hu=>k85 hu a0
   k358 a4 a1 p0 p1 a2 a3 a5
  have k364:c 3 = 2 → c 5 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k285 hu
   let p1:=fun hu=>k87 a0 hu
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k114 hu p2
   let p4:=fun hu=>k80 a0 hu
   let p5:=nn (fun hu=>k7 a1 hu p4)
   let p6:=fun hu=>k94 p5 hu
   k11 p3 p6 a2
  have k365:c 37 = 1 → c 17 ≠ 0 → c 18 ≠ 2 → c 13 ≠ 0 → c 38 ≠ 2 → c 7 ≠ 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k262 a0 hu
   let p2:=nn (fun hu=>k52 hu p1 a4)
   let p3:=fun hu=>k99 hu p2
   let p4:=fun hu=>k363 hu p3 a1 a2 a3 a6
   let p5:=nn (fun hu=>k49 hu p0 p4)
   let p6:=fun hu=>k84 hu p5
   let p7:=fun hu=>k364 hu p3 a5
   let p8:=nn (fun hu=>k4 p6 hu p7)
   let p9:=fun hu=>k82 p8 hu
   let p10:=nn (fun hu=>k358 a3 p3 hu p7 a1 a2 a6)
   let p11:=fun hu=>k160 p10 hu
   let p12:=nn (fun hu=>k32 hu p9 p11)
   let p13:=fun hu=>k246 hu a0
   let p14:=fun hu=>k346 hu p9 p3 p7
   let p15:=nn (fun hu=>k44 hu p13 p14)
   k198 p12 p15
  have k366:c 15 = 2 → c 41 ≠ 2 → c 29 ≠ 0 → c 32 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 0 → c 7 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k165 a0 hu
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k84 hu p2
   let p4:=fun hu=>k22 hu a0
   let p5:=fun hu=>k298 hu p4 a7
   let p6:=nn (fun hu=>k355 hu a2 a5 p5 a4 a1)
   let p7:=nn (fun hu=>k321 hu p6 a3)
   let p8:=fun hu=>k82 hu p7
   let p9:=nn (fun hu=>k4 p3 p8 hu)
   let p10:=fun hu=>k199 p7 hu
   let p11:=nn (fun hu=>k44 hu p10 a3)
   let p12:=fun hu=>k96 hu p11
   k364 p9 p12 a6
  have k367:c 3 = 2 → c 41 ≠ 2 → c 37 = 2 → c 21 ≠ 1 → c 13 ≠ 0 → c 7 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k264 a2 hu
   let p2:=nn (fun hu=>k54 hu p0 p1)
   let p3:=fun hu=>k230 hu p2
   let p4:=fun hu=>k283 hu
   let p5:=fun hu=>k85 a0 hu
   let p6:=nn (fun hu=>k49 hu p4 p5)
   let p7:=fun hu=>k164 hu p6
   let p8:=fun hu=>k298 hu p7 a6
   let p9:=nn (fun hu=>k355 hu p3 a4 p8 a3 a1)
   let p10:=fun hu=>k247 hu a2
   let p11:=fun hu=>k366 hu a1 p3 p10 a3 a4 a5 a6
   let p12:=nn (fun hu=>k20 p7 hu p11)
   let p13:=fun hu=>k159 p12 hu
   k287 p9 a2 p13
  have k368:c 30 ≠ 1 → c 42 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k273 hu
   let p2:=nn (fun hu=>k359 hu a0 a1 a2)
   let p3:=fun hu=>k237 hu p2
   let p4:=nn (fun hu=>k40 hu a0 p3)
   let p5:=fun hu=>k232 p4 hu
   let p6:=fun hu=>k361 hu p5 a1 a2
   let p7:=fun hu=>k258 p2 hu
   let p8:=nn (fun hu=>k362 hu p6 p5 p7 a2)
   let p9:=fun hu=>k250 p8 hu
   let p10:=nn (fun hu=>k56 hu a1 p9)
   let p11:=fun hu=>k177 hu p10
   let p12:=fun hu=>k182 hu p8
   let p13:=fun hu=>k113 hu p2
   let p14:=fun hu=>k365 hu p11 p12 p6 p7 p13 a2
   let p15:=nn (fun hu=>k51 p1 p14 hu)
   let p16:=fun hu=>k264 p15 hu
   let p17:=nn (fun hu=>k54 hu p0 p16)
   let p18:=fun hu=>k230 hu p17
   let p19:=fun hu=>k183 hu p17
   let p20:=nn (fun hu=>k360 p8 p19 hu a1)
   let p21:=fun hu=>k121 hu p20
   let p22:=fun hu=>k289 hu p21 p6
   let p23:=fun hu=>k220 hu a2
   let p24:=fun hu=>k352 hu p6 p23
   let p25:=fun hu=>k247 hu p15
   let p26:=fun hu=>k155 hu a2
   let p27:=fun hu=>k366 hu p22 p18 p25 p24 p6 p13 p26
   let p28:=fun hu=>k367 hu p22 p15 p24 p6 p13 p26
   let p29:=nn (fun hu=>k357 p22 p24 p6 hu p27 p28 p26)
   let p30:=fun hu=>k78 hu p29
   let p31:=nn (fun hu=>k4 p30 hu p28)
   let p32:=fun hu=>k82 p31 hu
   let p33:=fun hu=>k287 hu p15 p32
   let p34:=fun hu=>k292 hu p18 p33
   let p35:=nn (fun hu=>k355 p33 p18 p6 hu p24 p22)
   let p36:=fun hu=>k43 p35 hu
   let p37:=fun hu=>k288 hu p33 p24 p18 p36 p26
   let p38:=fun hu=>k290 hu p34 p37
   let p39:=fun hu=>k291 hu p37 p6 p24
   k55 p38 p39 p22
  have k369:c 5 = 0 → c 3 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 0 → c 38 ≠ 2 → c 33 = 2 → c 42 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k273 hu
   let p2:=fun hu=>k99 a0 hu
   let p3:=nn (fun hu=>k52 p2 hu a4)
   let p4:=fun hu=>k262 hu p3
   let p5:=nn (fun hu=>k51 p1 p4 hu)
   let p6:=fun hu=>k264 p5 hu
   let p7:=nn (fun hu=>k54 hu p0 p6)
   let p8:=fun hu=>k230 hu p7
   let p9:=fun hu=>k78 hu a0
   let p10:=nn (fun hu=>k4 p9 hu a1)
   let p11:=fun hu=>k82 p10 hu
   let p12:=fun hu=>k287 hu p5 p11
   let p13:=fun hu=>k292 hu p8 p12
   let p14:=fun hu=>k183 hu p7
   let p15:=nn (fun hu=>k360 a5 p14 hu a6)
   let p16:=fun hu=>k121 hu p15
   let p17:=fun hu=>k289 hu p16 a3
   let p18:=nn (fun hu=>k355 p12 p8 a3 hu a2 p17)
   let p19:=fun hu=>k43 p18 hu
   let p20:=fun hu=>k288 hu p12 a2 p8 p19 a7
   let p21:=fun hu=>k290 hu p13 p20
   let p22:=fun hu=>k291 hu p20 a3 a2
   k55 p21 p22 p17
  have k370:c 3 ≠ 2 → c 42 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k283 hu
   let p1:=nn (fun hu=>k368 hu a1 a2)
   let p2:=nn (fun hu=>k304 p1 a1 hu)
   let p3:=fun hu=>k47 hu p2
   let p4:=fun hu=>k361 hu p3 a1 a2
   let p5:=fun hu=>k220 hu a2
   let p6:=fun hu=>k352 hu p4 p5
   let p7:=fun hu=>k272 hu
   let p8:=fun hu=>k194 hu p1
   let p9:=nn (fun hu=>k31 p7 p8 hu)
   let p10:=fun hu=>k197 p9 hu
   let p11:=fun hu=>k155 hu a2
   let p12:=fun hu=>k369 hu a0 p6 p4 p10 p2 a1 p11
   let p13:=fun hu=>k250 p2 hu
   let p14:=nn (fun hu=>k56 hu a1 p13)
   let p15:=fun hu=>k177 hu p14
   let p16:=fun hu=>k182 hu p2
   let p17:=fun hu=>k363 hu p12 p15 p16 p4 a2
   let p18:=nn (fun hu=>k49 hu p0 p17)
   let p19:=fun hu=>k84 hu p18
   let p20:=nn (fun hu=>k4 p19 hu a0)
   let p21:=fun hu=>k82 p20 hu
   let p22:=fun hu=>k346 hu p21 p12 a0
   let p23:=fun hu=>k321 p21 hu p22
   let p24:=fun hu=>k284 hu
   let p25:=fun hu=>k273 hu
   let p26:=fun hu=>k79 p20 hu
   let p27:=nn (fun hu=>k7 p12 p26 hu)
   let p28:=fun hu=>k95 p27 hu
   let p29:=fun hu=>k365 hu p15 p16 p4 p10 p28 a2
   let p30:=nn (fun hu=>k51 p25 p29 hu)
   let p31:=fun hu=>k264 p30 hu
   let p32:=nn (fun hu=>k54 hu p24 p31)
   let p33:=fun hu=>k230 hu p32
   let p34:=nn (fun hu=>k358 p4 p12 hu a0 p15 p16 a2)
   let p35:=fun hu=>k22 hu p34
   let p36:=fun hu=>k298 hu p35 p11
   let p37:=nn (fun hu=>k355 p23 p33 p4 p36 p6 hu)
   let p38:=fun hu=>k183 hu p32
   let p39:=nn (fun hu=>k360 p2 p38 hu a1)
   let p40:=fun hu=>k121 hu p39
   k289 p37 p40 p4
  have k371:c 5 ≠ 0 → c 3 = 2 → c 30 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k80 a1 hu
   let p1:=nn (fun hu=>k7 a0 hu p0)
   let p2:=fun hu=>k100 p1 hu
   let p3:=nn (fun hu=>k364 a1 a0 hu)
   let p4:=fun hu=>k113 p3 hu
   k322 a2 p2 p4
  have k372:c 42 ≠ 1 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k273 hu
   let p1:=nn (fun hu=>k370 hu a0 a1)
   let p2:=nn (fun hu=>k368 hu a0 a1)
   let p3:=nn (fun hu=>k371 hu p1 p2)
   let p4:=fun hu=>k99 p3 hu
   let p5:=fun hu=>k272 hu
   let p6:=fun hu=>k194 hu p2
   let p7:=nn (fun hu=>k31 p5 p6 hu)
   let p8:=fun hu=>k197 p7 hu
   let p9:=nn (fun hu=>k52 p4 hu p8)
   let p10:=fun hu=>k262 hu p9
   let p11:=nn (fun hu=>k51 p0 p10 hu)
   let p12:=fun hu=>k96 p3 hu
   let p13:=fun hu=>k247 hu p11
   let p14:=nn (fun hu=>k44 p12 hu p13)
   let p15:=fun hu=>k199 hu p14
   let p16:=fun hu=>k287 hu p11 p15
   let p17:=fun hu=>k284 hu
   let p18:=fun hu=>k264 p11 hu
   let p19:=nn (fun hu=>k54 hu p17 p18)
   let p20:=fun hu=>k230 hu p19
   let p21:=nn (fun hu=>k304 p2 a0 hu)
   let p22:=fun hu=>k47 hu p21
   let p23:=fun hu=>k361 hu p22 a0 a1
   let p24:=fun hu=>k283 hu
   let p25:=fun hu=>k85 p1 hu
   let p26:=nn (fun hu=>k49 hu p24 p25)
   let p27:=fun hu=>k164 hu p26
   let p28:=fun hu=>k155 hu a1
   let p29:=fun hu=>k298 hu p27 p28
   let p30:=fun hu=>k220 hu a1
   let p31:=fun hu=>k352 hu p23 p30
   let p32:=nn (fun hu=>k355 p16 p20 p23 p29 p31 hu)
   let p33:=fun hu=>k183 hu p19
   let p34:=nn (fun hu=>k360 p21 p33 hu a0)
   let p35:=fun hu=>k121 hu p34
   k289 p32 p35 p23
  have k373:c 37 = 2 → c 32 ≠ 0 → c 31 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 hu a0
   let p1:=nn (fun hu=>k44 a1 hu p0)
   let p2:=fun hu=>k199 hu p1
   let p3:=fun hu=>k287 hu a0 p2
   let p4:=fun hu=>k284 hu
   let p5:=fun hu=>k264 a0 hu
   let p6:=nn (fun hu=>k54 hu p4 p5)
   let p7:=fun hu=>k230 hu p6
   let p8:=fun hu=>k271 hu
   let p9:=nn (fun hu=>k372 hu a3)
   let p10:=fun hu=>k169 hu p9
   let p11:=nn (fun hu=>k23 p8 p10 hu)
   let p12:=fun hu=>k220 hu a3
   let p13:=nn (fun hu=>k301 p11 hu p12)
   let p14:=fun hu=>k140 hu p13
   let p15:=fun hu=>k352 hu p14 p12
   let p16:=fun hu=>k308 p9 hu p12
   k355 p3 p7 p14 a2 p15 p16
  have k374:c 5 = 0 → c 35 = 0 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k273 hu
   let p1:=fun hu=>k96 a0 hu
   let p2:=fun hu=>k164 hu a1
   let p3:=fun hu=>k155 hu a2
   let p4:=fun hu=>k298 hu p2 p3
   let p5:=fun hu=>k373 hu p1 p4 a2
   let p6:=nn (fun hu=>k51 p0 hu p5)
   let p7:=fun hu=>k262 p6 hu
   let p8:=fun hu=>k99 a0 hu
   let p9:=nn (fun hu=>k52 p8 p7 hu)
   let p10:=fun hu=>k258 hu p9
   let p11:=fun hu=>k322 hu p7 p10
   let p12:=nn (fun hu=>k372 hu a2)
   let p13:=nn (fun hu=>k295 p12 hu)
   let p14:=fun hu=>k90 p13 hu
   let p15:=nn (fun hu=>k40 hu p11 p14)
   let p16:=fun hu=>k254 a1 hu
   let p17:=fun hu=>k330 hu a2
   let p18:=nn (fun hu=>k60 p16 hu p17)
   let p19:=fun hu=>k260 hu p18
   let p20:=nn (fun hu=>k50 hu p19 p10)
   k235 p15 p20
  have k375:c 3 = 2 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k85 a0 hu
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k374 hu p2 a1
   let p4:=fun hu=>k371 p3 a0 hu
   let p5:=nn (fun hu=>k372 hu a1)
   let p6:=nn (fun hu=>k295 p5 hu)
   let p7:=fun hu=>k90 p6 hu
   let p8:=nn (fun hu=>k40 hu p4 p7)
   let p9:=fun hu=>k235 p8 hu
   let p10:=fun hu=>k254 p2 hu
   let p11:=fun hu=>k330 hu a1
   let p12:=nn (fun hu=>k60 p10 hu p11)
   let p13:=fun hu=>k260 hu p12
   let p14:=nn (fun hu=>k364 a0 p3 hu)
   let p15:=fun hu=>k113 p14 hu
   k50 p9 p13 p15
  have k376:c 5 ≠ 0 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k273 hu
   let p1:=fun hu=>k271 hu
   let p2:=nn (fun hu=>k372 hu a1)
   let p3:=fun hu=>k169 hu p2
   let p4:=nn (fun hu=>k23 p1 p3 hu)
   let p5:=fun hu=>k220 hu a1
   let p6:=nn (fun hu=>k301 p4 hu p5)
   let p7:=fun hu=>k174 hu p6
   let p8:=fun hu=>k178 hu p2
   let p9:=nn (fun hu=>k24 p7 p8 hu)
   let p10:=fun hu=>k173 p9 hu
   let p11:=fun hu=>k140 hu p6
   let p12:=fun hu=>k283 hu
   let p13:=fun hu=>k308 p2 hu p5
   let p14:=fun hu=>k352 hu p11 p5
   let p15:=fun hu=>k375 hu a1
   let p16:=fun hu=>k155 hu a1
   let p17:=nn (fun hu=>k357 p13 p14 p11 a0 hu p15 p16)
   let p18:=fun hu=>k165 p17 hu
   let p19:=nn (fun hu=>k49 hu p12 p18)
   let p20:=fun hu=>k84 hu p19
   let p21:=nn (fun hu=>k4 p20 hu p15)
   let p22:=fun hu=>k79 p21 hu
   let p23:=nn (fun hu=>k7 a0 p22 hu)
   let p24:=fun hu=>k101 p23 hu
   let p25:=fun hu=>k95 p23 hu
   let p26:=fun hu=>k365 hu p7 p10 p11 p24 p25 a1
   let p27:=fun hu=>k82 p21 hu
   let p28:=fun hu=>k160 p17 hu
   let p29:=nn (fun hu=>k32 hu p27 p28)
   let p30:=fun hu=>k198 p29 hu
   let p31:=fun hu=>k22 hu p17
   let p32:=fun hu=>k298 hu p31 p16
   let p33:=fun hu=>k373 hu p30 p32 a1
   k51 p0 p26 p33
  have k377:c 37 = 1 → c 7 ≠ 2 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k262 a0 hu
   let p1:=nn (fun hu=>k376 hu a2)
   let p2:=fun hu=>k99 p1 hu
   let p3:=nn (fun hu=>k52 p2 p0 hu)
   let p4:=fun hu=>k258 hu p3
   let p5:=fun hu=>k322 hu p0 p4
   let p6:=nn (fun hu=>k372 hu a2)
   let p7:=nn (fun hu=>k295 p6 hu)
   let p8:=fun hu=>k90 p7 hu
   let p9:=nn (fun hu=>k40 hu p5 p8)
   let p10:=fun hu=>k93 p1 hu
   let p11:=nn (fun hu=>k11 p10 hu a1)
   let p12:=fun hu=>k112 p11 hu
   let p13:=nn (fun hu=>k50 hu p12 p4)
   k235 p9 p13
  have k378:c 31 = 1 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k152 hu a0
   let p1:=fun hu=>k155 hu a1
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k148 p2 hu
   let p4:=fun hu=>k242 a0 hu
   let p5:=nn (fun hu=>k372 hu a1)
   let p6:=fun hu=>k220 hu a1
   let p7:=fun hu=>k308 p5 hu p6
   let p8:=fun hu=>k271 hu
   let p9:=fun hu=>k169 hu p5
   let p10:=nn (fun hu=>k23 p8 p9 hu)
   let p11:=nn (fun hu=>k301 p10 hu p6)
   let p12:=fun hu=>k140 hu p11
   let p13:=nn (fun hu=>k351 hu p3 p4 p7 p12)
   k352 p13 p12 p6
  have k379:c 47 = 2 → False :=fun a0=>
   let p0:=fun hu=>k273 hu
   let p1:=nn (fun hu=>k376 hu a0)
   let p2:=fun hu=>k96 p1 hu
   let p3:=fun hu=>k378 hu a0
   let p4:=fun hu=>k373 hu p2 p3 a0
   let p5:=nn (fun hu=>k51 p0 hu p4)
   let p6:=fun hu=>k262 p5 hu
   let p7:=nn (fun hu=>k377 p5 hu a0)
   let p8:=fun hu=>k113 p7 hu
   let p9:=fun hu=>k322 hu p6 p8
   let p10:=nn (fun hu=>k372 hu a0)
   let p11:=nn (fun hu=>k295 p10 hu)
   let p12:=fun hu=>k90 p11 hu
   let p13:=nn (fun hu=>k40 hu p9 p12)
   let p14:=fun hu=>k221 hu p13
   let p15:=fun hu=>k281 hu
   let p16:=fun hu=>k271 hu
   let p17:=fun hu=>k169 hu p10
   let p18:=nn (fun hu=>k23 p16 p17 hu)
   let p19:=fun hu=>k166 p18 hu
   let p20:=nn (fun hu=>k34 hu p15 p19)
   let p21:=fun hu=>k205 p20 hu
   let p22:=fun hu=>k220 hu a0
   let p23:=nn (fun hu=>k36 p21 hu p22)
   let p24:=fun hu=>k214 p23 hu
   let p25:=fun hu=>k110 p7 hu
   k37 p14 p24 p25
  have k380:c 47 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k286 hu
   let p1:=fun hu=>k379 hu
   k61 a0 p0 p1
  have k381:c 14 = 0 → False :=fun a0=>
   let p0:=fun hu=>k154 a0 hu
   k380 p0
  have k382:c 27 = 0 → False :=fun a0=>
   let p0:=fun hu=>k219 a0 hu
   k380 p0
  have k383:c 33 = 0 → c 42 ≠ 1 → c 18 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k180 hu a0
   let p1:=nn (fun hu=>k26 p0 hu a2)
   let p2:=fun hu=>k172 hu p1
   let p3:=fun hu=>k248 a0 hu
   let p4:=nn (fun hu=>k56 p3 a1 hu)
   let p5:=fun hu=>k179 hu p4
   k24 a3 p2 p5
  have k384:c 33 = 1 → c 18 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k181 hu a0
   let p1:=nn (fun hu=>k26 hu p0 a1)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k277 hu
   let p4:=fun hu=>k252 a0 hu
   let p5:=nn (fun hu=>k60 a2 p4 hu)
   let p6:=fun hu=>k133 hu p5
   k16 p2 p3 p6
  have k385:c 33 ≠ 2 → c 33 ≠ 1 → c 18 ≠ 2 → c 17 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k46 hu a1 a0)
   let p1:=fun hu=>k329 hu a4 a0
   k383 p0 p1 a2 a3
  have k386:c 33 = 2 → c 46 ≠ 0 → c 30 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 hu a0
   let p1:=nn (fun hu=>k40 hu a2 p0)
   let p2:=fun hu=>k235 p1 hu
   let p3:=fun hu=>k253 a0 hu
   let p4:=nn (fun hu=>k60 a1 hu p3)
   let p5:=fun hu=>k260 hu p4
   k50 p2 p5 a3
  have k387:c 18 ≠ 2 → c 17 ≠ 0 → c 33 ≠ 2 → c 46 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k384 hu a0 a3
   k385 a2 p0 a0 a1 a4
  have k388:c 17 ≠ 0 → c 33 ≠ 2 → c 46 ≠ 0 → c 30 ≠ 1 → c 41 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k387 hu a0 a1 a2 a3)
   let p1:=fun hu=>k173 hu p0
   let p2:=fun hu=>k27 hu p0
   let p3:=fun hu=>k344 hu p1 p2
   let p4:=fun hu=>k342 hu p3 a4
   let p5:=nn (fun hu=>k296 p0 a0 hu)
   let p6:=fun hu=>k118 p5 hu
   k18 a5 p4 p6
  have k389:c 7 = 2 → c 41 ≠ 2 → c 13 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k108 a0 hu
   let p2:=nn (fun hu=>k17 hu p0 p1)
   let p3:=fun hu=>k135 p2 hu
   let p4:=fun hu=>k113 a0 hu
   let p5:=fun hu=>k322 hu a3 p4
   let p6:=fun hu=>k386 hu p3 p5 p4
   let p7:=nn (fun hu=>k388 hu p6 p3 p5 a1 a2)
   let p8:=fun hu=>k177 p7 hu
   let p9:=fun hu=>k329 hu p5 p6
   let p10:=fun hu=>k119 hu p7
   let p11:=fun hu=>k343 p10 a1 hu a2
   k56 p8 p9 p11
  have k390:c 17 = 0 → c 33 ≠ 2 → c 41 ≠ 2 → c 5 ≠ 2 → c 13 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k272 hu
   let p1:=fun hu=>k177 a0 hu
   let p2:=fun hu=>k119 hu a0
   let p3:=fun hu=>k343 p2 a2 hu a4
   let p4:=nn (fun hu=>k56 p1 hu p3)
   let p5:=nn (fun hu=>k329 p4 hu a1)
   let p6:=fun hu=>k194 hu p5
   let p7:=nn (fun hu=>k31 p0 p6 hu)
   let p8:=fun hu=>k197 p7 hu
   let p9:=nn (fun hu=>k52 hu a5 p8)
   let p10:=fun hu=>k99 hu p9
   let p11:=fun hu=>k222 hu p5
   let p12:=fun hu=>k174 a0 hu
   let p13:=fun hu=>k342 hu p2 a2
   let p14:=nn (fun hu=>k18 a4 p13 hu)
   let p15:=fun hu=>k142 p14 hu
   let p16:=nn (fun hu=>k347 p12 p15 hu)
   let p17:=fun hu=>k215 p16 hu
   let p18:=nn (fun hu=>k37 hu p11 p17)
   let p19:=fun hu=>k109 hu p18
   let p20:=fun hu=>k389 hu a2 a4 a5
   let p21:=nn (fun hu=>k11 p19 hu p20)
   let p22:=fun hu=>k94 hu p21
   k7 p10 p22 a3
  have k391:c 5 ≠ 0 → c 7 ≠ 2 → c 41 ≠ 2 → c 14 ≠ 2 → c 32 = 2 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k98 hu a4
   let p1:=nn (fun hu=>k7 a0 hu p0)
   let p2:=fun hu=>k79 hu p1
   let p3:=fun hu=>k364 hu a0 a1
   let p4:=nn (fun hu=>k4 hu p2 p3)
   let p5:=fun hu=>k84 p4 hu
   let p6:=fun hu=>k283 hu
   let p7:=fun hu=>k381 hu
   let p8:=nn (fun hu=>k19 p7 hu a3)
   let p9:=fun hu=>k152 p8 hu
   let p10:=fun hu=>k149 p8 hu
   let p11:=fun hu=>k45 hu a4
   let p12:=fun hu=>k226 hu a4
   let p13:=nn (fun hu=>k350 p9 p10 p11 a2 a0 p12 hu p3 a5)
   let p14:=fun hu=>k165 p13 hu
   k49 p5 p6 p14
  have k392:c 41 ≠ 2 → c 14 ≠ 2 → c 32 = 2 → c 13 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k389 hu a0 a3 a4
   let p1:=nn (fun hu=>k391 hu p0 a0 a1 a2 a3)
   let p2:=fun hu=>k93 p1 hu
   let p3:=nn (fun hu=>k11 p2 hu p0)
   let p4:=fun hu=>k112 p3 hu
   let p5:=fun hu=>k99 p1 hu
   let p6:=nn (fun hu=>k52 p5 a4 hu)
   let p7:=fun hu=>k258 hu p6
   let p8:=nn (fun hu=>k50 hu p4 p7)
   let p9:=fun hu=>k259 p8 hu
   let p10:=fun hu=>k322 hu a4 p7
   let p11:=fun hu=>k386 hu p9 p10 p7
   let p12:=nn (fun hu=>k388 hu p11 p9 p10 a0 a3)
   let p13:=fun hu=>k98 hu a2
   k390 p12 p11 a0 p13 a3 a4
  have k393:c 42 = 1 → c 39 ≠ 1 → c 17 ≠ 2 → c 41 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 hu a0
   let p1:=nn (fun hu=>k24 hu p0 a2)
   let p2:=fun hu=>k174 p1 hu
   let p3:=fun hu=>k271 hu
   let p4:=fun hu=>k169 hu a0
   let p5:=nn (fun hu=>k23 p3 p4 hu)
   let p6:=fun hu=>k168 p5 hu
   k53 p2 a1 p6
  have k394:c 41 = 2 → c 32 = 2 → c 31 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k289 a0 hu a3)
   let p1:=fun hu=>k121 p0 hu
   let p2:=fun hu=>k13 hu p0
   let p3:=fun hu=>k331 hu p1 p2
   let p4:=fun hu=>k145 hu a0
   let p5:=nn (fun hu=>k18 a3 hu p4)
   let p6:=fun hu=>k141 p5 hu
   let p7:=fun hu=>k393 hu p6 p1 a0
   let p8:=fun hu=>k360 hu p3 p1 p7
   let p9:=fun hu=>k333 hu p3 p8
   let p10:=nn (fun hu=>k315 a1 a0 a2 hu)
   let p11:=fun hu=>k164 p10 hu
   let p12:=fun hu=>k283 hu
   let p13:=nn (fun hu=>k49 p11 p12 hu)
   let p14:=fun hu=>k255 p13 hu
   let p15:=nn (fun hu=>k60 p9 hu p14)
   let p16:=fun hu=>k252 hu p15
   let p17:=nn (fun hu=>k46 hu p16 p8)
   let p18:=fun hu=>k232 hu p17
   let p19:=fun hu=>k304 hu p7 p8
   let p20:=fun hu=>k341 p10 hu p19
   let p21:=fun hu=>k260 hu p15
   let p22:=nn (fun hu=>k50 p20 p21 hu)
   let p23:=fun hu=>k237 hu p22
   k40 p18 p19 p23
  have k395:c 46 = 0 → c 15 ≠ 0 → c 7 ≠ 2 → c 32 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k259 hu a0
   let p1:=fun hu=>k254 hu a0
   let p2:=fun hu=>k283 hu
   let p3:=nn (fun hu=>k49 p1 p2 hu)
   let p4:=fun hu=>k165 hu p3
   let p5:=nn (fun hu=>k20 a1 hu p4)
   let p6:=fun hu=>k159 p5 hu
   let p7:=fun hu=>k85 hu p3
   let p8:=nn (fun hu=>k346 a3 p6 hu p7)
   let p9:=fun hu=>k93 p8 hu
   let p10:=nn (fun hu=>k11 p9 hu a2)
   let p11:=fun hu=>k112 p10 hu
   let p12:=fun hu=>k99 p8 hu
   let p13:=nn (fun hu=>k52 p12 a4 hu)
   let p14:=fun hu=>k258 hu p13
   k50 p0 p11 p14
  have k396:c 5 ≠ 0 → c 15 ≠ 0 → c 7 ≠ 2 → c 32 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k364 hu a0 a2
   let p1:=nn (fun hu=>k346 a3 hu a0 p0)
   let p2:=fun hu=>k159 hu p1
   let p3:=nn (fun hu=>k20 a1 p2 hu)
   let p4:=fun hu=>k98 hu a3
   let p5:=nn (fun hu=>k7 a0 hu p4)
   let p6:=fun hu=>k79 hu p5
   let p7:=nn (fun hu=>k4 hu p6 p0)
   let p8:=fun hu=>k84 p7 hu
   let p9:=fun hu=>k283 hu
   let p10:=nn (fun hu=>k49 p8 p9 hu)
   k165 p3 p10
  have k397:c 32 = 2 → c 31 ≠ 1 → c 13 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k280 hu
   let p1:=fun hu=>k394 hu a0 a1 a2
   let p2:=nn (fun hu=>k392 p1 hu a0 a2 a3)
   let p3:=fun hu=>k147 p2 hu
   let p4:=nn (fun hu=>k29 hu p0 p3)
   let p5:=fun hu=>k156 hu p4
   let p6:=fun hu=>k389 hu p1 a2 a3
   let p7:=fun hu=>k395 hu p5 p6 a0 a3
   let p8:=nn (fun hu=>k396 hu p5 p6 a0)
   let p9:=fun hu=>k99 p8 hu
   let p10:=nn (fun hu=>k52 p9 a3 hu)
   let p11:=fun hu=>k258 hu p10
   let p12:=fun hu=>k322 hu a3 p11
   let p13:=fun hu=>k386 hu p7 p12 p11
   let p14:=nn (fun hu=>k388 hu p13 p7 p12 p1 a2)
   let p15:=fun hu=>k98 hu a0
   k390 p14 p13 p1 p15 a2 a3
  have k398:c 15 ≠ 2 → c 15 ≠ 0 → c 3 ≠ 2 → c 41 ≠ 2 → c 29 ≠ 0 → c 5 ≠ 0 → c 32 ≠ 2 → c 31 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k381 hu
   let p1:=nn (fun hu=>k20 a1 hu a0)
   let p2:=fun hu=>k159 p1 hu
   let p3:=fun hu=>k321 p2 hu a6
   let p4:=nn (fun hu=>k355 p3 a4 a8 a7 hu a3)
   let p5:=fun hu=>k149 hu p4
   let p6:=nn (fun hu=>k19 p0 p5 hu)
   let p7:=fun hu=>k192 p4 hu
   let p8:=fun hu=>k292 hu a4 p3
   let p9:=fun hu=>k318 hu p7 p3 p8
   let p10:=nn (fun hu=>k42 p9 a7 hu)
   k153 p6 p10
  have k399:c 15 = 2 → c 3 ≠ 2 → c 23 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k165 a0 hu
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k84 hu p2
   let p4:=fun hu=>k160 a0 hu
   let p5:=nn (fun hu=>k32 a2 hu p4)
   let p6:=fun hu=>k82 hu p5
   k4 p3 p6 a1
  have k400:c 41 ≠ 2 → c 29 ≠ 0 → c 23 ≠ 0 → c 5 ≠ 0 → c 31 ≠ 1 → c 13 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k389 hu a0 a5 a6
   let p2:=fun hu=>k364 hu a3 p1
   let p3:=fun hu=>k399 hu p2 a2
   let p4:=nn (fun hu=>k356 a4 a0 p2 hu a5 a3 p3)
   let p5:=fun hu=>k149 hu p4
   let p6:=nn (fun hu=>k19 p0 p5 hu)
   let p7:=fun hu=>k397 hu a4 a5 a6
   let p8:=nn (fun hu=>k398 p3 hu p2 a0 a1 a3 p7 a4 a5)
   let p9:=fun hu=>k156 p8 hu
   let p10:=fun hu=>k280 hu
   let p11:=nn (fun hu=>k29 p9 p10 hu)
   k147 p6 p11
  have k401:c 31 ≠ 1 → c 13 ≠ 0 → c 37 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k246 hu a2
   let p1:=fun hu=>k262 a2 hu
   let p2:=fun hu=>k397 hu a0 a1 p1
   let p3:=nn (fun hu=>k44 hu p0 p2)
   let p4:=fun hu=>k224 hu p3
   let p5:=fun hu=>k198 hu p3
   let p6:=fun hu=>k96 hu p3
   let p7:=nn (fun hu=>k400 hu p4 p5 p6 a0 a1 p1)
   let p8:=fun hu=>k305 hu p7 a0
   let p9:=fun hu=>k279 hu
   let p10:=fun hu=>k186 hu p7
   let p11:=nn (fun hu=>k28 hu p9 p10)
   let p12:=fun hu=>k67 hu p11
   let p13:=nn (fun hu=>k289 p7 hu a1)
   let p14:=fun hu=>k121 p13 hu
   let p15:=fun hu=>k13 hu p13
   let p16:=fun hu=>k331 hu p14 p15
   let p17:=fun hu=>k145 hu p7
   let p18:=nn (fun hu=>k18 a1 hu p17)
   let p19:=fun hu=>k141 p18 hu
   let p20:=fun hu=>k393 hu p19 p14 p7
   let p21:=fun hu=>k360 hu p16 p14 p20
   let p22:=fun hu=>k333 hu p16 p21
   let p23:=fun hu=>k304 hu p20 p21
   let p24:=fun hu=>k319 p23 p8 p12 p2 a0 hu
   let p25:=nn (fun hu=>k60 p22 hu p24)
   let p26:=fun hu=>k260 hu p25
   let p27:=fun hu=>k252 hu p25
   let p28:=nn (fun hu=>k46 hu p27 p21)
   let p29:=fun hu=>k232 hu p28
   let p30:=nn (fun hu=>k40 p29 p23 hu)
   let p31:=fun hu=>k237 p30 hu
   let p32:=nn (fun hu=>k50 hu p26 p31)
   let p33:=nn (fun hu=>k336 p8 p12 hu a0 p32 p23)
   k341 p33 p32 p23
  have k402:c 41 = 2 → c 21 ≠ 2 → c 43 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k269 a0 hu
   let p1:=nn (fun hu=>k57 hu a2 p0)
   let p2:=fun hu=>k191 hu p1
   let p3:=fun hu=>k145 hu a0
   let p4:=nn (fun hu=>k18 a3 hu p3)
   let p5:=fun hu=>k138 p4 hu
   k30 p2 p5 a1
  have k403:c 32 = 0 → c 7 ≠ 2 → c 15 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k96 hu a0
   let p1:=fun hu=>k364 hu p0 a1
   let p2:=fun hu=>k198 hu a0
   k399 a2 p1 p2
  have k404:c 13 ≠ 0 → c 37 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k280 hu
   let p2:=fun hu=>k381 hu
   let p3:=nn (fun hu=>k401 hu a0 a1)
   let p4:=fun hu=>k152 hu p3
   let p5:=nn (fun hu=>k19 p2 p4 hu)
   let p6:=fun hu=>k147 p5 hu
   let p7:=nn (fun hu=>k29 hu p1 p6)
   let p8:=fun hu=>k156 hu p7
   let p9:=fun hu=>k162 hu p3
   let p10:=nn (fun hu=>k20 p8 p9 hu)
   let p11:=fun hu=>k165 p10 hu
   let p12:=nn (fun hu=>k49 hu p0 p11)
   let p13:=fun hu=>k254 p12 hu
   let p14:=fun hu=>k262 a1 hu
   let p15:=fun hu=>k150 p5 hu
   let p16:=fun hu=>k242 p3 hu
   let p17:=fun hu=>k402 hu p15 p16 a0
   let p18:=fun hu=>k389 hu p17 a0 p14
   let p19:=fun hu=>k403 hu p18 p10
   let p20:=fun hu=>k246 hu a1
   let p21:=nn (fun hu=>k44 p19 p20 hu)
   let p22:=nn (fun hu=>k396 hu p8 p18 p21)
   let p23:=fun hu=>k99 p22 hu
   let p24:=nn (fun hu=>k52 p23 p14 hu)
   let p25:=fun hu=>k258 hu p24
   let p26:=fun hu=>k322 hu p14 p25
   let p27:=fun hu=>k386 hu p13 p26 p25
   let p28:=nn (fun hu=>k388 hu p27 p13 p26 p17 a0)
   let p29:=fun hu=>k98 hu p21
   k390 p28 p27 p17 p29 a0 p14
  have k405:c 39 = 1 → c 33 ≠ 2 → c 46 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu a3 a1
   let p1:=fun hu=>k271 hu
   let p2:=fun hu=>k167 hu a0
   let p3:=nn (fun hu=>k23 p1 p2 hu)
   let p4:=fun hu=>k170 p3 hu
   let p5:=nn (fun hu=>k56 hu p0 p4)
   let p6:=fun hu=>k177 hu p5
   let p7:=fun hu=>k175 hu a0
   let p8:=nn (fun hu=>k24 p6 p7 hu)
   let p9:=nn (fun hu=>k387 hu p6 a1 a2 a3)
   k173 p8 p9
  have k406:c 7 ≠ 2 → c 5 = 0 → c 15 ≠ 0 → c 32 = 2 → c 37 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k404 hu a4)
   let p1:=fun hu=>k137 p0 hu
   let p2:=fun hu=>k382 hu
   let p3:=fun hu=>k140 p0 hu
   let p4:=fun hu=>k262 a4 hu
   let p5:=fun hu=>k395 hu a2 a0 a3 p4
   let p6:=fun hu=>k99 a1 hu
   let p7:=nn (fun hu=>k52 p6 p4 hu)
   let p8:=fun hu=>k258 hu p7
   let p9:=fun hu=>k322 hu p4 p8
   let p10:=fun hu=>k386 hu p5 p9 p8
   let p11:=fun hu=>k405 hu p10 p5 p9
   let p12:=nn (fun hu=>k53 p3 p11 hu)
   let p13:=fun hu=>k218 hu p12
   let p14:=nn (fun hu=>k36 p2 hu p13)
   let p15:=fun hu=>k189 hu p14
   let p16:=nn (fun hu=>k30 p1 p15 hu)
   let p17:=fun hu=>k150 hu p16
   let p18:=fun hu=>k298 hu a2 p17
   let p19:=fun hu=>k93 a1 hu
   let p20:=nn (fun hu=>k11 p19 hu a0)
   let p21:=fun hu=>k112 p20 hu
   let p22:=nn (fun hu=>k50 hu p21 p8)
   k339 p18 p22 p0 p9 p17
  have k407:c 5 = 0 → c 15 ≠ 0 → c 32 = 2 → c 43 ≠ 1 → c 37 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k8 a0 hu
   let p1:=fun hu=>k9 a0 hu
   let p2:=nn (fun hu=>k404 hu a4)
   let p3:=fun hu=>k137 p2 hu
   let p4:=fun hu=>k382 hu
   let p5:=fun hu=>k140 p2 hu
   let p6:=fun hu=>k278 hu
   let p7:=nn (fun hu=>k406 hu a0 a1 a2 a4)
   let p8:=fun hu=>k108 p7 hu
   let p9:=nn (fun hu=>k17 hu p6 p8)
   let p10:=fun hu=>k135 p9 hu
   let p11:=fun hu=>k262 a4 hu
   let p12:=fun hu=>k113 p7 hu
   let p13:=fun hu=>k322 hu p11 p12
   let p14:=fun hu=>k386 hu p10 p13 p12
   let p15:=fun hu=>k405 hu p14 p10 p13
   let p16:=nn (fun hu=>k53 p5 p15 hu)
   let p17:=fun hu=>k218 hu p16
   let p18:=nn (fun hu=>k36 p4 hu p17)
   let p19:=fun hu=>k189 hu p18
   let p20:=nn (fun hu=>k30 p3 p19 hu)
   let p21:=fun hu=>k150 hu p20
   let p22:=fun hu=>k298 hu a1 p21
   let p23:=fun hu=>k338 hu p22 p2 p21
   let p24:=fun hu=>k337 hu p22 p2 p21
   k314 p0 p1 p23 p13 p24 p22 a1 p12
  have k408:c 15 ≠ 0 → c 32 = 2 → c 43 ≠ 1 → c 37 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k404 hu a3)
   let p1:=fun hu=>k137 p0 hu
   let p2:=fun hu=>k382 hu
   let p3:=fun hu=>k140 p0 hu
   let p4:=fun hu=>k278 hu
   let p5:=fun hu=>k407 hu a0 a1 a2 a3
   let p6:=nn (fun hu=>k396 p5 a0 hu a1)
   let p7:=fun hu=>k108 p6 hu
   let p8:=nn (fun hu=>k17 hu p4 p7)
   let p9:=fun hu=>k135 p8 hu
   let p10:=fun hu=>k262 a3 hu
   let p11:=fun hu=>k113 p6 hu
   let p12:=fun hu=>k322 hu p10 p11
   let p13:=fun hu=>k386 hu p9 p12 p11
   let p14:=fun hu=>k405 hu p13 p9 p12
   let p15:=nn (fun hu=>k53 p3 p14 hu)
   let p16:=fun hu=>k218 hu p15
   let p17:=nn (fun hu=>k36 p2 hu p16)
   let p18:=fun hu=>k189 hu p17
   let p19:=nn (fun hu=>k30 p1 p18 hu)
   let p20:=fun hu=>k150 hu p19
   let p21:=fun hu=>k298 hu a0 p20
   let p22:=fun hu=>k338 hu p21 p0 p20
   let p23:=fun hu=>k337 hu p21 p0 p20
   let p24:=nn (fun hu=>k309 a1 hu p22 p23)
   k317 p24 p23 p21 a0
  have k409:c 32 = 2 → c 43 ≠ 1 → c 37 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k271 hu
   let p1:=nn (fun hu=>k404 hu a2)
   let p2:=fun hu=>k140 p1 hu
   let p3:=fun hu=>k137 p1 hu
   let p4:=fun hu=>k381 hu
   let p5:=nn (fun hu=>k408 hu a0 a1 a2)
   let p6:=fun hu=>k156 p5 hu
   let p7:=fun hu=>k280 hu
   let p8:=nn (fun hu=>k29 p6 p7 hu)
   let p9:=fun hu=>k147 hu p8
   let p10:=nn (fun hu=>k19 p4 hu p9)
   let p11:=fun hu=>k149 p10 hu
   let p12:=nn (fun hu=>k30 p3 p11 hu)
   let p13:=fun hu=>k190 p12 hu
   let p14:=fun hu=>k301 hu p2 p13
   let p15:=nn (fun hu=>k23 p0 hu p14)
   let p16:=fun hu=>k169 p15 hu
   let p17:=nn (fun hu=>k347 p2 hu p13)
   let p18:=fun hu=>k176 hu p17
   let p19:=fun hu=>k116 hu p1
   let p20:=fun hu=>k331 hu p18 p19
   let p21:=fun hu=>k360 hu p20 p18 p16
   let p22:=fun hu=>k304 hu p16 p21
   let p23:=fun hu=>k158 p5 hu
   let p24:=fun hu=>k200 hu a0
   let p25:=nn (fun hu=>k32 p23 hu p24)
   let p26:=fun hu=>k82 hu p25
   let p27:=fun hu=>k164 p5 hu
   let p28:=fun hu=>k283 hu
   let p29:=nn (fun hu=>k49 p27 p28 hu)
   let p30:=fun hu=>k85 hu p29
   let p31:=nn (fun hu=>k4 hu p26 p30)
   let p32:=fun hu=>k98 hu a0
   let p33:=nn (fun hu=>k335 p31 p32 hu)
   let p34:=fun hu=>k109 p33 hu
   let p35:=fun hu=>k382 hu
   let p36:=nn (fun hu=>k36 p35 hu p13)
   let p37:=fun hu=>k214 p36 hu
   let p38:=nn (fun hu=>k37 p34 p37 hu)
   let p39:=fun hu=>k223 p38 hu
   let p40:=nn (fun hu=>k40 hu p22 p39)
   let p41:=fun hu=>k232 p40 hu
   let p42:=fun hu=>k333 hu p20 p21
   let p43:=fun hu=>k255 p29 hu
   let p44:=nn (fun hu=>k60 p42 hu p43)
   let p45:=fun hu=>k252 hu p44
   k46 p41 p45 p21
  have k410:c 15 = 0 → c 13 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k140 a1 hu
   let p1:=fun hu=>k137 a1 hu
   let p2:=fun hu=>k381 hu
   let p3:=fun hu=>k156 a0 hu
   let p4:=fun hu=>k280 hu
   let p5:=nn (fun hu=>k29 p3 p4 hu)
   let p6:=fun hu=>k147 hu p5
   let p7:=nn (fun hu=>k19 p2 hu p6)
   let p8:=fun hu=>k149 p7 hu
   let p9:=nn (fun hu=>k30 p1 p8 hu)
   let p10:=fun hu=>k190 p9 hu
   let p11:=nn (fun hu=>k347 p0 hu p10)
   let p12:=fun hu=>k176 hu p11
   let p13:=fun hu=>k116 hu a1
   let p14:=fun hu=>k331 hu p12 p13
   let p15:=fun hu=>k271 hu
   let p16:=fun hu=>k301 hu p0 p10
   let p17:=nn (fun hu=>k23 p15 hu p16)
   let p18:=fun hu=>k169 p17 hu
   let p19:=fun hu=>k360 hu p14 p12 p18
   let p20:=fun hu=>k333 hu p14 p19
   let p21:=fun hu=>k164 a0 hu
   let p22:=fun hu=>k283 hu
   let p23:=nn (fun hu=>k49 p21 p22 hu)
   let p24:=fun hu=>k255 p23 hu
   let p25:=nn (fun hu=>k60 p20 hu p24)
   let p26:=fun hu=>k252 hu p25
   let p27:=nn (fun hu=>k46 hu p26 p19)
   let p28:=fun hu=>k232 hu p27
   let p29:=fun hu=>k304 hu p18 p19
   let p30:=fun hu=>k152 p7 hu
   let p31:=fun hu=>k339 p30 hu a1 p29 p6
   let p32:=fun hu=>k260 hu p25
   let p33:=nn (fun hu=>k50 p31 p32 hu)
   let p34:=fun hu=>k237 hu p33
   k40 p28 p29 p34
  have k411:c 46 ≠ 0 → c 30 ≠ 1 → c 33 ≠ 2 → c 32 ≠ 2 → c 13 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k410 hu a4
   let p1:=fun hu=>k137 a4 hu
   let p2:=fun hu=>k382 hu
   let p3:=fun hu=>k140 a4 hu
   let p4:=fun hu=>k405 hu a2 a0 a1
   let p5:=nn (fun hu=>k53 p3 p4 hu)
   let p6:=fun hu=>k218 hu p5
   let p7:=nn (fun hu=>k36 p2 hu p6)
   let p8:=fun hu=>k189 hu p7
   let p9:=nn (fun hu=>k30 p1 p8 hu)
   let p10:=fun hu=>k150 hu p9
   let p11:=fun hu=>k298 hu p0 p10
   let p12:=fun hu=>k337 hu p11 a4 p10
   let p13:=fun hu=>k338 hu p11 a4 p10
   let p14:=fun hu=>k319 a1 p12 p13 a3 p11 hu
   let p15:=nn (fun hu=>k60 a0 hu p14)
   let p16:=fun hu=>k252 hu p15
   let p17:=nn (fun hu=>k46 hu p16 a2)
   let p18:=fun hu=>k232 hu p17
   let p19:=fun hu=>k339 p11 hu a4 a1 p10
   let p20:=fun hu=>k260 hu p15
   let p21:=nn (fun hu=>k50 p19 p20 hu)
   let p22:=fun hu=>k237 hu p21
   k40 p18 a1 p22
  have k412:c 46 = 0 → c 33 ≠ 2 → c 29 ≠ 0 → c 32 ≠ 2 → c 43 ≠ 1 → c 13 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k137 a5 hu
   let p2:=fun hu=>k140 a5 hu
   let p3:=nn (fun hu=>k333 a0 hu a1)
   let p4:=fun hu=>k116 hu a5
   let p5:=nn (fun hu=>k331 p3 hu p4)
   let p6:=fun hu=>k176 p5 hu
   let p7:=nn (fun hu=>k347 p2 p6 hu)
   let p8:=fun hu=>k190 hu p7
   let p9:=nn (fun hu=>k30 p1 hu p8)
   let p10:=fun hu=>k149 hu p9
   let p11:=fun hu=>k410 hu a5
   let p12:=fun hu=>k254 hu a0
   let p13:=fun hu=>k283 hu
   let p14:=nn (fun hu=>k49 p12 p13 hu)
   let p15:=fun hu=>k165 hu p14
   let p16:=nn (fun hu=>k20 p11 hu p15)
   let p17:=fun hu=>k159 p16 hu
   let p18:=fun hu=>k321 p17 hu a3
   let p19:=fun hu=>k292 hu a2 p18
   let p20:=fun hu=>k318 hu a4 p18 p19
   let p21:=fun hu=>k162 p16 hu
   let p22:=nn (fun hu=>k42 p20 p21 hu)
   let p23:=fun hu=>k153 hu p22
   k19 p0 p10 p23
  have k413:c 33 ≠ 2 → c 29 ≠ 0 → c 23 ≠ 0 → c 5 ≠ 0 → c 32 ≠ 2 → c 43 ≠ 1 → c 13 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k410 hu a6
   let p2:=fun hu=>k412 hu a0 a1 a4 a5 a6
   let p3:=nn (fun hu=>k411 p2 hu a0 a4 a6)
   let p4:=fun hu=>k371 a3 hu p3
   let p5:=fun hu=>k399 hu p4 a2
   let p6:=nn (fun hu=>k20 p1 hu p5)
   let p7:=fun hu=>k159 p6 hu
   let p8:=fun hu=>k321 p7 hu a4
   let p9:=fun hu=>k292 hu a1 p8
   let p10:=fun hu=>k318 hu a5 p8 p9
   let p11:=fun hu=>k162 p6 hu
   let p12:=nn (fun hu=>k42 p10 p11 hu)
   let p13:=fun hu=>k153 hu p12
   let p14:=nn (fun hu=>k19 p0 hu p13)
   let p15:=fun hu=>k137 a6 hu
   let p16:=fun hu=>k271 hu
   let p17:=nn (fun hu=>k304 p3 hu a0)
   let p18:=fun hu=>k169 hu p17
   let p19:=nn (fun hu=>k23 p16 p18 hu)
   let p20:=fun hu=>k140 a6 hu
   let p21:=nn (fun hu=>k301 p19 p20 hu)
   let p22:=fun hu=>k190 hu p21
   let p23:=nn (fun hu=>k30 p15 hu p22)
   k149 p14 p23
  have k414:c 27 ≠ 2 → c 33 = 2 → c 13 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k140 a2 hu
   let p1:=nn (fun hu=>k347 p0 hu a0)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k116 hu a2
   let p4:=fun hu=>k331 hu p2 p3
   let p5:=fun hu=>k271 hu
   let p6:=fun hu=>k301 hu p0 a0
   let p7:=nn (fun hu=>k23 p5 hu p6)
   let p8:=fun hu=>k169 p7 hu
   k360 a1 p4 p2 p8
  have k415:c 15 = 1 → c 31 ≠ 2 → c 29 ≠ 0 → c 32 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=nn (fun hu=>k42 hu p0 a1)
   let p2:=fun hu=>k159 a0 hu
   let p3:=fun hu=>k321 p2 hu a3
   let p4:=fun hu=>k292 hu a2 p3
   k318 p1 a4 p3 p4
  have k416:c 43 ≠ 1 → c 37 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k246 hu a1
   let p1:=fun hu=>k409 hu a0 a1
   let p2:=nn (fun hu=>k44 hu p0 p1)
   let p3:=fun hu=>k224 hu p2
   let p4:=fun hu=>k198 hu p2
   let p5:=fun hu=>k96 hu p2
   let p6:=nn (fun hu=>k404 hu a1)
   let p7:=nn (fun hu=>k413 hu p3 p4 p5 p1 a0 p6)
   let p8:=fun hu=>k283 hu
   let p9:=fun hu=>k410 hu p6
   let p10:=fun hu=>k381 hu
   let p11:=fun hu=>k137 p6 hu
   let p12:=nn (fun hu=>k414 hu p7 p6)
   let p13:=fun hu=>k190 hu p12
   let p14:=nn (fun hu=>k30 p11 hu p13)
   let p15:=fun hu=>k149 hu p14
   let p16:=nn (fun hu=>k19 p10 p15 hu)
   let p17:=fun hu=>k153 p16 hu
   let p18:=fun hu=>k415 hu p17 p3 p1 a0
   let p19:=nn (fun hu=>k20 p9 p18 hu)
   let p20:=fun hu=>k165 p19 hu
   let p21:=nn (fun hu=>k49 hu p8 p20)
   let p22:=fun hu=>k254 p21 hu
   let p23:=fun hu=>k262 a1 hu
   let p24:=nn (fun hu=>k403 p2 hu p19)
   let p25:=fun hu=>k113 p24 hu
   let p26:=fun hu=>k322 hu p23 p25
   k386 p7 p22 p26 p25
  have k417:c 37 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k404 hu a0)
   let p1:=fun hu=>k140 p0 hu
   let p2:=fun hu=>k137 p0 hu
   let p3:=nn (fun hu=>k416 hu a0)
   let p4:=fun hu=>k192 hu p3
   let p5:=nn (fun hu=>k30 p2 p4 hu)
   let p6:=fun hu=>k190 p5 hu
   let p7:=nn (fun hu=>k347 p1 hu p6)
   let p8:=fun hu=>k176 hu p7
   let p9:=fun hu=>k116 hu p0
   let p10:=fun hu=>k331 hu p8 p9
   let p11:=fun hu=>k414 p6 hu p0
   let p12:=fun hu=>k333 hu p10 p11
   let p13:=fun hu=>k143 p0 hu
   let p14:=fun hu=>k268 hu p3
   let p15:=nn (fun hu=>k55 p13 p14 hu)
   let p16:=fun hu=>k308 hu p15 p6
   let p17:=fun hu=>k304 hu p16 p11
   let p18:=fun hu=>k242 hu p3
   let p19:=fun hu=>k410 hu p0
   let p20:=fun hu=>k315 hu p15 p18 p19
   k411 p12 p17 p11 p20 p0
  have k418:c 37 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k273 hu
   let p1:=fun hu=>k417 hu
   k51 p0 p1 a0
  have k419:c 32 = 2 → False :=fun a0=>
   let p0:=fun hu=>k247 a0 hu
   k418 p0
  have k420:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k263 hu a0
   k418 p0
  have k421:c 40 = 2 → False :=fun a0=>
   let p0:=fun hu=>k264 hu a0
   k418 p0
  have k422:c 40 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k421 hu
   k54 a0 p0 p1
  have k423:c 18 = 0 → False :=fun a0=>
   let p0:=fun hu=>k183 a0 hu
   k422 p0
  have k424:c 29 = 0 → False :=fun a0=>
   let p0:=fun hu=>k230 a0 hu
   k422 p0
  have k425:c 13 ≠ 0 → c 41 = 2 → c 34 ≠ 2 → c 15 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k423 hu
   let p1:=nn (fun hu=>k289 a1 hu a0)
   let p2:=fun hu=>k121 p1 hu
   let p3:=fun hu=>k145 hu a1
   let p4:=nn (fun hu=>k18 a0 hu p3)
   let p5:=fun hu=>k141 p4 hu
   let p6:=fun hu=>k393 hu p5 p2 a1
   let p7:=fun hu=>k360 hu p0 p2 p6
   let p8:=fun hu=>k333 hu p0 p7
   let p9:=fun hu=>k304 hu p6 p7
   let p10:=fun hu=>k279 hu
   let p11:=fun hu=>k186 hu a1
   let p12:=nn (fun hu=>k28 hu p10 p11)
   let p13:=fun hu=>k67 hu p12
   let p14:=fun hu=>k315 hu a1 a4 a3
   let p15:=fun hu=>k319 p9 a2 p13 p14 a4 hu
   let p16:=nn (fun hu=>k60 p8 hu p15)
   let p17:=fun hu=>k252 hu p16
   let p18:=nn (fun hu=>k46 hu p17 p7)
   let p19:=fun hu=>k232 hu p18
   let p20:=fun hu=>k420 hu
   let p21:=fun hu=>k311 hu p20 p9
   let p22:=fun hu=>k260 hu p16
   let p23:=nn (fun hu=>k50 p21 p22 hu)
   let p24:=fun hu=>k237 hu p23
   k40 p19 p9 p24
  have k426:c 23 ≠ 1 → c 15 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k423 hu
   let p1:=fun hu=>k424 hu
   let p2:=nn (fun hu=>k418 hu)
   let p3:=fun hu=>k287 hu p2 a0
   let p4:=fun hu=>k292 hu p1 p3
   let p5:=fun hu=>k293 p4 p3 hu a0 a1
   let p6:=fun hu=>k268 hu a2
   let p7:=nn (fun hu=>k55 p5 p6 hu)
   let p8:=fun hu=>k242 hu a2
   let p9:=nn (fun hu=>k425 hu p7 p3 a1 p8)
   let p10:=fun hu=>k137 p9 hu
   let p11:=fun hu=>k192 hu a2
   let p12:=nn (fun hu=>k30 p10 p11 hu)
   let p13:=fun hu=>k190 p12 hu
   let p14:=fun hu=>k414 p13 hu p9
   let p15:=fun hu=>k333 hu p0 p14
   let p16:=fun hu=>k308 hu p7 p13
   let p17:=fun hu=>k304 hu p16 p14
   let p18:=fun hu=>k419 hu
   k411 p15 p17 p14 p18 p9
  have k427:c 15 ≠ 0 → c 43 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k426 hu a0 a1)
   let p1:=fun hu=>k199 p0 hu
   let p2:=fun hu=>k419 hu
   let p3:=nn (fun hu=>k44 hu p1 p2)
   let p4:=fun hu=>k96 hu p3
   let p5:=fun hu=>k159 hu p0
   let p6:=nn (fun hu=>k20 a0 p5 hu)
   let p7:=fun hu=>k33 hu p0
   let p8:=nn (fun hu=>k399 p6 hu p7)
   let p9:=fun hu=>k80 p8 hu
   let p10:=nn (fun hu=>k7 p4 hu p9)
   let p11:=nn (fun hu=>k403 p3 hu p6)
   let p12:=fun hu=>k242 hu a1
   let p13:=nn (fun hu=>k317 p0 hu p12 a0)
   let p14:=fun hu=>k305 p13 hu p12
   let p15:=fun hu=>k268 hu a1
   let p16:=nn (fun hu=>k55 hu p15 p14)
   let p17:=fun hu=>k143 hu p16
   let p18:=nn (fun hu=>k389 p11 p14 p17 hu)
   k100 p10 p18
  have k428:c 43 = 1 → False :=fun a0=>
   let p0:=fun hu=>k423 hu
   let p1:=nn (fun hu=>k427 hu a0)
   let p2:=fun hu=>k161 p1 hu
   let p3:=fun hu=>k242 hu a0
   let p4:=nn (fun hu=>k42 p2 p3 hu)
   let p5:=fun hu=>k240 p4 hu
   let p6:=fun hu=>k424 hu
   let p7:=fun hu=>k410 p1 hu
   let p8:=fun hu=>k192 hu a0
   let p9:=nn (fun hu=>k355 p5 p6 p7 p3 p8 hu)
   let p10:=nn (fun hu=>k289 p9 hu p7)
   let p11:=fun hu=>k121 p10 hu
   let p12:=fun hu=>k145 hu p9
   let p13:=nn (fun hu=>k18 p7 hu p12)
   let p14:=fun hu=>k141 p13 hu
   let p15:=fun hu=>k393 hu p14 p11 p9
   let p16:=fun hu=>k360 hu p0 p11 p15
   let p17:=fun hu=>k333 hu p0 p16
   let p18:=fun hu=>k164 p1 hu
   let p19:=fun hu=>k283 hu
   let p20:=nn (fun hu=>k49 p18 p19 hu)
   let p21:=fun hu=>k255 p20 hu
   let p22:=nn (fun hu=>k60 p17 hu p21)
   let p23:=fun hu=>k252 hu p22
   let p24:=nn (fun hu=>k46 hu p23 p16)
   let p25:=fun hu=>k232 hu p24
   let p26:=fun hu=>k304 hu p15 p16
   let p27:=fun hu=>k420 hu
   let p28:=fun hu=>k311 hu p27 p26
   let p29:=fun hu=>k260 hu p22
   let p30:=nn (fun hu=>k50 p28 p29 hu)
   let p31:=fun hu=>k237 hu p30
   k40 p25 p26 p31
  have k429:c 15 = 0 → False :=fun a0=>
   let p0:=fun hu=>k423 hu
   let p1:=fun hu=>k161 a0 hu
   let p2:=fun hu=>k381 hu
   let p3:=fun hu=>k156 a0 hu
   let p4:=fun hu=>k280 hu
   let p5:=nn (fun hu=>k29 p3 p4 hu)
   let p6:=fun hu=>k147 hu p5
   let p7:=nn (fun hu=>k19 p2 hu p6)
   let p8:=fun hu=>k152 p7 hu
   let p9:=nn (fun hu=>k42 p1 p8 hu)
   let p10:=fun hu=>k240 p9 hu
   let p11:=fun hu=>k424 hu
   let p12:=fun hu=>k410 a0 hu
   let p13:=fun hu=>k149 p7 hu
   let p14:=nn (fun hu=>k355 p10 p11 p12 p8 p13 hu)
   let p15:=nn (fun hu=>k289 p14 hu p12)
   let p16:=fun hu=>k121 p15 hu
   let p17:=fun hu=>k428 hu
   let p18:=nn (fun hu=>k402 p14 hu p17 p12)
   let p19:=fun hu=>k190 p18 hu
   let p20:=fun hu=>k308 hu p14 p19
   let p21:=fun hu=>k360 hu p0 p16 p20
   let p22:=fun hu=>k333 hu p0 p21
   let p23:=fun hu=>k164 a0 hu
   let p24:=fun hu=>k283 hu
   let p25:=nn (fun hu=>k49 p23 p24 hu)
   let p26:=fun hu=>k255 p25 hu
   let p27:=nn (fun hu=>k60 p22 hu p26)
   let p28:=fun hu=>k252 hu p27
   let p29:=nn (fun hu=>k46 hu p28 p21)
   let p30:=fun hu=>k232 hu p29
   let p31:=fun hu=>k304 hu p20 p21
   let p32:=fun hu=>k420 hu
   let p33:=fun hu=>k311 hu p32 p31
   let p34:=fun hu=>k260 hu p27
   let p35:=nn (fun hu=>k50 p33 p34 hu)
   let p36:=fun hu=>k237 hu p35
   k40 p30 p31 p36
  have k430:c 34 ≠ 2 → c 31 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k428 hu
   let p2:=fun hu=>k424 hu
   let p3:=fun hu=>k292 hu p2 a0
   let p4:=fun hu=>k318 hu p1 a0 p3
   let p5:=nn (fun hu=>k42 p4 a1 hu)
   let p6:=fun hu=>k153 hu p5
   let p7:=nn (fun hu=>k19 p0 hu p6)
   let p8:=fun hu=>k429 hu
   let p9:=fun hu=>k425 a2 hu a0 p8 a1
   let p10:=nn (fun hu=>k355 a0 p2 a2 a1 hu p9)
   k149 p7 p10
  have k431:c 31 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k430 hu a0 a1)
   let p1:=nn (fun hu=>k418 hu)
   let p2:=nn (fun hu=>k287 p0 p1 hu)
   let p3:=fun hu=>k199 p2 hu
   let p4:=fun hu=>k419 hu
   let p5:=nn (fun hu=>k44 hu p3 p4)
   let p6:=fun hu=>k96 hu p5
   let p7:=fun hu=>k429 hu
   let p8:=fun hu=>k240 hu p0
   let p9:=fun hu=>k424 hu
   let p10:=fun hu=>k428 hu
   let p11:=fun hu=>k415 hu p8 p9 p4 p10
   let p12:=nn (fun hu=>k20 p7 p11 hu)
   let p13:=fun hu=>k33 hu p2
   let p14:=nn (fun hu=>k399 p12 hu p13)
   let p15:=fun hu=>k80 p14 hu
   let p16:=nn (fun hu=>k7 p6 hu p15)
   let p17:=nn (fun hu=>k364 p14 p6 hu)
   let p18:=fun hu=>k305 p0 hu a0
   let p19:=nn (fun hu=>k389 p17 p18 a1 hu)
   k100 p16 p19
  have k432:c 23 = 1 → c 13 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=fun hu=>k419 hu
   let p2:=nn (fun hu=>k44 hu p0 p1)
   let p3:=fun hu=>k429 hu
   let p4:=fun hu=>k159 hu a0
   let p5:=nn (fun hu=>k20 p3 p4 hu)
   let p6:=nn (fun hu=>k403 p2 hu p5)
   let p7:=nn (fun hu=>k431 hu a1)
   let p8:=nn (fun hu=>k298 p7 p3 hu)
   let p9:=fun hu=>k150 p8 hu
   let p10:=fun hu=>k428 hu
   let p11:=fun hu=>k402 hu p9 p10 a1
   let p12:=fun hu=>k96 hu p2
   let p13:=fun hu=>k33 hu a0
   let p14:=nn (fun hu=>k399 p5 hu p13)
   let p15:=fun hu=>k80 p14 hu
   let p16:=nn (fun hu=>k7 p12 hu p15)
   let p17:=fun hu=>k100 p16 hu
   k389 p6 p11 a1 p17
  have k433:c 13 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k431 hu a0)
   let p1:=fun hu=>k239 p0 hu
   let p2:=nn (fun hu=>k418 hu)
   let p3:=fun hu=>k432 hu a0
   let p4:=fun hu=>k287 hu p2 p3
   let p5:=nn (fun hu=>k48 hu p1 p4)
   let p6:=fun hu=>k201 hu p5
   let p7:=fun hu=>k429 hu
   let p8:=fun hu=>k162 hu p0
   let p9:=nn (fun hu=>k20 p7 p8 hu)
   let p10:=fun hu=>k160 p9 hu
   k32 p6 p3 p10
  have k434:c 21 = 0 → False :=fun a0=>
   let p0:=fun hu=>k137 hu a0
   k433 p0
  have k435:c 39 = 0 → False :=fun a0=>
   let p0:=fun hu=>k140 hu a0
   k433 p0
  have k436:c 15 = 2 → c 23 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k22 hu a0
   let p1:=fun hu=>k427 p0 hu
   let p2:=fun hu=>k424 hu
   let p3:=fun hu=>k292 hu p2 a2
   let p4:=fun hu=>k318 hu p1 a2 p3
   let p5:=fun hu=>k163 a0 hu
   let p6:=nn (fun hu=>k42 p4 hu p5)
   let p7:=fun hu=>k160 a0 hu
   let p8:=nn (fun hu=>k32 hu a1 p7)
   let p9:=fun hu=>k201 p8 hu
   let p10:=nn (fun hu=>k48 p9 hu a2)
   k239 p6 p10
  have k437:c 27 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k423 hu
   let p1:=nn (fun hu=>k433 hu)
   let p2:=fun hu=>k414 a0 hu p1
   let p3:=fun hu=>k333 hu p0 p2
   let p4:=fun hu=>k271 hu
   let p5:=fun hu=>k435 hu
   let p6:=fun hu=>k301 hu p5 a0
   let p7:=nn (fun hu=>k23 p4 hu p6)
   let p8:=fun hu=>k169 p7 hu
   let p9:=fun hu=>k304 hu p8 p2
   let p10:=fun hu=>k419 hu
   k411 p3 p9 p2 p10 p1
  have k438:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k190 a0 hu
   k437 p0
  have k439:c 39 = 2 → False :=fun a0=>
   let p0:=fun hu=>k218 hu a0
   k437 p0
  have k440:c 21 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k434 hu
   let p1:=fun hu=>k438 hu
   k30 p0 a0 p1
  have k441:c 39 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k435 hu
   let p1:=fun hu=>k439 hu
   k53 p0 a0 p1
  have k442:c 14 = 1 → False :=fun a0=>
   let p0:=fun hu=>k149 a0 hu
   k440 p0
  have k443:c 14 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k442 hu
   k19 p0 p1 a0
  have k444:c 31 = 2 → False :=fun a0=>
   let p0:=fun hu=>k153 hu a0
   k443 p0
  have k445:c 15 = 1 → False :=fun a0=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=fun hu=>k444 hu
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k21 hu a0
   let p4:=fun hu=>k427 p3 hu
   let p5:=nn (fun hu=>k418 hu)
   let p6:=fun hu=>k159 a0 hu
   let p7:=fun hu=>k287 hu p5 p6
   let p8:=fun hu=>k424 hu
   let p9:=fun hu=>k292 hu p8 p7
   k318 p2 p4 p7 p9
  have k446:c 15 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k429 hu
   let p1:=fun hu=>k445 hu
   k20 p0 p1 a0
  have k447:c 35 = 2 → False :=fun a0=>
   let p0:=fun hu=>k165 hu a0
   k446 p0
  have k448:c 35 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k447 hu
   k49 a0 p0 p1
  have k449:c 3 = 0 → False :=fun a0=>
   let p0:=fun hu=>k5 a0 hu
   let p1:=fun hu=>k81 a0 hu
   let p2:=fun hu=>k399 hu p0 p1
   k446 p2
  have k450:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k254 hu a0
   k448 p0
  have k451:c 23 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k441 hu)
   let p1:=fun hu=>k450 hu
   let p2:=fun hu=>k199 a0 hu
   let p3:=fun hu=>k419 hu
   let p4:=nn (fun hu=>k44 hu p2 p3)
   let p5:=fun hu=>k96 hu p4
   let p6:=fun hu=>k449 hu
   let p7:=fun hu=>k82 hu a0
   let p8:=nn (fun hu=>k4 p6 p7 hu)
   let p9:=fun hu=>k371 p5 p8 hu
   let p10:=nn (fun hu=>k405 p0 hu p1 p9)
   let p11:=nn (fun hu=>k364 p8 p5 hu)
   let p12:=fun hu=>k113 p11 hu
   k386 p10 p1 p9 p12
  have k452:c 34 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k418 hu)
   let p1:=fun hu=>k451 hu
   k287 a0 p0 p1
  have k453:False :=
   let p0:=nn (fun hu=>k446 hu)
   let p1:=fun hu=>k451 hu
   let p2:=fun hu=>k452 hu
   k436 p0 p1 p2
  exact k453
