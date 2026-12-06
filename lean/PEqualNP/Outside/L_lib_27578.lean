import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27578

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

end PEqualNP.Outside.L_lib_27578

open PEqualNP.Outside.L_lib_27578 in
theorem PEqualNP.Outside.L_lib_27578 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 7), (0, 21), (0, 27), (0, 30), (1, 2), (1, 12), (1, 16), (1, 23), (2, 13), (2, 15), (3, 6), (3, 10), (3, 19), (3, 47), (4, 22), (4, 24), (4, 32), (4, 41), (5, 11), (5, 22), (5, 25), (5, 28), (5, 33), (5, 34), (5, 41), (6, 13), (6, 15), (7, 36), (7, 42), (7, 46), (8, 11), (8, 26), (8, 29), (8, 33), (9, 14), (9, 17), (9, 40), (9, 43), (10, 13), (10, 14), (10, 43), (11, 45), (12, 15), (12, 46), (13, 23), (14, 18), (14, 19), (15, 17), (15, 21), (15, 27), (15, 35), (15, 38), (15, 40), (15, 44), (15, 47), (16, 20), (16, 36), (16, 46), (17, 18), (18, 27), (18, 30), (19, 24), (19, 30), (20, 23), (20, 31), (20, 39), (21, 46), (22, 26), (23, 43), (24, 25), (24, 34), (24, 38), (24, 42), (25, 29), (26, 28), (26, 32), (28, 29), (29, 45), (30, 42), (31, 35), (31, 40), (31, 43), (32, 33), (32, 34), (35, 39), (36, 37), (36, 39), (37, 38), (37, 42), (37, 44), (39, 44), (41, 45), (45, 47)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 2) (col0 15) (col0 n)
  have h : ∀ e ∈ [(0, 7), (0, 21), (0, 27), (0, 30), (1, 2), (1, 12), (1, 16), (1, 23), (2, 13), (2, 15), (3, 6), (3, 10), (3, 19), (3, 47), (4, 22), (4, 24), (4, 32), (4, 41), (5, 11), (5, 22), (5, 25), (5, 28), (5, 33), (5, 34), (5, 41), (6, 13), (6, 15), (7, 36), (7, 42), (7, 46), (8, 11), (8, 26), (8, 29), (8, 33), (9, 14), (9, 17), (9, 40), (9, 43), (10, 13), (10, 14), (10, 43), (11, 45), (12, 15), (12, 46), (13, 23), (14, 18), (14, 19), (15, 17), (15, 21), (15, 27), (15, 35), (15, 38), (15, 40), (15, 44), (15, 47), (16, 20), (16, 36), (16, 46), (17, 18), (18, 27), (18, 30), (19, 24), (19, 30), (20, 23), (20, 31), (20, 39), (21, 46), (22, 26), (23, 43), (24, 25), (24, 34), (24, 38), (24, 42), (25, 29), (26, 28), (26, 32), (28, 29), (29, 45), (30, 42), (31, 35), (31, 40), (31, 43), (32, 33), (32, 34), (35, 39), (36, 37), (36, 39), (37, 38), (37, 42), (37, 44), (39, 44), (41, 45), (45, 47)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 2) (col0 15) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 2 = 0 := perm_left (col0 2) (col0 15)
  have cv0 : c 15 = 1 := perm_right (col0 2) (col0 15) h_uv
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
  have e92 := (peel h).1
  have k0 : c 2 ≠ 0 → False := fun h => h cu0
  have k1 : c 15 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k5 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k6 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k7 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k8 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k9 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k10 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k11 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k12 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k15 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k16 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k17 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k18 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k19 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k20 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k21 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k22 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k23 : c 19 = 0 → c 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k24 : c 19 = 0 → c 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k26 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k27 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k28 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k29 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k30 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k31 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k32 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k33 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k34 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k35 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k36 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k37 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k38 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k39 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k40 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k41 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k42 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k43 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k44 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k45 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k46 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k47 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k49 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k50 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k51 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k52 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k54 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k55 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k56 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k57 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k58 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k59 : c 0 = 0 → c 7 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k60 : c 0 = 1 → c 7 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k61 : c 0 = 2 → c 7 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k62 : c 0 = 0 → c 21 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k63 : c 0 = 2 → c 21 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k64 : c 0 = 0 → c 27 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k65 : c 0 = 2 → c 27 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k66 : c 0 = 0 → c 30 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k67 : c 0 = 1 → c 30 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k68 : c 0 = 2 → c 30 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k69 : c 1 = 0 → c 2 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k70 : c 1 = 2 → c 12 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k71 : c 1 = 1 → c 16 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k72 : c 1 = 2 → c 16 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k73 : c 1 = 1 → c 23 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k74 : c 1 = 2 → c 23 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k75 : c 2 = 0 → c 13 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k76 : c 3 = 0 → c 6 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k77 : c 3 = 0 → c 10 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k78 : c 3 = 1 → c 10 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k79 : c 3 = 2 → c 10 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k80 : c 3 = 1 → c 19 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k81 : c 3 = 2 → c 19 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k82 : c 3 = 0 → c 47 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k83 : c 3 = 2 → c 47 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k84 : c 4 = 0 → c 22 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k85 : c 4 = 1 → c 22 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k86 : c 4 = 2 → c 22 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k87 : c 4 = 0 → c 24 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k88 : c 4 = 2 → c 24 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k89 : c 4 = 0 → c 32 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k90 : c 4 = 1 → c 32 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k91 : c 4 = 2 → c 32 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k92 : c 4 = 0 → c 41 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k93 : c 4 = 1 → c 41 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k94 : c 4 = 2 → c 41 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k95 : c 5 = 0 → c 11 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k96 : c 5 = 1 → c 11 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k97 : c 5 = 2 → c 11 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k98 : c 5 = 0 → c 22 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k99 : c 5 = 1 → c 22 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k100 : c 5 = 2 → c 22 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k101 : c 5 = 0 → c 25 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k102 : c 5 = 1 → c 25 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k103 : c 5 = 2 → c 25 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k104 : c 5 = 0 → c 28 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k105 : c 5 = 1 → c 28 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k106 : c 5 = 2 → c 28 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k107 : c 5 = 0 → c 33 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k108 : c 5 = 1 → c 33 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k109 : c 5 = 2 → c 33 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k110 : c 5 = 0 → c 34 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k111 : c 5 = 1 → c 34 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k112 : c 5 = 2 → c 34 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k113 : c 5 = 0 → c 41 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k114 : c 5 = 2 → c 41 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k115 : c 6 = 2 → c 13 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k116 : c 6 = 1 → c 15 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k117 : c 7 = 0 → c 36 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k118 : c 7 = 1 → c 36 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k119 : c 7 = 2 → c 36 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k120 : c 7 = 0 → c 42 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k121 : c 7 = 1 → c 42 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k122 : c 7 = 2 → c 42 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k123 : c 7 = 1 → c 46 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k124 : c 7 = 2 → c 46 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k125 : c 8 = 0 → c 11 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k126 : c 8 = 1 → c 11 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k127 : c 8 = 2 → c 11 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k128 : c 8 = 0 → c 26 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k129 : c 8 = 1 → c 26 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k130 : c 8 = 2 → c 26 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k131 : c 8 = 0 → c 29 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k132 : c 8 = 1 → c 29 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k133 : c 8 = 2 → c 29 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k134 : c 8 = 0 → c 33 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k135 : c 8 = 1 → c 33 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k136 : c 8 = 2 → c 33 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k137 : c 9 = 0 → c 14 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k138 : c 9 = 1 → c 14 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k139 : c 9 = 2 → c 14 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k140 : c 9 = 0 → c 17 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k141 : c 9 = 2 → c 17 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k142 : c 9 = 0 → c 40 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k143 : c 9 = 2 → c 40 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k144 : c 9 = 0 → c 43 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k145 : c 9 = 1 → c 43 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k146 : c 9 = 2 → c 43 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k147 : c 10 = 1 → c 13 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k148 : c 10 = 2 → c 13 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k149 : c 10 = 0 → c 14 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k150 : c 10 = 1 → c 14 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k151 : c 10 = 2 → c 14 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k152 : c 10 = 0 → c 43 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k153 : c 10 = 1 → c 43 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k154 : c 10 = 2 → c 43 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k155 : c 11 = 0 → c 45 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k156 : c 11 = 1 → c 45 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k157 : c 11 = 2 → c 45 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k158 : c 12 = 1 → c 15 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k159 : c 12 = 0 → c 46 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k160 : c 13 = 1 → c 23 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k161 : c 13 = 2 → c 23 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k162 : c 14 = 0 → c 18 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k163 : c 14 = 1 → c 18 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k164 : c 14 = 2 → c 18 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k165 : c 14 = 0 → c 19 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k166 : c 14 = 1 → c 19 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k167 : c 14 = 2 → c 19 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k168 : c 15 = 1 → c 17 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k169 : c 15 = 1 → c 21 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k170 : c 15 = 1 → c 27 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k171 : c 15 = 1 → c 35 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k172 : c 15 = 1 → c 38 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k173 : c 15 = 1 → c 40 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k174 : c 15 = 1 → c 44 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k175 : c 15 = 1 → c 47 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k176 : c 16 = 0 → c 20 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k177 : c 16 = 1 → c 20 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k178 : c 16 = 2 → c 20 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k179 : c 16 = 0 → c 36 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k180 : c 16 = 1 → c 36 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k181 : c 16 = 2 → c 36 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k182 : c 16 = 0 → c 46 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k183 : c 16 = 1 → c 46 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k184 : c 16 = 2 → c 46 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k185 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k186 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k187 : c 18 = 0 → c 27 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k188 : c 18 = 2 → c 27 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k189 : c 18 = 0 → c 30 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k190 : c 18 = 1 → c 30 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k191 : c 18 = 2 → c 30 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k192 : c 19 = 0 → c 24 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k193 : c 19 = 1 → c 24 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k194 : c 19 = 2 → c 24 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k195 : c 19 = 0 → c 30 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k196 : c 19 = 1 → c 30 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k197 : c 19 = 2 → c 30 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k198 : c 20 = 0 → c 23 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k199 : c 20 = 1 → c 23 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k200 : c 20 = 2 → c 23 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k201 : c 20 = 0 → c 31 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k202 : c 20 = 1 → c 31 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k203 : c 20 = 2 → c 31 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k204 : c 20 = 0 → c 39 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k205 : c 20 = 1 → c 39 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k206 : c 20 = 2 → c 39 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k207 : c 21 = 0 → c 46 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k208 : c 21 = 2 → c 46 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k209 : c 22 = 0 → c 26 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k210 : c 22 = 1 → c 26 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k211 : c 22 = 2 → c 26 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k212 : c 23 = 0 → c 43 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k213 : c 23 = 1 → c 43 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k214 : c 23 = 2 → c 43 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k215 : c 24 = 0 → c 25 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k216 : c 24 = 2 → c 25 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k217 : c 24 = 0 → c 34 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k218 : c 24 = 2 → c 34 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k219 : c 24 = 0 → c 38 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k220 : c 24 = 2 → c 38 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k221 : c 24 = 0 → c 42 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k222 : c 24 = 1 → c 42 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k223 : c 24 = 2 → c 42 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k224 : c 25 = 0 → c 29 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k225 : c 25 = 1 → c 29 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k226 : c 25 = 2 → c 29 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k227 : c 26 = 0 → c 28 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k228 : c 26 = 1 → c 28 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k229 : c 26 = 2 → c 28 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k230 : c 26 = 0 → c 32 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k231 : c 26 = 1 → c 32 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k232 : c 26 = 2 → c 32 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k233 : c 28 = 0 → c 29 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k234 : c 28 = 1 → c 29 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k235 : c 28 = 2 → c 29 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k236 : c 29 = 0 → c 45 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k237 : c 29 = 1 → c 45 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k238 : c 29 = 2 → c 45 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k239 : c 30 = 0 → c 42 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k240 : c 30 = 1 → c 42 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k241 : c 30 = 2 → c 42 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k242 : c 31 = 0 → c 35 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k243 : c 31 = 2 → c 35 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k244 : c 31 = 0 → c 40 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k245 : c 31 = 2 → c 40 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k246 : c 31 = 0 → c 43 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k247 : c 31 = 1 → c 43 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k248 : c 31 = 2 → c 43 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k249 : c 32 = 0 → c 33 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k250 : c 32 = 1 → c 33 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k251 : c 32 = 2 → c 33 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k252 : c 32 = 0 → c 34 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k253 : c 32 = 1 → c 34 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k254 : c 32 = 2 → c 34 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k255 : c 35 = 0 → c 39 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k256 : c 35 = 2 → c 39 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k257 : c 36 = 0 → c 37 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k258 : c 36 = 1 → c 37 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k259 : c 36 = 2 → c 37 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k260 : c 36 = 0 → c 39 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k261 : c 36 = 1 → c 39 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k262 : c 36 = 2 → c 39 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k263 : c 37 = 0 → c 38 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k264 : c 37 = 2 → c 38 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k265 : c 37 = 0 → c 42 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k266 : c 37 = 1 → c 42 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k267 : c 37 = 2 → c 42 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k268 : c 37 = 0 → c 44 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k269 : c 37 = 2 → c 44 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k270 : c 39 = 0 → c 44 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k271 : c 39 = 2 → c 44 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k272 : c 41 = 0 → c 45 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k273 : c 41 = 1 → c 45 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k274 : c 41 = 2 → c 45 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k275 : c 45 = 0 → c 47 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k276 : c 45 = 2 → c 47 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k277:c 1 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k69 a0 p0
  have k278:c 13 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k75 p0 a0
  have k279:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k116 a0 p0
  have k280:c 12 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k158 a0 p0
  have k281:c 17 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k168 p0 a0
  have k282:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k169 p0 a0
  have k283:c 27 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k170 p0 a0
  have k284:c 35 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k171 p0 a0
  have k285:c 38 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k172 p0 a0
  have k286:c 40 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k173 p0 a0
  have k287:c 44 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k174 p0 a0
  have k288:c 47 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k175 p0 a0
  have k289:c 10 = 1 → c 3 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k78 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a1)
   let p2:=fun hu=>k76 p1 hu
   let p3:=fun hu=>k279 hu
   let p4:=fun hu=>k278 hu
   let p5:=fun hu=>k147 a0 hu
   let p6:=nn (fun hu=>k17 p4 p5 hu)
   let p7:=fun hu=>k115 hu p6
   k7 p2 p3 p7
  have k290:c 18 = 2 → c 14 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k186 hu a0
   let p2:=nn (fun hu=>k20 hu p0 p1)
   let p3:=fun hu=>k140 hu p2
   let p4:=fun hu=>k164 hu a0
   let p5:=nn (fun hu=>k18 a1 hu p4)
   let p6:=fun hu=>k138 hu p5
   k11 p3 p6 a2
  have k291:c 18 = 0 → c 30 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=nn (fun hu=>k36 p0 hu a1)
   let p2:=fun hu=>k67 hu p1
   let p3:=fun hu=>k187 a0 hu
   let p4:=fun hu=>k283 hu
   let p5:=nn (fun hu=>k33 p3 p4 hu)
   let p6:=fun hu=>k65 hu p5
   k2 a2 p2 p6
  have k292:c 18 = 1 → c 19 ≠ 1 → c 14 ≠ 0 → c 37 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k208 hu a4
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k62 hu p2
   let p4:=fun hu=>k163 hu a0
   let p5:=nn (fun hu=>k18 a2 p4 hu)
   let p6:=fun hu=>k167 p5 hu
   let p7:=nn (fun hu=>k22 hu a1 p6)
   let p8:=fun hu=>k195 p7 hu
   let p9:=fun hu=>k190 a0 hu
   let p10:=nn (fun hu=>k36 p8 p9 hu)
   let p11:=fun hu=>k68 hu p10
   let p12:=nn (fun hu=>k2 p3 hu p11)
   let p13:=fun hu=>k60 p12 hu
   let p14:=fun hu=>k124 hu a4
   let p15:=nn (fun hu=>k8 hu p13 p14)
   let p16:=fun hu=>k120 p15 hu
   let p17:=fun hu=>k241 p10 hu
   let p18:=nn (fun hu=>k50 p16 hu p17)
   let p19:=fun hu=>k266 hu p18
   let p20:=nn (fun hu=>k43 hu p19 a3)
   let p21:=fun hu=>k263 p20 hu
   let p22:=fun hu=>k285 hu
   let p23:=fun hu=>k192 p7 hu
   let p24:=fun hu=>k222 hu p18
   let p25:=nn (fun hu=>k29 p23 p24 hu)
   let p26:=fun hu=>k220 p25 hu
   k45 p21 p22 p26
  have k293:c 43 = 2 → c 37 ≠ 2 → c 46 = 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k208 hu a2
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k62 hu p2
   let p4:=fun hu=>k289 hu a3
   let p5:=fun hu=>k154 hu a0
   let p6:=nn (fun hu=>k13 hu p4 p5)
   let p7:=fun hu=>k77 hu p6
   let p8:=nn (fun hu=>k4 p7 hu a3)
   let p9:=fun hu=>k80 p8 hu
   let p10:=fun hu=>k149 p6 hu
   let p11:=fun hu=>k292 hu p9 p10 a1 a2
   let p12:=fun hu=>k146 hu a0
   let p13:=fun hu=>k290 hu p10 p12
   let p14:=nn (fun hu=>k21 hu p11 p13)
   let p15:=fun hu=>k187 p14 hu
   let p16:=fun hu=>k283 hu
   let p17:=nn (fun hu=>k33 p15 p16 hu)
   let p18:=fun hu=>k65 hu p17
   let p19:=nn (fun hu=>k2 p3 hu p18)
   let p20:=fun hu=>k60 p19 hu
   let p21:=fun hu=>k124 hu a2
   let p22:=nn (fun hu=>k8 hu p20 p21)
   let p23:=fun hu=>k120 p22 hu
   let p24:=nn (fun hu=>k291 p14 hu p3)
   let p25:=fun hu=>k241 p24 hu
   let p26:=nn (fun hu=>k50 p23 hu p25)
   let p27:=fun hu=>k266 hu p26
   let p28:=nn (fun hu=>k43 hu p27 a1)
   let p29:=fun hu=>k263 p28 hu
   let p30:=fun hu=>k285 hu
   let p31:=fun hu=>k197 hu p24
   let p32:=nn (fun hu=>k22 hu p9 p31)
   let p33:=fun hu=>k192 p32 hu
   let p34:=fun hu=>k222 hu p26
   let p35:=nn (fun hu=>k29 p33 p34 hu)
   let p36:=fun hu=>k220 p35 hu
   k45 p29 p30 p36
  have k294:c 30 = 2 → c 42 ≠ 2 → c 18 ≠ 1 → c 37 ≠ 2 → c 46 = 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k208 hu a4
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k62 hu p2
   let p4:=fun hu=>k68 hu a0
   let p5:=nn (fun hu=>k2 p3 hu p4)
   let p6:=fun hu=>k60 p5 hu
   let p7:=fun hu=>k124 hu a4
   let p8:=nn (fun hu=>k8 hu p6 p7)
   let p9:=fun hu=>k120 p8 hu
   let p10:=nn (fun hu=>k50 p9 hu a1)
   let p11:=fun hu=>k222 hu p10
   let p12:=fun hu=>k266 hu p10
   let p13:=nn (fun hu=>k43 hu p12 a3)
   let p14:=fun hu=>k263 p13 hu
   let p15:=fun hu=>k285 hu
   let p16:=nn (fun hu=>k45 p14 p15 hu)
   let p17:=fun hu=>k220 hu p16
   let p18:=nn (fun hu=>k29 hu p11 p17)
   let p19:=fun hu=>k192 hu p18
   let p20:=fun hu=>k197 hu a0
   let p21:=nn (fun hu=>k22 p19 hu p20)
   let p22:=fun hu=>k80 hu p21
   let p23:=nn (fun hu=>k4 hu p22 a5)
   let p24:=fun hu=>k77 p23 hu
   let p25:=fun hu=>k289 hu a5
   let p26:=fun hu=>k191 hu a0
   let p27:=nn (fun hu=>k21 hu a2 p26)
   let p28:=fun hu=>k162 hu p27
   let p29:=fun hu=>k166 hu p21
   let p30:=nn (fun hu=>k18 p28 p29 hu)
   let p31:=fun hu=>k151 hu p30
   k13 p24 p25 p31
  have k295:c 20 = 1 → c 31 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a2)
   let p2:=fun hu=>k255 hu p1
   let p3:=fun hu=>k284 hu
   let p4:=fun hu=>k202 a0 hu
   let p5:=nn (fun hu=>k37 a1 p4 hu)
   let p6:=fun hu=>k243 p5 hu
   k41 p2 p3 p6
  have k296:c 20 = 2 → c 31 ≠ 0 → c 23 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 a0 hu
   let p1:=nn (fun hu=>k28 hu a2 p0)
   let p2:=fun hu=>k212 p1 hu
   let p3:=fun hu=>k203 a0 hu
   let p4:=nn (fun hu=>k37 a1 hu p3)
   let p5:=fun hu=>k247 p4 hu
   k54 p2 p5 a3
  have k297:c 20 = 0 → c 23 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k277 hu
   let p1:=fun hu=>k176 hu a0
   let p2:=nn (fun hu=>k19 p1 hu a2)
   let p3:=fun hu=>k71 hu p2
   let p4:=fun hu=>k198 a0 hu
   let p5:=nn (fun hu=>k28 p4 a1 hu)
   let p6:=fun hu=>k74 hu p5
   k3 p0 p3 p6
  have k298:c 31 = 0 → c 9 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=nn (fun hu=>k54 p0 hu a2)
   let p2:=fun hu=>k145 hu p1
   let p3:=fun hu=>k244 a0 hu
   let p4:=fun hu=>k286 hu
   let p5:=nn (fun hu=>k48 p3 p4 hu)
   let p6:=fun hu=>k143 hu p5
   k11 a1 p2 p6
  have k299:c 23 ≠ 1 → c 20 ≠ 1 → c 31 ≠ 0 → c 43 ≠ 2 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k297 hu a0 a4
   let p1:=fun hu=>k296 hu a2 a0 a3
   k25 p0 a1 p1
  have k300:c 23 = 1 → c 43 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k213 a0 hu
   let p1:=nn (fun hu=>k54 hu p0 a1)
   let p2:=fun hu=>k152 hu p1
   let p3:=fun hu=>k278 hu
   let p4:=fun hu=>k160 hu a0
   let p5:=nn (fun hu=>k17 p3 p4 hu)
   let p6:=fun hu=>k148 hu p5
   k13 p2 a2 p6
  have k301:c 30 = 2 → c 18 ≠ 1 → c 37 ≠ 2 → c 46 = 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k241 a0 hu
   k294 a0 p0 a1 a2 a3 a4
  have k302:c 31 ≠ 0 → c 23 ≠ 1 → c 43 ≠ 2 → c 39 ≠ 2 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k295 hu a0 a3
   k299 a1 p0 a0 a2 a4
  have k303:c 18 ≠ 1 → c 44 = 2 → c 46 = 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k269 hu a1
   let p1:=fun hu=>k301 hu a0 p0 a2 a3
   let p2:=fun hu=>k282 hu
   let p3:=fun hu=>k208 hu a2
   let p4:=nn (fun hu=>k26 hu p2 p3)
   let p5:=fun hu=>k62 hu p4
   let p6:=fun hu=>k291 hu p1 p5
   let p7:=nn (fun hu=>k21 p6 a0 hu)
   let p8:=fun hu=>k293 hu p0 a2 a3
   let p9:=fun hu=>k289 hu a3
   let p10:=fun hu=>k300 hu p8 p9
   let p11:=fun hu=>k271 hu a1
   let p12:=fun hu=>k184 hu a2
   let p13:=nn (fun hu=>k302 hu p10 p8 p11 p12)
   let p14:=nn (fun hu=>k298 p13 hu p8)
   let p15:=fun hu=>k137 p14 hu
   let p16:=fun hu=>k12 p14 hu
   k290 p7 p15 p16
  have k304:c 44 = 2 → c 46 = 2 → c 3 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k303 hu a0 a1 a2)
   let p1:=fun hu=>k269 hu a0
   let p2:=fun hu=>k293 hu p1 a1 a2
   let p3:=fun hu=>k289 hu a2
   let p4:=fun hu=>k300 hu p2 p3
   let p5:=fun hu=>k271 hu a0
   let p6:=fun hu=>k184 hu a1
   let p7:=nn (fun hu=>k302 hu p4 p2 p5 p6)
   let p8:=nn (fun hu=>k298 p7 hu p2)
   let p9:=fun hu=>k137 p8 hu
   let p10:=nn (fun hu=>k292 p0 hu p9 p1 a1)
   let p11:=fun hu=>k80 hu p10
   let p12:=nn (fun hu=>k4 hu p11 a2)
   let p13:=fun hu=>k163 hu p0
   let p14:=nn (fun hu=>k18 p9 p13 hu)
   let p15:=fun hu=>k151 hu p14
   let p16:=nn (fun hu=>k13 hu p3 p15)
   k77 p12 p16
  have k305:c 14 ≠ 0 → c 18 = 1 → c 37 ≠ 2 → c 46 = 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k292 a1 hu a0 a2 a3)
   let p1:=fun hu=>k80 hu p0
   let p2:=nn (fun hu=>k4 hu p1 a4)
   let p3:=fun hu=>k289 hu a4
   let p4:=fun hu=>k163 hu a1
   let p5:=nn (fun hu=>k18 a0 p4 hu)
   let p6:=fun hu=>k151 hu p5
   let p7:=nn (fun hu=>k13 hu p3 p6)
   k77 p2 p7
  have k306:c 31 ≠ 0 → c 36 ≠ 1 → c 23 ≠ 1 → c 43 ≠ 2 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k299 a2 hu a0 a3 a4)
   let p1:=fun hu=>k177 hu p0
   let p2:=nn (fun hu=>k19 hu p1 a4)
   let p3:=nn (fun hu=>k302 a0 a2 a3 hu a4)
   let p4:=fun hu=>k262 hu p3
   let p5:=nn (fun hu=>k42 hu a1 p4)
   k179 p2 p5
  have k307:c 37 ≠ 2 → c 46 = 2 → c 3 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k287 hu
   let p1:=fun hu=>k304 hu a1 a2
   let p2:=nn (fun hu=>k55 hu p0 p1)
   let p3:=fun hu=>k268 hu p2
   let p4:=nn (fun hu=>k43 p3 hu a0)
   let p5:=fun hu=>k258 hu p4
   let p6:=fun hu=>k293 hu a0 a1 a2
   let p7:=fun hu=>k289 hu a2
   let p8:=fun hu=>k300 hu p6 p7
   let p9:=fun hu=>k184 hu a1
   let p10:=nn (fun hu=>k306 hu p5 p8 p6 p9)
   let p11:=nn (fun hu=>k298 p10 hu p6)
   let p12:=fun hu=>k137 p11 hu
   let p13:=fun hu=>k305 p12 hu a0 a1 a2
   let p14:=fun hu=>k12 p11 hu
   let p15:=fun hu=>k290 hu p12 p14
   let p16:=nn (fun hu=>k21 hu p13 p15)
   let p17:=fun hu=>k282 hu
   let p18:=fun hu=>k208 hu a1
   let p19:=nn (fun hu=>k26 hu p17 p18)
   let p20:=fun hu=>k62 hu p19
   let p21:=nn (fun hu=>k291 p16 hu p20)
   k301 p21 p13 a0 a1 a2
  have k308:c 7 = 1 → c 18 ≠ 2 → c 42 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k60 hu a0
   let p1:=nn (fun hu=>k2 a3 p0 hu)
   let p2:=fun hu=>k68 p1 hu
   let p3:=fun hu=>k291 hu p2 a3
   let p4:=nn (fun hu=>k21 p3 hu a1)
   let p5:=fun hu=>k121 a0 hu
   let p6:=nn (fun hu=>k50 hu p5 a2)
   let p7:=fun hu=>k239 hu p6
   let p8:=nn (fun hu=>k36 p7 hu p2)
   k190 p4 p8
  have k309:c 9 = 0 → c 42 ≠ 2 → c 36 ≠ 2 → c 39 ≠ 0 → c 0 ≠ 0 → c 16 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k137 a0 hu
   let p2:=fun hu=>k12 a0 hu
   let p3:=fun hu=>k290 hu p1 p2
   let p4:=fun hu=>k308 hu p3 a1 a4
   let p5:=nn (fun hu=>k8 hu p4 a6)
   let p6:=fun hu=>k117 p5 hu
   let p7:=nn (fun hu=>k42 p6 hu a2)
   let p8:=fun hu=>k261 p7 hu
   let p9:=nn (fun hu=>k46 a3 p8 hu)
   let p10:=fun hu=>k256 hu p9
   let p11:=nn (fun hu=>k41 hu p0 p10)
   let p12:=fun hu=>k242 hu p11
   let p13:=fun hu=>k180 hu p7
   let p14:=nn (fun hu=>k19 hu p13 a5)
   let p15:=fun hu=>k176 p14 hu
   let p16:=fun hu=>k206 hu p9
   let p17:=nn (fun hu=>k25 p15 hu p16)
   let p18:=fun hu=>k202 p17 hu
   let p19:=fun hu=>k142 a0 hu
   let p20:=fun hu=>k286 hu
   let p21:=nn (fun hu=>k48 p19 p20 hu)
   let p22:=fun hu=>k245 hu p21
   k37 p12 p18 p22
  have k310:c 9 = 1 → c 43 ≠ 2 → c 14 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k145 a0 hu
   let p1:=nn (fun hu=>k54 hu p0 a1)
   let p2:=fun hu=>k152 hu p1
   let p3:=fun hu=>k138 a0 hu
   let p4:=nn (fun hu=>k18 a2 p3 hu)
   let p5:=fun hu=>k151 hu p4
   k13 p2 a3 p5
  have k311:c 18 ≠ 2 → c 14 ≠ 0 → c 42 ≠ 2 → c 36 ≠ 2 → c 39 ≠ 0 → c 0 ≠ 0 → c 16 ≠ 2 → c 7 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k309 hu a2 a3 a4 a5 a6 a7
   let p2:=fun hu=>k284 hu
   let p3:=fun hu=>k308 hu a0 a2 a5
   let p4:=nn (fun hu=>k8 hu p3 a7)
   let p5:=fun hu=>k117 p4 hu
   let p6:=nn (fun hu=>k42 p5 hu a3)
   let p7:=fun hu=>k261 p6 hu
   let p8:=nn (fun hu=>k46 a4 p7 hu)
   let p9:=fun hu=>k256 hu p8
   let p10:=nn (fun hu=>k41 hu p2 p9)
   let p11:=fun hu=>k242 hu p10
   let p12:=fun hu=>k180 hu p6
   let p13:=nn (fun hu=>k19 hu p12 a6)
   let p14:=fun hu=>k176 p13 hu
   let p15:=fun hu=>k206 hu p8
   let p16:=nn (fun hu=>k25 p14 hu p15)
   let p17:=fun hu=>k202 p16 hu
   let p18:=nn (fun hu=>k37 p11 p17 hu)
   let p19:=fun hu=>k248 p18 hu
   let p20:=fun hu=>k310 hu p19 a1 a8
   let p21:=nn (fun hu=>k11 p1 p20 hu)
   let p22:=fun hu=>k141 p21 hu
   let p23:=nn (fun hu=>k20 hu p0 p22)
   let p24:=fun hu=>k185 p23 hu
   let p25:=fun hu=>k139 p21 hu
   let p26:=nn (fun hu=>k18 a1 hu p25)
   let p27:=fun hu=>k163 p26 hu
   k21 p24 p27 a0
  have k312:c 14 ≠ 0 → c 24 ≠ 0 → c 42 ≠ 2 → c 36 ≠ 2 → c 39 ≠ 0 → c 0 ≠ 0 → c 16 ≠ 2 → c 7 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k309 hu a2 a3 a4 a5 a6 a7
   let p1:=nn (fun hu=>k311 hu a0 a2 a3 a4 a5 a6 a7 a8)
   let p2:=nn (fun hu=>k290 p1 a0 hu)
   let p3:=fun hu=>k146 p2 hu
   let p4:=fun hu=>k298 hu p0 p3
   let p5:=fun hu=>k300 hu p3 a8
   let p6:=nn (fun hu=>k306 p4 hu p5 p3 a6)
   let p7:=fun hu=>k118 hu p6
   let p8:=nn (fun hu=>k8 hu p7 a7)
   let p9:=fun hu=>k120 p8 hu
   let p10:=nn (fun hu=>k50 p9 hu a2)
   let p11:=fun hu=>k240 hu p10
   let p12:=fun hu=>k191 p1 hu
   let p13:=nn (fun hu=>k36 hu p11 p12)
   let p14:=fun hu=>k195 hu p13
   let p15:=fun hu=>k164 hu p1
   let p16:=nn (fun hu=>k18 a0 hu p15)
   let p17:=fun hu=>k166 p16 hu
   let p18:=fun hu=>k222 hu p10
   let p19:=nn (fun hu=>k29 a1 p18 hu)
   let p20:=fun hu=>k194 hu p19
   k22 p14 p17 p20
  have k313:c 32 = 1 → c 26 ≠ 0 → c 22 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k90 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a3)
   let p2:=fun hu=>k84 p1 hu
   let p3:=fun hu=>k231 hu a0
   let p4:=nn (fun hu=>k31 a1 p3 hu)
   let p5:=fun hu=>k211 hu p4
   k27 p2 a2 p5
  have k314:c 34 = 0 → c 5 ≠ 2 → c 29 ≠ 1 → c 24 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a1)
   let p2:=fun hu=>k108 p1 hu
   let p3:=fun hu=>k252 hu a0
   let p4:=fun hu=>k105 p1 hu
   let p5:=fun hu=>k102 p1 hu
   let p6:=fun hu=>k216 a3 hu
   let p7:=nn (fun hu=>k30 hu p5 p6)
   let p8:=fun hu=>k224 p7 hu
   let p9:=nn (fun hu=>k35 p8 a2 hu)
   let p10:=fun hu=>k235 hu p9
   let p11:=nn (fun hu=>k34 hu p4 p10)
   let p12:=fun hu=>k227 hu p11
   let p13:=fun hu=>k99 p1 hu
   let p14:=fun hu=>k88 hu a3
   let p15:=fun hu=>k313 hu p12 p13 p14
   let p16:=nn (fun hu=>k38 p3 p15 hu)
   let p17:=fun hu=>k251 p16 hu
   let p18:=nn (fun hu=>k39 hu p2 p17)
   let p19:=fun hu=>k134 hu p18
   let p20:=fun hu=>k232 hu p16
   let p21:=nn (fun hu=>k31 p12 hu p20)
   let p22:=fun hu=>k129 hu p21
   let p23:=fun hu=>k133 hu p9
   k10 p19 p22 p23
  have k315:c 32 = 2 → c 8 ≠ 2 → c 33 ≠ 0 → c 28 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k39 a2 hu p0)
   let p2:=fun hu=>k135 hu p1
   let p3:=nn (fun hu=>k10 hu p2 a1)
   let p4:=fun hu=>k128 p3 hu
   let p5:=fun hu=>k232 hu a0
   let p6:=nn (fun hu=>k31 p4 hu p5)
   let p7:=fun hu=>k228 p6 hu
   let p8:=fun hu=>k131 p3 hu
   let p9:=nn (fun hu=>k35 p8 a4 hu)
   let p10:=fun hu=>k235 hu p9
   k34 a3 p7 p10
  have k316:c 5 ≠ 2 → c 45 = 1 → c 24 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k237 hu a1
   let p1:=fun hu=>k314 hu a0 p0 a2
   let p2:=fun hu=>k218 a2 hu
   let p3:=nn (fun hu=>k40 p1 hu p2)
   let p4:=fun hu=>k253 hu p3
   let p5:=fun hu=>k111 hu p3
   let p6:=nn (fun hu=>k6 hu p5 a0)
   let p7:=fun hu=>k95 p6 hu
   let p8:=fun hu=>k156 hu a1
   let p9:=nn (fun hu=>k15 p7 p8 hu)
   let p10:=fun hu=>k127 hu p9
   let p11:=fun hu=>k107 p6 hu
   let p12:=fun hu=>k104 p6 hu
   let p13:=fun hu=>k315 hu p10 p11 p12 p0
   let p14:=nn (fun hu=>k38 hu p4 p13)
   let p15:=fun hu=>k230 hu p14
   let p16:=fun hu=>k98 p6 hu
   let p17:=fun hu=>k89 hu p14
   let p18:=fun hu=>k88 hu a2
   let p19:=nn (fun hu=>k5 p17 hu p18)
   let p20:=fun hu=>k85 p19 hu
   let p21:=nn (fun hu=>k27 p16 p20 hu)
   let p22:=fun hu=>k211 p21 hu
   let p23:=nn (fun hu=>k31 p15 hu p22)
   let p24:=fun hu=>k129 hu p23
   let p25:=nn (fun hu=>k10 hu p24 p10)
   let p26:=fun hu=>k131 p25 hu
   let p27:=fun hu=>k228 p23 hu
   let p28:=nn (fun hu=>k34 p12 p27 hu)
   let p29:=fun hu=>k235 p28 hu
   k35 p26 p0 p29
  have k317:c 8 = 2 → c 26 ≠ 0 → c 28 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=nn (fun hu=>k35 hu a3 p0)
   let p2:=fun hu=>k233 hu p1
   let p3:=fun hu=>k130 a0 hu
   let p4:=nn (fun hu=>k31 a1 hu p3)
   let p5:=fun hu=>k228 p4 hu
   k34 p2 p5 a2
  have k318:c 45 = 1 → c 24 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k156 hu a0
   let p1:=nn (fun hu=>k316 hu a0 a1)
   let p2:=fun hu=>k97 p1 hu
   let p3:=nn (fun hu=>k15 hu p0 p2)
   let p4:=fun hu=>k125 hu p3
   let p5:=fun hu=>k273 hu a0
   let p6:=fun hu=>k114 p1 hu
   let p7:=nn (fun hu=>k49 hu p5 p6)
   let p8:=fun hu=>k92 hu p7
   let p9:=fun hu=>k88 hu a1
   let p10:=nn (fun hu=>k5 p8 hu p9)
   let p11:=fun hu=>k85 p10 hu
   let p12:=fun hu=>k100 p1 hu
   let p13:=nn (fun hu=>k27 hu p11 p12)
   let p14:=fun hu=>k209 p13 hu
   let p15:=fun hu=>k106 p1 hu
   let p16:=fun hu=>k237 hu a0
   let p17:=fun hu=>k317 hu p14 p15 p16
   let p18:=nn (fun hu=>k10 p4 hu p17)
   let p19:=fun hu=>k135 p18 hu
   let p20:=fun hu=>k109 p1 hu
   let p21:=nn (fun hu=>k39 hu p19 p20)
   let p22:=fun hu=>k249 hu p21
   let p23:=fun hu=>k90 p10 hu
   let p24:=fun hu=>k129 p18 hu
   let p25:=nn (fun hu=>k31 p14 p24 hu)
   let p26:=fun hu=>k232 p25 hu
   k38 p22 p23 p26
  have k319:c 5 ≠ 2 → c 29 ≠ 1 → c 26 = 2 → c 24 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k314 hu a0 a1 a3
   let p1:=fun hu=>k218 a3 hu
   let p2:=nn (fun hu=>k40 p0 hu p1)
   let p3:=fun hu=>k253 hu p2
   let p4:=fun hu=>k232 a2 hu
   let p5:=nn (fun hu=>k38 hu p3 p4)
   let p6:=fun hu=>k89 hu p5
   let p7:=fun hu=>k88 hu a3
   let p8:=nn (fun hu=>k5 p6 hu p7)
   let p9:=fun hu=>k111 hu p2
   let p10:=nn (fun hu=>k6 hu p9 a0)
   let p11:=fun hu=>k98 p10 hu
   let p12:=fun hu=>k211 hu a2
   let p13:=nn (fun hu=>k27 p11 hu p12)
   k85 p8 p13
  have k320:c 5 = 2 → c 26 = 2 → c 41 ≠ 0 → c 11 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k114 a0 hu
   let p1:=nn (fun hu=>k49 a2 hu p0)
   let p2:=fun hu=>k93 hu p1
   let p3:=nn (fun hu=>k5 hu p2 a4)
   let p4:=fun hu=>k89 p3 hu
   let p5:=fun hu=>k232 a1 hu
   let p6:=nn (fun hu=>k38 p4 hu p5)
   let p7:=fun hu=>k97 a0 hu
   let p8:=nn (fun hu=>k15 a3 hu p7)
   let p9:=fun hu=>k126 hu p8
   let p10:=fun hu=>k130 hu a1
   let p11:=nn (fun hu=>k10 hu p9 p10)
   let p12:=fun hu=>k134 p11 hu
   let p13:=fun hu=>k109 a0 hu
   let p14:=nn (fun hu=>k39 p12 hu p13)
   k250 p6 p14
  have k321:c 26 = 2 → c 41 ≠ 0 → c 11 ≠ 0 → c 24 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k32 hu a0
   let p1:=fun hu=>k88 hu a3
   let p2:=fun hu=>k320 hu a0 a1 a2 p1
   let p3:=nn (fun hu=>k319 p2 hu a0 a3)
   let p4:=fun hu=>k225 hu p3
   let p5:=fun hu=>k216 a3 hu
   let p6:=nn (fun hu=>k30 hu p4 p5)
   let p7:=fun hu=>k101 hu p6
   let p8:=nn (fun hu=>k6 p7 hu p2)
   let p9:=fun hu=>k99 p8 hu
   let p10:=fun hu=>k313 hu p0 p9 p1
   let p11:=fun hu=>k232 a0 hu
   let p12:=nn (fun hu=>k38 hu p10 p11)
   let p13:=fun hu=>k111 p8 hu
   let p14:=fun hu=>k218 a3 hu
   let p15:=nn (fun hu=>k40 hu p13 p14)
   k252 p12 p15
  have k322:c 5 = 1 → c 8 ≠ 1 → c 11 ≠ 0 → c 34 ≠ 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=nn (fun hu=>k40 hu p0 a3)
   let p2:=fun hu=>k252 hu p1
   let p3:=fun hu=>k96 a0 hu
   let p4:=nn (fun hu=>k15 a2 p3 hu)
   let p5:=fun hu=>k127 hu p4
   let p6:=nn (fun hu=>k10 hu a1 p5)
   let p7:=fun hu=>k128 p6 hu
   let p8:=fun hu=>k99 a0 hu
   let p9:=fun hu=>k313 hu p7 p8 a4
   let p10:=nn (fun hu=>k38 p2 p9 hu)
   let p11:=fun hu=>k134 p6 hu
   let p12:=fun hu=>k108 a0 hu
   let p13:=nn (fun hu=>k39 p11 p12 hu)
   k251 p10 p13
  have k323:c 29 = 1 → c 26 ≠ 2 → c 41 ≠ 0 → c 11 ≠ 0 → c 34 ≠ 2 → c 25 ≠ 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k225 hu a0
   let p1:=nn (fun hu=>k30 hu p0 a5)
   let p2:=fun hu=>k101 hu p1
   let p3:=fun hu=>k132 hu a0
   let p4:=fun hu=>k322 hu p3 a3 a4 a6
   let p5:=nn (fun hu=>k6 p2 p4 hu)
   let p6:=fun hu=>k114 p5 hu
   let p7:=nn (fun hu=>k49 a2 hu p6)
   let p8:=fun hu=>k93 hu p7
   let p9:=nn (fun hu=>k5 hu p8 a6)
   let p10:=fun hu=>k84 p9 hu
   let p11:=fun hu=>k234 hu a0
   let p12:=fun hu=>k106 p5 hu
   let p13:=nn (fun hu=>k34 hu p11 p12)
   let p14:=fun hu=>k227 hu p13
   let p15:=nn (fun hu=>k31 p14 hu a1)
   let p16:=fun hu=>k210 hu p15
   let p17:=fun hu=>k100 p5 hu
   k27 p10 p16 p17
  have k324:c 5 = 2 → c 8 ≠ 2 → c 26 ≠ 2 → c 41 ≠ 0 → c 11 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k114 a0 hu
   let p1:=nn (fun hu=>k49 a3 hu p0)
   let p2:=fun hu=>k93 hu p1
   let p3:=nn (fun hu=>k5 hu p2 a5)
   let p4:=fun hu=>k84 p3 hu
   let p5:=fun hu=>k100 a0 hu
   let p6:=nn (fun hu=>k27 p4 hu p5)
   let p7:=fun hu=>k97 a0 hu
   let p8:=nn (fun hu=>k15 a4 hu p7)
   let p9:=fun hu=>k126 hu p8
   let p10:=nn (fun hu=>k10 hu p9 a1)
   let p11:=fun hu=>k128 p10 hu
   let p12:=nn (fun hu=>k31 p11 hu a2)
   k210 p6 p12
  have k325:c 24 = 2 → c 45 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k318 hu a0
   let p1:=nn (fun hu=>k56 hu p0 a1)
   let p2:=fun hu=>k236 hu p1
   let p3:=fun hu=>k272 hu p1
   let p4:=fun hu=>k155 hu p1
   let p5:=fun hu=>k321 hu p3 p4 a0
   let p6:=fun hu=>k218 a0 hu
   let p7:=fun hu=>k216 a0 hu
   let p8:=fun hu=>k88 hu a0
   let p9:=fun hu=>k323 hu p5 p3 p4 p6 p7 p8
   let p10:=nn (fun hu=>k35 p2 p9 hu)
   let p11:=fun hu=>k133 hu p10
   let p12:=fun hu=>k324 hu p11 p5 p3 p4 p8
   let p13:=fun hu=>k314 hu p12 p9 a0
   let p14:=nn (fun hu=>k40 p13 hu p6)
   let p15:=fun hu=>k253 hu p14
   let p16:=fun hu=>k111 hu p14
   let p17:=nn (fun hu=>k6 hu p16 p12)
   let p18:=fun hu=>k107 p17 hu
   let p19:=fun hu=>k104 p17 hu
   let p20:=fun hu=>k315 hu p11 p18 p19 p9
   let p21:=nn (fun hu=>k38 hu p15 p20)
   let p22:=fun hu=>k230 hu p21
   let p23:=fun hu=>k235 hu p10
   let p24:=nn (fun hu=>k34 p19 hu p23)
   let p25:=fun hu=>k228 hu p24
   k31 p22 p25 p5
  have k326:c 37 = 0 → c 31 ≠ 0 → c 23 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 hu a0
   let p1:=fun hu=>k268 a0 hu
   let p2:=fun hu=>k287 hu
   let p3:=nn (fun hu=>k55 p1 p2 hu)
   let p4:=fun hu=>k271 hu p3
   let p5:=fun hu=>k295 hu a1 p4
   let p6:=nn (fun hu=>k299 a2 p5 a1 a3 hu)
   let p7:=fun hu=>k181 p6 hu
   let p8:=nn (fun hu=>k42 p0 hu p7)
   let p9:=fun hu=>k296 hu a1 a2 a3
   let p10:=nn (fun hu=>k25 hu p5 p9)
   let p11:=fun hu=>k204 p10 hu
   let p12:=nn (fun hu=>k46 p11 hu p4)
   k261 p8 p12
  have k327:c 14 = 0 → c 46 ≠ 2 → c 37 ≠ 2 → c 42 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=fun hu=>k137 hu a0
   let p2:=fun hu=>k149 hu a0
   let p3:=nn (fun hu=>k13 p2 a4 hu)
   let p4:=fun hu=>k154 p3 hu
   let p5:=fun hu=>k298 hu p1 p4
   let p6:=fun hu=>k300 hu p4 a4
   let p7:=fun hu=>k326 hu p5 p6 p4
   let p8:=nn (fun hu=>k43 p7 hu a2)
   let p9:=fun hu=>k258 hu p8
   let p10:=nn (fun hu=>k306 p5 p9 p6 p4 hu)
   let p11:=fun hu=>k181 p10 hu
   let p12:=nn (fun hu=>k42 hu p9 p11)
   let p13:=fun hu=>k117 hu p12
   let p14:=fun hu=>k266 p8 hu
   let p15:=nn (fun hu=>k50 a3 p14 hu)
   let p16:=fun hu=>k122 hu p15
   let p17:=nn (fun hu=>k8 p13 hu p16)
   let p18:=fun hu=>k60 hu p17
   let p19:=fun hu=>k123 p17 hu
   let p20:=nn (fun hu=>k57 hu p19 a1)
   let p21:=fun hu=>k207 hu p20
   let p22:=fun hu=>k282 hu
   let p23:=nn (fun hu=>k26 p21 p22 hu)
   let p24:=fun hu=>k63 hu p23
   let p25:=nn (fun hu=>k2 hu p18 p24)
   let p26:=fun hu=>k66 p25 hu
   let p27:=fun hu=>k241 hu p15
   let p28:=nn (fun hu=>k36 p26 hu p27)
   let p29:=fun hu=>k190 hu p28
   let p30:=fun hu=>k64 p25 hu
   let p31:=fun hu=>k283 hu
   let p32:=nn (fun hu=>k33 p30 p31 hu)
   let p33:=fun hu=>k188 hu p32
   k21 p0 p29 p33
  have k328:c 43 ≠ 2 → c 9 ≠ 0 → c 46 ≠ 2 → c 37 ≠ 2 → c 42 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k281 hu
   let p2:=fun hu=>k327 hu a2 a3 a4 a5
   let p3:=fun hu=>k310 hu a0 p2 a5
   let p4:=nn (fun hu=>k11 a1 p3 hu)
   let p5:=fun hu=>k141 p4 hu
   let p6:=nn (fun hu=>k20 hu p1 p5)
   let p7:=fun hu=>k185 p6 hu
   let p8:=fun hu=>k139 p4 hu
   let p9:=nn (fun hu=>k18 p2 hu p8)
   let p10:=fun hu=>k163 p9 hu
   let p11:=nn (fun hu=>k21 p7 p10 hu)
   let p12:=fun hu=>k188 p11 hu
   let p13:=nn (fun hu=>k33 hu p0 p12)
   let p14:=fun hu=>k64 hu p13
   let p15:=fun hu=>k298 hu a1 a0
   let p16:=fun hu=>k300 hu a0 a5
   let p17:=fun hu=>k326 hu p15 p16 a0
   let p18:=nn (fun hu=>k43 p17 hu a3)
   let p19:=fun hu=>k258 hu p18
   let p20:=nn (fun hu=>k306 p15 p19 p16 a0 hu)
   let p21:=fun hu=>k181 p20 hu
   let p22:=nn (fun hu=>k42 hu p19 p21)
   let p23:=fun hu=>k117 hu p22
   let p24:=fun hu=>k266 p18 hu
   let p25:=nn (fun hu=>k50 a4 p24 hu)
   let p26:=fun hu=>k122 hu p25
   let p27:=nn (fun hu=>k8 p23 hu p26)
   let p28:=fun hu=>k60 hu p27
   let p29:=nn (fun hu=>k2 p14 p28 hu)
   let p30:=fun hu=>k123 p27 hu
   let p31:=nn (fun hu=>k57 hu p30 a2)
   let p32:=fun hu=>k207 hu p31
   let p33:=fun hu=>k282 hu
   let p34:=nn (fun hu=>k26 p32 p33 hu)
   k63 p29 p34
  have k329:c 9 ≠ 0 → c 24 = 0 → c 3 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k192 hu a1
   let p1:=fun hu=>k289 hu a2
   let p2:=fun hu=>k219 a1 hu
   let p3:=fun hu=>k285 hu
   let p4:=nn (fun hu=>k45 p2 p3 hu)
   let p5:=fun hu=>k264 hu p4
   let p6:=fun hu=>k307 p5 hu a2
   let p7:=fun hu=>k221 a1 hu
   let p8:=nn (fun hu=>k328 hu a0 p6 p5 p7 p1)
   let p9:=fun hu=>k154 hu p8
   let p10:=nn (fun hu=>k13 hu p1 p9)
   let p11:=fun hu=>k77 hu p10
   let p12:=nn (fun hu=>k4 p11 hu a2)
   let p13:=fun hu=>k80 p12 hu
   let p14:=fun hu=>k327 hu p6 p5 p7 p1
   let p15:=fun hu=>k146 hu p8
   let p16:=nn (fun hu=>k11 a0 hu p15)
   let p17:=fun hu=>k138 p16 hu
   let p18:=nn (fun hu=>k18 p14 p17 hu)
   let p19:=fun hu=>k167 p18 hu
   k22 p0 p13 p19
  have k330:c 43 = 2 → c 24 = 0 → c 3 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k277 hu
   let p1:=nn (fun hu=>k329 hu a1 a2)
   let p2:=fun hu=>k137 p1 hu
   let p3:=fun hu=>k192 hu a1
   let p4:=fun hu=>k289 hu a2
   let p5:=fun hu=>k154 hu a0
   let p6:=nn (fun hu=>k13 hu p4 p5)
   let p7:=fun hu=>k77 hu p6
   let p8:=nn (fun hu=>k4 p7 hu a2)
   let p9:=fun hu=>k80 p8 hu
   let p10:=nn (fun hu=>k22 p3 p9 hu)
   let p11:=fun hu=>k167 hu p10
   let p12:=nn (fun hu=>k18 p2 hu p11)
   let p13:=fun hu=>k163 p12 hu
   let p14:=fun hu=>k146 hu a0
   let p15:=fun hu=>k290 hu p2 p14
   let p16:=nn (fun hu=>k21 hu p13 p15)
   let p17:=fun hu=>k197 p10 hu
   let p18:=nn (fun hu=>k291 p16 p17 hu)
   let p19:=fun hu=>k59 p18 hu
   let p20:=fun hu=>k221 a1 hu
   let p21:=fun hu=>k189 p16 hu
   let p22:=nn (fun hu=>k36 p21 hu p17)
   let p23:=fun hu=>k240 p22 hu
   let p24:=nn (fun hu=>k50 p20 p23 hu)
   let p25:=fun hu=>k122 hu p24
   let p26:=nn (fun hu=>k8 p19 hu p25)
   let p27:=fun hu=>k123 p26 hu
   let p28:=fun hu=>k219 a1 hu
   let p29:=fun hu=>k285 hu
   let p30:=nn (fun hu=>k45 p28 p29 hu)
   let p31:=fun hu=>k264 hu p30
   let p32:=fun hu=>k307 p31 hu a2
   let p33:=nn (fun hu=>k57 hu p27 p32)
   let p34:=fun hu=>k159 hu p33
   let p35:=fun hu=>k280 hu
   let p36:=nn (fun hu=>k16 p34 p35 hu)
   let p37:=fun hu=>k70 hu p36
   let p38:=nn (fun hu=>k3 p0 hu p37)
   let p39:=fun hu=>k73 p38 hu
   let p40:=fun hu=>k214 hu a0
   let p41:=nn (fun hu=>k28 hu p39 p40)
   let p42:=fun hu=>k198 hu p41
   let p43:=fun hu=>k182 hu p33
   let p44:=fun hu=>k71 p38 hu
   let p45:=nn (fun hu=>k19 p43 p44 hu)
   let p46:=fun hu=>k178 p45 hu
   let p47:=nn (fun hu=>k25 p42 hu p46)
   let p48:=fun hu=>k202 p47 hu
   let p49:=fun hu=>k248 hu a0
   let p50:=nn (fun hu=>k37 hu p48 p49)
   let p51:=fun hu=>k242 p50 hu
   let p52:=fun hu=>k284 hu
   let p53:=fun hu=>k118 p26 hu
   let p54:=fun hu=>k181 p45 hu
   let p55:=nn (fun hu=>k42 hu p53 p54)
   let p56:=fun hu=>k260 p55 hu
   let p57:=fun hu=>k205 p47 hu
   let p58:=nn (fun hu=>k46 p56 p57 hu)
   let p59:=fun hu=>k256 hu p58
   k41 p51 p52 p59
  have k331:c 7 = 1 → c 39 ≠ 2 → c 20 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=fun hu=>k123 a0 hu
   let p2:=nn (fun hu=>k57 hu p1 a3)
   let p3:=fun hu=>k182 hu p2
   let p4:=fun hu=>k277 hu
   let p5:=fun hu=>k159 hu p2
   let p6:=fun hu=>k280 hu
   let p7:=nn (fun hu=>k16 p5 p6 hu)
   let p8:=fun hu=>k70 hu p7
   let p9:=nn (fun hu=>k3 p4 hu p8)
   let p10:=fun hu=>k71 p9 hu
   let p11:=nn (fun hu=>k19 p3 p10 hu)
   let p12:=fun hu=>k181 p11 hu
   let p13:=nn (fun hu=>k42 hu p0 p12)
   let p14:=fun hu=>k260 p13 hu
   let p15:=fun hu=>k178 p11 hu
   let p16:=nn (fun hu=>k25 a2 hu p15)
   let p17:=fun hu=>k205 p16 hu
   k46 p14 p17 a1
  have k332:c 14 = 1 → c 0 ≠ 0 → c 18 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=nn (fun hu=>k21 hu p0 a2)
   let p2:=fun hu=>k166 a0 hu
   let p3:=nn (fun hu=>k22 a3 p2 hu)
   let p4:=fun hu=>k197 p3 hu
   k291 p1 p4 a1
  have k333:c 14 = 2 → c 19 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k289 hu a2
   let p1:=fun hu=>k151 hu a0
   let p2:=nn (fun hu=>k13 hu p0 p1)
   let p3:=fun hu=>k77 hu p2
   let p4:=fun hu=>k167 a0 hu
   let p5:=nn (fun hu=>k22 a1 hu p4)
   let p6:=fun hu=>k80 hu p5
   k4 p3 p6 a2
  have k334:c 24 = 0 → c 3 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k329 hu a0 a1)
   let p1:=fun hu=>k137 p0 hu
   let p2:=fun hu=>k192 hu a0
   let p3:=fun hu=>k333 hu p2 a1
   let p4:=nn (fun hu=>k18 p1 hu p3)
   let p5:=fun hu=>k12 p0 hu
   let p6:=fun hu=>k290 hu p1 p5
   let p7:=nn (fun hu=>k332 p4 hu p6 p2)
   let p8:=fun hu=>k59 p7 hu
   let p9:=fun hu=>k144 p0 hu
   let p10:=fun hu=>k330 hu a0 a1
   let p11:=nn (fun hu=>k54 p9 hu p10)
   let p12:=fun hu=>k247 hu p11
   let p13:=fun hu=>k142 p0 hu
   let p14:=fun hu=>k286 hu
   let p15:=nn (fun hu=>k48 p13 p14 hu)
   let p16:=fun hu=>k245 hu p15
   let p17:=nn (fun hu=>k37 hu p12 p16)
   let p18:=fun hu=>k242 p17 hu
   let p19:=fun hu=>k284 hu
   let p20:=nn (fun hu=>k41 p18 p19 hu)
   let p21:=fun hu=>k256 p20 hu
   let p22:=fun hu=>k201 hu p17
   let p23:=fun hu=>k219 a0 hu
   let p24:=fun hu=>k285 hu
   let p25:=nn (fun hu=>k45 p23 p24 hu)
   let p26:=fun hu=>k264 hu p25
   let p27:=fun hu=>k307 p26 hu a1
   let p28:=fun hu=>k331 hu p21 p22 p27
   let p29:=nn (fun hu=>k8 p8 p28 hu)
   let p30:=fun hu=>k221 a0 hu
   let p31:=fun hu=>k66 p7 hu
   let p32:=fun hu=>k166 p4 hu
   let p33:=nn (fun hu=>k22 p2 p32 hu)
   let p34:=fun hu=>k197 p33 hu
   let p35:=nn (fun hu=>k36 p31 hu p34)
   let p36:=fun hu=>k240 p35 hu
   let p37:=nn (fun hu=>k50 p30 p36 hu)
   k122 p29 p37
  have k335:c 16 = 1 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k183 a0 hu
   let p1:=nn (fun hu=>k57 hu p0 a1)
   let p2:=fun hu=>k159 hu p1
   let p3:=fun hu=>k280 hu
   let p4:=fun hu=>k277 hu
   let p5:=fun hu=>k71 hu a0
   let p6:=nn (fun hu=>k3 p4 p5 hu)
   let p7:=fun hu=>k70 p6 hu
   k16 p2 p3 p7
  have k336:c 36 = 1 → c 37 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k261 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a2)
   let p2:=fun hu=>k270 p1 hu
   let p3:=fun hu=>k287 hu
   let p4:=fun hu=>k258 a0 hu
   let p5:=nn (fun hu=>k43 a1 p4 hu)
   let p6:=fun hu=>k269 p5 hu
   k55 p2 p3 p6
  have k337:c 31 = 0 → c 46 ≠ 2 → c 7 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k201 hu a0
   let p1:=fun hu=>k242 a0 hu
   let p2:=fun hu=>k284 hu
   let p3:=nn (fun hu=>k41 p1 p2 hu)
   let p4:=fun hu=>k256 p3 hu
   let p5:=fun hu=>k331 hu p4 p0 a1
   let p6:=nn (fun hu=>k8 a2 p5 hu)
   let p7:=fun hu=>k122 p6 hu
   let p8:=nn (fun hu=>k50 hu a3 p7)
   let p9:=fun hu=>k265 hu p8
   let p10:=fun hu=>k336 hu p9 p4
   let p11:=fun hu=>k119 p6 hu
   let p12:=nn (fun hu=>k42 hu p10 p11)
   let p13:=fun hu=>k260 p12 hu
   let p14:=nn (fun hu=>k46 p13 hu p4)
   let p15:=fun hu=>k205 hu p14
   let p16:=fun hu=>k179 hu p12
   let p17:=fun hu=>k335 hu a1
   let p18:=nn (fun hu=>k19 p16 p17 hu)
   let p19:=fun hu=>k178 p18 hu
   k25 p0 p15 p19
  have k338:c 16 = 2 → c 23 ≠ 2 → c 20 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k178 a0 hu
   let p1:=nn (fun hu=>k25 hu a2 p0)
   let p2:=fun hu=>k198 p1 hu
   let p3:=fun hu=>k277 hu
   let p4:=fun hu=>k72 hu a0
   let p5:=nn (fun hu=>k3 p3 hu p4)
   let p6:=fun hu=>k73 p5 hu
   k28 p2 p6 a1
  have k339:c 39 ≠ 2 → c 36 ≠ 0 → c 20 ≠ 0 → c 46 ≠ 2 → c 7 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k331 hu a0 a2 a3
   let p1:=nn (fun hu=>k8 a4 p0 hu)
   let p2:=fun hu=>k119 p1 hu
   let p3:=nn (fun hu=>k42 a1 hu p2)
   let p4:=fun hu=>k122 p1 hu
   let p5:=nn (fun hu=>k50 hu a5 p4)
   let p6:=fun hu=>k265 hu p5
   k336 p3 p6 a0
  have k340:c 0 = 0 → c 7 ≠ 0 → c 14 = 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k62 a0 hu
   let p1:=fun hu=>k282 hu
   let p2:=nn (fun hu=>k26 p0 p1 hu)
   let p3:=fun hu=>k208 p2 hu
   let p4:=fun hu=>k335 hu p3
   let p5:=fun hu=>k138 hu a2
   let p6:=fun hu=>k163 a2 hu
   let p7:=fun hu=>k64 a0 hu
   let p8:=fun hu=>k283 hu
   let p9:=nn (fun hu=>k33 p7 p8 hu)
   let p10:=fun hu=>k188 hu p9
   let p11:=nn (fun hu=>k21 hu p6 p10)
   let p12:=fun hu=>k185 hu p11
   let p13:=fun hu=>k281 hu
   let p14:=nn (fun hu=>k20 p12 p13 hu)
   let p15:=fun hu=>k141 hu p14
   let p16:=nn (fun hu=>k11 hu p5 p15)
   let p17:=fun hu=>k144 p16 hu
   let p18:=fun hu=>k337 hu p3 a1 a3
   let p19:=fun hu=>k142 p16 hu
   let p20:=fun hu=>k286 hu
   let p21:=nn (fun hu=>k48 p19 p20 hu)
   let p22:=fun hu=>k245 hu p21
   let p23:=nn (fun hu=>k37 p18 hu p22)
   let p24:=fun hu=>k247 p23 hu
   let p25:=nn (fun hu=>k54 p17 p24 hu)
   let p26:=fun hu=>k214 hu p25
   let p27:=fun hu=>k202 hu p23
   let p28:=fun hu=>k338 hu p26 p27
   let p29:=nn (fun hu=>k19 hu p4 p28)
   let p30:=fun hu=>k176 p29 hu
   let p31:=nn (fun hu=>k25 p30 p27 hu)
   let p32:=fun hu=>k179 p29 hu
   let p33:=nn (fun hu=>k339 hu p32 p30 p3 a1 a3)
   k206 p31 p33
  have k341:c 7 = 2 → c 0 ≠ 0 → c 30 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k122 a0 hu
   let p1:=nn (fun hu=>k50 hu a3 p0)
   let p2:=fun hu=>k239 hu p1
   let p3:=fun hu=>k61 hu a0
   let p4:=nn (fun hu=>k2 a1 hu p3)
   let p5:=fun hu=>k67 p4 hu
   k36 p2 p5 a2
  have k342:c 7 ≠ 0 → c 19 = 2 → c 14 = 1 → c 14 ≠ 0 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k81 hu a1
   let p1:=fun hu=>k334 hu p0
   let p2:=fun hu=>k194 a1 hu
   let p3:=nn (fun hu=>k29 p1 hu p2)
   let p4:=fun hu=>k222 p3 hu
   let p5:=fun hu=>k340 hu a0 a2 p4
   let p6:=fun hu=>k24 hu a1
   let p7:=nn (fun hu=>k332 a2 p5 hu p6)
   let p8:=nn (fun hu=>k290 p7 a3 hu)
   let p9:=fun hu=>k12 hu p8
   let p10:=fun hu=>k146 p8 hu
   let p11:=fun hu=>k298 hu p9 p10
   let p12:=fun hu=>k197 a1 hu
   let p13:=fun hu=>k341 hu p5 p12 p4
   let p14:=nn (fun hu=>k8 a0 hu p13)
   let p15:=fun hu=>k118 p14 hu
   let p16:=fun hu=>k150 hu a2
   let p17:=fun hu=>k300 hu p10 p16
   let p18:=nn (fun hu=>k306 p11 p15 p17 p10 hu)
   let p19:=fun hu=>k282 hu
   let p20:=fun hu=>k60 hu p14
   let p21:=nn (fun hu=>k2 p5 p20 hu)
   let p22:=fun hu=>k63 p21 hu
   let p23:=nn (fun hu=>k26 hu p19 p22)
   let p24:=fun hu=>k207 p23 hu
   let p25:=fun hu=>k123 p14 hu
   let p26:=nn (fun hu=>k57 p24 p25 hu)
   k184 p18 p26
  have k343:c 19 = 2 → c 14 = 1 → c 14 ≠ 0 → c 47 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k342 hu a0 a1 a2 a3)
   let p1:=fun hu=>k59 hu p0
   let p2:=fun hu=>k24 hu a0
   let p3:=nn (fun hu=>k332 a1 p1 hu p2)
   let p4:=nn (fun hu=>k290 p3 a2 hu)
   let p5:=fun hu=>k146 p4 hu
   let p6:=fun hu=>k12 hu p4
   let p7:=fun hu=>k120 p0 hu
   let p8:=fun hu=>k81 hu a0
   let p9:=fun hu=>k334 hu p8
   let p10:=fun hu=>k194 a0 hu
   let p11:=nn (fun hu=>k29 p9 hu p10)
   let p12:=fun hu=>k222 p11 hu
   let p13:=nn (fun hu=>k50 p7 p12 hu)
   let p14:=fun hu=>k267 hu p13
   let p15:=fun hu=>k307 p14 hu p8
   let p16:=fun hu=>k150 hu a1
   k328 p5 p6 p15 p14 p7 p16
  have k344:c 7 = 0 → c 18 ≠ 1 → c 14 ≠ 0 → c 47 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=fun hu=>k83 hu a3
   let p2:=fun hu=>k334 hu p1
   let p3:=fun hu=>k276 hu a3
   let p4:=fun hu=>k325 hu p3
   let p5:=nn (fun hu=>k29 p2 hu p4)
   let p6:=fun hu=>k222 p5 hu
   let p7:=nn (fun hu=>k50 p0 p6 hu)
   let p8:=fun hu=>k241 hu p7
   let p9:=fun hu=>k59 hu a0
   let p10:=fun hu=>k291 hu p8 p9
   let p11:=nn (fun hu=>k21 p10 a1 hu)
   let p12:=nn (fun hu=>k290 p11 a2 hu)
   let p13:=fun hu=>k146 p12 hu
   let p14:=fun hu=>k12 hu p12
   let p15:=fun hu=>k267 hu p7
   let p16:=fun hu=>k307 p15 hu p1
   let p17:=fun hu=>k289 hu p1
   k328 p13 p14 p16 p15 p0 p17
  have k345:c 30 ≠ 2 → c 46 ≠ 2 → c 0 ≠ 0 → c 7 ≠ 0 → c 30 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k282 hu
   let p1:=nn (fun hu=>k36 a4 hu a0)
   let p2:=fun hu=>k67 hu p1
   let p3:=nn (fun hu=>k2 a2 p2 hu)
   let p4:=fun hu=>k63 p3 hu
   let p5:=nn (fun hu=>k26 hu p0 p4)
   let p6:=fun hu=>k341 hu a2 a0 a5
   let p7:=nn (fun hu=>k8 a3 hu p6)
   let p8:=fun hu=>k123 p7 hu
   let p9:=nn (fun hu=>k57 hu p8 a1)
   k207 p5 p9
  have k346:c 46 ≠ 2 → c 0 ≠ 0 → c 7 ≠ 0 → c 30 ≠ 0 → c 18 ≠ 1 → c 9 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k335 hu a0
   let p1:=nn (fun hu=>k345 hu a0 a1 a2 a3 a6)
   let p2:=fun hu=>k191 hu p1
   let p3:=nn (fun hu=>k21 hu a4 p2)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k281 hu
   let p6:=nn (fun hu=>k20 p4 p5 hu)
   let p7:=fun hu=>k141 hu p6
   let p8:=nn (fun hu=>k11 hu a5 p7)
   let p9:=fun hu=>k144 p8 hu
   let p10:=fun hu=>k337 hu a0 a2 a6
   let p11:=fun hu=>k142 p8 hu
   let p12:=fun hu=>k286 hu
   let p13:=nn (fun hu=>k48 p11 p12 hu)
   let p14:=fun hu=>k245 hu p13
   let p15:=nn (fun hu=>k37 p10 hu p14)
   let p16:=fun hu=>k247 p15 hu
   let p17:=nn (fun hu=>k54 p9 p16 hu)
   let p18:=fun hu=>k214 hu p17
   let p19:=fun hu=>k202 hu p15
   let p20:=fun hu=>k338 hu p18 p19
   let p21:=nn (fun hu=>k19 hu p0 p20)
   let p22:=fun hu=>k176 p21 hu
   let p23:=nn (fun hu=>k25 p22 p19 hu)
   let p24:=fun hu=>k179 p21 hu
   let p25:=nn (fun hu=>k339 hu p24 p22 a0 a2 a6)
   k206 p23 p25
  have k347:c 14 = 1 → c 14 ≠ 0 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k83 hu a2
   let p1:=fun hu=>k334 hu p0
   let p2:=fun hu=>k163 a0 hu
   let p3:=fun hu=>k344 hu p2 a1 a2
   let p4:=fun hu=>k276 hu a2
   let p5:=fun hu=>k325 hu p4
   let p6:=nn (fun hu=>k29 p1 hu p5)
   let p7:=fun hu=>k222 p6 hu
   let p8:=fun hu=>k340 hu p3 a0 p7
   let p9:=fun hu=>k166 a0 hu
   let p10:=fun hu=>k343 hu a0 a1 a2
   let p11:=nn (fun hu=>k22 hu p9 p10)
   let p12:=fun hu=>k195 p11 hu
   let p13:=fun hu=>k138 hu a0
   let p14:=nn (fun hu=>k346 hu p8 p3 p12 p2 p13 p7)
   let p15:=nn (fun hu=>k307 hu p14 p0)
   let p16:=fun hu=>k267 p15 hu
   let p17:=fun hu=>k259 hu p15
   let p18:=fun hu=>k287 hu
   let p19:=fun hu=>k304 hu p14 p0
   let p20:=nn (fun hu=>k55 hu p18 p19)
   let p21:=fun hu=>k270 hu p20
   let p22:=fun hu=>k184 hu p14
   let p23:=fun hu=>k124 hu p14
   let p24:=fun hu=>k150 hu a0
   k312 a1 p1 p16 p17 p21 p8 p22 p23 p24
  have k348:c 46 = 2 → c 0 ≠ 0 → c 7 ≠ 0 → c 18 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k124 hu a0
   let p1:=nn (fun hu=>k8 a2 hu p0)
   let p2:=nn (fun hu=>k307 hu a0 a4)
   let p3:=fun hu=>k267 p2 hu
   k308 p1 a3 p3 a1
  have k349:c 43 = 2 → c 46 ≠ 2 → c 7 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu a1
   let p1:=fun hu=>k214 hu a0
   let p2:=fun hu=>k337 hu a1 a2 a3
   let p3:=fun hu=>k248 hu a0
   let p4:=nn (fun hu=>k37 p2 hu p3)
   let p5:=fun hu=>k202 hu p4
   let p6:=fun hu=>k338 hu p1 p5
   let p7:=nn (fun hu=>k19 hu p0 p6)
   let p8:=fun hu=>k176 p7 hu
   let p9:=nn (fun hu=>k25 p8 p5 hu)
   let p10:=fun hu=>k179 p7 hu
   let p11:=nn (fun hu=>k339 hu p10 p8 a1 a2 a3)
   k206 p9 p11
  have k350:c 46 ≠ 2 → c 7 ≠ 0 → c 14 ≠ 0 → c 47 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k83 hu a3
   let p1:=fun hu=>k334 hu p0
   let p2:=fun hu=>k276 hu a3
   let p3:=fun hu=>k325 hu p2
   let p4:=nn (fun hu=>k29 p1 hu p3)
   let p5:=fun hu=>k222 p4 hu
   let p6:=fun hu=>k337 hu a0 a1 p5
   let p7:=fun hu=>k289 hu p0
   let p8:=fun hu=>k347 hu a2 a3
   let p9:=nn (fun hu=>k18 a2 p8 hu)
   let p10:=fun hu=>k151 hu p9
   let p11:=nn (fun hu=>k13 hu p7 p10)
   let p12:=fun hu=>k152 p11 hu
   let p13:=fun hu=>k349 hu a0 a1 p5
   let p14:=nn (fun hu=>k54 p12 hu p13)
   let p15:=fun hu=>k247 hu p14
   let p16:=nn (fun hu=>k37 p6 p15 hu)
   let p17:=fun hu=>k310 hu p13 a2 p7
   let p18:=fun hu=>k139 hu p9
   let p19:=nn (fun hu=>k11 hu p17 p18)
   let p20:=fun hu=>k142 p19 hu
   let p21:=fun hu=>k286 hu
   let p22:=nn (fun hu=>k48 p20 p21 hu)
   k245 p16 p22
  have k351:c 7 ≠ 0 → c 14 ≠ 0 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k350 hu a0 a1 a2)
   let p1:=fun hu=>k347 hu a1 a2
   let p2:=nn (fun hu=>k18 a1 p1 hu)
   let p3:=fun hu=>k164 p2 hu
   let p4:=fun hu=>k83 hu a2
   let p5:=nn (fun hu=>k348 p0 hu a0 p3 p4)
   let p6:=fun hu=>k282 hu
   let p7:=fun hu=>k208 hu p0
   let p8:=nn (fun hu=>k26 hu p6 p7)
   k62 p5 p8
  have k352:c 14 ≠ 0 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k347 hu a0 a1
   let p1:=nn (fun hu=>k18 a0 p0 hu)
   let p2:=fun hu=>k83 hu a1
   let p3:=nn (fun hu=>k333 p1 hu p2)
   let p4:=fun hu=>k195 p3 hu
   let p5:=nn (fun hu=>k351 hu a0 a1)
   let p6:=nn (fun hu=>k344 p5 hu a0 a1)
   let p7:=fun hu=>k190 p6 hu
   let p8:=fun hu=>k120 p5 hu
   let p9:=fun hu=>k334 hu p2
   let p10:=fun hu=>k276 hu a1
   let p11:=fun hu=>k325 hu p10
   let p12:=nn (fun hu=>k29 p9 hu p11)
   let p13:=fun hu=>k222 p12 hu
   let p14:=nn (fun hu=>k50 p8 p13 hu)
   let p15:=fun hu=>k241 hu p14
   k36 p4 p7 p15
  have k353:c 42 ≠ 0 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k352 hu a1)
   let p1:=fun hu=>k83 hu a1
   let p2:=fun hu=>k334 hu p1
   let p3:=fun hu=>k276 hu a1
   let p4:=fun hu=>k325 hu p3
   let p5:=nn (fun hu=>k29 p2 hu p4)
   let p6:=fun hu=>k222 p5 hu
   let p7:=nn (fun hu=>k50 a0 p6 hu)
   let p8:=fun hu=>k267 hu p7
   let p9:=fun hu=>k307 p8 hu p1
   let p10:=fun hu=>k289 hu p1
   k327 p0 p9 p8 a0 p10
  have k354:c 47 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k352 hu a0)
   let p1:=fun hu=>k137 hu p0
   let p2:=fun hu=>k149 hu p0
   let p3:=fun hu=>k83 hu a0
   let p4:=fun hu=>k289 hu p3
   let p5:=nn (fun hu=>k13 p2 p4 hu)
   let p6:=fun hu=>k154 p5 hu
   let p7:=fun hu=>k298 hu p1 p6
   let p8:=nn (fun hu=>k353 hu a0)
   let p9:=fun hu=>k120 hu p8
   let p10:=fun hu=>k283 hu
   let p11:=fun hu=>k162 p0 hu
   let p12:=fun hu=>k239 hu p8
   let p13:=fun hu=>k165 p0 hu
   let p14:=fun hu=>k334 hu p3
   let p15:=fun hu=>k276 hu a0
   let p16:=fun hu=>k325 hu p15
   let p17:=nn (fun hu=>k29 p14 hu p16)
   let p18:=fun hu=>k193 hu p17
   let p19:=nn (fun hu=>k22 p13 p18 hu)
   let p20:=fun hu=>k197 p19 hu
   let p21:=nn (fun hu=>k36 p12 hu p20)
   let p22:=fun hu=>k190 hu p21
   let p23:=nn (fun hu=>k21 p11 p22 hu)
   let p24:=fun hu=>k188 p23 hu
   let p25:=nn (fun hu=>k33 hu p10 p24)
   let p26:=fun hu=>k64 hu p25
   let p27:=fun hu=>k51 p8 hu
   let p28:=fun hu=>k341 hu p26 p20 p27
   let p29:=nn (fun hu=>k8 p9 hu p28)
   let p30:=fun hu=>k118 p29 hu
   let p31:=fun hu=>k300 hu p6 p4
   let p32:=nn (fun hu=>k345 p20 hu p26 p9 p12 p27)
   let p33:=fun hu=>k184 hu p32
   k306 p7 p30 p31 p6 p33
  have k355:c 47 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k288 hu
   let p1:=fun hu=>k354 hu
   k58 a0 p0 p1
  have k356:c 3 = 0 → False :=fun a0=>
   let p0:=fun hu=>k82 a0 hu
   k355 p0
  have k357:c 45 = 0 → False :=fun a0=>
   let p0:=fun hu=>k275 a0 hu
   k355 p0
  have k358:c 46 = 2 → c 42 ≠ 2 → c 3 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k124 hu a0
   let p1:=nn (fun hu=>k8 a3 hu p0)
   let p2:=fun hu=>k118 p1 hu
   let p3:=nn (fun hu=>k307 hu a0 a2)
   let p4:=fun hu=>k259 hu p3
   let p5:=nn (fun hu=>k42 hu p2 p4)
   let p6:=fun hu=>k179 hu p5
   let p7:=fun hu=>k184 hu a0
   let p8:=nn (fun hu=>k19 p6 hu p7)
   let p9:=fun hu=>k177 p8 hu
   let p10:=fun hu=>k287 hu
   let p11:=fun hu=>k304 hu a0 a2
   let p12:=nn (fun hu=>k55 hu p10 p11)
   let p13:=fun hu=>k270 hu p12
   let p14:=fun hu=>k282 hu
   let p15:=fun hu=>k208 hu a0
   let p16:=nn (fun hu=>k26 hu p14 p15)
   let p17:=fun hu=>k62 hu p16
   let p18:=fun hu=>k309 hu a1 p4 p13 p17 p7 p0
   let p19:=fun hu=>k334 hu a2
   let p20:=fun hu=>k289 hu a2
   let p21:=nn (fun hu=>k312 hu p19 a1 p4 p13 p17 p7 p0 p20)
   let p22:=fun hu=>k149 hu p21
   let p23:=nn (fun hu=>k13 p22 p20 hu)
   let p24:=fun hu=>k154 p23 hu
   let p25:=fun hu=>k298 hu p18 p24
   let p26:=nn (fun hu=>k299 hu p9 p25 p24 p7)
   k300 p26 p24 p20
  have k359:c 14 = 0 → c 46 ≠ 2 → c 30 ≠ 0 → c 42 ≠ 1 → c 19 ≠ 1 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=fun hu=>k165 a0 hu
   let p2:=nn (fun hu=>k22 p1 a4 hu)
   let p3:=fun hu=>k197 p2 hu
   let p4:=nn (fun hu=>k36 a2 hu p3)
   let p5:=fun hu=>k190 hu p4
   let p6:=nn (fun hu=>k21 p0 p5 hu)
   let p7:=nn (fun hu=>k345 p3 a1 hu a5 a2 a3)
   let p8:=fun hu=>k64 p7 hu
   let p9:=fun hu=>k283 hu
   let p10:=nn (fun hu=>k33 p8 p9 hu)
   k188 p6 p10
  have k360:c 14 = 1 → c 9 ≠ 1 → c 46 ≠ 2 → c 30 ≠ 0 → c 42 ≠ 1 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k340 hu a5 a0 a4
   let p1:=fun hu=>k163 a0 hu
   k346 a2 p0 a5 a3 p1 a1 a4
  have k361:c 42 ≠ 2 → c 42 ≠ 1 → c 3 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k358 hu a0 a2 a3
   let p1:=fun hu=>k337 hu p0 a3 a1
   let p2:=fun hu=>k349 hu p0 a3 a1
   let p3:=nn (fun hu=>k50 hu a1 a0)
   let p4:=fun hu=>k239 hu p3
   let p5:=fun hu=>k356 hu
   let p6:=nn (fun hu=>k4 p5 hu a2)
   let p7:=fun hu=>k80 p6 hu
   let p8:=fun hu=>k359 hu p0 p4 a1 p7 a3
   let p9:=fun hu=>k289 hu a2
   let p10:=fun hu=>k310 hu p2 p8 p9
   let p11:=fun hu=>k360 hu p10 p0 p4 a1 a3
   let p12:=nn (fun hu=>k18 p8 p11 hu)
   let p13:=fun hu=>k139 hu p12
   let p14:=nn (fun hu=>k11 hu p10 p13)
   let p15:=fun hu=>k144 p14 hu
   let p16:=nn (fun hu=>k54 p15 hu p2)
   let p17:=fun hu=>k247 hu p16
   let p18:=fun hu=>k142 p14 hu
   let p19:=fun hu=>k286 hu
   let p20:=nn (fun hu=>k48 p18 p19 hu)
   let p21:=fun hu=>k245 hu p20
   k37 p1 p17 p21
  have k362:c 42 ≠ 1 → c 3 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k361 hu a0 a1 a2)
   let p1:=fun hu=>k267 hu p0
   let p2:=fun hu=>k307 p1 hu a1
   let p3:=fun hu=>k337 hu p2 a2 a0
   let p4:=fun hu=>k349 hu p2 a2 a0
   let p5:=fun hu=>k52 hu p0
   let p6:=fun hu=>k289 hu a1
   let p7:=nn (fun hu=>k328 p4 hu p2 p1 p5 p6)
   let p8:=fun hu=>k144 p7 hu
   let p9:=nn (fun hu=>k54 p8 hu p4)
   let p10:=fun hu=>k247 hu p9
   let p11:=fun hu=>k142 p7 hu
   let p12:=fun hu=>k286 hu
   let p13:=nn (fun hu=>k48 p11 p12 hu)
   let p14:=fun hu=>k245 hu p13
   k37 p3 p10 p14
  have k363:c 31 = 0 → c 39 ≠ 0 → c 37 ≠ 0 → c 36 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=fun hu=>k284 hu
   let p2:=nn (fun hu=>k41 p0 p1 hu)
   let p3:=fun hu=>k256 p2 hu
   let p4:=fun hu=>k336 hu a2 p3
   let p5:=nn (fun hu=>k42 hu p4 a3)
   let p6:=fun hu=>k179 hu p5
   let p7:=nn (fun hu=>k19 p6 a4 hu)
   let p8:=fun hu=>k201 hu a0
   let p9:=nn (fun hu=>k46 a1 hu p3)
   let p10:=fun hu=>k205 hu p9
   let p11:=nn (fun hu=>k25 p8 p10 hu)
   k178 p7 p11
  have k364:c 9 = 2 → c 18 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k141 a0 hu
   let p2:=nn (fun hu=>k20 hu p0 p1)
   let p3:=fun hu=>k185 p2 hu
   let p4:=fun hu=>k139 a0 hu
   let p5:=nn (fun hu=>k18 a2 hu p4)
   let p6:=fun hu=>k163 p5 hu
   k21 p3 p6 a1
  have k365:c 43 ≠ 2 → c 9 ≠ 2 → c 31 ≠ 0 → c 14 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k310 hu a0 a3 a4
   let p1:=nn (fun hu=>k11 hu p0 a1)
   let p2:=fun hu=>k144 p1 hu
   let p3:=nn (fun hu=>k54 p2 hu a0)
   let p4:=fun hu=>k247 hu p3
   let p5:=fun hu=>k142 p1 hu
   let p6:=fun hu=>k286 hu
   let p7:=nn (fun hu=>k48 p5 p6 hu)
   let p8:=fun hu=>k245 hu p7
   k37 a2 p4 p8
  have k366:c 3 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k362 hu a0 a1)
   let p1:=fun hu=>k53 p0 hu
   let p2:=fun hu=>k358 hu p1 a0 a1
   let p3:=fun hu=>k335 hu p2
   let p4:=fun hu=>k356 hu
   let p5:=nn (fun hu=>k4 p4 hu a0)
   let p6:=fun hu=>k80 p5 hu
   let p7:=fun hu=>k334 hu a0
   let p8:=fun hu=>k222 hu p0
   let p9:=nn (fun hu=>k29 p7 p8 hu)
   let p10:=fun hu=>k194 hu p9
   let p11:=nn (fun hu=>k22 hu p6 p10)
   let p12:=fun hu=>k195 p11 hu
   let p13:=fun hu=>k240 hu p0
   let p14:=nn (fun hu=>k36 p12 p13 hu)
   let p15:=fun hu=>k191 hu p14
   let p16:=fun hu=>k165 hu p11
   let p17:=fun hu=>k364 hu p15 p16
   let p18:=fun hu=>k287 hu
   let p19:=fun hu=>k285 hu
   let p20:=fun hu=>k220 p9 hu
   let p21:=nn (fun hu=>k45 hu p19 p20)
   let p22:=fun hu=>k263 hu p21
   let p23:=fun hu=>k266 hu p0
   let p24:=nn (fun hu=>k43 p22 p23 hu)
   let p25:=fun hu=>k269 p24 hu
   let p26:=nn (fun hu=>k55 hu p18 p25)
   let p27:=fun hu=>k270 hu p26
   let p28:=fun hu=>k121 hu p0
   let p29:=nn (fun hu=>k8 a1 p28 hu)
   let p30:=fun hu=>k119 p29 hu
   let p31:=fun hu=>k363 hu p27 p22 p30 p3
   let p32:=fun hu=>k289 hu a0
   let p33:=nn (fun hu=>k365 hu p17 p31 p16 p32)
   let p34:=fun hu=>k214 hu p33
   let p35:=fun hu=>k248 hu p33
   let p36:=nn (fun hu=>k37 p31 hu p35)
   let p37:=fun hu=>k202 hu p36
   let p38:=fun hu=>k338 hu p34 p37
   let p39:=nn (fun hu=>k19 hu p3 p38)
   let p40:=fun hu=>k179 p39 hu
   let p41:=nn (fun hu=>k42 p40 hu p30)
   let p42:=fun hu=>k176 p39 hu
   let p43:=nn (fun hu=>k25 p42 p37 hu)
   let p44:=fun hu=>k206 p43 hu
   k336 p41 p22 p44
  have k367:c 16 = 0 → c 37 ≠ 0 → c 36 ≠ 2 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k179 a0 hu
   let p1:=nn (fun hu=>k42 p0 hu a2)
   let p2:=fun hu=>k176 a0 hu
   let p3:=nn (fun hu=>k25 p2 a3 hu)
   let p4:=fun hu=>k206 p3 hu
   k336 p1 a1 p4
  have k368:c 23 = 2 → c 31 ≠ 0 → c 9 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 a0 hu
   let p1:=nn (fun hu=>k365 p0 a2 a1 a3 hu)
   let p2:=fun hu=>k278 hu
   let p3:=fun hu=>k161 hu a0
   let p4:=nn (fun hu=>k17 p2 hu p3)
   k147 p1 p4
  have k369:c 16 = 0 → c 39 ≠ 0 → c 36 ≠ 2 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k179 a0 hu
   let p1:=nn (fun hu=>k42 p0 hu a2)
   let p2:=fun hu=>k261 p1 hu
   let p3:=fun hu=>k176 a0 hu
   let p4:=nn (fun hu=>k25 p3 a3 hu)
   let p5:=fun hu=>k206 p4 hu
   k46 a1 p2 p5
  have k370:c 46 = 2 → c 19 ≠ 1 → c 18 ≠ 2 → c 14 ≠ 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k208 hu a0
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k62 hu p2
   let p4:=fun hu=>k124 hu a0
   let p5:=nn (fun hu=>k8 a4 hu p4)
   let p6:=fun hu=>k60 hu p5
   let p7:=nn (fun hu=>k2 p3 p6 hu)
   let p8:=fun hu=>k68 p7 hu
   let p9:=fun hu=>k291 hu p8 p3
   let p10:=nn (fun hu=>k308 p5 a2 hu p3)
   let p11:=fun hu=>k267 hu p10
   let p12:=fun hu=>k292 hu a1 a3 p11 a0
   k21 p9 p12 a2
  have k371:c 36 ≠ 2 → c 16 = 0 → c 20 ≠ 1 → c 46 ≠ 2 → c 24 ≠ 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k369 a1 hu a0 a2)
   let p1:=fun hu=>k47 p0 hu
   let p2:=fun hu=>k179 a1 hu
   let p3:=fun hu=>k176 a1 hu
   let p4:=nn (fun hu=>k339 p1 p2 p3 a3 a5 hu)
   let p5:=fun hu=>k222 hu p4
   let p6:=nn (fun hu=>k367 a1 hu a0 a2)
   let p7:=fun hu=>k263 p6 hu
   let p8:=fun hu=>k285 hu
   let p9:=nn (fun hu=>k45 p7 p8 hu)
   let p10:=fun hu=>k220 hu p9
   k29 a4 p5 p10
  have k372:c 20 ≠ 1 → c 23 ≠ 2 → c 46 ≠ 2 → c 24 ≠ 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k335 hu a2
   let p1:=fun hu=>k338 hu a1 a0
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k182 p2 hu
   let p4:=nn (fun hu=>k57 p3 hu a2)
   let p5:=fun hu=>k123 hu p4
   let p6:=nn (fun hu=>k371 hu p2 a0 a2 a3 a4)
   let p7:=fun hu=>k119 hu p6
   k8 a4 p5 p7
  have k373:c 31 ≠ 0 → c 19 = 0 → c 9 ≠ 2 → c 14 ≠ 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k368 hu a0 a2 a3
   let p1:=fun hu=>k23 a1 hu
   let p2:=fun hu=>k290 hu a3 a2
   let p3:=fun hu=>k370 hu p1 p2 a3 a4
   let p4:=fun hu=>k192 a1 hu
   let p5:=nn (fun hu=>k372 hu p0 p3 p4 a4)
   let p6:=fun hu=>k202 p5 hu
   let p7:=nn (fun hu=>k37 a0 p6 hu)
   let p8:=fun hu=>k248 p7 hu
   let p9:=nn (fun hu=>k365 p8 a2 a0 a3 hu)
   let p10:=fun hu=>k199 p5 hu
   let p11:=nn (fun hu=>k28 hu p10 p0)
   let p12:=fun hu=>k212 p11 hu
   let p13:=nn (fun hu=>k54 p12 hu p8)
   k153 p9 p13
  have k374:c 19 = 0 → c 9 ≠ 2 → c 14 ≠ 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k285 hu
   let p1:=fun hu=>k192 a0 hu
   let p2:=nn (fun hu=>k373 hu a0 a1 a2 a3)
   let p3:=fun hu=>k23 a0 hu
   let p4:=fun hu=>k290 hu a2 a1
   let p5:=fun hu=>k370 hu p3 p4 a2 a3
   let p6:=nn (fun hu=>k337 p2 p5 a3 hu)
   let p7:=fun hu=>k222 hu p6
   let p8:=nn (fun hu=>k29 p1 p7 hu)
   let p9:=fun hu=>k220 p8 hu
   let p10:=nn (fun hu=>k45 hu p0 p9)
   let p11:=fun hu=>k263 hu p10
   let p12:=fun hu=>k242 p2 hu
   let p13:=fun hu=>k284 hu
   let p14:=nn (fun hu=>k41 p12 p13 hu)
   let p15:=fun hu=>k256 p14 hu
   let p16:=fun hu=>k336 hu p11 p15
   let p17:=fun hu=>k121 hu p6
   let p18:=nn (fun hu=>k8 a3 p17 hu)
   let p19:=fun hu=>k119 p18 hu
   let p20:=nn (fun hu=>k42 hu p16 p19)
   let p21:=fun hu=>k335 hu p5
   let p22:=nn (fun hu=>k363 p2 hu p11 p19 p21)
   k260 p20 p22
  have k375:c 31 = 0 → c 37 ≠ 0 → c 46 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=fun hu=>k284 hu
   let p2:=nn (fun hu=>k41 p0 p1 hu)
   let p3:=fun hu=>k256 p2 hu
   let p4:=fun hu=>k336 hu a1 p3
   let p5:=nn (fun hu=>k337 a0 a2 a3 hu)
   let p6:=fun hu=>k121 hu p5
   let p7:=nn (fun hu=>k8 a3 p6 hu)
   let p8:=fun hu=>k119 p7 hu
   let p9:=nn (fun hu=>k42 hu p4 p8)
   let p10:=fun hu=>k335 hu a2
   let p11:=nn (fun hu=>k363 a0 hu a1 p8 p10)
   k260 p9 p11
  have k376:c 24 ≠ 0 → c 46 ≠ 2 → c 9 ≠ 2 → c 14 ≠ 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k285 hu
   let p1:=fun hu=>k374 hu a2 a3 a4
   let p2:=nn (fun hu=>k366 hu a4)
   let p3:=fun hu=>k81 p2 hu
   let p4:=nn (fun hu=>k22 p1 hu p3)
   let p5:=fun hu=>k193 p4 hu
   let p6:=nn (fun hu=>k29 a0 p5 hu)
   let p7:=fun hu=>k220 p6 hu
   let p8:=nn (fun hu=>k45 hu p0 p7)
   let p9:=fun hu=>k263 hu p8
   let p10:=fun hu=>k375 hu p9 a1 a4
   let p11:=fun hu=>k368 hu p10 a2 a3
   let p12:=nn (fun hu=>k372 hu p11 a1 a0 a4)
   let p13:=fun hu=>k202 p12 hu
   let p14:=nn (fun hu=>k37 p10 p13 hu)
   let p15:=fun hu=>k248 p14 hu
   let p16:=nn (fun hu=>k365 p15 a2 p10 a3 hu)
   let p17:=fun hu=>k199 p12 hu
   let p18:=nn (fun hu=>k28 hu p17 p11)
   let p19:=fun hu=>k212 p18 hu
   let p20:=nn (fun hu=>k54 p19 hu p15)
   k153 p16 p20
  have k377:c 26 = 0 → c 4 = 1 → c 5 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 a0 hu
   let p1:=fun hu=>k90 a1 hu
   let p2:=nn (fun hu=>k38 p0 p1 hu)
   let p3:=fun hu=>k254 p2 hu
   let p4:=nn (fun hu=>k40 a3 hu p3)
   let p5:=fun hu=>k111 hu p4
   let p6:=nn (fun hu=>k6 hu p5 a2)
   let p7:=fun hu=>k95 p6 hu
   let p8:=fun hu=>k357 hu
   let p9:=fun hu=>k113 p6 hu
   let p10:=fun hu=>k93 a1 hu
   let p11:=nn (fun hu=>k49 p9 p10 hu)
   let p12:=fun hu=>k274 p11 hu
   let p13:=nn (fun hu=>k56 p8 hu p12)
   let p14:=fun hu=>k156 hu p13
   let p15:=fun hu=>k128 hu a0
   let p16:=fun hu=>k107 p6 hu
   let p17:=fun hu=>k251 p2 hu
   let p18:=nn (fun hu=>k39 p16 hu p17)
   let p19:=fun hu=>k135 hu p18
   let p20:=nn (fun hu=>k10 p15 p19 hu)
   let p21:=fun hu=>k127 p20 hu
   k15 p7 p14 p21
  have k378:c 5 = 0 → c 11 ≠ 2 → c 41 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k95 a0 hu
   let p2:=nn (fun hu=>k15 p1 hu a1)
   let p3:=fun hu=>k156 p2 hu
   let p4:=fun hu=>k113 a0 hu
   let p5:=nn (fun hu=>k49 p4 a2 hu)
   let p6:=fun hu=>k274 p5 hu
   k56 p0 p3 p6
  have k379:c 8 = 2 → c 4 = 1 → c 5 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k127 a0 hu
   let p1:=fun hu=>k93 a1 hu
   let p2:=fun hu=>k378 hu p0 p1
   let p3:=nn (fun hu=>k6 p2 hu a2)
   let p4:=fun hu=>k108 p3 hu
   let p5:=fun hu=>k136 a0 hu
   let p6:=nn (fun hu=>k39 hu p4 p5)
   let p7:=fun hu=>k249 hu p6
   let p8:=fun hu=>k90 a1 hu
   let p9:=fun hu=>k111 p3 hu
   let p10:=nn (fun hu=>k40 a3 p9 hu)
   let p11:=fun hu=>k254 hu p10
   k38 p7 p8 p11
  have k380:c 8 = 1 → c 29 ≠ 2 → c 28 ≠ 1 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k132 a0 hu
   let p1:=nn (fun hu=>k35 hu p0 a1)
   let p2:=fun hu=>k233 hu p1
   let p3:=fun hu=>k129 a0 hu
   let p4:=nn (fun hu=>k31 a3 p3 hu)
   let p5:=fun hu=>k229 p4 hu
   k34 p2 a2 p5
  have k381:c 5 = 1 → c 8 ≠ 2 → c 26 ≠ 0 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k102 a0 hu
   let p2:=nn (fun hu=>k30 a3 p1 hu)
   let p3:=fun hu=>k226 p2 hu
   let p4:=fun hu=>k105 a0 hu
   let p5:=fun hu=>k380 hu p3 p4 a2
   let p6:=nn (fun hu=>k10 hu p5 a1)
   let p7:=fun hu=>k131 p6 hu
   let p8:=nn (fun hu=>k35 p7 hu p3)
   let p9:=fun hu=>k237 p8 hu
   let p10:=fun hu=>k125 p6 hu
   let p11:=fun hu=>k96 a0 hu
   let p12:=nn (fun hu=>k15 p10 p11 hu)
   let p13:=fun hu=>k157 p12 hu
   k56 p0 p9 p13
  have k382:c 4 = 1 → c 5 ≠ 2 → c 24 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k217 a2 hu
   let p1:=fun hu=>k377 hu a0 a1 p0
   let p2:=fun hu=>k379 hu a0 a1 p0
   let p3:=fun hu=>k215 a2 hu
   let p4:=fun hu=>k381 hu p2 p1 p3
   let p5:=nn (fun hu=>k6 hu p4 a1)
   let p6:=fun hu=>k98 p5 hu
   let p7:=fun hu=>k85 a0 hu
   let p8:=nn (fun hu=>k27 p6 p7 hu)
   let p9:=fun hu=>k211 p8 hu
   let p10:=nn (fun hu=>k31 p1 hu p9)
   let p11:=fun hu=>k129 hu p10
   let p12:=nn (fun hu=>k10 hu p11 p2)
   let p13:=fun hu=>k131 p12 hu
   let p14:=fun hu=>k357 hu
   let p15:=fun hu=>k93 a0 hu
   let p16:=nn (fun hu=>k378 p5 hu p15)
   let p17:=fun hu=>k157 p16 hu
   let p18:=nn (fun hu=>k56 p14 hu p17)
   let p19:=fun hu=>k237 hu p18
   let p20:=fun hu=>k104 p5 hu
   let p21:=fun hu=>k228 p10 hu
   let p22:=nn (fun hu=>k34 p20 p21 hu)
   let p23:=fun hu=>k235 p22 hu
   k35 p13 p19 p23
  have k383:c 5 = 0 → c 8 ≠ 2 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k104 a0 hu
   let p1:=fun hu=>k95 a0 hu
   let p2:=fun hu=>k357 hu
   let p3:=fun hu=>k113 a0 hu
   let p4:=fun hu=>k94 a2 hu
   let p5:=nn (fun hu=>k49 p3 hu p4)
   let p6:=fun hu=>k273 p5 hu
   let p7:=nn (fun hu=>k56 p2 p6 hu)
   let p8:=fun hu=>k157 hu p7
   let p9:=nn (fun hu=>k15 p1 hu p8)
   let p10:=fun hu=>k126 hu p9
   let p11:=nn (fun hu=>k10 hu p10 a1)
   let p12:=fun hu=>k131 p11 hu
   let p13:=fun hu=>k238 hu p7
   let p14:=nn (fun hu=>k35 p12 hu p13)
   let p15:=fun hu=>k234 hu p14
   let p16:=fun hu=>k128 p11 hu
   let p17:=fun hu=>k98 a0 hu
   let p18:=fun hu=>k86 a2 hu
   let p19:=nn (fun hu=>k27 p17 hu p18)
   let p20:=fun hu=>k210 p19 hu
   let p21:=nn (fun hu=>k31 p16 p20 hu)
   let p22:=fun hu=>k229 p21 hu
   k34 p0 p15 p22
  have k384:c 8 ≠ 2 → c 4 = 2 → c 5 ≠ 2 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k383 hu a0 a1
   let p1:=nn (fun hu=>k6 p0 hu a2)
   let p2:=fun hu=>k99 p1 hu
   let p3:=fun hu=>k86 a1 hu
   let p4:=nn (fun hu=>k27 hu p2 p3)
   let p5:=nn (fun hu=>k381 p1 a0 hu a3)
   k209 p4 p5
  have k385:c 5 = 1 → c 33 ≠ 2 → c 26 ≠ 2 → c 32 ≠ 2 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k99 a0 hu
   let p1:=nn (fun hu=>k27 hu p0 a4)
   let p2:=fun hu=>k209 p1 hu
   let p3:=nn (fun hu=>k31 p2 hu a2)
   let p4:=fun hu=>k108 a0 hu
   let p5:=nn (fun hu=>k39 hu p4 a1)
   let p6:=fun hu=>k249 hu p5
   let p7:=nn (fun hu=>k38 p6 hu a3)
   k231 p3 p7
  have k386:c 5 ≠ 2 → c 24 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k87 hu a1
   let p1:=fun hu=>k382 hu a0 a1
   let p2:=nn (fun hu=>k5 p0 p1 hu)
   let p3:=fun hu=>k215 a1 hu
   let p4:=nn (fun hu=>k384 hu p2 a0 p3)
   let p5:=fun hu=>k136 p4 hu
   let p6:=fun hu=>k130 p4 hu
   let p7:=fun hu=>k91 p2 hu
   let p8:=fun hu=>k86 p2 hu
   let p9:=fun hu=>k385 hu p5 p6 p7 p8
   let p10:=nn (fun hu=>k6 hu p9 a0)
   let p11:=fun hu=>k98 p10 hu
   let p12:=nn (fun hu=>k27 p11 hu p8)
   let p13:=fun hu=>k210 p12 hu
   let p14:=nn (fun hu=>k31 hu p13 p6)
   let p15:=fun hu=>k107 p10 hu
   let p16:=nn (fun hu=>k39 p15 hu p5)
   let p17:=fun hu=>k250 hu p16
   let p18:=nn (fun hu=>k38 hu p17 p7)
   k230 p14 p18
  have k387:c 26 = 0 → c 24 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k87 hu a1
   let p1:=fun hu=>k209 hu a0
   let p2:=nn (fun hu=>k386 hu a1)
   let p3:=fun hu=>k100 p2 hu
   let p4:=nn (fun hu=>k27 p1 hu p3)
   let p5:=fun hu=>k85 hu p4
   let p6:=nn (fun hu=>k5 p0 p5 hu)
   let p7:=fun hu=>k230 a0 hu
   let p8:=fun hu=>k217 a1 hu
   let p9:=fun hu=>k112 p2 hu
   let p10:=nn (fun hu=>k40 p8 hu p9)
   let p11:=fun hu=>k253 hu p10
   let p12:=nn (fun hu=>k38 p7 p11 hu)
   k91 p6 p12
  have k388:c 8 = 0 → c 24 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k131 a0 hu
   let p1:=fun hu=>k215 a1 hu
   let p2:=nn (fun hu=>k386 hu a1)
   let p3:=fun hu=>k103 p2 hu
   let p4:=nn (fun hu=>k30 p1 hu p3)
   let p5:=fun hu=>k225 p4 hu
   let p6:=nn (fun hu=>k35 p0 p5 hu)
   let p7:=fun hu=>k357 hu
   let p8:=fun hu=>k125 a0 hu
   let p9:=fun hu=>k97 p2 hu
   let p10:=nn (fun hu=>k15 p8 hu p9)
   let p11:=fun hu=>k156 p10 hu
   let p12:=nn (fun hu=>k56 p7 p11 hu)
   k238 p6 p12
  have k389:c 24 = 0 → False :=fun a0=>
   let p0:=fun hu=>k388 hu a0
   let p1:=fun hu=>k387 hu a0
   let p2:=nn (fun hu=>k386 hu a0)
   let p3:=fun hu=>k106 p2 hu
   let p4:=fun hu=>k215 a0 hu
   let p5:=fun hu=>k103 p2 hu
   let p6:=nn (fun hu=>k30 p4 hu p5)
   let p7:=fun hu=>k225 p6 hu
   let p8:=fun hu=>k317 hu p1 p3 p7
   let p9:=nn (fun hu=>k10 p0 hu p8)
   let p10:=fun hu=>k135 p9 hu
   let p11:=fun hu=>k109 p2 hu
   let p12:=nn (fun hu=>k39 hu p10 p11)
   let p13:=fun hu=>k249 hu p12
   let p14:=fun hu=>k217 a0 hu
   let p15:=fun hu=>k112 p2 hu
   let p16:=nn (fun hu=>k40 p14 hu p15)
   let p17:=fun hu=>k253 hu p16
   let p18:=fun hu=>k129 p9 hu
   let p19:=nn (fun hu=>k31 p1 p18 hu)
   let p20:=fun hu=>k232 p19 hu
   k38 p13 p17 p20
  have k390:c 9 ≠ 2 → c 14 ≠ 0 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k389 hu
   let p1:=nn (fun hu=>k376 p0 hu a0 a1 a2)
   let p2:=fun hu=>k124 hu p1
   let p3:=nn (fun hu=>k8 a2 hu p2)
   let p4:=fun hu=>k290 hu a1 a0
   let p5:=fun hu=>k374 hu a0 a1 a2
   let p6:=nn (fun hu=>k366 hu a2)
   let p7:=fun hu=>k81 p6 hu
   let p8:=nn (fun hu=>k22 p5 hu p7)
   let p9:=fun hu=>k193 p8 hu
   let p10:=nn (fun hu=>k29 p0 p9 hu)
   let p11:=fun hu=>k223 p10 hu
   let p12:=fun hu=>k282 hu
   let p13:=fun hu=>k208 hu p1
   let p14:=nn (fun hu=>k26 hu p12 p13)
   let p15:=fun hu=>k62 hu p14
   k308 p3 p4 p11 p15
  have k391:c 14 ≠ 0 → c 7 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k390 hu a0 a1)
   let p1:=fun hu=>k12 hu p0
   let p2:=fun hu=>k146 p0 hu
   let p3:=fun hu=>k298 hu p1 p2
   let p4:=fun hu=>k283 hu
   let p5:=nn (fun hu=>k364 p0 hu a0)
   let p6:=fun hu=>k188 p5 hu
   let p7:=nn (fun hu=>k33 hu p4 p6)
   let p8:=fun hu=>k64 hu p7
   let p9:=fun hu=>k191 p5 hu
   let p10:=fun hu=>k139 p0 hu
   let p11:=nn (fun hu=>k18 a0 hu p10)
   let p12:=fun hu=>k166 p11 hu
   let p13:=nn (fun hu=>k366 hu a1)
   let p14:=fun hu=>k81 p13 hu
   let p15:=nn (fun hu=>k22 hu p12 p14)
   let p16:=fun hu=>k195 p15 hu
   let p17:=nn (fun hu=>k36 p16 hu p9)
   let p18:=fun hu=>k240 p17 hu
   let p19:=fun hu=>k341 hu p8 p9 p18
   let p20:=nn (fun hu=>k8 a1 hu p19)
   let p21:=fun hu=>k118 p20 hu
   let p22:=fun hu=>k150 hu p11
   let p23:=fun hu=>k300 hu p2 p22
   let p24:=nn (fun hu=>k345 p9 hu p8 a1 p16 p18)
   let p25:=fun hu=>k184 hu p24
   k306 p3 p21 p23 p2 p25
  have k392:c 46 = 2 → c 7 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k391 hu a1)
   let p1:=fun hu=>k165 p0 hu
   let p2:=nn (fun hu=>k366 hu a1)
   let p3:=fun hu=>k81 p2 hu
   let p4:=nn (fun hu=>k22 p1 hu p3)
   let p5:=fun hu=>k196 p4 hu
   let p6:=fun hu=>k282 hu
   let p7:=fun hu=>k208 hu a0
   let p8:=nn (fun hu=>k26 hu p6 p7)
   let p9:=fun hu=>k62 hu p8
   let p10:=fun hu=>k124 hu a0
   let p11:=nn (fun hu=>k8 a1 hu p10)
   let p12:=fun hu=>k60 hu p11
   let p13:=nn (fun hu=>k2 p9 p12 hu)
   let p14:=fun hu=>k68 p13 hu
   let p15:=nn (fun hu=>k36 hu p5 p14)
   let p16:=fun hu=>k239 p15 hu
   let p17:=fun hu=>k121 p11 hu
   let p18:=fun hu=>k389 hu
   let p19:=fun hu=>k193 p4 hu
   let p20:=nn (fun hu=>k29 p18 p19 hu)
   let p21:=fun hu=>k223 p20 hu
   k50 p16 p17 p21
  have k393:c 7 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k278 hu
   let p1:=nn (fun hu=>k391 hu a0)
   let p2:=fun hu=>k149 hu p1
   let p3:=nn (fun hu=>k366 hu a0)
   let p4:=fun hu=>k79 p3 hu
   let p5:=nn (fun hu=>k13 p2 hu p4)
   let p6:=fun hu=>k147 p5 hu
   let p7:=nn (fun hu=>k17 p0 p6 hu)
   let p8:=fun hu=>k161 p7 hu
   let p9:=fun hu=>k392 hu a0
   let p10:=fun hu=>k389 hu
   let p11:=nn (fun hu=>k372 hu p8 p9 p10 a0)
   let p12:=fun hu=>k199 p11 hu
   let p13:=nn (fun hu=>k28 hu p12 p8)
   let p14:=fun hu=>k212 p13 hu
   let p15:=fun hu=>k153 p5 hu
   let p16:=fun hu=>k285 hu
   let p17:=fun hu=>k165 p1 hu
   let p18:=fun hu=>k81 p3 hu
   let p19:=nn (fun hu=>k22 p17 hu p18)
   let p20:=fun hu=>k193 p19 hu
   let p21:=nn (fun hu=>k29 p10 p20 hu)
   let p22:=fun hu=>k220 p21 hu
   let p23:=nn (fun hu=>k45 hu p16 p22)
   let p24:=fun hu=>k263 hu p23
   let p25:=fun hu=>k375 hu p24 p9 a0
   let p26:=fun hu=>k202 p11 hu
   let p27:=nn (fun hu=>k37 p25 p26 hu)
   let p28:=fun hu=>k248 p27 hu
   k54 p14 p15 p28
  have k394:c 7 = 2 → False :=fun a0=>
   let p0:=fun hu=>k9 hu a0
   k393 p0
  have k395:c 0 = 0 → False :=fun a0=>
   let p0:=fun hu=>k59 a0 hu
   k393 p0
  have k396:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k117 hu a0
   k393 p0
  have k397:c 42 = 0 → False :=fun a0=>
   let p0:=fun hu=>k120 hu a0
   k393 p0
  have k398:c 14 = 0 → c 42 = 2 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k267 hu a1
   let p1:=fun hu=>k52 hu a1
   let p2:=nn (fun hu=>k327 a0 a2 p0 p1 hu)
   let p3:=nn (fun hu=>k289 p2 hu)
   let p4:=fun hu=>k165 a0 hu
   let p5:=fun hu=>k389 hu
   let p6:=fun hu=>k223 hu a1
   let p7:=nn (fun hu=>k29 p5 hu p6)
   let p8:=fun hu=>k193 hu p7
   let p9:=nn (fun hu=>k22 p4 p8 hu)
   k81 p3 p9
  have k399:c 18 = 2 → c 42 = 2 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k398 hu a1 a2
   let p1:=nn (fun hu=>k290 a0 p0 hu)
   let p2:=fun hu=>k281 hu
   let p3:=fun hu=>k186 hu a0
   let p4:=nn (fun hu=>k20 hu p2 p3)
   let p5:=fun hu=>k140 hu p4
   let p6:=fun hu=>k267 hu a1
   let p7:=fun hu=>k52 hu a1
   let p8:=fun hu=>k164 hu a0
   let p9:=nn (fun hu=>k18 p0 hu p8)
   let p10:=fun hu=>k150 hu p9
   let p11:=nn (fun hu=>k328 hu p5 a2 p6 p7 p10)
   k146 p1 p11
  have k400:c 42 = 2 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k241 hu a0
   let p1:=fun hu=>k395 hu
   let p2:=fun hu=>k291 hu p0 p1
   let p3:=fun hu=>k399 hu a0 a1
   let p4:=nn (fun hu=>k21 p2 hu p3)
   let p5:=fun hu=>k190 p4 hu
   let p6:=nn (fun hu=>k36 hu p5 p0)
   let p7:=fun hu=>k195 hu p6
   let p8:=fun hu=>k389 hu
   let p9:=fun hu=>k223 hu a0
   let p10:=nn (fun hu=>k29 p8 hu p9)
   let p11:=fun hu=>k193 hu p10
   let p12:=fun hu=>k398 hu a0 a1
   let p13:=fun hu=>k163 hu p4
   let p14:=nn (fun hu=>k18 p12 p13 hu)
   let p15:=fun hu=>k167 p14 hu
   k22 p7 p11 p15
  have k401:c 10 ≠ 1 → c 18 ≠ 2 → c 14 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k400 hu a3
   let p1:=fun hu=>k285 hu
   let p2:=fun hu=>k389 hu
   let p3:=fun hu=>k397 hu
   let p4:=nn (fun hu=>k50 p3 hu p0)
   let p5:=fun hu=>k222 hu p4
   let p6:=nn (fun hu=>k29 p2 p5 hu)
   let p7:=fun hu=>k220 p6 hu
   let p8:=nn (fun hu=>k45 hu p1 p7)
   let p9:=fun hu=>k263 hu p8
   let p10:=fun hu=>k266 hu p4
   let p11:=nn (fun hu=>k43 p9 p10 hu)
   let p12:=fun hu=>k259 hu p11
   let p13:=fun hu=>k287 hu
   let p14:=fun hu=>k269 p11 hu
   let p15:=nn (fun hu=>k55 hu p13 p14)
   let p16:=fun hu=>k270 hu p15
   let p17:=fun hu=>k395 hu
   let p18:=fun hu=>k394 hu
   let p19:=nn (fun hu=>k311 a1 a2 p0 p12 p16 p17 hu p18 a0)
   let p20:=fun hu=>k335 hu a3
   let p21:=fun hu=>k363 hu p16 p9 p12 p20
   let p22:=fun hu=>k364 hu a1 a2
   let p23:=fun hu=>k368 hu p21 p22 a2
   let p24:=nn (fun hu=>k338 p19 p23 hu)
   let p25:=nn (fun hu=>k365 hu p22 p21 a2 a0)
   let p26:=fun hu=>k248 hu p25
   let p27:=nn (fun hu=>k37 p21 hu p26)
   k202 p24 p27
  have k402:c 20 ≠ 1 → c 23 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu a2
   let p1:=fun hu=>k338 hu a1 a0
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k285 hu
   let p4:=fun hu=>k389 hu
   let p5:=fun hu=>k397 hu
   let p6:=fun hu=>k400 hu a2
   let p7:=nn (fun hu=>k50 p5 hu p6)
   let p8:=fun hu=>k222 hu p7
   let p9:=nn (fun hu=>k29 p4 p8 hu)
   let p10:=fun hu=>k220 p9 hu
   let p11:=nn (fun hu=>k45 hu p3 p10)
   let p12:=fun hu=>k263 hu p11
   let p13:=nn (fun hu=>k367 p2 p12 hu a0)
   let p14:=fun hu=>k266 hu p7
   let p15:=nn (fun hu=>k43 p12 p14 hu)
   k259 p13 p15
  have k403:c 18 ≠ 2 → c 14 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k287 hu
   let p1:=fun hu=>k285 hu
   let p2:=fun hu=>k389 hu
   let p3:=fun hu=>k397 hu
   let p4:=fun hu=>k400 hu a2
   let p5:=nn (fun hu=>k50 p3 hu p4)
   let p6:=fun hu=>k222 hu p5
   let p7:=nn (fun hu=>k29 p2 p6 hu)
   let p8:=fun hu=>k220 p7 hu
   let p9:=nn (fun hu=>k45 hu p1 p8)
   let p10:=fun hu=>k263 hu p9
   let p11:=fun hu=>k266 hu p5
   let p12:=nn (fun hu=>k43 p10 p11 hu)
   let p13:=fun hu=>k269 p12 hu
   let p14:=nn (fun hu=>k55 hu p0 p13)
   let p15:=fun hu=>k270 hu p14
   let p16:=fun hu=>k259 hu p12
   let p17:=fun hu=>k335 hu a2
   let p18:=fun hu=>k363 hu p15 p10 p16 p17
   let p19:=fun hu=>k278 hu
   let p20:=nn (fun hu=>k401 hu a0 a1 a2)
   let p21:=fun hu=>k147 p20 hu
   let p22:=nn (fun hu=>k17 p19 p21 hu)
   let p23:=fun hu=>k161 p22 hu
   let p24:=nn (fun hu=>k402 hu p23 a2)
   let p25:=fun hu=>k202 p24 hu
   let p26:=fun hu=>k199 p24 hu
   let p27:=nn (fun hu=>k28 hu p26 p23)
   let p28:=fun hu=>k212 p27 hu
   let p29:=fun hu=>k153 p20 hu
   let p30:=nn (fun hu=>k54 p28 p29 hu)
   let p31:=fun hu=>k248 hu p30
   k37 p18 p25 p31
  have k404:c 14 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k397 hu
   let p1:=fun hu=>k400 hu a1
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k240 hu p2
   let p4:=nn (fun hu=>k403 hu a0 a1)
   let p5:=fun hu=>k191 p4 hu
   let p6:=nn (fun hu=>k36 hu p3 p5)
   let p7:=fun hu=>k195 hu p6
   let p8:=fun hu=>k164 hu p4
   let p9:=nn (fun hu=>k18 a0 hu p8)
   let p10:=fun hu=>k166 p9 hu
   let p11:=fun hu=>k389 hu
   let p12:=fun hu=>k222 hu p2
   let p13:=nn (fun hu=>k29 p11 p12 hu)
   let p14:=fun hu=>k194 hu p13
   k22 p7 p10 p14
  have k405:c 46 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k278 hu
   let p1:=nn (fun hu=>k404 hu a0)
   let p2:=fun hu=>k149 hu p1
   let p3:=fun hu=>k356 hu
   let p4:=fun hu=>k165 p1 hu
   let p5:=fun hu=>k389 hu
   let p6:=fun hu=>k397 hu
   let p7:=fun hu=>k400 hu a0
   let p8:=nn (fun hu=>k50 p6 hu p7)
   let p9:=fun hu=>k222 hu p8
   let p10:=nn (fun hu=>k29 p5 p9 hu)
   let p11:=fun hu=>k194 hu p10
   let p12:=nn (fun hu=>k22 p4 hu p11)
   let p13:=fun hu=>k80 hu p12
   let p14:=nn (fun hu=>k4 p3 p13 hu)
   let p15:=fun hu=>k79 p14 hu
   let p16:=nn (fun hu=>k13 p2 hu p15)
   let p17:=fun hu=>k147 p16 hu
   let p18:=nn (fun hu=>k17 p0 p17 hu)
   let p19:=fun hu=>k161 p18 hu
   let p20:=nn (fun hu=>k402 hu p19 a0)
   let p21:=fun hu=>k199 p20 hu
   let p22:=nn (fun hu=>k28 hu p21 p19)
   let p23:=fun hu=>k212 p22 hu
   let p24:=fun hu=>k153 p16 hu
   let p25:=fun hu=>k287 hu
   let p26:=fun hu=>k285 hu
   let p27:=fun hu=>k220 p10 hu
   let p28:=nn (fun hu=>k45 hu p26 p27)
   let p29:=fun hu=>k263 hu p28
   let p30:=fun hu=>k266 hu p8
   let p31:=nn (fun hu=>k43 p29 p30 hu)
   let p32:=fun hu=>k269 p31 hu
   let p33:=nn (fun hu=>k55 hu p25 p32)
   let p34:=fun hu=>k270 hu p33
   let p35:=fun hu=>k259 hu p31
   let p36:=fun hu=>k335 hu a0
   let p37:=fun hu=>k363 hu p34 p29 p35 p36
   let p38:=fun hu=>k202 p20 hu
   let p39:=nn (fun hu=>k37 p37 p38 hu)
   let p40:=fun hu=>k248 p39 hu
   k54 p23 p24 p40
  have k406:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k184 a0 hu
   k405 p0
  have k407:c 19 = 1 → c 10 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k285 hu
   let p2:=fun hu=>k389 hu
   let p3:=fun hu=>k193 a0 hu
   let p4:=nn (fun hu=>k29 p2 p3 hu)
   let p5:=fun hu=>k220 p4 hu
   let p6:=nn (fun hu=>k45 hu p1 p5)
   let p7:=fun hu=>k263 hu p6
   let p8:=fun hu=>k397 hu
   let p9:=fun hu=>k223 p4 hu
   let p10:=nn (fun hu=>k50 p8 hu p9)
   let p11:=fun hu=>k266 hu p10
   let p12:=nn (fun hu=>k43 p7 p11 hu)
   let p13:=fun hu=>k259 hu p12
   let p14:=nn (fun hu=>k42 p0 hu p13)
   let p15:=fun hu=>k180 hu p14
   let p16:=fun hu=>k406 hu
   let p17:=nn (fun hu=>k19 hu p15 p16)
   let p18:=nn (fun hu=>k367 p17 p7 p13 hu)
   let p19:=fun hu=>k199 p18 hu
   let p20:=fun hu=>k278 hu
   let p21:=fun hu=>k356 hu
   let p22:=fun hu=>k80 hu a0
   let p23:=nn (fun hu=>k4 p21 p22 hu)
   let p24:=fun hu=>k79 p23 hu
   let p25:=nn (fun hu=>k13 a1 hu p24)
   let p26:=fun hu=>k147 p25 hu
   let p27:=nn (fun hu=>k17 p20 p26 hu)
   let p28:=fun hu=>k161 p27 hu
   let p29:=nn (fun hu=>k28 hu p19 p28)
   let p30:=fun hu=>k212 p29 hu
   let p31:=fun hu=>k153 p25 hu
   let p32:=fun hu=>k287 hu
   let p33:=fun hu=>k269 p12 hu
   let p34:=nn (fun hu=>k55 hu p32 p33)
   let p35:=fun hu=>k270 hu p34
   let p36:=fun hu=>k363 hu p35 p7 p13 p15
   let p37:=fun hu=>k202 p18 hu
   let p38:=nn (fun hu=>k37 p36 p37 hu)
   let p39:=fun hu=>k248 p38 hu
   k54 p30 p31 p39
  have k408:c 19 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k405 hu)
   let p1:=fun hu=>k81 hu a0
   let p2:=nn (fun hu=>k307 hu p0 p1)
   let p3:=fun hu=>k397 hu
   let p4:=fun hu=>k334 hu p1
   let p5:=fun hu=>k194 a0 hu
   let p6:=nn (fun hu=>k29 p4 hu p5)
   let p7:=fun hu=>k222 p6 hu
   let p8:=nn (fun hu=>k50 p3 p7 hu)
   k267 p2 p8
  have k409:c 14 = 0 → False :=fun a0=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=fun hu=>k149 hu a0
   let p2:=fun hu=>k407 hu p1
   let p3:=fun hu=>k408 hu
   k22 p0 p2 p3
  have k410:c 20 = 1 → c 31 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k409 hu
   let p1:=fun hu=>k389 hu
   let p2:=fun hu=>k199 a0 hu
   let p3:=fun hu=>k202 a0 hu
   let p4:=nn (fun hu=>k37 a1 p3 hu)
   let p5:=fun hu=>k248 p4 hu
   let p6:=fun hu=>k326 hu a1 p2 p5
   let p7:=fun hu=>k406 hu
   let p8:=nn (fun hu=>k306 a1 hu p2 p5 p7)
   let p9:=fun hu=>k258 p8 hu
   let p10:=nn (fun hu=>k43 p6 p9 hu)
   let p11:=fun hu=>k267 p10 hu
   let p12:=nn (fun hu=>k295 a0 a1 hu)
   let p13:=fun hu=>k262 hu p12
   let p14:=fun hu=>k47 hu p12
   let p15:=fun hu=>k395 hu
   let p16:=fun hu=>k394 hu
   let p17:=nn (fun hu=>k312 p0 p1 p11 p13 p14 p15 p7 p16 hu)
   let p18:=fun hu=>k153 p17 hu
   let p19:=nn (fun hu=>k54 hu p18 p5)
   let p20:=fun hu=>k212 hu p19
   let p21:=fun hu=>k278 hu
   let p22:=fun hu=>k147 p17 hu
   let p23:=nn (fun hu=>k17 p21 p22 hu)
   let p24:=fun hu=>k161 p23 hu
   k28 p20 p2 p24
  have k411:c 37 ≠ 2 → c 18 ≠ 2 → c 19 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k397 hu
   let p1:=fun hu=>k409 hu
   let p2:=nn (fun hu=>k405 hu)
   let p3:=fun hu=>k292 hu a2 p1 a0 p2
   let p4:=nn (fun hu=>k21 hu p3 a1)
   let p5:=fun hu=>k395 hu
   let p6:=nn (fun hu=>k291 p4 hu p5)
   let p7:=fun hu=>k241 p6 hu
   let p8:=nn (fun hu=>k50 p0 hu p7)
   let p9:=fun hu=>k266 hu p8
   let p10:=nn (fun hu=>k43 hu p9 a0)
   let p11:=fun hu=>k263 p10 hu
   let p12:=fun hu=>k285 hu
   let p13:=fun hu=>k389 hu
   let p14:=fun hu=>k222 hu p8
   let p15:=nn (fun hu=>k29 p13 p14 hu)
   let p16:=fun hu=>k220 p15 hu
   k45 p11 p12 p16
  have k412:c 37 ≠ 0 → c 36 ≠ 2 → c 20 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k367 hu a0 a1 a2
   let p1:=fun hu=>k406 hu
   let p2:=nn (fun hu=>k19 p0 hu p1)
   let p3:=fun hu=>k396 hu
   let p4:=nn (fun hu=>k42 p3 hu a1)
   k180 p2 p4
  have k413:c 37 = 2 → c 20 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k44 hu a0
   let p1:=fun hu=>k259 hu a0
   k412 p0 p1 a1
  have k414:c 31 ≠ 0 → c 19 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k410 hu a0
   let p1:=fun hu=>k413 hu p0
   let p2:=nn (fun hu=>k411 p1 hu a1)
   let p3:=fun hu=>k409 hu
   let p4:=nn (fun hu=>k290 p2 p3 hu)
   let p5:=fun hu=>k146 p4 hu
   let p6:=fun hu=>k406 hu
   let p7:=nn (fun hu=>k299 hu p0 a0 p5 p6)
   let p8:=fun hu=>k164 hu p2
   let p9:=nn (fun hu=>k18 p3 hu p8)
   let p10:=fun hu=>k150 hu p9
   k300 p7 p5 p10
  have k415:c 19 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k409 hu
   let p2:=nn (fun hu=>k414 hu a0)
   let p3:=fun hu=>k244 p2 hu
   let p4:=fun hu=>k286 hu
   let p5:=nn (fun hu=>k48 p3 p4 hu)
   let p6:=fun hu=>k143 hu p5
   let p7:=fun hu=>k290 hu p1 p6
   let p8:=nn (fun hu=>k411 hu p7 a0)
   let p9:=fun hu=>k44 hu p8
   let p10:=fun hu=>k242 p2 hu
   let p11:=fun hu=>k284 hu
   let p12:=nn (fun hu=>k41 p10 p11 hu)
   let p13:=fun hu=>k256 p12 hu
   let p14:=fun hu=>k336 hu p9 p13
   let p15:=fun hu=>k259 hu p8
   k42 p0 p14 p15
  have k416:c 14 = 1 → False :=fun a0=>
   let p0:=fun hu=>k166 a0 hu
   k415 p0
  have k417:c 24 = 1 → False :=fun a0=>
   let p0:=fun hu=>k193 hu a0
   k415 p0
  have k418:c 14 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k409 hu
   let p1:=fun hu=>k416 hu
   k18 p0 p1 a0
  have k419:c 24 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k389 hu
   let p1:=fun hu=>k417 hu
   k29 p0 p1 a0
  have k420:c 10 = 1 → False :=fun a0=>
   let p0:=fun hu=>k14 hu a0
   let p1:=fun hu=>k407 hu p0
   k415 p1
  have k421:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k164 hu a0
   k418 p0
  have k422:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k220 hu a0
   k419 p0
  have k423:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k223 hu a0
   k419 p0
  have k424:c 38 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k285 hu
   let p1:=fun hu=>k422 hu
   k45 a0 p0 p1
  have k425:c 42 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k397 hu
   let p1:=fun hu=>k423 hu
   k50 p0 a0 p1
  have k426:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k263 a0 hu
   k424 p0
  have k427:c 37 = 1 → False :=fun a0=>
   let p0:=fun hu=>k266 a0 hu
   k425 p0
  have k428:c 37 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k426 hu
   let p1:=fun hu=>k427 hu
   k43 p0 p1 a0
  have k429:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k259 a0 hu
   k428 p0
  have k430:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k269 hu a0
   k428 p0
  have k431:c 39 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k421 hu
   let p1:=fun hu=>k409 hu
   let p2:=fun hu=>k423 hu
   let p3:=fun hu=>k429 hu
   let p4:=fun hu=>k395 hu
   let p5:=fun hu=>k406 hu
   let p6:=fun hu=>k394 hu
   let p7:=fun hu=>k420 hu
   k311 p0 p1 p2 p3 a0 p4 p5 p6 p7
  have k432:c 44 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k287 hu
   let p1:=fun hu=>k430 hu
   k55 a0 p0 p1
  have k433:c 39 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k431 hu)
   let p1:=nn (fun hu=>k432 hu)
   k270 p0 p1
  have k434:False :=
   let p0:=nn (fun hu=>k431 hu)
   let p1:=nn (fun hu=>k433 hu)
   k47 p0 p1
  exact k434
