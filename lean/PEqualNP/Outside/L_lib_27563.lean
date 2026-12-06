import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27563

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

end PEqualNP.Outside.L_lib_27563

open PEqualNP.Outside.L_lib_27563 in
theorem PEqualNP.Outside.L_lib_27563 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 5), (0, 15), (1, 6), (1, 14), (1, 22), (1, 29), (2, 19), (2, 25), (2, 26), (2, 27), (3, 17), (3, 35), (3, 43), (4, 30), (4, 44), (4, 46), (5, 12), (5, 19), (5, 22), (5, 27), (5, 29), (5, 44), (6, 8), (6, 34), (6, 35), (7, 17), (7, 35), (7, 39), (7, 41), (8, 13), (8, 14), (8, 28), (9, 11), (9, 13), (9, 43), (10, 17), (10, 18), (10, 23), (10, 41), (11, 21), (11, 33), (11, 38), (12, 15), (12, 34), (13, 26), (13, 30), (14, 37), (14, 45), (15, 36), (15, 46), (16, 26), (16, 27), (16, 30), (16, 44), (17, 32), (18, 24), (18, 32), (18, 40), (19, 45), (20, 25), (20, 26), (20, 35), (20, 42), (21, 40), (21, 43), (22, 34), (23, 40), (23, 43), (24, 33), (24, 43), (25, 37), (25, 45), (28, 30), (28, 37), (28, 46), (29, 45), (31, 33), (31, 38), (31, 43), (32, 43), (33, 40), (34, 36), (35, 36), (35, 38), (36, 42), (37, 42), (38, 39), (39, 43), (41, 43), (42, 46)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 3) (col0 43) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 5), (0, 15), (1, 6), (1, 14), (1, 22), (1, 29), (2, 19), (2, 25), (2, 26), (2, 27), (3, 17), (3, 35), (3, 43), (4, 30), (4, 44), (4, 46), (5, 12), (5, 19), (5, 22), (5, 27), (5, 29), (5, 44), (6, 8), (6, 34), (6, 35), (7, 17), (7, 35), (7, 39), (7, 41), (8, 13), (8, 14), (8, 28), (9, 11), (9, 13), (9, 43), (10, 17), (10, 18), (10, 23), (10, 41), (11, 21), (11, 33), (11, 38), (12, 15), (12, 34), (13, 26), (13, 30), (14, 37), (14, 45), (15, 36), (15, 46), (16, 26), (16, 27), (16, 30), (16, 44), (17, 32), (18, 24), (18, 32), (18, 40), (19, 45), (20, 25), (20, 26), (20, 35), (20, 42), (21, 40), (21, 43), (22, 34), (23, 40), (23, 43), (24, 33), (24, 43), (25, 37), (25, 45), (28, 30), (28, 37), (28, 46), (29, 45), (31, 33), (31, 38), (31, 43), (32, 43), (33, 40), (34, 36), (35, 36), (35, 38), (36, 42), (37, 42), (38, 39), (39, 43), (41, 43), (42, 46)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 3) (col0 43) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 3 = 0 := perm_left (col0 3) (col0 43)
  have cv0 : c 43 = 1 := perm_right (col0 3) (col0 43) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e90 := (peel h).1
  have k0 : c 3 ≠ 0 → False := fun h => h cu0
  have k1 : c 43 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k6 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k7 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k8 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k9 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k10 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k11 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k12 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k13 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k14 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k15 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k16 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k17 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k18 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 16 = 1 → c 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k20 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k21 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k22 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k23 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k24 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k25 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k26 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k27 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k28 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k29 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k30 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k31 : c 26 = 0 → c 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k32 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k33 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k34 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k35 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k36 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k37 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k38 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k39 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k40 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k41 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k42 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k43 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k44 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k45 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k46 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k47 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k48 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k49 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k50 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k51 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k52 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k53 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k54 : c 0 = 0 → c 4 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k55 : c 0 = 1 → c 4 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k56 : c 0 = 2 → c 4 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k57 : c 0 = 0 → c 5 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k58 : c 0 = 1 → c 5 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k59 : c 0 = 2 → c 5 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k60 : c 0 = 0 → c 15 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k61 : c 0 = 1 → c 15 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k62 : c 0 = 2 → c 15 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k63 : c 1 = 0 → c 6 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k64 : c 1 = 1 → c 6 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k65 : c 1 = 0 → c 14 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k66 : c 1 = 1 → c 14 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k67 : c 1 = 2 → c 14 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k68 : c 1 = 0 → c 22 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k69 : c 1 = 1 → c 22 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k70 : c 1 = 2 → c 22 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k71 : c 1 = 0 → c 29 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k72 : c 1 = 1 → c 29 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k73 : c 1 = 2 → c 29 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k74 : c 2 = 0 → c 19 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k75 : c 2 = 1 → c 19 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k76 : c 2 = 2 → c 19 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k77 : c 2 = 0 → c 25 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k78 : c 2 = 1 → c 25 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k79 : c 2 = 2 → c 25 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k80 : c 2 = 0 → c 26 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k81 : c 2 = 1 → c 26 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k82 : c 2 = 2 → c 26 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k83 : c 2 = 0 → c 27 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k84 : c 2 = 1 → c 27 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k85 : c 2 = 2 → c 27 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k86 : c 3 = 0 → c 17 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k87 : c 3 = 0 → c 35 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k88 : c 4 = 0 → c 30 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k89 : c 4 = 1 → c 30 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k90 : c 4 = 2 → c 30 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k91 : c 4 = 0 → c 44 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k92 : c 4 = 1 → c 44 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k93 : c 4 = 2 → c 44 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k94 : c 4 = 0 → c 46 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k95 : c 4 = 1 → c 46 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k96 : c 4 = 2 → c 46 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k97 : c 5 = 0 → c 12 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k98 : c 5 = 1 → c 12 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k99 : c 5 = 0 → c 19 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k100 : c 5 = 1 → c 19 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k101 : c 5 = 2 → c 19 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k102 : c 5 = 0 → c 22 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k103 : c 5 = 1 → c 22 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k104 : c 5 = 0 → c 27 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k105 : c 5 = 1 → c 27 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k106 : c 5 = 2 → c 27 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k107 : c 5 = 0 → c 29 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k108 : c 5 = 1 → c 29 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k109 : c 5 = 2 → c 29 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k110 : c 5 = 0 → c 44 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k111 : c 5 = 1 → c 44 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k112 : c 5 = 2 → c 44 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k113 : c 6 = 0 → c 8 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k114 : c 6 = 1 → c 8 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k115 : c 6 = 0 → c 34 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k116 : c 6 = 1 → c 34 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k117 : c 6 = 2 → c 35 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k118 : c 7 = 1 → c 17 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k119 : c 7 = 2 → c 17 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k120 : c 7 = 1 → c 35 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k121 : c 7 = 2 → c 35 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k122 : c 7 = 0 → c 39 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k123 : c 7 = 2 → c 39 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k124 : c 7 = 0 → c 41 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k125 : c 7 = 2 → c 41 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k126 : c 8 = 0 → c 13 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k127 : c 8 = 1 → c 13 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k128 : c 8 = 0 → c 14 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k129 : c 8 = 1 → c 14 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k130 : c 8 = 2 → c 14 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k131 : c 8 = 0 → c 28 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k132 : c 8 = 1 → c 28 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k133 : c 8 = 2 → c 28 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k134 : c 9 = 0 → c 11 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k135 : c 9 = 2 → c 13 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k136 : c 9 = 1 → c 43 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k137 : c 10 = 1 → c 17 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k138 : c 10 = 2 → c 17 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k139 : c 10 = 0 → c 18 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k140 : c 10 = 1 → c 18 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k141 : c 10 = 2 → c 18 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k142 : c 10 = 0 → c 23 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k143 : c 10 = 2 → c 23 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k144 : c 10 = 0 → c 41 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k145 : c 10 = 2 → c 41 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k146 : c 11 = 0 → c 21 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k147 : c 11 = 2 → c 21 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k148 : c 11 = 1 → c 33 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k149 : c 11 = 2 → c 33 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k150 : c 11 = 0 → c 38 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k151 : c 11 = 1 → c 38 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k152 : c 11 = 2 → c 38 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k153 : c 12 = 0 → c 15 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k154 : c 12 = 1 → c 15 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k155 : c 12 = 2 → c 15 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k156 : c 12 = 0 → c 34 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k157 : c 12 = 1 → c 34 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k158 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k159 : c 13 = 0 → c 26 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k160 : c 13 = 1 → c 26 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k161 : c 13 = 0 → c 30 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k162 : c 13 = 1 → c 30 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k163 : c 14 = 0 → c 37 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k164 : c 14 = 1 → c 37 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k165 : c 14 = 2 → c 37 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k166 : c 14 = 0 → c 45 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k167 : c 14 = 1 → c 45 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k168 : c 14 = 2 → c 45 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k169 : c 15 = 0 → c 36 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k170 : c 15 = 1 → c 36 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k171 : c 15 = 0 → c 46 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k172 : c 15 = 1 → c 46 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k173 : c 15 = 2 → c 46 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k174 : c 16 = 0 → c 26 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k175 : c 16 = 1 → c 26 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k176 : c 16 = 2 → c 26 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k177 : c 16 = 0 → c 27 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k178 : c 16 = 1 → c 27 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k179 : c 16 = 2 → c 27 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k180 : c 16 = 0 → c 30 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k181 : c 16 = 1 → c 30 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k182 : c 16 = 2 → c 30 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k183 : c 16 = 0 → c 44 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k184 : c 16 = 1 → c 44 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k185 : c 16 = 2 → c 44 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k186 : c 17 = 2 → c 32 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k187 : c 18 = 0 → c 24 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k188 : c 18 = 2 → c 24 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k189 : c 18 = 0 → c 32 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k190 : c 18 = 1 → c 40 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k191 : c 18 = 2 → c 40 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k192 : c 19 = 0 → c 45 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k193 : c 19 = 1 → c 45 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k194 : c 19 = 2 → c 45 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k195 : c 20 = 0 → c 25 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k196 : c 20 = 1 → c 25 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k197 : c 20 = 0 → c 26 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k198 : c 20 = 1 → c 26 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k199 : c 20 = 2 → c 35 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k200 : c 20 = 0 → c 42 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k201 : c 20 = 1 → c 42 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k202 : c 21 = 0 → c 40 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k203 : c 21 = 2 → c 40 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k204 : c 21 = 1 → c 43 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k205 : c 22 = 0 → c 34 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k206 : c 22 = 1 → c 34 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k207 : c 22 = 2 → c 34 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k208 : c 23 = 0 → c 40 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k209 : c 23 = 2 → c 40 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k210 : c 23 = 1 → c 43 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k211 : c 24 = 0 → c 33 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k212 : c 24 = 2 → c 33 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k213 : c 24 = 1 → c 43 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k214 : c 25 = 0 → c 37 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k215 : c 25 = 1 → c 37 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k216 : c 25 = 2 → c 37 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k217 : c 25 = 0 → c 45 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k218 : c 25 = 1 → c 45 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k219 : c 25 = 2 → c 45 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k220 : c 28 = 0 → c 30 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k221 : c 28 = 1 → c 30 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k222 : c 28 = 2 → c 30 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k223 : c 28 = 0 → c 37 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k224 : c 28 = 1 → c 37 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k225 : c 28 = 2 → c 37 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k226 : c 28 = 0 → c 46 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k227 : c 28 = 1 → c 46 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k228 : c 28 = 2 → c 46 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k229 : c 29 = 0 → c 45 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k230 : c 29 = 1 → c 45 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k231 : c 29 = 2 → c 45 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k232 : c 31 = 0 → c 33 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k233 : c 31 = 2 → c 33 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k234 : c 31 = 0 → c 38 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k235 : c 31 = 2 → c 38 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k236 : c 31 = 1 → c 43 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k237 : c 32 = 1 → c 43 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k238 : c 33 = 0 → c 40 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k239 : c 33 = 1 → c 40 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k240 : c 33 = 2 → c 40 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k241 : c 34 = 0 → c 36 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k242 : c 34 = 1 → c 36 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k243 : c 35 = 2 → c 36 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k244 : c 35 = 1 → c 38 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k245 : c 35 = 2 → c 38 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k246 : c 36 = 0 → c 42 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k247 : c 36 = 1 → c 42 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k248 : c 37 = 0 → c 42 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k249 : c 37 = 1 → c 42 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k250 : c 37 = 2 → c 42 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k251 : c 38 = 0 → c 39 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k252 : c 38 = 2 → c 39 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k253 : c 39 = 1 → c 43 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k254 : c 41 = 1 → c 43 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k255 : c 42 = 0 → c 46 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k256 : c 42 = 1 → c 46 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k257 : c 42 = 2 → c 46 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k258:c 17 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k86 p0 a0
  have k259:c 35 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k87 p0 a0
  have k260:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k136 a0 p0
  have k261:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k204 a0 p0
  have k262:c 23 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k210 a0 p0
  have k263:c 24 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k213 a0 p0
  have k264:c 31 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k236 a0 p0
  have k265:c 32 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k237 a0 p0
  have k266:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k253 a0 p0
  have k267:c 41 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k254 a0 p0
  have k268:c 40 = 2 → c 10 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k262 hu
   let p1:=fun hu=>k209 hu a0
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k142 hu p2
   let p4:=nn (fun hu=>k11 p3 hu a1)
   let p5:=fun hu=>k140 p4 hu
   let p6:=fun hu=>k191 hu a0
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k189 p7 hu
   let p9:=fun hu=>k265 hu
   let p10:=fun hu=>k258 hu
   let p11:=fun hu=>k137 p4 hu
   let p12:=nn (fun hu=>k20 p10 p11 hu)
   let p13:=fun hu=>k186 p12 hu
   k38 p8 p9 p13
  have k269:c 5 = 1 → c 2 ≠ 1 → c 26 ≠ 0 → c 16 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k105 a0 hu
   let p1:=fun hu=>k100 a0 hu
   let p2:=nn (fun hu=>k22 hu p1 a4)
   let p3:=fun hu=>k74 hu p2
   let p4:=nn (fun hu=>k4 p3 a1 hu)
   let p5:=fun hu=>k85 p4 hu
   let p6:=nn (fun hu=>k32 hu p0 p5)
   let p7:=fun hu=>k177 hu p6
   let p8:=fun hu=>k82 p4 hu
   let p9:=nn (fun hu=>k30 a2 hu p8)
   let p10:=fun hu=>k175 hu p9
   k17 p7 p10 a3
  have k270:c 35 = 2 → c 42 = 1 → c 44 = 2 → c 45 = 2 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k247 hu a1
   let p1:=fun hu=>k243 a0 hu
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k241 hu p2
   let p4:=fun hu=>k201 hu a1
   let p5:=fun hu=>k199 hu a0
   let p6:=nn (fun hu=>k23 hu p4 p5)
   let p7:=fun hu=>k195 p6 hu
   let p8:=fun hu=>k219 hu a3
   let p9:=nn (fun hu=>k28 p7 hu p8)
   let p10:=fun hu=>k78 hu p9
   let p11:=fun hu=>k197 p6 hu
   let p12:=fun hu=>k185 hu a2
   let p13:=fun hu=>k194 hu a3
   let p14:=fun hu=>k269 hu p10 p11 p12 p13
   let p15:=fun hu=>k112 hu a2
   let p16:=nn (fun hu=>k6 hu p14 p15)
   let p17:=fun hu=>k97 p16 hu
   let p18:=fun hu=>k169 hu p2
   let p19:=nn (fun hu=>k16 p18 hu a4)
   let p20:=fun hu=>k154 hu p19
   let p21:=nn (fun hu=>k13 p17 p20 hu)
   let p22:=fun hu=>k158 p21 hu
   let p23:=nn (fun hu=>k40 p3 hu p22)
   let p24:=fun hu=>k116 hu p23
   let p25:=fun hu=>k117 hu a0
   let p26:=nn (fun hu=>k7 hu p24 p25)
   let p27:=fun hu=>k63 hu p26
   let p28:=fun hu=>k107 p16 hu
   let p29:=fun hu=>k231 hu a3
   let p30:=nn (fun hu=>k35 p28 hu p29)
   let p31:=fun hu=>k72 hu p30
   let p32:=fun hu=>k102 p16 hu
   let p33:=fun hu=>k206 hu p23
   let p34:=nn (fun hu=>k25 p32 p33 hu)
   let p35:=fun hu=>k70 hu p34
   k3 p27 p31 p35
  have k271:c 33 = 1 → c 11 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k239 a0 hu
   let p1:=nn (fun hu=>k47 hu p0 a2)
   let p2:=fun hu=>k202 hu p1
   let p3:=fun hu=>k261 hu
   let p4:=fun hu=>k148 hu a0
   let p5:=nn (fun hu=>k12 a1 p4 hu)
   let p6:=fun hu=>k147 p5 hu
   k24 p2 p3 p6
  have k272:c 41 = 2 → c 35 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k258 hu
   let p1:=fun hu=>k244 a1 hu
   let p2:=fun hu=>k120 hu a1
   let p3:=fun hu=>k125 hu a0
   let p4:=nn (fun hu=>k8 hu p2 p3)
   let p5:=fun hu=>k122 p4 hu
   let p6:=fun hu=>k266 hu
   let p7:=nn (fun hu=>k46 p5 p6 hu)
   let p8:=fun hu=>k252 hu p7
   let p9:=nn (fun hu=>k45 hu p1 p8)
   let p10:=fun hu=>k150 hu p9
   let p11:=fun hu=>k145 hu a0
   let p12:=fun hu=>k268 hu p11
   let p13:=fun hu=>k271 hu p10 p12
   let p14:=fun hu=>k234 hu p9
   let p15:=fun hu=>k264 hu
   let p16:=nn (fun hu=>k37 p14 p15 hu)
   let p17:=fun hu=>k233 p16 hu
   let p18:=nn (fun hu=>k39 hu p13 p17)
   let p19:=fun hu=>k238 p18 hu
   let p20:=nn (fun hu=>k47 p19 hu p12)
   let p21:=fun hu=>k190 hu p20
   let p22:=fun hu=>k211 hu p18
   let p23:=fun hu=>k263 hu
   let p24:=nn (fun hu=>k27 p22 p23 hu)
   let p25:=fun hu=>k188 hu p24
   let p26:=nn (fun hu=>k21 hu p21 p25)
   let p27:=fun hu=>k139 hu p26
   let p28:=nn (fun hu=>k11 p27 hu p11)
   let p29:=fun hu=>k137 p28 hu
   let p30:=fun hu=>k189 p26 hu
   let p31:=fun hu=>k265 hu
   let p32:=nn (fun hu=>k38 p30 p31 hu)
   let p33:=fun hu=>k186 hu p32
   k20 p0 p29 p33
  have k273:c 40 = 1 → c 35 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k190 hu a0
   let p1:=fun hu=>k267 hu
   let p2:=fun hu=>k272 hu a1
   let p3:=nn (fun hu=>k49 hu p1 p2)
   let p4:=fun hu=>k144 hu p3
   let p5:=fun hu=>k258 hu
   let p6:=fun hu=>k124 hu p3
   let p7:=fun hu=>k120 hu a1
   let p8:=nn (fun hu=>k8 p6 p7 hu)
   let p9:=fun hu=>k119 p8 hu
   let p10:=nn (fun hu=>k20 p5 hu p9)
   let p11:=fun hu=>k137 hu p10
   let p12:=nn (fun hu=>k11 p4 p11 hu)
   let p13:=fun hu=>k141 p12 hu
   let p14:=nn (fun hu=>k21 hu p0 p13)
   let p15:=fun hu=>k187 p14 hu
   let p16:=fun hu=>k263 hu
   let p17:=nn (fun hu=>k27 p15 p16 hu)
   let p18:=fun hu=>k264 hu
   let p19:=fun hu=>k266 hu
   let p20:=fun hu=>k123 p8 hu
   let p21:=nn (fun hu=>k46 hu p19 p20)
   let p22:=fun hu=>k251 hu p21
   let p23:=fun hu=>k244 a1 hu
   let p24:=nn (fun hu=>k45 p22 p23 hu)
   let p25:=fun hu=>k235 hu p24
   let p26:=nn (fun hu=>k37 hu p18 p25)
   let p27:=fun hu=>k232 p26 hu
   let p28:=fun hu=>k239 hu a0
   let p29:=nn (fun hu=>k39 p27 p28 hu)
   k212 p17 p29
  have k274:c 35 = 1 → False :=fun a0=>
   let p0:=fun hu=>k261 hu
   let p1:=fun hu=>k262 hu
   let p2:=fun hu=>k267 hu
   let p3:=fun hu=>k272 hu a0
   let p4:=nn (fun hu=>k49 hu p2 p3)
   let p5:=fun hu=>k144 hu p4
   let p6:=fun hu=>k258 hu
   let p7:=fun hu=>k124 hu p4
   let p8:=fun hu=>k120 hu a0
   let p9:=nn (fun hu=>k8 p7 p8 hu)
   let p10:=fun hu=>k119 p9 hu
   let p11:=nn (fun hu=>k20 p6 hu p10)
   let p12:=fun hu=>k137 hu p11
   let p13:=nn (fun hu=>k11 p5 p12 hu)
   let p14:=fun hu=>k143 p13 hu
   let p15:=nn (fun hu=>k26 hu p1 p14)
   let p16:=fun hu=>k208 p15 hu
   let p17:=fun hu=>k273 hu a0
   let p18:=nn (fun hu=>k47 p16 p17 hu)
   let p19:=fun hu=>k203 hu p18
   let p20:=nn (fun hu=>k24 hu p0 p19)
   let p21:=fun hu=>k146 hu p20
   let p22:=fun hu=>k264 hu
   let p23:=fun hu=>k266 hu
   let p24:=fun hu=>k123 p9 hu
   let p25:=nn (fun hu=>k46 hu p23 p24)
   let p26:=fun hu=>k251 hu p25
   let p27:=fun hu=>k244 a0 hu
   let p28:=nn (fun hu=>k45 p26 p27 hu)
   let p29:=fun hu=>k235 hu p28
   let p30:=nn (fun hu=>k37 hu p22 p29)
   let p31:=fun hu=>k232 p30 hu
   let p32:=fun hu=>k240 hu p18
   let p33:=nn (fun hu=>k39 p31 hu p32)
   let p34:=fun hu=>k148 hu p33
   let p35:=fun hu=>k152 hu p28
   k12 p21 p34 p35
  have k275:c 35 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k259 hu
   let p1:=fun hu=>k274 hu
   k41 p0 p1 a0
  have k276:c 6 = 2 → False :=fun a0=>
   let p0:=fun hu=>k117 a0 hu
   k275 p0
  have k277:c 7 = 2 → False :=fun a0=>
   let p0:=fun hu=>k121 a0 hu
   k275 p0
  have k278:c 20 = 2 → False :=fun a0=>
   let p0:=fun hu=>k199 a0 hu
   k275 p0
  have k279:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k243 hu a0
   k275 p0
  have k280:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k245 hu a0
   k275 p0
  have k281:c 10 = 2 → False :=fun a0=>
   let p0:=fun hu=>k267 hu
   let p1:=fun hu=>k145 a0 hu
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k124 hu p2
   let p4:=fun hu=>k258 hu
   let p5:=fun hu=>k138 a0 hu
   let p6:=nn (fun hu=>k20 p4 hu p5)
   let p7:=fun hu=>k118 hu p6
   let p8:=fun hu=>k277 hu
   k8 p3 p7 p8
  have k282:c 40 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k268 a0 hu)
   k281 p0
  have k283:c 5 = 1 → c 12 ≠ 0 → c 34 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 a0 hu
   let p1:=nn (fun hu=>k35 hu p0 a3)
   let p2:=fun hu=>k71 hu p1
   let p3:=fun hu=>k98 a0 hu
   let p4:=nn (fun hu=>k13 a1 p3 hu)
   let p5:=fun hu=>k158 p4 hu
   let p6:=nn (fun hu=>k40 hu a2 p5)
   let p7:=fun hu=>k115 hu p6
   let p8:=fun hu=>k276 hu
   let p9:=nn (fun hu=>k7 p7 hu p8)
   let p10:=fun hu=>k64 hu p9
   let p11:=fun hu=>k205 hu p6
   let p12:=fun hu=>k103 a0 hu
   let p13:=nn (fun hu=>k25 p11 p12 hu)
   let p14:=fun hu=>k70 hu p13
   k3 p2 p10 p14
  have k284:c 44 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k275 hu)
   let p1:=fun hu=>k173 hu a2
   let p2:=fun hu=>k270 p0 hu a0 a1 p1
   let p3:=fun hu=>k257 hu a2
   let p4:=nn (fun hu=>k50 hu p2 p3)
   let p5:=fun hu=>k200 hu p4
   let p6:=fun hu=>k278 hu
   let p7:=nn (fun hu=>k23 p5 hu p6)
   let p8:=fun hu=>k198 p7 hu
   let p9:=fun hu=>k196 p7 hu
   let p10:=fun hu=>k219 hu a1
   let p11:=nn (fun hu=>k28 hu p9 p10)
   let p12:=fun hu=>k77 hu p11
   let p13:=fun hu=>k246 hu p4
   let p14:=fun hu=>k279 hu
   let p15:=nn (fun hu=>k42 p13 hu p14)
   let p16:=fun hu=>k170 hu p15
   let p17:=nn (fun hu=>k16 hu p16 p1)
   let p18:=fun hu=>k153 hu p17
   let p19:=fun hu=>k242 hu p15
   let p20:=fun hu=>k231 hu a1
   let p21:=fun hu=>k283 hu p18 p19 p20
   let p22:=fun hu=>k112 hu a0
   let p23:=nn (fun hu=>k6 hu p21 p22)
   let p24:=fun hu=>k99 p23 hu
   let p25:=fun hu=>k194 hu a1
   let p26:=nn (fun hu=>k22 p24 hu p25)
   let p27:=fun hu=>k75 hu p26
   let p28:=nn (fun hu=>k4 p12 p27 hu)
   let p29:=fun hu=>k82 p28 hu
   let p30:=nn (fun hu=>k30 hu p8 p29)
   let p31:=fun hu=>k174 hu p30
   let p32:=fun hu=>k104 p23 hu
   let p33:=fun hu=>k85 p28 hu
   let p34:=nn (fun hu=>k32 p32 hu p33)
   let p35:=fun hu=>k178 hu p34
   let p36:=fun hu=>k185 hu a0
   k17 p31 p35 p36
  have k285:c 40 = 0 → c 11 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k264 hu
   let p1:=fun hu=>k238 hu a0
   let p2:=fun hu=>k48 a0 hu
   let p3:=fun hu=>k271 hu a1 p2
   let p4:=nn (fun hu=>k39 p1 p3 hu)
   let p5:=fun hu=>k233 hu p4
   let p6:=nn (fun hu=>k37 hu p0 p5)
   let p7:=fun hu=>k234 p6 hu
   let p8:=fun hu=>k202 hu a0
   let p9:=fun hu=>k261 hu
   let p10:=nn (fun hu=>k24 p8 p9 hu)
   let p11:=fun hu=>k147 hu p10
   let p12:=nn (fun hu=>k12 a1 hu p11)
   let p13:=fun hu=>k151 p12 hu
   let p14:=fun hu=>k280 hu
   k45 p7 p13 p14
  have k286:c 33 = 2 → c 11 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k264 hu
   let p1:=fun hu=>k233 hu a0
   let p2:=nn (fun hu=>k37 hu p0 p1)
   let p3:=fun hu=>k234 p2 hu
   let p4:=fun hu=>k149 hu a0
   let p5:=nn (fun hu=>k12 a1 hu p4)
   let p6:=fun hu=>k151 p5 hu
   let p7:=fun hu=>k280 hu
   k45 p3 p6 p7
  have k287:c 18 = 0 → False :=fun a0=>
   let p0:=fun hu=>k258 hu
   let p1:=fun hu=>k139 hu a0
   let p2:=fun hu=>k281 hu
   let p3:=nn (fun hu=>k11 p1 hu p2)
   let p4:=fun hu=>k137 p3 hu
   let p5:=fun hu=>k189 a0 hu
   let p6:=fun hu=>k265 hu
   let p7:=nn (fun hu=>k38 p5 p6 hu)
   let p8:=fun hu=>k186 hu p7
   k20 p0 p4 p8
  have k288:c 11 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k285 hu a0
   let p1:=fun hu=>k282 hu
   let p2:=nn (fun hu=>k47 p0 hu p1)
   let p3:=fun hu=>k239 hu p2
   let p4:=nn (fun hu=>k39 hu p3 a1)
   let p5:=fun hu=>k211 hu p4
   let p6:=fun hu=>k263 hu
   let p7:=fun hu=>k287 hu
   let p8:=fun hu=>k190 hu p2
   let p9:=nn (fun hu=>k21 p7 p8 hu)
   let p10:=fun hu=>k188 p9 hu
   k27 p5 p6 p10
  have k289:c 26 = 0 → c 13 ≠ 2 → c 30 ≠ 0 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k159 hu a0
   let p1:=nn (fun hu=>k14 p0 hu a1)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k174 hu a0
   let p4:=nn (fun hu=>k17 p3 a3 hu)
   let p5:=fun hu=>k182 p4 hu
   k36 a2 p2 p5
  have k290:c 34 = 1 → c 1 ≠ 1 → c 22 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k116 hu a0
   let p1:=fun hu=>k276 hu
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k63 hu p2
   let p4:=fun hu=>k206 hu a0
   let p5:=nn (fun hu=>k25 a2 p4 hu)
   let p6:=fun hu=>k70 hu p5
   k3 p3 a1 p6
  have k291:c 20 = 1 → c 26 ≠ 0 → c 2 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k196 a0 hu
   let p1:=nn (fun hu=>k28 hu p0 a3)
   let p2:=fun hu=>k77 hu p1
   let p3:=fun hu=>k198 a0 hu
   let p4:=nn (fun hu=>k30 a1 p3 hu)
   let p5:=fun hu=>k82 hu p4
   k4 p2 a2 p5
  have k292:c 36 = 0 → c 34 ≠ 1 → c 12 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k169 hu a0
   let p1:=nn (fun hu=>k16 p0 hu a3)
   let p2:=fun hu=>k154 hu p1
   let p3:=fun hu=>k241 hu a0
   let p4:=nn (fun hu=>k40 p3 a1 hu)
   let p5:=fun hu=>k158 hu p4
   k13 a2 p2 p5
  have k293:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k134 a0 hu
   let p1:=fun hu=>k286 hu p0
   k288 p0 p1
  have k294:c 9 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k260 hu
   k10 p0 p1 a0
  have k295:c 13 = 2 → False :=fun a0=>
   let p0:=fun hu=>k135 hu a0
   k294 p0
  have k296:c 5 = 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k295 hu
   let p1:=fun hu=>k110 a0 hu
   let p2:=fun hu=>k284 hu a1 a2
   let p3:=nn (fun hu=>k51 p1 hu p2)
   let p4:=fun hu=>k92 hu p3
   let p5:=fun hu=>k96 hu a2
   let p6:=nn (fun hu=>k5 hu p4 p5)
   let p7:=fun hu=>k88 p6 hu
   let p8:=fun hu=>k184 hu p3
   let p9:=fun hu=>k289 hu p0 p7 p8
   let p10:=fun hu=>k99 a0 hu
   let p11:=fun hu=>k194 hu a1
   let p12:=nn (fun hu=>k22 p10 hu p11)
   let p13:=fun hu=>k75 hu p12
   let p14:=fun hu=>k219 hu a1
   let p15:=fun hu=>k291 hu p9 p13 p14
   let p16:=fun hu=>k278 hu
   let p17:=nn (fun hu=>k23 hu p15 p16)
   let p18:=fun hu=>k107 a0 hu
   let p19:=fun hu=>k231 hu a1
   let p20:=nn (fun hu=>k35 p18 hu p19)
   let p21:=fun hu=>k72 hu p20
   let p22:=fun hu=>k102 a0 hu
   let p23:=fun hu=>k290 hu p21 p22
   let p24:=fun hu=>k97 a0 hu
   let p25:=fun hu=>k173 hu a2
   let p26:=fun hu=>k292 hu p23 p24 p25
   let p27:=fun hu=>k279 hu
   let p28:=nn (fun hu=>k42 p26 hu p27)
   let p29:=fun hu=>k247 p28 hu
   let p30:=fun hu=>k257 hu a2
   let p31:=nn (fun hu=>k50 hu p29 p30)
   k200 p17 p31
  have k297:c 20 = 0 → c 30 ≠ 1 → c 5 = 1 → c 45 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=fun hu=>k219 hu a3
   let p2:=nn (fun hu=>k28 p0 hu p1)
   let p3:=fun hu=>k78 hu p2
   let p4:=fun hu=>k197 a0 hu
   let p5:=fun hu=>k194 hu a3
   let p6:=nn (fun hu=>k269 a2 p3 p4 hu p5)
   let p7:=fun hu=>k182 p6 hu
   let p8:=nn (fun hu=>k36 hu a1 p7)
   let p9:=fun hu=>k161 hu p8
   let p10:=fun hu=>k100 a2 hu
   let p11:=nn (fun hu=>k22 hu p10 p5)
   let p12:=fun hu=>k74 hu p11
   let p13:=nn (fun hu=>k4 p12 p3 hu)
   let p14:=fun hu=>k82 p13 hu
   let p15:=nn (fun hu=>k30 p4 hu p14)
   let p16:=fun hu=>k160 hu p15
   let p17:=fun hu=>k295 hu
   k14 p9 p16 p17
  have k298:c 5 = 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=fun hu=>k284 hu a1 a2
   let p2:=nn (fun hu=>k51 hu p0 p1)
   let p3:=fun hu=>k91 hu p2
   let p4:=fun hu=>k96 hu a2
   let p5:=nn (fun hu=>k5 p3 hu p4)
   let p6:=fun hu=>k89 p5 hu
   let p7:=fun hu=>k297 hu p6 a0 a1
   let p8:=fun hu=>k278 hu
   let p9:=nn (fun hu=>k23 p7 hu p8)
   let p10:=fun hu=>k201 p9 hu
   let p11:=fun hu=>k257 hu a2
   let p12:=nn (fun hu=>k50 hu p10 p11)
   let p13:=fun hu=>k246 hu p12
   let p14:=fun hu=>k279 hu
   let p15:=nn (fun hu=>k42 p13 hu p14)
   let p16:=fun hu=>k242 hu p15
   let p17:=fun hu=>k231 hu a1
   let p18:=nn (fun hu=>k283 a0 hu p16 p17)
   let p19:=fun hu=>k170 hu p15
   let p20:=fun hu=>k173 hu a2
   let p21:=nn (fun hu=>k16 hu p19 p20)
   k153 p18 p21
  have k299:c 20 = 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k201 a0 hu
   let p1:=fun hu=>k257 hu a2
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=fun hu=>k246 hu p2
   let p4:=fun hu=>k279 hu
   let p5:=nn (fun hu=>k42 p3 hu p4)
   let p6:=fun hu=>k170 hu p5
   let p7:=fun hu=>k173 hu a2
   let p8:=nn (fun hu=>k16 hu p6 p7)
   let p9:=fun hu=>k60 hu p8
   let p10:=fun hu=>k296 hu a1 a2
   let p11:=fun hu=>k298 hu a1 a2
   let p12:=nn (fun hu=>k6 p10 p11 hu)
   let p13:=fun hu=>k59 hu p12
   let p14:=nn (fun hu=>k2 p9 hu p13)
   let p15:=fun hu=>k55 p14 hu
   let p16:=fun hu=>k96 hu a2
   let p17:=nn (fun hu=>k5 hu p15 p16)
   let p18:=fun hu=>k91 p17 hu
   let p19:=fun hu=>k284 hu a1 a2
   let p20:=nn (fun hu=>k51 p18 hu p19)
   let p21:=fun hu=>k184 hu p20
   let p22:=fun hu=>k295 hu
   let p23:=fun hu=>k88 p17 hu
   let p24:=fun hu=>k289 hu p22 p23 p21
   let p25:=fun hu=>k198 a0 hu
   let p26:=nn (fun hu=>k30 p24 p25 hu)
   let p27:=fun hu=>k176 hu p26
   let p28:=nn (fun hu=>k17 hu p21 p27)
   let p29:=fun hu=>k219 hu a1
   let p30:=nn (fun hu=>k291 a0 p24 hu p29)
   let p31:=fun hu=>k84 p30 hu
   let p32:=fun hu=>k106 p12 hu
   let p33:=nn (fun hu=>k32 hu p31 p32)
   k177 p28 p33
  have k300:c 16 = 1 → c 2 ≠ 1 → c 26 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 a0 hu
   let p1:=nn (fun hu=>k32 hu p0 a3)
   let p2:=fun hu=>k83 hu p1
   let p3:=fun hu=>k175 a0 hu
   let p4:=nn (fun hu=>k30 a2 p3 hu)
   let p5:=fun hu=>k82 hu p4
   k4 p2 a1 p5
  have k301:c 45 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k299 hu a0 a1
   let p1:=fun hu=>k278 hu
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k200 p2 hu
   let p4:=fun hu=>k257 hu a1
   let p5:=nn (fun hu=>k50 p3 hu p4)
   let p6:=fun hu=>k247 hu p5
   let p7:=fun hu=>k279 hu
   let p8:=nn (fun hu=>k42 hu p6 p7)
   let p9:=fun hu=>k169 hu p8
   let p10:=fun hu=>k173 hu a1
   let p11:=nn (fun hu=>k16 p9 hu p10)
   let p12:=fun hu=>k61 hu p11
   let p13:=fun hu=>k296 hu a0 a1
   let p14:=fun hu=>k298 hu a0 a1
   let p15:=nn (fun hu=>k6 p13 p14 hu)
   let p16:=fun hu=>k59 hu p15
   let p17:=nn (fun hu=>k2 hu p12 p16)
   let p18:=fun hu=>k54 p17 hu
   let p19:=fun hu=>k96 hu a1
   let p20:=nn (fun hu=>k5 p18 hu p19)
   let p21:=fun hu=>k89 p20 hu
   let p22:=fun hu=>k92 p20 hu
   let p23:=fun hu=>k284 hu a0 a1
   let p24:=nn (fun hu=>k51 hu p22 p23)
   let p25:=fun hu=>k183 hu p24
   let p26:=fun hu=>k195 p2 hu
   let p27:=fun hu=>k219 hu a0
   let p28:=nn (fun hu=>k28 p26 hu p27)
   let p29:=fun hu=>k78 hu p28
   let p30:=fun hu=>k197 p2 hu
   let p31:=fun hu=>k106 p15 hu
   let p32:=fun hu=>k300 hu p29 p30 p31
   let p33:=nn (fun hu=>k17 p25 p32 hu)
   let p34:=fun hu=>k182 p33 hu
   let p35:=nn (fun hu=>k36 hu p21 p34)
   let p36:=fun hu=>k161 hu p35
   let p37:=fun hu=>k176 p33 hu
   let p38:=nn (fun hu=>k30 p30 hu p37)
   let p39:=fun hu=>k160 hu p38
   let p40:=fun hu=>k295 hu
   k14 p36 p39 p40
  have k302:c 16 = 2 → c 30 ≠ 0 → c 20 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 a2 hu
   let p1:=fun hu=>k257 hu a3
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k247 hu p2
   let p4:=fun hu=>k279 hu
   let p5:=nn (fun hu=>k42 hu p3 p4)
   let p6:=fun hu=>k182 a0 hu
   let p7:=nn (fun hu=>k36 a1 hu p6)
   let p8:=fun hu=>k89 hu p7
   let p9:=fun hu=>k96 hu a3
   let p10:=nn (fun hu=>k5 hu p8 p9)
   let p11:=fun hu=>k91 p10 hu
   let p12:=fun hu=>k185 a0 hu
   let p13:=nn (fun hu=>k51 p11 hu p12)
   let p14:=fun hu=>k111 hu p13
   let p15:=fun hu=>k54 hu p10
   let p16:=fun hu=>k169 hu p5
   let p17:=fun hu=>k173 hu a3
   let p18:=nn (fun hu=>k16 p16 hu p17)
   let p19:=fun hu=>k61 hu p18
   let p20:=nn (fun hu=>k2 p15 p19 hu)
   let p21:=fun hu=>k59 p20 hu
   let p22:=nn (fun hu=>k6 hu p14 p21)
   let p23:=fun hu=>k97 p22 hu
   let p24:=nn (fun hu=>k292 p5 hu p23 p17)
   let p25:=fun hu=>k195 a2 hu
   let p26:=fun hu=>k221 hu p7
   let p27:=fun hu=>k228 hu a3
   let p28:=nn (fun hu=>k33 hu p26 p27)
   let p29:=fun hu=>k223 p28 hu
   let p30:=fun hu=>k249 hu p2
   let p31:=nn (fun hu=>k43 p29 p30 hu)
   let p32:=fun hu=>k216 hu p31
   let p33:=nn (fun hu=>k28 p25 hu p32)
   let p34:=fun hu=>k218 p33 hu
   let p35:=fun hu=>k301 hu a3
   let p36:=nn (fun hu=>k52 hu p34 p35)
   let p37:=fun hu=>k166 hu p36
   let p38:=fun hu=>k165 hu p31
   let p39:=nn (fun hu=>k15 p37 hu p38)
   let p40:=fun hu=>k66 hu p39
   let p41:=fun hu=>k102 p22 hu
   k290 p24 p40 p41
  have k303:c 14 = 2 → c 8 ≠ 0 → c 37 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=nn (fun hu=>k43 hu a2 p0)
   let p2:=fun hu=>k223 hu p1
   let p3:=fun hu=>k130 hu a0
   let p4:=nn (fun hu=>k9 a1 hu p3)
   let p5:=fun hu=>k132 p4 hu
   k33 p2 p5 a3
  have k304:c 5 = 0 → c 1 ≠ 1 → c 36 = 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=fun hu=>k290 hu a1 p0
   let p2:=fun hu=>k97 a0 hu
   k292 a2 p1 p2 a3
  have k305:c 45 = 0 → c 5 ≠ 2 → c 14 ≠ 2 → c 36 = 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k166 hu a0
   let p1:=nn (fun hu=>k15 p0 hu a2)
   let p2:=fun hu=>k66 hu p1
   let p3:=fun hu=>k229 hu a0
   let p4:=fun hu=>k304 hu p2 a3 a4
   let p5:=nn (fun hu=>k6 p4 hu a1)
   let p6:=fun hu=>k108 p5 hu
   let p7:=nn (fun hu=>k35 p3 p6 hu)
   let p8:=fun hu=>k73 hu p7
   let p9:=nn (fun hu=>k3 hu p2 p8)
   let p10:=fun hu=>k68 p9 hu
   let p11:=fun hu=>k103 p5 hu
   let p12:=nn (fun hu=>k25 p10 p11 hu)
   let p13:=fun hu=>k241 hu a3
   let p14:=fun hu=>k290 hu p2 p10
   let p15:=nn (fun hu=>k40 p13 p14 hu)
   k207 p12 p15
  have k306:c 45 = 1 → c 14 ≠ 2 → c 37 ≠ 1 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k15 hu p0 a1)
   let p2:=fun hu=>k163 p1 hu
   let p3:=fun hu=>k218 hu a0
   let p4:=nn (fun hu=>k28 a3 p3 hu)
   let p5:=fun hu=>k216 p4 hu
   k43 p2 a2 p5
  have k307:c 26 = 1 → c 20 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k200 a1 hu
   let p1:=fun hu=>k257 hu a2
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k247 hu p2
   let p4:=fun hu=>k279 hu
   let p5:=nn (fun hu=>k42 hu p3 p4)
   let p6:=fun hu=>k169 hu p5
   let p7:=fun hu=>k173 hu a2
   let p8:=nn (fun hu=>k16 p6 hu p7)
   let p9:=fun hu=>k61 hu p8
   let p10:=fun hu=>k160 hu a0
   let p11:=fun hu=>k295 hu
   let p12:=nn (fun hu=>k14 hu p10 p11)
   let p13:=fun hu=>k126 hu p12
   let p14:=fun hu=>k249 hu p2
   let p15:=fun hu=>k228 hu a2
   let p16:=fun hu=>k303 hu p13 p14 p15
   let p17:=fun hu=>k195 a1 hu
   let p18:=fun hu=>k306 hu p16 p14 p17
   let p19:=fun hu=>k301 hu a2
   let p20:=nn (fun hu=>k52 hu p18 p19)
   let p21:=nn (fun hu=>k305 p20 hu p16 p5 p7)
   let p22:=fun hu=>k59 hu p21
   let p23:=nn (fun hu=>k2 hu p9 p22)
   let p24:=fun hu=>k54 p23 hu
   let p25:=fun hu=>k175 hu a0
   let p26:=fun hu=>k161 p12 hu
   let p27:=fun hu=>k302 hu p26 a1 a2
   let p28:=nn (fun hu=>k17 hu p25 p27)
   let p29:=fun hu=>k183 p28 hu
   let p30:=fun hu=>k112 p21 hu
   let p31:=nn (fun hu=>k51 p29 hu p30)
   let p32:=fun hu=>k92 hu p31
   let p33:=fun hu=>k96 hu a2
   k5 p24 p32 p33
  have k308:c 5 = 2 → c 2 ≠ 1 → c 16 ≠ 2 → c 0 ≠ 1 → c 26 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k59 hu a0
   let p1:=nn (fun hu=>k2 hu a3 p0)
   let p2:=fun hu=>k54 p1 hu
   let p3:=nn (fun hu=>k5 p2 hu a5)
   let p4:=fun hu=>k106 a0 hu
   let p5:=fun hu=>k300 hu a1 a4 p4
   let p6:=nn (fun hu=>k17 hu p5 a2)
   let p7:=fun hu=>k183 p6 hu
   let p8:=fun hu=>k112 a0 hu
   let p9:=nn (fun hu=>k51 p7 hu p8)
   k92 p3 p9
  have k309:c 14 ≠ 2 → c 5 ≠ 2 → c 20 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 a2 hu
   let p1:=fun hu=>k257 hu a3
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k249 hu p2
   let p4:=fun hu=>k195 a2 hu
   let p5:=fun hu=>k306 hu a0 p3 p4
   let p6:=fun hu=>k301 hu a3
   let p7:=nn (fun hu=>k52 hu p5 p6)
   let p8:=fun hu=>k247 hu p2
   let p9:=fun hu=>k279 hu
   let p10:=nn (fun hu=>k42 hu p8 p9)
   let p11:=fun hu=>k173 hu a3
   k305 p7 a1 a0 p10 p11
  have k310:c 5 ≠ 2 → c 20 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k309 hu a0 a1 a2)
   let p1:=fun hu=>k200 a1 hu
   let p2:=fun hu=>k257 hu a2
   let p3:=nn (fun hu=>k50 p1 hu p2)
   let p4:=fun hu=>k249 hu p3
   let p5:=fun hu=>k228 hu a2
   let p6:=nn (fun hu=>k303 p0 hu p4 p5)
   let p7:=fun hu=>k113 hu p6
   let p8:=fun hu=>k276 hu
   let p9:=nn (fun hu=>k7 p7 hu p8)
   let p10:=fun hu=>k64 hu p9
   let p11:=fun hu=>k67 hu p0
   let p12:=nn (fun hu=>k3 hu p10 p11)
   let p13:=fun hu=>k68 p12 hu
   let p14:=fun hu=>k247 hu p3
   let p15:=fun hu=>k279 hu
   let p16:=nn (fun hu=>k42 hu p14 p15)
   let p17:=fun hu=>k173 hu a2
   let p18:=fun hu=>k304 hu p10 p16 p17
   let p19:=nn (fun hu=>k6 p18 hu a0)
   let p20:=fun hu=>k103 p19 hu
   let p21:=fun hu=>k241 hu p16
   let p22:=fun hu=>k116 p9 hu
   let p23:=nn (fun hu=>k40 p21 p22 hu)
   let p24:=fun hu=>k207 hu p23
   k25 p13 p20 p24
  have k311:c 20 = 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k310 hu a0 a1)
   let p1:=fun hu=>k197 a0 hu
   let p2:=fun hu=>k307 hu a0 a1
   let p3:=nn (fun hu=>k30 p1 p2 hu)
   let p4:=fun hu=>k176 hu p3
   let p5:=fun hu=>k200 a0 hu
   let p6:=fun hu=>k257 hu a1
   let p7:=nn (fun hu=>k50 p5 hu p6)
   let p8:=fun hu=>k247 hu p7
   let p9:=fun hu=>k279 hu
   let p10:=nn (fun hu=>k42 hu p8 p9)
   let p11:=fun hu=>k169 hu p10
   let p12:=fun hu=>k173 hu a1
   let p13:=nn (fun hu=>k16 p11 hu p12)
   let p14:=fun hu=>k61 hu p13
   let p15:=fun hu=>k96 hu a1
   let p16:=nn (fun hu=>k308 p0 hu p4 p14 p1 p15)
   let p17:=fun hu=>k75 p16 hu
   let p18:=fun hu=>k101 p0 hu
   let p19:=nn (fun hu=>k22 hu p17 p18)
   let p20:=fun hu=>k192 p19 hu
   let p21:=fun hu=>k301 hu a1
   let p22:=nn (fun hu=>k52 p20 hu p21)
   let p23:=fun hu=>k249 hu p7
   let p24:=fun hu=>k195 a0 hu
   let p25:=nn (fun hu=>k306 p22 hu p23 p24)
   let p26:=fun hu=>k228 hu a1
   let p27:=nn (fun hu=>k303 p25 hu p23 p26)
   let p28:=fun hu=>k113 hu p27
   let p29:=fun hu=>k230 hu p22
   let p30:=fun hu=>k109 p0 hu
   let p31:=nn (fun hu=>k35 hu p29 p30)
   let p32:=fun hu=>k71 hu p31
   let p33:=fun hu=>k67 hu p25
   let p34:=nn (fun hu=>k3 p32 hu p33)
   let p35:=fun hu=>k64 p34 hu
   let p36:=fun hu=>k276 hu
   k7 p28 p35 p36
  have k312:c 14 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k311 hu a1
   let p1:=fun hu=>k278 hu
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k201 p2 hu
   let p4:=fun hu=>k257 hu a1
   let p5:=nn (fun hu=>k50 hu p3 p4)
   let p6:=fun hu=>k246 hu p5
   let p7:=fun hu=>k279 hu
   let p8:=nn (fun hu=>k42 p6 hu p7)
   let p9:=fun hu=>k170 hu p8
   let p10:=fun hu=>k173 hu a1
   let p11:=nn (fun hu=>k16 hu p9 p10)
   let p12:=fun hu=>k60 hu p11
   let p13:=fun hu=>k248 hu p5
   let p14:=fun hu=>k165 a0 hu
   let p15:=nn (fun hu=>k43 p13 hu p14)
   let p16:=fun hu=>k224 hu p15
   let p17:=fun hu=>k228 hu a1
   let p18:=nn (fun hu=>k33 hu p16 p17)
   let p19:=fun hu=>k131 hu p18
   let p20:=fun hu=>k130 hu a0
   let p21:=nn (fun hu=>k9 p19 hu p20)
   let p22:=fun hu=>k114 hu p21
   let p23:=fun hu=>k276 hu
   let p24:=nn (fun hu=>k7 hu p22 p23)
   let p25:=fun hu=>k63 hu p24
   let p26:=fun hu=>k67 hu a0
   let p27:=nn (fun hu=>k3 p25 hu p26)
   let p28:=fun hu=>k69 p27 hu
   let p29:=fun hu=>k115 p24 hu
   let p30:=fun hu=>k242 hu p8
   let p31:=nn (fun hu=>k40 p29 p30 hu)
   let p32:=fun hu=>k207 hu p31
   let p33:=nn (fun hu=>k25 hu p28 p32)
   let p34:=fun hu=>k102 hu p33
   let p35:=fun hu=>k153 hu p11
   let p36:=fun hu=>k158 hu p31
   let p37:=nn (fun hu=>k13 p35 hu p36)
   let p38:=fun hu=>k98 hu p37
   let p39:=nn (fun hu=>k6 p34 p38 hu)
   let p40:=fun hu=>k59 hu p39
   let p41:=nn (fun hu=>k2 p12 hu p40)
   let p42:=fun hu=>k55 p41 hu
   let p43:=fun hu=>k96 hu a1
   let p44:=nn (fun hu=>k5 hu p42 p43)
   let p45:=fun hu=>k91 p44 hu
   let p46:=fun hu=>k112 p39 hu
   let p47:=nn (fun hu=>k51 p45 hu p46)
   let p48:=fun hu=>k184 hu p47
   let p49:=fun hu=>k127 p21 hu
   let p50:=fun hu=>k295 hu
   let p51:=nn (fun hu=>k14 hu p49 p50)
   let p52:=fun hu=>k159 p51 hu
   let p53:=fun hu=>k198 p2 hu
   let p54:=nn (fun hu=>k30 p52 p53 hu)
   let p55:=fun hu=>k176 hu p54
   let p56:=nn (fun hu=>k17 hu p48 p55)
   let p57:=fun hu=>k177 p56 hu
   let p58:=fun hu=>k72 p27 hu
   let p59:=fun hu=>k109 p39 hu
   let p60:=nn (fun hu=>k35 hu p58 p59)
   let p61:=fun hu=>k229 p60 hu
   let p62:=fun hu=>k168 a0 hu
   let p63:=nn (fun hu=>k52 p61 hu p62)
   let p64:=fun hu=>k193 hu p63
   let p65:=fun hu=>k101 p39 hu
   let p66:=nn (fun hu=>k22 hu p64 p65)
   let p67:=fun hu=>k74 hu p66
   let p68:=fun hu=>k82 hu p54
   let p69:=nn (fun hu=>k4 p67 hu p68)
   let p70:=fun hu=>k84 p69 hu
   let p71:=fun hu=>k106 p39 hu
   k32 p57 p70 p71
  have k313:c 5 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k311 hu a1
   let p1:=fun hu=>k278 hu
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k201 p2 hu
   let p4:=fun hu=>k257 hu a1
   let p5:=nn (fun hu=>k50 hu p3 p4)
   let p6:=fun hu=>k248 hu p5
   let p7:=fun hu=>k295 hu
   let p8:=fun hu=>k246 hu p5
   let p9:=fun hu=>k279 hu
   let p10:=nn (fun hu=>k42 p8 hu p9)
   let p11:=fun hu=>k170 hu p10
   let p12:=fun hu=>k173 hu a1
   let p13:=nn (fun hu=>k16 hu p11 p12)
   let p14:=fun hu=>k60 hu p13
   let p15:=fun hu=>k59 hu a0
   let p16:=nn (fun hu=>k2 p14 hu p15)
   let p17:=fun hu=>k55 p16 hu
   let p18:=fun hu=>k96 hu a1
   let p19:=nn (fun hu=>k5 hu p17 p18)
   let p20:=fun hu=>k88 p19 hu
   let p21:=fun hu=>k91 p19 hu
   let p22:=fun hu=>k112 a0 hu
   let p23:=nn (fun hu=>k51 p21 hu p22)
   let p24:=fun hu=>k184 hu p23
   let p25:=fun hu=>k289 hu p7 p20 p24
   let p26:=fun hu=>k198 p2 hu
   let p27:=nn (fun hu=>k30 p25 p26 hu)
   let p28:=fun hu=>k176 hu p27
   let p29:=nn (fun hu=>k17 hu p24 p28)
   let p30:=fun hu=>k177 p29 hu
   let p31:=fun hu=>k106 a0 hu
   let p32:=nn (fun hu=>k32 p30 hu p31)
   let p33:=fun hu=>k84 hu p32
   let p34:=nn (fun hu=>k291 p2 p25 p33 hu)
   let p35:=fun hu=>k216 p34 hu
   let p36:=nn (fun hu=>k43 p6 hu p35)
   let p37:=fun hu=>k164 hu p36
   let p38:=fun hu=>k312 hu a1
   let p39:=nn (fun hu=>k15 hu p37 p38)
   let p40:=fun hu=>k82 hu p27
   let p41:=nn (fun hu=>k4 hu p33 p40)
   let p42:=fun hu=>k74 p41 hu
   let p43:=fun hu=>k101 a0 hu
   let p44:=nn (fun hu=>k22 p42 hu p43)
   let p45:=fun hu=>k193 p44 hu
   let p46:=fun hu=>k301 hu a1
   let p47:=nn (fun hu=>k52 hu p45 p46)
   k166 p39 p47
  have k314:c 1 = 1 → c 22 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k64 a0 hu
   let p1:=fun hu=>k276 hu
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k115 p2 hu
   let p4:=fun hu=>k69 a0 hu
   let p5:=nn (fun hu=>k25 a1 p4 hu)
   let p6:=fun hu=>k207 p5 hu
   k40 p3 a2 p6
  have k315:c 14 = 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k311 hu a1
   let p1:=fun hu=>k278 hu
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k201 p2 hu
   let p4:=fun hu=>k257 hu a1
   let p5:=nn (fun hu=>k50 hu p3 p4)
   let p6:=fun hu=>k248 hu p5
   let p7:=fun hu=>k164 a0 hu
   let p8:=fun hu=>k167 a0 hu
   let p9:=fun hu=>k301 hu a1
   let p10:=nn (fun hu=>k52 hu p8 p9)
   let p11:=fun hu=>k217 hu p10
   let p12:=fun hu=>k196 p2 hu
   let p13:=nn (fun hu=>k28 p11 p12 hu)
   let p14:=fun hu=>k216 p13 hu
   k43 p6 p7 p14
  have k316:c 5 = 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k315 hu a1
   let p1:=fun hu=>k312 hu a1
   let p2:=nn (fun hu=>k15 hu p0 p1)
   let p3:=fun hu=>k65 hu p2
   let p4:=fun hu=>k102 a0 hu
   let p5:=fun hu=>k311 hu a1
   let p6:=fun hu=>k278 hu
   let p7:=nn (fun hu=>k23 p5 hu p6)
   let p8:=fun hu=>k201 p7 hu
   let p9:=fun hu=>k257 hu a1
   let p10:=nn (fun hu=>k50 hu p8 p9)
   let p11:=fun hu=>k246 hu p10
   let p12:=fun hu=>k279 hu
   let p13:=nn (fun hu=>k42 p11 hu p12)
   let p14:=fun hu=>k242 hu p13
   let p15:=fun hu=>k314 hu p4 p14
   let p16:=fun hu=>k107 a0 hu
   let p17:=fun hu=>k166 p2 hu
   let p18:=fun hu=>k301 hu a1
   let p19:=nn (fun hu=>k52 p17 hu p18)
   let p20:=fun hu=>k230 hu p19
   let p21:=nn (fun hu=>k35 p16 p20 hu)
   let p22:=fun hu=>k73 hu p21
   k3 p3 p15 p22
  have k317:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k315 hu a0
   let p1:=fun hu=>k312 hu a0
   let p2:=nn (fun hu=>k15 hu p0 p1)
   let p3:=fun hu=>k65 hu p2
   let p4:=fun hu=>k316 hu a0
   let p5:=fun hu=>k313 hu a0
   let p6:=nn (fun hu=>k6 p4 hu p5)
   let p7:=fun hu=>k311 hu a0
   let p8:=fun hu=>k278 hu
   let p9:=nn (fun hu=>k23 p7 hu p8)
   let p10:=fun hu=>k201 p9 hu
   let p11:=fun hu=>k257 hu a0
   let p12:=nn (fun hu=>k50 hu p10 p11)
   let p13:=fun hu=>k246 hu p12
   let p14:=fun hu=>k279 hu
   let p15:=nn (fun hu=>k42 p13 hu p14)
   let p16:=fun hu=>k170 hu p15
   let p17:=fun hu=>k173 hu a0
   let p18:=nn (fun hu=>k16 hu p16 p17)
   let p19:=fun hu=>k153 hu p18
   let p20:=fun hu=>k242 hu p15
   let p21:=nn (fun hu=>k283 p6 p19 p20 hu)
   let p22:=fun hu=>k73 hu p21
   let p23:=nn (fun hu=>k3 p3 hu p22)
   let p24:=fun hu=>k98 p6 hu
   let p25:=nn (fun hu=>k13 p19 p24 hu)
   let p26:=fun hu=>k158 p25 hu
   let p27:=nn (fun hu=>k40 hu p20 p26)
   let p28:=fun hu=>k205 hu p27
   k314 p23 p28 p20
  have k318:c 37 ≠ 1 → c 45 = 1 → c 37 ≠ 0 → c 14 ≠ 2 → c 15 ≠ 0 → c 44 ≠ 1 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k306 a1 a3 a0 hu)
   let p1:=fun hu=>k195 hu p0
   let p2:=fun hu=>k278 hu
   let p3:=nn (fun hu=>k23 p1 hu p2)
   let p4:=fun hu=>k201 p3 hu
   let p5:=nn (fun hu=>k43 a2 a0 hu)
   let p6:=fun hu=>k250 p5 hu
   let p7:=nn (fun hu=>k50 hu p4 p6)
   let p8:=fun hu=>k246 hu p7
   let p9:=fun hu=>k279 hu
   let p10:=nn (fun hu=>k42 p8 hu p9)
   let p11:=fun hu=>k170 hu p10
   let p12:=nn (fun hu=>k16 a4 p11 hu)
   let p13:=fun hu=>k62 hu p12
   let p14:=nn (fun hu=>k2 hu a6 p13)
   let p15:=fun hu=>k54 p14 hu
   let p16:=fun hu=>k255 p7 hu
   let p17:=fun hu=>k317 hu
   let p18:=nn (fun hu=>k53 p16 hu p17)
   let p19:=fun hu=>k95 hu p18
   let p20:=nn (fun hu=>k5 p15 p19 hu)
   let p21:=fun hu=>k93 p20 hu
   let p22:=nn (fun hu=>k51 hu a5 p21)
   let p23:=fun hu=>k183 hu p22
   let p24:=fun hu=>k227 hu p18
   let p25:=fun hu=>k225 hu p5
   let p26:=nn (fun hu=>k33 hu p24 p25)
   let p27:=fun hu=>k220 p26 hu
   let p28:=fun hu=>k90 p20 hu
   let p29:=nn (fun hu=>k36 p27 hu p28)
   let p30:=fun hu=>k181 hu p29
   let p31:=nn (fun hu=>k17 p23 p30 hu)
   let p32:=fun hu=>k295 hu
   let p33:=fun hu=>k289 hu p32 p27 p30
   let p34:=fun hu=>k198 p3 hu
   let p35:=nn (fun hu=>k30 p33 p34 hu)
   k176 p31 p35
  have k319:c 16 = 2 → c 26 ≠ 1 → c 28 ≠ 1 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k176 a0 hu
   let p1:=nn (fun hu=>k30 hu a1 p0)
   let p2:=fun hu=>k159 hu p1
   let p3:=fun hu=>k295 hu
   let p4:=nn (fun hu=>k14 p2 hu p3)
   let p5:=fun hu=>k127 hu p4
   let p6:=nn (fun hu=>k9 a3 p5 hu)
   let p7:=fun hu=>k19 hu a0
   let p8:=nn (fun hu=>k289 p1 p3 hu p7)
   let p9:=fun hu=>k220 hu p8
   let p10:=nn (fun hu=>k33 p9 a2 hu)
   k133 p6 p10
  have k320:c 13 = 1 → c 4 ≠ 0 → c 28 ≠ 1 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k9 a3 p0 hu)
   let p2:=fun hu=>k133 p1 hu
   let p3:=nn (fun hu=>k33 hu a2 p2)
   let p4:=fun hu=>k226 p3 hu
   let p5:=fun hu=>k317 hu
   let p6:=nn (fun hu=>k53 p4 hu p5)
   let p7:=fun hu=>k95 hu p6
   let p8:=fun hu=>k220 p3 hu
   let p9:=fun hu=>k162 a0 hu
   let p10:=nn (fun hu=>k36 p8 p9 hu)
   let p11:=fun hu=>k90 hu p10
   k5 a1 p7 p11
  have k321:c 4 = 2 → c 30 ≠ 0 → c 16 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k93 a0 hu
   let p1:=nn (fun hu=>k51 hu a3 p0)
   let p2:=fun hu=>k183 hu p1
   let p3:=fun hu=>k90 a0 hu
   let p4:=nn (fun hu=>k36 a1 hu p3)
   let p5:=fun hu=>k181 hu p4
   k17 p2 p5 a2
  have k322:c 4 ≠ 0 → c 16 ≠ 2 → c 28 ≠ 1 → c 44 ≠ 1 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k320 hu a0 a2 a4
   let p1:=fun hu=>k295 hu
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k161 p2 hu
   let p4:=fun hu=>k321 hu p3 a1 a3
   let p5:=nn (fun hu=>k5 a0 hu p4)
   let p6:=fun hu=>k95 p5 hu
   let p7:=fun hu=>k317 hu
   let p8:=nn (fun hu=>k53 hu p6 p7)
   let p9:=fun hu=>k226 hu p8
   let p10:=fun hu=>k89 p5 hu
   let p11:=nn (fun hu=>k36 p3 p10 hu)
   let p12:=fun hu=>k222 hu p11
   k33 p9 a2 p12
  have k323:c 4 = 0 → c 15 ≠ 0 → c 0 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k94 a0 hu
   let p1:=fun hu=>k317 hu
   let p2:=nn (fun hu=>k53 p0 hu p1)
   let p3:=fun hu=>k172 hu p2
   let p4:=fun hu=>k54 hu a0
   let p5:=nn (fun hu=>k2 p4 a2 hu)
   let p6:=fun hu=>k62 p5 hu
   k16 a1 p3 p6
  have k324:c 14 ≠ 2 → c 45 ≠ 2 → c 15 ≠ 0 → c 44 ≠ 1 → c 27 ≠ 1 → c 0 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k323 hu a2 a5
   let p1:=fun hu=>k66 a6 hu
   let p2:=nn (fun hu=>k15 hu p1 a0)
   let p3:=fun hu=>k166 p2 hu
   let p4:=nn (fun hu=>k52 p3 hu a1)
   let p5:=fun hu=>k163 p2 hu
   let p6:=nn (fun hu=>k318 hu p4 p5 a0 a2 a3 a5)
   let p7:=fun hu=>k224 hu p6
   let p8:=fun hu=>k64 a6 hu
   let p9:=fun hu=>k276 hu
   let p10:=nn (fun hu=>k7 hu p8 p9)
   let p11:=fun hu=>k113 p10 hu
   let p12:=nn (fun hu=>k322 p0 hu p7 a3 p11)
   let p13:=nn (fun hu=>k319 p12 hu p7 p11)
   let p14:=fun hu=>k198 hu p13
   let p15:=fun hu=>k278 hu
   let p16:=nn (fun hu=>k23 hu p14 p15)
   let p17:=fun hu=>k195 p16 hu
   let p18:=fun hu=>k218 hu p4
   let p19:=fun hu=>k179 p12 hu
   let p20:=nn (fun hu=>k32 hu a4 p19)
   let p21:=fun hu=>k83 hu p20
   let p22:=fun hu=>k81 hu p13
   let p23:=nn (fun hu=>k4 p21 p22 hu)
   let p24:=fun hu=>k79 p23 hu
   k28 p17 p18 p24
  have k325:c 45 ≠ 2 → c 15 ≠ 0 → c 44 ≠ 1 → c 27 ≠ 1 → c 19 ≠ 1 → c 0 ≠ 1 → c 1 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k323 hu a1 a5
   let p1:=fun hu=>k64 a6 hu
   let p2:=fun hu=>k276 hu
   let p3:=nn (fun hu=>k7 hu p1 p2)
   let p4:=fun hu=>k113 p3 hu
   let p5:=nn (fun hu=>k324 hu a0 a1 a2 a3 a5 a6)
   let p6:=fun hu=>k130 hu p5
   let p7:=nn (fun hu=>k9 p4 hu p6)
   let p8:=fun hu=>k132 p7 hu
   let p9:=nn (fun hu=>k322 p0 hu p8 a2 p4)
   let p10:=fun hu=>k179 p9 hu
   let p11:=nn (fun hu=>k32 hu a3 p10)
   let p12:=fun hu=>k83 hu p11
   let p13:=nn (fun hu=>k319 p9 hu p8 p4)
   let p14:=fun hu=>k81 hu p13
   let p15:=nn (fun hu=>k4 p12 p14 hu)
   let p16:=fun hu=>k76 p15 hu
   let p17:=nn (fun hu=>k22 hu a4 p16)
   let p18:=fun hu=>k192 p17 hu
   let p19:=fun hu=>k198 hu p13
   let p20:=fun hu=>k278 hu
   let p21:=nn (fun hu=>k23 hu p19 p20)
   let p22:=fun hu=>k195 p21 hu
   let p23:=fun hu=>k79 p15 hu
   let p24:=nn (fun hu=>k28 p22 hu p23)
   let p25:=fun hu=>k218 p24 hu
   k52 p18 p25 a0
  have k326:c 28 ≠ 1 → c 37 ≠ 0 → c 25 ≠ 2 → c 4 ≠ 0 → c 44 ≠ 1 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k322 a3 hu a0 a4 a5)
   let p1:=nn (fun hu=>k319 p0 hu a0 a5)
   let p2:=fun hu=>k198 hu p1
   let p3:=fun hu=>k278 hu
   let p4:=nn (fun hu=>k23 hu p2 p3)
   let p5:=fun hu=>k195 p4 hu
   let p6:=nn (fun hu=>k28 p5 hu a2)
   let p7:=fun hu=>k215 p6 hu
   let p8:=nn (fun hu=>k43 a1 p7 hu)
   let p9:=fun hu=>k225 hu p8
   let p10:=nn (fun hu=>k33 hu a0 p9)
   let p11:=fun hu=>k226 p10 hu
   let p12:=fun hu=>k200 p4 hu
   let p13:=fun hu=>k250 p8 hu
   let p14:=nn (fun hu=>k50 p12 hu p13)
   let p15:=fun hu=>k256 p14 hu
   let p16:=fun hu=>k317 hu
   k53 p11 p15 p16
  have k327:c 5 = 1 → c 12 ≠ 2 → c 1 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k66 a2 hu
   let p1:=fun hu=>k98 a0 hu
   let p2:=nn (fun hu=>k13 hu p1 a1)
   let p3:=fun hu=>k153 p2 hu
   let p4:=fun hu=>k111 a0 hu
   let p5:=fun hu=>k105 a0 hu
   let p6:=fun hu=>k100 a0 hu
   let p7:=fun hu=>k58 hu a0
   let p8:=nn (fun hu=>k325 hu p3 p4 p5 p6 p7 a2)
   let p9:=fun hu=>k168 hu p8
   let p10:=nn (fun hu=>k15 hu p0 p9)
   let p11:=fun hu=>k163 p10 hu
   let p12:=fun hu=>k219 hu p8
   let p13:=fun hu=>k323 hu p3 p7
   let p14:=fun hu=>k64 a2 hu
   let p15:=fun hu=>k276 hu
   let p16:=nn (fun hu=>k7 hu p14 p15)
   let p17:=fun hu=>k113 p16 hu
   let p18:=nn (fun hu=>k326 hu p11 p12 p13 p4 p17)
   let p19:=fun hu=>k227 p18 hu
   let p20:=fun hu=>k317 hu
   let p21:=nn (fun hu=>k53 hu p19 p20)
   let p22:=fun hu=>k255 hu p21
   let p23:=fun hu=>k221 p18 hu
   let p24:=fun hu=>k297 hu p23 a0 p8
   let p25:=fun hu=>k278 hu
   let p26:=nn (fun hu=>k23 p24 hu p25)
   let p27:=fun hu=>k201 p26 hu
   let p28:=fun hu=>k224 p18 hu
   let p29:=nn (fun hu=>k43 p11 p28 hu)
   let p30:=fun hu=>k250 p29 hu
   k50 p22 p27 p30
  have k328:c 16 = 2 → c 26 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=nn (fun hu=>k36 hu a2 p0)
   let p2:=fun hu=>k161 hu p1
   let p3:=fun hu=>k176 a0 hu
   let p4:=nn (fun hu=>k30 a1 hu p3)
   let p5:=fun hu=>k160 hu p4
   let p6:=fun hu=>k295 hu
   k14 p2 p5 p6
  have k329:c 28 = 1 → c 5 = 2 → c 1 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k227 a0 hu
   let p1:=fun hu=>k313 a1 hu
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k94 hu p2
   let p4:=fun hu=>k255 hu p2
   let p5:=fun hu=>k66 a2 hu
   let p6:=fun hu=>k64 a2 hu
   let p7:=fun hu=>k276 hu
   let p8:=nn (fun hu=>k7 hu p6 p7)
   let p9:=fun hu=>k113 p8 hu
   let p10:=fun hu=>k224 a0 hu
   let p11:=fun hu=>k34 a0 hu
   let p12:=fun hu=>k303 hu p9 p10 p11
   let p13:=nn (fun hu=>k15 hu p5 p12)
   let p14:=fun hu=>k163 p13 hu
   let p15:=nn (fun hu=>k43 p14 p10 hu)
   let p16:=fun hu=>k250 p15 hu
   let p17:=nn (fun hu=>k50 p4 hu p16)
   let p18:=fun hu=>k201 hu p17
   let p19:=fun hu=>k278 hu
   let p20:=nn (fun hu=>k23 hu p18 p19)
   let p21:=fun hu=>k195 p20 hu
   let p22:=fun hu=>k216 hu p15
   let p23:=nn (fun hu=>k28 p21 hu p22)
   let p24:=fun hu=>k78 hu p23
   let p25:=fun hu=>k197 p20 hu
   let p26:=fun hu=>k106 a1 hu
   let p27:=fun hu=>k300 hu p24 p25 p26
   let p28:=fun hu=>k221 a0 hu
   let p29:=fun hu=>k328 hu p25 p28
   let p30:=nn (fun hu=>k17 hu p27 p29)
   let p31:=fun hu=>k183 p30 hu
   let p32:=fun hu=>k112 a1 hu
   let p33:=nn (fun hu=>k51 p31 hu p32)
   let p34:=fun hu=>k92 hu p33
   let p35:=fun hu=>k180 p30 hu
   let p36:=nn (fun hu=>k36 p35 p28 hu)
   let p37:=fun hu=>k90 hu p36
   k5 p3 p34 p37
  have k330:c 30 = 2 → c 16 ≠ 2 → c 20 = 0 → c 28 ≠ 1 → c 45 ≠ 0 → c 44 ≠ 2 → c 27 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k33 hu a3 p0)
   let p2:=fun hu=>k226 p1 hu
   let p3:=fun hu=>k311 a2 hu
   let p4:=nn (fun hu=>k53 p2 hu p3)
   let p5:=fun hu=>k95 hu p4
   let p6:=fun hu=>k90 hu a0
   let p7:=nn (fun hu=>k5 hu p5 p6)
   let p8:=fun hu=>k91 p7 hu
   let p9:=nn (fun hu=>k51 p8 hu a5)
   let p10:=fun hu=>k184 hu p9
   let p11:=nn (fun hu=>k17 hu p10 a1)
   let p12:=fun hu=>k177 p11 hu
   let p13:=nn (fun hu=>k32 p12 hu a6)
   let p14:=fun hu=>k84 hu p13
   let p15:=fun hu=>k195 a2 hu
   let p16:=fun hu=>k223 p1 hu
   let p17:=fun hu=>k200 a2 hu
   let p18:=fun hu=>k256 hu p4
   let p19:=nn (fun hu=>k50 p17 p18 hu)
   let p20:=fun hu=>k250 hu p19
   let p21:=nn (fun hu=>k43 p16 hu p20)
   let p22:=fun hu=>k215 hu p21
   let p23:=nn (fun hu=>k28 p15 p22 hu)
   let p24:=fun hu=>k79 hu p23
   let p25:=nn (fun hu=>k4 hu p14 p24)
   let p26:=fun hu=>k219 p23 hu
   let p27:=nn (fun hu=>k52 a4 hu p26)
   let p28:=fun hu=>k193 hu p27
   let p29:=nn (fun hu=>k22 hu p28 a7)
   k74 p25 p29
  have k331:c 30 = 0 → c 28 ≠ 1 → c 8 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k161 hu a0
   let p1:=fun hu=>k88 hu a0
   let p2:=fun hu=>k320 hu p1 a1 a2
   let p3:=fun hu=>k295 hu
   k14 p0 p2 p3
  have k332:c 30 ≠ 1 → c 20 = 0 → c 30 ≠ 0 → c 28 ≠ 1 → c 45 ≠ 0 → c 44 ≠ 2 → c 27 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k36 a2 a0 hu)
   let p1:=fun hu=>k182 hu p0
   k330 p0 p1 a1 a3 a4 a5 a6 a7
  have k333:c 25 = 2 → c 2 ≠ 1 → c 45 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k79 hu a0
   let p1:=nn (fun hu=>k4 hu a1 p0)
   let p2:=fun hu=>k74 p1 hu
   let p3:=fun hu=>k219 a0 hu
   let p4:=nn (fun hu=>k52 a2 hu p3)
   let p5:=fun hu=>k193 hu p4
   k22 p2 p5 a3
  have k334:c 37 = 2 → c 42 ≠ 0 → c 28 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k225 hu a0
   let p1:=nn (fun hu=>k33 hu a2 p0)
   let p2:=fun hu=>k226 p1 hu
   let p3:=fun hu=>k250 a0 hu
   let p4:=nn (fun hu=>k50 a1 hu p3)
   let p5:=fun hu=>k256 p4 hu
   let p6:=fun hu=>k317 hu
   k53 p2 p5 p6
  have k335:c 2 = 1 → c 16 ≠ 1 → c 28 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k81 a0 hu
   let p1:=fun hu=>k319 hu p0 a2 a4
   let p2:=nn (fun hu=>k17 hu a1 p1)
   let p3:=fun hu=>k84 a0 hu
   let p4:=nn (fun hu=>k32 hu p3 a3)
   k177 p2 p4
  have k336:c 20 = 0 → c 5 = 2 → c 1 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=fun hu=>k329 hu a1 a2
   let p2:=fun hu=>k64 a2 hu
   let p3:=fun hu=>k276 hu
   let p4:=nn (fun hu=>k7 hu p2 p3)
   let p5:=fun hu=>k113 p4 hu
   let p6:=fun hu=>k331 hu p1 p5
   let p7:=fun hu=>k72 a2 hu
   let p8:=fun hu=>k109 a1 hu
   let p9:=nn (fun hu=>k35 hu p7 p8)
   let p10:=fun hu=>k229 p9 hu
   let p11:=fun hu=>k112 a1 hu
   let p12:=fun hu=>k106 a1 hu
   let p13:=fun hu=>k101 a1 hu
   let p14:=nn (fun hu=>k332 hu a0 p6 p1 p10 p11 p12 p13)
   let p15:=fun hu=>k181 hu p14
   let p16:=fun hu=>k335 hu p15 p1 p12 p5
   let p17:=fun hu=>k333 hu p16 p10 p13
   let p18:=nn (fun hu=>k28 p0 hu p17)
   let p19:=fun hu=>k215 p18 hu
   let p20:=fun hu=>k200 a0 hu
   let p21:=fun hu=>k334 hu p20 p1
   let p22:=nn (fun hu=>k43 hu p19 p21)
   let p23:=fun hu=>k163 hu p22
   let p24:=fun hu=>k66 a2 hu
   let p25:=fun hu=>k218 p18 hu
   let p26:=nn (fun hu=>k52 p10 p25 hu)
   let p27:=fun hu=>k168 hu p26
   k15 p23 p24 p27
  have k337:c 26 = 0 → c 28 ≠ 1 → c 44 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k159 hu a0
   let p1:=fun hu=>k295 hu
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=nn (fun hu=>k320 p2 hu a1 a3)
   let p4:=fun hu=>k174 hu a0
   let p5:=fun hu=>k31 a0 hu
   let p6:=fun hu=>k319 hu p5 a1 a3
   let p7:=nn (fun hu=>k17 p4 hu p6)
   let p8:=fun hu=>k184 p7 hu
   let p9:=nn (fun hu=>k51 hu p8 a2)
   k91 p3 p9
  have k338:c 44 ≠ 1 → c 16 ≠ 2 → c 28 ≠ 1 → c 44 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k51 hu a0 a3)
   let p1:=fun hu=>k91 hu p0
   k322 p1 a1 a2 a0 a4
  have k339:c 5 = 2 → c 1 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k336 hu a0 a1
   let p1:=fun hu=>k278 hu
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k329 hu a0 a1
   let p4:=fun hu=>k112 a0 hu
   let p5:=fun hu=>k64 a1 hu
   let p6:=fun hu=>k276 hu
   let p7:=nn (fun hu=>k7 hu p5 p6)
   let p8:=fun hu=>k113 p7 hu
   let p9:=fun hu=>k337 hu p3 p4 p8
   let p10:=fun hu=>k198 p2 hu
   let p11:=fun hu=>k319 hu p10 p3 p8
   let p12:=nn (fun hu=>k338 hu p11 p3 p4 p8)
   let p13:=fun hu=>k184 hu p12
   let p14:=fun hu=>k106 a0 hu
   let p15:=fun hu=>k335 hu p13 p3 p14 p8
   let p16:=nn (fun hu=>k291 p2 p9 p15 hu)
   let p17:=fun hu=>k72 a1 hu
   let p18:=fun hu=>k109 a0 hu
   let p19:=nn (fun hu=>k35 hu p17 p18)
   let p20:=fun hu=>k229 p19 hu
   let p21:=fun hu=>k101 a0 hu
   k333 p16 p15 p20 p21
  have k340:c 5 = 1 → c 1 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k64 a1 hu
   let p1:=fun hu=>k276 hu
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k115 p2 hu
   let p4:=nn (fun hu=>k327 a0 hu a1)
   let p5:=fun hu=>k158 p4 hu
   let p6:=nn (fun hu=>k40 p3 hu p5)
   let p7:=fun hu=>k242 p6 hu
   let p8:=fun hu=>k279 hu
   let p9:=nn (fun hu=>k42 hu p7 p8)
   let p10:=fun hu=>k246 p9 hu
   let p11:=fun hu=>k66 a1 hu
   let p12:=fun hu=>k169 hu p9
   let p13:=fun hu=>k111 a0 hu
   let p14:=fun hu=>k105 a0 hu
   let p15:=fun hu=>k100 a0 hu
   let p16:=fun hu=>k58 hu a0
   let p17:=nn (fun hu=>k325 hu p12 p13 p14 p15 p16 a1)
   let p18:=fun hu=>k168 hu p17
   let p19:=nn (fun hu=>k15 hu p11 p18)
   let p20:=fun hu=>k163 p19 hu
   let p21:=fun hu=>k219 hu p17
   let p22:=fun hu=>k323 hu p12 p16
   let p23:=fun hu=>k113 p2 hu
   let p24:=nn (fun hu=>k326 hu p20 p21 p22 p13 p23)
   let p25:=fun hu=>k221 p24 hu
   let p26:=fun hu=>k297 hu p25 a0 p17
   let p27:=fun hu=>k278 hu
   let p28:=nn (fun hu=>k23 p26 hu p27)
   let p29:=fun hu=>k201 p28 hu
   let p30:=fun hu=>k224 p24 hu
   let p31:=nn (fun hu=>k43 p20 p30 hu)
   let p32:=fun hu=>k250 p31 hu
   k50 p10 p29 p32
  have k341:c 1 = 1 → False :=fun a0=>
   let p0:=fun hu=>k340 hu a0
   let p1:=fun hu=>k339 hu a0
   let p2:=nn (fun hu=>k6 hu p0 p1)
   let p3:=fun hu=>k102 p2 hu
   let p4:=nn (fun hu=>k314 a0 p3 hu)
   let p5:=fun hu=>k242 p4 hu
   let p6:=fun hu=>k279 hu
   let p7:=nn (fun hu=>k42 hu p5 p6)
   let p8:=fun hu=>k169 hu p7
   let p9:=fun hu=>k97 p2 hu
   let p10:=fun hu=>k157 hu p4
   let p11:=nn (fun hu=>k13 p9 p10 hu)
   let p12:=fun hu=>k155 p11 hu
   let p13:=nn (fun hu=>k16 p8 hu p12)
   let p14:=fun hu=>k61 hu p13
   let p15:=fun hu=>k323 hu p8 p14
   let p16:=fun hu=>k110 p2 hu
   let p17:=fun hu=>k57 hu p2
   let p18:=nn (fun hu=>k2 p17 p14 hu)
   let p19:=fun hu=>k56 p18 hu
   let p20:=nn (fun hu=>k5 p15 hu p19)
   let p21:=fun hu=>k92 p20 hu
   let p22:=nn (fun hu=>k51 p16 p21 hu)
   let p23:=fun hu=>k185 hu p22
   let p24:=fun hu=>k64 a0 hu
   let p25:=fun hu=>k276 hu
   let p26:=nn (fun hu=>k7 hu p24 p25)
   let p27:=fun hu=>k113 p26 hu
   let p28:=nn (fun hu=>k322 p15 p23 hu p21 p27)
   let p29:=fun hu=>k224 p28 hu
   let p30:=fun hu=>k34 p28 hu
   let p31:=fun hu=>k303 hu p27 p29 p30
   let p32:=fun hu=>k305 hu p1 p31 p7 p12
   let p33:=fun hu=>k107 p2 hu
   let p34:=fun hu=>k72 a0 hu
   let p35:=nn (fun hu=>k35 p33 p34 hu)
   let p36:=fun hu=>k231 p35 hu
   let p37:=nn (fun hu=>k52 p32 hu p36)
   let p38:=fun hu=>k66 a0 hu
   let p39:=nn (fun hu=>k15 hu p38 p31)
   let p40:=fun hu=>k163 p39 hu
   k318 p29 p37 p40 p31 p8 p21 p14
  have k342:c 20 = 1 → c 25 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k196 a0 hu
   let p1:=nn (fun hu=>k28 hu p0 a1)
   let p2:=fun hu=>k214 p1 hu
   let p3:=fun hu=>k224 a2 hu
   let p4:=nn (fun hu=>k43 p2 p3 hu)
   let p5:=fun hu=>k227 a2 hu
   let p6:=fun hu=>k317 hu
   let p7:=nn (fun hu=>k53 hu p5 p6)
   let p8:=fun hu=>k255 hu p7
   let p9:=fun hu=>k201 a0 hu
   let p10:=nn (fun hu=>k50 p8 p9 hu)
   k250 p4 p10
  have k343:c 5 = 0 → c 36 = 0 → c 44 ≠ 1 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k57 hu a0
   let p1:=fun hu=>k110 a0 hu
   let p2:=nn (fun hu=>k51 p1 a2 hu)
   let p3:=fun hu=>k93 hu p2
   let p4:=nn (fun hu=>k5 a3 hu p3)
   let p5:=fun hu=>k55 hu p4
   let p6:=fun hu=>k341 hu
   let p7:=fun hu=>k102 a0 hu
   let p8:=fun hu=>k290 hu p6 p7
   let p9:=fun hu=>k97 a0 hu
   let p10:=nn (fun hu=>k292 a1 p8 p9 hu)
   let p11:=fun hu=>k62 hu p10
   k2 p0 p5 p11
  have k344:c 36 = 0 → c 45 ≠ 1 → c 20 = 0 → c 44 ≠ 1 → c 28 = 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k341 hu
   let p1:=fun hu=>k221 a4 hu
   let p2:=fun hu=>k227 a4 hu
   let p3:=fun hu=>k311 a2 hu
   let p4:=nn (fun hu=>k53 hu p2 p3)
   let p5:=fun hu=>k94 hu p4
   let p6:=fun hu=>k343 hu a0 a3 p5
   let p7:=nn (fun hu=>k6 p6 hu a5)
   let p8:=fun hu=>k297 a2 p1 p7 hu
   let p9:=nn (fun hu=>k52 hu a1 p8)
   let p10:=fun hu=>k229 hu p9
   let p11:=fun hu=>k108 p7 hu
   let p12:=nn (fun hu=>k35 p10 p11 hu)
   let p13:=fun hu=>k73 hu p12
   let p14:=nn (fun hu=>k3 hu p0 p13)
   let p15:=fun hu=>k68 p14 hu
   let p16:=fun hu=>k103 p7 hu
   let p17:=nn (fun hu=>k25 p15 p16 hu)
   let p18:=fun hu=>k241 hu a0
   let p19:=fun hu=>k290 hu p0 p15
   let p20:=nn (fun hu=>k40 p18 p19 hu)
   k207 p17 p20
  have k345:c 5 = 1 → c 12 ≠ 2 → c 34 ≠ 1 → c 45 ≠ 1 → c 20 = 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k340 a0 hu
   let p1:=fun hu=>k297 a4 a5 a0 hu
   let p2:=nn (fun hu=>k52 hu a3 p1)
   let p3:=fun hu=>k229 hu p2
   let p4:=fun hu=>k108 a0 hu
   let p5:=nn (fun hu=>k35 p3 p4 hu)
   let p6:=fun hu=>k73 hu p5
   let p7:=nn (fun hu=>k3 hu p0 p6)
   let p8:=fun hu=>k103 a0 hu
   let p9:=fun hu=>k98 a0 hu
   let p10:=nn (fun hu=>k13 hu p9 a1)
   let p11:=fun hu=>k156 p10 hu
   let p12:=nn (fun hu=>k40 p11 a2 hu)
   let p13:=fun hu=>k207 hu p12
   let p14:=nn (fun hu=>k25 hu p8 p13)
   k68 p7 p14
  have k346:c 20 = 0 → c 44 ≠ 1 → c 14 ≠ 2 → c 28 = 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k227 a3 hu
   let p1:=fun hu=>k311 a0 hu
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k94 hu p2
   let p4:=fun hu=>k171 hu p2
   let p5:=fun hu=>k224 a3 hu
   let p6:=fun hu=>k195 a0 hu
   let p7:=fun hu=>k306 hu a2 p5 p6
   let p8:=fun hu=>k344 hu p7 a0 a1 a3 a4
   let p9:=fun hu=>k279 hu
   let p10:=nn (fun hu=>k42 p8 hu p9)
   let p11:=fun hu=>k170 hu p10
   let p12:=nn (fun hu=>k16 p4 p11 hu)
   let p13:=fun hu=>k155 hu p12
   let p14:=fun hu=>k242 hu p10
   let p15:=fun hu=>k221 a3 hu
   let p16:=fun hu=>k345 hu p13 p14 p7 a0 p15
   let p17:=nn (fun hu=>k6 hu p16 a4)
   let p18:=fun hu=>k57 hu p17
   let p19:=fun hu=>k62 hu p12
   let p20:=nn (fun hu=>k2 p18 hu p19)
   let p21:=fun hu=>k55 p20 hu
   let p22:=fun hu=>k110 p17 hu
   let p23:=nn (fun hu=>k51 p22 a1 hu)
   let p24:=fun hu=>k93 hu p23
   k5 p3 p21 p24
  have k347:c 5 = 0 → c 44 ≠ 1 → c 46 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k57 hu a0
   let p1:=fun hu=>k94 hu a2
   let p2:=fun hu=>k110 a0 hu
   let p3:=nn (fun hu=>k51 p2 a1 hu)
   let p4:=fun hu=>k93 hu p3
   let p5:=nn (fun hu=>k5 p1 hu p4)
   let p6:=fun hu=>k55 hu p5
   let p7:=fun hu=>k171 hu a2
   let p8:=fun hu=>k343 a0 hu a1 p1
   let p9:=fun hu=>k279 hu
   let p10:=nn (fun hu=>k42 p8 hu p9)
   let p11:=fun hu=>k170 hu p10
   let p12:=nn (fun hu=>k16 p7 p11 hu)
   let p13:=fun hu=>k62 hu p12
   k2 p0 p6 p13
  have k348:c 44 ≠ 1 → c 14 ≠ 2 → c 28 = 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k227 a2 hu
   let p1:=fun hu=>k317 hu
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k341 hu
   let p5:=fun hu=>k224 a2 hu
   let p6:=fun hu=>k346 hu a0 a1 a2 a3
   let p7:=fun hu=>k278 hu
   let p8:=nn (fun hu=>k23 p6 hu p7)
   let p9:=nn (fun hu=>k342 p8 hu a2)
   let p10:=fun hu=>k29 hu p9
   let p11:=fun hu=>k306 hu a1 p5 p10
   let p12:=fun hu=>k219 p9 hu
   let p13:=nn (fun hu=>k52 hu p11 p12)
   let p14:=fun hu=>k229 hu p13
   let p15:=fun hu=>k347 hu a0 p2
   let p16:=nn (fun hu=>k6 p15 hu a3)
   let p17:=fun hu=>k108 p16 hu
   let p18:=nn (fun hu=>k35 p14 p17 hu)
   let p19:=fun hu=>k73 hu p18
   let p20:=nn (fun hu=>k3 hu p4 p19)
   let p21:=fun hu=>k68 p20 hu
   let p22:=fun hu=>k290 hu p4 p21
   let p23:=fun hu=>k103 p16 hu
   let p24:=nn (fun hu=>k25 p21 p23 hu)
   let p25:=fun hu=>k207 p24 hu
   let p26:=nn (fun hu=>k40 hu p22 p25)
   let p27:=fun hu=>k241 p26 hu
   let p28:=fun hu=>k279 hu
   let p29:=nn (fun hu=>k42 p27 hu p28)
   let p30:=fun hu=>k170 hu p29
   let p31:=fun hu=>k156 hu p26
   let p32:=fun hu=>k98 p16 hu
   let p33:=nn (fun hu=>k13 p31 p32 hu)
   let p34:=fun hu=>k155 p33 hu
   k16 p3 p30 p34
  have k349:c 44 = 1 → c 28 = 1 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k221 a1 hu
   let p1:=fun hu=>k227 a1 hu
   let p2:=fun hu=>k317 hu
   let p3:=nn (fun hu=>k53 hu p1 p2)
   let p4:=fun hu=>k94 hu p3
   let p5:=fun hu=>k92 hu a0
   let p6:=nn (fun hu=>k5 p4 p5 hu)
   let p7:=fun hu=>k90 p6 hu
   let p8:=nn (fun hu=>k36 hu p0 p7)
   let p9:=fun hu=>k180 hu p8
   let p10:=fun hu=>k184 hu a0
   let p11:=nn (fun hu=>k17 p9 p10 hu)
   let p12:=nn (fun hu=>k328 p11 hu p0)
   let p13:=fun hu=>k197 hu p12
   let p14:=fun hu=>k278 hu
   let p15:=nn (fun hu=>k23 p13 hu p14)
   let p16:=fun hu=>k80 hu p12
   let p17:=fun hu=>k111 hu a0
   let p18:=nn (fun hu=>k6 hu p17 a2)
   let p19:=fun hu=>k104 p18 hu
   let p20:=fun hu=>k179 p11 hu
   let p21:=nn (fun hu=>k32 p19 hu p20)
   let p22:=fun hu=>k84 hu p21
   let p23:=nn (fun hu=>k4 p16 p22 hu)
   let p24:=fun hu=>k79 p23 hu
   k342 p15 p24 a1
  have k350:c 28 = 1 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k227 a0 hu
   let p1:=fun hu=>k317 hu
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k341 hu
   let p5:=fun hu=>k349 hu a0 a1
   let p6:=nn (fun hu=>k348 p5 hu a0 a1)
   let p7:=fun hu=>k67 hu p6
   let p8:=nn (fun hu=>k3 hu p4 p7)
   let p9:=fun hu=>k68 p8 hu
   let p10:=fun hu=>k290 hu p4 p9
   let p11:=fun hu=>k347 hu p5 p2
   let p12:=nn (fun hu=>k6 p11 hu a1)
   let p13:=fun hu=>k103 p12 hu
   let p14:=nn (fun hu=>k25 p9 p13 hu)
   let p15:=fun hu=>k207 p14 hu
   let p16:=nn (fun hu=>k40 hu p10 p15)
   let p17:=fun hu=>k241 p16 hu
   let p18:=fun hu=>k279 hu
   let p19:=nn (fun hu=>k42 p17 hu p18)
   let p20:=fun hu=>k170 hu p19
   let p21:=fun hu=>k156 hu p16
   let p22:=fun hu=>k98 p12 hu
   let p23:=nn (fun hu=>k13 p21 p22 hu)
   let p24:=fun hu=>k155 p23 hu
   k16 p3 p20 p24
  have k351:c 14 = 2 → c 5 = 1 → c 28 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k340 a1 hu
   let p1:=fun hu=>k67 hu a0
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k63 p2 hu
   let p4:=fun hu=>k276 hu
   let p5:=nn (fun hu=>k7 p3 hu p4)
   let p6:=fun hu=>k114 p5 hu
   let p7:=fun hu=>k130 hu a0
   let p8:=nn (fun hu=>k9 hu p6 p7)
   let p9:=fun hu=>k126 p8 hu
   let p10:=fun hu=>k295 hu
   let p11:=nn (fun hu=>k14 p9 hu p10)
   let p12:=fun hu=>k162 p11 hu
   let p13:=fun hu=>k131 p8 hu
   let p14:=nn (fun hu=>k33 p13 a2 hu)
   let p15:=fun hu=>k222 p14 hu
   let p16:=nn (fun hu=>k36 hu p12 p15)
   let p17:=fun hu=>k88 hu p16
   let p18:=fun hu=>k68 p2 hu
   let p19:=fun hu=>k290 hu p0 p18
   let p20:=fun hu=>k103 a1 hu
   let p21:=nn (fun hu=>k25 p18 p20 hu)
   let p22:=fun hu=>k207 p21 hu
   let p23:=nn (fun hu=>k40 hu p19 p22)
   let p24:=fun hu=>k241 p23 hu
   let p25:=fun hu=>k279 hu
   let p26:=nn (fun hu=>k42 p24 hu p25)
   let p27:=fun hu=>k170 hu p26
   let p28:=fun hu=>k156 hu p23
   let p29:=fun hu=>k98 a1 hu
   let p30:=nn (fun hu=>k13 p28 p29 hu)
   let p31:=fun hu=>k155 p30 hu
   let p32:=nn (fun hu=>k16 hu p27 p31)
   let p33:=fun hu=>k171 p32 hu
   let p34:=fun hu=>k312 a0 hu
   let p35:=nn (fun hu=>k53 p33 hu p34)
   let p36:=fun hu=>k95 hu p35
   let p37:=fun hu=>k60 hu p32
   let p38:=fun hu=>k58 hu a1
   let p39:=nn (fun hu=>k2 p37 p38 hu)
   let p40:=fun hu=>k56 p39 hu
   k5 p17 p36 p40
  have k352:c 37 = 2 → c 25 ≠ 0 → c 28 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k334 a0 hu a2)
   let p1:=fun hu=>k200 hu p0
   let p2:=fun hu=>k216 hu a0
   let p3:=nn (fun hu=>k28 a1 hu p2)
   let p4:=fun hu=>k196 hu p3
   let p5:=fun hu=>k278 hu
   k23 p1 p4 p5
  have k353:c 15 = 0 → c 34 ≠ 1 → c 5 = 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k340 a2 hu
   let p1:=fun hu=>k153 hu a0
   let p2:=nn (fun hu=>k283 a2 p1 a1 hu)
   let p3:=fun hu=>k73 hu p2
   let p4:=nn (fun hu=>k3 hu p0 p3)
   let p5:=fun hu=>k63 p4 hu
   let p6:=fun hu=>k276 hu
   let p7:=nn (fun hu=>k7 p5 hu p6)
   let p8:=fun hu=>k114 p7 hu
   let p9:=fun hu=>k65 p4 hu
   let p10:=fun hu=>k351 hu a2 a3
   let p11:=nn (fun hu=>k15 p9 hu p10)
   let p12:=fun hu=>k164 p11 hu
   let p13:=fun hu=>k167 p11 hu
   let p14:=fun hu=>k231 p2 hu
   let p15:=nn (fun hu=>k52 hu p13 p14)
   let p16:=fun hu=>k217 hu p15
   let p17:=fun hu=>k352 hu p16 a3
   let p18:=nn (fun hu=>k43 hu p12 p17)
   let p19:=fun hu=>k223 hu p18
   let p20:=nn (fun hu=>k33 p19 a3 hu)
   let p21:=fun hu=>k133 hu p20
   let p22:=nn (fun hu=>k9 hu p8 p21)
   let p23:=fun hu=>k126 p22 hu
   let p24:=fun hu=>k171 a0 hu
   let p25:=fun hu=>k317 hu
   let p26:=nn (fun hu=>k53 p24 hu p25)
   let p27:=fun hu=>k95 hu p26
   let p28:=fun hu=>k60 hu a0
   let p29:=fun hu=>k58 hu a2
   let p30:=nn (fun hu=>k2 p28 p29 hu)
   let p31:=fun hu=>k56 p30 hu
   let p32:=nn (fun hu=>k5 hu p27 p31)
   let p33:=fun hu=>k88 p32 hu
   let p34:=fun hu=>k222 p20 hu
   let p35:=nn (fun hu=>k36 p33 hu p34)
   let p36:=fun hu=>k162 hu p35
   let p37:=fun hu=>k295 hu
   k14 p23 p36 p37
  have k354:c 25 ≠ 0 → c 37 ≠ 1 → c 36 = 1 → c 5 = 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k108 a3 hu
   let p1:=fun hu=>k103 a3 hu
   let p2:=fun hu=>k98 a3 hu
   let p3:=fun hu=>k242 hu a2
   let p4:=fun hu=>k353 hu p3 a3 a4
   let p5:=fun hu=>k170 hu a2
   let p6:=nn (fun hu=>k16 p4 p5 hu)
   let p7:=fun hu=>k155 hu p6
   let p8:=nn (fun hu=>k13 hu p2 p7)
   let p9:=fun hu=>k156 p8 hu
   let p10:=nn (fun hu=>k40 p9 p3 hu)
   let p11:=fun hu=>k207 hu p10
   let p12:=nn (fun hu=>k25 hu p1 p11)
   let p13:=fun hu=>k68 hu p12
   let p14:=fun hu=>k340 a3 hu
   let p15:=nn (fun hu=>k3 p13 p14 hu)
   let p16:=fun hu=>k73 p15 hu
   let p17:=nn (fun hu=>k35 hu p0 p16)
   let p18:=fun hu=>k229 p17 hu
   let p19:=fun hu=>k351 hu a3 a4
   let p20:=fun hu=>k306 hu p19 a1 a0
   let p21:=fun hu=>k352 hu a0 a4
   let p22:=nn (fun hu=>k43 hu a1 p21)
   let p23:=fun hu=>k163 hu p22
   let p24:=nn (fun hu=>k15 p23 hu p19)
   let p25:=fun hu=>k129 hu p24
   let p26:=fun hu=>k223 hu p22
   let p27:=nn (fun hu=>k33 p26 a4 hu)
   let p28:=fun hu=>k133 hu p27
   let p29:=nn (fun hu=>k9 hu p25 p28)
   let p30:=fun hu=>k126 p29 hu
   let p31:=fun hu=>k295 hu
   let p32:=nn (fun hu=>k14 p30 hu p31)
   let p33:=fun hu=>k162 p32 hu
   let p34:=fun hu=>k345 a3 p7 p3 p20 hu p33
   let p35:=fun hu=>k278 hu
   let p36:=nn (fun hu=>k23 p34 hu p35)
   let p37:=fun hu=>k196 p36 hu
   let p38:=nn (fun hu=>k28 a0 p37 hu)
   let p39:=fun hu=>k219 p38 hu
   k52 p18 p20 p39
  have k355:c 37 ≠ 1 → c 36 = 1 → c 5 = 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k354 hu a0 a1 a2 a3)
   let p1:=fun hu=>k214 p0 hu
   let p2:=fun hu=>k29 p0 hu
   let p3:=fun hu=>k242 hu a1
   let p4:=fun hu=>k353 hu p3 a2 a3
   let p5:=fun hu=>k58 hu a2
   let p6:=fun hu=>k323 hu p4 p5
   let p7:=fun hu=>k111 a2 hu
   let p8:=nn (fun hu=>k326 a3 p1 p2 p6 p7 hu)
   let p9:=fun hu=>k131 p8 hu
   let p10:=nn (fun hu=>k43 p1 a0 hu)
   let p11:=fun hu=>k225 hu p10
   k33 p9 a3 p11
  have k356:c 36 = 1 → c 5 = 1 → c 28 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k242 hu a0
   let p1:=fun hu=>k353 hu p0 a1 a2
   let p2:=fun hu=>k58 hu a1
   let p3:=fun hu=>k323 hu p1 p2
   let p4:=fun hu=>k111 a1 hu
   let p5:=nn (fun hu=>k355 hu a0 a1 a2)
   let p6:=fun hu=>k164 hu p5
   let p7:=fun hu=>k351 hu a1 a2
   let p8:=nn (fun hu=>k15 hu p6 p7)
   let p9:=fun hu=>k128 hu p8
   let p10:=nn (fun hu=>k322 p3 hu a2 p4 p9)
   let p11:=fun hu=>k19 hu p10
   let p12:=fun hu=>k179 p10 hu
   let p13:=fun hu=>k335 hu p11 a2 p12 p9
   let p14:=fun hu=>k44 hu p5
   let p15:=nn (fun hu=>k326 a2 p14 hu p3 p4 p9)
   let p16:=fun hu=>k79 hu p15
   let p17:=nn (fun hu=>k4 hu p13 p16)
   let p18:=fun hu=>k105 a1 hu
   let p19:=nn (fun hu=>k32 hu p18 p12)
   k83 p17 p19
  have k357:c 37 = 1 → c 5 = 1 → c 28 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k356 hu a1 a2
   let p1:=fun hu=>k279 hu
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k169 hu p2
   let p4:=fun hu=>k58 hu a1
   let p5:=fun hu=>k323 hu p3 p4
   let p6:=fun hu=>k111 a1 hu
   let p7:=fun hu=>k164 hu a0
   let p8:=fun hu=>k351 hu a1 a2
   let p9:=nn (fun hu=>k15 hu p7 p8)
   let p10:=fun hu=>k128 hu p9
   let p11:=nn (fun hu=>k322 p5 hu a2 p6 p10)
   let p12:=fun hu=>k19 hu p11
   let p13:=fun hu=>k179 p11 hu
   let p14:=fun hu=>k335 hu p12 a2 p13 p10
   let p15:=fun hu=>k44 hu a0
   let p16:=nn (fun hu=>k326 a2 p15 hu p5 p6 p10)
   let p17:=fun hu=>k79 hu p16
   let p18:=nn (fun hu=>k4 hu p14 p17)
   let p19:=fun hu=>k105 a1 hu
   let p20:=nn (fun hu=>k32 hu p19 p13)
   k83 p18 p20
  have k358:c 5 = 1 → c 28 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k108 a0 hu
   let p1:=fun hu=>k103 a0 hu
   let p2:=fun hu=>k356 hu a0 a1
   let p3:=fun hu=>k279 hu
   let p4:=nn (fun hu=>k42 hu p2 p3)
   let p5:=fun hu=>k241 hu p4
   let p6:=fun hu=>k357 hu a0 a1
   let p7:=fun hu=>k246 p4 hu
   let p8:=fun hu=>k334 hu p7 a1
   let p9:=nn (fun hu=>k43 hu p6 p8)
   let p10:=fun hu=>k163 hu p9
   let p11:=fun hu=>k351 hu a0 a1
   let p12:=nn (fun hu=>k15 p10 hu p11)
   let p13:=fun hu=>k129 hu p12
   let p14:=fun hu=>k223 hu p9
   let p15:=nn (fun hu=>k33 p14 a1 hu)
   let p16:=fun hu=>k133 hu p15
   let p17:=nn (fun hu=>k9 hu p13 p16)
   let p18:=fun hu=>k113 hu p17
   let p19:=fun hu=>k276 hu
   let p20:=nn (fun hu=>k7 p18 hu p19)
   let p21:=fun hu=>k116 p20 hu
   let p22:=nn (fun hu=>k40 p5 p21 hu)
   let p23:=fun hu=>k207 hu p22
   let p24:=nn (fun hu=>k25 hu p1 p23)
   let p25:=fun hu=>k68 hu p24
   let p26:=fun hu=>k340 a0 hu
   let p27:=nn (fun hu=>k3 p25 p26 hu)
   let p28:=fun hu=>k73 p27 hu
   let p29:=nn (fun hu=>k35 hu p0 p28)
   let p30:=fun hu=>k214 hu p9
   let p31:=fun hu=>k306 hu p11 p6 p30
   let p32:=fun hu=>k158 hu p22
   let p33:=fun hu=>k126 p17 hu
   let p34:=fun hu=>k295 hu
   let p35:=nn (fun hu=>k14 p33 hu p34)
   let p36:=fun hu=>k162 p35 hu
   let p37:=fun hu=>k345 a0 p32 p21 p31 hu p36
   let p38:=fun hu=>k278 hu
   let p39:=nn (fun hu=>k23 p37 hu p38)
   let p40:=fun hu=>k196 p39 hu
   let p41:=nn (fun hu=>k28 p30 p40 hu)
   let p42:=fun hu=>k219 p41 hu
   let p43:=nn (fun hu=>k52 hu p31 p42)
   k229 p29 p43
  have k359:c 16 = 2 → c 2 ≠ 2 → c 30 ≠ 1 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k328 a0 hu a2)
   let p1:=fun hu=>k80 hu p0
   let p2:=fun hu=>k179 a0 hu
   let p3:=nn (fun hu=>k32 a3 hu p2)
   let p4:=fun hu=>k84 hu p3
   k4 p1 p4 a1
  have k360:c 44 ≠ 1 → c 4 ≠ 0 → c 5 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k347 a2 a0 hu
   let p1:=fun hu=>k316 a2 hu
   let p2:=nn (fun hu=>k53 p0 hu p1)
   let p3:=fun hu=>k95 hu p2
   let p4:=fun hu=>k110 a2 hu
   let p5:=nn (fun hu=>k51 p4 a0 hu)
   let p6:=fun hu=>k93 hu p5
   k5 a1 p3 p6
  have k361:c 30 ≠ 1 → c 30 ≠ 2 → c 25 ≠ 0 → c 5 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k36 hu a0 a1)
   let p1:=fun hu=>k180 hu p0
   let p2:=fun hu=>k88 hu p0
   let p3:=nn (fun hu=>k360 hu p2 a3)
   let p4:=fun hu=>k184 hu p3
   let p5:=nn (fun hu=>k17 p1 p4 hu)
   let p6:=nn (fun hu=>k328 p5 hu a0)
   let p7:=fun hu=>k197 hu p6
   let p8:=fun hu=>k278 hu
   let p9:=nn (fun hu=>k23 p7 hu p8)
   let p10:=fun hu=>k104 a3 hu
   let p11:=nn (fun hu=>k359 p5 hu a0 p10)
   let p12:=fun hu=>k79 p11 hu
   let p13:=nn (fun hu=>k28 a2 hu p12)
   k196 p9 p13
  have k362:c 37 = 0 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k223 hu a0
   let p1:=fun hu=>k350 hu a1
   let p2:=nn (fun hu=>k33 p0 p1 hu)
   let p3:=fun hu=>k222 p2 hu
   let p4:=fun hu=>k214 hu a0
   let p5:=fun hu=>k358 hu p1
   let p6:=nn (fun hu=>k6 hu p5 a1)
   let p7:=nn (fun hu=>k361 hu p3 p4 p6)
   let p8:=fun hu=>k162 hu p7
   let p9:=fun hu=>k295 hu
   let p10:=nn (fun hu=>k14 hu p8 p9)
   let p11:=fun hu=>k126 hu p10
   let p12:=fun hu=>k133 hu p2
   let p13:=nn (fun hu=>k9 p11 hu p12)
   let p14:=fun hu=>k114 hu p13
   let p15:=fun hu=>k276 hu
   let p16:=nn (fun hu=>k7 hu p14 p15)
   let p17:=fun hu=>k63 hu p16
   let p18:=fun hu=>k341 hu
   let p19:=fun hu=>k163 hu a0
   let p20:=fun hu=>k129 p13 hu
   let p21:=nn (fun hu=>k15 p19 p20 hu)
   let p22:=fun hu=>k67 hu p21
   k3 p17 p18 p22
  have k363:c 45 = 1 → c 14 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k15 hu p0 a1)
   let p2:=fun hu=>k65 hu p1
   let p3:=fun hu=>k341 hu
   let p4:=fun hu=>k230 hu a0
   let p5:=nn (fun hu=>k35 a2 p4 hu)
   let p6:=fun hu=>k73 hu p5
   k3 p2 p3 p6
  have k364:c 37 = 2 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k350 hu a1
   let p1:=nn (fun hu=>k352 a0 hu p0)
   let p2:=fun hu=>k195 hu p1
   let p3:=fun hu=>k278 hu
   let p4:=nn (fun hu=>k23 p2 hu p3)
   let p5:=fun hu=>k358 hu p0
   let p6:=nn (fun hu=>k6 hu p5 a1)
   let p7:=fun hu=>k99 p6 hu
   let p8:=fun hu=>k217 p1 hu
   let p9:=fun hu=>k165 hu a0
   let p10:=fun hu=>k107 p6 hu
   let p11:=fun hu=>k363 hu p9 p10
   let p12:=nn (fun hu=>k52 p8 p11 hu)
   let p13:=fun hu=>k194 hu p12
   let p14:=nn (fun hu=>k22 p7 hu p13)
   let p15:=fun hu=>k75 hu p14
   let p16:=fun hu=>k216 hu a0
   let p17:=nn (fun hu=>k291 p4 hu p15 p16)
   let p18:=fun hu=>k295 hu
   let p19:=fun hu=>k225 hu a0
   let p20:=nn (fun hu=>k33 hu p0 p19)
   let p21:=fun hu=>k220 p20 hu
   let p22:=nn (fun hu=>k289 p17 p18 p21 hu)
   let p23:=fun hu=>k104 p6 hu
   let p24:=fun hu=>k77 hu p1
   let p25:=nn (fun hu=>k4 p24 p15 hu)
   let p26:=fun hu=>k85 p25 hu
   let p27:=nn (fun hu=>k32 p23 hu p26)
   k178 p22 p27
  have k365:c 14 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k362 hu a1
   let p1:=fun hu=>k364 hu a1
   let p2:=nn (fun hu=>k43 p0 hu p1)
   let p3:=fun hu=>k215 hu p2
   let p4:=fun hu=>k164 hu p2
   let p5:=nn (fun hu=>k15 hu p4 a0)
   let p6:=fun hu=>k166 p5 hu
   let p7:=fun hu=>k350 hu a1
   let p8:=fun hu=>k358 hu p7
   let p9:=nn (fun hu=>k6 hu p8 a1)
   let p10:=fun hu=>k107 p9 hu
   let p11:=fun hu=>k363 hu a0 p10
   let p12:=nn (fun hu=>k52 p6 p11 hu)
   let p13:=fun hu=>k219 hu p12
   let p14:=nn (fun hu=>k28 hu p3 p13)
   let p15:=fun hu=>k195 hu p14
   let p16:=fun hu=>k278 hu
   let p17:=nn (fun hu=>k23 p15 hu p16)
   let p18:=fun hu=>k99 p9 hu
   let p19:=fun hu=>k194 hu p12
   let p20:=nn (fun hu=>k22 p18 hu p19)
   let p21:=fun hu=>k75 hu p20
   let p22:=nn (fun hu=>k291 p17 hu p21 p13)
   let p23:=fun hu=>k295 hu
   let p24:=fun hu=>k128 hu p5
   let p25:=fun hu=>k331 hu p7 p24
   let p26:=fun hu=>k104 p9 hu
   let p27:=fun hu=>k77 hu p14
   let p28:=nn (fun hu=>k4 p27 p21 hu)
   let p29:=fun hu=>k85 p28 hu
   let p30:=nn (fun hu=>k32 p26 hu p29)
   let p31:=fun hu=>k178 hu p30
   k289 p22 p23 p25 p31
  have k366:c 5 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k341 hu
   let p1:=nn (fun hu=>k365 hu a0)
   let p2:=fun hu=>k67 hu p1
   let p3:=nn (fun hu=>k3 hu p0 p2)
   let p4:=fun hu=>k63 p3 hu
   let p5:=fun hu=>k276 hu
   let p6:=nn (fun hu=>k7 p4 hu p5)
   let p7:=fun hu=>k114 p6 hu
   let p8:=fun hu=>k130 hu p1
   let p9:=nn (fun hu=>k9 hu p7 p8)
   let p10:=fun hu=>k126 p9 hu
   let p11:=fun hu=>k295 hu
   let p12:=nn (fun hu=>k14 p10 hu p11)
   let p13:=fun hu=>k162 p12 hu
   let p14:=fun hu=>k131 p9 hu
   let p15:=fun hu=>k350 hu a0
   let p16:=nn (fun hu=>k33 p14 p15 hu)
   let p17:=fun hu=>k222 p16 hu
   let p18:=nn (fun hu=>k36 hu p13 p17)
   let p19:=fun hu=>k180 hu p18
   let p20:=fun hu=>k88 hu p18
   let p21:=fun hu=>k358 hu p15
   let p22:=nn (fun hu=>k6 hu p21 a0)
   let p23:=nn (fun hu=>k360 hu p20 p22)
   let p24:=fun hu=>k184 hu p23
   let p25:=nn (fun hu=>k17 p19 p24 hu)
   let p26:=fun hu=>k99 p22 hu
   let p27:=nn (fun hu=>k361 p13 p17 hu p22)
   let p28:=fun hu=>k217 p27 hu
   let p29:=fun hu=>k168 p1 hu
   let p30:=nn (fun hu=>k52 p28 hu p29)
   let p31:=fun hu=>k193 hu p30
   let p32:=nn (fun hu=>k22 p26 p31 hu)
   let p33:=fun hu=>k76 hu p32
   let p34:=fun hu=>k104 p22 hu
   k359 p25 p33 p13 p34
  have k367:c 19 = 2 → False :=fun a0=>
   let p0:=fun hu=>k101 hu a0
   k366 p0
  have k368:c 27 = 2 → False :=fun a0=>
   let p0:=fun hu=>k106 hu a0
   k366 p0
  have k369:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k109 hu a0
   k366 p0
  have k370:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k112 hu a0
   k366 p0
  have k371:c 26 = 0 → c 45 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k80 hu a0
   let p1:=fun hu=>k192 hu a1
   let p2:=fun hu=>k367 hu
   let p3:=nn (fun hu=>k22 p1 hu p2)
   let p4:=fun hu=>k75 hu p3
   let p5:=nn (fun hu=>k4 p0 p4 hu)
   let p6:=fun hu=>k217 hu a1
   let p7:=fun hu=>k197 hu a0
   let p8:=fun hu=>k278 hu
   let p9:=nn (fun hu=>k23 p7 hu p8)
   let p10:=fun hu=>k196 p9 hu
   let p11:=nn (fun hu=>k28 p6 p10 hu)
   k79 p5 p11
  have k372:c 14 = 2 → False :=fun a0=>
   let p0:=fun hu=>k341 hu
   let p1:=fun hu=>k67 hu a0
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k71 p2 hu
   let p4:=fun hu=>k369 hu
   let p5:=nn (fun hu=>k35 p3 hu p4)
   let p6:=fun hu=>k230 p5 hu
   let p7:=fun hu=>k168 a0 hu
   let p8:=nn (fun hu=>k52 hu p6 p7)
   let p9:=fun hu=>k192 hu p8
   let p10:=fun hu=>k367 hu
   let p11:=nn (fun hu=>k22 p9 hu p10)
   let p12:=fun hu=>k75 hu p11
   let p13:=fun hu=>k371 hu p8
   let p14:=fun hu=>k368 hu
   let p15:=fun hu=>k300 hu p12 p13 p14
   let p16:=fun hu=>k63 p2 hu
   let p17:=fun hu=>k276 hu
   let p18:=nn (fun hu=>k7 p16 hu p17)
   let p19:=fun hu=>k114 p18 hu
   let p20:=fun hu=>k130 hu a0
   let p21:=nn (fun hu=>k9 hu p19 p20)
   let p22:=fun hu=>k126 p21 hu
   let p23:=fun hu=>k295 hu
   let p24:=nn (fun hu=>k14 p22 hu p23)
   let p25:=fun hu=>k162 p24 hu
   let p26:=fun hu=>k328 hu p13 p25
   let p27:=nn (fun hu=>k17 hu p15 p26)
   let p28:=fun hu=>k183 p27 hu
   let p29:=fun hu=>k370 hu
   let p30:=nn (fun hu=>k51 p28 hu p29)
   let p31:=fun hu=>k92 hu p30
   let p32:=fun hu=>k180 p27 hu
   let p33:=nn (fun hu=>k36 p32 p25 hu)
   let p34:=fun hu=>k90 hu p33
   let p35:=nn (fun hu=>k5 hu p31 p34)
   let p36:=fun hu=>k94 p35 hu
   let p37:=fun hu=>k131 p21 hu
   let p38:=fun hu=>k222 hu p33
   let p39:=nn (fun hu=>k33 p37 hu p38)
   let p40:=fun hu=>k227 p39 hu
   let p41:=fun hu=>k312 a0 hu
   k53 p36 p40 p41
  have k373:c 30 ≠ 1 → c 45 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k192 hu a1
   let p1:=fun hu=>k367 hu
   let p2:=nn (fun hu=>k22 p0 hu p1)
   let p3:=fun hu=>k75 hu p2
   let p4:=fun hu=>k371 hu a1
   let p5:=fun hu=>k368 hu
   let p6:=fun hu=>k300 hu p3 p4 p5
   let p7:=fun hu=>k328 hu p4 a0
   let p8:=nn (fun hu=>k17 hu p6 p7)
   let p9:=fun hu=>k183 p8 hu
   let p10:=fun hu=>k370 hu
   let p11:=nn (fun hu=>k51 p9 hu p10)
   let p12:=fun hu=>k92 hu p11
   let p13:=fun hu=>k180 p8 hu
   let p14:=nn (fun hu=>k36 p13 a0 hu)
   let p15:=fun hu=>k90 hu p14
   let p16:=nn (fun hu=>k5 hu p12 p15)
   let p17:=fun hu=>k94 p16 hu
   let p18:=fun hu=>k317 hu
   let p19:=nn (fun hu=>k53 p17 hu p18)
   let p20:=fun hu=>k227 hu p19
   let p21:=fun hu=>k222 hu p14
   let p22:=nn (fun hu=>k33 hu p20 p21)
   let p23:=fun hu=>k166 hu a1
   let p24:=fun hu=>k372 hu
   let p25:=nn (fun hu=>k15 p23 hu p24)
   let p26:=fun hu=>k164 p25 hu
   let p27:=fun hu=>k217 hu a1
   let p28:=fun hu=>k352 hu p27 p20
   let p29:=nn (fun hu=>k43 hu p26 p28)
   k223 p22 p29
  have k374:c 45 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k373 hu a0)
   let p1:=fun hu=>k162 hu p0
   let p2:=fun hu=>k295 hu
   let p3:=nn (fun hu=>k14 hu p1 p2)
   let p4:=fun hu=>k126 hu p3
   let p5:=fun hu=>k166 hu a0
   let p6:=fun hu=>k372 hu
   let p7:=nn (fun hu=>k15 p5 hu p6)
   let p8:=fun hu=>k129 hu p7
   let p9:=nn (fun hu=>k9 p4 p8 hu)
   let p10:=fun hu=>k164 p7 hu
   let p11:=fun hu=>k217 hu a0
   let p12:=fun hu=>k221 hu p0
   let p13:=fun hu=>k352 hu p11 p12
   let p14:=nn (fun hu=>k43 hu p10 p13)
   let p15:=fun hu=>k223 hu p14
   let p16:=nn (fun hu=>k33 p15 p12 hu)
   k133 p9 p16
  have k375:c 30 = 1 → c 25 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k162 hu a0
   let p1:=fun hu=>k295 hu
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k126 hu p2
   let p4:=fun hu=>k181 hu a0
   let p5:=fun hu=>k221 hu a0
   let p6:=fun hu=>k368 hu
   let p7:=fun hu=>k335 hu p4 p5 p6 p3
   let p8:=fun hu=>k374 hu
   let p9:=fun hu=>k367 hu
   let p10:=fun hu=>k333 hu p7 p8 p9
   let p11:=nn (fun hu=>k28 a1 hu p10)
   let p12:=fun hu=>k215 p11 hu
   let p13:=fun hu=>k352 hu a1 p5
   let p14:=nn (fun hu=>k43 hu p12 p13)
   let p15:=fun hu=>k163 hu p14
   let p16:=fun hu=>k372 hu
   let p17:=nn (fun hu=>k15 p15 hu p16)
   let p18:=fun hu=>k129 hu p17
   let p19:=fun hu=>k223 hu p14
   let p20:=nn (fun hu=>k33 p19 p5 hu)
   let p21:=fun hu=>k133 hu p20
   k9 p3 p18 p21
  have k376:c 16 = 0 → c 28 ≠ 1 → c 26 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k180 a0 hu
   let p1:=nn (fun hu=>k36 p0 a3 hu)
   let p2:=fun hu=>k18 a0 hu
   let p3:=fun hu=>k373 a3 hu
   let p4:=fun hu=>k370 hu
   let p5:=fun hu=>k368 hu
   let p6:=fun hu=>k367 hu
   let p7:=fun hu=>k330 p1 p2 hu a1 p3 p4 p5 p6
   let p8:=fun hu=>k278 hu
   let p9:=nn (fun hu=>k23 p7 hu p8)
   let p10:=fun hu=>k177 a0 hu
   let p11:=nn (fun hu=>k32 p10 hu p5)
   let p12:=fun hu=>k84 hu p11
   let p13:=fun hu=>k333 hu p12 p3 p6
   k291 p9 a2 p12 p13
  have k377:c 28 ≠ 1 → c 26 ≠ 0 → c 25 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k374 hu
   let p1:=fun hu=>k375 hu a2
   let p2:=fun hu=>k376 hu a0 a1 p1
   let p3:=fun hu=>k328 hu a1 p1
   let p4:=nn (fun hu=>k17 p2 hu p3)
   let p5:=fun hu=>k184 p4 hu
   let p6:=fun hu=>k370 hu
   let p7:=nn (fun hu=>k338 p5 p3 a0 p6 hu)
   let p8:=fun hu=>k128 p7 hu
   let p9:=fun hu=>k372 hu
   let p10:=nn (fun hu=>k15 p8 hu p9)
   let p11:=fun hu=>k167 p10 hu
   let p12:=fun hu=>k368 hu
   let p13:=nn (fun hu=>k300 p4 hu a1 p12)
   let p14:=fun hu=>k78 p13 hu
   let p15:=nn (fun hu=>k28 a2 p14 hu)
   let p16:=fun hu=>k219 p15 hu
   k52 p0 p11 p16
  have k378:c 26 ≠ 0 → c 25 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k377 hu a0 a1)
   let p1:=fun hu=>k227 p0 hu
   let p2:=fun hu=>k317 hu
   let p3:=nn (fun hu=>k53 hu p1 p2)
   let p4:=fun hu=>k94 hu p3
   let p5:=fun hu=>k374 hu
   let p6:=fun hu=>k372 hu
   let p7:=fun hu=>k224 p0 hu
   let p8:=fun hu=>k306 hu p6 p7 a1
   let p9:=nn (fun hu=>k52 p5 p8 hu)
   let p10:=fun hu=>k219 hu p9
   let p11:=nn (fun hu=>k28 a1 hu p10)
   let p12:=fun hu=>k78 hu p11
   let p13:=fun hu=>k368 hu
   let p14:=fun hu=>k300 hu p12 a0 p13
   let p15:=fun hu=>k375 hu a1
   let p16:=fun hu=>k328 hu a0 p15
   let p17:=nn (fun hu=>k17 hu p14 p16)
   let p18:=fun hu=>k183 p17 hu
   let p19:=fun hu=>k370 hu
   let p20:=nn (fun hu=>k51 p18 hu p19)
   let p21:=fun hu=>k92 hu p20
   let p22:=fun hu=>k180 p17 hu
   let p23:=nn (fun hu=>k36 p22 p15 hu)
   let p24:=fun hu=>k90 hu p23
   k5 p4 p21 p24
  have k379:c 25 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k378 hu a0)
   let p1:=fun hu=>k374 hu
   let p2:=fun hu=>k197 hu p0
   let p3:=fun hu=>k278 hu
   let p4:=nn (fun hu=>k23 p2 hu p3)
   let p5:=fun hu=>k196 p4 hu
   let p6:=nn (fun hu=>k28 a0 p5 hu)
   let p7:=fun hu=>k219 p6 hu
   let p8:=nn (fun hu=>k52 p1 hu p7)
   let p9:=fun hu=>k372 hu
   let p10:=nn (fun hu=>k306 p8 p9 hu a0)
   let p11:=fun hu=>k224 hu p10
   let p12:=fun hu=>k370 hu
   let p13:=fun hu=>k167 hu p8
   let p14:=nn (fun hu=>k15 hu p13 p9)
   let p15:=fun hu=>k128 hu p14
   k337 p0 p11 p12 p15
  have k380:c 25 = 2 → False :=fun a0=>
   let p0:=fun hu=>k29 hu a0
   k379 p0
  have k381:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k80 a0 hu
   let p1:=fun hu=>k77 a0 hu
   k378 p0 p1
  have k382:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=fun hu=>k195 a0 hu
   k378 p0 p1
  have k383:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k214 hu a0
   k379 p0
  have k384:c 20 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k278 hu
   k23 p0 a0 p1
  have k385:c 26 = 1 → False :=fun a0=>
   let p0:=fun hu=>k198 hu a0
   k384 p0
  have k386:c 28 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k384 hu)
   let p1:=fun hu=>k380 hu
   k342 p0 p1 a0
  have k387:c 8 = 0 → False :=fun a0=>
   let p0:=fun hu=>k383 hu
   let p1:=fun hu=>k128 a0 hu
   let p2:=fun hu=>k372 hu
   let p3:=nn (fun hu=>k15 p1 hu p2)
   let p4:=fun hu=>k164 p3 hu
   let p5:=fun hu=>k131 a0 hu
   let p6:=fun hu=>k386 hu
   let p7:=nn (fun hu=>k33 p5 p6 hu)
   let p8:=fun hu=>k225 p7 hu
   k43 p0 p4 p8
  have k388:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k370 hu
   let p2:=fun hu=>k387 hu
   k337 a0 p0 p1 p2
  have k389:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k388 hu
   let p1:=fun hu=>k385 hu
   let p2:=fun hu=>k176 a0 hu
   k30 p0 p1 p2
  have k390:c 2 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k381 hu
   let p1:=nn (fun hu=>k4 p0 a0 hu)
   let p2:=fun hu=>k388 hu
   let p3:=fun hu=>k385 hu
   let p4:=nn (fun hu=>k30 p2 p3 hu)
   k82 p1 p4
  have k391:c 44 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k370 hu
   let p1:=nn (fun hu=>k51 hu a0 p0)
   let p2:=fun hu=>k91 hu p1
   let p3:=fun hu=>k389 hu
   let p4:=fun hu=>k386 hu
   let p5:=fun hu=>k387 hu
   k322 p2 p3 p4 a0 p5
  have k392:c 27 = 1 → False :=fun a0=>
   let p0:=fun hu=>k84 hu a0
   k390 p0
  have k393:c 16 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k389 hu
   let p1:=nn (fun hu=>k17 hu a0 p0)
   let p2:=fun hu=>k392 hu
   let p3:=fun hu=>k368 hu
   let p4:=nn (fun hu=>k32 hu p2 p3)
   k177 p1 p4
  have k394:False :=
   let p0:=nn (fun hu=>k393 hu)
   let p1:=nn (fun hu=>k391 hu)
   k184 p0 p1
  exact k394
