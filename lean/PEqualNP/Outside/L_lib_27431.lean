import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27431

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

private theorem of_not_ne {a b : Fin 3} (h : a ≠ b → False) : a = b :=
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

end PEqualNP.Outside.L_lib_27431

open PEqualNP.Outside.L_lib_27431 in
theorem PEqualNP.Outside.L_lib_27431 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 31), (0, 34), (0, 35), (1, 3), (1, 11), (1, 20), (2, 4), (2, 19), (2, 34), (3, 19), (3, 34), (4, 13), (4, 27), (4, 32), (5, 7), (5, 8), (5, 17), (5, 21), (5, 23), (5, 24), (5, 25), (6, 15), (6, 17), (6, 18), (6, 23), (7, 12), (7, 30), (8, 12), (8, 14), (9, 15), (9, 21), (9, 23), (9, 29), (10, 16), (10, 18), (10, 19), (10, 28), (10, 32), (11, 19), (11, 32), (12, 16), (12, 26), (13, 19), (13, 20), (14, 16), (14, 17), (14, 18), (15, 26), (15, 33), (16, 29), (18, 33), (19, 31), (19, 35), (20, 32), (20, 35), (21, 22), (22, 25), (22, 27), (22, 29), (24, 28), (24, 30), (25, 28), (26, 29), (26, 30), (27, 31), (27, 34), (28, 33), (30, 33)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 10) (col0 19) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 31), (0, 34), (0, 35), (1, 3), (1, 11), (1, 20), (2, 4), (2, 19), (2, 34), (3, 19), (3, 34), (4, 13), (4, 27), (4, 32), (5, 7), (5, 8), (5, 17), (5, 21), (5, 23), (5, 24), (5, 25), (6, 15), (6, 17), (6, 18), (6, 23), (7, 12), (7, 30), (8, 12), (8, 14), (9, 15), (9, 21), (9, 23), (9, 29), (10, 16), (10, 18), (10, 19), (10, 28), (10, 32), (11, 19), (11, 32), (12, 16), (12, 26), (13, 19), (13, 20), (14, 16), (14, 17), (14, 18), (15, 26), (15, 33), (16, 29), (18, 33), (19, 31), (19, 35), (20, 32), (20, 35), (21, 22), (22, 25), (22, 27), (22, 29), (24, 28), (24, 30), (25, 28), (26, 29), (26, 30), (27, 31), (27, 34), (28, 33), (30, 33)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 10) (col0 19) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 10 = 0 := perm_left (col0 10) (col0 19)
  have cv0 : c 19 = 1 := perm_right (col0 10) (col0 19) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e68 := (peel h).1
  have k0 : c 10 ≠ 0 → False := fun h => h cu0
  have k1 : c 19 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k10 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k11 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k12 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k13 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k14 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k15 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k16 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k17 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k18 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k19 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k20 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k21 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k22 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k23 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k24 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k25 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k26 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k27 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k28 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k29 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k30 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k31 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k32 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k33 : c 29 = 0 → c 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k34 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k35 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k36 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k37 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k38 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k39 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k40 : c 0 = 1 → c 1 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k41 : c 0 = 2 → c 1 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k42 : c 0 = 0 → c 31 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k43 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k44 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k45 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k46 : c 0 = 0 → c 35 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k47 : c 0 = 2 → c 35 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k48 : c 1 = 0 → c 3 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k49 : c 1 = 2 → c 3 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k50 : c 1 = 0 → c 11 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k51 : c 1 = 0 → c 20 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k52 : c 1 = 1 → c 20 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k53 : c 1 = 2 → c 20 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k54 : c 2 = 0 → c 4 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k55 : c 2 = 2 → c 4 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k56 : c 2 = 1 → c 19 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k57 : c 2 = 0 → c 34 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k58 : c 2 = 2 → c 34 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k59 : c 3 = 1 → c 19 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k60 : c 3 = 0 → c 34 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k61 : c 3 = 2 → c 34 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k62 : c 4 = 0 → c 13 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k63 : c 4 = 2 → c 13 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k64 : c 4 = 1 → c 27 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k65 : c 4 = 2 → c 27 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k66 : c 4 = 1 → c 32 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k67 : c 4 = 2 → c 32 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k68 : c 5 = 0 → c 7 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k69 : c 5 = 1 → c 7 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k70 : c 5 = 2 → c 7 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k71 : c 5 = 1 → c 8 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k72 : c 5 = 2 → c 8 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k73 : c 5 = 1 → c 17 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k74 : c 5 = 2 → c 17 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k75 : c 5 = 0 → c 21 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k76 : c 5 = 1 → c 21 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k77 : c 5 = 2 → c 21 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k78 : c 5 = 0 → c 23 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k79 : c 5 = 1 → c 23 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k80 : c 5 = 2 → c 23 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k81 : c 5 = 0 → c 24 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k82 : c 5 = 1 → c 24 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k83 : c 5 = 2 → c 24 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k84 : c 5 = 0 → c 25 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k85 : c 6 = 0 → c 15 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k86 : c 6 = 1 → c 15 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k87 : c 6 = 2 → c 15 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k88 : c 6 = 0 → c 17 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k89 : c 6 = 1 → c 17 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k90 : c 6 = 2 → c 17 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k91 : c 6 = 1 → c 18 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k92 : c 6 = 2 → c 18 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k93 : c 6 = 0 → c 23 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k94 : c 6 = 1 → c 23 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k95 : c 6 = 2 → c 23 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k96 : c 7 = 0 → c 12 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k97 : c 7 = 1 → c 12 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k98 : c 7 = 2 → c 12 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k99 : c 7 = 0 → c 30 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k100 : c 7 = 1 → c 30 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k101 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k102 : c 8 = 0 → c 12 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k103 : c 8 = 1 → c 12 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k104 : c 8 = 2 → c 12 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k105 : c 8 = 0 → c 14 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k106 : c 8 = 1 → c 14 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k107 : c 8 = 2 → c 14 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k108 : c 9 = 0 → c 15 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k109 : c 9 = 1 → c 15 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k110 : c 9 = 2 → c 15 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k111 : c 9 = 0 → c 21 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k112 : c 9 = 1 → c 21 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k113 : c 9 = 2 → c 21 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k114 : c 9 = 0 → c 23 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k115 : c 9 = 1 → c 23 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k116 : c 9 = 2 → c 23 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k117 : c 9 = 0 → c 29 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k118 : c 9 = 1 → c 29 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k119 : c 9 = 2 → c 29 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k120 : c 10 = 0 → c 16 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k121 : c 10 = 0 → c 18 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k122 : c 10 = 0 → c 28 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k123 : c 10 = 0 → c 32 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k124 : c 11 = 1 → c 19 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k125 : c 11 = 2 → c 32 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k126 : c 12 = 1 → c 16 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k127 : c 12 = 2 → c 16 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k128 : c 12 = 0 → c 26 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k129 : c 12 = 1 → c 26 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k130 : c 12 = 2 → c 26 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k131 : c 13 = 1 → c 19 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k132 : c 13 = 0 → c 20 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k133 : c 13 = 2 → c 20 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k134 : c 14 = 1 → c 16 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k135 : c 14 = 2 → c 16 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k136 : c 14 = 0 → c 17 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k137 : c 14 = 1 → c 17 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k138 : c 14 = 2 → c 17 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k139 : c 14 = 1 → c 18 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k140 : c 14 = 2 → c 18 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k141 : c 15 = 0 → c 26 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k142 : c 15 = 1 → c 26 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k143 : c 15 = 2 → c 26 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k144 : c 15 = 0 → c 33 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k145 : c 15 = 1 → c 33 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k146 : c 15 = 2 → c 33 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k147 : c 16 = 1 → c 29 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k148 : c 16 = 2 → c 29 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k149 : c 18 = 1 → c 33 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k150 : c 18 = 2 → c 33 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k151 : c 19 = 1 → c 31 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k152 : c 19 = 1 → c 35 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k153 : c 20 = 1 → c 32 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k154 : c 20 = 2 → c 32 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k155 : c 20 = 0 → c 35 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k156 : c 20 = 2 → c 35 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k157 : c 21 = 1 → c 22 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k158 : c 21 = 2 → c 22 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k159 : c 22 = 1 → c 25 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k160 : c 22 = 2 → c 25 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k161 : c 22 = 0 → c 27 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k162 : c 22 = 1 → c 29 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k163 : c 22 = 2 → c 29 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k164 : c 24 = 1 → c 28 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k165 : c 24 = 2 → c 28 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k166 : c 24 = 0 → c 30 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k167 : c 24 = 1 → c 30 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k168 : c 24 = 2 → c 30 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k169 : c 25 = 1 → c 28 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k170 : c 25 = 2 → c 28 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k171 : c 26 = 0 → c 29 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k172 : c 26 = 1 → c 29 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k173 : c 26 = 2 → c 29 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k174 : c 26 = 0 → c 30 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k175 : c 26 = 1 → c 30 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k176 : c 26 = 2 → c 30 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k177 : c 27 = 2 → c 31 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k178 : c 27 = 1 → c 34 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k179 : c 27 = 2 → c 34 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k180 : c 28 = 1 → c 33 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k181 : c 28 = 2 → c 33 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k182 : c 30 = 0 → c 33 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k183 : c 30 = 1 → c 33 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k184 : c 30 = 2 → c 33 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k185 : c 2 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k56 a0 p0
  have k186 : c 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k59 a0 p0
  have k187 : c 16 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k120 p0 a0
  have k188 : c 18 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k121 p0 a0
  have k189 : c 28 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k122 p0 a0
  have k190 : c 32 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k123 p0 a0
  have k191 : c 11 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k124 a0 p0
  have k192 : c 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k131 a0 p0
  have k193 : c 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k151 p0 a0
  have k194 : c 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k152 p0 a0
  have k195 : c 29 = 2 → c 30 = 1 → c 22 ≠ 0 → c 33 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k188 hu
    let p1 := fun hu => k150 hu a3
    let p2 := of_not_ne (fun hu => k22 p0 hu p1)
    let p3 := fun hu => k91 hu p2
    let p4 := fun hu => k175 hu a1
    let p5 := fun hu => k173 hu a0
    let p6 := of_not_ne (fun hu => k29 hu p4 p5)
    let p7 := fun hu => k141 hu p6
    let p8 := fun hu => k146 hu a3
    let p9 := of_not_ne (fun hu => k19 p7 hu p8)
    let p10 := fun hu => k109 hu p9
    let p11 := fun hu => k119 hu a0
    let p12 := of_not_ne (fun hu => k12 hu p10 p11)
    let p13 := fun hu => k114 p12 hu
    let p14 := fun hu => k100 hu a1
    let p15 := fun hu => k128 hu p6
    let p16 := fun hu => k187 hu
    let p17 := fun hu => k148 hu a0
    let p18 := of_not_ne (fun hu => k20 p16 hu p17)
    let p19 := fun hu => k126 hu p18
    let p20 := of_not_ne (fun hu => k14 p15 p19 hu)
    let p21 := fun hu => k98 hu p20
    let p22 := of_not_ne (fun hu => k10 hu p14 p21)
    let p23 := fun hu => k68 hu p22
    let p24 := fun hu => k111 p12 hu
    let p25 := fun hu => k163 hu a0
    let p26 := of_not_ne (fun hu => k25 a2 hu p25)
    let p27 := fun hu => k157 hu p26
    let p28 := of_not_ne (fun hu => k24 p24 p27 hu)
    let p29 := fun hu => k77 hu p28
    let p30 := of_not_ne (fun hu => k7 p23 hu p29)
    let p31 := fun hu => k79 p30 hu
    let p32 := of_not_ne (fun hu => k26 p13 p31 hu)
    let p33 := fun hu => k95 hu p32
    let p34 := of_not_ne (fun hu => k8 hu p3 p33)
    let p35 := fun hu => k88 p34 hu
    let p36 := fun hu => k73 p30 hu
    let p37 := fun hu => k71 p30 hu
    let p38 := fun hu => k104 hu p20
    let p39 := of_not_ne (fun hu => k11 hu p37 p38)
    let p40 := fun hu => k105 p39 hu
    let p41 := fun hu => k134 hu p18
    let p42 := of_not_ne (fun hu => k17 p40 p41 hu)
    let p43 := fun hu => k138 p42 hu
    k21 p35 p36 p43
  have k196 : c 26 = 0 → c 29 ≠ 2 → c 22 ≠ 0 → c 33 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k141 hu a0
    let p1 := fun hu => k146 hu a3
    let p2 := of_not_ne (fun hu => k19 p0 hu p1)
    let p3 := fun hu => k86 hu p2
    let p4 := fun hu => k188 hu
    let p5 := fun hu => k150 hu a3
    let p6 := of_not_ne (fun hu => k22 p4 hu p5)
    let p7 := fun hu => k139 hu p6
    let p8 := fun hu => k187 hu
    let p9 := fun hu => k171 a0 hu
    let p10 := of_not_ne (fun hu => k32 p9 hu a1)
    let p11 := fun hu => k147 hu p10
    let p12 := of_not_ne (fun hu => k20 p8 p11 hu)
    let p13 := fun hu => k135 hu p12
    let p14 := of_not_ne (fun hu => k17 hu p7 p13)
    let p15 := fun hu => k136 p14 hu
    let p16 := fun hu => k189 hu
    let p17 := fun hu => k181 hu a3
    let p18 := of_not_ne (fun hu => k31 p16 hu p17)
    let p19 := fun hu => k169 hu p18
    let p20 := fun hu => k162 hu p10
    let p21 := of_not_ne (fun hu => k25 a2 p20 hu)
    let p22 := fun hu => k160 p21 hu
    let p23 := of_not_ne (fun hu => k28 hu p19 p22)
    let p24 := fun hu => k84 hu p23
    let p25 := fun hu => k105 hu p14
    let p26 := fun hu => k128 hu a0
    let p27 := fun hu => k127 hu p12
    let p28 := of_not_ne (fun hu => k14 p26 hu p27)
    let p29 := fun hu => k103 hu p28
    let p30 := of_not_ne (fun hu => k11 p25 p29 hu)
    let p31 := fun hu => k72 hu p30
    let p32 := of_not_ne (fun hu => k7 p24 hu p31)
    let p33 := fun hu => k73 p32 hu
    let p34 := of_not_ne (fun hu => k21 p15 p33 hu)
    let p35 := fun hu => k90 hu p34
    let p36 := of_not_ne (fun hu => k8 hu p3 p35)
    let p37 := fun hu => k93 p36 hu
    let p38 := fun hu => k79 p32 hu
    let p39 := fun hu => k76 p32 hu
    let p40 := fun hu => k158 hu p21
    let p41 := of_not_ne (fun hu => k24 hu p39 p40)
    let p42 := fun hu => k111 hu p41
    let p43 := fun hu => k109 hu p2
    let p44 := of_not_ne (fun hu => k12 p42 p43 hu)
    let p45 := fun hu => k116 p44 hu
    k26 p37 p38 p45
  have k197 : c 14 = 2 → c 5 ≠ 0 → c 12 ≠ 2 → c 7 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k187 hu
    let p1 := fun hu => k135 a0 hu
    let p2 := of_not_ne (fun hu => k20 p0 hu p1)
    let p3 := fun hu => k126 hu p2
    let p4 := of_not_ne (fun hu => k14 hu p3 a2)
    let p5 := fun hu => k102 hu p4
    let p6 := fun hu => k107 hu a0
    let p7 := of_not_ne (fun hu => k11 p5 hu p6)
    let p8 := fun hu => k71 hu p7
    let p9 := fun hu => k96 hu p4
    let p10 := of_not_ne (fun hu => k10 p9 a3 hu)
    let p11 := fun hu => k70 hu p10
    k7 a1 p8 p11
  have k198 : c 23 = 0 → c 12 ≠ 2 → c 7 ≠ 1 → c 18 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k78 hu a0
    let p1 := fun hu => k139 hu a3
    let p2 := fun hu => k197 hu p0 a1 a2
    let p3 := of_not_ne (fun hu => k17 hu p1 p2)
    let p4 := fun hu => k136 p3 hu
    let p5 := fun hu => k93 hu a0
    let p6 := fun hu => k91 hu a3
    let p7 := of_not_ne (fun hu => k8 p5 p6 hu)
    let p8 := fun hu => k90 p7 hu
    let p9 := of_not_ne (fun hu => k21 p4 hu p8)
    let p10 := fun hu => k73 hu p9
    let p11 := of_not_ne (fun hu => k7 p0 p10 hu)
    let p12 := fun hu => k70 p11 hu
    let p13 := of_not_ne (fun hu => k10 hu a2 p12)
    let p14 := fun hu => k96 p13 hu
    let p15 := fun hu => k105 hu p3
    let p16 := fun hu => k72 p11 hu
    let p17 := of_not_ne (fun hu => k11 p15 hu p16)
    let p18 := fun hu => k103 p17 hu
    k14 p14 p18 a1
  have k199 : c 5 = 0 → c 9 ≠ 1 → c 29 ≠ 2 → c 22 ≠ 0 → c 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k84 a0 hu
    let p1 := of_not_ne (fun hu => k28 p0 a4 hu)
    let p2 := fun hu => k160 hu p1
    let p3 := of_not_ne (fun hu => k25 a3 hu p2)
    let p4 := fun hu => k162 p3 hu
    let p5 := of_not_ne (fun hu => k32 hu p4 a2)
    let p6 := fun hu => k117 hu p5
    let p7 := fun hu => k75 a0 hu
    let p8 := fun hu => k157 hu p3
    let p9 := of_not_ne (fun hu => k24 p7 p8 hu)
    let p10 := fun hu => k113 hu p9
    k12 p6 a1 p10
  have k200 : c 23 = 1 → c 30 = 1 → c 22 ≠ 0 → c 33 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k188 hu
    let p1 := fun hu => k150 hu a3
    let p2 := of_not_ne (fun hu => k22 p0 hu p1)
    let p3 := fun hu => k139 hu p2
    let p4 := fun hu => k115 hu a0
    let p5 := fun hu => k195 hu a1 a2 a3
    let p6 := fun hu => k189 hu
    let p7 := fun hu => k181 hu a3
    let p8 := of_not_ne (fun hu => k31 p6 hu p7)
    let p9 := fun hu => k169 hu p8
    let p10 := fun hu => k199 hu p4 p5 a2 p9
    let p11 := fun hu => k196 hu p5 a2 a3
    let p12 := fun hu => k175 hu a1
    let p13 := of_not_ne (fun hu => k29 p11 p12 hu)
    let p14 := fun hu => k130 hu p13
    let p15 := fun hu => k100 hu a1
    let p16 := fun hu => k197 hu p10 p14 p15
    let p17 := of_not_ne (fun hu => k17 hu p3 p16)
    let p18 := fun hu => k105 hu p17
    let p19 := fun hu => k79 hu a0
    let p20 := of_not_ne (fun hu => k7 p10 p19 hu)
    let p21 := fun hu => k72 p20 hu
    let p22 := of_not_ne (fun hu => k11 p18 hu p21)
    let p23 := fun hu => k70 p20 hu
    let p24 := of_not_ne (fun hu => k10 hu p15 p23)
    let p25 := fun hu => k96 p24 hu
    let p26 := of_not_ne (fun hu => k14 p25 hu p14)
    k103 p22 p26
  have k201 : c 30 = 1 → c 22 ≠ 0 → c 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k188 hu
    let p1 := fun hu => k150 hu a2
    let p2 := of_not_ne (fun hu => k22 p0 hu p1)
    let p3 := fun hu => k91 hu p2
    let p4 := fun hu => k195 hu a0 a1 a2
    let p5 := fun hu => k196 hu p4 a1 a2
    let p6 := fun hu => k175 hu a0
    let p7 := of_not_ne (fun hu => k29 p5 p6 hu)
    let p8 := fun hu => k130 hu p7
    let p9 := fun hu => k100 hu a0
    let p10 := fun hu => k198 hu p8 p9 p2
    let p11 := fun hu => k200 hu a0 a1 a2
    let p12 := of_not_ne (fun hu => k26 p10 p11 hu)
    let p13 := fun hu => k95 hu p12
    let p14 := of_not_ne (fun hu => k8 hu p3 p13)
    let p15 := fun hu => k85 p14 hu
    let p16 := fun hu => k146 hu a2
    let p17 := of_not_ne (fun hu => k19 p15 hu p16)
    let p18 := fun hu => k109 hu p17
    let p19 := fun hu => k116 hu p12
    let p20 := of_not_ne (fun hu => k12 hu p18 p19)
    let p21 := fun hu => k117 p20 hu
    let p22 := of_not_ne (fun hu => k32 p21 hu p4)
    let p23 := fun hu => k162 hu p22
    let p24 := fun hu => k111 p20 hu
    let p25 := fun hu => k189 hu
    let p26 := fun hu => k181 hu a2
    let p27 := of_not_ne (fun hu => k31 p25 hu p26)
    let p28 := fun hu => k169 hu p27
    let p29 := fun hu => k199 hu p18 p4 a1 p28
    let p30 := fun hu => k80 hu p12
    let p31 := of_not_ne (fun hu => k7 p29 hu p30)
    let p32 := fun hu => k76 p31 hu
    let p33 := of_not_ne (fun hu => k24 p24 p32 hu)
    let p34 := fun hu => k158 p33 hu
    k25 a1 p23 p34
  have k202 : c 5 = 1 → c 22 ≠ 0 → c 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k188 hu
    let p1 := fun hu => k150 hu a2
    let p2 := of_not_ne (fun hu => k22 p0 hu p1)
    let p3 := fun hu => k91 hu p2
    let p4 := fun hu => k201 hu a1 a2
    let p5 := fun hu => k184 hu a2
    let p6 := of_not_ne (fun hu => k34 hu p4 p5)
    let p7 := fun hu => k99 hu p6
    let p8 := fun hu => k69 a0 hu
    let p9 := of_not_ne (fun hu => k10 p7 p8 hu)
    let p10 := fun hu => k98 p9 hu
    let p11 := fun hu => k198 hu p10 p8 p2
    let p12 := fun hu => k79 a0 hu
    let p13 := of_not_ne (fun hu => k26 p11 p12 hu)
    let p14 := fun hu => k95 hu p13
    let p15 := of_not_ne (fun hu => k8 hu p3 p14)
    let p16 := fun hu => k85 p15 hu
    let p17 := fun hu => k146 hu a2
    let p18 := of_not_ne (fun hu => k19 p16 hu p17)
    let p19 := fun hu => k109 hu p18
    let p20 := fun hu => k116 hu p13
    let p21 := of_not_ne (fun hu => k12 hu p19 p20)
    let p22 := fun hu => k117 p21 hu
    let p23 := fun hu => k174 hu p6
    let p24 := fun hu => k142 p18 hu
    let p25 := of_not_ne (fun hu => k29 p23 p24 hu)
    let p26 := fun hu => k173 p25 hu
    let p27 := of_not_ne (fun hu => k32 p22 hu p26)
    let p28 := fun hu => k162 hu p27
    let p29 := fun hu => k111 p21 hu
    let p30 := fun hu => k76 a0 hu
    let p31 := of_not_ne (fun hu => k24 p29 p30 hu)
    let p32 := fun hu => k158 p31 hu
    k25 a1 p28 p32
  have k203 : c 15 = 1 → c 5 = 0 → c 26 ≠ 0 → c 22 ≠ 0 → c 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k142 a0 hu
    let p1 := of_not_ne (fun hu => k29 a2 p0 hu)
    let p2 := fun hu => k109 hu a0
    let p3 := of_not_ne (fun hu => k199 a1 p2 hu a3 a4)
    k173 p1 p3
  have k204 : c 22 ≠ 0 → c 33 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k202 hu a0 a1
    let p1 := fun hu => k201 hu a0 a1
    let p2 := fun hu => k184 hu a1
    let p3 := of_not_ne (fun hu => k34 hu p1 p2)
    let p4 := fun hu => k166 hu p3
    let p5 := fun hu => k189 hu
    let p6 := fun hu => k181 hu a1
    let p7 := of_not_ne (fun hu => k31 p5 hu p6)
    let p8 := fun hu => k164 hu p7
    let p9 := of_not_ne (fun hu => k27 p4 p8 hu)
    let p10 := fun hu => k83 hu p9
    let p11 := of_not_ne (fun hu => k7 hu p0 p10)
    let p12 := fun hu => k174 hu p3
    let p13 := fun hu => k169 hu p7
    let p14 := fun hu => k203 hu p11 p12 a0 p13
    let p15 := fun hu => k146 hu a1
    let p16 := of_not_ne (fun hu => k19 hu p14 p15)
    let p17 := fun hu => k108 hu p16
    let p18 := fun hu => k78 p11 hu
    let p19 := fun hu => k85 hu p16
    let p20 := fun hu => k188 hu
    let p21 := fun hu => k150 hu a1
    let p22 := of_not_ne (fun hu => k22 p20 hu p21)
    let p23 := fun hu => k91 hu p22
    let p24 := of_not_ne (fun hu => k8 p19 p23 hu)
    let p25 := fun hu => k95 p24 hu
    let p26 := of_not_ne (fun hu => k26 p18 hu p25)
    let p27 := fun hu => k115 hu p26
    let p28 := fun hu => k75 p11 hu
    let p29 := fun hu => k84 p11 hu
    let p30 := of_not_ne (fun hu => k28 p29 p13 hu)
    let p31 := fun hu => k160 hu p30
    let p32 := of_not_ne (fun hu => k25 a0 hu p31)
    let p33 := fun hu => k157 hu p32
    let p34 := of_not_ne (fun hu => k24 p28 p33 hu)
    let p35 := fun hu => k113 hu p34
    k12 p17 p27 p35
  have k205 : c 4 = 2 → c 20 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k192 hu
    let p1 := fun hu => k63 a0 hu
    let p2 := of_not_ne (fun hu => k16 hu p0 p1)
    let p3 := fun hu => k132 p2 hu
    let p4 := fun hu => k190 hu
    let p5 := fun hu => k67 a0 hu
    let p6 := of_not_ne (fun hu => k36 p4 hu p5)
    let p7 := fun hu => k153 hu p6
    k23 p3 p7 a1
  have k206 : c 5 = 0 → c 25 ≠ 2 → c 21 ≠ 1 → c 22 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k84 a0 hu
    let p1 := of_not_ne (fun hu => k28 p0 hu a1)
    let p2 := fun hu => k159 hu p1
    let p3 := fun hu => k75 a0 hu
    let p4 := of_not_ne (fun hu => k24 p3 a2 hu)
    let p5 := fun hu => k158 p4 hu
    k25 a3 p2 p5
  have k207 : c 15 = 0 → c 26 ≠ 0 → c 21 ≠ 1 → c 5 ≠ 1 → c 22 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k85 hu a0
    let p1 := fun hu => k188 hu
    let p2 := fun hu => k144 a0 hu
    let p3 := fun hu => k204 a4 hu
    let p4 := of_not_ne (fun hu => k37 p2 hu p3)
    let p5 := fun hu => k149 hu p4
    let p6 := of_not_ne (fun hu => k22 p1 p5 hu)
    let p7 := fun hu => k92 hu p6
    let p8 := of_not_ne (fun hu => k8 p0 hu p7)
    let p9 := fun hu => k89 p8 hu
    let p10 := fun hu => k189 hu
    let p11 := fun hu => k180 hu p4
    let p12 := of_not_ne (fun hu => k31 p10 p11 hu)
    let p13 := fun hu => k170 hu p12
    let p14 := fun hu => k206 hu p13 a2 a4
    let p15 := of_not_ne (fun hu => k7 p14 a3 hu)
    let p16 := fun hu => k74 p15 hu
    let p17 := of_not_ne (fun hu => k21 hu p9 p16)
    let p18 := fun hu => k136 hu p17
    let p19 := fun hu => k140 hu p6
    let p20 := of_not_ne (fun hu => k17 p18 hu p19)
    let p21 := fun hu => k106 hu p20
    let p22 := fun hu => k72 p15 hu
    let p23 := of_not_ne (fun hu => k11 hu p21 p22)
    let p24 := fun hu => k102 p23 hu
    let p25 := fun hu => k187 hu
    let p26 := fun hu => k134 p20 hu
    let p27 := of_not_ne (fun hu => k20 p25 p26 hu)
    let p28 := fun hu => k127 hu p27
    let p29 := of_not_ne (fun hu => k14 p24 hu p28)
    let p30 := fun hu => k97 hu p29
    let p31 := fun hu => k70 p15 hu
    let p32 := of_not_ne (fun hu => k10 hu p30 p31)
    let p33 := fun hu => k99 p32 hu
    let p34 := fun hu => k183 hu p4
    let p35 := fun hu => k129 p29 hu
    let p36 := of_not_ne (fun hu => k29 a1 p35 hu)
    let p37 := fun hu => k176 p36 hu
    k34 p33 p34 p37
  have k208 : c 5 = 2 → c 12 ≠ 1 → c 6 ≠ 2 → c 23 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k80 a0 hu
    let p1 := of_not_ne (fun hu => k26 hu a3 p0)
    let p2 := fun hu => k93 hu p1
    let p3 := of_not_ne (fun hu => k8 p2 hu a2)
    let p4 := fun hu => k89 p3 hu
    let p5 := fun hu => k74 a0 hu
    let p6 := of_not_ne (fun hu => k21 hu p4 p5)
    let p7 := fun hu => k136 hu p6
    let p8 := fun hu => k188 hu
    let p9 := fun hu => k91 p3 hu
    let p10 := of_not_ne (fun hu => k22 p8 p9 hu)
    let p11 := fun hu => k140 hu p10
    let p12 := of_not_ne (fun hu => k17 p7 hu p11)
    let p13 := fun hu => k106 hu p12
    let p14 := fun hu => k72 a0 hu
    let p15 := of_not_ne (fun hu => k11 hu p13 p14)
    let p16 := fun hu => k102 p15 hu
    let p17 := fun hu => k187 hu
    let p18 := fun hu => k134 p12 hu
    let p19 := of_not_ne (fun hu => k20 p17 p18 hu)
    let p20 := fun hu => k127 hu p19
    k14 p16 a1 p20
  have k209 : c 26 ≠ 0 → c 9 = 1 → c 5 ≠ 1 → c 22 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k189 hu
    let p1 := fun hu => k112 a1 hu
    let p2 := fun hu => k207 hu a0 p1 a2 a3
    let p3 := fun hu => k109 a1 hu
    let p4 := of_not_ne (fun hu => k19 p2 p3 hu)
    let p5 := fun hu => k143 p4 hu
    let p6 := of_not_ne (fun hu => k29 a0 hu p5)
    let p7 := fun hu => k129 hu p6
    let p8 := fun hu => k87 hu p4
    let p9 := fun hu => k115 a1 hu
    let p10 := fun hu => k208 hu p7 p8 p9
    let p11 := of_not_ne (fun hu => k7 hu a2 p10)
    let p12 := of_not_ne (fun hu => k206 p11 hu p1 a3)
    let p13 := fun hu => k170 p12 hu
    let p14 := of_not_ne (fun hu => k31 p0 hu p13)
    let p15 := fun hu => k180 p14 hu
    let p16 := fun hu => k204 a3 hu
    let p17 := of_not_ne (fun hu => k37 hu p15 p16)
    let p18 := fun hu => k182 hu p17
    let p19 := fun hu => k175 p6 hu
    let p20 := fun hu => k81 p11 hu
    let p21 := fun hu => k164 hu p14
    let p22 := of_not_ne (fun hu => k27 p20 p21 hu)
    let p23 := fun hu => k168 p22 hu
    k34 p18 p19 p23
  have k210 : c 9 = 1 → c 5 ≠ 1 → c 22 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k187 hu
    let p1 := of_not_ne (fun hu => k209 hu a0 a1 a2)
    let p2 := fun hu => k171 p1 hu
    let p3 := fun hu => k118 a0 hu
    let p4 := of_not_ne (fun hu => k32 p2 p3 hu)
    let p5 := fun hu => k148 hu p4
    let p6 := of_not_ne (fun hu => k20 p0 hu p5)
    let p7 := fun hu => k126 hu p6
    let p8 := fun hu => k141 hu p1
    let p9 := fun hu => k109 a0 hu
    let p10 := of_not_ne (fun hu => k19 p8 p9 hu)
    let p11 := fun hu => k87 hu p10
    let p12 := fun hu => k115 a0 hu
    let p13 := fun hu => k208 hu p7 p11 p12
    let p14 := of_not_ne (fun hu => k7 hu a1 p13)
    let p15 := fun hu => k81 p14 hu
    let p16 := fun hu => k189 hu
    let p17 := fun hu => k112 a0 hu
    let p18 := of_not_ne (fun hu => k206 p14 hu p17 a2)
    let p19 := fun hu => k170 p18 hu
    let p20 := of_not_ne (fun hu => k31 p16 hu p19)
    let p21 := fun hu => k164 hu p20
    let p22 := fun hu => k174 p1 hu
    let p23 := fun hu => k68 p14 hu
    let p24 := fun hu => k128 hu p1
    let p25 := of_not_ne (fun hu => k14 p24 p7 hu)
    let p26 := fun hu => k98 hu p25
    let p27 := of_not_ne (fun hu => k10 p23 hu p26)
    let p28 := fun hu => k100 p27 hu
    let p29 := of_not_ne (fun hu => k34 p22 p28 hu)
    let p30 := fun hu => k168 hu p29
    k27 p15 p21 p30
  have k211 : c 30 = 1 → c 12 ≠ 1 → c 26 ≠ 2 → c 7 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k175 hu a0
    let p1 := of_not_ne (fun hu => k29 hu p0 a2)
    let p2 := fun hu => k128 hu p1
    let p3 := fun hu => k100 hu a0
    let p4 := of_not_ne (fun hu => k10 a3 p3 hu)
    let p5 := fun hu => k98 p4 hu
    k14 p2 a1 p5
  have k212 : c 26 = 0 → c 30 ≠ 1 → c 12 ≠ 1 → c 29 ≠ 0 → c 5 = 0 → c 22 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k189 hu
    let p1 := fun hu => k81 a4 hu
    let p2 := fun hu => k174 a0 hu
    let p3 := of_not_ne (fun hu => k34 p2 a1 hu)
    let p4 := fun hu => k168 hu p3
    let p5 := of_not_ne (fun hu => k27 p1 hu p4)
    let p6 := fun hu => k164 p5 hu
    let p7 := of_not_ne (fun hu => k31 p0 p6 hu)
    let p8 := fun hu => k170 hu p7
    let p9 := of_not_ne (fun hu => k206 a4 p8 hu a5)
    let p10 := fun hu => k187 hu
    let p11 := fun hu => k128 hu a0
    let p12 := of_not_ne (fun hu => k14 p11 a2 hu)
    let p13 := fun hu => k127 p12 hu
    let p14 := of_not_ne (fun hu => k20 p10 hu p13)
    let p15 := fun hu => k147 p14 hu
    let p16 := of_not_ne (fun hu => k32 a3 p15 hu)
    let p17 := fun hu => k163 hu p16
    let p18 := of_not_ne (fun hu => k25 a5 hu p17)
    k157 p9 p18
  have k213 : c 12 ≠ 1 → c 29 ≠ 0 → c 26 ≠ 2 → c 5 = 0 → c 22 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k189 hu
    let p1 := fun hu => k68 a3 hu
    let p2 := fun hu => k211 hu a0 a2 p1
    let p3 := fun hu => k212 hu p2 a0 a1 a3 a4
    let p4 := of_not_ne (fun hu => k29 p3 hu a2)
    let p5 := fun hu => k172 p4 hu
    let p6 := of_not_ne (fun hu => k32 a1 p5 hu)
    let p7 := fun hu => k163 hu p6
    let p8 := of_not_ne (fun hu => k25 a4 hu p7)
    let p9 := fun hu => k157 hu p8
    let p10 := of_not_ne (fun hu => k206 a3 hu p9 a4)
    let p11 := fun hu => k170 p10 hu
    let p12 := of_not_ne (fun hu => k31 p0 hu p11)
    let p13 := fun hu => k180 p12 hu
    let p14 := fun hu => k204 a4 hu
    let p15 := of_not_ne (fun hu => k37 hu p13 p14)
    let p16 := fun hu => k182 hu p15
    let p17 := fun hu => k81 a3 hu
    let p18 := fun hu => k164 hu p12
    let p19 := of_not_ne (fun hu => k27 p17 p18 hu)
    let p20 := fun hu => k168 p19 hu
    k34 p16 p2 p20
  have k214 : c 15 = 2 → c 5 = 0 → c 9 ≠ 1 → c 22 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k81 a1 hu
    let p1 := fun hu => k110 hu a0
    let p2 := of_not_ne (fun hu => k12 hu a2 p1)
    let p3 := fun hu => k117 p2 hu
    let p4 := fun hu => k143 a0 hu
    let p5 := of_not_ne (fun hu => k213 hu p3 p4 a1 a3)
    let p6 := fun hu => k129 p5 hu
    let p7 := of_not_ne (fun hu => k29 hu p6 p4)
    let p8 := fun hu => k174 p7 hu
    let p9 := fun hu => k68 a1 hu
    let p10 := fun hu => k97 hu p5
    let p11 := of_not_ne (fun hu => k10 p9 p10 hu)
    let p12 := fun hu => k101 p11 hu
    let p13 := of_not_ne (fun hu => k34 p8 hu p12)
    let p14 := fun hu => k167 hu p13
    let p15 := of_not_ne (fun hu => k27 p0 p14 hu)
    let p16 := fun hu => k189 hu
    let p17 := fun hu => k187 hu
    let p18 := fun hu => k126 p5 hu
    let p19 := of_not_ne (fun hu => k20 p17 p18 hu)
    let p20 := fun hu => k148 p19 hu
    let p21 := of_not_ne (fun hu => k199 a1 a2 p20 a3 hu)
    let p22 := fun hu => k169 p21 hu
    let p23 := of_not_ne (fun hu => k31 p16 p22 hu)
    k165 p15 p23
  have k215 : c 33 = 1 → c 15 ≠ 2 → c 23 ≠ 0 → c 9 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k145 hu a0
    let p1 := of_not_ne (fun hu => k19 hu p0 a1)
    let p2 := fun hu => k85 hu p1
    let p3 := fun hu => k188 hu
    let p4 := fun hu => k149 hu a0
    let p5 := of_not_ne (fun hu => k22 p3 p4 hu)
    let p6 := fun hu => k92 hu p5
    let p7 := of_not_ne (fun hu => k8 p2 hu p6)
    let p8 := fun hu => k94 p7 hu
    let p9 := fun hu => k108 hu p1
    let p10 := of_not_ne (fun hu => k12 p9 a3 hu)
    let p11 := fun hu => k116 p10 hu
    k26 a2 p8 p11
  have k216 : c 30 ≠ 1 → c 26 ≠ 1 → c 30 ≠ 0 → c 5 = 0 → c 22 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k34 a2 a0 hu)
    let p1 := fun hu => k176 hu p0
    let p2 := of_not_ne (fun hu => k29 hu a1 p1)
    let p3 := fun hu => k68 a3 hu
    let p4 := fun hu => k101 hu p0
    let p5 := of_not_ne (fun hu => k10 p3 hu p4)
    let p6 := fun hu => k97 p5 hu
    let p7 := fun hu => k171 p2 hu
    k212 p2 a0 p6 p7 a3 a4
  have k217 : c 25 ≠ 1 → c 5 = 0 → c 9 ≠ 1 → c 22 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k199 a1 a2 hu a3 a0)
    let p1 := fun hu => k33 hu p0
    let p2 := fun hu => k173 hu p0
    let p3 := of_not_ne (fun hu => k213 hu p1 p2 a1 a3)
    let p4 := fun hu => k187 hu
    let p5 := fun hu => k148 hu p0
    let p6 := of_not_ne (fun hu => k20 p4 hu p5)
    k126 p3 p6
  have k218 : c 5 = 0 → c 9 ≠ 1 → c 22 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k81 a0 hu
    let p1 := fun hu => k189 hu
    let p2 := of_not_ne (fun hu => k217 hu a0 a1 a2)
    let p3 := fun hu => k169 p2 hu
    let p4 := of_not_ne (fun hu => k31 p1 p3 hu)
    let p5 := fun hu => k165 hu p4
    let p6 := of_not_ne (fun hu => k27 p0 hu p5)
    let p7 := fun hu => k214 hu a0 a1 a2
    let p8 := fun hu => k78 a0 hu
    let p9 := fun hu => k215 hu p7 p8 a1
    let p10 := fun hu => k204 a2 hu
    let p11 := of_not_ne (fun hu => k37 hu p9 p10)
    let p12 := fun hu => k144 hu p11
    let p13 := of_not_ne (fun hu => k19 p12 hu p7)
    let p14 := fun hu => k142 p13 hu
    let p15 := fun hu => k182 hu p11
    let p16 := of_not_ne (fun hu => k216 hu p14 p15 a0 a2)
    k167 p6 p16
  have k219 : c 14 = 1 → c 6 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k137 a0 hu
    let p1 := of_not_ne (fun hu => k21 hu p0 a2)
    let p2 := fun hu => k88 hu p1
    let p3 := fun hu => k188 hu
    let p4 := fun hu => k139 a0 hu
    let p5 := of_not_ne (fun hu => k22 p3 p4 hu)
    let p6 := fun hu => k92 hu p5
    k8 p2 a1 p6
  have k220 : c 29 = 2 → c 5 ≠ 1 → c 22 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k210 hu a1 a2
    let p1 := fun hu => k119 hu a0
    let p2 := of_not_ne (fun hu => k12 hu p0 p1)
    let p3 := fun hu => k111 p2 hu
    let p4 := fun hu => k163 hu a0
    let p5 := of_not_ne (fun hu => k25 a2 hu p4)
    let p6 := fun hu => k157 hu p5
    let p7 := fun hu => k218 hu p0 a2
    let p8 := of_not_ne (fun hu => k7 p7 a1 hu)
    let p9 := fun hu => k77 p8 hu
    k24 p3 p6 p9
  have k221 : c 16 = 2 → c 12 ≠ 0 → c 14 ≠ 1 → c 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k135 hu a0
    let p1 := of_not_ne (fun hu => k17 hu a2 p0)
    let p2 := fun hu => k105 hu p1
    let p3 := fun hu => k127 hu a0
    let p4 := of_not_ne (fun hu => k14 a1 hu p3)
    let p5 := fun hu => k103 hu p4
    k11 p2 p5 a3
  have k222 : c 12 ≠ 0 → c 14 ≠ 1 → c 26 ≠ 1 → c 29 ≠ 2 → c 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k187 hu
    let p1 := fun hu => k221 hu a0 a1 a4
    let p2 := of_not_ne (fun hu => k20 p0 hu p1)
    let p3 := fun hu => k147 p2 hu
    let p4 := of_not_ne (fun hu => k32 hu p3 a3)
    let p5 := fun hu => k171 hu p4
    let p6 := fun hu => k126 hu p2
    let p7 := of_not_ne (fun hu => k14 a0 p6 hu)
    let p8 := fun hu => k130 p7 hu
    k29 p5 a2 p8
  have k223 : c 15 = 1 → c 30 ≠ 0 → c 29 ≠ 2 → c 17 ≠ 2 → c 8 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k86 hu a0
    let p1 := fun hu => k219 hu p0 a3
    let p2 := fun hu => k142 a0 hu
    let p3 := of_not_ne (fun hu => k222 hu p1 p2 a2 a4)
    let p4 := fun hu => k96 hu p3
    let p5 := of_not_ne (fun hu => k10 p4 hu a5)
    let p6 := fun hu => k100 p5 hu
    let p7 := fun hu => k128 p3 hu
    let p8 := of_not_ne (fun hu => k29 p7 p2 hu)
    let p9 := fun hu => k176 p8 hu
    k34 a1 p6 p9
  have k224 : c 15 = 2 → c 29 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 8 ≠ 2 → c 9 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k110 hu a0
    let p1 := of_not_ne (fun hu => k12 hu a5 p0)
    let p2 := fun hu => k114 p1 hu
    let p3 := of_not_ne (fun hu => k26 p2 hu a2)
    let p4 := fun hu => k94 hu p3
    let p5 := fun hu => k219 hu p4 a3
    let p6 := fun hu => k117 p1 hu
    let p7 := of_not_ne (fun hu => k32 p6 hu a1)
    let p8 := fun hu => k172 hu p7
    let p9 := of_not_ne (fun hu => k222 hu p5 p8 a1 a4)
    let p10 := fun hu => k143 a0 hu
    let p11 := of_not_ne (fun hu => k29 hu p8 p10)
    k128 p9 p11
  have k225 : c 15 = 0 → c 6 ≠ 1 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k188 hu
    let p1 := fun hu => k144 a0 hu
    let p2 := of_not_ne (fun hu => k37 p1 hu a2)
    let p3 := fun hu => k149 hu p2
    let p4 := fun hu => k85 hu a0
    let p5 := of_not_ne (fun hu => k8 p4 a1 hu)
    let p6 := fun hu => k92 p5 hu
    k22 p0 p3 p6
  have k226 : c 15 = 1 → c 29 ≠ 2 → c 17 ≠ 2 → c 8 ≠ 2 → c 7 ≠ 2 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k223 a0 hu a1 a2 a3 a4)
    let p1 := fun hu => k145 a0 hu
    let p2 := of_not_ne (fun hu => k37 hu p1 a5)
    k182 p0 p2
  have k227 : c 5 ≠ 1 → c 22 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k210 hu a0 a1
    let p1 := fun hu => k218 hu p0 a1
    let p2 := of_not_ne (fun hu => k7 p1 a0 hu)
    let p3 := fun hu => k220 hu a0 a1
    let p4 := fun hu => k74 p2 hu
    let p5 := fun hu => k72 p2 hu
    let p6 := fun hu => k70 p2 hu
    let p7 := fun hu => k204 a1 hu
    let p8 := fun hu => k226 hu p3 p4 p5 p6 p7
    let p9 := fun hu => k80 p2 hu
    let p10 := fun hu => k224 hu p3 p9 p4 p5 p0
    let p11 := of_not_ne (fun hu => k19 hu p8 p10)
    let p12 := of_not_ne (fun hu => k225 p11 hu p7)
    let p13 := fun hu => k9 p12 hu
    let p14 := fun hu => k94 p12 hu
    let p15 := of_not_ne (fun hu => k208 p2 hu p13 p14)
    let p16 := fun hu => k97 hu p15
    let p17 := of_not_ne (fun hu => k10 hu p16 p6)
    let p18 := fun hu => k99 p17 hu
    let p19 := fun hu => k144 p11 hu
    let p20 := of_not_ne (fun hu => k37 p19 hu p7)
    let p21 := fun hu => k183 hu p20
    let p22 := fun hu => k141 p11 hu
    let p23 := fun hu => k129 p15 hu
    let p24 := of_not_ne (fun hu => k29 p22 p23 hu)
    let p25 := fun hu => k176 p24 hu
    k34 p18 p21 p25
  have k228 : c 15 = 0 → c 22 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k227 hu a1)
    let p1 := fun hu => k71 p0 hu
    let p2 := fun hu => k69 p0 hu
    let p3 := fun hu => k82 p0 hu
    let p4 := fun hu => k189 hu
    let p5 := fun hu => k144 a0 hu
    let p6 := fun hu => k204 a1 hu
    let p7 := of_not_ne (fun hu => k37 p5 hu p6)
    let p8 := fun hu => k180 hu p7
    let p9 := of_not_ne (fun hu => k31 p4 p8 hu)
    let p10 := fun hu => k165 hu p9
    let p11 := of_not_ne (fun hu => k27 hu p3 p10)
    let p12 := fun hu => k166 p11 hu
    let p13 := fun hu => k183 hu p7
    let p14 := of_not_ne (fun hu => k34 p12 p13 hu)
    let p15 := fun hu => k101 hu p14
    let p16 := of_not_ne (fun hu => k10 hu p2 p15)
    let p17 := fun hu => k96 p16 hu
    let p18 := fun hu => k141 a0 hu
    let p19 := fun hu => k176 hu p14
    let p20 := of_not_ne (fun hu => k29 p18 hu p19)
    let p21 := fun hu => k129 hu p20
    let p22 := of_not_ne (fun hu => k14 p17 p21 hu)
    let p23 := fun hu => k104 hu p22
    let p24 := of_not_ne (fun hu => k11 hu p1 p23)
    let p25 := fun hu => k105 p24 hu
    let p26 := fun hu => k187 hu
    let p27 := fun hu => k127 p22 hu
    let p28 := of_not_ne (fun hu => k20 p26 hu p27)
    let p29 := fun hu => k134 hu p28
    let p30 := fun hu => k188 hu
    let p31 := of_not_ne (fun hu => k225 a0 hu p6)
    let p32 := fun hu => k91 p31 hu
    let p33 := of_not_ne (fun hu => k22 p30 p32 hu)
    let p34 := fun hu => k140 hu p33
    k17 p25 p29 p34
  have k229 : c 29 = 1 → c 9 ≠ 2 → c 22 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k118 hu a0
    let p1 := of_not_ne (fun hu => k12 hu p0 a1)
    let p2 := fun hu => k111 p1 hu
    let p3 := of_not_ne (fun hu => k227 hu a2)
    let p4 := fun hu => k76 p3 hu
    let p5 := fun hu => k162 hu a0
    let p6 := of_not_ne (fun hu => k25 a2 p5 hu)
    let p7 := fun hu => k158 hu p6
    k24 p2 p4 p7
  have k230 : c 12 = 2 → c 14 ≠ 2 → c 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k104 hu a0
    let p1 := of_not_ne (fun hu => k11 hu a2 p0)
    let p2 := fun hu => k105 p1 hu
    let p3 := fun hu => k187 hu
    let p4 := fun hu => k127 a0 hu
    let p5 := of_not_ne (fun hu => k20 p3 hu p4)
    let p6 := fun hu => k134 hu p5
    k17 p2 p6 a1
  have k231 : c 12 = 1 → c 29 ≠ 1 → c 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k129 a0 hu
    let p1 := of_not_ne (fun hu => k29 hu p0 a2)
    let p2 := fun hu => k171 p1 hu
    let p3 := fun hu => k187 hu
    let p4 := fun hu => k126 a0 hu
    let p5 := of_not_ne (fun hu => k20 p3 p4 hu)
    let p6 := fun hu => k148 p5 hu
    k32 p2 a1 p6
  have k232 : c 14 = 2 → c 6 ≠ 2 → c 17 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k138 a0 hu
    let p1 := of_not_ne (fun hu => k21 hu a2 p0)
    let p2 := fun hu => k88 hu p1
    let p3 := fun hu => k188 hu
    let p4 := fun hu => k140 a0 hu
    let p5 := of_not_ne (fun hu => k22 p3 hu p4)
    let p6 := fun hu => k91 hu p5
    k8 p2 p6 a1
  have k233 : c 30 = 0 → c 22 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k166 hu a0
    let p1 := of_not_ne (fun hu => k227 hu a1)
    let p2 := fun hu => k82 p1 hu
    let p3 := of_not_ne (fun hu => k27 p0 p2 hu)
    let p4 := fun hu => k189 hu
    let p5 := fun hu => k182 a0 hu
    let p6 := fun hu => k204 a1 hu
    let p7 := of_not_ne (fun hu => k37 p5 hu p6)
    let p8 := fun hu => k180 hu p7
    let p9 := of_not_ne (fun hu => k31 p4 p8 hu)
    k165 p3 p9
  have k234 : c 12 ≠ 2 → c 30 = 2 → c 22 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k227 hu a2)
    let p1 := fun hu => k79 p0 hu
    let p2 := fun hu => k69 p0 hu
    let p3 := fun hu => k101 hu a1
    let p4 := of_not_ne (fun hu => k10 hu p2 p3)
    let p5 := fun hu => k96 p4 hu
    let p6 := of_not_ne (fun hu => k14 p5 hu a0)
    let p7 := fun hu => k176 hu a1
    let p8 := of_not_ne (fun hu => k231 p6 hu p7)
    let p9 := of_not_ne (fun hu => k229 p8 hu a2)
    let p10 := fun hu => k116 p9 hu
    let p11 := of_not_ne (fun hu => k26 hu p1 p10)
    let p12 := fun hu => k93 hu p11
    let p13 := fun hu => k228 hu a2
    let p14 := fun hu => k110 p9 hu
    let p15 := of_not_ne (fun hu => k19 p13 hu p14)
    let p16 := fun hu => k86 hu p15
    let p17 := of_not_ne (fun hu => k8 p12 p16 hu)
    let p18 := fun hu => k188 hu
    let p19 := fun hu => k198 p11 a0 p2 hu
    let p20 := of_not_ne (fun hu => k22 p18 p19 hu)
    k92 p17 p20
  have k235 : c 30 = 2 → c 22 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k227 hu a1)
    let p1 := fun hu => k79 p0 hu
    let p2 := of_not_ne (fun hu => k234 hu a0 a1)
    let p3 := fun hu => k71 p0 hu
    let p4 := of_not_ne (fun hu => k230 p2 hu p3)
    let p5 := fun hu => k73 p0 hu
    let p6 := of_not_ne (fun hu => k232 p4 hu p5)
    let p7 := fun hu => k95 p6 hu
    let p8 := of_not_ne (fun hu => k26 hu p1 p7)
    let p9 := fun hu => k114 hu p8
    let p10 := fun hu => k228 hu a1
    let p11 := fun hu => k87 p6 hu
    let p12 := of_not_ne (fun hu => k19 p10 hu p11)
    let p13 := fun hu => k109 hu p12
    let p14 := of_not_ne (fun hu => k12 p9 p13 hu)
    let p15 := fun hu => k15 hu p2
    let p16 := fun hu => k18 hu p4
    let p17 := fun hu => k142 p12 hu
    let p18 := fun hu => k104 hu p2
    let p19 := of_not_ne (fun hu => k222 p15 p16 p17 hu p18)
    k119 p14 p19
  have k236 : c 12 = 2 → c 22 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k227 hu a1)
    let p1 := fun hu => k79 p0 hu
    let p2 := fun hu => k71 p0 hu
    let p3 := of_not_ne (fun hu => k230 a0 hu p2)
    let p4 := fun hu => k73 p0 hu
    let p5 := of_not_ne (fun hu => k232 p3 hu p4)
    let p6 := fun hu => k95 p5 hu
    let p7 := of_not_ne (fun hu => k26 hu p1 p6)
    let p8 := fun hu => k114 hu p7
    let p9 := fun hu => k228 hu a1
    let p10 := fun hu => k87 p5 hu
    let p11 := of_not_ne (fun hu => k19 p9 hu p10)
    let p12 := fun hu => k109 hu p11
    let p13 := fun hu => k15 hu a0
    let p14 := fun hu => k187 hu
    let p15 := fun hu => k127 a0 hu
    let p16 := of_not_ne (fun hu => k20 p14 hu p15)
    let p17 := fun hu => k134 hu p16
    let p18 := fun hu => k233 hu a1
    let p19 := fun hu => k235 hu a1
    let p20 := of_not_ne (fun hu => k34 p18 hu p19)
    let p21 := fun hu => k175 hu p20
    let p22 := fun hu => k104 hu a0
    let p23 := of_not_ne (fun hu => k222 p13 p17 p21 hu p22)
    let p24 := fun hu => k119 hu p23
    k12 p8 p12 p24
  have k237 : c 9 ≠ 2 → c 9 ≠ 1 → c 22 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k229 hu a0 a2
    let p1 := of_not_ne (fun hu => k12 hu a1 a0)
    let p2 := fun hu => k117 p1 hu
    let p3 := of_not_ne (fun hu => k32 p2 p0 hu)
    let p4 := fun hu => k173 hu p3
    let p5 := fun hu => k231 hu p0 p4
    let p6 := fun hu => k236 hu a2
    let p7 := of_not_ne (fun hu => k14 hu p5 p6)
    let p8 := fun hu => k233 hu a2
    let p9 := fun hu => k235 hu a2
    let p10 := of_not_ne (fun hu => k34 p8 hu p9)
    let p11 := fun hu => k175 hu p10
    let p12 := of_not_ne (fun hu => k29 hu p11 p4)
    k128 p7 p12
  have k238 : c 15 = 1 → c 22 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k227 hu a1)
    let p1 := fun hu => k79 p0 hu
    let p2 := fun hu => k109 hu a0
    let p3 := of_not_ne (fun hu => k237 hu p2 a1)
    let p4 := fun hu => k116 p3 hu
    let p5 := of_not_ne (fun hu => k26 hu p1 p4)
    let p6 := fun hu => k93 hu p5
    let p7 := fun hu => k86 hu a0
    let p8 := of_not_ne (fun hu => k8 p6 p7 hu)
    let p9 := fun hu => k188 hu
    let p10 := fun hu => k236 hu a1
    let p11 := fun hu => k69 p0 hu
    let p12 := fun hu => k198 p5 p10 p11 hu
    let p13 := of_not_ne (fun hu => k22 p9 p12 hu)
    k92 p8 p13
  have k239 : c 22 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k228 hu a0
    let p1 := fun hu => k238 hu a0
    let p2 := of_not_ne (fun hu => k19 p0 p1 hu)
    let p3 := fun hu => k110 hu p2
    let p4 := fun hu => k229 hu p3 a0
    let p5 := fun hu => k143 p2 hu
    let p6 := fun hu => k231 hu p4 p5
    let p7 := fun hu => k236 hu a0
    let p8 := of_not_ne (fun hu => k14 hu p6 p7)
    let p9 := fun hu => k233 hu a0
    let p10 := fun hu => k235 hu a0
    let p11 := of_not_ne (fun hu => k34 p9 hu p10)
    let p12 := fun hu => k175 hu p11
    let p13 := of_not_ne (fun hu => k29 hu p12 p5)
    k128 p8 p13
  have k240 : c 27 = 0 → False := fun a0 =>
    let p0 := fun hu => k161 hu a0
    k239 p0
  have k241 : c 27 = 2 → c 1 ≠ 0 → c 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k193 hu
    let p1 := fun hu => k177 a0 hu
    let p2 := of_not_ne (fun hu => k35 hu p0 p1)
    let p3 := fun hu => k42 hu p2
    let p4 := of_not_ne (fun hu => k2 p3 hu a2)
    let p5 := fun hu => k44 p4 hu
    let p6 := fun hu => k179 a0 hu
    let p7 := of_not_ne (fun hu => k38 hu p5 p6)
    let p8 := fun hu => k60 hu p7
    let p9 := fun hu => k186 hu
    let p10 := fun hu => k40 p4 hu
    let p11 := of_not_ne (fun hu => k3 a1 p10 hu)
    let p12 := fun hu => k49 p11 hu
    k5 p8 p9 p12
  have k242 : c 1 ≠ 0 → c 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k240 hu
    let p1 := fun hu => k47 hu a1
    let p2 := fun hu => k241 hu a0 p1
    let p3 := of_not_ne (fun hu => k30 p0 hu p2)
    let p4 := fun hu => k178 p3 hu
    let p5 := fun hu => k64 hu p3
    let p6 := fun hu => k156 hu a1
    let p7 := fun hu => k205 hu p6
    let p8 := of_not_ne (fun hu => k6 hu p5 p7)
    let p9 := fun hu => k54 hu p8
    let p10 := fun hu => k185 hu
    let p11 := of_not_ne (fun hu => k4 p9 p10 hu)
    let p12 := fun hu => k58 p11 hu
    let p13 := of_not_ne (fun hu => k38 hu p4 p12)
    let p14 := fun hu => k43 hu p13
    let p15 := of_not_ne (fun hu => k2 p14 hu p1)
    let p16 := fun hu => k40 p15 hu
    let p17 := fun hu => k60 hu p13
    let p18 := fun hu => k186 hu
    let p19 := of_not_ne (fun hu => k5 p17 p18 hu)
    let p20 := fun hu => k49 hu p19
    k3 a0 p16 p20
  have k243 : c 35 = 2 → False := fun a0 =>
    let p0 := fun hu => k190 hu
    let p1 := of_not_ne (fun hu => k242 hu a0)
    let p2 := fun hu => k51 p1 hu
    let p3 := fun hu => k156 hu a0
    let p4 := of_not_ne (fun hu => k23 p2 hu p3)
    let p5 := fun hu => k153 p4 hu
    let p6 := fun hu => k50 p1 hu
    let p7 := fun hu => k191 hu
    let p8 := of_not_ne (fun hu => k13 p6 p7 hu)
    let p9 := fun hu => k125 p8 hu
    k36 p0 p5 p9
  have k244 : c 35 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k194 hu
    let p1 := fun hu => k243 hu
    k39 a0 p0 p1
  have k245 : c 0 = 0 → False := fun a0 =>
    let p0 := fun hu => k46 a0 hu
    k244 p0
  have k246 : c 20 = 0 → False := fun a0 =>
    let p0 := fun hu => k155 a0 hu
    k244 p0
  have k247 : c 20 = 1 → c 1 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k52 hu a0
    let p1 := of_not_ne (fun hu => k3 hu p0 a1)
    let p2 := fun hu => k50 p1 hu
    let p3 := fun hu => k191 hu
    let p4 := fun hu => k190 hu
    let p5 := fun hu => k153 a0 hu
    let p6 := of_not_ne (fun hu => k36 p4 p5 hu)
    let p7 := fun hu => k125 hu p6
    k13 p2 p3 p7
  have k248 : c 34 = 0 → False := fun a0 =>
    let p0 := fun hu => k192 hu
    let p1 := fun hu => k246 hu
    let p2 := fun hu => k60 hu a0
    let p3 := fun hu => k186 hu
    let p4 := of_not_ne (fun hu => k5 p2 p3 hu)
    let p5 := fun hu => k49 hu p4
    let p6 := fun hu => k247 hu p5
    let p7 := of_not_ne (fun hu => k23 p1 p6 hu)
    let p8 := fun hu => k133 hu p7
    let p9 := of_not_ne (fun hu => k16 hu p0 p8)
    let p10 := fun hu => k62 hu p9
    let p11 := fun hu => k190 hu
    let p12 := fun hu => k154 p7 hu
    let p13 := of_not_ne (fun hu => k36 p11 hu p12)
    let p14 := fun hu => k66 hu p13
    let p15 := fun hu => k57 hu a0
    let p16 := fun hu => k185 hu
    let p17 := of_not_ne (fun hu => k4 p15 p16 hu)
    let p18 := fun hu => k55 p17 hu
    k6 p10 p14 p18
  have k249 : c 34 = 1 → False := fun a0 =>
    let p0 := fun hu => k192 hu
    let p1 := fun hu => k246 hu
    let p2 := fun hu => k245 hu
    let p3 := fun hu => k44 hu a0
    let p4 := of_not_ne (fun hu => k2 p2 p3 hu)
    let p5 := fun hu => k41 p4 hu
    let p6 := fun hu => k247 hu p5
    let p7 := of_not_ne (fun hu => k23 p1 p6 hu)
    let p8 := fun hu => k133 hu p7
    let p9 := of_not_ne (fun hu => k16 hu p0 p8)
    let p10 := fun hu => k62 hu p9
    let p11 := fun hu => k190 hu
    let p12 := fun hu => k154 p7 hu
    let p13 := of_not_ne (fun hu => k36 p11 hu p12)
    let p14 := fun hu => k66 hu p13
    let p15 := fun hu => k240 hu
    let p16 := fun hu => k178 hu a0
    let p17 := of_not_ne (fun hu => k30 p15 p16 hu)
    let p18 := fun hu => k65 hu p17
    k6 p10 p14 p18
  have k250 : c 34 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k248 hu
    let p1 := fun hu => k249 hu
    k38 p0 p1 a0
  have k251 : c 0 = 2 → False := fun a0 =>
    let p0 := fun hu => k45 a0 hu
    k250 p0
  have k252 : c 2 = 2 → False := fun a0 =>
    let p0 := fun hu => k58 a0 hu
    k250 p0
  have k253 : c 3 = 2 → False := fun a0 =>
    let p0 := fun hu => k61 a0 hu
    k250 p0
  have k254 : c 27 = 2 → False := fun a0 =>
    let p0 := fun hu => k179 a0 hu
    k250 p0
  have k255 : c 0 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k245 hu
    let p1 := fun hu => k251 hu
    k2 p0 a0 p1
  have k256 : c 2 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k185 hu
    let p1 := fun hu => k252 hu
    k4 a0 p0 p1
  have k257 : c 3 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k186 hu
    let p1 := fun hu => k253 hu
    k5 a0 p0 p1
  have k258 : c 27 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k240 hu
    let p1 := fun hu => k254 hu
    k30 p0 a0 p1
  have k259 : c 1 = 1 → False := fun a0 =>
    let p0 := fun hu => k40 hu a0
    k255 p0
  have k260 : c 4 = 0 → False := fun a0 =>
    let p0 := fun hu => k54 hu a0
    k256 p0
  have k261 : c 1 = 0 → False := fun a0 =>
    let p0 := fun hu => k48 a0 hu
    k257 p0
  have k262 : c 4 = 1 → False := fun a0 =>
    let p0 := fun hu => k64 a0 hu
    k258 p0
  have k263 : c 1 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k261 hu
    let p1 := fun hu => k259 hu
    k3 p0 p1 a0
  have k264 : c 4 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k260 hu
    let p1 := fun hu => k262 hu
    k6 p0 p1 a0
  have k265 : c 20 = 2 → False := fun a0 =>
    let p0 := fun hu => k53 hu a0
    k263 p0
  have k266 : c 32 = 2 → False := fun a0 =>
    let p0 := fun hu => k67 hu a0
    k264 p0
  have k267 : False := 
    let p0 := fun hu => k246 hu
    let p1 := fun hu => k265 hu
    let p2 := of_not_ne (fun hu => k23 p0 hu p1)
    let p3 := fun hu => k190 hu
    let p4 := fun hu => k266 hu
    let p5 := of_not_ne (fun hu => k36 p3 hu p4)
    k153 p2 p5
  exact k267
