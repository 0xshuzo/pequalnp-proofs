import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27517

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

end PEqualNP.Outside.L_lib_27517

open PEqualNP.Outside.L_lib_27517 in
theorem PEqualNP.Outside.L_lib_27517 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 15), (0, 16), (0, 24), (1, 6), (1, 23), (1, 37), (2, 11), (2, 13), (2, 42), (3, 6), (3, 8), (3, 10), (3, 33), (4, 13), (4, 30), (4, 42), (5, 6), (5, 8), (5, 12), (5, 23), (6, 20), (7, 25), (7, 29), (7, 33), (7, 39), (8, 18), (8, 34), (9, 10), (9, 36), (9, 37), (10, 20), (10, 32), (11, 17), (11, 21), (11, 27), (11, 28), (11, 33), (11, 40), (12, 25), (12, 34), (12, 36), (13, 21), (13, 38), (14, 17), (14, 21), (14, 35), (14, 38), (15, 19), (15, 35), (15, 42), (16, 28), (16, 30), (16, 32), (17, 24), (18, 33), (18, 39), (18, 41), (19, 22), (19, 27), (19, 40), (20, 37), (22, 31), (22, 35), (22, 38), (23, 25), (23, 29), (24, 33), (24, 35), (25, 32), (26, 34), (26, 36), (26, 37), (27, 42), (28, 31), (29, 37), (30, 31), (30, 38), (31, 40), (32, 36), (34, 41), (37, 39), (37, 41)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 11) (col0 33) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 15), (0, 16), (0, 24), (1, 6), (1, 23), (1, 37), (2, 11), (2, 13), (2, 42), (3, 6), (3, 8), (3, 10), (3, 33), (4, 13), (4, 30), (4, 42), (5, 6), (5, 8), (5, 12), (5, 23), (6, 20), (7, 25), (7, 29), (7, 33), (7, 39), (8, 18), (8, 34), (9, 10), (9, 36), (9, 37), (10, 20), (10, 32), (11, 17), (11, 21), (11, 27), (11, 28), (11, 33), (11, 40), (12, 25), (12, 34), (12, 36), (13, 21), (13, 38), (14, 17), (14, 21), (14, 35), (14, 38), (15, 19), (15, 35), (15, 42), (16, 28), (16, 30), (16, 32), (17, 24), (18, 33), (18, 39), (18, 41), (19, 22), (19, 27), (19, 40), (20, 37), (22, 31), (22, 35), (22, 38), (23, 25), (23, 29), (24, 33), (24, 35), (25, 32), (26, 34), (26, 36), (26, 37), (27, 42), (28, 31), (29, 37), (30, 31), (30, 38), (31, 40), (32, 36), (34, 41), (37, 39), (37, 41)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 11) (col0 33) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 11 = 0 := perm_left (col0 11) (col0 33)
  have cv0 : c 33 = 1 := perm_right (col0 11) (col0 33) h_uv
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
  have ⟨e36, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e82 := (peel h).1
  have k0 : c 11 ≠ 0 → False := fun h => h cu0
  have k1 : c 33 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k10 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k11 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k12 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k13 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k14 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k15 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k16 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k17 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k18 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k19 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k20 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k21 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k22 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k23 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k24 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k25 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k26 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k27 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k28 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k30 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k31 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k32 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k33 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k34 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k35 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k36 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k37 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k38 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k39 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k40 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k41 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k42 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k43 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k44 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k45 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k46 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k47 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k48 : c 0 = 0 → c 4 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k49 : c 0 = 1 → c 4 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k50 : c 0 = 2 → c 4 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k51 : c 0 = 0 → c 15 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k52 : c 0 = 1 → c 15 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k53 : c 0 = 2 → c 15 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k54 : c 0 = 0 → c 16 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k55 : c 0 = 2 → c 16 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k56 : c 0 = 0 → c 24 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k57 : c 0 = 2 → c 24 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k58 : c 1 = 0 → c 6 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k59 : c 1 = 1 → c 6 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k60 : c 1 = 2 → c 6 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k61 : c 1 = 0 → c 23 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k62 : c 1 = 1 → c 23 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k63 : c 1 = 2 → c 23 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k64 : c 1 = 0 → c 37 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k65 : c 1 = 1 → c 37 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k66 : c 1 = 2 → c 37 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k67 : c 2 = 0 → c 11 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k68 : c 2 = 1 → c 13 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k69 : c 2 = 2 → c 13 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k70 : c 2 = 1 → c 42 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k71 : c 2 = 2 → c 42 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k72 : c 3 = 0 → c 6 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k73 : c 3 = 2 → c 6 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k74 : c 3 = 0 → c 8 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k75 : c 3 = 2 → c 8 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k76 : c 3 = 0 → c 10 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k77 : c 3 = 2 → c 10 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k78 : c 3 = 1 → c 33 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k79 : c 4 = 0 → c 13 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k80 : c 4 = 1 → c 13 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k81 : c 4 = 2 → c 13 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k82 : c 4 = 0 → c 30 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k83 : c 4 = 1 → c 30 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k84 : c 4 = 2 → c 30 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k85 : c 4 = 0 → c 42 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k86 : c 4 = 1 → c 42 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k87 : c 4 = 2 → c 42 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k88 : c 5 = 0 → c 6 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k89 : c 5 = 1 → c 6 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k90 : c 5 = 2 → c 6 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k91 : c 5 = 0 → c 8 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k92 : c 5 = 1 → c 8 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k93 : c 5 = 2 → c 8 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k94 : c 5 = 0 → c 12 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k95 : c 5 = 1 → c 12 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k96 : c 5 = 2 → c 12 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k97 : c 5 = 0 → c 23 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k98 : c 5 = 1 → c 23 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k99 : c 5 = 2 → c 23 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k100 : c 6 = 0 → c 20 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k101 : c 6 = 1 → c 20 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k102 : c 6 = 2 → c 20 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k103 : c 7 = 0 → c 25 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k104 : c 7 = 2 → c 25 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k105 : c 7 = 0 → c 29 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k106 : c 7 = 2 → c 29 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k107 : c 7 = 1 → c 33 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k108 : c 7 = 0 → c 39 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k109 : c 7 = 2 → c 39 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k110 : c 8 = 0 → c 18 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k111 : c 8 = 2 → c 18 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k112 : c 8 = 0 → c 34 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k113 : c 8 = 1 → c 34 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k114 : c 8 = 2 → c 34 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k115 : c 9 = 0 → c 10 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k116 : c 9 = 1 → c 10 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k117 : c 9 = 2 → c 10 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k118 : c 9 = 0 → c 36 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k119 : c 9 = 1 → c 36 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k120 : c 9 = 2 → c 36 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k121 : c 9 = 0 → c 37 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k122 : c 9 = 2 → c 37 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k123 : c 10 = 0 → c 20 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k124 : c 10 = 1 → c 20 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k125 : c 10 = 2 → c 20 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k126 : c 10 = 0 → c 32 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k127 : c 10 = 2 → c 32 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k128 : c 11 = 0 → c 17 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k129 : c 11 = 0 → c 21 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k130 : c 11 = 0 → c 27 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k131 : c 11 = 0 → c 28 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k132 : c 11 = 0 → c 40 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k133 : c 12 = 0 → c 25 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k134 : c 12 = 1 → c 25 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k135 : c 12 = 2 → c 25 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k136 : c 12 = 0 → c 34 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k137 : c 12 = 1 → c 34 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k138 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k139 : c 12 = 0 → c 36 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k140 : c 12 = 1 → c 36 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k141 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k142 : c 13 = 1 → c 21 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k143 : c 13 = 2 → c 21 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k144 : c 13 = 0 → c 38 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k145 : c 13 = 1 → c 38 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k146 : c 13 = 2 → c 38 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k147 : c 14 = 1 → c 17 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k148 : c 14 = 1 → c 21 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k149 : c 14 = 2 → c 21 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k150 : c 14 = 0 → c 35 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k151 : c 14 = 1 → c 35 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k152 : c 14 = 2 → c 35 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k153 : c 14 = 0 → c 38 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k154 : c 14 = 2 → c 38 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k155 : c 15 = 0 → c 19 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k156 : c 15 = 1 → c 19 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k157 : c 15 = 2 → c 19 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k158 : c 15 = 0 → c 35 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k159 : c 15 = 1 → c 35 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k160 : c 15 = 2 → c 35 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k161 : c 15 = 0 → c 42 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k162 : c 15 = 1 → c 42 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k163 : c 15 = 2 → c 42 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k164 : c 16 = 2 → c 28 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k165 : c 16 = 0 → c 30 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k166 : c 16 = 2 → c 30 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k167 : c 16 = 1 → c 32 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k168 : c 17 = 2 → c 24 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k169 : c 18 = 1 → c 33 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k170 : c 18 = 0 → c 39 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k171 : c 18 = 2 → c 39 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k172 : c 18 = 0 → c 41 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k173 : c 18 = 2 → c 41 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k174 : c 19 = 0 → c 22 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k175 : c 19 = 1 → c 22 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k176 : c 19 = 2 → c 22 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k177 : c 19 = 1 → c 27 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k178 : c 19 = 2 → c 27 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k179 : c 19 = 1 → c 40 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k180 : c 19 = 2 → c 40 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k181 : c 20 = 0 → c 37 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k182 : c 20 = 1 → c 37 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k183 : c 20 = 2 → c 37 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k184 : c 22 = 0 → c 31 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k185 : c 22 = 1 → c 31 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k186 : c 22 = 2 → c 31 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k187 : c 22 = 0 → c 35 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k188 : c 22 = 1 → c 35 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k189 : c 22 = 2 → c 35 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k190 : c 22 = 0 → c 38 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k191 : c 22 = 1 → c 38 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k192 : c 22 = 2 → c 38 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k193 : c 23 = 0 → c 25 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k194 : c 23 = 1 → c 25 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k195 : c 23 = 2 → c 25 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k196 : c 23 = 0 → c 29 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k197 : c 23 = 1 → c 29 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k198 : c 23 = 2 → c 29 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k199 : c 24 = 1 → c 33 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k200 : c 24 = 0 → c 35 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k201 : c 24 = 2 → c 35 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k202 : c 25 = 0 → c 32 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k203 : c 25 = 2 → c 32 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k204 : c 26 = 0 → c 34 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k205 : c 26 = 1 → c 34 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k206 : c 26 = 2 → c 34 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k207 : c 26 = 0 → c 36 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k208 : c 26 = 1 → c 36 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k209 : c 26 = 2 → c 36 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k210 : c 26 = 0 → c 37 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k211 : c 26 = 1 → c 37 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k212 : c 26 = 2 → c 37 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k213 : c 27 = 1 → c 42 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k214 : c 27 = 2 → c 42 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k215 : c 28 = 1 → c 31 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k216 : c 29 = 0 → c 37 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k217 : c 29 = 1 → c 37 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k218 : c 29 = 2 → c 37 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k219 : c 30 = 0 → c 31 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k220 : c 30 = 1 → c 31 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k221 : c 30 = 2 → c 31 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k222 : c 30 = 0 → c 38 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k223 : c 30 = 1 → c 38 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k224 : c 30 = 2 → c 38 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k225 : c 31 = 1 → c 40 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k226 : c 31 = 2 → c 40 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k227 : c 32 = 0 → c 36 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k228 : c 32 = 2 → c 36 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k229 : c 34 = 0 → c 41 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k230 : c 34 = 1 → c 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k231 : c 34 = 2 → c 41 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k232 : c 37 = 1 → c 39 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k233 : c 37 = 0 → c 41 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k234 : c 37 = 1 → c 41 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k235 : c 37 = 2 → c 41 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k236:c 2 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k67 a0 p0
  have k237:c 3 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k78 a0 p0
  have k238:c 7 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k107 a0 p0
  have k239:c 17 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k128 p0 a0
  have k240:c 21 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k129 p0 a0
  have k241:c 27 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k130 p0 a0
  have k242:c 28 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k131 p0 a0
  have k243:c 40 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k132 p0 a0
  have k244:c 18 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k169 a0 p0
  have k245:c 24 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k199 a0 p0
  have k246:c 38 = 2 → c 40 = 2 → c 42 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k236 hu
   let p1:=fun hu=>k71 hu a2
   let p2:=nn (fun hu=>k4 p0 hu p1)
   let p3:=fun hu=>k68 p2 hu
   let p4:=fun hu=>k146 hu a0
   let p5:=nn (fun hu=>k16 hu p3 p4)
   let p6:=fun hu=>k79 hu p5
   let p7:=fun hu=>k87 hu a2
   let p8:=nn (fun hu=>k6 p6 hu p7)
   let p9:=fun hu=>k83 p8 hu
   let p10:=fun hu=>k224 hu a0
   let p11:=nn (fun hu=>k35 hu p9 p10)
   let p12:=fun hu=>k241 hu
   let p13:=fun hu=>k214 hu a2
   let p14:=nn (fun hu=>k32 p12 hu p13)
   let p15:=fun hu=>k177 hu p14
   let p16:=fun hu=>k180 hu a1
   let p17:=nn (fun hu=>k22 hu p15 p16)
   let p18:=fun hu=>k174 p17 hu
   let p19:=fun hu=>k192 hu a0
   let p20:=nn (fun hu=>k26 p18 hu p19)
   let p21:=fun hu=>k185 p20 hu
   let p22:=fun hu=>k226 hu a1
   let p23:=nn (fun hu=>k36 hu p21 p22)
   k219 p11 p23
  have k247:c 30 = 1 → c 40 = 2 → c 42 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k245 hu
   let p1:=fun hu=>k83 hu a0
   let p2:=fun hu=>k87 hu a2
   let p3:=nn (fun hu=>k6 hu p1 p2)
   let p4:=fun hu=>k48 hu p3
   let p5:=fun hu=>k241 hu
   let p6:=fun hu=>k214 hu a2
   let p7:=nn (fun hu=>k32 p5 hu p6)
   let p8:=fun hu=>k177 hu p7
   let p9:=fun hu=>k180 hu a1
   let p10:=nn (fun hu=>k22 hu p8 p9)
   let p11:=fun hu=>k155 hu p10
   let p12:=fun hu=>k163 hu a2
   let p13:=nn (fun hu=>k18 p11 hu p12)
   let p14:=fun hu=>k52 hu p13
   let p15:=nn (fun hu=>k2 p4 p14 hu)
   let p16:=fun hu=>k57 p15 hu
   let p17:=nn (fun hu=>k29 hu p0 p16)
   let p18:=fun hu=>k159 p13 hu
   let p19:=fun hu=>k223 a0 hu
   let p20:=fun hu=>k246 hu a1 a2
   let p21:=nn (fun hu=>k43 hu p19 p20)
   let p22:=fun hu=>k153 hu p21
   let p23:=fun hu=>k240 hu
   let p24:=fun hu=>k79 p3 hu
   let p25:=fun hu=>k236 hu
   let p26:=fun hu=>k71 hu a2
   let p27:=nn (fun hu=>k4 p25 hu p26)
   let p28:=fun hu=>k68 p27 hu
   let p29:=nn (fun hu=>k16 p24 p28 hu)
   let p30:=fun hu=>k143 p29 hu
   let p31:=nn (fun hu=>k25 p23 hu p30)
   let p32:=fun hu=>k148 hu p31
   let p33:=nn (fun hu=>k17 p22 p32 hu)
   let p34:=fun hu=>k152 p33 hu
   let p35:=nn (fun hu=>k39 hu p18 p34)
   k200 p17 p35
  have k248:c 36 = 2 → c 23 ≠ 2 → c 26 ≠ 1 → c 1 ≠ 1 → c 41 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k209 hu a0
   let p1:=nn (fun hu=>k31 hu a2 p0)
   let p2:=fun hu=>k204 p1 hu
   let p3:=fun hu=>k231 hu a4
   let p4:=nn (fun hu=>k38 p2 hu p3)
   let p5:=fun hu=>k137 hu p4
   let p6:=fun hu=>k141 hu a0
   let p7:=nn (fun hu=>k14 hu p5 p6)
   let p8:=fun hu=>k94 hu p7
   let p9:=fun hu=>k244 hu
   let p10:=fun hu=>k173 hu a4
   let p11:=nn (fun hu=>k21 hu p9 p10)
   let p12:=fun hu=>k110 hu p11
   let p13:=fun hu=>k113 hu p4
   let p14:=nn (fun hu=>k10 p12 p13 hu)
   let p15:=fun hu=>k93 hu p14
   let p16:=nn (fun hu=>k7 p8 hu p15)
   let p17:=fun hu=>k98 p16 hu
   let p18:=nn (fun hu=>k27 hu p17 a1)
   let p19:=fun hu=>k61 hu p18
   let p20:=fun hu=>k237 hu
   let p21:=fun hu=>k75 hu p14
   let p22:=nn (fun hu=>k5 hu p20 p21)
   let p23:=fun hu=>k72 p22 hu
   let p24:=fun hu=>k89 p16 hu
   let p25:=nn (fun hu=>k8 p23 p24 hu)
   let p26:=fun hu=>k60 hu p25
   k3 p19 a3 p26
  have k249:c 23 = 0 → c 8 = 2 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k237 hu
   let p1:=fun hu=>k75 hu a1
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k72 p2 hu
   let p4:=fun hu=>k97 hu a0
   let p5:=fun hu=>k93 hu a1
   let p6:=nn (fun hu=>k7 p4 hu p5)
   let p7:=fun hu=>k89 p6 hu
   let p8:=fun hu=>k61 hu a0
   let p9:=nn (fun hu=>k3 p8 a2 hu)
   let p10:=fun hu=>k60 p9 hu
   k8 p3 p7 p10
  have k250:c 34 = 1 → c 23 ≠ 2 → c 1 ≠ 1 → c 25 ≠ 0 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k113 hu a0
   let p1:=nn (fun hu=>k10 a4 p0 hu)
   let p2:=fun hu=>k249 hu p1 a2
   let p3:=nn (fun hu=>k27 p2 hu a1)
   let p4:=fun hu=>k98 hu p3
   let p5:=fun hu=>k93 hu p1
   let p6:=nn (fun hu=>k7 hu p4 p5)
   let p7:=fun hu=>k94 p6 hu
   let p8:=fun hu=>k137 hu a0
   let p9:=fun hu=>k194 p3 hu
   let p10:=nn (fun hu=>k30 a3 p9 hu)
   let p11:=fun hu=>k135 hu p10
   k14 p7 p8 p11
  have k251:c 25 = 2 → c 12 ≠ 0 → c 36 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=nn (fun hu=>k37 hu a3 p0)
   let p2:=fun hu=>k227 p1 hu
   let p3:=fun hu=>k135 hu a0
   let p4:=nn (fun hu=>k14 a1 hu p3)
   let p5:=fun hu=>k140 p4 hu
   k40 p2 p5 a2
  have k252:c 37 = 1 → c 32 ≠ 1 → c 7 = 0 → c 41 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k103 a2 hu
   let p1:=fun hu=>k105 a2 hu
   let p2:=fun hu=>k217 hu a0
   let p3:=nn (fun hu=>k34 p1 p2 hu)
   let p4:=fun hu=>k198 hu p3
   let p5:=fun hu=>k65 hu a0
   let p6:=fun hu=>k244 hu
   let p7:=fun hu=>k173 hu a3
   let p8:=nn (fun hu=>k21 hu p6 p7)
   let p9:=fun hu=>k110 hu p8
   let p10:=fun hu=>k250 hu p4 p5 p0 p9
   let p11:=fun hu=>k231 hu a3
   let p12:=nn (fun hu=>k38 hu p10 p11)
   let p13:=fun hu=>k136 hu p12
   let p14:=fun hu=>k211 hu a0
   let p15:=fun hu=>k248 hu p4 p14 p5 a3
   let p16:=fun hu=>k251 hu p13 p15 a1
   let p17:=nn (fun hu=>k30 p0 hu p16)
   let p18:=fun hu=>k194 hu p17
   let p19:=nn (fun hu=>k27 hu p18 p4)
   let p20:=fun hu=>k97 hu p19
   let p21:=fun hu=>k134 hu p17
   let p22:=nn (fun hu=>k14 p13 p21 hu)
   let p23:=fun hu=>k96 hu p22
   let p24:=nn (fun hu=>k7 p20 hu p23)
   let p25:=fun hu=>k249 p19 hu p5
   let p26:=nn (fun hu=>k10 p9 hu p25)
   k92 p24 p26
  have k253:c 12 = 2 → c 1 ≠ 1 → c 23 ≠ 2 → c 25 ≠ 0 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k135 a0 hu
   let p1:=nn (fun hu=>k30 a3 hu p0)
   let p2:=fun hu=>k194 hu p1
   let p3:=nn (fun hu=>k27 hu p2 a2)
   let p4:=fun hu=>k97 hu p3
   let p5:=fun hu=>k96 hu a0
   let p6:=nn (fun hu=>k7 p4 hu p5)
   let p7:=fun hu=>k249 p3 hu a1
   let p8:=nn (fun hu=>k10 a4 hu p7)
   k92 p6 p8
  have k254:c 1 ≠ 1 → c 23 ≠ 2 → c 20 ≠ 0 → c 9 ≠ 0 → c 1 ≠ 0 → c 32 ≠ 1 → c 25 ≠ 0 → c 41 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k237 hu
   let p1:=fun hu=>k244 hu
   let p2:=fun hu=>k173 hu a7
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=fun hu=>k110 hu p3
   let p5:=fun hu=>k250 hu a1 a0 a6 p4
   let p6:=fun hu=>k231 hu a7
   let p7:=nn (fun hu=>k38 hu p5 p6)
   let p8:=fun hu=>k136 hu p7
   let p9:=fun hu=>k253 hu a0 a1 a6 p4
   let p10:=nn (fun hu=>k14 p8 hu p9)
   let p11:=fun hu=>k134 p10 hu
   let p12:=nn (fun hu=>k30 a6 p11 hu)
   let p13:=fun hu=>k203 p12 hu
   let p14:=nn (fun hu=>k37 hu a5 p13)
   let p15:=fun hu=>k126 hu p14
   let p16:=nn (fun hu=>k251 p12 p8 hu a5)
   let p17:=fun hu=>k120 hu p16
   let p18:=nn (fun hu=>k11 a3 hu p17)
   let p19:=fun hu=>k116 p18 hu
   let p20:=nn (fun hu=>k12 p15 p19 hu)
   let p21:=fun hu=>k77 hu p20
   let p22:=nn (fun hu=>k5 hu p0 p21)
   let p23:=fun hu=>k72 p22 hu
   let p24:=fun hu=>k125 p20 hu
   let p25:=nn (fun hu=>k23 a2 hu p24)
   let p26:=fun hu=>k101 hu p25
   let p27:=nn (fun hu=>k3 a4 a0 hu)
   let p28:=fun hu=>k60 p27 hu
   k8 p23 p26 p28
  have k255:c 12 = 1 → c 25 = 2 → c 5 ≠ 0 → c 6 ≠ 1 → c 9 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k95 hu a0
   let p1:=nn (fun hu=>k7 a2 p0 hu)
   let p2:=fun hu=>k90 p1 hu
   let p3:=nn (fun hu=>k8 hu a3 p2)
   let p4:=fun hu=>k72 hu p3
   let p5:=fun hu=>k237 hu
   let p6:=nn (fun hu=>k5 p4 p5 hu)
   let p7:=fun hu=>k203 a1 hu
   let p8:=nn (fun hu=>k37 hu a5 p7)
   let p9:=fun hu=>k126 hu p8
   let p10:=fun hu=>k15 hu a0
   let p11:=nn (fun hu=>k251 a1 p10 hu a5)
   let p12:=fun hu=>k120 hu p11
   let p13:=nn (fun hu=>k11 a4 hu p12)
   let p14:=fun hu=>k116 p13 hu
   let p15:=nn (fun hu=>k12 p9 p14 hu)
   k77 p6 p15
  have k256:c 12 = 0 → c 6 ≠ 1 → c 37 = 0 → c 41 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k237 hu
   let p1:=fun hu=>k244 hu
   let p2:=fun hu=>k173 hu a3
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=fun hu=>k110 hu p3
   let p5:=fun hu=>k136 a0 hu
   let p6:=fun hu=>k231 hu a3
   let p7:=nn (fun hu=>k38 p5 hu p6)
   let p8:=fun hu=>k113 hu p7
   let p9:=nn (fun hu=>k10 p4 p8 hu)
   let p10:=fun hu=>k75 hu p9
   let p11:=nn (fun hu=>k5 hu p0 p10)
   let p12:=fun hu=>k76 p11 hu
   let p13:=fun hu=>k121 hu a2
   let p14:=fun hu=>k139 a0 hu
   let p15:=fun hu=>k210 hu a2
   let p16:=fun hu=>k205 hu p7
   let p17:=nn (fun hu=>k31 p15 p16 hu)
   let p18:=fun hu=>k209 p17 hu
   let p19:=nn (fun hu=>k40 p14 hu p18)
   let p20:=fun hu=>k119 hu p19
   let p21:=nn (fun hu=>k11 p13 p20 hu)
   let p22:=fun hu=>k117 p21 hu
   let p23:=nn (fun hu=>k12 p12 hu p22)
   let p24:=fun hu=>k181 hu a2
   let p25:=fun hu=>k72 p11 hu
   let p26:=nn (fun hu=>k8 p25 a1 hu)
   let p27:=fun hu=>k102 p26 hu
   let p28:=nn (fun hu=>k23 p24 hu p27)
   k124 p23 p28
  have k257:c 12 = 2 → c 5 ≠ 0 → c 6 ≠ 1 → c 20 ≠ 0 → c 9 ≠ 0 → c 32 ≠ 1 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k237 hu
   let p1:=fun hu=>k96 hu a0
   let p2:=nn (fun hu=>k7 a1 hu p1)
   let p3:=fun hu=>k92 p2 hu
   let p4:=nn (fun hu=>k10 a6 p3 hu)
   let p5:=fun hu=>k75 hu p4
   let p6:=nn (fun hu=>k5 hu p0 p5)
   let p7:=fun hu=>k76 p6 hu
   let p8:=fun hu=>k72 p6 hu
   let p9:=nn (fun hu=>k8 p8 a2 hu)
   let p10:=fun hu=>k102 p9 hu
   let p11:=nn (fun hu=>k23 a3 hu p10)
   let p12:=fun hu=>k124 hu p11
   let p13:=nn (fun hu=>k12 p7 p12 hu)
   let p14:=fun hu=>k127 p13 hu
   let p15:=nn (fun hu=>k37 hu a5 p14)
   let p16:=fun hu=>k227 p15 hu
   let p17:=fun hu=>k117 hu p13
   let p18:=nn (fun hu=>k11 a4 hu p17)
   let p19:=fun hu=>k119 p18 hu
   let p20:=fun hu=>k141 a0 hu
   k40 p16 p19 p20
  have k258:c 23 ≠ 2 → c 37 = 0 → c 32 ≠ 1 → c 25 ≠ 0 → c 41 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k181 hu a1
   let p1:=fun hu=>k121 hu a1
   let p2:=fun hu=>k64 hu a1
   let p3:=nn (fun hu=>k254 hu a0 p0 p1 p2 a2 a3 a4)
   let p4:=fun hu=>k59 p3 hu
   let p5:=fun hu=>k256 hu p4 a1 a4
   let p6:=fun hu=>k62 p3 hu
   let p7:=nn (fun hu=>k27 hu p6 a0)
   let p8:=fun hu=>k97 hu p7
   let p9:=fun hu=>k244 hu
   let p10:=fun hu=>k173 hu a4
   let p11:=nn (fun hu=>k21 hu p9 p10)
   let p12:=fun hu=>k110 hu p11
   let p13:=fun hu=>k257 hu p8 p4 p0 p1 a2 p12
   let p14:=nn (fun hu=>k14 p5 hu p13)
   let p15:=fun hu=>k134 p14 hu
   let p16:=fun hu=>k255 p14 hu p8 p4 p1 a2
   k30 a3 p15 p16
  have k259:c 32 ≠ 1 → c 7 = 0 → c 41 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k237 hu
   let p1:=fun hu=>k252 hu a0 a1 a2
   let p2:=fun hu=>k235 hu a2
   let p3:=nn (fun hu=>k41 hu p1 p2)
   let p4:=fun hu=>k64 hu p3
   let p5:=fun hu=>k103 a1 hu
   let p6:=nn (fun hu=>k258 hu p3 a0 p5 a2)
   let p7:=fun hu=>k63 hu p6
   let p8:=nn (fun hu=>k3 p4 hu p7)
   let p9:=fun hu=>k59 p8 hu
   let p10:=fun hu=>k256 hu p9 p3 a2
   let p11:=fun hu=>k195 p6 hu
   let p12:=nn (fun hu=>k30 p5 hu p11)
   let p13:=fun hu=>k134 hu p12
   let p14:=nn (fun hu=>k14 p10 p13 hu)
   let p15:=fun hu=>k181 hu p3
   let p16:=fun hu=>k121 hu p3
   let p17:=fun hu=>k244 hu
   let p18:=fun hu=>k173 hu a2
   let p19:=nn (fun hu=>k21 hu p17 p18)
   let p20:=fun hu=>k110 hu p19
   let p21:=nn (fun hu=>k257 p14 hu p9 p15 p16 a0 p20)
   let p22:=fun hu=>k88 p21 hu
   let p23:=nn (fun hu=>k8 p22 p9 hu)
   let p24:=fun hu=>k73 hu p23
   let p25:=nn (fun hu=>k5 hu p0 p24)
   let p26:=fun hu=>k76 p25 hu
   let p27:=fun hu=>k102 p23 hu
   let p28:=nn (fun hu=>k23 p15 hu p27)
   let p29:=fun hu=>k124 hu p28
   let p30:=nn (fun hu=>k12 p26 p29 hu)
   let p31:=fun hu=>k127 p30 hu
   let p32:=nn (fun hu=>k37 hu a0 p31)
   let p33:=fun hu=>k227 p32 hu
   let p34:=fun hu=>k117 hu p30
   let p35:=nn (fun hu=>k11 p16 hu p34)
   let p36:=fun hu=>k119 p35 hu
   let p37:=fun hu=>k141 p14 hu
   k40 p33 p36 p37
  have k260:c 30 = 0 → c 16 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k242 hu
   let p1:=fun hu=>k219 a0 hu
   let p2:=nn (fun hu=>k36 p1 hu a2)
   let p3:=fun hu=>k215 hu p2
   let p4:=fun hu=>k165 hu a0
   let p5:=nn (fun hu=>k19 p4 a1 hu)
   let p6:=fun hu=>k164 p5 hu
   k33 p0 p3 p6
  have k261:c 35 = 2 → c 38 ≠ 2 → c 22 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k240 hu
   let p1:=fun hu=>k189 hu a0
   let p2:=nn (fun hu=>k26 a2 hu p1)
   let p3:=fun hu=>k191 p2 hu
   let p4:=nn (fun hu=>k43 hu p3 a1)
   let p5:=fun hu=>k153 hu p4
   let p6:=fun hu=>k152 hu a0
   let p7:=nn (fun hu=>k17 p5 hu p6)
   let p8:=fun hu=>k148 p7 hu
   let p9:=fun hu=>k144 hu p4
   let p10:=nn (fun hu=>k16 p9 a3 hu)
   let p11:=fun hu=>k143 p10 hu
   k25 p0 p8 p11
  have k262:c 12 = 1 → c 6 ≠ 1 → c 23 ≠ 1 → c 20 ≠ 0 → c 25 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k237 hu
   let p1:=fun hu=>k95 hu a0
   let p2:=fun hu=>k134 a0 hu
   let p3:=nn (fun hu=>k30 hu p2 a4)
   let p4:=fun hu=>k193 hu p3
   let p5:=nn (fun hu=>k27 p4 a2 hu)
   let p6:=fun hu=>k99 hu p5
   let p7:=nn (fun hu=>k7 hu p1 p6)
   let p8:=fun hu=>k88 p7 hu
   let p9:=nn (fun hu=>k8 p8 a1 hu)
   let p10:=fun hu=>k73 hu p9
   let p11:=nn (fun hu=>k5 hu p0 p10)
   let p12:=fun hu=>k76 p11 hu
   let p13:=fun hu=>k102 p9 hu
   let p14:=nn (fun hu=>k23 a3 hu p13)
   let p15:=fun hu=>k124 hu p14
   let p16:=fun hu=>k202 p3 hu
   let p17:=nn (fun hu=>k37 p16 a5 hu)
   let p18:=fun hu=>k127 hu p17
   k12 p12 p15 p18
  have k263:c 6 ≠ 1 → c 32 ≠ 1 → c 41 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k237 hu
   let p1:=fun hu=>k244 hu
   let p2:=fun hu=>k173 hu a2
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=fun hu=>k170 p3 hu
   let p5:=fun hu=>k259 a1 hu a2
   let p6:=fun hu=>k238 hu
   let p7:=nn (fun hu=>k9 p5 p6 hu)
   let p8:=fun hu=>k109 p7 hu
   let p9:=nn (fun hu=>k44 p4 hu p8)
   let p10:=fun hu=>k232 hu p9
   let p11:=fun hu=>k235 hu a2
   let p12:=nn (fun hu=>k41 hu p10 p11)
   let p13:=fun hu=>k256 hu a0 p12 a2
   let p14:=fun hu=>k216 hu p12
   let p15:=fun hu=>k106 p7 hu
   let p16:=nn (fun hu=>k34 p14 hu p15)
   let p17:=fun hu=>k197 hu p16
   let p18:=fun hu=>k181 hu p12
   let p19:=fun hu=>k104 p7 hu
   let p20:=fun hu=>k262 hu a0 p17 p18 p19 a1
   let p21:=nn (fun hu=>k14 p13 p20 hu)
   let p22:=fun hu=>k121 hu p12
   let p23:=fun hu=>k110 hu p3
   let p24:=nn (fun hu=>k257 p21 hu a0 p18 p22 a1 p23)
   let p25:=fun hu=>k88 p24 hu
   let p26:=nn (fun hu=>k8 p25 a0 hu)
   let p27:=fun hu=>k73 hu p26
   let p28:=nn (fun hu=>k5 hu p0 p27)
   let p29:=fun hu=>k76 p28 hu
   let p30:=fun hu=>k102 p26 hu
   let p31:=nn (fun hu=>k23 p18 hu p30)
   let p32:=fun hu=>k124 hu p31
   let p33:=nn (fun hu=>k12 p29 p32 hu)
   let p34:=fun hu=>k127 p33 hu
   let p35:=nn (fun hu=>k37 hu a1 p34)
   let p36:=fun hu=>k227 p35 hu
   let p37:=fun hu=>k117 hu p33
   let p38:=nn (fun hu=>k11 p22 hu p37)
   let p39:=fun hu=>k119 p38 hu
   let p40:=fun hu=>k141 p21 hu
   k40 p36 p39 p40
  have k264:c 32 ≠ 1 → c 41 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k244 hu
   let p1:=fun hu=>k173 hu a1
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k170 p2 hu
   let p4:=fun hu=>k259 a0 hu a1
   let p5:=fun hu=>k238 hu
   let p6:=nn (fun hu=>k9 p4 p5 hu)
   let p7:=fun hu=>k109 p6 hu
   let p8:=nn (fun hu=>k44 p3 hu p7)
   let p9:=fun hu=>k232 hu p8
   let p10:=fun hu=>k235 hu a1
   let p11:=nn (fun hu=>k41 hu p9 p10)
   let p12:=fun hu=>k216 hu p11
   let p13:=fun hu=>k106 p6 hu
   let p14:=nn (fun hu=>k34 p12 hu p13)
   let p15:=fun hu=>k197 hu p14
   let p16:=fun hu=>k64 hu p11
   let p17:=nn (fun hu=>k263 hu a0 a1)
   let p18:=fun hu=>k59 hu p17
   let p19:=nn (fun hu=>k3 p16 p18 hu)
   let p20:=fun hu=>k63 p19 hu
   let p21:=nn (fun hu=>k27 hu p15 p20)
   let p22:=fun hu=>k181 hu p11
   let p23:=fun hu=>k121 hu p11
   let p24:=nn (fun hu=>k254 p18 p20 p22 p23 p16 a0 hu a1)
   k193 p21 p24
  have k265:c 40 = 2 → c 16 ≠ 1 → c 42 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k241 hu
   let p1:=fun hu=>k214 hu a2
   let p2:=nn (fun hu=>k32 p0 hu p1)
   let p3:=fun hu=>k177 hu p2
   let p4:=fun hu=>k180 hu a0
   let p5:=nn (fun hu=>k22 hu p3 p4)
   let p6:=fun hu=>k155 hu p5
   let p7:=fun hu=>k163 hu a2
   let p8:=nn (fun hu=>k18 p6 hu p7)
   let p9:=fun hu=>k159 p8 hu
   let p10:=fun hu=>k246 hu a0 a2
   let p11:=fun hu=>k174 p5 hu
   let p12:=fun hu=>k236 hu
   let p13:=fun hu=>k71 hu a2
   let p14:=nn (fun hu=>k4 p12 hu p13)
   let p15:=fun hu=>k68 p14 hu
   let p16:=fun hu=>k261 hu p10 p11 p15
   let p17:=nn (fun hu=>k39 hu p9 p16)
   let p18:=fun hu=>k200 hu p17
   let p19:=fun hu=>k245 hu
   let p20:=fun hu=>k226 hu a0
   let p21:=fun hu=>k260 hu a1 p20
   let p22:=fun hu=>k247 hu a0 a2
   let p23:=nn (fun hu=>k35 p21 p22 hu)
   let p24:=fun hu=>k166 hu p23
   let p25:=nn (fun hu=>k19 hu a1 p24)
   let p26:=fun hu=>k54 hu p25
   let p27:=fun hu=>k52 hu p8
   let p28:=nn (fun hu=>k2 p26 p27 hu)
   let p29:=fun hu=>k57 p28 hu
   k29 p18 p19 p29
  have k266:c 35 = 0 → c 38 ≠ 2 → c 16 ≠ 1 → c 42 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k187 hu a0
   let p1:=fun hu=>k158 hu a0
   let p2:=fun hu=>k163 hu a3
   let p3:=nn (fun hu=>k18 p1 hu p2)
   let p4:=fun hu=>k52 hu p3
   let p5:=fun hu=>k200 hu a0
   let p6:=fun hu=>k245 hu
   let p7:=nn (fun hu=>k29 p5 p6 hu)
   let p8:=fun hu=>k57 hu p7
   let p9:=nn (fun hu=>k2 hu p4 p8)
   let p10:=fun hu=>k48 p9 hu
   let p11:=fun hu=>k87 hu a3
   let p12:=nn (fun hu=>k6 p10 hu p11)
   let p13:=fun hu=>k83 p12 hu
   let p14:=fun hu=>k54 p9 hu
   let p15:=nn (fun hu=>k19 p14 a2 hu)
   let p16:=fun hu=>k166 p15 hu
   let p17:=nn (fun hu=>k35 hu p13 p16)
   let p18:=fun hu=>k222 p17 hu
   let p19:=nn (fun hu=>k43 p18 hu a1)
   let p20:=fun hu=>k191 hu p19
   let p21:=nn (fun hu=>k260 p17 a2 hu)
   let p22:=fun hu=>k186 hu p21
   k26 p0 p20 p22
  have k267:c 35 = 1 → c 38 ≠ 2 → c 16 ≠ 1 → c 42 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k159 hu a0
   let p1:=fun hu=>k163 hu a3
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k51 hu p2
   let p4:=fun hu=>k188 hu a0
   let p5:=fun hu=>k155 p2 hu
   let p6:=fun hu=>k241 hu
   let p7:=fun hu=>k214 hu a3
   let p8:=nn (fun hu=>k32 p6 hu p7)
   let p9:=fun hu=>k177 hu p8
   let p10:=nn (fun hu=>k22 p5 p9 hu)
   let p11:=fun hu=>k176 p10 hu
   let p12:=nn (fun hu=>k26 hu p4 p11)
   let p13:=fun hu=>k190 p12 hu
   let p14:=nn (fun hu=>k43 p13 hu a1)
   let p15:=fun hu=>k223 hu p14
   let p16:=fun hu=>k184 p12 hu
   let p17:=fun hu=>k243 hu
   let p18:=fun hu=>k265 hu a2 a3
   let p19:=nn (fun hu=>k45 p17 hu p18)
   let p20:=fun hu=>k225 hu p19
   let p21:=nn (fun hu=>k36 p16 p20 hu)
   let p22:=fun hu=>k221 hu p21
   let p23:=nn (fun hu=>k35 hu p15 p22)
   let p24:=fun hu=>k82 hu p23
   let p25:=fun hu=>k87 hu a3
   let p26:=nn (fun hu=>k6 p24 hu p25)
   let p27:=fun hu=>k49 hu p26
   let p28:=fun hu=>k165 hu p23
   let p29:=nn (fun hu=>k19 p28 a2 hu)
   let p30:=fun hu=>k55 hu p29
   k2 p3 p27 p30
  have k268:c 38 ≠ 2 → c 16 ≠ 1 → c 42 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k245 hu
   let p1:=fun hu=>k266 hu a0 a1 a2
   let p2:=fun hu=>k267 hu a0 a1 a2
   let p3:=nn (fun hu=>k39 p1 p2 hu)
   let p4:=fun hu=>k201 hu p3
   let p5:=nn (fun hu=>k29 hu p0 p4)
   let p6:=fun hu=>k56 hu p5
   let p7:=fun hu=>k236 hu
   let p8:=fun hu=>k71 hu a2
   let p9:=nn (fun hu=>k4 p7 hu p8)
   let p10:=fun hu=>k68 p9 hu
   let p11:=nn (fun hu=>k261 p3 a0 hu p10)
   let p12:=fun hu=>k190 p11 hu
   let p13:=nn (fun hu=>k43 p12 hu a0)
   let p14:=fun hu=>k223 hu p13
   let p15:=fun hu=>k184 p11 hu
   let p16:=fun hu=>k243 hu
   let p17:=fun hu=>k265 hu a1 a2
   let p18:=nn (fun hu=>k45 p16 hu p17)
   let p19:=fun hu=>k225 hu p18
   let p20:=nn (fun hu=>k36 p15 p19 hu)
   let p21:=fun hu=>k221 hu p20
   let p22:=nn (fun hu=>k35 hu p14 p21)
   let p23:=fun hu=>k82 hu p22
   let p24:=fun hu=>k87 hu a2
   let p25:=nn (fun hu=>k6 p23 hu p24)
   let p26:=fun hu=>k49 hu p25
   let p27:=fun hu=>k165 hu p22
   let p28:=nn (fun hu=>k19 p27 a1 hu)
   let p29:=fun hu=>k55 hu p28
   k2 p6 p26 p29
  have k269:c 16 ≠ 1 → c 42 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k236 hu
   let p1:=fun hu=>k71 hu a1
   let p2:=nn (fun hu=>k4 p0 hu p1)
   let p3:=fun hu=>k68 p2 hu
   let p4:=nn (fun hu=>k268 hu a0 a1)
   let p5:=fun hu=>k146 hu p4
   let p6:=nn (fun hu=>k16 hu p3 p5)
   let p7:=fun hu=>k79 hu p6
   let p8:=fun hu=>k87 hu a1
   let p9:=nn (fun hu=>k6 p7 hu p8)
   let p10:=fun hu=>k49 hu p9
   let p11:=fun hu=>k83 p9 hu
   let p12:=fun hu=>k224 hu p4
   let p13:=nn (fun hu=>k35 hu p11 p12)
   let p14:=fun hu=>k165 hu p13
   let p15:=nn (fun hu=>k19 p14 a0 hu)
   let p16:=fun hu=>k55 hu p15
   let p17:=nn (fun hu=>k2 hu p10 p16)
   let p18:=fun hu=>k51 p17 hu
   let p19:=fun hu=>k163 hu a1
   let p20:=nn (fun hu=>k18 p18 hu p19)
   let p21:=fun hu=>k159 p20 hu
   let p22:=fun hu=>k56 p17 hu
   let p23:=fun hu=>k245 hu
   let p24:=nn (fun hu=>k29 p22 p23 hu)
   let p25:=fun hu=>k201 p24 hu
   let p26:=nn (fun hu=>k39 hu p21 p25)
   let p27:=fun hu=>k150 hu p26
   let p28:=fun hu=>k239 hu
   let p29:=fun hu=>k168 hu p24
   let p30:=nn (fun hu=>k20 p28 hu p29)
   let p31:=fun hu=>k147 hu p30
   let p32:=fun hu=>k154 hu p4
   k17 p27 p31 p32
  have k270:c 36 = 2 → c 10 ≠ 2 → c 9 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k228 hu a0
   let p1:=nn (fun hu=>k37 hu a3 p0)
   let p2:=fun hu=>k126 hu p1
   let p3:=fun hu=>k120 hu a0
   let p4:=nn (fun hu=>k11 a2 hu p3)
   let p5:=fun hu=>k116 p4 hu
   k12 p2 p5 a1
  have k271:c 12 = 0 → c 36 ≠ 2 → c 34 ≠ 1 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=nn (fun hu=>k40 p0 hu a1)
   let p2:=fun hu=>k208 hu p1
   let p3:=fun hu=>k136 a0 hu
   let p4:=nn (fun hu=>k38 p3 a2 hu)
   let p5:=fun hu=>k206 hu p4
   k31 a3 p2 p5
  have k272:c 23 = 0 → c 25 ≠ 2 → c 12 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=nn (fun hu=>k30 p0 hu a1)
   let p2:=fun hu=>k134 hu p1
   let p3:=fun hu=>k97 hu a0
   let p4:=nn (fun hu=>k7 p3 a3 hu)
   let p5:=fun hu=>k96 p4 hu
   k14 a2 p2 p5
  have k273:c 37 = 0 → c 6 = 1 → c 1 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k181 hu a0
   let p1:=fun hu=>k101 a1 hu
   let p2:=nn (fun hu=>k23 p0 p1 hu)
   let p3:=fun hu=>k125 hu p2
   let p4:=fun hu=>k121 hu a0
   let p5:=fun hu=>k270 hu p3 p4 a3
   let p6:=fun hu=>k233 a0 hu
   let p7:=fun hu=>k264 a3 hu
   let p8:=nn (fun hu=>k46 p6 hu p7)
   let p9:=fun hu=>k230 hu p8
   let p10:=fun hu=>k210 hu a0
   let p11:=fun hu=>k271 hu p5 p9 p10
   let p12:=fun hu=>k251 hu p11 p5 a3
   let p13:=fun hu=>k89 hu a1
   let p14:=fun hu=>k272 hu p12 p11 p13
   let p15:=fun hu=>k64 hu a0
   let p16:=nn (fun hu=>k3 p15 a2 hu)
   let p17:=fun hu=>k63 p16 hu
   let p18:=nn (fun hu=>k27 p14 hu p17)
   let p19:=fun hu=>k194 p18 hu
   let p20:=nn (fun hu=>k30 hu p19 p12)
   let p21:=fun hu=>k103 hu p20
   let p22:=fun hu=>k238 hu
   let p23:=fun hu=>k216 hu a0
   let p24:=fun hu=>k197 p18 hu
   let p25:=nn (fun hu=>k34 p23 p24 hu)
   let p26:=fun hu=>k106 hu p25
   k9 p21 p22 p26
  have k274:c 37 = 2 → c 9 ≠ 0 → c 10 ≠ 2 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k183 hu a0
   let p1:=nn (fun hu=>k23 hu a3 p0)
   let p2:=fun hu=>k123 hu p1
   let p3:=fun hu=>k122 hu a0
   let p4:=nn (fun hu=>k11 a1 hu p3)
   let p5:=fun hu=>k116 p4 hu
   k12 p2 p5 a2
  have k275:c 37 = 1 → c 34 ≠ 1 → c 26 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a3)
   let p2:=fun hu=>k229 hu p1
   let p3:=fun hu=>k211 hu a0
   let p4:=nn (fun hu=>k31 a2 p3 hu)
   let p5:=fun hu=>k206 p4 hu
   k38 p2 a1 p5
  have k276:c 37 = 2 → c 26 ≠ 0 → c 36 ≠ 2 → c 20 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k212 hu a0
   let p1:=nn (fun hu=>k31 a1 hu p0)
   let p2:=fun hu=>k208 p1 hu
   let p3:=nn (fun hu=>k40 hu p2 a2)
   let p4:=fun hu=>k118 hu p3
   let p5:=nn (fun hu=>k274 a0 p4 hu a3)
   let p6:=fun hu=>k227 hu p3
   let p7:=nn (fun hu=>k37 p6 a4 hu)
   k127 p5 p7
  have k277:c 26 ≠ 0 → c 12 ≠ 0 → c 36 ≠ 2 → c 37 ≠ 0 → c 20 ≠ 1 → c 5 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k276 hu a0 a2 a4 a6
   let p1:=nn (fun hu=>k41 a3 hu p0)
   let p2:=fun hu=>k264 a6 hu
   let p3:=nn (fun hu=>k275 p1 hu a0 p2)
   let p4:=fun hu=>k137 hu p3
   let p5:=nn (fun hu=>k14 a1 p4 hu)
   let p6:=fun hu=>k96 hu p5
   let p7:=nn (fun hu=>k7 hu a5 p6)
   let p8:=fun hu=>k113 hu p3
   let p9:=fun hu=>k234 p1 hu
   let p10:=nn (fun hu=>k46 hu p9 p2)
   let p11:=fun hu=>k172 hu p10
   let p12:=fun hu=>k244 hu
   let p13:=nn (fun hu=>k21 p11 p12 hu)
   let p14:=fun hu=>k111 hu p13
   let p15:=nn (fun hu=>k10 hu p8 p14)
   k91 p7 p15
  have k278:c 12 ≠ 0 → c 36 ≠ 2 → c 37 ≠ 0 → c 20 ≠ 1 → c 5 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k277 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k204 p0 hu
   let p2:=fun hu=>k207 p0 hu
   let p3:=nn (fun hu=>k40 p2 hu a1)
   let p4:=fun hu=>k140 hu p3
   let p5:=nn (fun hu=>k14 a0 p4 hu)
   let p6:=fun hu=>k138 p5 hu
   let p7:=nn (fun hu=>k38 p1 hu p6)
   let p8:=fun hu=>k230 p7 hu
   let p9:=fun hu=>k264 a5 hu
   let p10:=nn (fun hu=>k46 hu p8 p9)
   let p11:=fun hu=>k172 hu p10
   let p12:=fun hu=>k244 hu
   let p13:=fun hu=>k96 hu p5
   let p14:=nn (fun hu=>k7 hu a4 p13)
   let p15:=fun hu=>k91 p14 hu
   let p16:=fun hu=>k113 hu p7
   let p17:=nn (fun hu=>k10 p15 p16 hu)
   let p18:=fun hu=>k111 p17 hu
   k21 p11 p12 p18
  have k279:c 37 = 1 → c 39 ≠ 2 → c 23 ≠ 2 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k217 hu a0
   let p1:=fun hu=>k232 a0 hu
   let p2:=nn (fun hu=>k44 hu p1 a1)
   let p3:=fun hu=>k108 hu p2
   let p4:=fun hu=>k238 hu
   let p5:=nn (fun hu=>k9 p3 p4 hu)
   let p6:=fun hu=>k106 p5 hu
   let p7:=nn (fun hu=>k34 hu p0 p6)
   let p8:=fun hu=>k196 hu p7
   let p9:=fun hu=>k104 p5 hu
   let p10:=nn (fun hu=>k30 a3 hu p9)
   let p11:=fun hu=>k194 hu p10
   k27 p8 p11 a2
  have k280:c 37 = 2 → c 23 ≠ 2 → c 25 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k66 hu a0
   let p1:=nn (fun hu=>k3 hu a3 p0)
   let p2:=fun hu=>k61 p1 hu
   let p3:=nn (fun hu=>k27 p2 hu a1)
   let p4:=fun hu=>k197 p3 hu
   let p5:=fun hu=>k218 hu a0
   let p6:=nn (fun hu=>k34 hu p4 p5)
   let p7:=fun hu=>k105 hu p6
   let p8:=fun hu=>k238 hu
   let p9:=fun hu=>k194 p3 hu
   let p10:=nn (fun hu=>k30 a2 p9 hu)
   let p11:=fun hu=>k104 hu p10
   k9 p7 p8 p11
  have k281:c 12 = 0 → c 37 ≠ 0 → c 5 ≠ 1 → c 1 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k94 hu a0
   let p1:=nn (fun hu=>k7 p0 a2 hu)
   let p2:=fun hu=>k99 p1 hu
   let p3:=fun hu=>k133 a0 hu
   let p4:=fun hu=>k280 hu p2 p3 a3
   let p5:=nn (fun hu=>k41 a1 hu p4)
   let p6:=fun hu=>k234 p5 hu
   let p7:=nn (fun hu=>k46 hu p6 a4)
   let p8:=fun hu=>k172 hu p7
   let p9:=fun hu=>k244 hu
   let p10:=nn (fun hu=>k279 p5 hu p2 p3)
   let p11:=fun hu=>k171 hu p10
   k21 p8 p9 p11
  have k282:c 6 = 1 → c 1 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k273 hu a0 a1 a2
   let p1:=fun hu=>k89 hu a0
   let p2:=fun hu=>k264 a2 hu
   let p3:=fun hu=>k281 hu p0 p1 a1 p2
   let p4:=fun hu=>k101 a0 hu
   let p5:=nn (fun hu=>k278 p3 hu p0 p4 p1 a2)
   let p6:=fun hu=>k228 hu p5
   let p7:=nn (fun hu=>k37 hu a2 p6)
   let p8:=fun hu=>k202 hu p7
   let p9:=fun hu=>k141 hu p5
   let p10:=nn (fun hu=>k14 p3 hu p9)
   let p11:=fun hu=>k134 p10 hu
   let p12:=nn (fun hu=>k30 p8 p11 hu)
   let p13:=fun hu=>k195 hu p12
   let p14:=fun hu=>k280 hu p13 p8 a1
   let p15:=nn (fun hu=>k41 p0 hu p14)
   let p16:=fun hu=>k234 p15 hu
   let p17:=nn (fun hu=>k46 hu p16 p2)
   let p18:=fun hu=>k172 hu p17
   let p19:=fun hu=>k244 hu
   let p20:=nn (fun hu=>k279 p15 hu p13 p8)
   let p21:=fun hu=>k171 hu p20
   k21 p18 p19 p21
  have k283:c 23 ≠ 2 → c 37 = 1 → c 12 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 a1 hu
   let p1:=fun hu=>k264 a3 hu
   let p2:=nn (fun hu=>k46 hu p0 p1)
   let p3:=fun hu=>k172 hu p2
   let p4:=fun hu=>k244 hu
   let p5:=nn (fun hu=>k21 p3 p4 hu)
   let p6:=fun hu=>k171 p5 hu
   let p7:=nn (fun hu=>k279 a1 p6 a0 hu)
   let p8:=fun hu=>k202 p7 hu
   let p9:=nn (fun hu=>k37 p8 a3 hu)
   let p10:=fun hu=>k228 p9 hu
   let p11:=fun hu=>k42 hu a1
   let p12:=fun hu=>k182 hu a1
   let p13:=fun hu=>k193 hu p7
   let p14:=nn (fun hu=>k27 p13 hu a0)
   let p15:=fun hu=>k98 hu p14
   k278 a2 p10 p11 p12 p15 a3
  have k284:c 37 = 1 → c 12 ≠ 0 → c 1 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k42 hu a0
   let p1:=fun hu=>k182 hu a0
   let p2:=fun hu=>k237 hu
   let p3:=nn (fun hu=>k283 hu a0 a1 a3)
   let p4:=fun hu=>k63 hu p3
   let p5:=nn (fun hu=>k3 hu a2 p4)
   let p6:=fun hu=>k58 p5 hu
   let p7:=fun hu=>k282 hu a2 a3
   let p8:=nn (fun hu=>k8 p6 p7 hu)
   let p9:=fun hu=>k73 hu p8
   let p10:=nn (fun hu=>k5 hu p2 p9)
   let p11:=fun hu=>k74 p10 hu
   let p12:=fun hu=>k234 a0 hu
   let p13:=fun hu=>k264 a3 hu
   let p14:=nn (fun hu=>k46 hu p12 p13)
   let p15:=fun hu=>k172 hu p14
   let p16:=fun hu=>k244 hu
   let p17:=nn (fun hu=>k21 p15 p16 hu)
   let p18:=fun hu=>k111 hu p17
   let p19:=nn (fun hu=>k10 p11 hu p18)
   let p20:=fun hu=>k92 hu p19
   let p21:=nn (fun hu=>k278 a1 hu p0 p1 p20 a3)
   let p22:=fun hu=>k228 hu p21
   let p23:=nn (fun hu=>k37 hu a3 p22)
   let p24:=fun hu=>k202 hu p23
   let p25:=fun hu=>k229 hu p14
   let p26:=fun hu=>k113 p19 hu
   let p27:=nn (fun hu=>k38 p25 p26 hu)
   let p28:=fun hu=>k138 hu p27
   let p29:=nn (fun hu=>k14 a1 hu p28)
   let p30:=fun hu=>k134 p29 hu
   let p31:=fun hu=>k195 p3 hu
   k30 p24 p30 p31
  have k285:c 20 ≠ 1 → c 12 = 2 → c 8 ≠ 0 → c 37 = 2 → c 37 ≠ 0 → c 12 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k244 hu
   let p1:=fun hu=>k141 a1 hu
   let p2:=nn (fun hu=>k278 a5 p1 a4 a0 hu a6)
   let p3:=fun hu=>k92 p2 hu
   let p4:=nn (fun hu=>k10 a2 p3 hu)
   let p5:=fun hu=>k111 p4 hu
   let p6:=nn (fun hu=>k21 hu p0 p5)
   let p7:=nn (fun hu=>k276 a3 hu p1 a0 a6)
   let p8:=fun hu=>k204 p7 hu
   let p9:=fun hu=>k138 a1 hu
   let p10:=nn (fun hu=>k38 p8 hu p9)
   let p11:=fun hu=>k230 p10 hu
   let p12:=fun hu=>k235 a3 hu
   let p13:=nn (fun hu=>k46 hu p11 p12)
   k172 p6 p13
  have k286:c 34 = 1 → c 8 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k230 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a2)
   let p2:=fun hu=>k172 hu p1
   let p3:=fun hu=>k244 hu
   let p4:=fun hu=>k113 hu a0
   let p5:=nn (fun hu=>k10 a1 p4 hu)
   let p6:=fun hu=>k111 p5 hu
   k21 p2 p3 p6
  have k287:c 20 = 1 → c 36 ≠ 1 → c 10 ≠ 0 → c 25 ≠ 2 → c 23 ≠ 1 → c 12 ≠ 0 → c 6 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k124 hu a0
   let p1:=nn (fun hu=>k12 a2 p0 hu)
   let p2:=fun hu=>k127 p1 hu
   let p3:=nn (fun hu=>k37 hu a7 p2)
   let p4:=fun hu=>k24 hu a0
   let p5:=fun hu=>k262 hu a6 a4 p4 a3 a7
   let p6:=nn (fun hu=>k14 a5 p5 hu)
   let p7:=fun hu=>k141 p6 hu
   let p8:=nn (fun hu=>k40 hu a1 p7)
   k227 p3 p8
  have k288:c 26 ≠ 0 → c 10 ≠ 0 → c 8 ≠ 0 → c 37 = 2 → c 37 ≠ 0 → c 25 ≠ 2 → c 23 ≠ 1 → c 12 ≠ 0 → c 6 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k212 hu a3
   let p1:=nn (fun hu=>k31 a0 hu p0)
   let p2:=fun hu=>k208 p1 hu
   let p3:=fun hu=>k287 hu p2 a1 a5 a6 a7 a8 a9
   let p4:=fun hu=>k285 p3 hu a2 a3 a4 a7 a9
   let p5:=nn (fun hu=>k14 a7 hu p4)
   let p6:=fun hu=>k134 p5 hu
   let p7:=nn (fun hu=>k30 hu p6 a5)
   let p8:=nn (fun hu=>k276 a3 a0 hu p3 a9)
   let p9:=fun hu=>k228 hu p8
   let p10:=nn (fun hu=>k37 hu a9 p9)
   k202 p7 p10
  have k289:c 23 = 2 → c 12 ≠ 0 → c 1 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k237 hu
   let p1:=fun hu=>k63 hu a0
   let p2:=nn (fun hu=>k3 hu a2 p1)
   let p3:=fun hu=>k58 p2 hu
   let p4:=fun hu=>k282 hu a2 a3
   let p5:=nn (fun hu=>k8 p3 p4 hu)
   let p6:=fun hu=>k73 hu p5
   let p7:=nn (fun hu=>k5 hu p0 p6)
   let p8:=fun hu=>k76 p7 hu
   let p9:=fun hu=>k74 p7 hu
   let p10:=fun hu=>k64 p2 hu
   let p11:=fun hu=>k284 hu a1 a2 a3
   let p12:=nn (fun hu=>k41 p10 p11 hu)
   let p13:=fun hu=>k195 a0 hu
   let p14:=fun hu=>k28 hu a0
   let p15:=nn (fun hu=>k288 hu p8 p9 p12 p10 p13 p14 a1 p4 a3)
   let p16:=fun hu=>k204 p15 hu
   let p17:=fun hu=>k264 a3 hu
   let p18:=fun hu=>k286 hu p9 p17
   let p19:=nn (fun hu=>k38 p16 p18 hu)
   let p20:=fun hu=>k138 hu p19
   let p21:=nn (fun hu=>k14 a1 hu p20)
   let p22:=fun hu=>k134 p21 hu
   let p23:=nn (fun hu=>k30 hu p22 p13)
   let p24:=fun hu=>k202 p23 hu
   let p25:=fun hu=>k207 p15 hu
   let p26:=fun hu=>k140 p21 hu
   let p27:=nn (fun hu=>k40 p25 p26 hu)
   let p28:=fun hu=>k228 hu p27
   k37 p24 a3 p28
  have k290:c 3 = 0 → c 12 ≠ 0 → c 1 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k76 a0 hu
   let p1:=fun hu=>k72 a0 hu
   let p2:=fun hu=>k282 hu a2 a3
   let p3:=nn (fun hu=>k8 p1 p2 hu)
   let p4:=fun hu=>k60 hu p3
   let p5:=nn (fun hu=>k3 hu a2 p4)
   let p6:=fun hu=>k64 p5 hu
   let p7:=fun hu=>k284 hu a1 a2 a3
   let p8:=nn (fun hu=>k41 p6 p7 hu)
   let p9:=fun hu=>k289 hu a1 a2 a3
   let p10:=nn (fun hu=>k280 p8 p9 hu a2)
   let p11:=fun hu=>k202 p10 hu
   let p12:=nn (fun hu=>k37 p11 a3 hu)
   let p13:=fun hu=>k127 hu p12
   let p14:=nn (fun hu=>k12 p0 hu p13)
   let p15:=fun hu=>k228 p12 hu
   let p16:=fun hu=>k61 p5 hu
   let p17:=nn (fun hu=>k27 p16 hu p9)
   let p18:=fun hu=>k98 hu p17
   let p19:=nn (fun hu=>k278 a1 p15 p6 hu p18 a3)
   k124 p14 p19
  have k291:c 23 = 1 → c 25 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k194 a0 hu
   let p1:=nn (fun hu=>k30 hu p0 a1)
   let p2:=fun hu=>k103 hu p1
   let p3:=fun hu=>k238 hu
   let p4:=fun hu=>k197 a0 hu
   let p5:=nn (fun hu=>k34 a2 p4 hu)
   let p6:=fun hu=>k106 hu p5
   k9 p2 p3 p6
  have k292:c 12 ≠ 0 → c 1 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k282 hu a1 a2
   let p1:=fun hu=>k290 hu a0 a1 a2
   let p2:=fun hu=>k237 hu
   let p3:=nn (fun hu=>k5 p1 p2 hu)
   let p4:=fun hu=>k77 p3 hu
   let p5:=fun hu=>k284 hu a0 a1 a2
   let p6:=fun hu=>k73 p3 hu
   let p7:=nn (fun hu=>k8 hu p0 p6)
   let p8:=fun hu=>k58 hu p7
   let p9:=nn (fun hu=>k3 p8 a1 hu)
   let p10:=fun hu=>k66 p9 hu
   let p11:=nn (fun hu=>k41 hu p5 p10)
   let p12:=fun hu=>k121 hu p11
   let p13:=fun hu=>k270 hu p4 p12 a2
   let p14:=fun hu=>k251 hu a0 p13 a2
   let p15:=fun hu=>k216 hu p11
   let p16:=fun hu=>k291 hu p14 p15
   let p17:=fun hu=>k100 p7 hu
   let p18:=fun hu=>k262 hu p0 p16 p17 p14 a2
   let p19:=nn (fun hu=>k14 a0 p18 hu)
   let p20:=fun hu=>k289 hu a0 a1 a2
   let p21:=nn (fun hu=>k27 hu p16 p20)
   let p22:=fun hu=>k193 p21 hu
   let p23:=nn (fun hu=>k253 p19 a1 p20 p22 hu)
   let p24:=fun hu=>k233 p11 hu
   let p25:=fun hu=>k264 a2 hu
   let p26:=nn (fun hu=>k46 p24 hu p25)
   let p27:=fun hu=>k230 hu p26
   let p28:=fun hu=>k138 p19 hu
   let p29:=nn (fun hu=>k38 hu p27 p28)
   k112 p23 p29
  have k293:c 37 = 0 → c 36 ≠ 2 → c 12 = 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 hu a0
   let p1:=nn (fun hu=>k271 a2 a1 hu p0)
   let p2:=fun hu=>k233 a0 hu
   let p3:=nn (fun hu=>k46 p2 hu a3)
   k230 p1 p3
  have k294:c 8 = 0 → c 37 ≠ 0 → c 25 ≠ 0 → c 6 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=fun hu=>k244 hu
   let p2:=nn (fun hu=>k21 p0 p1 hu)
   let p3:=fun hu=>k171 p2 hu
   let p4:=fun hu=>k74 hu a0
   let p5:=fun hu=>k237 hu
   let p6:=nn (fun hu=>k5 p4 p5 hu)
   let p7:=fun hu=>k73 p6 hu
   let p8:=nn (fun hu=>k8 hu a3 p7)
   let p9:=fun hu=>k58 hu p8
   let p10:=nn (fun hu=>k3 p9 a4 hu)
   let p11:=fun hu=>k63 p10 hu
   let p12:=fun hu=>k279 hu p3 p11 a2
   let p13:=fun hu=>k66 p10 hu
   k41 a1 p12 p13
  have k295:c 37 ≠ 0 → c 12 = 0 → c 6 ≠ 1 → c 1 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k133 a1 hu
   let p1:=fun hu=>k294 hu a0 p0 a2 a3
   let p2:=nn (fun hu=>k281 a1 a0 hu a3 a4)
   let p3:=fun hu=>k92 p2 hu
   let p4:=nn (fun hu=>k10 p1 p3 hu)
   let p5:=fun hu=>k136 a1 hu
   let p6:=fun hu=>k286 hu p1 a4
   let p7:=nn (fun hu=>k38 p5 p6 hu)
   k114 p4 p7
  have k296:c 1 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k282 hu a0 a1
   let p1:=nn (fun hu=>k292 hu a0 a1)
   let p2:=fun hu=>k264 a1 hu
   let p3:=nn (fun hu=>k295 hu p1 p0 a0 p2)
   let p4:=fun hu=>k64 hu p3
   let p5:=nn (fun hu=>k3 p4 a0 hu)
   let p6:=fun hu=>k60 p5 hu
   let p7:=nn (fun hu=>k8 hu p0 p6)
   let p8:=fun hu=>k72 hu p7
   let p9:=fun hu=>k237 hu
   let p10:=nn (fun hu=>k293 p3 hu p1 p2)
   let p11:=fun hu=>k121 hu p3
   let p12:=nn (fun hu=>k270 p10 hu p11 a1)
   let p13:=fun hu=>k77 hu p12
   k5 p8 p9 p13
  have k297:c 37 = 0 → c 36 = 2 → c 12 = 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k94 hu a2
   let p1:=fun hu=>k237 hu
   let p2:=fun hu=>k121 hu a0
   let p3:=nn (fun hu=>k270 a1 hu p2 a3)
   let p4:=fun hu=>k77 hu p3
   let p5:=nn (fun hu=>k5 hu p1 p4)
   let p6:=fun hu=>k74 p5 hu
   let p7:=fun hu=>k136 a2 hu
   let p8:=fun hu=>k210 hu a0
   let p9:=fun hu=>k209 hu a1
   let p10:=nn (fun hu=>k31 p8 hu p9)
   let p11:=fun hu=>k205 p10 hu
   let p12:=nn (fun hu=>k38 p7 p11 hu)
   let p13:=fun hu=>k114 hu p12
   let p14:=nn (fun hu=>k10 p6 hu p13)
   let p15:=fun hu=>k92 hu p14
   let p16:=fun hu=>k72 p5 hu
   let p17:=nn (fun hu=>k296 hu a3)
   let p18:=fun hu=>k59 p17 hu
   let p19:=nn (fun hu=>k8 p16 p18 hu)
   let p20:=fun hu=>k90 hu p19
   k7 p0 p15 p20
  have k298:c 3 = 0 → c 12 = 0 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k94 hu a1
   let p1:=fun hu=>k74 a0 hu
   let p2:=fun hu=>k136 a1 hu
   let p3:=fun hu=>k264 a2 hu
   let p4:=fun hu=>k286 hu p1 p3
   let p5:=nn (fun hu=>k38 p2 p4 hu)
   let p6:=fun hu=>k114 hu p5
   let p7:=nn (fun hu=>k10 p1 hu p6)
   let p8:=fun hu=>k92 hu p7
   let p9:=fun hu=>k72 a0 hu
   let p10:=nn (fun hu=>k296 hu a2)
   let p11:=fun hu=>k59 p10 hu
   let p12:=nn (fun hu=>k8 p9 p11 hu)
   let p13:=fun hu=>k90 hu p12
   k7 p0 p8 p13
  have k299:c 36 = 2 → c 12 = 0 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k296 hu a2)
   let p1:=fun hu=>k59 p0 hu
   let p2:=fun hu=>k298 hu a1 a2
   let p3:=fun hu=>k237 hu
   let p4:=nn (fun hu=>k5 p2 p3 hu)
   let p5:=fun hu=>k73 p4 hu
   let p6:=nn (fun hu=>k8 hu p1 p5)
   let p7:=fun hu=>k100 p6 hu
   let p8:=fun hu=>k228 hu a0
   let p9:=nn (fun hu=>k37 hu a2 p8)
   let p10:=fun hu=>k126 hu p9
   let p11:=fun hu=>k77 p4 hu
   let p12:=nn (fun hu=>k12 p10 hu p11)
   let p13:=fun hu=>k124 p12 hu
   let p14:=fun hu=>k297 hu a0 a1 a2
   let p15:=fun hu=>k65 p0 hu
   let p16:=nn (fun hu=>k41 p14 p15 hu)
   let p17:=fun hu=>k183 hu p16
   k23 p7 p13 p17
  have k300:c 12 = 0 → c 32 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=fun hu=>k299 hu a0 a1
   let p2:=nn (fun hu=>k40 p0 hu p1)
   let p3:=fun hu=>k119 hu p2
   let p4:=fun hu=>k264 a1 hu
   let p5:=fun hu=>k293 hu p1 a0 p4
   let p6:=nn (fun hu=>k296 hu a1)
   let p7:=fun hu=>k65 p6 hu
   let p8:=nn (fun hu=>k41 p5 p7 hu)
   let p9:=fun hu=>k122 hu p8
   let p10:=nn (fun hu=>k11 hu p3 p9)
   let p11:=fun hu=>k115 p10 hu
   let p12:=fun hu=>k59 p6 hu
   let p13:=fun hu=>k298 hu a0 a1
   let p14:=fun hu=>k237 hu
   let p15:=nn (fun hu=>k5 p13 p14 hu)
   let p16:=fun hu=>k73 p15 hu
   let p17:=nn (fun hu=>k8 hu p12 p16)
   let p18:=fun hu=>k100 p17 hu
   let p19:=fun hu=>k183 hu p8
   let p20:=nn (fun hu=>k23 p18 hu p19)
   let p21:=fun hu=>k124 hu p20
   let p22:=fun hu=>k77 p15 hu
   k12 p11 p21 p22
  have k301:c 20 ≠ 0 → c 10 ≠ 2 → c 37 = 2 → c 36 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k300 hu a4
   let p1:=nn (fun hu=>k296 hu a4)
   let p2:=fun hu=>k59 p1 hu
   let p3:=fun hu=>k62 p1 hu
   let p4:=fun hu=>k251 hu p0 a3 a4
   let p5:=fun hu=>k262 hu p2 p3 a0 p4 a4
   let p6:=nn (fun hu=>k14 p0 p5 hu)
   let p7:=fun hu=>k183 hu a2
   let p8:=nn (fun hu=>k23 a0 hu p7)
   let p9:=fun hu=>k124 hu p8
   let p10:=nn (fun hu=>k12 hu p9 a1)
   let p11:=fun hu=>k76 hu p10
   let p12:=fun hu=>k237 hu
   let p13:=nn (fun hu=>k5 p11 p12 hu)
   let p14:=fun hu=>k73 p13 hu
   let p15:=nn (fun hu=>k8 hu p2 p14)
   let p16:=fun hu=>k88 hu p15
   let p17:=fun hu=>k115 hu p10
   let p18:=nn (fun hu=>k257 p6 p16 p2 a0 p17 a4 hu)
   let p19:=fun hu=>k112 p18 hu
   let p20:=fun hu=>k122 hu a2
   let p21:=nn (fun hu=>k11 p17 hu p20)
   let p22:=fun hu=>k119 p21 hu
   let p23:=nn (fun hu=>k40 hu p22 a3)
   let p24:=fun hu=>k207 hu p23
   let p25:=fun hu=>k212 hu a2
   let p26:=nn (fun hu=>k31 p24 hu p25)
   let p27:=fun hu=>k205 p26 hu
   let p28:=fun hu=>k138 p6 hu
   k38 p19 p27 p28
  have k302:c 20 = 0 → c 37 ≠ 0 → c 36 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k24 a0 hu
   let p1:=fun hu=>k300 hu a3
   let p2:=nn (fun hu=>k278 p1 a2 a1 p0 hu a3)
   let p3:=fun hu=>k95 p2 hu
   let p4:=nn (fun hu=>k14 p1 p3 hu)
   let p5:=fun hu=>k237 hu
   let p6:=fun hu=>k100 hu a0
   let p7:=nn (fun hu=>k296 hu a3)
   let p8:=fun hu=>k59 p7 hu
   let p9:=nn (fun hu=>k8 p6 p8 hu)
   let p10:=fun hu=>k73 hu p9
   let p11:=nn (fun hu=>k5 hu p5 p10)
   let p12:=fun hu=>k74 p11 hu
   let p13:=fun hu=>k65 p7 hu
   let p14:=nn (fun hu=>k41 a1 p13 hu)
   k285 p0 p4 p12 p14 a1 p1 a3
  have k303:c 37 ≠ 0 → c 36 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k302 hu a0 a1 a2
   let p1:=nn (fun hu=>k296 hu a2)
   let p2:=fun hu=>k65 p1 hu
   let p3:=nn (fun hu=>k41 a0 p2 hu)
   let p4:=nn (fun hu=>k301 p0 hu p3 a1 a2)
   let p5:=fun hu=>k13 hu p4
   let p6:=fun hu=>k237 hu
   let p7:=fun hu=>k77 hu p4
   let p8:=nn (fun hu=>k5 hu p6 p7)
   let p9:=fun hu=>k74 p8 hu
   let p10:=fun hu=>k300 hu a2
   let p11:=fun hu=>k251 hu p10 a1 a2
   let p12:=fun hu=>k62 p1 hu
   let p13:=fun hu=>k59 p1 hu
   let p14:=nn (fun hu=>k288 hu p5 p9 p3 a0 p11 p12 p10 p13 a2)
   let p15:=fun hu=>k264 a2 hu
   let p16:=fun hu=>k286 hu p9 p15
   let p17:=fun hu=>k262 hu p13 p12 p0 p11 a2
   let p18:=nn (fun hu=>k14 p10 p17 hu)
   let p19:=fun hu=>k138 p18 hu
   let p20:=nn (fun hu=>k38 hu p16 p19)
   k204 p14 p20
  have k304:c 36 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k303 hu a0 a1)
   let p1:=fun hu=>k121 hu p0
   let p2:=fun hu=>k181 hu p0
   let p3:=fun hu=>k300 hu a1
   let p4:=nn (fun hu=>k296 hu a1)
   let p5:=fun hu=>k59 p4 hu
   let p6:=fun hu=>k62 p4 hu
   let p7:=fun hu=>k251 hu p3 a0 a1
   let p8:=fun hu=>k262 hu p5 p6 p2 p7 a1
   let p9:=nn (fun hu=>k14 p3 p8 hu)
   let p10:=fun hu=>k233 p0 hu
   let p11:=fun hu=>k264 a1 hu
   let p12:=nn (fun hu=>k46 p10 hu p11)
   let p13:=fun hu=>k230 hu p12
   let p14:=fun hu=>k138 p9 hu
   let p15:=nn (fun hu=>k38 hu p13 p14)
   let p16:=fun hu=>k112 hu p15
   let p17:=nn (fun hu=>k257 p9 hu p5 p2 p1 a1 p16)
   let p18:=fun hu=>k88 p17 hu
   let p19:=nn (fun hu=>k8 p18 p5 hu)
   let p20:=fun hu=>k102 p19 hu
   let p21:=nn (fun hu=>k23 p2 hu p20)
   let p22:=fun hu=>k237 hu
   let p23:=fun hu=>k73 hu p19
   let p24:=nn (fun hu=>k5 hu p22 p23)
   let p25:=fun hu=>k76 p24 hu
   let p26:=nn (fun hu=>k287 p21 hu p25 p7 p6 p3 p5 a1)
   let p27:=fun hu=>k119 hu p26
   let p28:=fun hu=>k124 hu p21
   let p29:=nn (fun hu=>k12 p25 p28 hu)
   let p30:=fun hu=>k117 hu p29
   k11 p1 p27 p30
  have k305:c 32 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k304 hu a0)
   let p1:=fun hu=>k228 hu p0
   let p2:=nn (fun hu=>k37 hu a0 p1)
   let p3:=fun hu=>k126 hu p2
   let p4:=nn (fun hu=>k296 hu a0)
   let p5:=fun hu=>k59 p4 hu
   let p6:=fun hu=>k62 p4 hu
   let p7:=fun hu=>k202 hu p2
   let p8:=fun hu=>k300 hu a0
   let p9:=fun hu=>k141 hu p0
   let p10:=nn (fun hu=>k14 p8 hu p9)
   let p11:=fun hu=>k134 p10 hu
   let p12:=nn (fun hu=>k30 p7 p11 hu)
   let p13:=fun hu=>k195 hu p12
   let p14:=nn (fun hu=>k27 hu p6 p13)
   let p15:=fun hu=>k97 hu p14
   let p16:=fun hu=>k95 hu p10
   let p17:=nn (fun hu=>k7 p15 p16 hu)
   let p18:=fun hu=>k90 p17 hu
   let p19:=nn (fun hu=>k8 hu p5 p18)
   let p20:=fun hu=>k100 p19 hu
   let p21:=nn (fun hu=>k255 p10 p12 p15 p5 hu a0)
   let p22:=fun hu=>k121 p21 hu
   let p23:=fun hu=>k65 p4 hu
   let p24:=nn (fun hu=>k41 p22 p23 hu)
   let p25:=fun hu=>k183 hu p24
   let p26:=nn (fun hu=>k23 p20 hu p25)
   let p27:=fun hu=>k124 hu p26
   let p28:=fun hu=>k72 hu p19
   let p29:=fun hu=>k237 hu
   let p30:=nn (fun hu=>k5 p28 p29 hu)
   let p31:=fun hu=>k77 p30 hu
   k12 p3 p27 p31
  have k306:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k167 a0 hu
   k305 p0
  have k307:c 42 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k269 hu a0)
   k306 p0
  have k308:c 30 = 0 → c 38 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k241 hu
   let p1:=fun hu=>k222 a0 hu
   let p2:=nn (fun hu=>k43 p1 hu a1)
   let p3:=fun hu=>k191 hu p2
   let p4:=fun hu=>k306 hu
   let p5:=nn (fun hu=>k260 a0 p4 hu)
   let p6:=fun hu=>k186 hu p5
   let p7:=nn (fun hu=>k26 hu p3 p6)
   let p8:=fun hu=>k174 hu p7
   let p9:=fun hu=>k243 hu
   let p10:=fun hu=>k226 p5 hu
   let p11:=nn (fun hu=>k45 p9 hu p10)
   let p12:=fun hu=>k179 hu p11
   let p13:=nn (fun hu=>k22 p8 p12 hu)
   let p14:=fun hu=>k178 p13 hu
   let p15:=nn (fun hu=>k32 p0 hu p14)
   let p16:=fun hu=>k213 p15 hu
   let p17:=fun hu=>k307 hu
   let p18:=nn (fun hu=>k47 hu p16 p17)
   let p19:=fun hu=>k161 hu p18
   let p20:=fun hu=>k157 hu p13
   let p21:=nn (fun hu=>k18 p19 hu p20)
   let p22:=fun hu=>k52 hu p21
   let p23:=fun hu=>k165 hu a0
   let p24:=nn (fun hu=>k19 p23 p4 hu)
   let p25:=fun hu=>k55 hu p24
   let p26:=nn (fun hu=>k2 hu p22 p25)
   let p27:=fun hu=>k56 p26 hu
   let p28:=fun hu=>k245 hu
   let p29:=fun hu=>k187 p7 hu
   let p30:=fun hu=>k159 p21 hu
   let p31:=nn (fun hu=>k39 p29 p30 hu)
   let p32:=fun hu=>k201 hu p31
   k29 p27 p28 p32
  have k309:c 15 = 0 → c 19 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k241 hu
   let p1:=fun hu=>k161 a0 hu
   let p2:=fun hu=>k307 hu
   let p3:=nn (fun hu=>k47 p1 hu p2)
   let p4:=fun hu=>k213 hu p3
   let p5:=fun hu=>k155 a0 hu
   let p6:=nn (fun hu=>k22 p5 a1 hu)
   let p7:=fun hu=>k178 p6 hu
   k32 p0 p4 p7
  have k310:c 35 = 2 → c 15 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k160 hu a0
   let p1:=nn (fun hu=>k18 a1 hu p0)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k307 hu
   let p4:=nn (fun hu=>k47 hu p2 p3)
   let p5:=fun hu=>k85 hu p4
   let p6:=fun hu=>k245 hu
   let p7:=fun hu=>k201 hu a0
   let p8:=nn (fun hu=>k29 hu p6 p7)
   let p9:=fun hu=>k56 hu p8
   let p10:=fun hu=>k52 hu p1
   let p11:=nn (fun hu=>k2 p9 p10 hu)
   let p12:=fun hu=>k50 p11 hu
   k6 p5 a2 p12
  have k311:c 13 = 2 → c 4 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k81 hu a0
   let p1:=nn (fun hu=>k6 hu a1 p0)
   let p2:=fun hu=>k85 p1 hu
   let p3:=fun hu=>k236 hu
   let p4:=fun hu=>k69 hu a0
   let p5:=nn (fun hu=>k4 p3 hu p4)
   let p6:=fun hu=>k70 p5 hu
   let p7:=fun hu=>k307 hu
   k47 p2 p6 p7
  have k312:c 30 = 1 → c 38 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k245 hu
   let p1:=fun hu=>k239 hu
   let p2:=fun hu=>k223 a0 hu
   let p3:=nn (fun hu=>k43 hu p2 a1)
   let p4:=fun hu=>k153 hu p3
   let p5:=fun hu=>k240 hu
   let p6:=fun hu=>k144 hu p3
   let p7:=fun hu=>k83 hu a0
   let p8:=fun hu=>k311 hu p7
   let p9:=nn (fun hu=>k16 p6 hu p8)
   let p10:=fun hu=>k142 p9 hu
   let p11:=nn (fun hu=>k25 p5 p10 hu)
   let p12:=fun hu=>k149 hu p11
   let p13:=nn (fun hu=>k17 p4 hu p12)
   let p14:=fun hu=>k147 p13 hu
   let p15:=nn (fun hu=>k20 p1 p14 hu)
   let p16:=fun hu=>k168 p15 hu
   let p17:=nn (fun hu=>k29 hu p0 p16)
   let p18:=fun hu=>k200 p17 hu
   let p19:=fun hu=>k151 p13 hu
   let p20:=nn (fun hu=>k39 p18 p19 hu)
   let p21:=nn (fun hu=>k310 p20 hu p7)
   let p22:=fun hu=>k190 hu p3
   let p23:=fun hu=>k189 hu p20
   let p24:=nn (fun hu=>k26 p22 hu p23)
   let p25:=fun hu=>k175 hu p24
   k309 p21 p25
  have k313:c 4 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k245 hu
   let p1:=fun hu=>k239 hu
   let p2:=fun hu=>k308 hu a1
   let p3:=fun hu=>k312 hu a1
   let p4:=nn (fun hu=>k35 p2 p3 hu)
   let p5:=fun hu=>k84 hu p4
   let p6:=nn (fun hu=>k6 hu a0 p5)
   let p7:=fun hu=>k79 p6 hu
   let p8:=fun hu=>k311 hu a0
   let p9:=nn (fun hu=>k16 p7 hu p8)
   let p10:=fun hu=>k145 p9 hu
   let p11:=nn (fun hu=>k43 hu p10 a1)
   let p12:=fun hu=>k153 hu p11
   let p13:=fun hu=>k240 hu
   let p14:=fun hu=>k142 p9 hu
   let p15:=nn (fun hu=>k25 p13 p14 hu)
   let p16:=fun hu=>k149 hu p15
   let p17:=nn (fun hu=>k17 p12 hu p16)
   let p18:=fun hu=>k147 p17 hu
   let p19:=nn (fun hu=>k20 p1 p18 hu)
   let p20:=fun hu=>k168 p19 hu
   let p21:=nn (fun hu=>k29 hu p0 p20)
   let p22:=fun hu=>k200 p21 hu
   let p23:=fun hu=>k151 p17 hu
   let p24:=nn (fun hu=>k39 p22 p23 hu)
   let p25:=nn (fun hu=>k310 p24 hu a0)
   let p26:=fun hu=>k190 hu p11
   let p27:=fun hu=>k189 hu p24
   let p28:=nn (fun hu=>k26 p26 hu p27)
   let p29:=fun hu=>k175 hu p28
   k309 p25 p29
  have k314:c 38 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k243 hu
   let p1:=fun hu=>k245 hu
   let p2:=fun hu=>k306 hu
   let p3:=fun hu=>k308 hu a0
   let p4:=fun hu=>k312 hu a0
   let p5:=nn (fun hu=>k35 p3 p4 hu)
   let p6:=fun hu=>k166 hu p5
   let p7:=nn (fun hu=>k19 hu p2 p6)
   let p8:=fun hu=>k54 hu p7
   let p9:=nn (fun hu=>k313 hu a0)
   let p10:=fun hu=>k49 hu p9
   let p11:=nn (fun hu=>k2 p8 p10 hu)
   let p12:=fun hu=>k57 p11 hu
   let p13:=nn (fun hu=>k29 hu p1 p12)
   let p14:=fun hu=>k200 p13 hu
   let p15:=fun hu=>k86 p9 hu
   let p16:=fun hu=>k307 hu
   let p17:=nn (fun hu=>k47 hu p15 p16)
   let p18:=fun hu=>k161 hu p17
   let p19:=fun hu=>k53 p11 hu
   let p20:=nn (fun hu=>k18 p18 hu p19)
   let p21:=fun hu=>k159 p20 hu
   let p22:=nn (fun hu=>k39 p14 p21 hu)
   let p23:=fun hu=>k80 p9 hu
   let p24:=nn (fun hu=>k261 p22 a0 hu p23)
   let p25:=fun hu=>k184 p24 hu
   let p26:=fun hu=>k221 p5 hu
   let p27:=nn (fun hu=>k36 p25 hu p26)
   let p28:=fun hu=>k225 p27 hu
   let p29:=fun hu=>k174 hu p24
   let p30:=fun hu=>k156 p20 hu
   let p31:=nn (fun hu=>k22 p29 p30 hu)
   let p32:=fun hu=>k180 p31 hu
   k45 p0 p28 p32
  have k315:c 14 = 2 → False :=fun a0=>
   let p0:=fun hu=>k154 a0 hu
   k314 p0
  have k316:c 22 = 2 → False :=fun a0=>
   let p0:=fun hu=>k192 a0 hu
   k314 p0
  have k317:c 30 = 2 → False :=fun a0=>
   let p0:=fun hu=>k224 a0 hu
   k314 p0
  have k318:c 4 = 1 → False :=fun a0=>
   let p0:=fun hu=>k239 hu
   let p1:=fun hu=>k49 hu a0
   let p2:=fun hu=>k83 a0 hu
   let p3:=fun hu=>k317 hu
   let p4:=nn (fun hu=>k35 hu p2 p3)
   let p5:=fun hu=>k165 hu p4
   let p6:=fun hu=>k306 hu
   let p7:=nn (fun hu=>k19 p5 p6 hu)
   let p8:=fun hu=>k55 hu p7
   let p9:=nn (fun hu=>k2 hu p1 p8)
   let p10:=fun hu=>k56 p9 hu
   let p11:=fun hu=>k245 hu
   let p12:=nn (fun hu=>k29 p10 p11 hu)
   let p13:=fun hu=>k168 hu p12
   let p14:=nn (fun hu=>k20 p0 hu p13)
   let p15:=fun hu=>k147 hu p14
   let p16:=fun hu=>k315 hu
   let p17:=nn (fun hu=>k17 hu p15 p16)
   let p18:=fun hu=>k150 p17 hu
   let p19:=fun hu=>k201 p12 hu
   let p20:=nn (fun hu=>k39 p18 hu p19)
   let p21:=fun hu=>k188 hu p20
   let p22:=fun hu=>k316 hu
   let p23:=nn (fun hu=>k26 hu p21 p22)
   let p24:=fun hu=>k174 hu p23
   let p25:=fun hu=>k243 hu
   let p26:=nn (fun hu=>k260 p4 p6 hu)
   let p27:=fun hu=>k226 p26 hu
   let p28:=nn (fun hu=>k45 p25 hu p27)
   let p29:=fun hu=>k179 hu p28
   let p30:=fun hu=>k86 a0 hu
   let p31:=fun hu=>k307 hu
   let p32:=nn (fun hu=>k47 hu p30 p31)
   let p33:=fun hu=>k161 hu p32
   let p34:=fun hu=>k159 hu p20
   let p35:=nn (fun hu=>k18 p33 p34 hu)
   let p36:=fun hu=>k157 p35 hu
   k22 p24 p29 p36
  have k319:c 35 = 1 → c 19 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k188 hu a0
   let p1:=fun hu=>k316 hu
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k174 hu p2
   let p4:=fun hu=>k159 hu a0
   let p5:=nn (fun hu=>k18 a2 p4 hu)
   let p6:=fun hu=>k157 p5 hu
   k22 p3 a1 p6
  have k320:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k239 hu
   let p1:=fun hu=>k150 hu a0
   let p2:=fun hu=>k315 hu
   let p3:=nn (fun hu=>k17 p1 hu p2)
   let p4:=fun hu=>k147 p3 hu
   let p5:=fun hu=>k200 hu a0
   let p6:=fun hu=>k245 hu
   let p7:=nn (fun hu=>k29 p5 p6 hu)
   let p8:=fun hu=>k168 hu p7
   k20 p0 p4 p8
  have k321:c 15 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k306 hu
   let p1:=fun hu=>k243 hu
   let p2:=fun hu=>k320 hu
   let p3:=fun hu=>k318 hu
   let p4:=fun hu=>k310 hu a0 p3
   let p5:=nn (fun hu=>k39 p2 hu p4)
   let p6:=nn (fun hu=>k319 p5 hu a0)
   let p7:=fun hu=>k179 p6 hu
   let p8:=nn (fun hu=>k45 p1 p7 hu)
   let p9:=fun hu=>k226 hu p8
   let p10:=fun hu=>k260 hu p0 p9
   let p11:=fun hu=>k317 hu
   let p12:=nn (fun hu=>k35 p10 hu p11)
   let p13:=fun hu=>k188 hu p5
   let p14:=fun hu=>k316 hu
   let p15:=nn (fun hu=>k26 hu p13 p14)
   let p16:=fun hu=>k184 p15 hu
   let p17:=nn (fun hu=>k36 p16 hu p9)
   k220 p12 p17
  have k322:c 22 = 1 → False :=fun a0=>
   let p0:=fun hu=>k175 hu a0
   let p1:=fun hu=>k309 hu p0
   k321 p1
  have k323:c 40 = 1 → False :=fun a0=>
   let p0:=fun hu=>k179 hu a0
   let p1:=fun hu=>k309 hu p0
   k321 p1
  have k324:c 22 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k316 hu
   k26 a0 p0 p1
  have k325:c 40 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k243 hu
   let p1:=fun hu=>k323 hu
   k45 p0 p1 a0
  have k326:c 31 = 0 → False :=fun a0=>
   let p0:=fun hu=>k184 hu a0
   k324 p0
  have k327:c 31 = 2 → False :=fun a0=>
   let p0:=fun hu=>k226 a0 hu
   k325 p0
  have k328:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k306 hu
   let p1:=fun hu=>k327 hu
   k260 a0 p0 p1
  have k329:c 31 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k326 hu
   let p1:=fun hu=>k327 hu
   k36 p0 a0 p1
  have k330:c 30 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k317 hu
   k35 p0 a0 p1
  have k331:False :=
   let p0:=nn (fun hu=>k330 hu)
   let p1:=nn (fun hu=>k329 hu)
   k220 p0 p1
  exact k331
