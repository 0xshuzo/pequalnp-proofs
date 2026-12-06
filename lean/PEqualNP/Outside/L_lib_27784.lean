import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27784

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

end PEqualNP.Outside.L_lib_27784

open PEqualNP.Outside.L_lib_27784 in
theorem PEqualNP.Outside.L_lib_27784 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 2), (0, 12), (0, 38), (1, 22), (1, 36), (2, 22), (2, 36), (2, 37), (3, 18), (3, 31), (3, 32), (3, 39), (4, 9), (4, 12), (4, 26), (4, 38), (5, 29), (5, 31), (5, 34), (5, 35), (6, 9), (6, 27), (6, 36), (7, 24), (7, 26), (7, 33), (7, 36), (8, 9), (8, 12), (8, 27), (8, 40), (9, 23), (9, 46), (10, 20), (10, 26), (10, 38), (10, 41), (11, 27), (11, 36), (11, 45), (12, 22), (13, 29), (13, 36), (13, 45), (14, 31), (14, 32), (14, 34), (14, 42), (15, 16), (15, 24), (15, 36), (16, 25), (16, 40), (16, 44), (17, 34), (17, 36), (17, 42), (18, 33), (18, 36), (19, 27), (19, 40), (19, 44), (19, 45), (20, 32), (20, 37), (20, 42), (21, 29), (21, 34), (21, 36), (22, 25), (22, 40), (23, 24), (24, 35), (24, 44), (25, 36), (26, 43), (26, 46), (28, 29), (28, 35), (28, 44), (28, 45), (30, 36), (30, 37), (30, 42), (31, 33), (32, 41), (33, 35), (36, 39), (36, 43), (36, 46), (37, 38), (39, 41), (41, 43)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 2) (col0 36) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 2), (0, 12), (0, 38), (1, 22), (1, 36), (2, 22), (2, 36), (2, 37), (3, 18), (3, 31), (3, 32), (3, 39), (4, 9), (4, 12), (4, 26), (4, 38), (5, 29), (5, 31), (5, 34), (5, 35), (6, 9), (6, 27), (6, 36), (7, 24), (7, 26), (7, 33), (7, 36), (8, 9), (8, 12), (8, 27), (8, 40), (9, 23), (9, 46), (10, 20), (10, 26), (10, 38), (10, 41), (11, 27), (11, 36), (11, 45), (12, 22), (13, 29), (13, 36), (13, 45), (14, 31), (14, 32), (14, 34), (14, 42), (15, 16), (15, 24), (15, 36), (16, 25), (16, 40), (16, 44), (17, 34), (17, 36), (17, 42), (18, 33), (18, 36), (19, 27), (19, 40), (19, 44), (19, 45), (20, 32), (20, 37), (20, 42), (21, 29), (21, 34), (21, 36), (22, 25), (22, 40), (23, 24), (24, 35), (24, 44), (25, 36), (26, 43), (26, 46), (28, 29), (28, 35), (28, 44), (28, 45), (30, 36), (30, 37), (30, 42), (31, 33), (32, 41), (33, 35), (36, 39), (36, 43), (36, 46), (37, 38), (39, 41), (41, 43)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 2) (col0 36) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 2 = 0 := perm_left (col0 2) (col0 36)
  have cv0 : c 36 = 1 := perm_right (col0 2) (col0 36) h_uv
  have ⟨_, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have e93 := (peel h).1
  have k0 : c 2 ≠ 0 → False := fun h => h cu0
  have k1 : c 36 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k4 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k5 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k6 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k7 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k8 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k9 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k10 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k11 : c 10 = 1 → c 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k12 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k13 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k14 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k15 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k16 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k17 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k18 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k19 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k20 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k21 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k22 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k23 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k24 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k25 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k26 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k27 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k28 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k29 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k30 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k31 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k33 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k34 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k35 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k36 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k37 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k38 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k39 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k40 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k41 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k42 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k43 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k44 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k45 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k46 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k48 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k49 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k50 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k51 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k52 : c 0 = 0 → c 2 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k53 : c 0 = 1 → c 12 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k54 : c 0 = 2 → c 12 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k55 : c 0 = 1 → c 38 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k56 : c 0 = 2 → c 38 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k57 : c 2 = 0 → c 22 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k58 : c 2 = 0 → c 37 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k59 : c 3 = 0 → c 18 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k60 : c 3 = 2 → c 18 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k61 : c 3 = 0 → c 31 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k62 : c 3 = 1 → c 31 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k63 : c 3 = 2 → c 31 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k64 : c 3 = 0 → c 32 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k65 : c 3 = 1 → c 32 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k66 : c 3 = 2 → c 32 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k67 : c 3 = 0 → c 39 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k68 : c 3 = 2 → c 39 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k69 : c 4 = 0 → c 9 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k70 : c 4 = 1 → c 9 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k71 : c 4 = 2 → c 9 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k72 : c 4 = 0 → c 12 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k73 : c 4 = 1 → c 12 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k74 : c 4 = 2 → c 12 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k75 : c 4 = 0 → c 26 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k76 : c 4 = 1 → c 26 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k77 : c 4 = 2 → c 26 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k78 : c 4 = 0 → c 38 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k79 : c 4 = 1 → c 38 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k80 : c 4 = 2 → c 38 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k81 : c 5 = 0 → c 29 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k82 : c 5 = 1 → c 29 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k83 : c 5 = 2 → c 29 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k84 : c 5 = 0 → c 31 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k85 : c 5 = 1 → c 31 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k86 : c 5 = 2 → c 31 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k87 : c 5 = 0 → c 34 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k88 : c 5 = 1 → c 34 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k89 : c 5 = 2 → c 34 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k90 : c 5 = 0 → c 35 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k91 : c 5 = 1 → c 35 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k92 : c 5 = 2 → c 35 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k93 : c 6 = 0 → c 9 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k94 : c 6 = 2 → c 9 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k95 : c 6 = 0 → c 27 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k96 : c 6 = 2 → c 27 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k97 : c 6 = 1 → c 36 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k98 : c 7 = 0 → c 24 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k99 : c 7 = 2 → c 24 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k100 : c 7 = 0 → c 26 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k101 : c 7 = 2 → c 26 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k102 : c 7 = 0 → c 33 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k103 : c 7 = 2 → c 33 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k104 : c 7 = 1 → c 36 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k105 : c 8 = 0 → c 9 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k106 : c 8 = 1 → c 9 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k107 : c 8 = 2 → c 9 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k108 : c 8 = 0 → c 12 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k109 : c 8 = 1 → c 12 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k110 : c 8 = 2 → c 12 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k111 : c 8 = 0 → c 27 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k112 : c 8 = 1 → c 27 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k113 : c 8 = 2 → c 27 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k114 : c 8 = 0 → c 40 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k115 : c 8 = 1 → c 40 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k116 : c 8 = 2 → c 40 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k117 : c 9 = 0 → c 46 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k118 : c 9 = 2 → c 46 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k119 : c 10 = 0 → c 20 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k120 : c 10 = 1 → c 20 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k121 : c 10 = 2 → c 20 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k122 : c 10 = 0 → c 26 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k123 : c 10 = 1 → c 26 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k124 : c 10 = 2 → c 26 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k125 : c 10 = 0 → c 38 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k126 : c 10 = 1 → c 38 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k127 : c 10 = 2 → c 38 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k128 : c 10 = 0 → c 41 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k129 : c 10 = 1 → c 41 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k130 : c 10 = 2 → c 41 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k131 : c 11 = 0 → c 27 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k132 : c 11 = 2 → c 27 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k133 : c 11 = 1 → c 36 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k134 : c 11 = 0 → c 45 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k135 : c 11 = 2 → c 45 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k136 : c 12 = 1 → c 22 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k137 : c 12 = 2 → c 22 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k138 : c 13 = 0 → c 29 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k139 : c 13 = 2 → c 29 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k140 : c 13 = 1 → c 36 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k141 : c 13 = 0 → c 45 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k142 : c 13 = 2 → c 45 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k143 : c 14 = 0 → c 31 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k144 : c 14 = 1 → c 31 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k145 : c 14 = 2 → c 31 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k146 : c 14 = 0 → c 32 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k147 : c 14 = 1 → c 32 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k148 : c 14 = 2 → c 32 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k149 : c 14 = 0 → c 34 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k150 : c 14 = 1 → c 34 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k151 : c 14 = 2 → c 34 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k152 : c 14 = 1 → c 42 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k153 : c 14 = 2 → c 42 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k154 : c 15 = 0 → c 16 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k155 : c 15 = 2 → c 16 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k156 : c 15 = 0 → c 24 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k157 : c 15 = 2 → c 24 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k158 : c 15 = 1 → c 36 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k159 : c 16 = 0 → c 25 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k160 : c 16 = 0 → c 40 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k161 : c 16 = 1 → c 40 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k162 : c 16 = 2 → c 40 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k163 : c 16 = 1 → c 44 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k164 : c 16 = 2 → c 44 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k165 : c 17 = 0 → c 34 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k166 : c 17 = 2 → c 34 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k167 : c 17 = 1 → c 36 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k168 : c 17 = 0 → c 42 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k169 : c 17 = 2 → c 42 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k170 : c 18 = 0 → c 33 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k171 : c 18 = 2 → c 33 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k172 : c 18 = 1 → c 36 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k173 : c 19 = 0 → c 27 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k174 : c 19 = 1 → c 27 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k175 : c 19 = 2 → c 27 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k176 : c 19 = 0 → c 40 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k177 : c 19 = 1 → c 40 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k178 : c 19 = 2 → c 40 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k179 : c 19 = 0 → c 44 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k180 : c 19 = 1 → c 44 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k181 : c 19 = 2 → c 44 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k182 : c 19 = 0 → c 45 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k183 : c 19 = 1 → c 45 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k184 : c 19 = 2 → c 45 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k185 : c 20 = 0 → c 32 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k186 : c 20 = 1 → c 32 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k187 : c 20 = 2 → c 32 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k188 : c 20 = 1 → c 37 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k189 : c 20 = 2 → c 37 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k190 : c 20 = 0 → c 42 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k191 : c 20 = 1 → c 42 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k192 : c 20 = 2 → c 42 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k193 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k194 : c 21 = 2 → c 29 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k195 : c 21 = 0 → c 34 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k196 : c 21 = 2 → c 34 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k197 : c 21 = 1 → c 36 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k198 : c 22 = 2 → c 25 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k199 : c 22 = 1 → c 40 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k200 : c 22 = 2 → c 40 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k201 : c 24 = 0 → c 35 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k202 : c 24 = 1 → c 35 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k203 : c 24 = 2 → c 35 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k204 : c 24 = 0 → c 44 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k205 : c 24 = 1 → c 44 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k206 : c 24 = 2 → c 44 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k207 : c 25 = 1 → c 36 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k208 : c 26 = 0 → c 43 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k209 : c 26 = 2 → c 43 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k210 : c 26 = 0 → c 46 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k211 : c 26 = 2 → c 46 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k212 : c 28 = 0 → c 29 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k213 : c 28 = 1 → c 29 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k214 : c 28 = 2 → c 29 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k215 : c 28 = 0 → c 35 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k216 : c 28 = 1 → c 35 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k217 : c 28 = 2 → c 35 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k218 : c 28 = 0 → c 44 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k219 : c 28 = 1 → c 44 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k220 : c 28 = 2 → c 44 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k221 : c 28 = 0 → c 45 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k222 : c 28 = 1 → c 45 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k223 : c 28 = 2 → c 45 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k224 : c 30 = 1 → c 36 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k225 : c 30 = 2 → c 37 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k226 : c 30 = 0 → c 42 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k227 : c 31 = 0 → c 33 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k228 : c 31 = 1 → c 33 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k229 : c 31 = 2 → c 33 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k230 : c 32 = 0 → c 41 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k231 : c 32 = 1 → c 41 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k232 : c 32 = 2 → c 41 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k233 : c 33 = 0 → c 35 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k234 : c 33 = 1 → c 35 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k235 : c 33 = 2 → c 35 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k236 : c 36 = 1 → c 39 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k237 : c 36 = 1 → c 43 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k238 : c 36 = 1 → c 46 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k239 : c 37 = 1 → c 38 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k240 : c 37 = 2 → c 38 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k241 : c 39 = 0 → c 41 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k242 : c 39 = 2 → c 41 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k243 : c 41 = 0 → c 43 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k244 : c 41 = 2 → c 43 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k245:c 0 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k52 a0 p0
  have k246:c 22 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k57 p0 a0
  have k247:c 37 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k58 p0 a0
  have k248:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k97 a0 p0
  have k249:c 7 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k104 a0 p0
  have k250:c 11 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k133 a0 p0
  have k251:c 13 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k140 a0 p0
  have k252:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k158 a0 p0
  have k253:c 17 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k167 a0 p0
  have k254:c 18 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k172 a0 p0
  have k255:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k197 a0 p0
  have k256:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k207 a0 p0
  have k257:c 30 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k224 a0 p0
  have k258:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k236 p0 a0
  have k259:c 43 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k237 p0 a0
  have k260:c 46 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k238 p0 a0
  have k261:c 38 = 2 → c 10 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k10 hu a1 p0)
   let p2:=fun hu=>k119 p1 hu
   let p3:=fun hu=>k247 hu
   let p4:=fun hu=>k240 hu a0
   let p5:=nn (fun hu=>k40 p3 hu p4)
   let p6:=fun hu=>k188 hu p5
   k22 p2 p6 a2
  have k262:c 9 = 1 → c 4 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k106 hu a0
   let p1:=fun hu=>k116 hu a2
   let p2:=nn (fun hu=>k8 hu p0 p1)
   let p3:=fun hu=>k108 p2 hu
   let p4:=fun hu=>k246 hu
   let p5:=fun hu=>k200 hu a2
   let p6:=nn (fun hu=>k24 p4 hu p5)
   let p7:=fun hu=>k136 hu p6
   let p8:=fun hu=>k70 hu a0
   let p9:=nn (fun hu=>k4 a1 p8 hu)
   let p10:=fun hu=>k74 p9 hu
   k13 p3 p7 p10
  have k263:c 9 = 0 → c 8 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k105 hu a0
   let p1:=nn (fun hu=>k8 p0 hu a1)
   let p2:=fun hu=>k112 p1 hu
   let p3:=fun hu=>k93 hu a0
   let p4:=fun hu=>k248 hu
   let p5:=nn (fun hu=>k6 p3 p4 hu)
   let p6:=fun hu=>k96 p5 hu
   k28 a2 p2 p6
  have k264:c 40 = 2 → c 38 ≠ 2 → c 27 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k245 hu
   let p1:=fun hu=>k116 hu a0
   let p2:=fun hu=>k263 hu p1 a2
   let p3:=nn (fun hu=>k9 p2 hu a3)
   let p4:=nn (fun hu=>k262 p3 hu a0)
   let p5:=fun hu=>k78 p4 hu
   let p6:=nn (fun hu=>k41 p5 hu a1)
   let p7:=fun hu=>k55 hu p6
   let p8:=fun hu=>k72 p4 hu
   let p9:=fun hu=>k246 hu
   let p10:=fun hu=>k200 hu a0
   let p11:=nn (fun hu=>k24 p9 hu p10)
   let p12:=fun hu=>k136 hu p11
   let p13:=nn (fun hu=>k13 p8 p12 hu)
   let p14:=fun hu=>k54 hu p13
   k2 p0 p7 p14
  have k265:c 40 = 1 → c 16 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k161 hu a0
   let p1:=nn (fun hu=>k17 hu p0 a1)
   let p2:=fun hu=>k159 p1 hu
   let p3:=fun hu=>k256 hu
   let p4:=fun hu=>k246 hu
   let p5:=fun hu=>k199 hu a0
   let p6:=nn (fun hu=>k24 p4 p5 hu)
   let p7:=fun hu=>k198 p6 hu
   k26 p2 p3 p7
  have k266:c 40 = 0 → c 45 = 2 → c 9 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k114 hu a0
   let p1:=fun hu=>k250 hu
   let p2:=fun hu=>k135 hu a1
   let p3:=nn (fun hu=>k12 hu p1 p2)
   let p4:=fun hu=>k131 p3 hu
   let p5:=fun hu=>k176 hu a0
   let p6:=fun hu=>k184 hu a1
   let p7:=nn (fun hu=>k20 p5 hu p6)
   let p8:=fun hu=>k174 p7 hu
   let p9:=nn (fun hu=>k28 p4 p8 hu)
   let p10:=fun hu=>k113 hu p9
   let p11:=nn (fun hu=>k8 p0 hu p10)
   let p12:=fun hu=>k263 hu p10 p4
   let p13:=nn (fun hu=>k9 p12 hu a2)
   k106 p11 p13
  have k267:c 34 = 0 → c 5 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k87 hu a0
   let p1:=nn (fun hu=>k5 p0 hu a1)
   let p2:=fun hu=>k82 p1 hu
   let p3:=fun hu=>k195 hu a0
   let p4:=fun hu=>k255 hu
   let p5:=nn (fun hu=>k23 p3 p4 hu)
   let p6:=fun hu=>k194 p5 hu
   k32 a2 p2 p6
  have k268:c 5 ≠ 2 → c 31 ≠ 1 → c 34 ≠ 2 → c 14 ≠ 0 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k267 hu a0 a4
   let p1:=nn (fun hu=>k38 p0 hu a2)
   let p2:=fun hu=>k88 hu p1
   let p3:=nn (fun hu=>k5 hu p2 a0)
   let p4:=fun hu=>k84 p3 hu
   let p5:=fun hu=>k150 hu p1
   let p6:=nn (fun hu=>k15 a3 p5 hu)
   let p7:=fun hu=>k145 p6 hu
   k34 p4 a1 p7
  have k269:c 31 ≠ 1 → c 34 ≠ 2 → c 14 ≠ 0 → c 24 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k251 hu
   let p1:=fun hu=>k142 hu a4
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k138 p2 hu
   let p4:=nn (fun hu=>k268 hu a0 a1 a2 p3)
   let p5:=fun hu=>k83 p4 hu
   let p6:=nn (fun hu=>k32 p3 hu p5)
   let p7:=fun hu=>k213 hu p6
   let p8:=fun hu=>k223 hu a4
   let p9:=nn (fun hu=>k29 hu p7 p8)
   let p10:=fun hu=>k215 p9 hu
   let p11:=fun hu=>k92 p4 hu
   let p12:=nn (fun hu=>k39 p10 hu p11)
   let p13:=fun hu=>k202 hu p12
   let p14:=nn (fun hu=>k25 hu p13 a3)
   let p15:=fun hu=>k98 hu p14
   let p16:=fun hu=>k249 hu
   let p17:=fun hu=>k86 p4 hu
   let p18:=nn (fun hu=>k34 hu a0 p17)
   let p19:=fun hu=>k227 p18 hu
   let p20:=fun hu=>k234 hu p12
   let p21:=nn (fun hu=>k37 p19 p20 hu)
   let p22:=fun hu=>k103 hu p21
   k7 p15 p16 p22
  have k270:c 31 = 1 → c 3 ≠ 0 → c 24 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k251 hu
   let p1:=fun hu=>k142 hu a3
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k138 p2 hu
   let p4:=fun hu=>k249 hu
   let p5:=fun hu=>k254 hu
   let p6:=fun hu=>k62 hu a0
   let p7:=nn (fun hu=>k3 a1 p6 hu)
   let p8:=fun hu=>k60 p7 hu
   let p9:=nn (fun hu=>k19 hu p5 p8)
   let p10:=fun hu=>k170 p9 hu
   let p11:=fun hu=>k228 a0 hu
   let p12:=nn (fun hu=>k37 p10 p11 hu)
   let p13:=fun hu=>k103 hu p12
   let p14:=nn (fun hu=>k7 hu p4 p13)
   let p15:=fun hu=>k98 p14 hu
   let p16:=nn (fun hu=>k25 p15 hu a2)
   let p17:=fun hu=>k202 p16 hu
   let p18:=fun hu=>k235 p12 hu
   let p19:=nn (fun hu=>k39 hu p17 p18)
   let p20:=fun hu=>k215 hu p19
   let p21:=fun hu=>k223 hu a3
   let p22:=nn (fun hu=>k29 p20 hu p21)
   let p23:=fun hu=>k213 p22 hu
   let p24:=fun hu=>k90 hu p19
   let p25:=fun hu=>k85 hu a0
   let p26:=nn (fun hu=>k5 p24 p25 hu)
   let p27:=fun hu=>k83 p26 hu
   k32 p3 p23 p27
  have k271:c 32 = 0 → c 42 ≠ 2 → c 24 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 hu
   let p1:=fun hu=>k64 hu a0
   let p2:=fun hu=>k270 hu p1 a2 a3
   let p3:=fun hu=>k146 hu a0
   let p4:=nn (fun hu=>k269 p2 hu p3 a2 a3)
   let p5:=fun hu=>k166 hu p4
   let p6:=nn (fun hu=>k18 hu p0 p5)
   let p7:=fun hu=>k168 p6 hu
   let p8:=fun hu=>k151 hu p4
   let p9:=nn (fun hu=>k15 p3 hu p8)
   let p10:=fun hu=>k152 p9 hu
   k47 p7 p10 a1
  have k272:c 44 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k258 hu
   let p1:=fun hu=>k118 hu a2
   let p2:=fun hu=>k266 hu a1 p1
   let p3:=fun hu=>k164 hu a0
   let p4:=fun hu=>k265 hu p3
   let p5:=nn (fun hu=>k43 p2 p4 hu)
   let p6:=fun hu=>k116 hu p5
   let p7:=fun hu=>k250 hu
   let p8:=fun hu=>k135 hu a1
   let p9:=nn (fun hu=>k12 hu p7 p8)
   let p10:=fun hu=>k131 p9 hu
   let p11:=fun hu=>k263 hu p6 p10
   let p12:=nn (fun hu=>k9 p11 hu p1)
   let p13:=nn (fun hu=>k262 p12 hu p5)
   let p14:=fun hu=>k75 p13 hu
   let p15:=fun hu=>k211 hu a2
   let p16:=nn (fun hu=>k27 p14 hu p15)
   let p17:=fun hu=>k123 hu p16
   let p18:=nn (fun hu=>k264 p5 hu p10 p1)
   let p19:=fun hu=>k127 hu p18
   let p20:=nn (fun hu=>k10 hu p17 p19)
   let p21:=fun hu=>k128 p20 hu
   let p22:=nn (fun hu=>k261 p18 p17 hu)
   let p23:=fun hu=>k192 p22 hu
   let p24:=fun hu=>k206 hu a0
   let p25:=fun hu=>k271 hu p23 p24 a1
   let p26:=fun hu=>k187 p22 hu
   let p27:=nn (fun hu=>k36 p25 hu p26)
   let p28:=fun hu=>k231 p27 hu
   let p29:=nn (fun hu=>k45 p21 p28 hu)
   let p30:=fun hu=>k242 hu p29
   let p31:=nn (fun hu=>k42 hu p0 p30)
   let p32:=fun hu=>k67 hu p31
   let p33:=fun hu=>k270 hu p32 p24 a1
   let p34:=fun hu=>k65 hu p27
   let p35:=nn (fun hu=>k3 p32 p34 hu)
   let p36:=fun hu=>k63 p35 hu
   let p37:=nn (fun hu=>k34 hu p33 p36)
   let p38:=fun hu=>k143 hu p37
   let p39:=fun hu=>k147 hu p27
   let p40:=nn (fun hu=>k15 p38 p39 hu)
   let p41:=nn (fun hu=>k269 p33 hu p38 p24 a1)
   k151 p40 p41
  have k273:c 40 = 2 → c 20 ≠ 2 → c 27 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 hu a0
   let p1:=fun hu=>k263 hu p0 a2
   let p2:=fun hu=>k118 hu a3
   let p3:=nn (fun hu=>k9 p1 hu p2)
   let p4:=nn (fun hu=>k262 p3 hu a0)
   let p5:=fun hu=>k75 p4 hu
   let p6:=nn (fun hu=>k264 a0 hu a2 p2)
   let p7:=nn (fun hu=>k261 p6 hu a1)
   let p8:=fun hu=>k123 p7 hu
   let p9:=fun hu=>k211 hu a3
   k27 p5 p8 p9
  have k274:c 40 = 1 → c 31 ≠ 1 → c 5 ≠ 2 → c 44 ≠ 2 → c 28 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k177 hu a0
   let p1:=nn (fun hu=>k20 hu p0 a5)
   let p2:=fun hu=>k179 p1 hu
   let p3:=nn (fun hu=>k49 p2 hu a3)
   let p4:=fun hu=>k219 hu p3
   let p5:=nn (fun hu=>k29 hu p4 a4)
   let p6:=fun hu=>k215 p5 hu
   let p7:=fun hu=>k252 hu
   let p8:=nn (fun hu=>k265 a0 hu)
   let p9:=fun hu=>k155 hu p8
   let p10:=nn (fun hu=>k16 hu p7 p9)
   let p11:=fun hu=>k156 p10 hu
   let p12:=fun hu=>k205 hu p3
   let p13:=nn (fun hu=>k25 p11 p12 hu)
   let p14:=fun hu=>k203 p13 hu
   let p15:=nn (fun hu=>k39 p6 hu p14)
   let p16:=fun hu=>k91 hu p15
   let p17:=nn (fun hu=>k5 hu p16 a2)
   let p18:=fun hu=>k84 p17 hu
   let p19:=fun hu=>k249 hu
   let p20:=fun hu=>k99 hu p13
   let p21:=nn (fun hu=>k7 hu p19 p20)
   let p22:=fun hu=>k102 p21 hu
   let p23:=fun hu=>k234 hu p15
   let p24:=nn (fun hu=>k37 p22 p23 hu)
   let p25:=fun hu=>k229 hu p24
   k34 p18 a1 p25
  have k275:c 31 ≠ 1 → c 32 ≠ 0 → c 34 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k118 hu a4
   let p1:=fun hu=>k266 hu a3 p0
   let p2:=fun hu=>k89 hu a2
   let p3:=fun hu=>k272 hu a3 a4
   let p4:=fun hu=>k223 hu a3
   let p5:=fun hu=>k184 hu a3
   let p6:=fun hu=>k274 hu a0 p2 p3 p4 p5
   let p7:=nn (fun hu=>k43 p1 p6 hu)
   let p8:=fun hu=>k250 hu
   let p9:=fun hu=>k135 hu a3
   let p10:=nn (fun hu=>k12 hu p8 p9)
   let p11:=fun hu=>k131 p10 hu
   let p12:=nn (fun hu=>k273 p7 hu p11 a4)
   let p13:=fun hu=>k187 p12 hu
   let p14:=nn (fun hu=>k36 a1 hu p13)
   let p15:=fun hu=>k65 hu p14
   let p16:=fun hu=>k147 hu p14
   let p17:=fun hu=>k151 hu a2
   let p18:=nn (fun hu=>k15 hu p16 p17)
   let p19:=fun hu=>k143 p18 hu
   let p20:=nn (fun hu=>k34 p19 a0 hu)
   let p21:=fun hu=>k63 hu p20
   let p22:=nn (fun hu=>k3 hu p15 p21)
   let p23:=fun hu=>k67 p22 hu
   let p24:=fun hu=>k258 hu
   let p25:=fun hu=>k116 hu p7
   let p26:=fun hu=>k263 hu p25 p11
   let p27:=nn (fun hu=>k9 p26 hu p0)
   let p28:=nn (fun hu=>k262 p27 hu p7)
   let p29:=fun hu=>k75 p28 hu
   let p30:=fun hu=>k211 hu a4
   let p31:=nn (fun hu=>k27 p29 hu p30)
   let p32:=fun hu=>k123 hu p31
   let p33:=fun hu=>k121 hu p12
   let p34:=nn (fun hu=>k10 hu p32 p33)
   let p35:=fun hu=>k128 p34 hu
   let p36:=fun hu=>k231 p14 hu
   let p37:=nn (fun hu=>k45 p35 p36 hu)
   let p38:=fun hu=>k242 hu p37
   k42 p23 p24 p38
  have k276:c 40 = 2 → c 35 ≠ 0 → c 31 = 1 → c 32 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k258 hu
   let p1:=fun hu=>k116 hu a0
   let p2:=fun hu=>k250 hu
   let p3:=fun hu=>k135 hu a4
   let p4:=nn (fun hu=>k12 hu p2 p3)
   let p5:=fun hu=>k131 p4 hu
   let p6:=fun hu=>k263 hu p1 p5
   let p7:=fun hu=>k118 hu a5
   let p8:=nn (fun hu=>k9 p6 hu p7)
   let p9:=nn (fun hu=>k262 p8 hu a0)
   let p10:=fun hu=>k75 p9 hu
   let p11:=fun hu=>k211 hu a5
   let p12:=nn (fun hu=>k27 p10 hu p11)
   let p13:=fun hu=>k123 hu p12
   let p14:=nn (fun hu=>k273 a0 hu p5 a5)
   let p15:=fun hu=>k121 hu p14
   let p16:=nn (fun hu=>k10 hu p13 p15)
   let p17:=fun hu=>k128 p16 hu
   let p18:=fun hu=>k187 p14 hu
   let p19:=nn (fun hu=>k36 a3 hu p18)
   let p20:=fun hu=>k231 p19 hu
   let p21:=nn (fun hu=>k45 p17 p20 hu)
   let p22:=fun hu=>k242 hu p21
   let p23:=nn (fun hu=>k42 hu p0 p22)
   let p24:=fun hu=>k67 hu p23
   let p25:=nn (fun hu=>k270 a2 p24 hu a4)
   let p26:=fun hu=>k203 p25 hu
   let p27:=nn (fun hu=>k39 a1 hu p26)
   let p28:=fun hu=>k216 hu p27
   let p29:=fun hu=>k223 hu a4
   let p30:=nn (fun hu=>k29 hu p28 p29)
   let p31:=fun hu=>k218 p30 hu
   let p32:=fun hu=>k252 hu
   let p33:=fun hu=>k157 hu p25
   let p34:=nn (fun hu=>k16 hu p32 p33)
   let p35:=fun hu=>k154 p34 hu
   let p36:=fun hu=>k162 hu a0
   let p37:=nn (fun hu=>k17 p35 hu p36)
   let p38:=fun hu=>k163 p37 hu
   let p39:=fun hu=>k272 hu a4 a5
   k49 p31 p38 p39
  have k277:c 32 ≠ 0 → c 34 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k249 hu
   let p1:=fun hu=>k252 hu
   let p2:=fun hu=>k118 hu a3
   let p3:=fun hu=>k266 hu a2 p2
   let p4:=nn (fun hu=>k275 hu a0 a1 a2 a3)
   let p5:=fun hu=>k85 hu p4
   let p6:=fun hu=>k89 hu a1
   let p7:=nn (fun hu=>k5 hu p5 p6)
   let p8:=fun hu=>k90 p7 hu
   let p9:=fun hu=>k276 hu p8 p4 a0 a2 a3
   let p10:=nn (fun hu=>k43 p3 hu p9)
   let p11:=nn (fun hu=>k265 p10 hu)
   let p12:=fun hu=>k155 hu p11
   let p13:=nn (fun hu=>k16 hu p1 p12)
   let p14:=fun hu=>k156 p13 hu
   let p15:=fun hu=>k177 hu p10
   let p16:=fun hu=>k184 hu a2
   let p17:=nn (fun hu=>k20 hu p15 p16)
   let p18:=fun hu=>k179 p17 hu
   let p19:=fun hu=>k272 hu a2 a3
   let p20:=nn (fun hu=>k49 p18 hu p19)
   let p21:=fun hu=>k205 hu p20
   let p22:=nn (fun hu=>k25 p14 p21 hu)
   let p23:=fun hu=>k99 hu p22
   let p24:=nn (fun hu=>k7 hu p0 p23)
   let p25:=fun hu=>k100 p24 hu
   let p26:=fun hu=>k211 hu a3
   let p27:=nn (fun hu=>k27 p25 hu p26)
   let p28:=fun hu=>k76 hu p27
   let p29:=fun hu=>k123 hu p27
   let p30:=fun hu=>k258 hu
   let p31:=fun hu=>k254 hu
   let p32:=fun hu=>k102 p24 hu
   let p33:=fun hu=>k228 p4 hu
   let p34:=nn (fun hu=>k37 p32 p33 hu)
   let p35:=fun hu=>k171 hu p34
   let p36:=nn (fun hu=>k19 hu p31 p35)
   let p37:=fun hu=>k59 hu p36
   let p38:=fun hu=>k62 hu p4
   let p39:=nn (fun hu=>k3 p37 p38 hu)
   let p40:=fun hu=>k68 p39 hu
   let p41:=nn (fun hu=>k42 hu p30 p40)
   let p42:=fun hu=>k241 p41 hu
   let p43:=fun hu=>k66 p39 hu
   let p44:=nn (fun hu=>k36 a0 hu p43)
   let p45:=fun hu=>k231 p44 hu
   let p46:=nn (fun hu=>k45 p42 p45 hu)
   let p47:=fun hu=>k130 hu p46
   let p48:=nn (fun hu=>k10 hu p29 p47)
   let p49:=fun hu=>k125 p48 hu
   let p50:=fun hu=>k247 hu
   let p51:=fun hu=>k119 p48 hu
   let p52:=fun hu=>k186 hu p44
   let p53:=nn (fun hu=>k22 p51 p52 hu)
   let p54:=fun hu=>k189 p53 hu
   let p55:=nn (fun hu=>k40 p50 hu p54)
   let p56:=fun hu=>k239 p55 hu
   let p57:=nn (fun hu=>k41 p49 p56 hu)
   let p58:=fun hu=>k80 hu p57
   let p59:=nn (fun hu=>k4 hu p28 p58)
   let p60:=fun hu=>k72 p59 hu
   let p61:=fun hu=>k245 hu
   let p62:=fun hu=>k56 hu p57
   let p63:=nn (fun hu=>k2 p61 hu p62)
   let p64:=fun hu=>k53 p63 hu
   let p65:=fun hu=>k246 hu
   let p66:=fun hu=>k199 hu p10
   let p67:=nn (fun hu=>k24 p65 p66 hu)
   let p68:=fun hu=>k137 hu p67
   k13 p60 p64 p68
  have k278:c 34 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k118 hu a2
   let p1:=fun hu=>k266 hu a1 p0
   let p2:=nn (fun hu=>k277 hu a0 a1 a2)
   let p3:=fun hu=>k146 hu p2
   let p4:=fun hu=>k151 hu a0
   let p5:=nn (fun hu=>k15 p3 hu p4)
   let p6:=fun hu=>k144 p5 hu
   let p7:=fun hu=>k89 hu a0
   let p8:=fun hu=>k272 hu a1 a2
   let p9:=fun hu=>k223 hu a1
   let p10:=fun hu=>k184 hu a1
   let p11:=fun hu=>k274 hu p6 p7 p8 p9 p10
   let p12:=nn (fun hu=>k43 p1 p11 hu)
   let p13:=fun hu=>k253 hu
   let p14:=fun hu=>k166 hu a0
   let p15:=nn (fun hu=>k18 hu p13 p14)
   let p16:=fun hu=>k168 p15 hu
   let p17:=fun hu=>k152 p5 hu
   let p18:=nn (fun hu=>k47 p16 p17 hu)
   let p19:=fun hu=>k192 hu p18
   let p20:=fun hu=>k250 hu
   let p21:=fun hu=>k135 hu a1
   let p22:=nn (fun hu=>k12 hu p20 p21)
   let p23:=fun hu=>k131 p22 hu
   k273 p12 p19 p23 a2
  have k279:c 32 = 0 → c 31 ≠ 1 → c 42 ≠ 2 → c 16 ≠ 2 → c 34 ≠ 2 → c 44 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k251 hu
   let p1:=fun hu=>k142 hu a6
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k138 p2 hu
   let p4:=fun hu=>k146 hu a0
   let p5:=nn (fun hu=>k268 hu a1 a4 p4 p3)
   let p6:=fun hu=>k83 p5 hu
   let p7:=nn (fun hu=>k32 p3 hu p6)
   let p8:=fun hu=>k213 hu p7
   let p9:=fun hu=>k223 hu a6
   let p10:=nn (fun hu=>k29 hu p8 p9)
   let p11:=fun hu=>k252 hu
   let p12:=nn (fun hu=>k269 a1 a4 p4 hu a6)
   let p13:=fun hu=>k157 hu p12
   let p14:=nn (fun hu=>k16 hu p11 p13)
   let p15:=fun hu=>k154 p14 hu
   let p16:=nn (fun hu=>k17 p15 hu a3)
   let p17:=fun hu=>k163 p16 hu
   let p18:=nn (fun hu=>k49 hu p17 a5)
   k218 p10 p18
  have k280:c 31 ≠ 1 → c 41 ≠ 0 → c 42 ≠ 2 → c 32 ≠ 2 → c 16 ≠ 2 → c 34 ≠ 2 → c 44 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k251 hu
   let p1:=fun hu=>k142 hu a7
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k138 p2 hu
   let p4:=fun hu=>k258 hu
   let p5:=fun hu=>k279 hu a0 a2 a4 a5 a6 a7
   let p6:=nn (fun hu=>k36 p5 hu a3)
   let p7:=fun hu=>k231 p6 hu
   let p8:=nn (fun hu=>k45 a1 p7 hu)
   let p9:=fun hu=>k242 hu p8
   let p10:=nn (fun hu=>k42 hu p4 p9)
   let p11:=fun hu=>k67 hu p10
   let p12:=fun hu=>k65 hu p6
   let p13:=nn (fun hu=>k3 p11 p12 hu)
   let p14:=fun hu=>k63 p13 hu
   let p15:=nn (fun hu=>k34 hu a0 p14)
   let p16:=fun hu=>k143 hu p15
   let p17:=nn (fun hu=>k268 hu a0 a5 p16 p3)
   let p18:=fun hu=>k83 p17 hu
   let p19:=nn (fun hu=>k32 p3 hu p18)
   let p20:=fun hu=>k213 hu p19
   let p21:=fun hu=>k223 hu a7
   let p22:=nn (fun hu=>k29 hu p20 p21)
   let p23:=fun hu=>k218 p22 hu
   let p24:=fun hu=>k252 hu
   let p25:=nn (fun hu=>k269 a0 a5 p16 hu a7)
   let p26:=fun hu=>k157 hu p25
   let p27:=nn (fun hu=>k16 hu p24 p26)
   let p28:=fun hu=>k154 p27 hu
   let p29:=nn (fun hu=>k17 p28 hu a4)
   let p30:=fun hu=>k163 p29 hu
   k49 p23 p30 a6
  have k281:c 35 = 0 → c 5 ≠ 1 → c 45 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k251 hu
   let p1:=fun hu=>k142 hu a2
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k138 p2 hu
   let p4:=fun hu=>k215 hu a0
   let p5:=fun hu=>k223 hu a2
   let p6:=nn (fun hu=>k29 p4 hu p5)
   let p7:=fun hu=>k213 p6 hu
   let p8:=fun hu=>k90 hu a0
   let p9:=nn (fun hu=>k5 p8 a1 hu)
   let p10:=fun hu=>k83 p9 hu
   k32 p3 p7 p10
  have k282:c 40 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k116 hu a0
   let p1:=fun hu=>k250 hu
   let p2:=fun hu=>k135 hu a1
   let p3:=nn (fun hu=>k12 hu p1 p2)
   let p4:=fun hu=>k131 p3 hu
   let p5:=fun hu=>k263 hu p0 p4
   let p6:=fun hu=>k118 hu a2
   let p7:=nn (fun hu=>k9 p5 hu p6)
   let p8:=nn (fun hu=>k262 p7 hu a0)
   let p9:=fun hu=>k75 p8 hu
   let p10:=fun hu=>k211 hu a2
   let p11:=nn (fun hu=>k27 p9 hu p10)
   let p12:=fun hu=>k123 hu p11
   let p13:=nn (fun hu=>k273 a0 hu p4 a2)
   let p14:=fun hu=>k121 hu p13
   let p15:=nn (fun hu=>k10 hu p12 p14)
   let p16:=fun hu=>k128 p15 hu
   let p17:=fun hu=>k192 p13 hu
   let p18:=fun hu=>k187 p13 hu
   let p19:=fun hu=>k162 hu a0
   let p20:=fun hu=>k278 hu a1 a2
   let p21:=fun hu=>k272 hu a1 a2
   let p22:=nn (fun hu=>k280 hu p16 p17 p18 p19 p20 p21 a1)
   let p23:=fun hu=>k85 hu p22
   let p24:=fun hu=>k281 hu p23 a1
   let p25:=nn (fun hu=>k276 a0 p24 p22 hu a1 a2)
   let p26:=fun hu=>k64 hu p25
   let p27:=nn (fun hu=>k270 p22 p26 hu a1)
   let p28:=fun hu=>k203 p27 hu
   let p29:=nn (fun hu=>k39 p24 hu p28)
   let p30:=fun hu=>k216 hu p29
   let p31:=fun hu=>k223 hu a1
   let p32:=nn (fun hu=>k29 hu p30 p31)
   let p33:=fun hu=>k218 p32 hu
   let p34:=fun hu=>k252 hu
   let p35:=fun hu=>k157 hu p27
   let p36:=nn (fun hu=>k16 hu p34 p35)
   let p37:=fun hu=>k154 p36 hu
   let p38:=nn (fun hu=>k17 p37 hu p19)
   let p39:=fun hu=>k163 p38 hu
   k49 p33 p39 p21
  have k283:c 38 = 2 → c 4 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k80 hu a0
   let p1:=nn (fun hu=>k4 hu a1 p0)
   let p2:=fun hu=>k72 p1 hu
   let p3:=fun hu=>k245 hu
   let p4:=fun hu=>k56 hu a0
   let p5:=nn (fun hu=>k2 p3 hu p4)
   let p6:=fun hu=>k53 p5 hu
   k13 p2 p6 a2
  have k284:c 37 = 2 → c 42 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k257 hu
   let p1:=fun hu=>k225 hu a0
   let p2:=nn (fun hu=>k33 hu p0 p1)
   let p3:=fun hu=>k226 p2 hu
   let p4:=fun hu=>k189 hu a0
   let p5:=nn (fun hu=>k22 a2 hu p4)
   let p6:=fun hu=>k191 p5 hu
   k47 p3 p6 a1
  have k285:c 32 = 0 → c 14 ≠ 1 → c 38 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 hu
   let p1:=fun hu=>k146 hu a0
   let p2:=nn (fun hu=>k15 p1 a1 hu)
   let p3:=fun hu=>k153 p2 hu
   let p4:=fun hu=>k185 hu a0
   let p5:=fun hu=>k284 hu p3 p4
   let p6:=nn (fun hu=>k40 p0 hu p5)
   let p7:=fun hu=>k239 p6 hu
   let p8:=nn (fun hu=>k41 hu p7 a2)
   let p9:=fun hu=>k125 hu p8
   let p10:=fun hu=>k188 hu p6
   let p11:=nn (fun hu=>k22 p4 p10 hu)
   let p12:=fun hu=>k121 hu p11
   k10 p9 a3 p12
  have k286:c 31 = 1 → c 38 ≠ 2 → c 3 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 hu
   let p1:=fun hu=>k258 hu
   let p2:=fun hu=>k62 hu a0
   let p3:=nn (fun hu=>k3 a2 p2 hu)
   let p4:=fun hu=>k68 p3 hu
   let p5:=nn (fun hu=>k42 hu p1 p4)
   let p6:=fun hu=>k241 p5 hu
   let p7:=fun hu=>k144 hu a0
   let p8:=fun hu=>k285 hu p7 a1 a3
   let p9:=fun hu=>k66 p3 hu
   let p10:=nn (fun hu=>k36 p8 hu p9)
   let p11:=fun hu=>k231 p10 hu
   let p12:=nn (fun hu=>k45 p6 p11 hu)
   let p13:=fun hu=>k130 hu p12
   let p14:=nn (fun hu=>k10 hu a3 p13)
   let p15:=fun hu=>k125 p14 hu
   let p16:=nn (fun hu=>k41 p15 hu a1)
   let p17:=fun hu=>k239 hu p16
   let p18:=fun hu=>k119 p14 hu
   let p19:=fun hu=>k186 hu p10
   let p20:=nn (fun hu=>k22 p18 p19 hu)
   let p21:=fun hu=>k189 p20 hu
   k40 p0 p17 p21
  have k287:c 20 = 2 → c 38 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k121 hu a0
   let p1:=nn (fun hu=>k10 hu a2 p0)
   let p2:=fun hu=>k125 p1 hu
   let p3:=fun hu=>k247 hu
   let p4:=fun hu=>k189 a0 hu
   let p5:=nn (fun hu=>k40 p3 hu p4)
   let p6:=fun hu=>k239 p5 hu
   k41 p2 p6 a1
  have k288:c 32 = 1 → c 41 ≠ 2 → c 3 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k45 hu p0 a1)
   let p2:=fun hu=>k241 hu p1
   let p3:=fun hu=>k258 hu
   let p4:=fun hu=>k65 hu a0
   let p5:=nn (fun hu=>k3 a2 p4 hu)
   let p6:=fun hu=>k68 p5 hu
   k42 p2 p3 p6
  have k289:c 20 = 0 → c 32 ≠ 0 → c 14 ≠ 0 → c 3 ≠ 0 → c 10 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k119 hu a0
   let p1:=nn (fun hu=>k10 p0 a4 hu)
   let p2:=fun hu=>k130 p1 hu
   let p3:=fun hu=>k288 hu p2 a3
   let p4:=nn (fun hu=>k36 a1 p3 hu)
   let p5:=fun hu=>k148 hu p4
   let p6:=nn (fun hu=>k15 a2 hu p5)
   let p7:=fun hu=>k150 p6 hu
   let p8:=nn (fun hu=>k38 hu p7 a5)
   let p9:=fun hu=>k165 hu p8
   let p10:=fun hu=>k253 hu
   let p11:=fun hu=>k190 a0 hu
   let p12:=fun hu=>k152 p6 hu
   let p13:=nn (fun hu=>k47 p11 p12 hu)
   let p14:=fun hu=>k169 hu p13
   k18 p9 p10 p14
  have k290:c 32 ≠ 0 → c 20 ≠ 2 → c 14 ≠ 0 → c 3 ≠ 0 → c 10 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k253 hu
   let p1:=fun hu=>k247 hu
   let p2:=fun hu=>k289 hu a0 a2 a3 a4 a5
   let p3:=nn (fun hu=>k22 p2 hu a1)
   let p4:=fun hu=>k188 p3 hu
   let p5:=nn (fun hu=>k40 p1 p4 hu)
   let p6:=nn (fun hu=>k284 p5 hu p2)
   let p7:=fun hu=>k169 hu p6
   let p8:=nn (fun hu=>k18 hu p0 p7)
   let p9:=fun hu=>k186 p3 hu
   let p10:=nn (fun hu=>k36 a0 p9 hu)
   let p11:=fun hu=>k148 hu p10
   let p12:=nn (fun hu=>k15 a2 hu p11)
   let p13:=fun hu=>k150 p12 hu
   let p14:=nn (fun hu=>k38 hu p13 a5)
   k165 p8 p14
  have k291:c 45 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k249 hu
   let p1:=fun hu=>k252 hu
   let p2:=fun hu=>k118 hu a1
   let p3:=fun hu=>k266 hu a0 p2
   let p4:=fun hu=>k282 hu a0 a1
   let p5:=nn (fun hu=>k43 p3 hu p4)
   let p6:=nn (fun hu=>k265 p5 hu)
   let p7:=fun hu=>k155 hu p6
   let p8:=nn (fun hu=>k16 hu p1 p7)
   let p9:=fun hu=>k156 p8 hu
   let p10:=fun hu=>k177 hu p5
   let p11:=fun hu=>k184 hu a0
   let p12:=nn (fun hu=>k20 hu p10 p11)
   let p13:=fun hu=>k179 p12 hu
   let p14:=fun hu=>k272 hu a0 a1
   let p15:=nn (fun hu=>k49 p13 hu p14)
   let p16:=fun hu=>k205 hu p15
   let p17:=nn (fun hu=>k25 p9 p16 hu)
   let p18:=fun hu=>k99 hu p17
   let p19:=nn (fun hu=>k7 hu p0 p18)
   let p20:=fun hu=>k100 p19 hu
   let p21:=fun hu=>k211 hu a1
   let p22:=nn (fun hu=>k27 p20 hu p21)
   let p23:=fun hu=>k76 hu p22
   let p24:=fun hu=>k246 hu
   let p25:=fun hu=>k199 hu p5
   let p26:=nn (fun hu=>k24 p24 p25 hu)
   let p27:=fun hu=>k137 hu p26
   let p28:=fun hu=>k283 hu p23 p27
   let p29:=fun hu=>k123 hu p22
   let p30:=fun hu=>k287 hu p28 p29
   let p31:=fun hu=>k254 hu
   let p32:=fun hu=>k102 p19 hu
   let p33:=fun hu=>k219 hu p15
   let p34:=fun hu=>k223 hu a0
   let p35:=nn (fun hu=>k29 hu p33 p34)
   let p36:=fun hu=>k215 p35 hu
   let p37:=fun hu=>k203 p17 hu
   let p38:=nn (fun hu=>k39 p36 hu p37)
   let p39:=fun hu=>k234 hu p38
   let p40:=nn (fun hu=>k37 p32 p39 hu)
   let p41:=fun hu=>k171 hu p40
   let p42:=nn (fun hu=>k19 hu p31 p41)
   let p43:=fun hu=>k59 hu p42
   let p44:=fun hu=>k286 hu p28 p43 p29
   let p45:=fun hu=>k229 hu p40
   let p46:=nn (fun hu=>k34 hu p44 p45)
   let p47:=fun hu=>k143 hu p46
   let p48:=fun hu=>k278 hu a0 a1
   let p49:=nn (fun hu=>k290 hu p30 p47 p43 p29 p48)
   let p50:=nn (fun hu=>k285 p49 hu p28 p29)
   let p51:=fun hu=>k150 p50 hu
   let p52:=nn (fun hu=>k38 hu p51 p48)
   let p53:=fun hu=>k165 hu p52
   let p54:=fun hu=>k253 hu
   let p55:=nn (fun hu=>k18 p53 p54 hu)
   let p56:=fun hu=>k247 hu
   let p57:=fun hu=>k185 hu p49
   let p58:=nn (fun hu=>k22 p57 hu p30)
   let p59:=fun hu=>k188 p58 hu
   let p60:=nn (fun hu=>k40 p56 p59 hu)
   let p61:=nn (fun hu=>k284 p60 hu p57)
   k169 p55 p61
  have k292:c 44 = 1 → c 16 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k205 hu a0
   let p1:=nn (fun hu=>k25 hu p0 a2)
   let p2:=fun hu=>k156 hu p1
   let p3:=fun hu=>k252 hu
   let p4:=fun hu=>k163 hu a0
   let p5:=nn (fun hu=>k17 a1 p4 hu)
   let p6:=fun hu=>k155 hu p5
   k16 p2 p3 p6
  have k293:c 22 = 2 → c 24 ≠ 2 → c 44 ≠ 0 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k256 hu
   let p1:=fun hu=>k198 a0 hu
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k159 hu p2
   let p4:=fun hu=>k292 hu p3 a1
   let p5:=nn (fun hu=>k49 a2 p4 hu)
   let p6:=fun hu=>k181 hu p5
   let p7:=nn (fun hu=>k20 hu a3 p6)
   let p8:=fun hu=>k164 hu p5
   let p9:=fun hu=>k265 hu p8
   let p10:=fun hu=>k200 a0 hu
   let p11:=nn (fun hu=>k43 hu p9 p10)
   k176 p7 p11
  have k294:c 19 = 0 → c 40 ≠ 1 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k176 a0 hu
   let p1:=fun hu=>k173 a0 hu
   let p2:=fun hu=>k273 hu a2 p1 a3
   k43 p0 a1 p2
  have k295:c 5 = 1 → c 29 ≠ 0 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k251 hu
   let p1:=fun hu=>k82 a0 hu
   let p2:=nn (fun hu=>k32 a1 p1 hu)
   let p3:=fun hu=>k139 hu p2
   let p4:=nn (fun hu=>k14 hu p0 p3)
   let p5:=fun hu=>k141 p4 hu
   let p6:=fun hu=>k291 hu a3
   let p7:=nn (fun hu=>k50 p5 hu p6)
   let p8:=fun hu=>k222 hu p7
   let p9:=fun hu=>k214 hu p2
   let p10:=nn (fun hu=>k29 hu p8 p9)
   let p11:=fun hu=>k218 p10 hu
   let p12:=fun hu=>k246 hu
   let p13:=fun hu=>k215 p10 hu
   let p14:=fun hu=>k91 a0 hu
   let p15:=nn (fun hu=>k39 p13 p14 hu)
   let p16:=fun hu=>k203 hu p15
   let p17:=fun hu=>k183 hu p7
   let p18:=fun hu=>k293 hu p16 p11 p17
   let p19:=nn (fun hu=>k24 p12 hu p18)
   let p20:=fun hu=>k199 p19 hu
   let p21:=fun hu=>k294 hu p20 a2 a3
   let p22:=nn (fun hu=>k20 p21 p17 hu)
   let p23:=fun hu=>k181 p22 hu
   let p24:=nn (fun hu=>k49 p11 hu p23)
   let p25:=fun hu=>k178 p22 hu
   let p26:=nn (fun hu=>k43 hu p20 p25)
   let p27:=fun hu=>k160 hu p26
   k292 p24 p27 p16
  have k296:c 28 = 1 → c 29 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k222 a0 hu
   let p1:=nn (fun hu=>k50 hu p0 a2)
   let p2:=fun hu=>k141 hu p1
   let p3:=fun hu=>k251 hu
   let p4:=fun hu=>k213 a0 hu
   let p5:=nn (fun hu=>k32 a1 p4 hu)
   let p6:=fun hu=>k139 hu p5
   k14 p2 p3 p6
  have k297:c 40 ≠ 1 → c 40 ≠ 2 → c 19 ≠ 1 → c 44 ≠ 0 → c 24 ≠ 2 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k43 hu a0 a1)
   let p1:=fun hu=>k176 hu p0
   let p2:=nn (fun hu=>k20 p1 a2 hu)
   let p3:=fun hu=>k160 hu p0
   let p4:=fun hu=>k292 hu p3 a4
   let p5:=nn (fun hu=>k49 a3 p4 hu)
   k181 p2 p5
  have k298:c 20 ≠ 2 → c 33 ≠ 0 → c 32 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 hu
   let p1:=fun hu=>k255 hu
   let p2:=fun hu=>k253 hu
   let p3:=fun hu=>k247 hu
   let p4:=fun hu=>k185 hu a2
   let p5:=nn (fun hu=>k22 p4 hu a0)
   let p6:=fun hu=>k188 p5 hu
   let p7:=nn (fun hu=>k40 p3 p6 hu)
   let p8:=nn (fun hu=>k284 p7 hu p4)
   let p9:=fun hu=>k169 hu p8
   let p10:=nn (fun hu=>k18 hu p2 p9)
   let p11:=fun hu=>k165 p10 hu
   let p12:=fun hu=>k120 hu p5
   let p13:=fun hu=>k261 hu p12 a0
   let p14:=nn (fun hu=>k285 a2 hu p13 p12)
   let p15:=fun hu=>k150 p14 hu
   let p16:=nn (fun hu=>k38 p11 p15 hu)
   let p17:=fun hu=>k196 hu p16
   let p18:=nn (fun hu=>k23 hu p1 p17)
   let p19:=fun hu=>k193 p18 hu
   let p20:=fun hu=>k295 hu p19 a0 a3
   let p21:=fun hu=>k89 hu p16
   let p22:=nn (fun hu=>k5 hu p20 p21)
   let p23:=fun hu=>k90 p22 hu
   let p24:=fun hu=>k84 p22 hu
   let p25:=fun hu=>k64 hu a2
   let p26:=fun hu=>k286 hu p13 p25 p12
   let p27:=nn (fun hu=>k34 p24 p26 hu)
   let p28:=fun hu=>k229 p27 hu
   let p29:=nn (fun hu=>k37 a1 hu p28)
   let p30:=fun hu=>k234 p29 hu
   let p31:=nn (fun hu=>k39 p23 p30 hu)
   let p32:=fun hu=>k203 hu p31
   let p33:=fun hu=>k291 hu a3
   let p34:=fun hu=>k296 hu p19 p33
   let p35:=fun hu=>k217 hu p31
   let p36:=nn (fun hu=>k29 hu p34 p35)
   let p37:=fun hu=>k218 p36 hu
   let p38:=fun hu=>k221 p36 hu
   let p39:=nn (fun hu=>k50 p38 hu p33)
   let p40:=fun hu=>k183 hu p39
   let p41:=fun hu=>k293 hu p32 p37 p40
   let p42:=nn (fun hu=>k24 p0 hu p41)
   let p43:=fun hu=>k199 p42 hu
   let p44:=fun hu=>k294 hu p43 a0 a3
   let p45:=nn (fun hu=>k20 p44 p40 hu)
   let p46:=nn (fun hu=>k297 p43 hu p40 p37 p32 a0 a3)
   k178 p45 p46
  have k299:c 34 = 2 → c 42 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k253 hu
   let p1:=fun hu=>k166 hu a0
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k168 p2 hu
   let p4:=fun hu=>k151 hu a0
   let p5:=nn (fun hu=>k15 a2 hu p4)
   let p6:=fun hu=>k152 p5 hu
   k47 p3 p6 a1
  have k300:c 33 = 2 → c 28 = 0 → c 20 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k249 hu
   let p1:=fun hu=>k103 hu a0
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k100 p2 hu
   let p4:=fun hu=>k211 hu a3
   let p5:=nn (fun hu=>k27 p3 hu p4)
   let p6:=fun hu=>k76 hu p5
   let p7:=fun hu=>k123 hu p5
   let p8:=nn (fun hu=>k287 a2 hu p7)
   let p9:=fun hu=>k80 hu p8
   let p10:=nn (fun hu=>k4 hu p6 p9)
   let p11:=fun hu=>k69 p10 hu
   let p12:=fun hu=>k118 hu a3
   let p13:=nn (fun hu=>k9 p11 hu p12)
   let p14:=fun hu=>k106 hu p13
   let p15:=nn (fun hu=>k283 p8 p6 hu)
   let p16:=fun hu=>k110 hu p15
   let p17:=nn (fun hu=>k8 hu p14 p16)
   let p18:=fun hu=>k246 hu
   let p19:=fun hu=>k137 p15 hu
   let p20:=nn (fun hu=>k24 p18 hu p19)
   let p21:=fun hu=>k199 p20 hu
   let p22:=fun hu=>k252 hu
   let p23:=fun hu=>k98 p2 hu
   let p24:=fun hu=>k215 a1 hu
   let p25:=fun hu=>k235 a0 hu
   let p26:=nn (fun hu=>k39 p24 hu p25)
   let p27:=fun hu=>k202 hu p26
   let p28:=nn (fun hu=>k25 p23 p27 hu)
   let p29:=fun hu=>k157 hu p28
   let p30:=nn (fun hu=>k16 hu p22 p29)
   let p31:=fun hu=>k154 p30 hu
   let p32:=fun hu=>k218 a1 hu
   let p33:=fun hu=>k206 p28 hu
   let p34:=nn (fun hu=>k49 p32 hu p33)
   let p35:=fun hu=>k163 hu p34
   let p36:=nn (fun hu=>k17 p31 p35 hu)
   let p37:=fun hu=>k162 p36 hu
   let p38:=nn (fun hu=>k43 hu p21 p37)
   k114 p17 p38
  have k301:c 28 = 0 → c 20 = 2 → c 33 ≠ 0 → c 14 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k300 hu a0 a1 a4
   let p1:=nn (fun hu=>k37 a2 hu p0)
   let p2:=fun hu=>k228 hu p1
   let p3:=fun hu=>k192 a1 hu
   let p4:=fun hu=>k299 hu p3 a3
   let p5:=fun hu=>k212 a0 hu
   let p6:=nn (fun hu=>k268 hu p2 p4 a3 p5)
   let p7:=fun hu=>k215 a0 hu
   let p8:=fun hu=>k234 p1 hu
   let p9:=nn (fun hu=>k39 p7 p8 hu)
   k92 p6 p9
  have k302:c 10 ≠ 1 → c 8 ≠ 0 → c 20 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k287 a2 hu a0)
   let p1:=fun hu=>k121 hu a2
   let p2:=nn (fun hu=>k10 hu a0 p1)
   let p3:=fun hu=>k122 p2 hu
   let p4:=fun hu=>k211 hu a3
   let p5:=nn (fun hu=>k27 p3 hu p4)
   let p6:=fun hu=>k76 hu p5
   let p7:=nn (fun hu=>k283 p0 p6 hu)
   let p8:=fun hu=>k110 hu p7
   let p9:=nn (fun hu=>k8 a1 hu p8)
   let p10:=fun hu=>k80 hu p0
   let p11:=nn (fun hu=>k4 hu p6 p10)
   let p12:=fun hu=>k69 p11 hu
   let p13:=fun hu=>k118 hu a3
   let p14:=nn (fun hu=>k9 p12 hu p13)
   k106 p9 p14
  have k303:c 10 = 1 → c 41 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k123 a0 hu
   let p1:=nn (fun hu=>k27 hu p0 a2)
   let p2:=fun hu=>k208 p1 hu
   let p3:=fun hu=>k259 hu
   let p4:=fun hu=>k129 a0 hu
   let p5:=nn (fun hu=>k45 a1 p4 hu)
   let p6:=fun hu=>k244 p5 hu
   k48 p2 p3 p6
  have k304:c 45 = 0 → c 19 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k182 hu a0
   let p1:=nn (fun hu=>k20 p0 hu a1)
   let p2:=fun hu=>k174 p1 hu
   let p3:=fun hu=>k134 hu a0
   let p4:=fun hu=>k250 hu
   let p5:=nn (fun hu=>k12 p3 p4 hu)
   let p6:=fun hu=>k132 p5 hu
   k28 a2 p2 p6
  have k305:c 33 ≠ 0 → c 32 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k230 a1 hu
   let p1:=fun hu=>k211 hu a2
   let p2:=fun hu=>k303 hu p0 p1
   let p3:=nn (fun hu=>k298 hu a0 a1 a2)
   let p4:=nn (fun hu=>k302 p2 hu p3 a2)
   let p5:=fun hu=>k114 p4 hu
   let p6:=fun hu=>k246 hu
   let p7:=nn (fun hu=>k287 p3 hu p2)
   let p8:=fun hu=>k105 p4 hu
   let p9:=fun hu=>k118 hu a2
   let p10:=nn (fun hu=>k9 p8 hu p9)
   let p11:=fun hu=>k70 hu p10
   let p12:=nn (fun hu=>k283 p7 p11 hu)
   let p13:=fun hu=>k137 p12 hu
   let p14:=nn (fun hu=>k24 p6 hu p13)
   let p15:=fun hu=>k199 p14 hu
   let p16:=nn (fun hu=>k43 p5 p15 hu)
   let p17:=fun hu=>k178 hu p16
   let p18:=fun hu=>k111 p4 hu
   let p19:=fun hu=>k304 hu p17 p18
   let p20:=fun hu=>k291 hu a2
   let p21:=nn (fun hu=>k50 p19 hu p20)
   let p22:=fun hu=>k183 hu p21
   let p23:=nn (fun hu=>k20 hu p22 p17)
   let p24:=fun hu=>k179 p23 hu
   let p25:=fun hu=>k146 hu a1
   let p26:=fun hu=>k301 hu p3 a0 p25 a2
   let p27:=fun hu=>k222 hu p21
   let p28:=nn (fun hu=>k29 p26 p27 hu)
   let p29:=fun hu=>k220 p28 hu
   let p30:=nn (fun hu=>k49 p24 hu p29)
   let p31:=fun hu=>k205 hu p30
   let p32:=fun hu=>k163 hu p30
   let p33:=fun hu=>k162 hu p16
   let p34:=nn (fun hu=>k17 hu p32 p33)
   let p35:=fun hu=>k154 hu p34
   let p36:=fun hu=>k252 hu
   let p37:=nn (fun hu=>k16 p35 p36 hu)
   let p38:=fun hu=>k157 p37 hu
   let p39:=nn (fun hu=>k25 hu p31 p38)
   let p40:=fun hu=>k201 p39 hu
   let p41:=fun hu=>k217 p28 hu
   let p42:=nn (fun hu=>k39 p40 hu p41)
   let p43:=fun hu=>k234 hu p42
   let p44:=fun hu=>k98 hu p39
   let p45:=fun hu=>k249 hu
   let p46:=nn (fun hu=>k7 p44 p45 hu)
   let p47:=fun hu=>k103 p46 hu
   k37 a0 p43 p47
  have k306:c 40 = 2 → c 27 ≠ 0 → c 32 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k305 hu a2 a3)
   let p1:=fun hu=>k233 p0 hu
   let p2:=fun hu=>k227 hu p0
   let p3:=fun hu=>k64 hu a2
   let p4:=fun hu=>k170 hu p0
   let p5:=fun hu=>k254 hu
   let p6:=nn (fun hu=>k19 p4 p5 hu)
   let p7:=fun hu=>k60 hu p6
   let p8:=nn (fun hu=>k3 p3 hu p7)
   let p9:=fun hu=>k62 p8 hu
   let p10:=nn (fun hu=>k34 p2 p9 hu)
   let p11:=fun hu=>k86 hu p10
   let p12:=nn (fun hu=>k273 a0 hu a1 a3)
   let p13:=fun hu=>k192 p12 hu
   let p14:=fun hu=>k146 hu a2
   let p15:=fun hu=>k299 hu p13 p14
   let p16:=nn (fun hu=>k268 p11 p9 p15 p14 hu)
   let p17:=fun hu=>k81 hu p16
   let p18:=nn (fun hu=>k5 p17 hu p11)
   let p19:=fun hu=>k91 p18 hu
   let p20:=fun hu=>k212 hu p16
   let p21:=fun hu=>k178 hu a0
   let p22:=fun hu=>k304 hu p21 a1
   let p23:=fun hu=>k291 hu a3
   let p24:=nn (fun hu=>k50 p22 hu p23)
   let p25:=fun hu=>k222 hu p24
   let p26:=nn (fun hu=>k29 p20 p25 hu)
   let p27:=fun hu=>k217 p26 hu
   k39 p1 p19 p27
  have k307:c 8 = 0 → c 32 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k246 hu
   let p1:=fun hu=>k114 a0 hu
   let p2:=fun hu=>k111 a0 hu
   let p3:=fun hu=>k306 hu p2 a1 a2
   let p4:=nn (fun hu=>k43 p1 hu p3)
   let p5:=fun hu=>k199 hu p4
   let p6:=nn (fun hu=>k24 p0 p5 hu)
   let p7:=nn (fun hu=>k305 hu a1 a2)
   let p8:=fun hu=>k102 hu p7
   let p9:=fun hu=>k249 hu
   let p10:=nn (fun hu=>k7 p8 p9 hu)
   let p11:=fun hu=>k99 p10 hu
   let p12:=fun hu=>k177 hu p4
   let p13:=nn (fun hu=>k293 p6 p11 hu p12)
   let p14:=fun hu=>k218 hu p13
   let p15:=fun hu=>k233 p7 hu
   let p16:=fun hu=>k252 hu
   let p17:=nn (fun hu=>k265 p4 hu)
   let p18:=fun hu=>k155 hu p17
   let p19:=nn (fun hu=>k16 hu p16 p18)
   let p20:=fun hu=>k156 p19 hu
   let p21:=nn (fun hu=>k25 p20 hu p11)
   let p22:=fun hu=>k202 p21 hu
   let p23:=nn (fun hu=>k39 p15 p22 hu)
   let p24:=fun hu=>k217 hu p23
   let p25:=nn (fun hu=>k29 p14 hu p24)
   let p26:=fun hu=>k291 hu a2
   let p27:=nn (fun hu=>k296 p25 hu p26)
   let p28:=fun hu=>k193 hu p27
   let p29:=fun hu=>k255 hu
   let p30:=fun hu=>k253 hu
   let p31:=fun hu=>k247 hu
   let p32:=fun hu=>k185 hu a1
   let p33:=fun hu=>k105 a0 hu
   let p34:=fun hu=>k118 hu a2
   let p35:=nn (fun hu=>k9 p33 hu p34)
   let p36:=fun hu=>k70 hu p35
   let p37:=fun hu=>k137 hu p6
   let p38:=fun hu=>k283 hu p36 p37
   let p39:=fun hu=>k230 a1 hu
   let p40:=fun hu=>k211 hu a2
   let p41:=fun hu=>k303 hu p39 p40
   let p42:=fun hu=>k287 hu p38 p41
   let p43:=nn (fun hu=>k22 p32 hu p42)
   let p44:=fun hu=>k188 p43 hu
   let p45:=nn (fun hu=>k40 p31 p44 hu)
   let p46:=nn (fun hu=>k284 p45 hu p32)
   let p47:=fun hu=>k169 hu p46
   let p48:=nn (fun hu=>k18 hu p30 p47)
   let p49:=fun hu=>k165 p48 hu
   let p50:=nn (fun hu=>k285 a1 hu p38 p41)
   let p51:=fun hu=>k150 p50 hu
   let p52:=nn (fun hu=>k38 p49 p51 hu)
   let p53:=fun hu=>k196 hu p52
   k23 p28 p29 p53
  have k308:c 28 = 2 → c 40 ≠ 2 → c 32 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k305 hu a2 a3)
   let p1:=fun hu=>k233 p0 hu
   let p2:=fun hu=>k217 a0 hu
   let p3:=nn (fun hu=>k39 p1 hu p2)
   let p4:=fun hu=>k202 hu p3
   let p5:=fun hu=>k102 hu p0
   let p6:=fun hu=>k249 hu
   let p7:=nn (fun hu=>k7 p5 p6 hu)
   let p8:=fun hu=>k99 p7 hu
   let p9:=nn (fun hu=>k25 hu p4 p8)
   let p10:=fun hu=>k156 hu p9
   let p11:=fun hu=>k252 hu
   let p12:=nn (fun hu=>k16 p10 p11 hu)
   let p13:=fun hu=>k155 p12 hu
   let p14:=fun hu=>k265 hu p13
   let p15:=fun hu=>k204 p9 hu
   let p16:=fun hu=>k220 a0 hu
   let p17:=nn (fun hu=>k49 p15 hu p16)
   let p18:=fun hu=>k180 hu p17
   let p19:=fun hu=>k230 a2 hu
   let p20:=fun hu=>k211 hu a3
   let p21:=fun hu=>k303 hu p19 p20
   let p22:=fun hu=>k307 hu a2 a3
   let p23:=fun hu=>k302 p21 p22 hu a3
   k297 p14 a1 p18 p15 p8 p23 a3
  have k309:c 19 ≠ 1 → c 40 ≠ 2 → c 46 = 2 → c 44 ≠ 0 → c 24 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k246 hu
   let p1:=fun hu=>k293 hu a4 a3 a0
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=nn (fun hu=>k297 hu a1 a0 a3 a4 a5 a2)
   k199 p2 p3
  have k310:c 40 ≠ 2 → c 32 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k255 hu
   let p1:=fun hu=>k253 hu
   let p2:=fun hu=>k247 hu
   let p3:=fun hu=>k185 hu a1
   let p4:=fun hu=>k230 a1 hu
   let p5:=fun hu=>k211 hu a2
   let p6:=fun hu=>k303 hu p4 p5
   let p7:=fun hu=>k307 hu a1 a2
   let p8:=fun hu=>k302 p6 p7 hu a2
   let p9:=nn (fun hu=>k22 p3 hu p8)
   let p10:=fun hu=>k188 p9 hu
   let p11:=nn (fun hu=>k40 p2 p10 hu)
   let p12:=nn (fun hu=>k284 p11 hu p3)
   let p13:=fun hu=>k169 hu p12
   let p14:=nn (fun hu=>k18 hu p1 p13)
   let p15:=fun hu=>k165 p14 hu
   let p16:=fun hu=>k261 hu p6 p8
   let p17:=nn (fun hu=>k285 a1 hu p16 p6)
   let p18:=fun hu=>k150 p17 hu
   let p19:=nn (fun hu=>k38 p15 p18 hu)
   let p20:=fun hu=>k196 hu p19
   let p21:=nn (fun hu=>k23 hu p0 p20)
   let p22:=fun hu=>k193 p21 hu
   let p23:=fun hu=>k291 hu a2
   let p24:=fun hu=>k296 hu p22 p23
   let p25:=fun hu=>k308 hu a0 a1 a2
   let p26:=nn (fun hu=>k29 hu p24 p25)
   let p27:=fun hu=>k218 p26 hu
   let p28:=nn (fun hu=>k305 hu a1 a2)
   let p29:=fun hu=>k102 hu p28
   let p30:=fun hu=>k249 hu
   let p31:=nn (fun hu=>k7 p29 p30 hu)
   let p32:=fun hu=>k99 p31 hu
   let p33:=nn (fun hu=>k309 hu a0 a2 p27 p32 p8)
   let p34:=fun hu=>k221 p26 hu
   let p35:=nn (fun hu=>k50 p34 hu p23)
   k183 p33 p35
  have k311:c 32 = 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k310 hu a0 a1)
   let p1:=nn (fun hu=>k306 p0 hu a0 a1)
   let p2:=fun hu=>k173 hu p1
   let p3:=fun hu=>k178 hu p0
   let p4:=nn (fun hu=>k20 p2 hu p3)
   let p5:=fun hu=>k180 p4 hu
   let p6:=fun hu=>k183 p4 hu
   let p7:=fun hu=>k291 hu a1
   let p8:=nn (fun hu=>k50 hu p6 p7)
   let p9:=fun hu=>k221 hu p8
   let p10:=fun hu=>k255 hu
   let p11:=fun hu=>k253 hu
   let p12:=fun hu=>k247 hu
   let p13:=fun hu=>k185 hu a0
   let p14:=fun hu=>k230 a0 hu
   let p15:=fun hu=>k211 hu a1
   let p16:=fun hu=>k303 hu p14 p15
   let p17:=fun hu=>k307 hu a0 a1
   let p18:=fun hu=>k302 p16 p17 hu a1
   let p19:=nn (fun hu=>k22 p13 hu p18)
   let p20:=fun hu=>k188 p19 hu
   let p21:=nn (fun hu=>k40 p12 p20 hu)
   let p22:=nn (fun hu=>k284 p21 hu p13)
   let p23:=fun hu=>k169 hu p22
   let p24:=nn (fun hu=>k18 hu p11 p23)
   let p25:=fun hu=>k165 p24 hu
   let p26:=fun hu=>k261 hu p16 p18
   let p27:=nn (fun hu=>k285 a0 hu p26 p16)
   let p28:=fun hu=>k150 p27 hu
   let p29:=nn (fun hu=>k38 p25 p28 hu)
   let p30:=fun hu=>k196 hu p29
   let p31:=nn (fun hu=>k23 hu p10 p30)
   let p32:=fun hu=>k193 p31 hu
   let p33:=fun hu=>k296 hu p32 p7
   let p34:=nn (fun hu=>k29 p9 p33 hu)
   let p35:=fun hu=>k220 p34 hu
   let p36:=nn (fun hu=>k49 hu p5 p35)
   let p37:=fun hu=>k204 hu p36
   let p38:=nn (fun hu=>k305 hu a0 a1)
   let p39:=fun hu=>k233 p38 hu
   let p40:=fun hu=>k217 p34 hu
   let p41:=nn (fun hu=>k39 p39 hu p40)
   let p42:=fun hu=>k202 hu p41
   let p43:=fun hu=>k102 hu p38
   let p44:=fun hu=>k249 hu
   let p45:=nn (fun hu=>k7 p43 p44 hu)
   let p46:=fun hu=>k99 p45 hu
   k25 p37 p42 p46
  have k312:c 5 = 2 → c 31 ≠ 1 → c 10 ≠ 1 → c 20 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k86 a0 hu
   let p1:=nn (fun hu=>k34 hu a1 p0)
   let p2:=fun hu=>k143 hu p1
   let p3:=fun hu=>k61 hu p1
   let p4:=fun hu=>k89 a0 hu
   k290 a4 a3 p2 p3 a2 p4
  have k313:c 31 ≠ 1 → c 10 ≠ 1 → c 5 ≠ 0 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k311 hu a4
   let p1:=fun hu=>k312 hu a0 a1 a3 p0
   let p2:=nn (fun hu=>k5 a2 hu p1)
   let p3:=fun hu=>k88 p2 hu
   let p4:=nn (fun hu=>k295 p2 hu a3 a4)
   let p5:=fun hu=>k193 hu p4
   let p6:=fun hu=>k255 hu
   let p7:=nn (fun hu=>k23 p5 p6 hu)
   let p8:=fun hu=>k196 p7 hu
   let p9:=nn (fun hu=>k38 hu p3 p8)
   let p10:=fun hu=>k149 hu p9
   let p11:=nn (fun hu=>k290 p0 a3 p10 hu a1 p8)
   let p12:=fun hu=>k61 p11 hu
   let p13:=nn (fun hu=>k34 p12 a0 hu)
   let p14:=fun hu=>k145 hu p13
   let p15:=nn (fun hu=>k15 p10 hu p14)
   let p16:=fun hu=>k152 p15 hu
   let p17:=fun hu=>k165 hu p9
   let p18:=fun hu=>k253 hu
   let p19:=nn (fun hu=>k18 p17 p18 hu)
   let p20:=fun hu=>k169 p19 hu
   let p21:=nn (fun hu=>k47 hu p16 p20)
   let p22:=fun hu=>k190 hu p21
   let p23:=nn (fun hu=>k22 p22 hu a3)
   let p24:=fun hu=>k247 hu
   let p25:=fun hu=>k284 hu p20 p22
   let p26:=nn (fun hu=>k40 p24 hu p25)
   k188 p23 p26
  have k314:c 10 ≠ 1 → c 35 = 0 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k90 hu a1
   let p1:=nn (fun hu=>k313 hu a0 p0 a2 a3)
   let p2:=fun hu=>k261 hu a0 a2
   let p3:=nn (fun hu=>k286 p1 p2 hu a0)
   let p4:=fun hu=>k59 p3 hu
   let p5:=fun hu=>k254 hu
   let p6:=fun hu=>k233 hu a1
   let p7:=fun hu=>k228 p1 hu
   let p8:=nn (fun hu=>k37 p6 p7 hu)
   let p9:=fun hu=>k171 hu p8
   k19 p4 p5 p9
  have k315:c 31 = 2 → c 35 = 0 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k35 hu a0
   let p1:=fun hu=>k90 hu a1
   let p2:=nn (fun hu=>k313 p0 hu p1 a2 a3)
   let p3:=fun hu=>k120 p2 hu
   let p4:=nn (fun hu=>k22 hu p3 a2)
   let p5:=fun hu=>k190 p4 hu
   let p6:=fun hu=>k86 hu a0
   let p7:=nn (fun hu=>k5 p1 hu p6)
   let p8:=fun hu=>k88 p7 hu
   let p9:=nn (fun hu=>k295 p7 hu a2 a3)
   let p10:=fun hu=>k193 hu p9
   let p11:=fun hu=>k255 hu
   let p12:=nn (fun hu=>k23 p10 p11 hu)
   let p13:=fun hu=>k196 p12 hu
   let p14:=nn (fun hu=>k38 hu p8 p13)
   let p15:=fun hu=>k149 hu p14
   let p16:=fun hu=>k145 hu a0
   let p17:=nn (fun hu=>k15 p15 hu p16)
   let p18:=fun hu=>k152 p17 hu
   let p19:=fun hu=>k165 hu p14
   let p20:=fun hu=>k253 hu
   let p21:=nn (fun hu=>k18 p19 p20 hu)
   let p22:=fun hu=>k169 p21 hu
   k47 p5 p18 p22
  have k316:c 35 = 0 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k90 hu a0
   let p1:=fun hu=>k253 hu
   let p2:=nn (fun hu=>k314 hu a0 a1 a2)
   let p3:=fun hu=>k120 p2 hu
   let p4:=nn (fun hu=>k22 hu p3 a1)
   let p5:=fun hu=>k190 p4 hu
   let p6:=fun hu=>k233 hu a0
   let p7:=fun hu=>k123 p2 hu
   let p8:=fun hu=>k211 hu a2
   let p9:=nn (fun hu=>k27 hu p7 p8)
   let p10:=fun hu=>k100 hu p9
   let p11:=fun hu=>k249 hu
   let p12:=nn (fun hu=>k7 p10 p11 hu)
   let p13:=fun hu=>k103 p12 hu
   let p14:=nn (fun hu=>k37 p6 hu p13)
   let p15:=fun hu=>k228 hu p14
   let p16:=fun hu=>k315 hu a0 a1 a2
   let p17:=nn (fun hu=>k34 hu p15 p16)
   let p18:=fun hu=>k143 hu p17
   let p19:=fun hu=>k311 hu a2
   let p20:=nn (fun hu=>k303 p2 hu p8)
   let p21:=fun hu=>k46 p20 hu
   let p22:=fun hu=>k61 hu p17
   let p23:=fun hu=>k288 hu p21 p22
   let p24:=nn (fun hu=>k36 p19 p23 hu)
   let p25:=fun hu=>k148 hu p24
   let p26:=nn (fun hu=>k15 p18 hu p25)
   let p27:=fun hu=>k152 p26 hu
   let p28:=nn (fun hu=>k47 p5 p27 hu)
   let p29:=fun hu=>k169 hu p28
   let p30:=nn (fun hu=>k18 hu p1 p29)
   let p31:=fun hu=>k165 p30 hu
   let p32:=fun hu=>k150 p26 hu
   let p33:=nn (fun hu=>k38 p31 p32 hu)
   let p34:=fun hu=>k89 hu p33
   let p35:=nn (fun hu=>k5 p0 hu p34)
   let p36:=fun hu=>k255 hu
   let p37:=fun hu=>k196 hu p33
   let p38:=nn (fun hu=>k23 hu p36 p37)
   let p39:=fun hu=>k193 p38 hu
   k295 p35 p39 a1 a2
  have k317:c 35 = 2 → c 28 ≠ 0 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a3
   let p1:=fun hu=>k217 hu a0
   let p2:=nn (fun hu=>k29 a1 hu p1)
   let p3:=fun hu=>k291 hu a3
   let p4:=nn (fun hu=>k296 p2 hu p3)
   let p5:=fun hu=>k81 hu p4
   let p6:=fun hu=>k92 hu a0
   let p7:=nn (fun hu=>k5 p5 hu p6)
   let p8:=fun hu=>k88 p7 hu
   let p9:=fun hu=>k193 hu p4
   let p10:=fun hu=>k255 hu
   let p11:=nn (fun hu=>k23 p9 p10 hu)
   let p12:=fun hu=>k196 p11 hu
   let p13:=nn (fun hu=>k38 hu p8 p12)
   let p14:=fun hu=>k149 hu p13
   let p15:=fun hu=>k85 p7 hu
   let p16:=nn (fun hu=>k313 p15 hu p5 a2 a3)
   let p17:=fun hu=>k120 p16 hu
   let p18:=nn (fun hu=>k22 hu p17 a2)
   let p19:=fun hu=>k190 p18 hu
   let p20:=fun hu=>k165 hu p13
   let p21:=fun hu=>k253 hu
   let p22:=nn (fun hu=>k18 p20 p21 hu)
   let p23:=fun hu=>k169 p22 hu
   let p24:=nn (fun hu=>k47 p19 hu p23)
   let p25:=fun hu=>k152 hu p24
   let p26:=nn (fun hu=>k15 p14 p25 hu)
   let p27:=fun hu=>k148 p26 hu
   let p28:=nn (fun hu=>k36 p0 hu p27)
   let p29:=fun hu=>k211 hu a3
   let p30:=nn (fun hu=>k303 p16 hu p29)
   let p31:=fun hu=>k46 p30 hu
   let p32:=fun hu=>k145 p26 hu
   let p33:=nn (fun hu=>k34 hu p15 p32)
   let p34:=fun hu=>k61 hu p33
   k288 p28 p31 p34
  have k318:c 20 ≠ 2 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k249 hu
   let p1:=fun hu=>k44 hu a1
   let p2:=fun hu=>k294 hu p1 a0 a2
   let p3:=fun hu=>k178 hu a1
   let p4:=nn (fun hu=>k20 p2 hu p3)
   let p5:=fun hu=>k180 p4 hu
   let p6:=fun hu=>k183 p4 hu
   let p7:=fun hu=>k291 hu a2
   let p8:=nn (fun hu=>k50 hu p6 p7)
   let p9:=fun hu=>k221 hu p8
   let p10:=fun hu=>k316 hu a0 a2
   let p11:=fun hu=>k317 hu p9 a0 a2
   let p12:=nn (fun hu=>k39 p10 hu p11)
   let p13:=fun hu=>k216 hu p12
   let p14:=nn (fun hu=>k29 p9 p13 hu)
   let p15:=fun hu=>k220 p14 hu
   let p16:=nn (fun hu=>k49 hu p5 p15)
   let p17:=fun hu=>k204 hu p16
   let p18:=fun hu=>k202 hu p12
   let p19:=nn (fun hu=>k25 p17 p18 hu)
   let p20:=fun hu=>k99 hu p19
   let p21:=nn (fun hu=>k7 hu p0 p20)
   let p22:=fun hu=>k100 p21 hu
   let p23:=fun hu=>k211 hu a2
   let p24:=nn (fun hu=>k27 p22 hu p23)
   let p25:=fun hu=>k123 hu p24
   let p26:=fun hu=>k261 hu p25 a0
   let p27:=fun hu=>k254 hu
   let p28:=fun hu=>k102 p21 hu
   let p29:=fun hu=>k234 hu p12
   let p30:=nn (fun hu=>k37 p28 p29 hu)
   let p31:=fun hu=>k171 hu p30
   let p32:=nn (fun hu=>k19 hu p27 p31)
   let p33:=fun hu=>k59 hu p32
   let p34:=fun hu=>k286 hu p26 p33 p25
   let p35:=nn (fun hu=>k313 p34 p25 hu a0 a2)
   let p36:=fun hu=>k229 hu p30
   let p37:=nn (fun hu=>k34 hu p34 p36)
   k84 p35 p37
  have k319:c 5 = 0 → c 31 ≠ 1 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a3
   let p1:=nn (fun hu=>k318 hu a2 a3)
   let p2:=fun hu=>k187 p1 hu
   let p3:=nn (fun hu=>k36 p0 hu p2)
   let p4:=fun hu=>k231 p3 hu
   let p5:=fun hu=>k65 hu p3
   let p6:=fun hu=>k84 a0 hu
   let p7:=nn (fun hu=>k34 p6 a1 hu)
   let p8:=fun hu=>k63 hu p7
   let p9:=nn (fun hu=>k3 hu p5 p8)
   let p10:=fun hu=>k67 p9 hu
   let p11:=fun hu=>k258 hu
   let p12:=nn (fun hu=>k42 p10 p11 hu)
   let p13:=fun hu=>k242 p12 hu
   let p14:=nn (fun hu=>k45 hu p4 p13)
   let p15:=fun hu=>k128 hu p14
   let p16:=fun hu=>k121 hu p1
   let p17:=nn (fun hu=>k10 p15 hu p16)
   let p18:=fun hu=>k123 p17 hu
   let p19:=fun hu=>k211 hu a3
   let p20:=nn (fun hu=>k27 hu p18 p19)
   let p21:=fun hu=>k75 hu p20
   let p22:=fun hu=>k262 hu p21 a2
   let p23:=fun hu=>k118 hu a3
   let p24:=nn (fun hu=>k9 hu p22 p23)
   let p25:=fun hu=>k116 hu a2
   let p26:=nn (fun hu=>k263 p24 p25 hu)
   let p27:=fun hu=>k173 hu p26
   let p28:=fun hu=>k178 hu a2
   let p29:=nn (fun hu=>k20 p27 hu p28)
   let p30:=fun hu=>k180 p29 hu
   let p31:=fun hu=>k183 p29 hu
   let p32:=fun hu=>k291 hu a3
   let p33:=nn (fun hu=>k50 hu p31 p32)
   let p34:=fun hu=>k221 hu p33
   let p35:=fun hu=>k81 a0 hu
   let p36:=fun hu=>k296 hu p35 p32
   let p37:=nn (fun hu=>k29 p34 p36 hu)
   let p38:=fun hu=>k220 p37 hu
   let p39:=nn (fun hu=>k49 hu p30 p38)
   let p40:=fun hu=>k204 hu p39
   let p41:=fun hu=>k90 a0 hu
   let p42:=fun hu=>k217 p37 hu
   let p43:=nn (fun hu=>k39 p41 hu p42)
   let p44:=fun hu=>k202 hu p43
   let p45:=fun hu=>k100 hu p20
   let p46:=fun hu=>k249 hu
   let p47:=nn (fun hu=>k7 p45 p46 hu)
   let p48:=fun hu=>k99 p47 hu
   k25 p40 p44 p48
  have k320:c 35 = 1 → c 31 ≠ 1 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 hu a2
   let p1:=fun hu=>k311 hu a3
   let p2:=nn (fun hu=>k318 hu a2 a3)
   let p3:=fun hu=>k187 p2 hu
   let p4:=nn (fun hu=>k36 p1 hu p3)
   let p5:=fun hu=>k319 hu a1 a2 a3
   let p6:=fun hu=>k91 hu a0
   let p7:=nn (fun hu=>k5 p5 p6 hu)
   let p8:=fun hu=>k86 p7 hu
   let p9:=nn (fun hu=>k34 hu a1 p8)
   let p10:=fun hu=>k61 hu p9
   let p11:=nn (fun hu=>k288 p4 hu p10)
   let p12:=fun hu=>k46 hu p11
   let p13:=fun hu=>k211 hu a3
   let p14:=fun hu=>k303 hu p12 p13
   let p15:=nn (fun hu=>k302 p14 hu p2 a3)
   let p16:=fun hu=>k111 p15 hu
   let p17:=fun hu=>k304 hu p0 p16
   let p18:=fun hu=>k291 hu a3
   let p19:=nn (fun hu=>k50 p17 hu p18)
   let p20:=fun hu=>k183 hu p19
   let p21:=nn (fun hu=>k20 hu p20 p0)
   let p22:=fun hu=>k179 p21 hu
   let p23:=fun hu=>k252 hu
   let p24:=fun hu=>k249 hu
   let p25:=fun hu=>k227 p9 hu
   let p26:=fun hu=>k234 hu a0
   let p27:=nn (fun hu=>k37 p25 p26 hu)
   let p28:=fun hu=>k103 hu p27
   let p29:=nn (fun hu=>k7 hu p24 p28)
   let p30:=fun hu=>k98 p29 hu
   let p31:=fun hu=>k202 hu a0
   let p32:=nn (fun hu=>k25 p30 p31 hu)
   let p33:=fun hu=>k157 hu p32
   let p34:=nn (fun hu=>k16 hu p23 p33)
   let p35:=fun hu=>k154 p34 hu
   let p36:=fun hu=>k162 hu a2
   let p37:=nn (fun hu=>k17 p35 hu p36)
   let p38:=fun hu=>k163 p37 hu
   let p39:=fun hu=>k143 hu p9
   let p40:=fun hu=>k301 hu p2 p25 p39 a3
   let p41:=fun hu=>k216 hu a0
   let p42:=nn (fun hu=>k29 p40 p41 hu)
   let p43:=fun hu=>k220 p42 hu
   k49 p22 p38 p43
  have k321:c 31 = 0 → c 28 ≠ 2 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a3
   let p1:=nn (fun hu=>k318 hu a2 a3)
   let p2:=fun hu=>k187 p1 hu
   let p3:=nn (fun hu=>k36 p0 hu p2)
   let p4:=fun hu=>k61 hu a0
   let p5:=nn (fun hu=>k288 p3 hu p4)
   let p6:=fun hu=>k46 hu p5
   let p7:=fun hu=>k211 hu a3
   let p8:=fun hu=>k303 hu p6 p7
   let p9:=fun hu=>k227 a0 hu
   let p10:=fun hu=>k143 hu a0
   let p11:=fun hu=>k301 hu p1 p9 p10 a3
   let p12:=nn (fun hu=>k29 p11 hu a1)
   let p13:=fun hu=>k222 p12 hu
   let p14:=fun hu=>k291 hu a3
   let p15:=nn (fun hu=>k50 hu p13 p14)
   let p16:=fun hu=>k178 hu a2
   let p17:=nn (fun hu=>k304 p15 p16 hu)
   let p18:=fun hu=>k111 hu p17
   k302 p8 p18 p1 a3
  have k322:c 35 = 2 → c 31 ≠ 1 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a3
   let p1:=nn (fun hu=>k318 hu a2 a3)
   let p2:=fun hu=>k187 p1 hu
   let p3:=nn (fun hu=>k36 p0 hu p2)
   let p4:=fun hu=>k231 p3 hu
   let p5:=fun hu=>k65 hu p3
   let p6:=fun hu=>k217 hu a0
   let p7:=fun hu=>k321 hu p6 a2 a3
   let p8:=nn (fun hu=>k34 p7 a1 hu)
   let p9:=fun hu=>k63 hu p8
   let p10:=nn (fun hu=>k3 hu p5 p9)
   let p11:=fun hu=>k67 p10 hu
   let p12:=fun hu=>k258 hu
   let p13:=nn (fun hu=>k42 p11 p12 hu)
   let p14:=fun hu=>k242 p13 hu
   let p15:=nn (fun hu=>k45 hu p4 p14)
   let p16:=fun hu=>k128 hu p15
   let p17:=fun hu=>k121 hu p1
   let p18:=nn (fun hu=>k10 p16 hu p17)
   let p19:=fun hu=>k123 p18 hu
   let p20:=fun hu=>k211 hu a3
   let p21:=nn (fun hu=>k27 hu p19 p20)
   let p22:=fun hu=>k75 hu p21
   let p23:=fun hu=>k262 hu p22 a2
   let p24:=fun hu=>k118 hu a3
   let p25:=nn (fun hu=>k9 hu p23 p24)
   let p26:=fun hu=>k116 hu a2
   let p27:=fun hu=>k255 hu
   let p28:=fun hu=>k147 hu p3
   let p29:=fun hu=>k145 hu p8
   let p30:=nn (fun hu=>k15 hu p28 p29)
   let p31:=fun hu=>k149 p30 hu
   let p32:=fun hu=>k319 hu a1 a2 a3
   let p33:=fun hu=>k92 hu a0
   let p34:=nn (fun hu=>k5 p32 hu p33)
   let p35:=fun hu=>k88 p34 hu
   let p36:=nn (fun hu=>k38 p31 p35 hu)
   let p37:=fun hu=>k196 hu p36
   let p38:=nn (fun hu=>k23 hu p27 p37)
   let p39:=fun hu=>k193 p38 hu
   let p40:=fun hu=>k291 hu a3
   let p41:=fun hu=>k296 hu p39 p40
   let p42:=nn (fun hu=>k29 hu p41 p6)
   let p43:=fun hu=>k221 p42 hu
   let p44:=nn (fun hu=>k50 p43 hu p40)
   let p45:=fun hu=>k183 hu p44
   let p46:=fun hu=>k178 hu a2
   let p47:=nn (fun hu=>k20 hu p45 p46)
   let p48:=fun hu=>k173 p47 hu
   k263 p25 p26 p48
  have k323:c 31 = 2 → c 28 ≠ 0 → c 5 ≠ 0 → c 14 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k255 hu
   let p1:=fun hu=>k145 hu a0
   let p2:=nn (fun hu=>k15 hu a3 p1)
   let p3:=fun hu=>k149 p2 hu
   let p4:=fun hu=>k86 hu a0
   let p5:=nn (fun hu=>k5 a2 hu p4)
   let p6:=fun hu=>k88 p5 hu
   let p7:=nn (fun hu=>k38 p3 p6 hu)
   let p8:=fun hu=>k196 hu p7
   let p9:=nn (fun hu=>k23 hu p0 p8)
   let p10:=fun hu=>k193 p9 hu
   let p11:=fun hu=>k296 hu p10 a4
   let p12:=nn (fun hu=>k29 a1 p11 hu)
   let p13:=fun hu=>k82 p5 hu
   let p14:=nn (fun hu=>k32 p10 p13 hu)
   k214 p12 p14
  have k324:c 31 ≠ 1 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k178 hu a1
   let p1:=fun hu=>k311 hu a2
   let p2:=nn (fun hu=>k318 hu a1 a2)
   let p3:=fun hu=>k187 p2 hu
   let p4:=nn (fun hu=>k36 p1 hu p3)
   let p5:=fun hu=>k320 hu a0 a1 a2
   let p6:=fun hu=>k322 hu a0 a1 a2
   let p7:=nn (fun hu=>k39 hu p5 p6)
   let p8:=fun hu=>k215 hu p7
   let p9:=fun hu=>k319 hu a0 a1 a2
   let p10:=fun hu=>k147 hu p4
   let p11:=fun hu=>k291 hu a2
   let p12:=fun hu=>k323 hu p8 p9 p10 p11
   let p13:=nn (fun hu=>k34 hu a0 p12)
   let p14:=fun hu=>k61 hu p13
   let p15:=nn (fun hu=>k288 p4 hu p14)
   let p16:=fun hu=>k46 hu p15
   let p17:=fun hu=>k211 hu a2
   let p18:=fun hu=>k303 hu p16 p17
   let p19:=nn (fun hu=>k302 p18 hu p2 a2)
   let p20:=fun hu=>k111 p19 hu
   let p21:=fun hu=>k304 hu p0 p20
   let p22:=nn (fun hu=>k50 p21 hu p11)
   let p23:=fun hu=>k183 hu p22
   let p24:=nn (fun hu=>k20 hu p23 p0)
   let p25:=fun hu=>k179 p24 hu
   let p26:=nn (fun hu=>k321 p13 hu a1 a2)
   let p27:=fun hu=>k220 p26 hu
   let p28:=nn (fun hu=>k49 p25 hu p27)
   let p29:=fun hu=>k163 hu p28
   let p30:=fun hu=>k162 hu a1
   let p31:=nn (fun hu=>k17 hu p29 p30)
   let p32:=fun hu=>k154 hu p31
   let p33:=fun hu=>k252 hu
   let p34:=fun hu=>k201 hu p7
   let p35:=fun hu=>k205 hu p28
   let p36:=nn (fun hu=>k25 p34 p35 hu)
   let p37:=fun hu=>k157 hu p36
   k16 p32 p33 p37
  have k325:c 35 = 0 → c 44 ≠ 2 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 hu a2
   let p1:=fun hu=>k249 hu
   let p2:=fun hu=>k233 hu a0
   let p3:=nn (fun hu=>k324 hu a2 a3)
   let p4:=fun hu=>k228 p3 hu
   let p5:=nn (fun hu=>k37 p2 p4 hu)
   let p6:=fun hu=>k103 hu p5
   let p7:=nn (fun hu=>k7 hu p1 p6)
   let p8:=fun hu=>k100 p7 hu
   let p9:=fun hu=>k211 hu a3
   let p10:=nn (fun hu=>k27 p8 hu p9)
   let p11:=fun hu=>k123 hu p10
   let p12:=nn (fun hu=>k316 a0 hu a3)
   let p13:=nn (fun hu=>k302 p11 hu p12 a3)
   let p14:=fun hu=>k111 p13 hu
   let p15:=fun hu=>k304 hu p0 p14
   let p16:=fun hu=>k291 hu a3
   let p17:=nn (fun hu=>k50 p15 hu p16)
   let p18:=fun hu=>k183 hu p17
   let p19:=nn (fun hu=>k20 hu p18 p0)
   let p20:=fun hu=>k179 p19 hu
   let p21:=nn (fun hu=>k49 p20 hu a1)
   let p22:=fun hu=>k163 hu p21
   let p23:=fun hu=>k162 hu a2
   let p24:=nn (fun hu=>k17 hu p22 p23)
   let p25:=fun hu=>k154 hu p24
   let p26:=fun hu=>k252 hu
   let p27:=fun hu=>k201 hu a0
   let p28:=fun hu=>k205 hu p21
   let p29:=nn (fun hu=>k25 p27 p28 hu)
   let p30:=fun hu=>k157 hu p29
   k16 p25 p26 p30
  have k326:c 10 ≠ 1 → c 28 = 2 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k249 hu
   let p1:=fun hu=>k254 hu
   let p2:=fun hu=>k258 hu
   let p3:=nn (fun hu=>k318 hu a2 a3)
   let p4:=fun hu=>k121 hu p3
   let p5:=nn (fun hu=>k10 hu a0 p4)
   let p6:=fun hu=>k128 p5 hu
   let p7:=fun hu=>k311 hu a3
   let p8:=fun hu=>k187 p3 hu
   let p9:=nn (fun hu=>k36 p7 hu p8)
   let p10:=fun hu=>k231 p9 hu
   let p11:=nn (fun hu=>k45 p6 p10 hu)
   let p12:=fun hu=>k242 hu p11
   let p13:=nn (fun hu=>k42 hu p2 p12)
   let p14:=fun hu=>k67 hu p13
   let p15:=nn (fun hu=>k324 hu a2 a3)
   let p16:=fun hu=>k62 hu p15
   let p17:=nn (fun hu=>k3 p14 p16 hu)
   let p18:=fun hu=>k60 p17 hu
   let p19:=nn (fun hu=>k19 hu p1 p18)
   let p20:=fun hu=>k170 p19 hu
   let p21:=fun hu=>k228 p15 hu
   let p22:=nn (fun hu=>k37 p20 p21 hu)
   let p23:=fun hu=>k103 hu p22
   let p24:=nn (fun hu=>k7 hu p0 p23)
   let p25:=fun hu=>k220 a1 hu
   let p26:=fun hu=>k325 hu p25 a2 a3
   let p27:=fun hu=>k217 a1 hu
   let p28:=nn (fun hu=>k39 p26 hu p27)
   let p29:=fun hu=>k202 hu p28
   let p30:=fun hu=>k178 hu a2
   let p31:=nn (fun hu=>k302 a0 hu p3 a3)
   let p32:=fun hu=>k111 p31 hu
   let p33:=fun hu=>k304 hu p30 p32
   let p34:=fun hu=>k223 a1 hu
   let p35:=nn (fun hu=>k50 p33 hu p34)
   let p36:=fun hu=>k183 hu p35
   let p37:=nn (fun hu=>k20 hu p36 p30)
   let p38:=fun hu=>k179 p37 hu
   let p39:=nn (fun hu=>k49 p38 hu p25)
   let p40:=fun hu=>k163 hu p39
   let p41:=fun hu=>k162 hu a2
   let p42:=nn (fun hu=>k17 hu p40 p41)
   let p43:=fun hu=>k154 hu p42
   let p44:=fun hu=>k252 hu
   let p45:=nn (fun hu=>k16 p43 p44 hu)
   let p46:=fun hu=>k157 p45 hu
   let p47:=nn (fun hu=>k25 hu p29 p46)
   k98 p24 p47
  have k327:c 28 = 2 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k326 hu a0 a1 a2)
   let p1:=fun hu=>k123 p0 hu
   let p2:=fun hu=>k211 hu a2
   let p3:=nn (fun hu=>k27 hu p1 p2)
   let p4:=fun hu=>k75 hu p3
   let p5:=fun hu=>k262 hu p4 a1
   let p6:=fun hu=>k118 hu a2
   let p7:=nn (fun hu=>k9 hu p5 p6)
   let p8:=fun hu=>k116 hu a1
   let p9:=nn (fun hu=>k263 p7 p8 hu)
   let p10:=fun hu=>k173 hu p9
   let p11:=fun hu=>k178 hu a1
   let p12:=nn (fun hu=>k20 p10 hu p11)
   let p13:=fun hu=>k220 a0 hu
   let p14:=fun hu=>k325 hu p13 a1 a2
   let p15:=fun hu=>k217 a0 hu
   let p16:=nn (fun hu=>k39 p14 hu p15)
   let p17:=fun hu=>k202 hu p16
   let p18:=fun hu=>k100 hu p3
   let p19:=fun hu=>k249 hu
   let p20:=nn (fun hu=>k7 p18 p19 hu)
   let p21:=fun hu=>k99 p20 hu
   let p22:=nn (fun hu=>k25 hu p17 p21)
   let p23:=fun hu=>k204 p22 hu
   let p24:=nn (fun hu=>k49 p23 hu p13)
   k180 p12 p24
  have k328:c 28 = 1 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k222 a0 hu
   let p1:=fun hu=>k291 hu a2
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=fun hu=>k178 hu a1
   let p4:=nn (fun hu=>k304 p2 p3 hu)
   let p5:=fun hu=>k111 hu p4
   let p6:=nn (fun hu=>k318 hu a1 a2)
   let p7:=nn (fun hu=>k302 hu p5 p6 a2)
   let p8:=fun hu=>k123 p7 hu
   let p9:=fun hu=>k211 hu a2
   let p10:=nn (fun hu=>k27 hu p8 p9)
   let p11:=fun hu=>k100 hu p10
   let p12:=fun hu=>k249 hu
   let p13:=fun hu=>k216 a0 hu
   let p14:=nn (fun hu=>k296 a0 hu p1)
   let p15:=fun hu=>k81 hu p14
   let p16:=nn (fun hu=>k324 hu a1 a2)
   let p17:=fun hu=>k85 hu p16
   let p18:=nn (fun hu=>k5 p15 p17 hu)
   let p19:=fun hu=>k92 p18 hu
   let p20:=nn (fun hu=>k39 hu p13 p19)
   let p21:=fun hu=>k233 hu p20
   let p22:=fun hu=>k228 p16 hu
   let p23:=nn (fun hu=>k37 p21 p22 hu)
   let p24:=fun hu=>k103 hu p23
   k7 p11 p12 p24
  have k329:c 40 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k311 hu a1
   let p1:=nn (fun hu=>k318 hu a0 a1)
   let p2:=fun hu=>k187 p1 hu
   let p3:=nn (fun hu=>k36 p0 hu p2)
   let p4:=fun hu=>k231 p3 hu
   let p5:=nn (fun hu=>k324 hu a0 a1)
   let p6:=fun hu=>k62 hu p5
   let p7:=fun hu=>k228 p5 hu
   let p8:=fun hu=>k328 hu a0 a1
   let p9:=fun hu=>k327 hu a0 a1
   let p10:=nn (fun hu=>k29 hu p8 p9)
   let p11:=fun hu=>k300 hu p10 p1 a1
   let p12:=nn (fun hu=>k37 hu p7 p11)
   let p13:=fun hu=>k170 hu p12
   let p14:=fun hu=>k254 hu
   let p15:=nn (fun hu=>k19 p13 p14 hu)
   let p16:=fun hu=>k60 hu p15
   let p17:=nn (fun hu=>k3 hu p6 p16)
   let p18:=fun hu=>k67 p17 hu
   let p19:=fun hu=>k258 hu
   let p20:=nn (fun hu=>k42 p18 p19 hu)
   let p21:=fun hu=>k242 p20 hu
   let p22:=nn (fun hu=>k45 hu p4 p21)
   let p23:=fun hu=>k128 hu p22
   let p24:=fun hu=>k116 hu a0
   let p25:=fun hu=>k221 p10 hu
   let p26:=fun hu=>k291 hu a1
   let p27:=nn (fun hu=>k50 p25 hu p26)
   let p28:=fun hu=>k183 hu p27
   let p29:=fun hu=>k178 hu a0
   let p30:=nn (fun hu=>k20 hu p28 p29)
   let p31:=fun hu=>k173 p30 hu
   let p32:=fun hu=>k263 hu p24 p31
   let p33:=fun hu=>k118 hu a1
   let p34:=nn (fun hu=>k9 p32 hu p33)
   let p35:=nn (fun hu=>k262 p34 hu a0)
   let p36:=fun hu=>k75 p35 hu
   let p37:=fun hu=>k211 hu a1
   let p38:=nn (fun hu=>k27 p36 hu p37)
   let p39:=fun hu=>k123 hu p38
   let p40:=fun hu=>k121 hu p1
   k10 p23 p39 p40
  have k330:c 45 = 1 → c 19 ≠ 2 → c 10 ≠ 1 → c 28 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k249 hu
   let p1:=fun hu=>k246 hu
   let p2:=fun hu=>k183 hu a0
   let p3:=nn (fun hu=>k20 hu p2 a1)
   let p4:=fun hu=>k176 p3 hu
   let p5:=fun hu=>k329 hu a4
   let p6:=nn (fun hu=>k43 p4 hu p5)
   let p7:=fun hu=>k199 hu p6
   let p8:=nn (fun hu=>k24 p1 p7 hu)
   let p9:=fun hu=>k179 p3 hu
   let p10:=nn (fun hu=>k293 p8 hu p9 p2)
   let p11:=fun hu=>k99 hu p10
   let p12:=nn (fun hu=>k7 hu p0 p11)
   let p13:=fun hu=>k100 p12 hu
   let p14:=fun hu=>k211 hu a4
   let p15:=nn (fun hu=>k27 p13 hu p14)
   let p16:=fun hu=>k76 hu p15
   let p17:=fun hu=>k137 hu p8
   let p18:=fun hu=>k283 hu p16 p17
   let p19:=fun hu=>k254 hu
   let p20:=fun hu=>k102 p12 hu
   let p21:=fun hu=>k222 hu a0
   let p22:=nn (fun hu=>k29 hu p21 a3)
   let p23:=fun hu=>k215 p22 hu
   let p24:=fun hu=>k203 p10 hu
   let p25:=nn (fun hu=>k39 p23 hu p24)
   let p26:=fun hu=>k234 hu p25
   let p27:=nn (fun hu=>k37 p20 p26 hu)
   let p28:=fun hu=>k171 hu p27
   let p29:=nn (fun hu=>k19 hu p19 p28)
   let p30:=fun hu=>k59 hu p29
   let p31:=fun hu=>k286 hu p18 p30 a2
   let p32:=fun hu=>k287 hu p18 a2
   let p33:=nn (fun hu=>k313 p31 a2 hu p32 a4)
   let p34:=fun hu=>k229 hu p27
   let p35:=nn (fun hu=>k34 hu p31 p34)
   k84 p33 p35
  have k331:c 19 ≠ 2 → c 10 ≠ 1 → c 28 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k330 hu a0 a1 a2 a3
   let p1:=fun hu=>k291 hu a3
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=nn (fun hu=>k304 p2 a0 hu)
   let p4:=fun hu=>k111 hu p3
   let p5:=fun hu=>k302 a1 p4 hu a3
   let p6:=fun hu=>k316 hu p5 a3
   let p7:=fun hu=>k221 hu p2
   let p8:=nn (fun hu=>k29 p7 hu a2)
   let p9:=fun hu=>k216 p8 hu
   let p10:=fun hu=>k317 hu p7 p5 a3
   k39 p6 p9 p10
  have k332:c 20 ≠ 2 → c 35 ≠ 1 → c 28 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k316 hu a0 a3
   let p1:=fun hu=>k317 hu a2 a0 a3
   k39 p0 a1 p1
  have k333:c 20 = 2 → c 10 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k287 a0 hu a1)
   let p1:=nn (fun hu=>k302 a1 hu a0 a2)
   let p2:=fun hu=>k105 p1 hu
   let p3:=fun hu=>k118 hu a2
   let p4:=nn (fun hu=>k9 p2 hu p3)
   let p5:=fun hu=>k70 hu p4
   let p6:=nn (fun hu=>k283 p0 p5 hu)
   let p7:=fun hu=>k246 hu
   let p8:=fun hu=>k114 p1 hu
   let p9:=fun hu=>k329 hu a2
   let p10:=nn (fun hu=>k43 p8 hu p9)
   let p11:=fun hu=>k199 hu p10
   let p12:=nn (fun hu=>k24 p7 p11 hu)
   k137 p6 p12
  have k334:c 28 ≠ 0 → c 20 ≠ 2 → c 28 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k29 a0 hu a2)
   let p1:=fun hu=>k216 p0 hu
   k332 a1 p1 a0 a3
  have k335:c 10 ≠ 1 → c 28 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k333 hu a0 a2
   let p1:=fun hu=>k261 hu a0 p0
   let p2:=fun hu=>k254 hu
   let p3:=fun hu=>k249 hu
   let p4:=nn (fun hu=>k331 hu a0 a1 a2)
   let p5:=fun hu=>k21 hu p4
   let p6:=fun hu=>k329 hu a2
   let p7:=nn (fun hu=>k334 hu p0 a1 a2)
   let p8:=fun hu=>k218 p7 hu
   let p9:=nn (fun hu=>k309 p5 p6 a2 p8 hu p0)
   let p10:=fun hu=>k99 hu p9
   let p11:=nn (fun hu=>k7 hu p3 p10)
   let p12:=fun hu=>k102 p11 hu
   let p13:=fun hu=>k215 p7 hu
   let p14:=fun hu=>k203 p9 hu
   let p15:=nn (fun hu=>k39 p13 hu p14)
   let p16:=fun hu=>k234 hu p15
   let p17:=nn (fun hu=>k37 p12 p16 hu)
   let p18:=fun hu=>k171 hu p17
   let p19:=nn (fun hu=>k19 hu p2 p18)
   let p20:=fun hu=>k59 hu p19
   let p21:=fun hu=>k286 hu p1 p20 a0
   let p22:=nn (fun hu=>k313 p21 a0 hu p0 a2)
   let p23:=fun hu=>k229 hu p17
   let p24:=nn (fun hu=>k34 hu p21 p23)
   k84 p22 p24
  have k336:c 20 ≠ 2 → c 28 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k335 hu a1 a2)
   let p1:=fun hu=>k123 p0 hu
   let p2:=fun hu=>k211 hu a2
   let p3:=nn (fun hu=>k27 hu p1 p2)
   let p4:=fun hu=>k100 hu p3
   let p5:=fun hu=>k249 hu
   let p6:=nn (fun hu=>k7 p4 p5 hu)
   let p7:=nn (fun hu=>k334 hu a0 a1 a2)
   let p8:=fun hu=>k221 p7 hu
   let p9:=fun hu=>k291 hu a2
   let p10:=nn (fun hu=>k50 p8 hu p9)
   let p11:=fun hu=>k183 hu p10
   let p12:=fun hu=>k329 hu a2
   let p13:=fun hu=>k218 p7 hu
   let p14:=nn (fun hu=>k309 p11 p12 a2 p13 hu a0)
   k99 p6 p14
  have k337:c 28 = 0 → c 24 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k246 hu
   let p1:=fun hu=>k218 a0 hu
   let p2:=fun hu=>k221 a0 hu
   let p3:=fun hu=>k291 hu a2
   let p4:=nn (fun hu=>k50 p2 hu p3)
   let p5:=fun hu=>k183 hu p4
   let p6:=fun hu=>k293 hu a1 p1 p5
   let p7:=nn (fun hu=>k24 p0 hu p6)
   let p8:=fun hu=>k199 p7 hu
   let p9:=fun hu=>k329 hu a2
   let p10:=nn (fun hu=>k43 hu p8 p9)
   let p11:=fun hu=>k176 hu p10
   let p12:=nn (fun hu=>k20 p11 p5 hu)
   let p13:=fun hu=>k160 hu p10
   let p14:=fun hu=>k292 hu p13 a1
   let p15:=nn (fun hu=>k49 p1 p14 hu)
   k181 p12 p15
  have k338:c 28 ≠ 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k311 hu a1
   let p1:=nn (fun hu=>k336 hu a0 a1)
   let p2:=fun hu=>k187 p1 hu
   let p3:=nn (fun hu=>k36 p0 hu p2)
   let p4:=nn (fun hu=>k335 hu a0 a1)
   let p5:=fun hu=>k211 hu a1
   let p6:=nn (fun hu=>k303 p4 hu p5)
   let p7:=fun hu=>k46 p6 hu
   let p8:=nn (fun hu=>k288 p3 p7 hu)
   let p9:=fun hu=>k61 p8 hu
   let p10:=fun hu=>k123 p4 hu
   let p11:=nn (fun hu=>k27 hu p10 p5)
   let p12:=fun hu=>k100 hu p11
   let p13:=fun hu=>k249 hu
   let p14:=nn (fun hu=>k7 p12 p13 hu)
   let p15:=fun hu=>k99 p14 hu
   let p16:=fun hu=>k337 hu p15 a1
   let p17:=nn (fun hu=>k29 p16 hu a0)
   let p18:=fun hu=>k291 hu a1
   let p19:=nn (fun hu=>k296 p17 hu p18)
   let p20:=fun hu=>k81 hu p19
   let p21:=fun hu=>k147 hu p3
   let p22:=fun hu=>k323 hu p16 p20 p21 p18
   let p23:=nn (fun hu=>k34 p9 hu p22)
   let p24:=fun hu=>k228 p23 hu
   let p25:=fun hu=>k103 p14 hu
   let p26:=nn (fun hu=>k37 hu p24 p25)
   let p27:=fun hu=>k233 p26 hu
   let p28:=fun hu=>k216 p17 hu
   let p29:=fun hu=>k85 hu p23
   let p30:=nn (fun hu=>k5 p20 p29 hu)
   let p31:=fun hu=>k92 p30 hu
   k39 p27 p28 p31
  have k339:c 35 = 0 → c 20 = 2 → c 33 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a3
   let p1:=fun hu=>k187 a1 hu
   let p2:=nn (fun hu=>k36 p0 hu p1)
   let p3:=nn (fun hu=>k333 a1 hu a3)
   let p4:=fun hu=>k211 hu a3
   let p5:=nn (fun hu=>k303 p3 hu p4)
   let p6:=fun hu=>k46 p5 hu
   let p7:=fun hu=>k233 hu a0
   let p8:=nn (fun hu=>k37 p7 hu a2)
   let p9:=fun hu=>k228 hu p8
   let p10:=fun hu=>k215 hu a0
   let p11:=fun hu=>k90 hu a0
   let p12:=fun hu=>k147 hu p2
   let p13:=fun hu=>k291 hu a3
   let p14:=fun hu=>k323 hu p10 p11 p12 p13
   let p15:=nn (fun hu=>k34 hu p9 p14)
   let p16:=fun hu=>k61 hu p15
   k288 p2 p6 p16
  have k340:c 24 = 0 → c 24 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k204 a0 hu
   let p1:=nn (fun hu=>k338 hu a2)
   let p2:=fun hu=>k220 p1 hu
   let p3:=nn (fun hu=>k49 p0 hu p2)
   let p4:=fun hu=>k156 hu a0
   let p5:=fun hu=>k252 hu
   let p6:=nn (fun hu=>k16 p4 p5 hu)
   let p7:=fun hu=>k155 p6 hu
   let p8:=fun hu=>k265 hu p7
   let p9:=fun hu=>k329 hu a2
   let p10:=nn (fun hu=>k43 hu p8 p9)
   let p11:=fun hu=>k160 hu p10
   k292 p3 p11 a1
  have k341:c 35 ≠ 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k338 hu a1)
   let p1:=fun hu=>k30 hu p0
   let p2:=nn (fun hu=>k332 hu a0 p1 a1)
   let p3:=nn (fun hu=>k333 p2 hu a1)
   let p4:=fun hu=>k123 p3 hu
   let p5:=fun hu=>k211 hu a1
   let p6:=nn (fun hu=>k27 hu p4 p5)
   let p7:=fun hu=>k100 hu p6
   let p8:=fun hu=>k249 hu
   let p9:=fun hu=>k217 p0 hu
   let p10:=nn (fun hu=>k39 hu a0 p9)
   let p11:=nn (fun hu=>k339 p10 p2 hu a1)
   let p12:=fun hu=>k103 hu p11
   k7 p7 p8 p12
  have k342:c 7 = 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k100 a0 hu
   let p1:=fun hu=>k211 hu a1
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k123 hu p2
   let p4:=fun hu=>k333 hu p3 a1
   let p5:=fun hu=>k261 hu p3 p4
   let p6:=fun hu=>k254 hu
   let p7:=fun hu=>k102 a0 hu
   let p8:=nn (fun hu=>k341 hu a1)
   let p9:=fun hu=>k234 hu p8
   let p10:=nn (fun hu=>k37 p7 p9 hu)
   let p11:=fun hu=>k171 hu p10
   let p12:=nn (fun hu=>k19 hu p6 p11)
   let p13:=fun hu=>k59 hu p12
   let p14:=fun hu=>k286 hu p5 p13 p3
   let p15:=nn (fun hu=>k313 p14 p3 hu p4 a1)
   let p16:=fun hu=>k229 hu p10
   let p17:=nn (fun hu=>k34 hu p14 p16)
   k84 p15 p17
  have k343:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k342 hu a0
   let p1:=fun hu=>k249 hu
   let p2:=nn (fun hu=>k7 p0 p1 hu)
   let p3:=fun hu=>k99 p2 hu
   let p4:=fun hu=>k340 hu p3 a0
   let p5:=nn (fun hu=>k341 hu a0)
   let p6:=fun hu=>k202 hu p5
   k25 p4 p6 p3
  have k344:c 46 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k260 hu
   let p1:=fun hu=>k343 hu
   k51 a0 p0 p1
  have k345:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k117 a0 hu
   k344 p0
  have k346:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k210 a0 hu
   k344 p0
  have k347:c 40 = 0 → c 45 = 2 → c 38 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k245 hu
   let p1:=nn (fun hu=>k266 a0 a1 hu)
   let p2:=fun hu=>k71 hu p1
   let p3:=nn (fun hu=>k4 hu a3 p2)
   let p4:=fun hu=>k78 p3 hu
   let p5:=nn (fun hu=>k41 p4 hu a2)
   let p6:=fun hu=>k55 hu p5
   let p7:=fun hu=>k72 p3 hu
   let p8:=fun hu=>k114 hu a0
   let p9:=fun hu=>k107 hu p1
   let p10:=nn (fun hu=>k8 p8 hu p9)
   let p11:=fun hu=>k109 p10 hu
   let p12:=nn (fun hu=>k13 p7 p11 hu)
   let p13:=fun hu=>k54 hu p12
   k2 p0 p6 p13
  have k348:c 45 = 2 → c 40 ≠ 1 → c 38 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k245 hu
   let p1:=fun hu=>k347 hu a0 a2 a3
   let p2:=nn (fun hu=>k43 p1 a1 hu)
   let p3:=fun hu=>k250 hu
   let p4:=fun hu=>k135 hu a0
   let p5:=nn (fun hu=>k12 hu p3 p4)
   let p6:=fun hu=>k131 p5 hu
   let p7:=nn (fun hu=>k264 p2 a2 p6 hu)
   let p8:=fun hu=>k71 hu p7
   let p9:=nn (fun hu=>k4 hu a3 p8)
   let p10:=fun hu=>k78 p9 hu
   let p11:=nn (fun hu=>k41 p10 hu a2)
   let p12:=fun hu=>k55 hu p11
   let p13:=fun hu=>k72 p9 hu
   let p14:=fun hu=>k246 hu
   let p15:=fun hu=>k200 hu p2
   let p16:=nn (fun hu=>k24 p14 hu p15)
   let p17:=fun hu=>k136 hu p16
   let p18:=nn (fun hu=>k13 p13 p17 hu)
   let p19:=fun hu=>k54 hu p18
   k2 p0 p12 p19
  have k349:c 4 = 0 → c 12 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k245 hu
   let p1:=fun hu=>k78 a0 hu
   let p2:=nn (fun hu=>k41 p1 hu a2)
   let p3:=fun hu=>k55 hu p2
   let p4:=fun hu=>k72 a0 hu
   let p5:=nn (fun hu=>k13 p4 a1 hu)
   let p6:=fun hu=>k54 hu p5
   k2 p0 p3 p6
  have k350:c 40 ≠ 1 → c 40 ≠ 2 → c 44 ≠ 1 → c 28 ≠ 2 → c 29 ≠ 0 → c 38 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k43 hu a0 a1)
   let p1:=fun hu=>k176 hu p0
   let p2:=fun hu=>k347 p0 hu a5 a6
   let p3:=fun hu=>k296 hu a4 p2
   let p4:=nn (fun hu=>k29 hu p3 a3)
   let p5:=fun hu=>k221 p4 hu
   let p6:=nn (fun hu=>k50 p5 hu p2)
   let p7:=fun hu=>k183 hu p6
   let p8:=fun hu=>k218 p4 hu
   let p9:=nn (fun hu=>k49 p8 a2 hu)
   let p10:=fun hu=>k181 hu p9
   k20 p1 p7 p10
  have k351:c 40 = 1 → c 28 ≠ 2 → c 29 ≠ 0 → c 5 ≠ 2 → c 31 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k246 hu
   let p1:=fun hu=>k199 hu a0
   let p2:=nn (fun hu=>k24 p0 p1 hu)
   let p3:=fun hu=>k177 hu a0
   let p4:=nn (fun hu=>k293 p2 a5 hu p3)
   let p5:=fun hu=>k218 hu p4
   let p6:=nn (fun hu=>k265 a0 hu)
   let p7:=fun hu=>k164 p6 hu
   let p8:=nn (fun hu=>k274 a0 a4 a3 p7 a1 hu)
   let p9:=fun hu=>k184 p8 hu
   let p10:=fun hu=>k296 hu a2 p9
   k29 p5 p10 a1
  have k352:c 40 = 2 → c 38 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k246 hu
   let p2:=fun hu=>k200 hu a0
   let p3:=nn (fun hu=>k24 p1 hu p2)
   let p4:=fun hu=>k136 hu p3
   let p5:=fun hu=>k349 hu p4 a1
   let p6:=fun hu=>k262 hu p5 a0
   let p7:=nn (fun hu=>k4 p5 a2 hu)
   let p8:=fun hu=>k71 p7 hu
   k9 p0 p6 p8
  have k353:c 5 = 2 → c 31 ≠ 1 → c 20 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k312 a0 a1 a3 a2 hu)
   let p1:=fun hu=>k261 hu a3 a2
   let p2:=nn (fun hu=>k285 p0 hu p1 a3)
   let p3:=fun hu=>k150 p2 hu
   let p4:=fun hu=>k89 a0 hu
   let p5:=nn (fun hu=>k38 hu p3 p4)
   let p6:=fun hu=>k165 hu p5
   let p7:=fun hu=>k253 hu
   let p8:=nn (fun hu=>k18 p6 p7 hu)
   let p9:=fun hu=>k247 hu
   let p10:=fun hu=>k185 hu p0
   let p11:=nn (fun hu=>k22 p10 hu a2)
   let p12:=fun hu=>k188 p11 hu
   let p13:=nn (fun hu=>k40 p9 p12 hu)
   let p14:=nn (fun hu=>k284 p13 hu p10)
   k169 p8 p14
  have k354:c 29 ≠ 0 → c 29 ≠ 1 → c 44 ≠ 1 → c 40 ≠ 1 → c 38 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k32 a0 a1 hu)
   let p1:=fun hu=>k214 hu p0
   let p2:=nn (fun hu=>k350 a3 hu a2 p1 a0 a4 a5)
   k352 p2 a4 a5
  have k355:c 20 ≠ 0 → c 42 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k247 hu
   let p1:=nn (fun hu=>k22 a0 hu a2)
   let p2:=fun hu=>k188 p1 hu
   let p3:=fun hu=>k284 hu a1 a0
   k40 p0 p2 p3
  have k356:c 5 ≠ 0 → c 44 ≠ 1 → c 40 ≠ 1 → c 31 ≠ 1 → c 20 ≠ 2 → c 26 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k123 hu a5
   let p1:=fun hu=>k353 hu a3 a4 p0
   let p2:=nn (fun hu=>k5 a0 hu p1)
   let p3:=fun hu=>k88 p2 hu
   let p4:=fun hu=>k82 p2 hu
   let p5:=fun hu=>k261 hu p0 a4
   let p6:=fun hu=>k76 hu a5
   let p7:=nn (fun hu=>k354 hu p4 a1 a2 p5 p6)
   let p8:=fun hu=>k193 hu p7
   let p9:=fun hu=>k255 hu
   let p10:=nn (fun hu=>k23 p8 p9 hu)
   let p11:=fun hu=>k196 p10 hu
   let p12:=nn (fun hu=>k38 hu p3 p11)
   let p13:=fun hu=>k165 hu p12
   let p14:=fun hu=>k253 hu
   let p15:=nn (fun hu=>k18 p13 p14 hu)
   let p16:=fun hu=>k169 p15 hu
   let p17:=nn (fun hu=>k355 hu p16 a4)
   let p18:=fun hu=>k185 p17 hu
   let p19:=fun hu=>k149 hu p12
   let p20:=nn (fun hu=>k289 p17 p18 p19 hu p0 p11)
   let p21:=fun hu=>k61 p20 hu
   let p22:=fun hu=>k212 hu p7
   let p23:=fun hu=>k190 p17 hu
   let p24:=nn (fun hu=>k47 p23 hu p16)
   let p25:=fun hu=>k152 hu p24
   let p26:=fun hu=>k348 hu a2 p5 p6
   let p27:=fun hu=>k323 hu p22 a0 p25 p26
   k34 p21 a3 p27
  have k357:c 40 ≠ 1 → c 33 = 1 → c 20 ≠ 2 → c 7 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k101 a3 hu
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k123 hu p2
   let p4:=fun hu=>k261 hu p3 a2
   let p5:=fun hu=>k76 hu p2
   let p6:=fun hu=>k352 hu p4 p5
   let p7:=nn (fun hu=>k43 hu a0 p6)
   let p8:=fun hu=>k160 hu p7
   let p9:=fun hu=>k99 a3 hu
   let p10:=fun hu=>k292 hu p8 p9
   let p11:=fun hu=>k228 hu a1
   let p12:=nn (fun hu=>k356 hu p10 a0 p11 a2 p2)
   let p13:=fun hu=>k81 p12 hu
   let p14:=nn (fun hu=>k350 a0 p6 p10 hu p13 p4 p5)
   let p15:=fun hu=>k90 p12 hu
   let p16:=fun hu=>k234 a1 hu
   let p17:=nn (fun hu=>k39 p15 p16 hu)
   k217 p14 p17
  have k358:c 29 ≠ 0 → c 40 = 1 → c 5 ≠ 2 → c 35 ≠ 1 → c 31 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k351 a1 hu a0 a2 a4 a5)
   let p1:=fun hu=>k217 p0 hu
   let p2:=nn (fun hu=>k39 hu a3 p1)
   let p3:=fun hu=>k90 hu p2
   let p4:=fun hu=>k214 p0 hu
   let p5:=nn (fun hu=>k32 a0 hu p4)
   let p6:=fun hu=>k82 hu p5
   k5 p3 p6 a2
  have k359:c 33 = 1 → c 20 ≠ 2 → c 7 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k357 hu a0 a1 a2)
   let p1:=fun hu=>k228 hu a0
   let p2:=fun hu=>k346 hu
   let p3:=fun hu=>k101 a2 hu
   let p4:=nn (fun hu=>k27 p2 hu p3)
   let p5:=fun hu=>k123 hu p4
   let p6:=fun hu=>k353 hu p1 a1 p5
   let p7:=fun hu=>k234 a0 hu
   let p8:=fun hu=>k99 a2 hu
   let p9:=nn (fun hu=>k358 hu p0 p6 p7 p1 p8)
   let p10:=fun hu=>k81 hu p9
   let p11:=nn (fun hu=>k5 p10 hu p6)
   let p12:=fun hu=>k88 p11 hu
   let p13:=fun hu=>k193 hu p9
   let p14:=fun hu=>k255 hu
   let p15:=nn (fun hu=>k23 p13 p14 hu)
   let p16:=fun hu=>k196 p15 hu
   let p17:=nn (fun hu=>k38 hu p12 p16)
   let p18:=fun hu=>k165 hu p17
   let p19:=fun hu=>k253 hu
   let p20:=nn (fun hu=>k18 p18 p19 hu)
   let p21:=fun hu=>k169 p20 hu
   let p22:=nn (fun hu=>k355 hu p21 a1)
   let p23:=fun hu=>k185 p22 hu
   let p24:=fun hu=>k149 hu p17
   let p25:=nn (fun hu=>k289 p22 p23 p24 hu p5 p16)
   let p26:=fun hu=>k61 p25 hu
   let p27:=fun hu=>k212 hu p9
   let p28:=fun hu=>k190 p22 hu
   let p29:=nn (fun hu=>k47 p28 hu p21)
   let p30:=fun hu=>k152 hu p29
   let p31:=fun hu=>k138 hu p9
   let p32:=fun hu=>k251 hu
   let p33:=nn (fun hu=>k14 p31 p32 hu)
   let p34:=fun hu=>k142 p33 hu
   let p35:=fun hu=>k323 hu p27 p10 p30 p34
   k34 p26 p1 p35
  have k360:c 40 = 1 → c 35 ≠ 0 → c 31 ≠ 0 → c 20 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k246 hu
   let p1:=fun hu=>k199 hu a0
   let p2:=nn (fun hu=>k24 p0 p1 hu)
   let p3:=fun hu=>k177 hu a0
   let p4:=nn (fun hu=>k293 p2 a4 hu p3)
   let p5:=fun hu=>k218 hu p4
   let p6:=fun hu=>k252 hu
   let p7:=nn (fun hu=>k265 a0 hu)
   let p8:=fun hu=>k155 hu p7
   let p9:=nn (fun hu=>k16 hu p6 p8)
   let p10:=fun hu=>k156 p9 hu
   let p11:=nn (fun hu=>k25 p10 hu a4)
   let p12:=fun hu=>k202 p11 hu
   let p13:=nn (fun hu=>k39 a1 p12 hu)
   let p14:=fun hu=>k217 hu p13
   let p15:=nn (fun hu=>k29 p5 hu p14)
   let p16:=fun hu=>k179 hu p4
   let p17:=nn (fun hu=>k20 p16 p3 hu)
   let p18:=fun hu=>k184 p17 hu
   let p19:=nn (fun hu=>k296 p15 hu p18)
   let p20:=fun hu=>k81 hu p19
   let p21:=fun hu=>k92 hu p13
   let p22:=nn (fun hu=>k5 p20 hu p21)
   let p23:=fun hu=>k88 p22 hu
   let p24:=fun hu=>k193 hu p19
   let p25:=fun hu=>k255 hu
   let p26:=nn (fun hu=>k23 p24 p25 hu)
   let p27:=fun hu=>k196 p26 hu
   let p28:=nn (fun hu=>k38 hu p23 p27)
   let p29:=fun hu=>k165 hu p28
   let p30:=fun hu=>k253 hu
   let p31:=nn (fun hu=>k18 p29 p30 hu)
   let p32:=fun hu=>k169 p31 hu
   let p33:=nn (fun hu=>k355 hu p32 a3)
   let p34:=fun hu=>k85 p22 hu
   let p35:=nn (fun hu=>k34 a2 p34 hu)
   let p36:=nn (fun hu=>k323 p35 p5 p20 hu p18)
   let p37:=fun hu=>k152 p36 hu
   let p38:=nn (fun hu=>k47 hu p37 p32)
   k190 p33 p38
  have k361:c 29 = 0 → c 20 ≠ 2 → c 7 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k359 hu a1 a2
   let p1:=fun hu=>k103 a2 hu
   let p2:=nn (fun hu=>k37 hu p0 p1)
   let p3:=fun hu=>k233 p2 hu
   let p4:=fun hu=>k81 hu a0
   let p5:=fun hu=>k227 hu p2
   let p6:=fun hu=>k99 a2 hu
   let p7:=fun hu=>k360 hu p3 p5 a1 p6
   let p8:=fun hu=>k346 hu
   let p9:=fun hu=>k101 a2 hu
   let p10:=nn (fun hu=>k27 p8 hu p9)
   let p11:=fun hu=>k123 hu p10
   let p12:=fun hu=>k261 hu p11 a1
   let p13:=fun hu=>k76 hu p10
   let p14:=fun hu=>k352 hu p12 p13
   let p15:=nn (fun hu=>k43 hu p7 p14)
   let p16:=fun hu=>k160 hu p15
   let p17:=fun hu=>k292 hu p16 p6
   let p18:=nn (fun hu=>k356 p4 p17 p7 hu a1 p10)
   let p19:=fun hu=>k85 hu p18
   let p20:=nn (fun hu=>k5 p4 p19 hu)
   let p21:=fun hu=>k92 p20 hu
   let p22:=nn (fun hu=>k39 p3 hu p21)
   let p23:=fun hu=>k202 hu p22
   let p24:=nn (fun hu=>k25 hu p23 p6)
   let p25:=fun hu=>k204 p24 hu
   let p26:=fun hu=>k212 hu a0
   let p27:=fun hu=>k216 hu p22
   let p28:=nn (fun hu=>k29 p26 p27 hu)
   let p29:=fun hu=>k220 p28 hu
   k49 p25 p17 p29
  have k362:c 20 ≠ 2 → c 7 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k359 hu a0 a1
   let p1:=fun hu=>k103 a1 hu
   let p2:=nn (fun hu=>k37 hu p0 p1)
   let p3:=fun hu=>k233 p2 hu
   let p4:=fun hu=>k227 hu p2
   let p5:=fun hu=>k99 a1 hu
   let p6:=fun hu=>k360 hu p3 p4 a0 p5
   let p7:=fun hu=>k346 hu
   let p8:=fun hu=>k101 a1 hu
   let p9:=nn (fun hu=>k27 p7 hu p8)
   let p10:=fun hu=>k123 hu p9
   let p11:=fun hu=>k261 hu p10 a0
   let p12:=fun hu=>k76 hu p9
   let p13:=fun hu=>k352 hu p11 p12
   let p14:=nn (fun hu=>k43 hu p6 p13)
   let p15:=fun hu=>k160 hu p14
   let p16:=fun hu=>k292 hu p15 p5
   let p17:=fun hu=>k361 hu a0 a1
   let p18:=nn (fun hu=>k350 p6 p13 p16 hu p17 p11 p12)
   let p19:=fun hu=>k220 p18 hu
   let p20:=nn (fun hu=>k49 hu p16 p19)
   let p21:=fun hu=>k204 hu p20
   let p22:=fun hu=>k217 p18 hu
   let p23:=nn (fun hu=>k39 p3 hu p22)
   let p24:=fun hu=>k202 hu p23
   k25 p21 p24 p5
  have k363:c 3 = 0 → c 7 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k101 a1 hu
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k123 hu p2
   let p4:=nn (fun hu=>k362 hu a1)
   let p5:=fun hu=>k121 hu p4
   let p6:=nn (fun hu=>k10 hu p3 p5)
   let p7:=fun hu=>k128 p6 hu
   let p8:=fun hu=>k64 a0 hu
   let p9:=fun hu=>k187 p4 hu
   let p10:=nn (fun hu=>k36 p8 hu p9)
   let p11:=fun hu=>k231 p10 hu
   let p12:=fun hu=>k67 a0 hu
   let p13:=fun hu=>k258 hu
   let p14:=nn (fun hu=>k42 p12 p13 hu)
   let p15:=fun hu=>k242 p14 hu
   k45 p7 p11 p15
  have k364:c 33 = 0 → c 29 ≠ 0 → c 7 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k227 hu a0
   let p1:=fun hu=>k363 hu a2
   let p2:=fun hu=>k170 hu a0
   let p3:=fun hu=>k254 hu
   let p4:=nn (fun hu=>k19 p2 p3 hu)
   let p5:=fun hu=>k60 hu p4
   let p6:=nn (fun hu=>k3 p1 hu p5)
   let p7:=fun hu=>k62 p6 hu
   let p8:=nn (fun hu=>k34 p0 p7 hu)
   let p9:=fun hu=>k86 hu p8
   let p10:=fun hu=>k65 p6 hu
   let p11:=nn (fun hu=>k362 hu a2)
   let p12:=fun hu=>k187 p11 hu
   let p13:=nn (fun hu=>k36 hu p10 p12)
   let p14:=fun hu=>k146 hu p13
   let p15:=nn (fun hu=>k268 p9 p7 hu p14 a1)
   let p16:=fun hu=>k192 p11 hu
   k299 p15 p16 p14
  have k365:c 27 = 0 → c 8 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k111 hu a0
   let p2:=nn (fun hu=>k8 p1 hu a1)
   let p3:=fun hu=>k106 p2 hu
   let p4:=fun hu=>k95 hu a0
   let p5:=fun hu=>k248 hu
   let p6:=nn (fun hu=>k6 p4 p5 hu)
   let p7:=fun hu=>k94 p6 hu
   k9 p0 p3 p7
  have k366:c 19 ≠ 2 → c 19 ≠ 0 → c 45 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k304 hu a0 a3
   let p1:=nn (fun hu=>k20 a1 hu a0)
   let p2:=fun hu=>k183 p1 hu
   k50 p0 p2 a2
  have k367:c 19 = 2 → c 12 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k110 hu a1
   let p1:=fun hu=>k365 hu p0
   let p2:=fun hu=>k175 a0 hu
   let p3:=nn (fun hu=>k28 p1 hu p2)
   let p4:=fun hu=>k112 hu p3
   let p5:=nn (fun hu=>k8 hu p4 p0)
   let p6:=fun hu=>k246 hu
   let p7:=fun hu=>k137 a1 hu
   let p8:=nn (fun hu=>k24 p6 hu p7)
   let p9:=fun hu=>k199 p8 hu
   let p10:=fun hu=>k178 a0 hu
   let p11:=nn (fun hu=>k43 hu p9 p10)
   k114 p5 p11
  have k368:c 35 = 0 → c 44 ≠ 0 → c 28 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k201 hu a0
   let p1:=nn (fun hu=>k25 p0 hu a3)
   let p2:=fun hu=>k205 p1 hu
   let p3:=fun hu=>k215 hu a0
   let p4:=nn (fun hu=>k29 p3 a2 hu)
   let p5:=fun hu=>k220 p4 hu
   k49 a1 p2 p5
  have k369:c 14 ≠ 0 → c 5 ≠ 2 → c 31 ≠ 1 → c 29 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k268 a1 a2 hu a0 a3)
   k299 p0 a4 a0
  have k370:c 14 = 0 → c 31 ≠ 1 → c 7 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu a2
   let p1:=fun hu=>k143 a0 hu
   let p2:=nn (fun hu=>k34 p1 a1 hu)
   let p3:=fun hu=>k63 hu p2
   let p4:=nn (fun hu=>k3 p0 hu p3)
   let p5:=fun hu=>k146 a0 hu
   let p6:=nn (fun hu=>k362 hu a2)
   let p7:=fun hu=>k187 p6 hu
   let p8:=nn (fun hu=>k36 p5 hu p7)
   k65 p4 p8
  have k371:c 29 ≠ 0 → c 7 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k364 hu a0 a1
   let p1:=fun hu=>k103 a1 hu
   let p2:=nn (fun hu=>k37 p0 hu p1)
   let p3:=fun hu=>k234 p2 hu
   let p4:=fun hu=>k228 hu p2
   let p5:=fun hu=>k370 hu p4 a1
   let p6:=nn (fun hu=>k362 hu a1)
   let p7:=fun hu=>k192 p6 hu
   let p8:=nn (fun hu=>k369 p5 hu p4 a0 p7)
   let p9:=fun hu=>k92 p8 hu
   let p10:=nn (fun hu=>k39 hu p3 p9)
   let p11:=fun hu=>k346 hu
   let p12:=fun hu=>k101 a1 hu
   let p13:=nn (fun hu=>k27 p11 hu p12)
   let p14:=fun hu=>k123 hu p13
   let p15:=nn (fun hu=>k287 p6 hu p14)
   let p16:=fun hu=>k76 hu p13
   let p17:=nn (fun hu=>k283 p15 p16 hu)
   let p18:=fun hu=>k367 hu p17
   let p19:=fun hu=>k299 hu p7 p5
   let p20:=fun hu=>k99 a1 hu
   let p21:=fun hu=>k269 p4 p19 p5 p20 hu
   let p22:=fun hu=>k110 hu p17
   let p23:=fun hu=>k365 hu p22
   let p24:=nn (fun hu=>k366 p18 hu p21 p23)
   let p25:=fun hu=>k179 p24 hu
   let p26:=fun hu=>k296 hu a0 p21
   k368 p10 p25 p26 p20
  have k372:c 7 = 2 → False :=fun a0=>
   let p0:=fun hu=>k363 hu a0
   let p1:=nn (fun hu=>k362 hu a0)
   let p2:=fun hu=>k346 hu
   let p3:=fun hu=>k101 a0 hu
   let p4:=nn (fun hu=>k27 p2 hu p3)
   let p5:=fun hu=>k123 hu p4
   let p6:=nn (fun hu=>k287 p1 hu p5)
   let p7:=fun hu=>k76 hu p4
   let p8:=nn (fun hu=>k283 p6 p7 hu)
   let p9:=fun hu=>k367 hu p8
   let p10:=nn (fun hu=>k371 hu a0)
   let p11:=fun hu=>k138 hu p10
   let p12:=fun hu=>k251 hu
   let p13:=nn (fun hu=>k14 p11 p12 hu)
   let p14:=fun hu=>k142 p13 hu
   let p15:=fun hu=>k110 hu p8
   let p16:=fun hu=>k365 hu p15
   let p17:=nn (fun hu=>k366 p9 hu p14 p16)
   let p18:=fun hu=>k179 p17 hu
   let p19:=fun hu=>k182 p17 hu
   let p20:=nn (fun hu=>k50 p19 hu p14)
   let p21:=fun hu=>k222 hu p20
   let p22:=fun hu=>k99 a0 hu
   let p23:=fun hu=>k368 hu p18 p21 p22
   let p24:=fun hu=>k212 hu p10
   let p25:=nn (fun hu=>k29 p24 p21 hu)
   let p26:=fun hu=>k217 p25 hu
   let p27:=nn (fun hu=>k39 p23 hu p26)
   let p28:=fun hu=>k234 hu p27
   let p29:=fun hu=>k103 a0 hu
   let p30:=nn (fun hu=>k37 hu p28 p29)
   let p31:=fun hu=>k227 hu p30
   let p32:=fun hu=>k81 hu p10
   let p33:=fun hu=>k91 hu p27
   let p34:=nn (fun hu=>k5 p32 p33 hu)
   let p35:=fun hu=>k86 p34 hu
   let p36:=nn (fun hu=>k34 p31 hu p35)
   let p37:=fun hu=>k62 hu p36
   let p38:=fun hu=>k170 hu p30
   let p39:=fun hu=>k254 hu
   let p40:=nn (fun hu=>k19 p38 p39 hu)
   let p41:=fun hu=>k60 hu p40
   k3 p0 p37 p41
  have k373:c 7 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k249 hu
   let p1:=fun hu=>k372 hu
   k7 a0 p0 p1
  have k374:c 24 = 0 → False :=fun a0=>
   let p0:=fun hu=>k98 hu a0
   k373 p0
  have k375:c 33 = 0 → False :=fun a0=>
   let p0:=fun hu=>k102 hu a0
   k373 p0
  have k376:c 4 = 1 → c 40 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k115 hu a1
   let p1:=fun hu=>k345 hu
   let p2:=fun hu=>k70 a0 hu
   let p3:=nn (fun hu=>k9 p1 p2 hu)
   let p4:=fun hu=>k107 hu p3
   let p5:=nn (fun hu=>k8 hu p0 p4)
   let p6:=fun hu=>k73 a0 hu
   let p7:=fun hu=>k246 hu
   let p8:=fun hu=>k199 hu a1
   let p9:=nn (fun hu=>k24 p7 p8 hu)
   let p10:=fun hu=>k137 hu p9
   let p11:=nn (fun hu=>k13 hu p6 p10)
   k108 p5 p11
  have k377:c 40 = 1 → c 31 = 1 → c 3 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k376 hu a0
   let p1:=fun hu=>k246 hu
   let p2:=fun hu=>k199 hu a0
   let p3:=nn (fun hu=>k24 p1 p2 hu)
   let p4:=fun hu=>k137 hu p3
   let p5:=fun hu=>k283 hu p0 p4
   let p6:=nn (fun hu=>k286 a1 p5 a2 hu)
   let p7:=fun hu=>k126 p6 hu
   let p8:=nn (fun hu=>k41 hu p7 p5)
   let p9:=fun hu=>k78 hu p8
   let p10:=fun hu=>k258 hu
   let p11:=fun hu=>k62 hu a1
   let p12:=nn (fun hu=>k3 a2 p11 hu)
   let p13:=fun hu=>k68 p12 hu
   let p14:=nn (fun hu=>k42 hu p10 p13)
   let p15:=fun hu=>k241 p14 hu
   let p16:=nn (fun hu=>k303 p6 p15 hu)
   let p17:=fun hu=>k77 hu p16
   k4 p9 p0 p17
  have k378:c 4 ≠ 1 → c 12 ≠ 2 → c 31 = 1 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k283 hu a0 a1
   let p1:=nn (fun hu=>k286 a2 p0 a3 hu)
   let p2:=fun hu=>k126 p1 hu
   let p3:=nn (fun hu=>k41 hu p2 p0)
   let p4:=fun hu=>k78 hu p3
   let p5:=fun hu=>k346 hu
   let p6:=fun hu=>k123 p1 hu
   let p7:=nn (fun hu=>k27 p5 p6 hu)
   let p8:=fun hu=>k77 hu p7
   k4 p4 a0 p8
  have k379:c 12 = 2 → c 29 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k367 hu a0
   let p1:=fun hu=>k138 hu a1
   let p2:=fun hu=>k251 hu
   let p3:=nn (fun hu=>k14 p1 p2 hu)
   let p4:=fun hu=>k142 p3 hu
   let p5:=fun hu=>k110 hu a0
   let p6:=fun hu=>k365 hu p5
   let p7:=nn (fun hu=>k366 p0 hu p4 p6)
   let p8:=fun hu=>k179 p7 hu
   let p9:=fun hu=>k212 hu a1
   let p10:=fun hu=>k304 hu p0 p6
   let p11:=nn (fun hu=>k50 p10 hu p4)
   let p12:=fun hu=>k222 hu p11
   let p13:=nn (fun hu=>k29 p9 p12 hu)
   let p14:=fun hu=>k220 p13 hu
   let p15:=nn (fun hu=>k49 p8 hu p14)
   let p16:=fun hu=>k163 hu p15
   let p17:=fun hu=>k176 p7 hu
   let p18:=fun hu=>k246 hu
   let p19:=fun hu=>k137 a0 hu
   let p20:=nn (fun hu=>k24 p18 hu p19)
   let p21:=fun hu=>k199 p20 hu
   let p22:=nn (fun hu=>k43 p17 p21 hu)
   let p23:=fun hu=>k162 hu p22
   let p24:=nn (fun hu=>k17 hu p16 p23)
   let p25:=fun hu=>k154 hu p24
   let p26:=fun hu=>k252 hu
   let p27:=fun hu=>k374 hu
   let p28:=fun hu=>k205 hu p15
   let p29:=nn (fun hu=>k25 p27 p28 hu)
   let p30:=fun hu=>k157 hu p29
   k16 p25 p26 p30
  have k380:c 40 = 2 → c 29 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k178 hu a0
   let p1:=fun hu=>k138 hu a1
   let p2:=fun hu=>k251 hu
   let p3:=nn (fun hu=>k14 p1 p2 hu)
   let p4:=fun hu=>k142 p3 hu
   let p5:=fun hu=>k116 hu a0
   let p6:=fun hu=>k365 hu p5
   let p7:=nn (fun hu=>k366 p0 hu p4 p6)
   let p8:=fun hu=>k179 p7 hu
   let p9:=fun hu=>k212 hu a1
   let p10:=fun hu=>k304 hu p0 p6
   let p11:=nn (fun hu=>k50 p10 hu p4)
   let p12:=fun hu=>k222 hu p11
   let p13:=nn (fun hu=>k29 p9 p12 hu)
   let p14:=fun hu=>k220 p13 hu
   let p15:=nn (fun hu=>k49 p8 hu p14)
   let p16:=fun hu=>k163 hu p15
   let p17:=fun hu=>k162 hu a0
   let p18:=nn (fun hu=>k17 hu p16 p17)
   let p19:=fun hu=>k154 hu p18
   let p20:=fun hu=>k252 hu
   let p21:=fun hu=>k374 hu
   let p22:=fun hu=>k205 hu p15
   let p23:=nn (fun hu=>k25 p21 p22 hu)
   let p24:=fun hu=>k157 hu p23
   k16 p19 p20 p24
  have k381:c 8 ≠ 2 → c 40 = 0 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k365 hu a0
   let p1:=fun hu=>k114 hu a1
   let p2:=nn (fun hu=>k8 p1 hu a0)
   let p3:=fun hu=>k112 p2 hu
   let p4:=fun hu=>k176 hu a1
   let p5:=nn (fun hu=>k366 hu p4 a2 p0)
   let p6:=fun hu=>k175 p5 hu
   k28 p0 p3 p6
  have k382:c 10 ≠ 1 → c 38 ≠ 2 → c 14 ≠ 0 → c 3 ≠ 0 → c 42 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k287 hu a1 a0
   let p1:=nn (fun hu=>k355 hu a4 p0)
   let p2:=nn (fun hu=>k290 hu p0 a2 a3 a0 a5)
   k185 p1 p2
  have k383:c 4 ≠ 1 → c 33 = 2 → c 42 ≠ 2 → c 29 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k379 hu a3
   let p1:=fun hu=>k283 hu a0 p0
   let p2:=fun hu=>k254 hu
   let p3:=fun hu=>k171 hu a1
   let p4:=nn (fun hu=>k19 hu p2 p3)
   let p5:=fun hu=>k59 hu p4
   let p6:=fun hu=>k378 a0 p0 hu p5
   let p7:=fun hu=>k229 hu a1
   let p8:=nn (fun hu=>k34 hu p6 p7)
   let p9:=fun hu=>k143 hu p8
   let p10:=fun hu=>k193 hu a3
   let p11:=fun hu=>k255 hu
   let p12:=nn (fun hu=>k23 p10 p11 hu)
   let p13:=fun hu=>k196 p12 hu
   let p14:=nn (fun hu=>k382 hu p1 p9 p5 a2 p13)
   let p15:=fun hu=>k126 p14 hu
   let p16:=nn (fun hu=>k41 hu p15 p1)
   let p17:=fun hu=>k78 hu p16
   let p18:=fun hu=>k346 hu
   let p19:=fun hu=>k123 p14 hu
   let p20:=nn (fun hu=>k27 p18 p19 hu)
   let p21:=fun hu=>k77 hu p20
   k4 p17 a0 p21
  have k384:c 4 = 1 → c 29 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k70 a0 hu
   let p2:=nn (fun hu=>k9 p0 p1 hu)
   let p3:=fun hu=>k107 hu p2
   let p4:=fun hu=>k376 a0 hu
   let p5:=fun hu=>k380 hu a1
   let p6:=nn (fun hu=>k43 hu p4 p5)
   let p7:=fun hu=>k138 hu a1
   let p8:=fun hu=>k251 hu
   let p9:=nn (fun hu=>k14 p7 p8 hu)
   let p10:=fun hu=>k142 p9 hu
   k381 p3 p6 p10
  have k385:c 10 ≠ 1 → c 42 ≠ 2 → c 29 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k384 hu a2
   let p1:=fun hu=>k379 hu a2
   let p2:=fun hu=>k283 hu p0 p1
   let p3:=fun hu=>k287 hu p2 a0
   let p4:=nn (fun hu=>k355 hu a1 p3)
   let p5:=fun hu=>k185 p4 hu
   let p6:=fun hu=>k375 hu
   let p7:=fun hu=>k383 p0 hu a1 a2
   let p8:=nn (fun hu=>k37 p6 hu p7)
   let p9:=fun hu=>k228 hu p8
   let p10:=fun hu=>k212 hu a2
   let p11:=fun hu=>k81 hu a2
   let p12:=fun hu=>k190 p4 hu
   let p13:=nn (fun hu=>k47 p12 hu a1)
   let p14:=fun hu=>k152 hu p13
   let p15:=fun hu=>k138 hu a2
   let p16:=fun hu=>k251 hu
   let p17:=nn (fun hu=>k14 p15 p16 hu)
   let p18:=fun hu=>k142 p17 hu
   let p19:=fun hu=>k323 hu p10 p11 p14 p18
   let p20:=nn (fun hu=>k34 hu p9 p19)
   let p21:=fun hu=>k143 hu p20
   let p22:=fun hu=>k61 hu p20
   let p23:=fun hu=>k193 hu a2
   let p24:=fun hu=>k255 hu
   let p25:=nn (fun hu=>k23 p23 p24 hu)
   let p26:=fun hu=>k196 p25 hu
   k289 p4 p5 p21 p22 a0 p26
  have k386:c 10 = 1 → c 29 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k384 hu a1
   let p1:=fun hu=>k346 hu
   let p2:=fun hu=>k123 a0 hu
   let p3:=nn (fun hu=>k27 p1 p2 hu)
   let p4:=fun hu=>k77 hu p3
   let p5:=nn (fun hu=>k4 hu p0 p4)
   let p6:=fun hu=>k126 a0 hu
   let p7:=fun hu=>k379 hu a1
   let p8:=fun hu=>k283 hu p0 p7
   let p9:=nn (fun hu=>k41 hu p6 p8)
   k78 p5 p9
  have k387:c 29 = 0 → False :=fun a0=>
   let p0:=fun hu=>k384 hu a0
   let p1:=fun hu=>k379 hu a0
   let p2:=fun hu=>k81 hu a0
   let p3:=fun hu=>k253 hu
   let p4:=fun hu=>k386 hu a0
   let p5:=nn (fun hu=>k385 p4 hu a0)
   let p6:=fun hu=>k169 hu p5
   let p7:=nn (fun hu=>k18 hu p3 p6)
   let p8:=fun hu=>k165 p7 hu
   let p9:=fun hu=>k193 hu a0
   let p10:=fun hu=>k255 hu
   let p11:=nn (fun hu=>k23 p9 p10 hu)
   let p12:=fun hu=>k196 p11 hu
   let p13:=nn (fun hu=>k38 p8 hu p12)
   let p14:=fun hu=>k88 hu p13
   let p15:=nn (fun hu=>k5 p2 p14 hu)
   let p16:=fun hu=>k283 hu p0 p1
   let p17:=fun hu=>k287 hu p16 p4
   let p18:=fun hu=>k150 hu p13
   let p19:=fun hu=>k285 hu p18 p16 p4
   let p20:=nn (fun hu=>k312 p15 hu p4 p17 p19)
   let p21:=nn (fun hu=>k378 p0 p1 p20 hu)
   let p22:=fun hu=>k59 p21 hu
   let p23:=fun hu=>k254 hu
   let p24:=nn (fun hu=>k19 p22 p23 hu)
   let p25:=fun hu=>k375 hu
   let p26:=fun hu=>k228 p20 hu
   let p27:=nn (fun hu=>k37 p25 p26 hu)
   k171 p24 p27
  have k388:c 35 ≠ 0 → c 3 = 0 → c 4 ≠ 1 → c 38 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k59 a1 hu
   let p2:=fun hu=>k254 hu
   let p3:=nn (fun hu=>k19 p1 p2 hu)
   let p4:=fun hu=>k171 p3 hu
   let p5:=nn (fun hu=>k37 p0 hu p4)
   let p6:=fun hu=>k234 p5 hu
   let p7:=nn (fun hu=>k39 a0 p6 hu)
   let p8:=fun hu=>k217 hu p7
   let p9:=fun hu=>k387 hu
   let p10:=fun hu=>k61 a1 hu
   let p11:=fun hu=>k228 hu p5
   let p12:=nn (fun hu=>k34 p10 p11 hu)
   let p13:=fun hu=>k86 hu p12
   let p14:=fun hu=>k203 hu p7
   let p15:=fun hu=>k351 hu p8 p9 p13 p11 p14
   let p16:=fun hu=>k352 hu a3 a2
   let p17:=fun hu=>k374 hu
   let p18:=nn (fun hu=>k25 p17 hu p14)
   let p19:=fun hu=>k205 p18 hu
   k350 p15 p16 p19 p8 p9 a3 a2
  have k389:c 3 = 0 → c 28 ≠ 1 → c 4 ≠ 1 → c 10 ≠ 1 → c 38 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k388 hu a0 a2 a4 a5)
   let p1:=fun hu=>k90 hu p0
   let p2:=fun hu=>k375 hu
   let p3:=fun hu=>k59 a0 hu
   let p4:=fun hu=>k254 hu
   let p5:=nn (fun hu=>k19 p3 p4 hu)
   let p6:=fun hu=>k171 p5 hu
   let p7:=nn (fun hu=>k37 p2 hu p6)
   let p8:=fun hu=>k228 hu p7
   let p9:=fun hu=>k64 a0 hu
   let p10:=fun hu=>k312 hu p8 a3 a5 p9
   let p11:=nn (fun hu=>k5 p1 hu p10)
   let p12:=fun hu=>k387 hu
   let p13:=fun hu=>k215 hu p0
   let p14:=nn (fun hu=>k29 p13 a1 hu)
   let p15:=fun hu=>k214 p14 hu
   let p16:=nn (fun hu=>k32 p12 hu p15)
   k82 p11 p16
  have k390:c 5 ≠ 0 → c 5 ≠ 2 → c 31 ≠ 1 → c 28 ≠ 1 → c 26 = 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k374 hu
   let p1:=fun hu=>k387 hu
   let p2:=nn (fun hu=>k5 a0 hu a1)
   let p3:=fun hu=>k82 p2 hu
   let p4:=nn (fun hu=>k32 p1 p3 hu)
   let p5:=fun hu=>k214 hu p4
   let p6:=nn (fun hu=>k29 hu a3 p5)
   let p7:=fun hu=>k215 p6 hu
   let p8:=fun hu=>k91 p2 hu
   let p9:=nn (fun hu=>k39 p7 p8 hu)
   let p10:=fun hu=>k203 hu p9
   let p11:=nn (fun hu=>k25 p0 hu p10)
   let p12:=fun hu=>k351 hu p5 p1 a1 a2 p10
   let p13:=fun hu=>k123 hu a4
   let p14:=fun hu=>k261 hu p13 a5
   let p15:=fun hu=>k76 hu a4
   let p16:=nn (fun hu=>k354 p1 p3 hu p12 p14 p15)
   k205 p11 p16
  have k391:c 28 ≠ 1 → c 38 = 0 → c 10 ≠ 1 → c 38 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k125 hu a1
   let p2:=nn (fun hu=>k10 p1 a2 hu)
   let p3:=fun hu=>k124 p2 hu
   let p4:=nn (fun hu=>k27 p0 hu p3)
   let p5:=fun hu=>k76 hu p4
   let p6:=fun hu=>k389 hu a0 p5 a2 a3 a4
   let p7:=fun hu=>k286 hu a3 p6 a2
   let p8:=fun hu=>k353 hu p7 a4 a2
   let p9:=nn (fun hu=>k390 hu p8 p7 a0 p4 a4)
   let p10:=fun hu=>k90 p9 hu
   let p11:=fun hu=>k375 hu
   let p12:=fun hu=>k84 p9 hu
   let p13:=nn (fun hu=>k34 p12 p7 hu)
   let p14:=fun hu=>k229 p13 hu
   let p15:=nn (fun hu=>k37 p11 hu p14)
   let p16:=fun hu=>k234 p15 hu
   let p17:=nn (fun hu=>k39 p10 p16 hu)
   let p18:=fun hu=>k217 hu p17
   let p19:=fun hu=>k387 hu
   let p20:=fun hu=>k203 hu p17
   let p21:=fun hu=>k351 hu p18 p19 p8 p7 p20
   let p22:=fun hu=>k352 hu a3 p5
   let p23:=fun hu=>k374 hu
   let p24:=nn (fun hu=>k25 p23 hu p20)
   let p25:=fun hu=>k205 p24 hu
   k350 p21 p22 p25 p18 p19 a3 p5
  have k392:c 38 = 0 → c 10 ≠ 1 → c 38 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k391 hu a0 a1 a2 a3)
   let p1:=fun hu=>k387 hu
   let p2:=nn (fun hu=>k296 p0 p1 hu)
   let p3:=fun hu=>k346 hu
   let p4:=fun hu=>k125 hu a0
   let p5:=nn (fun hu=>k10 p4 a1 hu)
   let p6:=fun hu=>k124 p5 hu
   let p7:=nn (fun hu=>k27 p3 hu p6)
   let p8:=fun hu=>k76 hu p7
   let p9:=nn (fun hu=>k348 p2 hu a2 p8)
   let p10:=fun hu=>k177 hu p9
   let p11:=fun hu=>k184 hu p2
   let p12:=nn (fun hu=>k20 hu p10 p11)
   let p13:=fun hu=>k179 p12 hu
   let p14:=fun hu=>k219 p0 hu
   let p15:=nn (fun hu=>k265 p9 hu)
   let p16:=fun hu=>k164 p15 hu
   k49 p13 p14 p16
  have k393:c 45 = 2 → c 28 ≠ 2 → c 10 ≠ 1 → c 38 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k392 hu a2 a3 a4
   let p1:=nn (fun hu=>k41 p0 hu a3)
   let p2:=fun hu=>k79 hu p1
   let p3:=nn (fun hu=>k348 a0 hu a3 p2)
   let p4:=fun hu=>k177 hu p3
   let p5:=fun hu=>k184 hu a0
   let p6:=nn (fun hu=>k20 hu p4 p5)
   let p7:=fun hu=>k179 p6 hu
   let p8:=nn (fun hu=>k265 p3 hu)
   let p9:=fun hu=>k164 p8 hu
   let p10:=nn (fun hu=>k49 p7 hu p9)
   let p11:=fun hu=>k219 hu p10
   let p12:=fun hu=>k389 hu p11 p2 a2 a3 a4
   let p13:=fun hu=>k286 hu a3 p12 a2
   let p14:=fun hu=>k353 hu p13 a4 a2
   k274 p3 p13 p14 p9 a1 p5
  have k394:c 28 ≠ 2 → c 26 = 1 → c 10 ≠ 1 → c 38 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k393 hu a0 a2 a3 a4
   let p2:=fun hu=>k296 hu p0 p1
   let p3:=fun hu=>k76 hu a1
   let p4:=fun hu=>k389 hu p2 p3 a2 a3 a4
   let p5:=fun hu=>k286 hu a3 p4 a2
   let p6:=fun hu=>k353 hu p5 a4 a2
   let p7:=nn (fun hu=>k29 hu p2 a0)
   let p8:=fun hu=>k215 p7 hu
   let p9:=fun hu=>k375 hu
   let p10:=nn (fun hu=>k390 hu p6 p5 p2 a1 a4)
   let p11:=fun hu=>k84 p10 hu
   let p12:=nn (fun hu=>k34 p11 p5 hu)
   let p13:=fun hu=>k229 p12 hu
   let p14:=nn (fun hu=>k37 p9 hu p13)
   let p15:=fun hu=>k234 p14 hu
   let p16:=nn (fun hu=>k39 p8 p15 hu)
   let p17:=fun hu=>k203 hu p16
   let p18:=fun hu=>k351 hu a0 p0 p6 p5 p17
   let p19:=fun hu=>k352 hu a3 p3
   let p20:=fun hu=>k374 hu
   let p21:=nn (fun hu=>k25 p20 hu p17)
   let p22:=fun hu=>k205 p21 hu
   k350 p18 p19 p22 a0 p0 a3 p3
  have k395:c 26 = 1 → c 10 ≠ 1 → c 38 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k375 hu
   let p1:=nn (fun hu=>k394 hu a0 a1 a2 a3)
   let p2:=fun hu=>k31 hu p1
   let p3:=fun hu=>k76 hu a0
   let p4:=fun hu=>k389 hu p2 p3 a1 a2 a3
   let p5:=fun hu=>k286 hu a2 p4 a1
   let p6:=fun hu=>k353 hu p5 a3 a1
   let p7:=nn (fun hu=>k390 hu p6 p5 p2 a0 a3)
   let p8:=fun hu=>k90 p7 hu
   let p9:=fun hu=>k217 p1 hu
   let p10:=nn (fun hu=>k39 p8 hu p9)
   let p11:=fun hu=>k234 hu p10
   let p12:=fun hu=>k84 p7 hu
   let p13:=nn (fun hu=>k34 p12 p5 hu)
   let p14:=fun hu=>k229 p13 hu
   k37 p0 p11 p14
  have k396:c 28 = 2 → c 10 ≠ 1 → c 38 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k387 hu
   let p2:=fun hu=>k214 a0 hu
   let p3:=nn (fun hu=>k32 p1 hu p2)
   let p4:=fun hu=>k82 hu p3
   let p5:=fun hu=>k31 hu a0
   let p6:=fun hu=>k392 hu a1 a2 a3
   let p7:=nn (fun hu=>k41 p6 hu a2)
   let p8:=fun hu=>k79 hu p7
   let p9:=fun hu=>k389 hu p5 p8 a1 a2 a3
   let p10:=fun hu=>k286 hu a2 p9 a1
   let p11:=fun hu=>k353 hu p10 a3 a1
   let p12:=nn (fun hu=>k5 hu p4 p11)
   let p13:=fun hu=>k90 p12 hu
   let p14:=fun hu=>k217 a0 hu
   let p15:=nn (fun hu=>k39 p13 hu p14)
   let p16:=fun hu=>k234 hu p15
   let p17:=fun hu=>k84 p12 hu
   let p18:=nn (fun hu=>k34 p17 p10 hu)
   let p19:=fun hu=>k229 p18 hu
   k37 p0 p16 p19
  have k397:c 10 ≠ 1 → c 38 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k396 hu a0 a1 a2
   let p2:=fun hu=>k393 hu p1 a0 a1 a2
   let p3:=fun hu=>k296 hu p0 p2
   let p4:=nn (fun hu=>k29 hu p3 p1)
   let p5:=fun hu=>k215 p4 hu
   let p6:=fun hu=>k246 hu
   let p7:=fun hu=>k392 hu a0 a1 a2
   let p8:=nn (fun hu=>k41 p7 hu a1)
   let p9:=fun hu=>k79 hu p8
   let p10:=fun hu=>k346 hu
   let p11:=fun hu=>k395 hu a0 a1 a2
   let p12:=nn (fun hu=>k27 p10 p11 hu)
   let p13:=fun hu=>k77 hu p12
   let p14:=nn (fun hu=>k4 hu p9 p13)
   let p15:=nn (fun hu=>k349 p14 hu a1)
   let p16:=fun hu=>k136 p15 hu
   let p17:=nn (fun hu=>k24 p6 p16 hu)
   let p18:=fun hu=>k218 p4 hu
   let p19:=fun hu=>k221 p4 hu
   let p20:=nn (fun hu=>k50 p19 hu p2)
   let p21:=fun hu=>k183 hu p20
   let p22:=nn (fun hu=>k293 p17 hu p18 p21)
   let p23:=fun hu=>k203 p22 hu
   let p24:=nn (fun hu=>k39 p5 hu p23)
   let p25:=fun hu=>k91 hu p24
   let p26:=fun hu=>k389 hu p3 p9 a0 a1 a2
   let p27:=fun hu=>k286 hu a1 p26 a0
   let p28:=fun hu=>k353 hu p27 a2 a0
   let p29:=nn (fun hu=>k5 hu p25 p28)
   let p30:=fun hu=>k84 p29 hu
   let p31:=fun hu=>k375 hu
   let p32:=fun hu=>k234 hu p24
   let p33:=nn (fun hu=>k37 p31 p32 hu)
   let p34:=fun hu=>k229 hu p33
   k34 p30 p27 p34
  have k398:c 28 = 0 → c 35 ≠ 2 → c 8 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k252 hu
   let p1:=fun hu=>k374 hu
   let p2:=fun hu=>k215 a0 hu
   let p3:=nn (fun hu=>k39 p2 hu a1)
   let p4:=fun hu=>k202 hu p3
   let p5:=nn (fun hu=>k25 p1 p4 hu)
   let p6:=fun hu=>k157 hu p5
   let p7:=nn (fun hu=>k16 hu p0 p6)
   let p8:=fun hu=>k154 p7 hu
   let p9:=fun hu=>k218 a0 hu
   let p10:=fun hu=>k206 p5 hu
   let p11:=nn (fun hu=>k49 p9 hu p10)
   let p12:=fun hu=>k163 hu p11
   let p13:=nn (fun hu=>k17 p8 p12 hu)
   let p14:=fun hu=>k162 p13 hu
   let p15:=nn (fun hu=>k43 hu a3 p14)
   let p16:=fun hu=>k176 hu p15
   let p17:=fun hu=>k180 hu p11
   let p18:=nn (fun hu=>k20 p16 p17 hu)
   let p19:=nn (fun hu=>k381 a2 p15 hu)
   k184 p18 p19
  have k399:c 28 = 1 → c 31 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k85 hu a1
   let p1:=fun hu=>k387 hu
   let p2:=fun hu=>k213 a0 hu
   let p3:=nn (fun hu=>k32 p1 p2 hu)
   let p4:=fun hu=>k83 hu p3
   let p5:=nn (fun hu=>k5 hu p0 p4)
   let p6:=fun hu=>k216 a0 hu
   let p7:=fun hu=>k375 hu
   let p8:=fun hu=>k228 a1 hu
   let p9:=nn (fun hu=>k37 p7 p8 hu)
   let p10:=fun hu=>k235 p9 hu
   let p11:=nn (fun hu=>k39 hu p6 p10)
   k90 p5 p11
  have k400:c 38 ≠ 2 → c 42 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k345 hu
   let p1:=fun hu=>k192 hu a1
   let p2:=nn (fun hu=>k397 hu a0 p1)
   let p3:=fun hu=>k126 p2 hu
   let p4:=nn (fun hu=>k41 hu p3 a0)
   let p5:=fun hu=>k78 hu p4
   let p6:=fun hu=>k346 hu
   let p7:=fun hu=>k123 p2 hu
   let p8:=nn (fun hu=>k27 p6 p7 hu)
   let p9:=fun hu=>k77 hu p8
   let p10:=nn (fun hu=>k4 p5 hu p9)
   let p11:=fun hu=>k70 p10 hu
   let p12:=nn (fun hu=>k9 p0 p11 hu)
   let p13:=fun hu=>k107 hu p12
   let p14:=fun hu=>k375 hu
   let p15:=fun hu=>k120 p2 hu
   let p16:=nn (fun hu=>k22 hu p15 p1)
   let p17:=fun hu=>k185 p16 hu
   let p18:=fun hu=>k259 hu
   let p19:=fun hu=>k209 p8 hu
   let p20:=nn (fun hu=>k48 hu p18 p19)
   let p21:=fun hu=>k243 hu p20
   let p22:=fun hu=>k129 p2 hu
   let p23:=nn (fun hu=>k45 p21 p22 hu)
   let p24:=fun hu=>k232 hu p23
   let p25:=nn (fun hu=>k36 p17 hu p24)
   let p26:=fun hu=>k147 hu p25
   let p27:=fun hu=>k153 hu a1
   let p28:=nn (fun hu=>k15 hu p26 p27)
   let p29:=fun hu=>k143 p28 hu
   let p30:=fun hu=>k258 hu
   let p31:=fun hu=>k242 hu p23
   let p32:=nn (fun hu=>k42 hu p30 p31)
   let p33:=fun hu=>k67 hu p32
   let p34:=fun hu=>k65 hu p25
   let p35:=nn (fun hu=>k3 p33 p34 hu)
   let p36:=fun hu=>k63 p35 hu
   let p37:=nn (fun hu=>k34 p29 hu p36)
   let p38:=fun hu=>k228 p37 hu
   let p39:=nn (fun hu=>k37 p14 p38 hu)
   let p40:=fun hu=>k235 p39 hu
   let p41:=fun hu=>k376 p10 hu
   let p42:=fun hu=>k398 hu p40 p13 p41
   let p43:=fun hu=>k399 hu p37
   let p44:=nn (fun hu=>k29 p42 p43 hu)
   let p45:=fun hu=>k223 p44 hu
   let p46:=fun hu=>k381 p13 hu p45
   let p47:=nn (fun hu=>k43 p46 p41 hu)
   let p48:=fun hu=>k178 hu p47
   let p49:=fun hu=>k365 hu p13
   let p50:=nn (fun hu=>k366 p48 hu p45 p49)
   let p51:=fun hu=>k179 p50 hu
   let p52:=fun hu=>k220 p44 hu
   let p53:=nn (fun hu=>k49 p51 hu p52)
   let p54:=fun hu=>k163 hu p53
   let p55:=fun hu=>k162 hu p47
   let p56:=nn (fun hu=>k17 hu p54 p55)
   let p57:=fun hu=>k154 hu p56
   let p58:=fun hu=>k252 hu
   let p59:=fun hu=>k374 hu
   let p60:=fun hu=>k205 hu p53
   let p61:=nn (fun hu=>k25 p59 p60 hu)
   let p62:=fun hu=>k157 hu p61
   k16 p57 p58 p62
  have k401:c 8 ≠ 2 → c 28 = 2 → c 40 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k223 a1 hu
   let p1:=fun hu=>k381 a0 hu p0
   let p2:=nn (fun hu=>k43 p1 a2 hu)
   let p3:=fun hu=>k178 hu p2
   let p4:=fun hu=>k365 hu a0
   let p5:=nn (fun hu=>k366 p3 hu p0 p4)
   let p6:=fun hu=>k179 p5 hu
   let p7:=fun hu=>k220 a1 hu
   let p8:=nn (fun hu=>k49 p6 hu p7)
   let p9:=fun hu=>k163 hu p8
   let p10:=fun hu=>k162 hu p2
   let p11:=nn (fun hu=>k17 hu p9 p10)
   let p12:=fun hu=>k154 hu p11
   let p13:=fun hu=>k252 hu
   let p14:=fun hu=>k374 hu
   let p15:=fun hu=>k205 hu p8
   let p16:=nn (fun hu=>k25 p14 p15 hu)
   let p17:=fun hu=>k157 hu p16
   k16 p12 p13 p17
  have k402:c 8 = 2 → c 38 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=nn (fun hu=>k283 a1 hu p0)
   let p2:=fun hu=>k345 hu
   let p3:=fun hu=>k107 a0 hu
   let p4:=nn (fun hu=>k9 p2 hu p3)
   k70 p1 p4
  have k403:c 42 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k400 hu a0)
   let p1:=fun hu=>k192 hu a0
   let p2:=nn (fun hu=>k261 p0 hu p1)
   let p3:=fun hu=>k120 p2 hu
   let p4:=nn (fun hu=>k22 hu p3 p1)
   let p5:=fun hu=>k185 p4 hu
   let p6:=fun hu=>k259 hu
   let p7:=fun hu=>k346 hu
   let p8:=fun hu=>k123 p2 hu
   let p9:=nn (fun hu=>k27 p7 p8 hu)
   let p10:=fun hu=>k209 p9 hu
   let p11:=nn (fun hu=>k48 hu p6 p10)
   let p12:=fun hu=>k243 hu p11
   let p13:=fun hu=>k129 p2 hu
   let p14:=nn (fun hu=>k45 p12 p13 hu)
   let p15:=fun hu=>k232 hu p14
   let p16:=nn (fun hu=>k36 p5 hu p15)
   let p17:=fun hu=>k147 hu p16
   let p18:=fun hu=>k153 hu a0
   let p19:=nn (fun hu=>k15 hu p17 p18)
   let p20:=fun hu=>k143 p19 hu
   let p21:=fun hu=>k258 hu
   let p22:=fun hu=>k242 hu p14
   let p23:=nn (fun hu=>k42 hu p21 p22)
   let p24:=fun hu=>k67 hu p23
   let p25:=fun hu=>k65 hu p16
   let p26:=nn (fun hu=>k3 p24 p25 hu)
   let p27:=fun hu=>k63 p26 hu
   let p28:=nn (fun hu=>k34 p20 hu p27)
   let p29:=fun hu=>k399 hu p28
   let p30:=fun hu=>k402 hu p0
   let p31:=fun hu=>k377 hu p28 p24
   let p32:=fun hu=>k401 p30 hu p31
   let p33:=nn (fun hu=>k29 hu p29 p32)
   let p34:=fun hu=>k375 hu
   let p35:=fun hu=>k228 p28 hu
   let p36:=nn (fun hu=>k37 p34 p35 hu)
   let p37:=fun hu=>k235 p36 hu
   k398 p33 p37 p30 p31
  have k404:c 32 = 2 → c 38 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k187 hu a0
   let p1:=nn (fun hu=>k261 a1 hu p0)
   let p2:=fun hu=>k129 p1 hu
   let p3:=fun hu=>k232 a0 hu
   let p4:=nn (fun hu=>k45 hu p2 p3)
   let p5:=fun hu=>k243 p4 hu
   let p6:=fun hu=>k259 hu
   let p7:=fun hu=>k346 hu
   let p8:=fun hu=>k123 p1 hu
   let p9:=nn (fun hu=>k27 p7 p8 hu)
   let p10:=fun hu=>k209 p9 hu
   k48 p5 p6 p10
  have k405:c 41 = 0 → c 10 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k128 hu a0
   let p2:=nn (fun hu=>k10 p1 hu a1)
   let p3:=fun hu=>k123 p2 hu
   let p4:=fun hu=>k243 a0 hu
   let p5:=fun hu=>k259 hu
   let p6:=nn (fun hu=>k48 p4 p5 hu)
   let p7:=fun hu=>k209 hu p6
   k27 p0 p3 p7
  have k406:c 35 = 2 → c 31 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k92 hu a0
   let p1:=fun hu=>k375 hu
   let p2:=fun hu=>k235 hu a0
   let p3:=nn (fun hu=>k37 p1 hu p2)
   let p4:=fun hu=>k228 hu p3
   let p5:=fun hu=>k387 hu
   let p6:=fun hu=>k403 hu
   let p7:=nn (fun hu=>k369 hu p0 p4 p5 p6)
   let p8:=nn (fun hu=>k34 hu p4 a1)
   k143 p7 p8
  have k407:c 31 ≠ 2 → c 8 ≠ 2 → c 40 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k387 hu
   let p1:=fun hu=>k406 hu a0
   let p2:=fun hu=>k398 hu p1 a1 a2
   let p3:=nn (fun hu=>k29 p2 hu a3)
   let p4:=fun hu=>k213 p3 hu
   let p5:=nn (fun hu=>k32 p0 p4 hu)
   let p6:=fun hu=>k83 hu p5
   let p7:=fun hu=>k399 p3 hu
   let p8:=nn (fun hu=>k34 hu p7 a0)
   let p9:=fun hu=>k143 hu p8
   let p10:=nn (fun hu=>k268 p6 p7 hu p9 p0)
   let p11:=fun hu=>k403 hu
   k299 p10 p11 p9
  have k408:c 38 = 2 → c 31 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k86 hu a1
   let p1:=fun hu=>k35 hu a1
   let p2:=fun hu=>k387 hu
   let p3:=fun hu=>k403 hu
   let p4:=nn (fun hu=>k369 hu p0 p1 p2 p3)
   let p5:=fun hu=>k146 p4 hu
   let p6:=fun hu=>k404 hu a0
   let p7:=nn (fun hu=>k36 p5 hu p6)
   let p8:=fun hu=>k65 hu p7
   let p9:=fun hu=>k63 hu a1
   let p10:=nn (fun hu=>k3 hu p8 p9)
   let p11:=fun hu=>k67 p10 hu
   let p12:=fun hu=>k258 hu
   let p13:=fun hu=>k127 hu a0
   let p14:=fun hu=>k405 hu p13
   let p15:=fun hu=>k231 p7 hu
   let p16:=nn (fun hu=>k45 p14 p15 hu)
   let p17:=fun hu=>k242 hu p16
   k42 p11 p12 p17
  have k409:c 41 = 2 → c 31 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k86 hu a1
   let p1:=fun hu=>k35 hu a1
   let p2:=fun hu=>k387 hu
   let p3:=fun hu=>k403 hu
   let p4:=nn (fun hu=>k369 hu p0 p1 p2 p3)
   let p5:=fun hu=>k146 p4 hu
   let p6:=fun hu=>k258 hu
   let p7:=fun hu=>k242 hu a0
   let p8:=nn (fun hu=>k42 hu p6 p7)
   let p9:=fun hu=>k67 hu p8
   let p10:=fun hu=>k63 hu a1
   let p11:=nn (fun hu=>k3 p9 hu p10)
   let p12:=fun hu=>k65 p11 hu
   let p13:=fun hu=>k232 hu a0
   k36 p5 p12 p13
  have k410:c 10 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k287 hu a1 a0
   k397 a0 a1 p0
  have k411:c 31 = 2 → False :=fun a0=>
   let p0:=fun hu=>k408 hu a0
   let p1:=nn (fun hu=>k410 hu p0)
   let p2:=fun hu=>k11 p1 hu
   let p3:=fun hu=>k405 hu p2
   let p4:=fun hu=>k129 p1 hu
   let p5:=fun hu=>k409 hu a0
   k45 p3 p4 p5
  have k412:c 8 = 2 → False :=fun a0=>
   let p0:=fun hu=>k402 a0 hu
   let p1:=nn (fun hu=>k410 hu p0)
   let p2:=fun hu=>k126 p1 hu
   let p3:=nn (fun hu=>k41 hu p2 p0)
   let p4:=fun hu=>k78 hu p3
   let p5:=fun hu=>k345 hu
   let p6:=fun hu=>k107 a0 hu
   let p7:=nn (fun hu=>k9 p5 hu p6)
   let p8:=fun hu=>k70 hu p7
   let p9:=fun hu=>k346 hu
   let p10:=fun hu=>k123 p1 hu
   let p11:=nn (fun hu=>k27 p9 p10 hu)
   let p12:=fun hu=>k77 hu p11
   k4 p4 p8 p12
  have k413:c 12 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k283 hu a1 a0
   let p1:=nn (fun hu=>k410 hu p0)
   let p2:=fun hu=>k126 p1 hu
   let p3:=nn (fun hu=>k41 hu p2 p0)
   let p4:=fun hu=>k78 hu p3
   let p5:=fun hu=>k346 hu
   let p6:=fun hu=>k123 p1 hu
   let p7:=nn (fun hu=>k27 p5 p6 hu)
   let p8:=fun hu=>k77 hu p7
   k4 p4 a1 p8
  have k414:c 40 = 1 → False :=fun a0=>
   let p0:=fun hu=>k376 hu a0
   let p1:=nn (fun hu=>k413 hu p0)
   let p2:=fun hu=>k246 hu
   let p3:=fun hu=>k199 hu a0
   let p4:=nn (fun hu=>k24 p2 p3 hu)
   k137 p1 p4
  have k415:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k412 hu
   let p1:=fun hu=>k414 hu
   k401 p0 a0 p1
  have k416:False :=
   let p0:=fun hu=>k411 hu
   let p1:=fun hu=>k412 hu
   let p2:=fun hu=>k414 hu
   let p3:=fun hu=>k415 hu
   k407 p0 p1 p2 p3
  exact k416
